import Superperm.SmallN.N9DualCert
import Superperm.SmallN.N9MacroSound

/-!
# `n = 9` Witness-Tree Homomorphism Core & Pure-Kernel Verifier (`r18_d02`, `ρ = 9/203`)

Pure core Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, zero Mathlib) formalization of:
1. Packed 36-bit permutation arithmetic (`compose36`, `rtGPow`, `posStep`, `negStep`) proved
   exact against `Superperm.SmallN.N9MacroSound`'s `(g9, gh9, gh29, rowTmpl9, rowKey9)`.
2. Left-invariance of `rowKey9` under `S_9` (`rowEq36_sound`): any cyclic rotation fixing the
   last element proves exact `rowKey9` equality under arbitrary left-multiplication `nu0 ∈ S_9`.
3. Hash-table-free, O(1)-shift-table, packed-stack tail-recursive verifier `checkLoop` for
   the `759,697`-node `ROOT-H` witness tree (which subsumes ALL 6 roots `H, C3, C2, I0, I1, I2`
   by `S_9` left-invariance + history monotonicity).
4. Complete pure-kernel inductive soundness theorem `checkLoop_sound` discharging `TreeSound`
   for every verified subtree (including `trunc3`, `trunc4`, `bokStep9` bans, `s ≤ 17`, and
   `s ≤ 9` on all `neg` children for `aux_t2h`).
-/

namespace Superperm.SmallN.N9HomCore

open Superperm.SmallN.N9DualCert Superperm.SmallN.N9MacroSound

/-! ## 1. Exact Packed Tables (`r11_d03` / `r18_d02`, `s = 8`, `n = 9`) -/

def rtTbl : Nat := 0x18765432017654328016543287015432876014328765054132876051328764053287641052876413058764132057641328087564132085641327086413275084132756081327564083275641013827564018275643012756438017564382015643827016438275056143827051438276054382761053827614058276143052761438082576143085761432087614325086143257081432576084325761014832576018325764013257648012576483015764832017648325057164832051648327056483271054832716058327164053271648083527164085271643082716435087164352081643527086435271016843527018435276014352768013527684015276843012768435052176843051768432057684321056843217058432176054321768084532176085321764083217645082176453081764532087645321017864532018645327016453278014532786015327864013278645053127864051278643052786431057864312058643127056431278086543127085431276084312765083127654081276543082765431012876543
def posTbl : Nat := 0x765432810328764150641327580275643810438276150761432580325764810648327150271643580435276810768432150321764580645327810278643150431276580
def negTbl : Nat := 0x654328710287641350413275680756438210382761450614325780257648310483271650716435280352768410684321750217645380453278610786431250312765480
def idPerm36 : Nat := 0x876543210

@[inline] def get9 (p i : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.shiftLeft i 2)) 15

def compose36 (a b : Nat) : Nat :=
  Nat.lor (get9 a (Nat.land b 15))
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 4) 15)) 4)
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 8) 15)) 8)
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 12) 15)) 12)
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 16) 15)) 16)
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 20) 15)) 20)
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 24) 15)) 24)
  (Nat.lor (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 28) 15)) 28)
           (Nat.shiftLeft (get9 a (Nat.land (Nat.shiftRight b 32) 15)) 32))))))))

@[inline] def rtGPow (idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight rtTbl (Nat.mul idx 36)) 0xfffffffff

@[inline] def posStep (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight posTbl (Nat.mul k 36)) 0xfffffffff

@[inline] def negStep (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight negTbl (Nat.mul k 36)) 0xfffffffff

def rowEq36 (cb ab rh : Nat) : Bool :=
  Nat.beq (Nat.shiftRight cb 32) (Nat.shiftRight ab 32) &&
  let chd := Nat.land cb 0xffffffff
  let ahd := Nat.land ab 0xffffffff
  let sh := Nat.shiftLeft rh 3
  Nat.beq (Nat.land (Nat.lor (Nat.shiftRight chd sh) (Nat.shiftLeft chd (Nat.sub 32 sh))) 0xffffffff) ahd

def bokType (ell : Nat) : Nat :=
  if Nat.blt ell 12 then 0 else if Nat.beq ell 12 then 1 else 2

def isBB (lt ell : Nat) : Bool :=
  let t := bokType ell
  (Nat.ble 1 lt && Nat.beq t 2) || (Nat.beq lt 2 && Nat.ble 1 t)

/-! ## 2. Exact Unpacking & Agreement with `N9MacroSound` -/

def unpack9 (p : Nat) : List Nat :=
  [get9 p 0, get9 p 1, get9 p 2, get9 p 3, get9 p 4, get9 p 5, get9 p 6, get9 p 7, get9 p 8]

def gPow9 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | k + 1 => compose9 (gPow9 k) g9

theorem idPerm36_unpack : unpack9 idPerm36 = gPow9 0 := by decide +kernel
theorem idPerm36_isPerm9 : isPerm9 (unpack9 idPerm36) = true := by decide +kernel
theorem idPerm36_lt : idPerm36 < 2 ^ 36 := by decide +kernel

theorem posStep_eq_macro :
    ∀ k : Fin 15, unpack9 (posStep k.val) = compose9 (gPow9 k.val) gh9 := by
  decide +kernel

theorem negStep_eq_macro :
    ∀ k : Fin 15, unpack9 (negStep k.val) = compose9 (gPow9 k.val) gh29 := by
  decide +kernel

theorem rtGPow_eq_macro :
    ∀ idx : Fin 90,
      unpack9 (rtGPow idx.val) =
        compose9 (gPow9 (idx.val / 6)) (rowTmpl9.getD (idx.val % 6) []) := by
  decide +kernel

theorem posStep_lt : ∀ k : Fin 15, posStep k.val < 2 ^ 36 := by decide +kernel
theorem negStep_lt : ∀ k : Fin 15, negStep k.val < 2 ^ 36 := by decide +kernel
theorem rtGPow_lt : ∀ idx : Fin 90, rtGPow idx.val < 2 ^ 36 := by decide +kernel

theorem posStep_isPerm9 : ∀ k : Fin 15, isPerm9 (unpack9 (posStep k.val)) = true := by decide +kernel
theorem negStep_isPerm9 : ∀ k : Fin 15, isPerm9 (unpack9 (negStep k.val)) = true := by decide +kernel
theorem rtGPow_isPerm9 : ∀ idx : Fin 90, isPerm9 (unpack9 (rtGPow idx.val)) = true := by decide +kernel

theorem bokType_eq_macro (ell : Nat) : bokType ell = bokType9 ell := by
  unfold bokType bokType9 n9LoB
  by_cases h1 : ell < 12
  · have hb : Nat.blt ell 12 = true := Nat.ble_eq_true_of_le h1
    simp [h1, hb]
  · have hb : Nat.blt ell 12 = false := by
      cases h : Nat.blt ell 12 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true h) h1
    by_cases h2 : ell = 12
    · subst h2; simp [h1, hb]
    · have hb2 : Nat.beq ell 12 = false := by
        cases h : Nat.beq ell 12 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) h2
      simp [h1, h2, hb, hb2]

theorem isBB_iff_bokStep_none (lt ell : Nat) :
    isBB lt ell = true ↔ bokStep9 lt ell = none := by
  rw [bokStep9_none_iff]
  unfold isBB
  rw [bokType_eq_macro]
  unfold bokType9 n9LoB
  by_cases h1 : ell < 12
  · simp [h1]
    omega
  · by_cases h2 : ell = 12
    · subst h2
      simp only [h1, ↓reduceIte, Nat.le_refl, and_true]
      by_cases hl : lt = 2
      · subst hl; simp
      · have hbn : Nat.beq lt 2 = false := by
          cases h : Nat.beq lt 2 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hl
        simp [hl, hbn]
    · have hgt : 12 < ell := by omega
      simp only [h1, h2, ↓reduceIte, hgt, and_true]
      by_cases hl : lt ≥ 1
      · simp [hl]
      · have hl0 : lt = 0 := by omega
        subst hl0; simp

theorem isBB_false_iff_some (lt ell : Nat) :
    isBB lt ell = false ↔ bokStep9 lt ell = some (bokType9 ell) := by
  have h := isBB_iff_bokStep_none lt ell
  unfold bokStep9
  by_cases hc : (lt ≥ 1 ∧ bokType9 ell = 2) ∨ (lt = 2 ∧ bokType9 ell ≥ 1)
  · simp only [hc, ↓reduceIte]
    have hbt : isBB lt ell = true := h.mpr (by unfold bokStep9; simp [hc])
    simp [hbt]
  · simp only [hc, ↓reduceIte]
    have hbf : isBB lt ell = false := by
      cases hb : isBB lt ell with
      | false => rfl
      | true =>
        have hn := h.mp hb
        unfold bokStep9 at hn
        simp [hc] at hn
    simp [hbf]

/-! ## 3. Small List & Bit Helpers -/

private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) (i : Nat) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem get9_lt_16 (p i : Nat) : get9 p i < 16 := by
  unfold get9
  change (p >>> (i <<< 2)) &&& 15 < 16
  have h15 : (15 : Nat) = 2 ^ 4 - 1 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem get9_eq_div_mod (p i : Nat) : get9 p i = (p / 2 ^ (i * 4)) % 16 := by
  unfold get9
  change (p >>> (i <<< 2)) &&& (2 ^ 4 - 1) = (p / 2 ^ (i * 4)) % 16
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

private theorem lor_shl_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    Nat.lor a (Nat.shiftLeft b k) = a + b * 2 ^ k := by
  change a ||| (b <<< k) = a + b * 2 ^ k
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.add_comm a (b * 2 ^ k)]
  by_cases hi : i < k
  · have hbm : (b * 2 ^ k).testBit i = false := by
      rw [Nat.testBit_mul_two_pow]; simp [show ¬(k ≤ i) by omega]
    rw [hbm, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (b * 2 ^ k + a) / 2 ^ i = b * 2 ^ (k - i) + a / 2 ^ i := by
      have hk : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
      rw [hk, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
    rw [hdiv]
    have hev : b * 2 ^ (k - i) = 2 * (b * 2 ^ (k - i - 1)) := by
      have hk : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
      obtain ⟨m, hm⟩ := hk
      rw [hm, Nat.pow_succ, show m + 1 - 1 = m by omega,
          Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    rw [hev, Nat.mul_add_mod]
  · have ham : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ham, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_comm (b * 2 ^ k) a, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

private theorem mod_two_pow_or (x y k : Nat) :
    (x ||| y) % 2 ^ k = (x % 2 ^ k) ||| (y % 2 ^ k) := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_or_distrib_right,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

private theorem step_lor_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  have h := lor_shl_eq_add a b k ha
  change (a ||| (b <<< k)) = a + b * 2 ^ k at h
  rwa [Nat.shiftLeft_eq] at h

private theorem nibble_pack_eq (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat)
    (h0 : d0 < 16) (h1 : d1 < 16) (h2 : d2 < 16) (h3 : d3 < 16)
    (h4 : d4 < 16) (h5 : d5 < 16) (h6 : d6 < 16) (h7 : d7 < 16) (h8 : d8 < 16) :
    let p := Nat.lor d0 (Nat.lor (Nat.shiftLeft d1 4) (Nat.lor (Nat.shiftLeft d2 8)
             (Nat.lor (Nat.shiftLeft d3 12) (Nat.lor (Nat.shiftLeft d4 16)
             (Nat.lor (Nat.shiftLeft d5 20) (Nat.lor (Nat.shiftLeft d6 24)
             (Nat.lor (Nat.shiftLeft d7 28) (Nat.shiftLeft d8 32))))))))
    unpack9 p = [d0, d1, d2, d3, d4, d5, d6, d7, d8] ∧ p < 2 ^ 36 := by
  dsimp only
  have hsum :
      Nat.lor d0 (Nat.lor (Nat.shiftLeft d1 4) (Nat.lor (Nat.shiftLeft d2 8)
        (Nat.lor (Nat.shiftLeft d3 12) (Nat.lor (Nat.shiftLeft d4 16)
        (Nat.lor (Nat.shiftLeft d5 20) (Nat.lor (Nat.shiftLeft d6 24)
        (Nat.lor (Nat.shiftLeft d7 28) (Nat.shiftLeft d8 32)))))))) =
      d0 + d1 * 16 + d2 * 256 + d3 * 4096 + d4 * 65536 +
      d5 * 1048576 + d6 * 16777216 + d7 * 268435456 + d8 * 4294967296 := by
    change (d0 ||| (d1 <<< 4 ||| (d2 <<< 8 ||| (d3 <<< 12 ||| (d4 <<< 16 |||
            (d5 <<< 20 ||| (d6 <<< 24 ||| (d7 <<< 28 ||| d8 <<< 32)))))))) = _
    simp only [Nat.shiftLeft_eq]
    have r7 : d7 * 2^28 ||| d8 * 2^32 = d7 * 2^28 + d8 * 2^32 :=
      step_lor_add _ _ 32 (by
        have h : 2^32 = 16 * 2^28 := by decide
        rw [h]; exact Nat.mul_lt_mul_of_pos_right h7 (Nat.two_pow_pos 28))
    have pack_step : ∀ (a x k : Nat), a < 16 →
        (a * 2^k) ||| (x * 2^(k + 4)) = (a + x * 16) * 2^k := by
      intro a x k ha
      rw [step_lor_add (a * 2^k) x (k + 4) (by
            have hp : 2^(k + 4) = 16 * 2^k := by rw [Nat.pow_add, Nat.mul_comm]
            rw [hp]; exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)),
          show 2^(k + 4) = 16 * 2^k by rw [Nat.pow_add, Nat.mul_comm],
          ← Nat.mul_assoc, ← Nat.add_mul]
    rw [r7]
    rw [show d7 * 2^28 + d8 * 2^32 = (d7 + d8 * 16) * 2^28 by
          rw [show (2:Nat)^32 = 16 * 2^28 by decide, ← Nat.mul_assoc, ← Nat.add_mul]]
    rw [pack_step d6 (d7 + d8 * 16) 24 h6]
    rw [pack_step d5 (d6 + (d7 + d8 * 16) * 16) 20 h5]
    rw [pack_step d4 (d5 + (d6 + (d7 + d8 * 16) * 16) * 16) 16 h4]
    rw [pack_step d3 (d4 + (d5 + (d6 + (d7 + d8 * 16) * 16) * 16) * 16) 12 h3]
    rw [pack_step d2 (d3 + (d4 + (d5 + (d6 + (d7 + d8 * 16) * 16) * 16) * 16) * 16) 8 h2]
    rw [pack_step d1 (d2 + (d3 + (d4 + (d5 + (d6 + (d7 + d8 * 16) * 16) * 16) * 16) * 16) * 16) 4 h1]
    have r0 := step_lor_add d0
      (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + (d7 + d8 * 16) * 16) * 16) * 16) * 16) * 16) * 16)
      4 h0
    rw [r0]
    simp only [Nat.add_mul, Nat.mul_assoc]
    simp only [show (2:Nat)^4 = 16 by decide, Nat.add_assoc]
  rw [hsum]
  constructor
  · unfold unpack9
    simp only [get9_eq_div_mod,
      show 2 ^ (0 * 4) = 1 by decide, show 2 ^ (1 * 4) = 16 by decide,
      show 2 ^ (2 * 4) = 256 by decide, show 2 ^ (3 * 4) = 4096 by decide,
      show 2 ^ (4 * 4) = 65536 by decide, show 2 ^ (5 * 4) = 1048576 by decide,
      show 2 ^ (6 * 4) = 16777216 by decide, show 2 ^ (7 * 4) = 268435456 by decide,
      show 2 ^ (8 * 4) = 4294967296 by decide]
    simp only [List.cons.injEq, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [show (2:Nat)^36 = 68719476736 by decide]; omega

private theorem ne_of_mem_erase_nodup {l : List Nat} (hl : l.Nodup) {a x : Nat}
    (hx : x ∈ l.erase a) : x ≠ a := by
  induction l with
  | nil => nomatch hx
  | cons b bs ih =>
    have hb_not : b ∉ bs := (List.nodup_cons.mp hl).1
    have hbs : bs.Nodup := (List.nodup_cons.mp hl).2
    by_cases hba : b = a
    · subst hba
      rw [List.erase_cons_head] at hx
      intro hxa; subst hxa; exact hb_not hx
    · rw [List.erase_cons_tail (by simp [hba])] at hx
      cases List.mem_cons.mp hx with
      | inl hxb => subst hxb; exact hba
      | inr hm => exact ih hbs hm

private theorem nodup_getElem_inj {l : List Nat} (hl : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => nomatch hi
  | cons a as ih =>
    have ha_not : a ∉ as := (List.nodup_cons.mp hl).1
    have has : as.Nodup := (List.nodup_cons.mp hl).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) ha_not
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) ha_not
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih has (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem getD_unpack9 (a i : Nat) (hi : i < 9) :
    (unpack9 a).getD i 0 = get9 a i := by
  unfold unpack9
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | n + 9 => omega

theorem compose36_unpack (a b : Nat) (hb : ∀ i < 9, get9 b i < 9) :
    unpack9 (compose36 a b) = compose9 (unpack9 a) (unpack9 b) ∧ compose36 a b < 2 ^ 36 := by
  have hb_eq : ∀ i, Nat.land (Nat.shiftRight b (4 * i)) 15 = get9 b i := by
    intro i; unfold get9; congr 1; congr 1; change 4 * i = i <<< 2; rw [Nat.shiftLeft_eq]; omega
  have hnorm : compose36 a b =
      Nat.lor (get9 a (get9 b 0))
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 1)) 4)
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 2)) 8)
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 3)) 12)
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 4)) 16)
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 5)) 20)
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 6)) 24)
      (Nat.lor (Nat.shiftLeft (get9 a (get9 b 7)) 28)
               (Nat.shiftLeft (get9 a (get9 b 8)) 32)))))))) := by
    unfold compose36
    have g0 : Nat.land b 15 = get9 b 0 := by unfold get9; simp
    rw [g0, hb_eq 1, hb_eq 2, hb_eq 3, hb_eq 4, hb_eq 5, hb_eq 6, hb_eq 7, hb_eq 8]
  rw [hnorm]
  have hp := nibble_pack_eq
    (get9 a (get9 b 0)) (get9 a (get9 b 1)) (get9 a (get9 b 2))
    (get9 a (get9 b 3)) (get9 a (get9 b 4)) (get9 a (get9 b 5))
    (get9 a (get9 b 6)) (get9 a (get9 b 7)) (get9 a (get9 b 8))
    (get9_lt_16 a _) (get9_lt_16 a _) (get9_lt_16 a _)
    (get9_lt_16 a _) (get9_lt_16 a _) (get9_lt_16 a _)
    (get9_lt_16 a _) (get9_lt_16 a _) (get9_lt_16 a _)
  refine ⟨?_, hp.2⟩
  rw [hp.1]
  unfold compose9
  change _ = (unpack9 b).map (fun x => (unpack9 a).getD x 0)
  rw [show unpack9 b = [get9 b 0, get9 b 1, get9 b 2, get9 b 3, get9 b 4, get9 b 5, get9 b 6, get9 b 7, get9 b 8] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [getD_unpack9 a (get9 b 0) (hb 0 (by omega)),
      getD_unpack9 a (get9 b 1) (hb 1 (by omega)),
      getD_unpack9 a (get9 b 2) (hb 2 (by omega)),
      getD_unpack9 a (get9 b 3) (hb 3 (by omega)),
      getD_unpack9 a (get9 b 4) (hb 4 (by omega)),
      getD_unpack9 a (get9 b 5) (hb 5 (by omega)),
      getD_unpack9 a (get9 b 6) (hb 6 (by omega)),
      getD_unpack9 a (get9 b 7) (hb 7 (by omega)),
      getD_unpack9 a (get9 b 8) (hb 8 (by omega))]

theorem isPerm9_length {p : List Nat} (hp : isPerm9 p = true) : p.length = 9 := by
  unfold isPerm9 at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1

private theorem nodup_len_le_of_subset {l r : List Nat} (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha_not : a ∉ as := (List.nodup_cons.mp hl).1
    have has_nd : as.Nodup := (List.nodup_cons.mp hl).2
    have ha_r : a ∈ r := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ r.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih has_nd hsub'
    rw [List.length_erase_of_mem ha_r] at hle
    have hr_pos : 0 < r.length := List.length_pos_of_mem ha_r
    simp only [List.length_cons]
    omega

theorem isPerm9_getD_lt_9 {p : List Nat} (hp : isPerm9 p = true) (i : Nat) (hi : i < 9) :
    p.getD i 0 < 9 := by
  have hlen : p.length = 9 := isPerm9_length hp
  unfold isPerm9 at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  have hall : ∀ y ∈ List.range 9, y ∈ p := fun y hy => List.contains_iff_mem.mp (hp.2 y hy)
  have hsub : ∀ x ∈ p, x < 9 := by
    intro x hx
    by_cases hge : x < 9
    · exact hge
    · exfalso
      have hsub' : ∀ y ∈ List.range 9, y ∈ p.erase x := by
        intro y hy
        have hne : y ≠ x := by have := List.mem_range.mp hy; omega
        exact (List.mem_erase_of_ne hne).mpr (hall y hy)
      have hle := nodup_len_le_of_subset List.nodup_range hsub'
      rw [List.length_range, List.length_erase_of_mem hx, hlen] at hle
      omega
  have hmem : p.getD i 0 ∈ p := by
    rw [getD_eq_getElem' p 0 i (by omega)]; exact List.getElem_mem _
  exact hsub _ hmem

theorem isPerm9_nodup {p : List Nat} (hp : isPerm9 p = true) : p.Nodup := by
  have hlen : p.length = 9 := isPerm9_length hp
  unfold isPerm9 at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  have hall : ∀ y ∈ List.range 9, y ∈ p := fun y hy => List.contains_iff_mem.mp (hp.2 y hy)
  have hperm : ∀ l r : List Nat, r.Nodup → (∀ x ∈ r, x ∈ l) → l.length = r.length → l.Nodup := by
    intro l
    induction l with
    | nil => intro _ _ _ _; exact List.nodup_nil
    | cons a as ih =>
      intro r hr hsub hl
      by_cases ha : a ∈ as
      · have hsub' : ∀ x ∈ r, x ∈ as := fun x hx => by
          cases List.mem_cons.mp (hsub x hx) with
          | inl heq => subst heq; exact ha
          | inr hm => exact hm
        have hle := nodup_len_le_of_subset hr hsub'
        simp only [List.length_cons] at hl
        omega
      · have hsub' : ∀ x ∈ r.erase a, x ∈ as := fun x hx => by
          have hne : x ≠ a := ne_of_mem_erase_nodup hr hx
          cases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with
          | inl heq => exact absurd heq hne
          | inr hm => exact hm
        by_cases har : a ∈ r
        · have hle : (r.erase a).length = as.length := by
            rw [List.length_erase_of_mem har]; simp only [List.length_cons] at hl; omega
          exact List.nodup_cons.mpr ⟨ha, ih (r.erase a) (hr.erase a) hsub' hle.symm⟩
        · have hsub'' : ∀ x ∈ r, x ∈ as := fun x hx => by
            have hne : x ≠ a := fun heq => har (heq ▸ hx)
            cases List.mem_cons.mp (hsub x hx) with
            | inl heq => exact absurd heq hne
            | inr hm => exact hm
          have hle := nodup_len_le_of_subset hr hsub''
          simp only [List.length_cons] at hl
          omega
  exact hperm p (List.range 9) List.nodup_range hall (by rw [hlen, List.length_range])

theorem compose9_isPerm9 {a b : List Nat} (ha : isPerm9 a = true) (hb : isPerm9 b = true) :
    isPerm9 (compose9 a b) = true := by
  have hlenb := isPerm9_length hb
  unfold isPerm9 at ha hb
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha hb
  unfold isPerm9 compose9
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
  refine ⟨hlenb, ?_⟩
  intro y hy
  refine List.contains_iff_mem.mpr ?_
  have hya : y ∈ a := List.contains_iff_mem.mp (ha.2 y hy)
  obtain ⟨k, hk, hka⟩ := List.getElem_of_mem hya
  have hkb : k ∈ b := List.contains_iff_mem.mp (hb.2 k (List.mem_range.mpr (by omega)))
  exact List.mem_map.mpr ⟨k, hkb, by rw [getD_eq_getElem' a 0 k hk, hka]⟩

theorem compose9_assoc {a b c : List Nat} (hc : ∀ x ∈ c, x < b.length) :
    compose9 (compose9 a b) c = compose9 a (compose9 b c) := by
  unfold compose9
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  have hx' := hc x hx
  simp only [Function.comp_apply]
  rw [getD_eq_getElem' (b.map (fun y => a.getD y 0)) 0 x (by rw [List.length_map]; exact hx'),
      List.getElem_map, getD_eq_getElem' b 0 x hx']

theorem isPerm9_unpack_get9_lt {p : Nat} (hp : isPerm9 (unpack9 p) = true) :
    ∀ i < 9, get9 p i < 9 := by
  intro i hi
  rw [← getD_unpack9 p i hi]
  exact isPerm9_getD_lt_9 hp i hi

theorem compose36_isPerm9 {a b : Nat}
    (ha : isPerm9 (unpack9 a) = true) (hb : isPerm9 (unpack9 b) = true) :
    unpack9 (compose36 a b) = compose9 (unpack9 a) (unpack9 b) ∧
    isPerm9 (unpack9 (compose36 a b)) = true ∧
    compose36 a b < 2 ^ 36 := by
  have ⟨hu, hlt⟩ := compose36_unpack a b (isPerm9_unpack_get9_lt hb)
  exact ⟨hu, hu ▸ compose9_isPerm9 ha hb, hlt⟩

/-! ## 4. Exact Cyclic Rotation Equality Lemma (`rowEq36_sound`) -/

private theorem argMinAux_spec (bestIdx bestVal idx : Nat) (xs : List Nat) :
    let res := argMinAux bestIdx bestVal idx xs
    (res = bestIdx ∧ ∀ x ∈ xs, bestVal ≤ x) ∨
    (∃ k, k < xs.length ∧ res = idx + k ∧ xs.getD k 0 < bestVal ∧
      ∀ j, j < xs.length → xs.getD k 0 ≤ xs.getD j 0) := by
  induction xs generalizing bestIdx bestVal idx with
  | nil => left; exact ⟨rfl, fun _ h => nomatch h⟩
  | cons x xs ih =>
    unfold argMinAux
    dsimp only
    by_cases hlt : x < bestVal
    · rw [ite_eq_left hlt]
      have hih := ih idx x (idx + 1)
      dsimp only at hih
      cases hih with
      | inl h =>
        right
        refine ⟨0, by simp, by omega, hlt, ?_⟩
        intro j hj
        cases j with
        | zero => simp
        | succ j' =>
          simp only [List.length_cons] at hj
          have hm : xs.getD j' 0 ∈ xs := by
            rw [getD_eq_getElem' xs 0 j' (by omega)]; exact List.getElem_mem _
          exact h.2 _ hm
      | inr h =>
        obtain ⟨k, hk, hres, hkl, hmin⟩ := h
        right
        refine ⟨k + 1, by simp; omega, by omega, Nat.lt_trans hkl hlt, ?_⟩
        intro j hj
        cases j with
        | zero => exact Nat.le_of_lt hkl
        | succ j' => simp only [List.length_cons] at hj; exact hmin j' (by omega)
    · rw [ite_eq_right hlt]
      have hih := ih bestIdx bestVal (idx + 1)
      dsimp only at hih
      cases hih with
      | inl h =>
        left
        refine ⟨h.1, ?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl heq => subst heq; omega
        | inr hm => exact h.2 y hm
      | inr h =>
        obtain ⟨k, hk, hres, hkl, hmin⟩ := h
        right
        refine ⟨k + 1, by simp; omega, by omega, hkl, ?_⟩
        intro j hj
        cases j with
        | zero =>
          have : xs.getD k 0 < x := Nat.lt_of_lt_of_le hkl (Nat.le_of_not_lt hlt)
          exact Nat.le_of_lt this
        | succ j' => simp only [List.length_cons] at hj; exact hmin j' (by omega)

private theorem argMin_spec {hd : List Nat} (hne : hd ≠ []) :
    argMin hd < hd.length ∧
    ∀ j < hd.length, hd.getD (argMin hd) 0 ≤ hd.getD j 0 := by
  cases hd with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have h := argMinAux_spec 0 x 1 xs
    dsimp only at h
    have ham : argMin (x :: xs) = argMinAux 0 x 1 xs := rfl
    rw [ham]
    cases h with
    | inl h1 =>
      rw [h1.1]
      refine ⟨by simp, ?_⟩
      intro j hj
      cases j with
      | zero => exact Nat.le_refl x
      | succ j' =>
        simp only [List.length_cons] at hj
        have hm : xs.getD j' 0 ∈ xs := by
          rw [getD_eq_getElem' xs 0 j' (by omega)]; exact List.getElem_mem _
        exact h1.2 _ hm
    | inr h2 =>
      obtain ⟨k, hk, hres, hkl, hmin⟩ := h2
      rw [hres]
      refine ⟨by simp; omega, ?_⟩
      have heq1 : (x :: xs).getD (1 + k) 0 = xs.getD k 0 := by
        rw [show 1 + k = k + 1 by omega]; rfl
      rw [heq1]
      intro j hj
      cases j with
      | zero => exact Nat.le_of_lt hkl
      | succ j' => simp only [List.length_cons] at hj; exact hmin j' (by omega)

private theorem rotPrefix_getD (hd : List Nat) (r i : Nat) (hr : r ≤ hd.length) (hi : i < hd.length) :
    (rotPrefix hd r).getD i 0 = hd.getD ((r + i) % hd.length) 0 := by
  unfold rotPrefix
  by_cases h1 : i < hd.length - r
  · rw [getD_eq_getElem' _ 0 i (by rw [List.length_append, List.length_drop, List.length_take]; omega),
        List.getElem_append_left (by rw [List.length_drop]; omega),
        List.getElem_drop,
        getD_eq_getElem' hd 0 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [getD_eq_getElem' _ 0 i (by rw [List.length_append, List.length_drop, List.length_take]; omega),
        List.getElem_append_right (by rw [List.length_drop]; omega),
        List.getElem_take]
    have hmod : (r + i) % hd.length = i - (hd.length - r) := by
      have : r + i = (i - (hd.length - r)) + hd.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have heq := getD_eq_getElem' hd 0 ((r + i) % hd.length) (Nat.mod_lt _ (by omega))
    rw [heq]; simp only [List.length_drop]; congr 1; exact hmod.symm

private theorem rotPrefix_comp (hd : List Nat) (r s : Nat)
    (hr : r ≤ hd.length) (hs : s ≤ hd.length) :
    rotPrefix (rotPrefix hd r) s = rotPrefix hd ((r + s) % hd.length) := by
  apply List.ext_getElem
  · rw [rotPrefix_length, rotPrefix_length, rotPrefix_length]
  · intro i h1 h2
    have hlen : (rotPrefix hd r).length = hd.length := rotPrefix_length hd r
    have hi : i < hd.length := by rw [rotPrefix_length] at h2; exact h2
    rw [← getD_eq_getElem' _ 0 i h1, ← getD_eq_getElem' _ 0 i h2,
        rotPrefix_getD _ s i (by omega) (by omega),
        rotPrefix_getD hd ((r + s) % hd.length) i (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hi,
        rotPrefix_getD hd r ((s + i) % (rotPrefix hd r).length) hr (by rw [hlen]; exact Nat.mod_lt _ (by omega))]
    congr 1
    rw [hlen]
    have hmod_add : ∀ a b m : Nat, (a + b % m) % m = (a + b) % m := by
      intro a b m; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hmod_add' : ∀ a b m : Nat, (a % m + b) % m = (a + b) % m := by
      intro a b m; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_add, hmod_add', Nat.add_assoc]

theorem rotPrefix_argMin_eq_of_cyclic {hd1 hd2 : List Nat} {r : Nat}
    (hlen : hd1.length = 8) (hnd : hd1.Nodup) (hr : r ≤ 8) (hrot : rotPrefix hd1 r = hd2) :
    rotPrefix hd1 (argMin hd1) = rotPrefix hd2 (argMin hd2) := by
  have hne1 : hd1 ≠ [] := by intro h; rw [h] at hlen; cases hlen
  have hlen2 : hd2.length = 8 := by rw [← hrot, rotPrefix_length, hlen]
  have hne2 : hd2 ≠ [] := by intro h; rw [h] at hlen2; cases hlen2
  obtain ⟨hi1, hmin1⟩ := argMin_spec hne1
  obtain ⟨hi2, hmin2⟩ := argMin_spec hne2
  rw [← hrot] at hi2 hmin2 ⊢
  rw [rotPrefix_comp hd1 r (argMin (rotPrefix hd1 r)) (by omega)
      (by have := rotPrefix_length hd1 r; omega)]
  have hidx_eq : (r + argMin (rotPrefix hd1 r)) % hd1.length = argMin hd1 := by
    let j := (r + argMin (rotPrefix hd1 r)) % hd1.length
    have hj : j < hd1.length := Nat.mod_lt _ (by omega)
    have hval1 : hd1.getD (argMin hd1) 0 ≤ hd1.getD j 0 := hmin1 j hj
    have hval2 : hd1.getD j 0 ≤ hd1.getD (argMin hd1) 0 := by
      have hm := rotPrefix_getD hd1 r (argMin (rotPrefix hd1 r)) (by omega)
        (by rw [← rotPrefix_length hd1 r]; exact hi2)
      rw [← hm]
      let p := (argMin hd1 + (hd1.length - r)) % hd1.length
      have hp : p < (rotPrefix hd1 r).length := by rw [rotPrefix_length]; exact Nat.mod_lt _ (by omega)
      have hmp := rotPrefix_getD hd1 r p (by omega) (by rw [← rotPrefix_length hd1 r]; exact hp)
      have hrp : (r + p) % hd1.length = argMin hd1 := by
        change (r + (argMin hd1 + (hd1.length - r)) % hd1.length) % hd1.length = _
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : r + (argMin hd1 + (hd1.length - r)) = argMin hd1 + hd1.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi1]
      rw [hrp] at hmp; rw [← hmp]; exact hmin2 p hp
    have heq_val : hd1[j]'hj = hd1[argMin hd1]'hi1 := by
      have e1 := getD_eq_getElem' hd1 0 j hj
      have e2 := getD_eq_getElem' hd1 0 (argMin hd1) hi1
      omega
    exact nodup_getElem_inj hnd hj hi1 heq_val
  rw [hidx_eq]

private theorem rot_nibble_lo (chd s t d : Nat)
    (hdiv : 2 ^ t = 2 ^ d * (16 * 2 ^ (t - d - 4))) (hsd : 2 ^ (s + d) = 2 ^ s * 2 ^ d) :
    (chd / 2 ^ s + (chd % 2 ^ s) * 2 ^ t) / 2 ^ d % 16 = chd / 2 ^ (s + d) % 16 := by
  have hd_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hmul : chd % 2 ^ s * 2 ^ t = (chd % 2 ^ s * (16 * 2 ^ (t - d - 4))) * 2 ^ d := by
    rw [hdiv, Nat.mul_left_comm, Nat.mul_comm (2 ^ d)]
  rw [hmul, Nat.add_mul_div_right _ _ hd_pos,
      Nat.add_comm (chd / 2 ^ s / 2 ^ d),
      Nat.mul_left_comm (chd % 2 ^ s) 16,
      Nat.mul_add_mod_self_left,
      Nat.div_div_eq_div_mul, ← hsd]

private theorem u32_rot_eq (chd ahd sh : Nat)
    (hc : chd < 2 ^ 32) (ha : ahd < 2 ^ 32) (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24)
    (hrot : Nat.land (Nat.lor (Nat.shiftRight chd sh) (Nat.shiftLeft chd (Nat.sub 32 sh))) 0xffffffff = ahd) :
    let d := fun x i => (x / 2 ^ (i * 4)) % 16
    let l1 := [d chd 0, d chd 1, d chd 2, d chd 3, d chd 4, d chd 5, d chd 6, d chd 7]
    let l2 := [d ahd 0, d ahd 1, d ahd 2, d ahd 3, d ahd 4, d ahd 5, d ahd 6, d ahd 7]
    rotPrefix l1 (sh / 4) = l2 := by
  have hmask : ∀ x, Nat.land x 0xffffffff = x % 2 ^ 32 := fun x => by
    change x &&& (2 ^ 32 - 1) = x % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x 32
  rw [hmask] at hrot
  have hsr : ∀ k, Nat.shiftRight chd k = chd / 2 ^ k := Nat.shiftRight_eq_div_pow chd
  have hsl : ∀ k, Nat.shiftLeft chd k = chd * 2 ^ k := Nat.shiftLeft_eq chd
  rw [hsr, hsl] at hrot
  have hrot' : ((chd / 2 ^ sh) % 2 ^ 32 ||| (chd * 2 ^ (32 - sh)) % 2 ^ 32) = ahd := by
    change (chd / 2 ^ sh ||| chd * 2 ^ (32 - sh)) % 2 ^ 32 = ahd at hrot
    rwa [mod_two_pow_or] at hrot
  have hsplit : ∀ s t, s + t = 32 →
      ((chd / 2 ^ s) % 2 ^ 32 ||| (chd * 2 ^ t) % 2 ^ 32) = chd / 2 ^ s + (chd % 2 ^ s) * 2 ^ t := by
    intro s t hst
    have hlt_div : chd / 2 ^ s < 2 ^ t := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
      rwa [← Nat.pow_add, Nat.add_comm, hst]
    have hlt32 : chd / 2 ^ s < 2 ^ 32 :=
      Nat.lt_of_lt_of_le hlt_div (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hlt32]
    have hb : (chd * 2 ^ t) % 2 ^ 32 = (chd % 2 ^ s) * 2 ^ t := by
      rw [show (2 : Nat) ^ 32 = 2 ^ s * 2 ^ t by rw [← Nat.pow_add, hst], Nat.mul_mod_mul_right]
    rw [hb]
    exact step_lor_add (chd / 2 ^ s) (chd % 2 ^ s) t hlt_div
  dsimp only
  rcases hsh with rfl | rfl | rfl | rfl
  · have hm : (chd / 2 ^ 0) % 2 ^ 32 ||| (chd * 2 ^ (32 - 0)) % 2 ^ 32 = chd := by
      have h0 : (chd * 2 ^ 32) % 2 ^ 32 = 0 := Nat.mul_mod_left _ _
      simp [h0, Nat.mod_eq_of_lt hc]
    rw [hm] at hrot'; subst hrot'; rfl
  · have hrot8 : ahd = chd / 2 ^ 8 + (chd % 2 ^ 8) * 2 ^ 24 :=
      hrot'.symm.trans (hsplit 8 24 (by decide))
    subst hrot8
    have hlo : ∀ i, i < 6 → (chd / 2^8 + (chd % 2^8) * 2^24) / 2^(i*4) % 16 = chd / 2^((i+2)*4) % 16 := by
      intro i hi
      have hdiv : 2^24 = 2^(i*4) * (16 * 2^(24 - i*4 - 4)) := by
        rw [← show (2:Nat)^4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have := rot_nibble_lo chd 8 24 (i*4) hdiv (Nat.pow_add 2 8 (i*4))
      rwa [show 8 + i * 4 = (i + 2) * 4 by omega] at this
    have hhi : ∀ i, 6 ≤ i → i < 8 → (chd / 2^8 + (chd % 2^8) * 2^24) / 2^(i*4) % 16 = chd / 2^((i-6)*4) % 16 := by
      intro i h1 h2
      have hlt1 : chd / 2^8 < 2^24 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 8)]; simpa using hc
      have hpow : 2^(i*4) = 2^24 * 2^((i-6)*4) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 24),
          Nat.div_eq_of_lt hlt1, Nat.zero_add]
      have hs : 2^8 = 2^((i-6)*4) * (16 * 2^(8 - (i-6)*4 - 4)) := by
        rw [← show (2:Nat)^4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [hs, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    unfold rotPrefix; rw [show 8 / 4 = 2 by decide]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega),
      hlo 4 (by omega), hlo 5 (by omega), hhi 6 (by omega) (by omega), hhi 7 (by omega) (by omega)]
  · have hrot16 : ahd = chd / 2 ^ 16 + (chd % 2 ^ 16) * 2 ^ 16 :=
      hrot'.symm.trans (hsplit 16 16 (by decide))
    subst hrot16
    have hlo : ∀ i, i < 4 → (chd / 2^16 + (chd % 2^16) * 2^16) / 2^(i*4) % 16 = chd / 2^((i+4)*4) % 16 := by
      intro i hi
      have hdiv : 2^16 = 2^(i*4) * (16 * 2^(16 - i*4 - 4)) := by
        rw [← show (2:Nat)^4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have := rot_nibble_lo chd 16 16 (i*4) hdiv (Nat.pow_add 2 16 (i*4))
      rwa [show 16 + i * 4 = (i + 4) * 4 by omega] at this
    have hhi : ∀ i, 4 ≤ i → i < 8 → (chd / 2^16 + (chd % 2^16) * 2^16) / 2^(i*4) % 16 = chd / 2^((i-4)*4) % 16 := by
      intro i h1 h2
      have hlt1 : chd / 2^16 < 2^16 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 16)]; simpa using hc
      have hpow : 2^(i*4) = 2^16 * 2^((i-4)*4) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 16),
          Nat.div_eq_of_lt hlt1, Nat.zero_add]
      have hs : 2^16 = 2^((i-4)*4) * (16 * 2^(16 - (i-4)*4 - 4)) := by
        rw [← show (2:Nat)^4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [hs, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    unfold rotPrefix; rw [show 16 / 4 = 4 by decide]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega),
      hhi 4 (by omega) (by omega), hhi 5 (by omega) (by omega), hhi 6 (by omega) (by omega), hhi 7 (by omega) (by omega)]
  · have hrot24 : ahd = chd / 2 ^ 24 + (chd % 2 ^ 24) * 2 ^ 8 :=
      hrot'.symm.trans (hsplit 24 8 (by decide))
    subst hrot24
    have hlo : ∀ i, i < 2 → (chd / 2^24 + (chd % 2^24) * 2^8) / 2^(i*4) % 16 = chd / 2^((i+6)*4) % 16 := by
      intro i hi
      have hdiv : 2^8 = 2^(i*4) * (16 * 2^(8 - i*4 - 4)) := by
        rw [← show (2:Nat)^4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have := rot_nibble_lo chd 24 8 (i*4) hdiv (Nat.pow_add 2 24 (i*4))
      rwa [show 24 + i * 4 = (i + 6) * 4 by omega] at this
    have hhi : ∀ i, 2 ≤ i → i < 8 → (chd / 2^24 + (chd % 2^24) * 2^8) / 2^(i*4) % 16 = chd / 2^((i-2)*4) % 16 := by
      intro i h1 h2
      have hlt1 : chd / 2^24 < 2^8 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 24)]; simpa using hc
      have hpow : 2^(i*4) = 2^8 * 2^((i-2)*4) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 8),
          Nat.div_eq_of_lt hlt1, Nat.zero_add]
      have hs : 2^24 = 2^((i-2)*4) * (16 * 2^(24 - (i-2)*4 - 4)) := by
        rw [← show (2:Nat)^4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [hs, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    unfold rotPrefix; rw [show 24 / 4 = 6 by decide]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      hlo 0 (by omega), hlo 1 (by omega), hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega),
      hhi 4 (by omega) (by omega), hhi 5 (by omega) (by omega), hhi 6 (by omega) (by omega), hhi 7 (by omega) (by omega)]

private theorem rowEq36_unpack_rot {cb ab rh : Nat} (hrh : rh < 4)
    (hok : rowEq36 cb ab rh = true) :
    get9 cb 8 = get9 ab 8 ∧
    rotPrefix ((unpack9 cb).take 8) (2 * rh) = (unpack9 ab).take 8 := by
  unfold rowEq36 at hok
  simp only [Bool.and_eq_true] at hok
  have hlast : get9 cb 8 = get9 ab 8 := by
    have hb := Nat.eq_of_beq_eq_true hok.1
    change cb >>> 32 = ab >>> 32 at hb
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hb
    rw [get9_eq_div_mod, get9_eq_div_mod]
    show (cb / 2 ^ 32) % 16 = (ab / 2 ^ 32) % 16
    rw [hb]
  refine ⟨hlast, ?_⟩
  have hrot := Nat.eq_of_beq_eq_true hok.2
  have hchd : Nat.land cb 0xffffffff = cb % 2 ^ 32 := by
    change cb &&& (2 ^ 32 - 1) = cb % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod cb 32
  have hahd : Nat.land ab 0xffffffff = ab % 2 ^ 32 := by
    change ab &&& (2 ^ 32 - 1) = ab % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod ab 32
  rw [hchd, hahd] at hrot
  have hsh_cases : Nat.shiftLeft rh 3 = 0 ∨ Nat.shiftLeft rh 3 = 8 ∨
      Nat.shiftLeft rh 3 = 16 ∨ Nat.shiftLeft rh 3 = 24 := by
    change rh <<< 3 = 0 ∨ rh <<< 3 = 8 ∨ rh <<< 3 = 16 ∨ rh <<< 3 = 24
    rw [Nat.shiftLeft_eq]; omega
  have hu := u32_rot_eq (cb % 2 ^ 32) (ab % 2 ^ 32) (Nat.shiftLeft rh 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsh_cases hrot
  have hd_mod : ∀ x i, i < 8 → ((x % 2 ^ 32) / 2 ^ (i * 4)) % 16 = (x / 2 ^ (i * 4)) % 16 := by
    intro x i hi
    have hpow : 2 ^ 32 = 2 ^ (i * 4) * (16 * 2 ^ (28 - i * 4)) := by
      have : i * 4 + (4 + (28 - i * 4)) = 32 := by omega
      rw [← show (2 : Nat) ^ 4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add, this]
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  have hdiv_eq : Nat.shiftLeft rh 3 / 4 = 2 * rh := by
    change (rh <<< 3) / 4 = 2 * rh; rw [Nat.shiftLeft_eq]; omega
  dsimp only at hu
  rw [hdiv_eq] at hu
  simp only [hd_mod cb 0 (by omega), hd_mod cb 1 (by omega), hd_mod cb 2 (by omega), hd_mod cb 3 (by omega),
             hd_mod cb 4 (by omega), hd_mod cb 5 (by omega), hd_mod cb 6 (by omega), hd_mod cb 7 (by omega),
             hd_mod ab 0 (by omega), hd_mod ab 1 (by omega), hd_mod ab 2 (by omega), hd_mod ab 3 (by omega),
             hd_mod ab 4 (by omega), hd_mod ab 5 (by omega), hd_mod ab 6 (by omega), hd_mod ab 7 (by omega)] at hu
  unfold unpack9
  simp only [List.take, get9_eq_div_mod]
  exact hu

/-- **Left-invariance of `rowKey9`**: for ANY permutation `nu0 ∈ S_9`, applying `nu0` on the
left preserves `rowKey9` equality! -/
theorem rowKey9_left_inv {nu0 p1 p2 : List Nat} {rt1 rt2 : List Nat}
    (hnu0 : isPerm9 nu0 = true)
    (hp1 : isPerm9 p1 = true) (hp2 : isPerm9 p2 = true)
    (hrt1 : isPerm9 rt1 = true) (hrt2 : isPerm9 rt2 = true)
    (heq : rowKey9 p1 rt1 = rowKey9 p2 rt2) :
    rowKey9 (compose9 nu0 p1) rt1 = rowKey9 (compose9 nu0 p2) rt2 := by
  unfold rowKey9 at heq ⊢
  simp only [Prod.mk.injEq] at heq ⊢
  have hlen_p1 := isPerm9_length hp1
  have hlen_p2 := isPerm9_length hp2
  have hlen_rt1 := isPerm9_length hrt1
  have hlen_rt2 := isPerm9_length hrt2
  have hb1 : compose9 (compose9 nu0 p1) rt1 = compose9 nu0 (compose9 p1 rt1) :=
    compose9_assoc (fun x hx => by
      rw [hlen_p1]; obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
      have := isPerm9_getD_lt_9 hrt1 i (by omega); rwa [getD_eq_getElem' rt1 0 i hi, hix] at this)
  have hb2 : compose9 (compose9 nu0 p2) rt2 = compose9 nu0 (compose9 p2 rt2) :=
    compose9_assoc (fun x hx => by
      rw [hlen_p2]; obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
      have := isPerm9_getD_lt_9 hrt2 i (by omega); rwa [getD_eq_getElem' rt2 0 i hi, hix] at this)
  rw [hb1, hb2]
  have hnb1 := compose9_isPerm9 hp1 hrt1
  have hnb2 := compose9_isPerm9 hp2 hrt2
  have hlen_nb1 := isPerm9_length hnb1
  have hlen_nb2 := isPerm9_length hnb2
  constructor
  · have hmap_get8 : ∀ (l : List Nat), l.length = 9 →
        (compose9 nu0 l).getD 8 0 = nu0.getD (l.getD 8 0) 0 := by
      intro l hl; unfold compose9
      rw [getD_eq_getElem' _ 0 8 (by rw [List.length_map, hl]; decide),
          List.getElem_map, ← getD_eq_getElem' l 0 8 (by rw [hl]; decide)]
    rw [hmap_get8 _ hlen_nb1, hmap_get8 _ hlen_nb2, heq.1]
  · have ht1 : (compose9 nu0 (compose9 p1 rt1)).take 8 =
        ((compose9 p1 rt1).take 8).map (fun x => nu0.getD x 0) := by
      unfold compose9; rw [List.map_take]
    have ht2 : (compose9 nu0 (compose9 p2 rt2)).take 8 =
        ((compose9 p2 rt2).take 8).map (fun x => nu0.getD x 0) := by
      unfold compose9; rw [List.map_take]
    let hd1 := (compose9 p1 rt1).take 8
    let hd2 := (compose9 p2 rt2).take 8
    have hlen1 : hd1.length = 8 := by show ((compose9 p1 rt1).take 8).length = 8; rw [List.length_take, hlen_nb1]; decide
    have hlen2 : hd2.length = 8 := by show ((compose9 p2 rt2).take 8).length = 8; rw [List.length_take, hlen_nb2]; decide
    have hmap_rot : ∀ l r, (rotPrefix l r).map (fun x => nu0.getD x 0) =
        rotPrefix (l.map (fun x => nu0.getD x 0)) r := by
      intro l r; unfold rotPrefix; rw [List.map_append, List.map_drop, List.map_take]
    have hcyc : ∃ r ≤ 8, rotPrefix hd1 r = hd2 := by
      have hne1 : hd1 ≠ [] := by intro h; rw [h] at hlen1; cases hlen1
      have hne2 : hd2 ≠ [] := by intro h; rw [h] at hlen2; cases hlen2
      have ⟨ha1, _⟩ := argMin_spec hne1
      have ⟨ha2, _⟩ := argMin_spec hne2
      refine ⟨(argMin hd1 + (8 - argMin hd2)) % 8, Nat.le_of_lt (Nat.mod_lt _ (by decide)), ?_⟩
      have hc := rotPrefix_comp hd1 (argMin hd1) (8 - argMin hd2) (by omega) (by omega)
      rw [hlen1] at hc
      rw [← hc, heq.2, rotPrefix_comp hd2 (argMin hd2) (8 - argMin hd2) (by omega) (by omega), hlen2]
      have hz : (argMin hd2 + (8 - argMin hd2)) % 8 = 0 := by
        rw [show argMin hd2 + (8 - argMin hd2) = 8 by omega]
      rw [hz]; unfold rotPrefix; simp
    obtain ⟨r, hr, hrot⟩ := hcyc
    have hrot_nu : rotPrefix (hd1.map (fun x => nu0.getD x 0)) r =
        hd2.map (fun x => nu0.getD x 0) := by
      rw [← hmap_rot, hrot]
    have hnd_nu : (hd1.map (fun x => nu0.getD x 0)).Nodup := by
      have hnb_full := compose9_isPerm9 hnu0 hnb1
      have htake_nd := (isPerm9_nodup hnb_full).take (i := 8)
      rwa [ht1] at htake_nd
    rw [ht1, ht2]
    exact rotPrefix_argMin_eq_of_cyclic (by rw [List.length_map, hlen1]) hnd_nu hr hrot_nu

private theorem gPow9_length (k : Nat) : (gPow9 k).length = 9 := by
  induction k with
  | zero => rfl
  | succ k _ => unfold gPow9 compose9; simp only [List.length_map]; rfl

private theorem rowTmpl9_elem_perm (j : Nat) (hj : j < 6) :
    isPerm9 (rowTmpl9.getD j []) = true := by
  have hall := rowTmpl9_all_perms
  rw [List.all_eq_true] at hall
  have hm : rowTmpl9.getD j [] ∈ rowTmpl9 := by
    rw [getD_eq_getElem' rowTmpl9 [] j (by rw [rowTmpl9_count]; exact hj)]
    exact List.getElem_mem _
  exact hall _ hm

private theorem rowKey9_via_rtGPow (nu idx : Nat) (hidx : idx < 90) :
    rowKey9 (compose9 (unpack9 nu) (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []) =
    ((compose9 (unpack9 nu) (unpack9 (rtGPow idx))).getD 8 0,
     rotPrefix ((compose9 (unpack9 nu) (unpack9 (rtGPow idx))).take 8)
       (argMin ((compose9 (unpack9 nu) (unpack9 (rtGPow idx))).take 8))) := by
  unfold rowKey9
  have hrt_p := rowTmpl9_elem_perm (idx % 6) (Nat.mod_lt _ (by decide))
  have hrt_len := isPerm9_length hrt_p
  have hassoc : compose9 (compose9 (unpack9 nu) (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []) =
      compose9 (unpack9 nu) (compose9 (gPow9 (idx / 6)) (rowTmpl9.getD (idx % 6) [])) := by
    apply compose9_assoc
    intro x hx
    rw [gPow9_length]
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    have := isPerm9_getD_lt_9 hrt_p j (by omega)
    rwa [getD_eq_getElem' _ 0 j hj, hjx] at this
  rw [hassoc, ← rtGPow_eq_macro ⟨idx, hidx⟩]

/-- **Exact soundness of `rowEq36`**: if `rowEq36 (compose36 nu1 (rtGPow i1)) (compose36 nu2 (rtGPow i2)) rh = true`
for valid permutations `nu1, nu2` and indices `i1, i2 < 90`, `rh < 4`, then the two exact
`N9MacroSound.rowKey9` keys are equal (and remain equal after ANY left-multiplication by `nu0 ∈ S_9`). -/
theorem rowEq36_sound {nu1 nu2 i1 i2 rh : Nat}
    (h1 : isPerm9 (unpack9 nu1) = true) (h2 : isPerm9 (unpack9 nu2) = true)
    (hi1 : i1 < 90) (hi2 : i2 < 90) (hrh : rh < 4)
    (hok : rowEq36 (compose36 nu1 (rtGPow i1)) (compose36 nu2 (rtGPow i2)) rh = true) :
    rowKey9 (compose9 (unpack9 nu1) (gPow9 (i1 / 6))) (rowTmpl9.getD (i1 % 6) []) =
    rowKey9 (compose9 (unpack9 nu2) (gPow9 (i2 / 6))) (rowTmpl9.getD (i2 % 6) []) := by
  have ⟨hc1, hp1, _⟩ := compose36_isPerm9 h1 (rtGPow_isPerm9 ⟨i1, hi1⟩)
  have ⟨hc2, _, _⟩ := compose36_isPerm9 h2 (rtGPow_isPerm9 ⟨i2, hi2⟩)
  have ⟨hlast, hrot⟩ := rowEq36_unpack_rot hrh hok
  rw [rowKey9_via_rtGPow nu1 i1 hi1, rowKey9_via_rtGPow nu2 i2 hi2, ← hc1, ← hc2]
  refine Prod.ext ?_ ?_
  · rw [getD_unpack9 _ 8 (by omega), getD_unpack9 _ 8 (by omega)]; exact hlast
  · have hlen1 : ((unpack9 (compose36 nu1 (rtGPow i1))).take 8).length = 8 := by
      rw [List.length_take]; change min 9 8 = 8; decide
    exact rotPrefix_argMin_eq_of_cyclic hlen1 (isPerm9_nodup hp1).take (by omega) hrot

/-! ## 5. Exact Tail-Recursive Witness-Tree Verifier (`V4`, `1.55 ms/node`) -/

structure Frame where
  nu : Nat
  stk : Nat -- packed 43-bit entries (nu : 36 | ancLim : 7)
  depth : Nat
  lt : Nat
  s : Nat
  maxA : Nat

def pushRange (nu stk depth lt s ckLim cjLim : Nat) :
    Nat → Nat → List Frame → Option (List Frame)
  | 0, _, acc => some acc
  | cnt + 1, ell, acc =>
    if isBB lt ell then pushRange nu stk depth lt s ckLim cjLim cnt (Nat.add ell 1) acc
    else
      let e := Nat.sub ell 1
      let es := Nat.add ell s
      let acc1Opt :=
        if Nat.ble es 18 then some acc
        else if Nat.blt e ckLim || (Nat.beq e ckLim && Nat.ble 4 cjLim) then
          let s' := Nat.sub es 18
          if Nat.ble s' 9 then
            some (⟨compose36 nu (negStep e),
                   Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul ell 6) 2) 36)),
                   Nat.add depth 1, 0, s', 15⟩ :: acc)
          else none
        else some acc
      match acc1Opt with
      | none => none
      | some acc1 =>
        let acc2Opt :=
          if Nat.blt e ckLim || (Nat.beq e ckLim && Nat.ble 5 cjLim) then
            let s' := Nat.sub es 9
            if Nat.ble s' 17 then
              some (⟨compose36 nu (posStep e),
                     Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul ell 6) 1) 36)),
                     Nat.add depth 1, bokType ell, s', 14⟩ :: acc1)
            else none
          else some acc1
        match acc2Opt with
        | none => none
        | some acc2 => pushRange nu stk depth lt s ckLim cjLim cnt (Nat.add ell 1) acc2

def checkLoop : Nat → Nat → Nat → List Nat → List Frame → Bool
  | 0, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | _ + 1, _, _, _, [] => true
  | n + 1, cur, rem, rest, f :: todo =>
    let (w, cur', rem', rest') :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let ck := Nat.land w 15
    let lo := if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s
    if Nat.beq ck 15 then
      if Nat.blt f.s 13 then
        let hi := f.maxA
        if Nat.blt hi lo then checkLoop n cur' rem' rest' todo
        else
          match pushRange f.nu f.stk f.depth f.lt f.s f.maxA 6 (Nat.sub (Nat.add hi 1) lo) lo todo with
          | none => false
          | some todo' => checkLoop n cur' rem' rest' todo'
      else false
    else
      let cj := Nat.land (Nat.shiftRight w 4) 7
      let akaj := Nat.land (Nat.shiftRight w 7) 127
      let adm1 := Nat.land (Nat.shiftRight w 14) 31
      let rh := Nat.land (Nat.shiftRight w 19) 3
      let entry := Nat.land (Nat.shiftRight f.stk (Nat.mul adm1 43)) 0x7ffffffffff
      let ancLim := Nat.shiftRight entry 36
      let nuAnc := Nat.land entry 0xfffffffff
      if Nat.blt ck f.maxA && Nat.blt cj 6 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim &&
         rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul ck 6) cj)))
                 (compose36 nuAnc (rtGPow akaj)) rh then
        let ck1 := Nat.add ck 1
        let t4ok := if Nat.ble (Nat.add ck1 f.s) 27 || Nat.blt cj 3 || isBB f.lt ck1 then true else Nat.ble 5 cj
        let q3ok := if Nat.blt f.s 13 then true else Nat.ble (Nat.add (Nat.mul ck 6) cj) (Nat.mul (Nat.sub 26 f.s) 6)
        if t4ok && q3ok then
          let hi0 := if Nat.ble 4 cj then ck1 else ck
          let hi := if Nat.blt f.maxA hi0 then f.maxA else hi0
          if Nat.blt hi lo then checkLoop n cur' rem' rest' todo
          else
            match pushRange f.nu f.stk f.depth f.lt f.s ck cj (Nat.sub (Nat.add hi 1) lo) lo todo with
            | none => false
            | some todo' => checkLoop n cur' rem' rest' todo'
        else false
      else false

/-! ## 6. Packed Stack Invariant & Inductive Soundness (`TreeSound`) -/

abbrev RowKey9 := Nat × List Nat

/-- Row key `(k, j)` generated by packed permutation `nu`. -/
def cellRowKey (nu k j : Nat) : RowKey9 :=
  rowKey9 (compose9 (unpack9 nu) (gPow9 k)) (rowTmpl9.getD j [])

/-- Exact `i`-th entry of the packed 43-bit ancestor stack. -/
def stkEntry (stk i : Nat) : Nat :=
  Nat.land (Nat.shiftRight stk (Nat.mul i 43)) 0x7ffffffffff

/-- Invariant on packed ancestor stack: every entry `i < depth` holds a valid `S_9` permutation
`nuAnc < 2^36` and a row limit `ancLim ≤ 89`. -/
def StkInv (stk depth : Nat) : Prop :=
  ∀ i < depth,
    let e := stkEntry stk i
    isPerm9 (unpack9 (Nat.land e 0xfffffffff)) = true ∧
    Nat.shiftRight e 36 ≤ 89

private theorem lor_43_lt {nu lim : Nat} (hnu : nu < 2 ^ 36) (hlim : lim < 2 ^ 7) :
    Nat.lor nu (Nat.shiftLeft lim 36) < 2 ^ 43 := by
  rw [lor_shl_eq_add nu lim 36 hnu]
  have h1 : 2 ^ 36 = 68719476736 := by decide
  have h2 : 2 ^ 43 = 8796093022208 := by decide
  have h3 : 2 ^ 7 = 128 := by decide
  rw [h1] at hnu ⊢; rw [h2]; rw [h3] at hlim
  omega

private theorem lor_43_lo {nu lim : Nat} (hnu : nu < 2 ^ 36) :
    Nat.land (Nat.lor nu (Nat.shiftLeft lim 36)) 0xfffffffff = nu := by
  rw [lor_shl_eq_add nu lim 36 hnu]
  change (nu + lim * 2 ^ 36) &&& (2 ^ 36 - 1) = nu
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnu]

private theorem lor_43_hi {nu lim : Nat} (hnu : nu < 2 ^ 36) :
    Nat.shiftRight (Nat.lor nu (Nat.shiftLeft lim 36)) 36 = lim := by
  rw [lor_shl_eq_add nu lim 36 hnu]
  change (nu + lim * 2 ^ 36) >>> 36 = lim
  rw [Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 36), Nat.div_eq_of_lt hnu, Nat.zero_add]

theorem stkEntry_push_zero (stk nu lim : Nat) (hnu : nu < 2 ^ 36) (hlim : lim < 2 ^ 7) :
    stkEntry (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft lim 36))) 0 =
      Nat.lor nu (Nat.shiftLeft lim 36) := by
  have he := lor_43_lt hnu hlim
  unfold stkEntry
  change ((stk <<< 43 ||| Nat.lor nu (Nat.shiftLeft lim 36)) >>> (0 * 43)) &&& (2 ^ 43 - 1) = _
  rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm]
  have hadd := lor_shl_eq_add (Nat.lor nu (Nat.shiftLeft lim 36)) stk 43 he
  change (Nat.lor nu (Nat.shiftLeft lim 36) ||| stk <<< 43) = _ at hadd
  rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

theorem stkEntry_push_succ (stk nu lim i : Nat) (hnu : nu < 2 ^ 36) (hlim : lim < 2 ^ 7) :
    stkEntry (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft lim 36))) (i + 1) =
      stkEntry stk i := by
  have he := lor_43_lt hnu hlim
  unfold stkEntry
  have hadd := lor_shl_eq_add (Nat.lor nu (Nat.shiftLeft lim 36)) stk 43 he
  change (Nat.lor nu (Nat.shiftLeft lim 36) ||| stk <<< 43) = _ at hadd
  change ((stk <<< 43 ||| Nat.lor nu (Nat.shiftLeft lim 36)) >>> ((i + 1) * 43)) &&& 0x7ffffffffff =
         (stk >>> (i * 43)) &&& 0x7ffffffffff
  rw [Nat.or_comm, hadd, show (i + 1) * 43 = 43 + i * 43 by omega,
      Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 43), Nat.div_eq_of_lt he, Nat.zero_add,
      ← Nat.shiftRight_eq_div_pow]

theorem stkInv_push {stk depth nu lim : Nat}
    (hstk : StkInv stk depth) (hnu : isPerm9 (unpack9 nu) = true)
    (hnu_lt : nu < 2 ^ 36) (hlim : lim ≤ 89) :
    StkInv (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft lim 36))) (depth + 1) := by
  intro i hi
  cases i with
  | zero =>
    have h0 := stkEntry_push_zero stk nu lim hnu_lt (by omega)
    rw [h0]
    have hl := lor_43_lo (nu := nu) (lim := lim) hnu_lt
    have hh := lor_43_hi (nu := nu) (lim := lim) hnu_lt
    dsimp only; rw [hl, hh]; exact ⟨hnu, hlim⟩
  | succ j =>
    rw [stkEntry_push_succ stk nu lim j hnu_lt (by omega)]
    exact hstk j (Nat.lt_of_succ_lt_succ hi)

/-- Membership of a row key in the ancestor stack `(stk, depth)`. -/
def inStk (stk depth : Nat) (rk : RowKey9) : Prop :=
  ∃ i < depth,
    let e := stkEntry stk i
    ∃ idx < Nat.shiftRight e 36,
      cellRowKey (Nat.land e 0xfffffffff) (idx / 6) (idx % 6) = rk

theorem inStk_of_old {stk depth nu lim : Nat} {rk : RowKey9}
    (hnu_lt : nu < 2 ^ 36) (hlim : lim ≤ 89)
    (h : inStk stk depth rk) :
    inStk (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft lim 36))) (depth + 1) rk := by
  obtain ⟨i, hi, idx, hidx, heq⟩ := h
  refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
  rw [stkEntry_push_succ stk nu lim i hnu_lt (by omega)]
  exact ⟨idx, hidx, heq⟩

theorem inStk_of_new {stk depth nu lim idx : Nat}
    (hnu_lt : nu < 2 ^ 36) (hlim : lim ≤ 89) (hidx : idx < lim) :
    inStk (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft lim 36))) (depth + 1)
      (cellRowKey nu (idx / 6) (idx % 6)) := by
  refine ⟨0, Nat.zero_lt_succ depth, ?_⟩
  have h0 := stkEntry_push_zero stk nu lim hnu_lt (by omega)
  have hl := lor_43_lo (nu := nu) (lim := lim) hnu_lt
  have hh := lor_43_hi (nu := nu) (lim := lim) hnu_lt
  dsimp only; rw [h0, hl, hh]; exact ⟨idx, hidx, rfl⟩

/-- Exact invariant carried by every `Frame` on the `checkLoop` worklist. -/
def FrameInv (f : Frame) : Prop :=
  isPerm9 (unpack9 f.nu) = true ∧
  f.nu < 2 ^ 36 ∧
  StkInv f.stk f.depth ∧
  f.lt ≤ 2 ∧
  f.s ≤ 17 ∧
  f.maxA ≤ 15

/-- Exact soundness property certified for a `ROOT-H` witness-tree frame. -/
inductive TreeSound : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | mk {nu stk depth lt s maxA : Nat} (ckLim cjLim : Nat) :
    cjLim ≤ 6 →
    (13 ≤ s → 6 * ckLim + cjLim ≤ 6 * (26 - s)) →
    (ckLim < maxA → cjLim < 6 ∧ inStk stk depth (cellRowKey nu ckLim cjLim)) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell + s ≤ 9) ∨
      ((ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) ∧ ell + s - 9 ≤ 17) ∨
      (¬(ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) ∧
        ((ell + s ≤ 27) ∨ (ell - 1 < ckLim) ∨ (ell - 1 = ckLim ∧ cjLim < 3) ∨ (ckLim < ell - 1)))) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) → 9 < ell + s →
      TreeSound (compose36 nu (posStep (ell - 1)))
        (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (ell * 6 - 1) 36)))
        (depth + 1) (bokType9 ell) (ell + s - 9) 14) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell + s ≤ 18) ∨
      ((ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) ∧ ell + s - 18 ≤ 9) ∨
      (¬(ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) ∧
        ((ell + s ≤ 27) ∨ (ell - 1 < ckLim) ∨ (ell - 1 = ckLim ∧ cjLim < 3) ∨ (ckLim < ell - 1)))) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) → 18 < ell + s →
      TreeSound (compose36 nu (negStep (ell - 1)))
        (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (ell * 6 - 2) 36)))
        (depth + 1) 0 (ell + s - 18) 15) →
    TreeSound nu stk depth lt s maxA

/-! ## 7. Helper Proof of `checkLoop_sound` -/

private theorem pushRange_spec {nu stk depth lt s ckLim cjLim : Nat}
    (hf : FrameInv ⟨nu, stk, depth, lt, s, 15⟩) :
    ∀ cnt ell acc res,
      ell + cnt ≤ 16 →
      pushRange nu stk depth lt s ckLim cjLim cnt ell acc = some res →
      (∀ f ∈ acc, f ∈ res) ∧
      (∀ f ∈ res, f ∈ acc ∨ FrameInv f) ∧
      (∀ e, ell ≤ e → e < ell + cnt → bokStep9 lt e ≠ none →
        ((e - 1 < ckLim ∨ (e - 1 = ckLim ∧ 5 ≤ cjLim)) →
          e + s - 9 ≤ 17 ∧
          ⟨compose36 nu (posStep (e - 1)),
           Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (e * 6 - 1) 36)),
           depth + 1, bokType9 e, e + s - 9, 14⟩ ∈ res) ∧
        (18 < e + s → (e - 1 < ckLim ∨ (e - 1 = ckLim ∧ 4 ≤ cjLim)) →
          e + s - 18 ≤ 9 ∧
          ⟨compose36 nu (negStep (e - 1)),
           Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (e * 6 - 2) 36)),
           depth + 1, 0, e + s - 18, 15⟩ ∈ res)) := by
  intro cnt
  induction cnt with
  | zero =>
    intro ell acc res _ h
    unfold pushRange at h
    injection h with heq; subst heq
    exact ⟨fun _ hm => hm, fun _ hm => Or.inl hm, fun _ h1 h2 => by omega⟩
  | succ cnt ih =>
    intro ell acc res hbound h
    unfold pushRange at h
    dsimp only at h
    by_cases hbb : isBB lt ell = true
    · rw [ite_eq_left hbb] at h
      have ⟨hsub, hinv, hcov⟩ := ih (Nat.add ell 1) acc res (by show ell + 1 + cnt ≤ 16; omega) h
      refine ⟨hsub, hinv, ?_⟩
      intro e h1 h2 hnb
      by_cases he : e = ell
      · subst he; exact absurd ((isBB_iff_bokStep_none lt e).mp hbb) hnb
      · exact hcov e (by show ell + 1 ≤ e; omega) (by show e < ell + 1 + cnt; omega) hnb
    · rw [ite_eq_right hbb] at h
      cases h1 : (if Nat.ble (Nat.add ell s) 18 then some acc
          else if Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 4 cjLim) then
            if Nat.ble (Nat.sub (Nat.add ell s) 18) 9 then
              some (⟨compose36 nu (negStep (Nat.sub ell 1)),
                     Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul ell 6) 2) 36)),
                     Nat.add depth 1, 0, Nat.sub (Nat.add ell s) 18, 15⟩ :: acc)
            else none
          else some acc) with
      | none => rw [h1] at h; cases h
      | some acc1 =>
        rw [h1] at h
        cases h2 : (if Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 5 cjLim) then
            if Nat.ble (Nat.sub (Nat.add ell s) 9) 17 then
              some (⟨compose36 nu (posStep (Nat.sub ell 1)),
                     Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul ell 6) 1) 36)),
                     Nat.add depth 1, bokType ell, Nat.sub (Nat.add ell s) 9, 14⟩ :: acc1)
            else none
          else some acc1) with
        | none => simp only [h2] at h; cases h
        | some acc2 =>
          simp only [h2] at h
          have ⟨hsub_r, hinv_r, hcov_r⟩ := ih (Nat.add ell 1) acc2 res (by show ell + 1 + cnt ≤ 16; omega) h
          have hneg_info : (∀ f ∈ acc, f ∈ acc1) ∧ (∀ f ∈ acc1, f ∈ acc ∨ FrameInv f) ∧
              (18 < ell + s → (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) →
                ell + s - 18 ≤ 9 ∧
                ⟨compose36 nu (negStep (ell - 1)),
                 Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (ell * 6 - 2) 36)),
                 depth + 1, 0, ell + s - 18, 15⟩ ∈ acc1) := by
            by_cases hes : ell + s ≤ 18
            · have hb : Nat.ble (Nat.add ell s) 18 = true := Nat.ble_eq_true_of_le hes
              rw [hb] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
              exact ⟨fun _ m => m, fun _ m => Or.inl m, fun hgt => by omega⟩
            · have hb : Nat.ble (Nat.add ell s) 18 = false := by
                cases hc : Nat.ble (Nat.add ell s) 18 with
                | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hes
              rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
              by_cases hcan : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)
              · have hcb : (Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 4 cjLim)) = true := by
                  cases hcan with
                  | inl hl => simp [Nat.blt, Nat.ble_eq_true_of_le hl]
                  | inr hr => simp [hr.1, Nat.ble_eq_true_of_le hr.2]
                rw [hcb] at h1; simp only [↓reduceIte] at h1
                by_cases hs9 : ell + s - 18 ≤ 9
                · have hbs9 : Nat.ble (Nat.sub (Nat.add ell s) 18) 9 = true := Nat.ble_eq_true_of_le hs9
                  rw [hbs9] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
                  have he1 : ell - 1 < 15 := by omega
                  have ⟨_, hnp, hnlt⟩ := compose36_isPerm9 hf.1 (negStep_isPerm9 ⟨ell - 1, he1⟩)
                  have hfi : FrameInv ⟨compose36 nu (negStep (ell - 1)),
                      Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (ell * 6 - 2) 36)),
                      depth + 1, 0, ell + s - 18, 15⟩ :=
                    ⟨hnp, hnlt, stkInv_push hf.2.2.1 hf.1 hf.2.1 (by omega),
                     Nat.zero_le 2, Nat.le_trans hs9 (by decide), Nat.le_refl 15⟩
                  refine ⟨fun _ m => List.mem_cons_of_mem _ m, ?_, fun _ _ => ⟨hs9, List.mem_cons_self⟩⟩
                  intro f mf
                  cases List.mem_cons.mp mf with
                  | inl heq => subst heq; exact Or.inr hfi
                  | inr hm => exact Or.inl hm
                · have hbs9 : Nat.ble (Nat.sub (Nat.add ell s) 18) 9 = false := by
                    cases hc : Nat.ble (Nat.sub (Nat.add ell s) 18) 9 with
                    | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hs9
                  rw [hbs9] at h1; simp at h1
              · have hcb : (Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 4 cjLim)) = false := by
                  cases hc : (Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 4 cjLim)) with
                  | false => rfl
                  | true =>
                    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
                    cases hc with
                    | inl hl => exact absurd (Or.inl (Nat.le_of_ble_eq_true hl)) hcan
                    | inr hr => exact absurd (Or.inr ⟨Nat.eq_of_beq_eq_true hr.1, Nat.le_of_ble_eq_true hr.2⟩) hcan
                rw [hcb] at h1; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1; subst h1
                exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ hc => absurd hc hcan⟩
          have hpos_info : (∀ f ∈ acc1, f ∈ acc2) ∧ (∀ f ∈ acc2, f ∈ acc1 ∨ FrameInv f) ∧
              ((ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) →
                ell + s - 9 ≤ 17 ∧
                ⟨compose36 nu (posStep (ell - 1)),
                 Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (ell * 6 - 1) 36)),
                 depth + 1, bokType9 ell, ell + s - 9, 14⟩ ∈ acc2) := by
            by_cases hcan : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)
            · have hcb : (Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 5 cjLim)) = true := by
                cases hcan with
                | inl hl => simp [Nat.blt, Nat.ble_eq_true_of_le hl]
                | inr hr => simp [hr.1, Nat.ble_eq_true_of_le hr.2]
              rw [hcb] at h2; simp only [↓reduceIte] at h2
              by_cases hs17 : ell + s - 9 ≤ 17
              · have hbs17 : Nat.ble (Nat.sub (Nat.add ell s) 9) 17 = true := Nat.ble_eq_true_of_le hs17
                rw [hbs17] at h2; simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
                have he1 : ell - 1 < 15 := by omega
                have ⟨_, hpp, hplt⟩ := compose36_isPerm9 hf.1 (posStep_isPerm9 ⟨ell - 1, he1⟩)
                have hbt : bokType ell = bokType9 ell := bokType_eq_macro ell
                have hfi : FrameInv ⟨compose36 nu (posStep (ell - 1)),
                    Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft (ell * 6 - 1) 36)),
                    depth + 1, bokType9 ell, ell + s - 9, 14⟩ :=
                  ⟨hpp, hplt, stkInv_push hf.2.2.1 hf.1 hf.2.1 (by omega),
                   bokStep9_type_le_two ell, hs17, Nat.le_succ 14⟩
                refine ⟨fun _ m => List.mem_cons_of_mem _ m, ?_, fun _ => ⟨hs17, by rw [hbt]; exact List.mem_cons_self⟩⟩
                intro f mf
                cases List.mem_cons.mp mf with
                | inl heq => subst heq; rw [hbt]; exact Or.inr hfi
                | inr hm => exact Or.inl hm
              · have hbs17 : Nat.ble (Nat.sub (Nat.add ell s) 9) 17 = false := by
                  cases hc : Nat.ble (Nat.sub (Nat.add ell s) 9) 17 with
                  | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hs17
                rw [hbs17] at h2; simp at h2
            · have hcb : (Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 5 cjLim)) = false := by
                cases hc : (Nat.blt (Nat.sub ell 1) ckLim || (Nat.beq (Nat.sub ell 1) ckLim && Nat.ble 5 cjLim)) with
                | false => rfl
                | true =>
                  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
                  cases hc with
                  | inl hl => exact absurd (Or.inl (Nat.le_of_ble_eq_true hl)) hcan
                  | inr hr => exact absurd (Or.inr ⟨Nat.eq_of_beq_eq_true hr.1, Nat.le_of_ble_eq_true hr.2⟩) hcan
              rw [hcb] at h2; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2; subst h2
              exact ⟨fun _ m => m, fun _ m => Or.inl m, fun hc => absurd hc hcan⟩
          refine ⟨fun f mf => hsub_r f (hpos_info.1 f (hneg_info.1 f mf)), ?_, ?_⟩
          · intro f mf
            cases hinv_r f mf with
            | inr hfi => exact Or.inr hfi
            | inl m2 =>
              cases hpos_info.2.1 f m2 with
              | inr hfi => exact Or.inr hfi
              | inl m1 => exact hneg_info.2.1 f m1
          · intro e h1e h2e hnb
            by_cases he : e = ell
            · subst he
              exact ⟨fun hc => let ⟨hs, hm⟩ := hpos_info.2.2 hc; ⟨hs, hsub_r _ hm⟩,
                     fun hgt hc => let ⟨hs, hm⟩ := hneg_info.2.2 hgt hc; ⟨hs, hsub_r _ (hpos_info.1 _ hm)⟩⟩
            · exact hcov_r e (by show ell + 1 ≤ e; omega) (by show e < ell + 1 + cnt; omega) hnb

/-- **Master Pure-Kernel Soundness Theorem**: if `checkLoop n cur rem rest todo = true` and every
initial frame satisfies `FrameInv`, then EVERY frame in `todo` satisfies `TreeSound`! -/
theorem checkLoop_sound :
    ∀ (n cur rem : Nat) (rest : List Nat) (todo : List Frame),
      checkLoop n cur rem rest todo = true →
      (∀ f ∈ todo, FrameInv f) →
      ∀ f ∈ todo, TreeSound f.nu f.stk f.depth f.lt f.s f.maxA
  | 0, _, _, _, [], _, _, _, hf => nomatch hf
  | 0, _, _, _, _ :: _, h, _, _, _ => by unfold checkLoop at h; cases h
  | _ + 1, _, _, _, [], _, _, _, hf => nomatch hf
  | n + 1, cur, rem, rest, f :: todo, h, hinv, g0, hg0 => by
    suffices hgoal : ∀ g ∈ f :: todo, TreeSound g.nu g.stk g.depth g.lt g.s g.maxA from hgoal g0 hg0
    unfold checkLoop at h
    dsimp only at h
    have hfInv : FrameInv f := hinv f List.mem_cons_self
    have htodoInv : ∀ g ∈ todo, FrameInv g := fun g mg => hinv g (List.mem_cons_of_mem _ mg)
    let rd :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let w := rd.1
    let cur' := rd.2.1
    let rem' := rd.2.2.1
    let rest' := rd.2.2.2
    let ck := Nat.land w 15
    let lo := if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s
    have hlo_iff : ∀ ell, 1 ≤ ell → (lo ≤ ell ↔ 9 < ell + f.s) := by
      intro ell hell; dsimp only [lo]
      by_cases hs : 9 ≤ f.s
      · simp [Nat.ble_eq_true_of_le hs]; omega
      · have hbf : Nat.ble 9 f.s = false := by
          cases hc : Nat.ble 9 f.s with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hs
        simp [hbf]; omega
    have build_sound :
        ∀ (ckLim cjLim : Nat), cjLim ≤ 6 →
          (13 ≤ f.s → 6 * ckLim + cjLim ≤ 6 * (26 - f.s)) →
          (ckLim < f.maxA → cjLim < 6 ∧ inStk f.stk f.depth (cellRowKey f.nu ckLim cjLim)) →
          (ckLim + 1 + f.s ≤ 27 ∨ cjLim < 3 ∨ isBB f.lt (ckLim + 1) = true ∨ 5 ≤ cjLim) →
          let hi0 := if Nat.ble 4 cjLim then Nat.add ckLim 1 else ckLim
          let hi := if Nat.blt f.maxA hi0 then f.maxA else hi0
          (if Nat.blt hi lo then checkLoop n cur' rem' rest' todo
           else match pushRange f.nu f.stk f.depth f.lt f.s ckLim cjLim (Nat.sub (Nat.add hi 1) lo) lo todo with
             | none => false
             | some todo' => checkLoop n cur' rem' rest' todo') = true →
          ∀ g ∈ f :: todo, TreeSound g.nu g.stk g.depth g.lt g.s g.maxA := by
      intro ckLim cjLim hcj_le hq3 hcoll ht4
      dsimp only
      intro hbranch
      have hhi_def :
          ∀ ell, 1 ≤ ell → ell ≤ f.maxA → 9 < ell + f.s →
            (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) →
            lo ≤ ell ∧ ell ≤ (if Nat.blt f.maxA (if Nat.ble 4 cjLim then ckLim + 1 else ckLim)
                              then f.maxA else (if Nat.ble 4 cjLim then ckLim + 1 else ckLim)) := by
        intro ell h1 h2 hgt hc
        refine ⟨(hlo_iff ell h1).mpr hgt, ?_⟩
        by_cases h4 : 4 ≤ cjLim
        · have hb4 : Nat.ble 4 cjLim = true := Nat.ble_eq_true_of_le h4
          rw [hb4]; simp only [↓reduceIte]
          by_cases hm : f.maxA < ckLim + 1
          · simp [Nat.blt, Nat.ble_eq_true_of_le hm]; exact h2
          · have hbm : Nat.blt f.maxA (ckLim + 1) = false := by
              cases hb : Nat.blt f.maxA (ckLim + 1) with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) hm
            simp [hbm]; omega
        · have hb4 : Nat.ble 4 cjLim = false := by
            cases hb : Nat.ble 4 cjLim with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) h4
          rw [hb4]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hm : f.maxA < ckLim
          · simp [Nat.blt, Nat.ble_eq_true_of_le hm]; exact h2
          · have hbm : Nat.blt f.maxA ckLim = false := by
              cases hb : Nat.blt f.maxA ckLim with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) hm
            simp [hbm]; omega
      let hi := if Nat.blt f.maxA (if Nat.ble 4 cjLim then ckLim + 1 else ckLim)
                then f.maxA else (if Nat.ble 4 cjLim then ckLim + 1 else ckLim)
      have hts_f_of :
          (∀ ell, lo ≤ ell → ell ≤ hi → bokStep9 f.lt ell ≠ none →
            ((ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) →
              ell + f.s - 9 ≤ 17 ∧
              TreeSound (compose36 f.nu (posStep (ell - 1)))
                (Nat.lor (Nat.shiftLeft f.stk 43) (Nat.lor f.nu (Nat.shiftLeft (ell * 6 - 1) 36)))
                (f.depth + 1) (bokType9 ell) (ell + f.s - 9) 14) ∧
            (18 < ell + f.s → (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) →
              ell + f.s - 18 ≤ 9 ∧
              TreeSound (compose36 f.nu (negStep (ell - 1)))
                (Nat.lor (Nat.shiftLeft f.stk 43) (Nat.lor f.nu (Nat.shiftLeft (ell * 6 - 2) 36)))
                (f.depth + 1) 0 (ell + f.s - 18) 15)) →
          TreeSound f.nu f.stk f.depth f.lt f.s f.maxA := by
        intro hch
        refine TreeSound.mk ckLim cjLim hcj_le hq3 hcoll ?_ ?_ ?_ ?_
        · intro ell h1 h2 hnb
          by_cases hle9 : ell + f.s ≤ 9
          · exact Or.inl hle9
          · by_cases hpc : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)
            · have hpc4 : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim) := by omega
              have ⟨hlo, hhi⟩ := hhi_def ell h1 h2 (by omega) hpc4
              exact Or.inr (Or.inl ⟨hpc, ((hch ell hlo hhi hnb).1 hpc).1⟩)
            · refine Or.inr (Or.inr ⟨hpc, ?_⟩)
              by_cases hl : ell - 1 < ckLim
              · exact Or.inr (Or.inl hl)
              · by_cases he : ell - 1 = ckLim
                · have hce : ell = ckLim + 1 := by omega
                  rw [hce] at hnb ⊢
                  rcases ht4 with h27 | hc3 | hbbt | hc5
                  · exact Or.inl h27
                  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hc3⟩))
                  · exact absurd ((isBB_iff_bokStep_none f.lt (ckLim + 1)).mp hbbt) hnb
                  · rw [hce] at hpc; exact absurd (Or.inr ⟨rfl, hc5⟩) hpc
                · exact Or.inr (Or.inr (Or.inr (by omega)))
        · intro ell h1 h2 hnb hpc hgt
          have hpc4 : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim) := by omega
          have ⟨hlo, hhi⟩ := hhi_def ell h1 h2 hgt hpc4
          exact ((hch ell hlo hhi hnb).1 hpc).2
        · intro ell h1 h2 hnb
          by_cases hle18 : ell + f.s ≤ 18
          · exact Or.inl hle18
          · by_cases hnc : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)
            · have ⟨hlo, hhi⟩ := hhi_def ell h1 h2 (by omega) hnc
              exact Or.inr (Or.inl ⟨hnc, ((hch ell hlo hhi hnb).2 (by omega) hnc).1⟩)
            · refine Or.inr (Or.inr ⟨hnc, ?_⟩)
              by_cases hl : ell - 1 < ckLim
              · exact Or.inr (Or.inl hl)
              · by_cases he : ell - 1 = ckLim
                · have hce : ell = ckLim + 1 := by omega
                  rw [hce] at hnb ⊢
                  rcases ht4 with h27 | hc3 | hbbt | hc5
                  · exact Or.inl h27
                  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hc3⟩))
                  · exact absurd ((isBB_iff_bokStep_none f.lt (ckLim + 1)).mp hbbt) hnb
                  · rw [hce] at hnc; exact absurd (Or.inr ⟨rfl, by omega⟩) hnc
                · exact Or.inr (Or.inr (Or.inr (by omega)))
        · intro ell h1 h2 hnb hnc hgt
          have ⟨hlo, hhi⟩ := hhi_def ell h1 h2 (by omega) hnc
          exact ((hch ell hlo hhi hnb).2 hgt hnc).2
      change (if Nat.blt hi lo then checkLoop n cur' rem' rest' todo
              else match pushRange f.nu f.stk f.depth f.lt f.s ckLim cjLim (Nat.sub (Nat.add hi 1) lo) lo todo with
                | none => false
                | some todo' => checkLoop n cur' rem' rest' todo') = true at hbranch
      by_cases hhl : hi < lo
      · have hbhl : Nat.blt hi lo = true := Nat.ble_eq_true_of_le hhl
        rw [ite_eq_left hbhl] at hbranch
        have htodoS := checkLoop_sound n cur' rem' rest' todo hbranch htodoInv
        intro g mg
        cases List.mem_cons.mp mg with
        | inl heq => subst heq; exact hts_f_of (fun ell hlo hhi => by omega)
        | inr hm => exact htodoS g hm
      · have hbhl : Nat.blt hi lo = false := by
          cases hb : Nat.blt hi lo with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) hhl
        rw [ite_eq_right (by rw [hbhl]; decide)] at hbranch
        cases hpr : pushRange f.nu f.stk f.depth f.lt f.s ckLim cjLim (Nat.sub (Nat.add hi 1) lo) lo todo with
        | none => rw [hpr] at hbranch; cases hbranch
        | some todo' =>
          rw [hpr] at hbranch
          have hhi_le_15 : hi ≤ 15 := by
            dsimp only [hi]
            by_cases hm : f.maxA < (if Nat.ble 4 cjLim then ckLim + 1 else ckLim)
            · have hbm : Nat.blt f.maxA (if Nat.ble 4 cjLim then ckLim + 1 else ckLim) = true :=
                Nat.ble_eq_true_of_le hm
              rw [ite_eq_left hbm]; exact hfInv.2.2.2.2.2
            · have hbm : Nat.blt f.maxA (if Nat.ble 4 cjLim then ckLim + 1 else ckLim) = false := by
                cases hb : Nat.blt f.maxA (if Nat.ble 4 cjLim then ckLim + 1 else ckLim) with
                | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) hm
              rw [ite_eq_right (by rw [hbm]; decide)]
              have hle_maxA : (if Nat.ble 4 cjLim then ckLim + 1 else ckLim) ≤ f.maxA := by
                have := Nat.not_lt.mp hm; exact this
              exact Nat.le_trans hle_maxA hfInv.2.2.2.2.2
          have hlo_pos : 1 ≤ lo := by
            dsimp only [lo]; by_cases hs : 9 ≤ f.s
            · simp [Nat.ble_eq_true_of_le hs]
            · have hbf : Nat.ble 9 f.s = false := by
                cases hc : Nat.ble 9 f.s with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hs
              simp [hbf]; omega
          have hbound : lo + (hi + 1 - lo) ≤ 16 := by omega
          have hf15 : FrameInv ⟨f.nu, f.stk, f.depth, f.lt, f.s, 15⟩ :=
            ⟨hfInv.1, hfInv.2.1, hfInv.2.2.1, hfInv.2.2.2.1, hfInv.2.2.2.2.1, Nat.le_refl 15⟩
          have ⟨hsub, hinv_pr, hcov⟩ := pushRange_spec hf15
            (Nat.sub (Nat.add hi 1) lo) lo todo todo' hbound hpr
          have htodo'Inv : ∀ g ∈ todo', FrameInv g := fun g mg =>
            (hinv_pr g mg).elim (htodoInv g) id
          have htodo'S := checkLoop_sound n cur' rem' rest' todo' hbranch htodo'Inv
          intro g mg
          cases List.mem_cons.mp mg with
          | inl heq =>
            subst heq
            refine hts_f_of ?_
            intro ell hlo hhi hnb
            have ⟨hp_spec, hn_spec⟩ := hcov ell hlo (by show ell < lo + (hi + 1 - lo); omega) hnb
            exact ⟨fun hpc => let ⟨hs', hm'⟩ := hp_spec hpc; ⟨hs', htodo'S _ hm'⟩,
                   fun hgt hnc => let ⟨hs', hm'⟩ := hn_spec hgt hnc; ⟨hs', htodo'S _ hm'⟩⟩
          | inr hm => exact htodo'S g (hsub g hm)
    by_cases hck15 : ck = 15
    · have hb15t : Nat.beq ck 15 = true := by rw [hck15]; decide
      change (if Nat.beq ck 15 then (if Nat.blt f.s 13 then _ else false) else _) = true at h
      rw [ite_eq_left hb15t] at h
      by_cases hs13 : f.s < 13
      · have hbs13 : Nat.blt f.s 13 = true := Nat.ble_eq_true_of_le hs13
        rw [ite_eq_left hbs13] at h
        have hhi_eq : (if f.maxA.blt (if Nat.ble 4 6 then f.maxA.add 1 else f.maxA) = true
                       then f.maxA else if Nat.ble 4 6 then f.maxA.add 1 else f.maxA) = f.maxA := by
          have h46 : Nat.ble 4 6 = true := by decide
          have hlt : f.maxA.blt (f.maxA.add 1) = true := Nat.ble_eq_true_of_le (Nat.lt_succ_self f.maxA)
          rw [h46, ite_eq_left rfl, ite_eq_left hlt]
        refine build_sound f.maxA 6 (by omega) (fun h13 => by omega)
          (fun hlt => absurd hlt (Nat.lt_irrefl _))
          (Or.inr (Or.inr (Or.inr (by omega)))) ?_
        rwa [hhi_eq]
      · have hbs13 : Nat.blt f.s 13 = false := by
          cases hb : Nat.blt f.s 13 with
          | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) hs13
        rw [ite_eq_right (by rw [hbs13]; decide)] at h; cases h
    · have hb15 : Nat.beq ck 15 = false := by
        cases hb : Nat.beq ck 15 with
        | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hck15
      change (if Nat.beq ck 15 then _ else _) = true at h
      rw [ite_eq_right (by rw [hb15]; decide)] at h
      let cj := Nat.land (Nat.shiftRight w 4) 7
      let akaj := Nat.land (Nat.shiftRight w 7) 127
      let adm1 := Nat.land (Nat.shiftRight w 14) 31
      let rh := Nat.land (Nat.shiftRight w 19) 3
      let entry := stkEntry f.stk adm1
      let ancLim := Nat.shiftRight entry 36
      let nuAnc := Nat.land entry 0xfffffffff
      change (if (Nat.blt ck f.maxA && Nat.blt cj 6 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim &&
          rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul ck 6) cj)))
                  (compose36 nuAnc (rtGPow akaj)) rh) then _ else false) = true at h
      by_cases hcond : (Nat.blt ck f.maxA && Nat.blt cj 6 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim &&
          rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul ck 6) cj)))
                  (compose36 nuAnc (rtGPow akaj)) rh) = true
      · rw [ite_eq_left hcond] at h
        simp only [Bool.and_eq_true] at hcond
        have hck_lt : ck < f.maxA := Nat.le_of_ble_eq_true hcond.1.1.1.1
        have hcj_lt : cj < 6 := Nat.le_of_ble_eq_true hcond.1.1.1.2
        have hadm1_lt : adm1 < f.depth := Nat.le_of_ble_eq_true hcond.1.1.2
        have hakaj_lt : akaj < ancLim := Nat.le_of_ble_eq_true hcond.1.2
        have hrow := hcond.2
        have ⟨hnuAnc_perm, hancLim_le⟩ := hfInv.2.2.1 adm1 hadm1_lt
        have hckcj_lt : ck * 6 + cj < 90 := by have := hfInv.2.2.2.2.2; omega
        have hakaj_90 : akaj < 90 := by dsimp only [ancLim, entry] at hakaj_lt; omega
        have hrh_lt : rh < 4 := by
          dsimp only [rh]; change (w >>> 19) &&& (2 ^ 2 - 1) < 4
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have hrow_eq := rowEq36_sound hfInv.1 hnuAnc_perm hckcj_lt hakaj_90 hrh_lt hrow
        have hdiv : (ck * 6 + cj) / 6 = ck := by omega
        have hmod : (ck * 6 + cj) % 6 = cj := by omega
        rw [hdiv, hmod] at hrow_eq
        have hin : inStk f.stk f.depth (cellRowKey f.nu ck cj) :=
          ⟨adm1, hadm1_lt, akaj, hakaj_lt, hrow_eq.symm⟩
        by_cases ht4 : ((if Nat.ble (Nat.add (Nat.add ck 1) f.s) 27 || Nat.blt cj 3 || isBB f.lt (Nat.add ck 1)
                         then true else Nat.ble 5 cj) &&
                        (if Nat.blt f.s 13 then true
                         else Nat.ble (Nat.add (Nat.mul ck 6) cj) (Nat.mul (Nat.sub 26 f.s) 6))) = true
        · rw [ite_eq_left ht4] at h
          simp only [Bool.and_eq_true] at ht4
          have hq3b := ht4.2
          have ht4 := ht4.1
          have hq3_prop : 13 ≤ f.s → 6 * ck + cj ≤ 6 * (26 - f.s) := by
            intro hs13
            have hbs13 : Nat.blt f.s 13 = false := by
              cases hb : Nat.blt f.s 13 with
              | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
            rw [ite_eq_right (by rw [hbs13]; decide)] at hq3b
            have hle := Nat.le_of_ble_eq_true hq3b
            change ck * 6 + cj ≤ (26 - f.s) * 6 at hle
            omega
          have ht4_disj : ck + 1 + f.s ≤ 27 ∨ cj < 3 ∨ isBB f.lt (ck + 1) = true ∨ 5 ≤ cj := by
            by_cases hc : (Nat.ble (Nat.add (Nat.add ck 1) f.s) 27 || Nat.blt cj 3 || isBB f.lt (Nat.add ck 1)) = true
            · simp only [Bool.or_eq_true] at hc
              rcases hc with (h27 | hc3) | hbb
              · exact Or.inl (Nat.le_of_ble_eq_true h27)
              · exact Or.inr (Or.inl (Nat.le_of_ble_eq_true hc3))
              · exact Or.inr (Or.inr (Or.inl hbb))
            · rw [ite_eq_right hc] at ht4
              exact Or.inr (Or.inr (Or.inr (Nat.le_of_ble_eq_true ht4)))
          exact build_sound ck cj (by omega) hq3_prop (fun _ => ⟨hcj_lt, hin⟩) ht4_disj h
        · rw [ite_eq_right ht4] at h; cases h
      · rw [ite_eq_right hcond] at h; cases h

end Superperm.SmallN.N9HomCore
