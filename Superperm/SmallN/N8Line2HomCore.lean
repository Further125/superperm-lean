/-!
# `n = 8` (`s = 7`) Packed 32-Bit Macro-Walk Algebra & Witness-Tree Verifier Core (`N8Line2HomCore`)

Pure core Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, zero Mathlib imports,
axioms `⊆ {propext, Classical.choice, Quot.sound}`) formalization of:

1. Exact `n = 8` (`s = 7`) Jung macro-walk generators `g8, h8, gh8, gh28, gh38` (`ord(g8) = 10`)
   and the `5` row templates `rowTmpl8` of length `8`, proved bijective (`isPerm8 = true`) and
   satisfying exact composition identities `gh8 = g8 ∘ h8`, `gh28 = gh8 ∘ h8`, `gh38 = gh28 ∘ h8`.
2. Packed 32-bit permutation arithmetic (`compose32`, `get8`, `unpack8`, `rtGPow8`, `posStep8`,
   `negStep8`, `idPerm32 = 0x76543210`) proved exact against list-level `compose8` / `gPow8` /
   `rowTmpl8` via `decide +kernel`.
3. Left-invariance of `rowKey8` under arbitrary `nu0 ∈ S_8` (`rowKey8_left_inv`) and exact
   7-nibble cyclic rotation collision check (`rowEq32_sound`).
4. Pure-kernel 1-step `pos`/`neg` collision ban witnesses (`pos_forb_lt3`, `pos_forb_ge3`,
   `neg_forb_lt7`, `neg_forb_7`, `neg_forb_ge8`), proving e.g. that `pos(3..10)` forbids any
   subsequent `ell ≥ 3`.
5. Packed 38-bit ancestor-stack verifier `checkLoop8` and inductive soundness theorem
   `checkLoop8_sound` (`TreeSound8`) for `score8_21_47` (`11 * ell - 21 * endC`), ready to
   verify any compressed `n = 8` witness tree or DAG.

## Empirical `n = 8` Line 2 Tree Diagnostics (`score8 = 47 * sum - 21 * len ≥ -321`)
- Unpruned `ROOT-H` `pos/neg` tree (`s' = max(0, s + 11*ell - 21*endC)`):
  `5,249,644` nodes (`max_s = 185`, `max_m0 = 205`, `max_t3 = 143`, `max_depth = 27`, `~31.5 MB`).
  Bottom-up bisimulation quotient: `623,899` states (`8.4×` compression).
- `[0]`-rooted `pos/neg` macro tree (`j0 ∈ {0, 3}`):
  `3,869,183 + 1,560,694 = 5,429,877` nodes (`max_s = 175`, `max_m0 = 195`, `max_t3 = 133`).
- `[0, 0]`-rooted `pos/neg` macro tree (`j0 = 0` forced):
  `3,217,117` nodes (`max_s = 175`, `max_m0 = 195`, `max_t3 = 133`).
- Full `[2, 0^4]`-rooted `d = 1..6` piece/macro search (`UnitRule`, `zrun ≤ 5`):
  `> 20,000,000` nodes, reaching sharp `max_s = 216` (`-105 - 216 = -321`, exact!).
-/

namespace Superperm.SmallN.N8Line2HomCore

/-! ## 1. Exact `n = 8` (`s = 7`) Generators, Row Templates & Canonicalization -/

def compose8 (a b : List Nat) : List Nat :=
  b.map (fun x => a.getD x 0)

def id8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def g8 : List Nat := [0, 7, 5, 6, 2, 1, 3, 4]
def h8 : List Nat := [0, 1, 7, 2, 3, 4, 5, 6]
def gh8 : List Nat := [0, 7, 4, 5, 6, 2, 1, 3]
def gh28 : List Nat := [0, 7, 3, 4, 5, 6, 2, 1]
def gh38 : List Nat := [0, 7, 1, 3, 4, 5, 6, 2]

/-- Decidable check that `p` is a permutation of `0..7`. -/
def isPerm8 (p : List Nat) : Bool :=
  p.length == 8 && (List.range 8).all (fun i => p.contains i)

theorem gh8_eq_compose : compose8 g8 h8 = gh8 := by decide
theorem gh28_eq_compose : compose8 gh8 h8 = gh28 := by decide
theorem gh38_eq_compose : compose8 gh28 h8 = gh38 := by decide

theorem generators8_are_perms :
    isPerm8 id8 = true ∧ isPerm8 g8 = true ∧ isPerm8 h8 = true ∧
    isPerm8 gh8 = true ∧ isPerm8 gh28 = true ∧ isPerm8 gh38 = true := by
  decide

/-- The `5 = s - 2` exact row templates for `n = 8` (`s = 7`). -/
def rowTmpl8 : List (List Nat) :=
  [ [3, 4, 5, 6, 7, 2, 1, 0]
  , [1, 3, 4, 5, 6, 2, 7, 0]
  , [3, 4, 5, 6, 2, 1, 7, 0]
  , [4, 5, 6, 2, 1, 3, 7, 0]
  , [5, 6, 2, 1, 3, 4, 7, 0] ]

theorem rowTmpl8_count : rowTmpl8.length = 5 := by decide
theorem rowTmpl8_all_perms : rowTmpl8.all isPerm8 = true := by decide

/-- Cyclic rotation of a list prefix by `ix` positions. -/
def rotPrefix (hd : List Nat) (ix : Nat) : List Nat :=
  hd.drop ix ++ hd.take ix

def argMinAux (bestIdx bestVal idx : Nat) : List Nat → Nat
  | [] => bestIdx
  | x :: xs =>
    if x < bestVal then argMinAux idx x (idx + 1) xs
    else argMinAux bestIdx bestVal (idx + 1) xs

def argMin : List Nat → Nat
  | [] => 0
  | x :: xs => argMinAux 0 x 1 xs

abbrev RowKey8 := Nat × List Nat

/-- Canonical row key for `n = 8`: `(fixed last symbol, min-rotated length-7 prefix)`. -/
def rowKey8 (nu : List Nat) (rt : List Nat) : RowKey8 :=
  let nb := compose8 nu rt
  let hd := nb.take 7
  let ix := argMin hd
  (nb.getD 7 0, rotPrefix hd ix)

theorem rotPrefix_length (hd : List Nat) (ix : Nat) :
    (rotPrefix hd ix).length = hd.length := by
  unfold rotPrefix
  rw [List.length_append, List.length_drop, List.length_take]
  omega

def gPow8 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | k + 1 => compose8 (gPow8 k) g8

theorem gPow8_10 : gPow8 10 = id8 := by decide

/-! ## 2. Packed 32-Bit Permutation Tables & Operations (`n = 8`) -/

def rtTbl8 : Nat := 0x176543201654327015432760143276505413276051327640532764105276413057641320275641302564137026413750241375602137564041237560423756104375612047561230456123707546123074612350761235407123546072354610127354601735462013546270154627301462735054162730516273405627341052734160573416202753416025341670234167502416753021675340412675304267531046753120475312604531267075431260743126507312654071265430726543101276543
def posTbl8 : Nat := 0x65432710327641506413752037561240612354703546271062734150341675206753124031265470
def negTbl8 : Nat := 0x54327610276413504137562075612340123546705462731027341650416753207531264012654370
def idPerm32 : Nat := 0x76543210

@[inline] def get8 (p i : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.shiftLeft i 2)) 15

def compose32 (a b : Nat) : Nat :=
  Nat.lor (get8 a (Nat.land b 15))
  (Nat.lor (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 4) 15)) 4)
  (Nat.lor (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 8) 15)) 8)
  (Nat.lor (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 12) 15)) 12)
  (Nat.lor (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 16) 15)) 16)
  (Nat.lor (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 20) 15)) 20)
  (Nat.lor (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 24) 15)) 24)
           (Nat.shiftLeft (get8 a (Nat.land (Nat.shiftRight b 28) 15)) 28)))))))

@[inline] def rtGPow8 (idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight rtTbl8 (Nat.mul idx 32)) 0xffffffff

@[inline] def posStep8 (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight posTbl8 (Nat.mul k 32)) 0xffffffff

@[inline] def negStep8 (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight negTbl8 (Nat.mul k 32)) 0xffffffff

/-- Exact 7-nibble cyclic rotation equality on packed 32-bit permutations (`r < 7`). -/
def rowEq32 (cb ab r : Nat) : Bool :=
  Nat.beq (Nat.shiftRight cb 28) (Nat.shiftRight ab 28) &&
  let chd := Nat.land cb 0xfffffff
  let ahd := Nat.land ab 0xfffffff
  let sh := Nat.shiftLeft r 2
  Nat.beq (Nat.land (Nat.lor (Nat.shiftRight chd sh) (Nat.shiftLeft chd (Nat.sub 28 sh))) 0xfffffff) ahd

def unpack8 (p : Nat) : List Nat :=
  [get8 p 0, get8 p 1, get8 p 2, get8 p 3, get8 p 4, get8 p 5, get8 p 6, get8 p 7]

theorem idPerm32_unpack : unpack8 idPerm32 = gPow8 0 := by decide +kernel
theorem idPerm32_isPerm8 : isPerm8 (unpack8 idPerm32) = true := by decide +kernel
theorem idPerm32_lt : idPerm32 < 2 ^ 32 := by decide +kernel

theorem posStep8_eq_macro :
    ∀ k : Fin 10, unpack8 (posStep8 k.val) = compose8 (gPow8 k.val) gh8 := by
  decide +kernel

theorem negStep8_eq_macro :
    ∀ k : Fin 10, unpack8 (negStep8 k.val) = compose8 (gPow8 k.val) gh28 := by
  decide +kernel

theorem rtGPow8_eq_macro :
    ∀ idx : Fin 50,
      unpack8 (rtGPow8 idx.val) =
        compose8 (gPow8 (idx.val / 5)) (rowTmpl8.getD (idx.val % 5) []) := by
  decide +kernel

theorem posStep8_lt : ∀ k : Fin 10, posStep8 k.val < 2 ^ 32 := by decide +kernel
theorem negStep8_lt : ∀ k : Fin 10, negStep8 k.val < 2 ^ 32 := by decide +kernel
theorem rtGPow8_lt : ∀ idx : Fin 50, rtGPow8 idx.val < 2 ^ 32 := by decide +kernel

theorem posStep8_isPerm8 : ∀ k : Fin 10, isPerm8 (unpack8 (posStep8 k.val)) = true := by decide +kernel
theorem negStep8_isPerm8 : ∀ k : Fin 10, isPerm8 (unpack8 (negStep8 k.val)) = true := by decide +kernel
theorem rtGPow8_isPerm8 : ∀ idx : Fin 50, isPerm8 (unpack8 (rtGPow8 idx.val)) = true := by decide +kernel

/-! ## 3. Exact 1-Step `pos`/`neg` Collision Ban Witnesses (`decide +kernel`) -/

/-- `pos(1..2)` collides at `idx2 = 46` (`k = 9, j = 1`), banning `ell2 = 10` (`endC ≤ 3`). -/
theorem rowEq32_pos_forb_lt3 :
    ∀ e : Fin 2,
      rowEq32 (compose32 (posStep8 e.val) (rtGPow8 46))
              (compose32 idPerm32 (rtGPow8 (5 * e.val))) 2 = true := by
  decide +kernel

/-- `pos(3..10)` collides at `idx2 = 9` (`k = 1, j = 4`), banning all `ell2 ≥ 3` (`endC ≤ 3`). -/
theorem rowEq32_pos_forb_ge3 :
    ∀ e : Fin 8,
      rowEq32 (compose32 (posStep8 (e.val + 2)) (rtGPow8 9))
              (compose32 idPerm32 (rtGPow8 (5 * e.val + 1))) 2 = true := by
  decide +kernel

/-- `neg(1..6)` collides at `idx2 = 47` (`k = 9, j = 2`), banning `ell2 = 10` (`endC ≤ 2`). -/
theorem rowEq32_neg_forb_lt7 :
    ∀ e : Fin 6,
      rowEq32 (compose32 (negStep8 e.val) (rtGPow8 47))
              (compose32 idPerm32 (rtGPow8 (5 * e.val))) 2 = true := by
  decide +kernel

/-- `neg(7)` collides at `idx2 = 33` (`k = 6, j = 3`), banning `ell2 ≥ 8` (`endC ≤ 3`) and `(7, endC ≤ 1)`. -/
theorem rowEq32_neg_forb_7 :
    rowEq32 (compose32 (negStep8 6) (rtGPow8 33))
            (compose32 idPerm32 (rtGPow8 0)) 0 = true := by
  decide +kernel

/-- `neg(8..10)` collides at `idx2 = 30` (`k = 6, j = 0`), banning all `ell2 ≥ 7` (`endC ≤ 3`). -/
theorem rowEq32_neg_forb_ge8 :
    ∀ e : Fin 3,
      rowEq32 (compose32 (negStep8 (e.val + 7)) (rtGPow8 30))
              (compose32 idPerm32 (rtGPow8 (5 * e.val + 2))) 5 = true := by
  decide +kernel

/-! ## 4. Bit-Level & Permutation Composition Proofs -/

theorem getD_eq_getElem_core {α : Type} (l : List α) (d : α) (i : Nat) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem get8_lt_16 (p i : Nat) : get8 p i < 16 := by
  unfold get8
  change (p >>> (i <<< 2)) &&& 15 < 16
  have h15 : (15 : Nat) = 2 ^ 4 - 1 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem get8_eq_div_mod (p i : Nat) : get8 p i = (p / 2 ^ (i * 4)) % 16 := by
  unfold get8
  change (p >>> (i <<< 2)) &&& (2 ^ 4 - 1) = (p / 2 ^ (i * 4)) % 16
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

theorem lor_shl_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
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
      obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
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

theorem mod_two_pow_or (x y k : Nat) :
    (x ||| y) % 2 ^ k = (x % 2 ^ k) ||| (y % 2 ^ k) := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_or_distrib_right,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

theorem step_lor_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  have h := lor_shl_eq_add a b k ha
  change (a ||| (b <<< k)) = a + b * 2 ^ k at h
  rwa [Nat.shiftLeft_eq] at h

theorem nibble_pack8_eq (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 < 16) (h1 : d1 < 16) (h2 : d2 < 16) (h3 : d3 < 16)
    (h4 : d4 < 16) (h5 : d5 < 16) (h6 : d6 < 16) (h7 : d7 < 16) :
    let p := Nat.lor d0 (Nat.lor (Nat.shiftLeft d1 4) (Nat.lor (Nat.shiftLeft d2 8)
             (Nat.lor (Nat.shiftLeft d3 12) (Nat.lor (Nat.shiftLeft d4 16)
             (Nat.lor (Nat.shiftLeft d5 20) (Nat.lor (Nat.shiftLeft d6 24)
                      (Nat.shiftLeft d7 28)))))))
    unpack8 p = [d0, d1, d2, d3, d4, d5, d6, d7] ∧ p < 2 ^ 32 := by
  dsimp only
  have hsum :
      Nat.lor d0 (Nat.lor (Nat.shiftLeft d1 4) (Nat.lor (Nat.shiftLeft d2 8)
        (Nat.lor (Nat.shiftLeft d3 12) (Nat.lor (Nat.shiftLeft d4 16)
        (Nat.lor (Nat.shiftLeft d5 20) (Nat.lor (Nat.shiftLeft d6 24)
                 (Nat.shiftLeft d7 28))))))) =
      d0 + d1 * 16 + d2 * 256 + d3 * 4096 + d4 * 65536 +
      d5 * 1048576 + d6 * 16777216 + d7 * 268435456 := by
    change (d0 ||| (d1 <<< 4 ||| (d2 <<< 8 ||| (d3 <<< 12 ||| (d4 <<< 16 |||
            (d5 <<< 20 ||| (d6 <<< 24 ||| d7 <<< 28))))))) = _
    simp only [Nat.shiftLeft_eq]
    have pack_step : ∀ (a x k : Nat), a < 16 →
        (a * 2^k) ||| (x * 2^(k + 4)) = (a + x * 16) * 2^k := by
      intro a x k ha
      rw [step_lor_add (a * 2^k) x (k + 4) (by
            have hp : 2^(k + 4) = 16 * 2^k := by rw [Nat.pow_add, Nat.mul_comm]
            rw [hp]; exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)),
          show 2^(k + 4) = 16 * 2^k by rw [Nat.pow_add, Nat.mul_comm],
          ← Nat.mul_assoc, ← Nat.add_mul]
    rw [pack_step d6 d7 24 h6]
    rw [pack_step d5 (d6 + d7 * 16) 20 h5]
    rw [pack_step d4 (d5 + (d6 + d7 * 16) * 16) 16 h4]
    rw [pack_step d3 (d4 + (d5 + (d6 + d7 * 16) * 16) * 16) 12 h3]
    rw [pack_step d2 (d3 + (d4 + (d5 + (d6 + d7 * 16) * 16) * 16) * 16) 8 h2]
    rw [pack_step d1 (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 16) * 16) * 16) * 16) * 16) 4 h1]
    have r0 := step_lor_add d0
      (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 16) * 16) * 16) * 16) * 16) * 16)
      4 h0
    rw [r0]
    simp only [Nat.add_mul, Nat.mul_assoc]
    simp only [show (2:Nat)^4 = 16 by decide, Nat.add_assoc]
  rw [hsum]
  constructor
  · unfold unpack8
    simp only [get8_eq_div_mod,
      show 2 ^ (0 * 4) = 1 by decide, show 2 ^ (1 * 4) = 16 by decide,
      show 2 ^ (2 * 4) = 256 by decide, show 2 ^ (3 * 4) = 4096 by decide,
      show 2 ^ (4 * 4) = 65536 by decide, show 2 ^ (5 * 4) = 1048576 by decide,
      show 2 ^ (6 * 4) = 16777216 by decide, show 2 ^ (7 * 4) = 268435456 by decide]
    simp only [List.cons.injEq, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [show (2:Nat)^32 = 4294967296 by decide]; omega

theorem ne_of_mem_erase_nodup {l : List Nat} (hl : l.Nodup) {a x : Nat}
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

theorem nodup_getElem_inj {l : List Nat} (hl : l.Nodup) {i j : Nat}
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

theorem getD_unpack8 (a i : Nat) (hi : i < 8) :
    (unpack8 a).getD i 0 = get8 a i := by
  unfold unpack8
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

theorem compose32_unpack (a b : Nat) (hb : ∀ i < 8, get8 b i < 8) :
    unpack8 (compose32 a b) = compose8 (unpack8 a) (unpack8 b) ∧ compose32 a b < 2 ^ 32 := by
  have hb_eq : ∀ i, Nat.land (Nat.shiftRight b (4 * i)) 15 = get8 b i := by
    intro i; unfold get8; congr 1; congr 1; change 4 * i = i <<< 2; rw [Nat.shiftLeft_eq]; omega
  have hnorm : compose32 a b =
      Nat.lor (get8 a (get8 b 0))
      (Nat.lor (Nat.shiftLeft (get8 a (get8 b 1)) 4)
      (Nat.lor (Nat.shiftLeft (get8 a (get8 b 2)) 8)
      (Nat.lor (Nat.shiftLeft (get8 a (get8 b 3)) 12)
      (Nat.lor (Nat.shiftLeft (get8 a (get8 b 4)) 16)
      (Nat.lor (Nat.shiftLeft (get8 a (get8 b 5)) 20)
      (Nat.lor (Nat.shiftLeft (get8 a (get8 b 6)) 24)
               (Nat.shiftLeft (get8 a (get8 b 7)) 28))))))) := by
    unfold compose32
    have g0 : Nat.land b 15 = get8 b 0 := by unfold get8; simp
    rw [g0, hb_eq 1, hb_eq 2, hb_eq 3, hb_eq 4, hb_eq 5, hb_eq 6, hb_eq 7]
  rw [hnorm]
  have hp := nibble_pack8_eq
    (get8 a (get8 b 0)) (get8 a (get8 b 1)) (get8 a (get8 b 2)) (get8 a (get8 b 3))
    (get8 a (get8 b 4)) (get8 a (get8 b 5)) (get8 a (get8 b 6)) (get8 a (get8 b 7))
    (get8_lt_16 a _) (get8_lt_16 a _) (get8_lt_16 a _) (get8_lt_16 a _)
    (get8_lt_16 a _) (get8_lt_16 a _) (get8_lt_16 a _) (get8_lt_16 a _)
  refine ⟨?_, hp.2⟩
  rw [hp.1]
  unfold compose8
  change _ = (unpack8 b).map (fun x => (unpack8 a).getD x 0)
  rw [show unpack8 b = [get8 b 0, get8 b 1, get8 b 2, get8 b 3, get8 b 4, get8 b 5, get8 b 6, get8 b 7] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [getD_unpack8 a (get8 b 0) (hb 0 (by omega)),
      getD_unpack8 a (get8 b 1) (hb 1 (by omega)),
      getD_unpack8 a (get8 b 2) (hb 2 (by omega)),
      getD_unpack8 a (get8 b 3) (hb 3 (by omega)),
      getD_unpack8 a (get8 b 4) (hb 4 (by omega)),
      getD_unpack8 a (get8 b 5) (hb 5 (by omega)),
      getD_unpack8 a (get8 b 6) (hb 6 (by omega)),
      getD_unpack8 a (get8 b 7) (hb 7 (by omega))]

theorem isPerm8_length {p : List Nat} (hp : isPerm8 p = true) : p.length = 8 := by
  unfold isPerm8 at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1

theorem nodup_len_le_of_subset {l r : List Nat} (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ r) :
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

theorem isPerm8_getD_lt_8 {p : List Nat} (hp : isPerm8 p = true) (i : Nat) (hi : i < 8) :
    p.getD i 0 < 8 := by
  have hlen : p.length = 8 := isPerm8_length hp
  unfold isPerm8 at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  have hall : ∀ y ∈ List.range 8, y ∈ p := fun y hy => List.contains_iff_mem.mp (hp.2 y hy)
  have hsub : ∀ x ∈ p, x < 8 := by
    intro x hx
    by_cases hge : x < 8
    · exact hge
    · exfalso
      have hsub' : ∀ y ∈ List.range 8, y ∈ p.erase x := by
        intro y hy
        have hne : y ≠ x := by have := List.mem_range.mp hy; omega
        exact (List.mem_erase_of_ne hne).mpr (hall y hy)
      have hle := nodup_len_le_of_subset List.nodup_range hsub'
      rw [List.length_range, List.length_erase_of_mem hx, hlen] at hle
      omega
  have hmem : p.getD i 0 ∈ p := by
    rw [getD_eq_getElem_core p 0 i (by omega)]; exact List.getElem_mem _
  exact hsub _ hmem

theorem isPerm8_mem_lt {p : List Nat} (hp : isPerm8 p = true) {x : Nat} (hx : x ∈ p) : x < 8 := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  have hlen := isPerm8_length hp
  have hlt := isPerm8_getD_lt_8 hp i (by omega)
  rwa [getD_eq_getElem_core p 0 i hi, hix] at hlt

theorem isPerm8_nodup {p : List Nat} (hp : isPerm8 p = true) : p.Nodup := by
  have hlen : p.length = 8 := isPerm8_length hp
  unfold isPerm8 at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  have hall : ∀ y ∈ List.range 8, y ∈ p := fun y hy => List.contains_iff_mem.mp (hp.2 y hy)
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
  exact hperm p (List.range 8) List.nodup_range hall (by rw [hlen, List.length_range])

theorem compose8_isPerm8 {a b : List Nat} (ha : isPerm8 a = true) (hb : isPerm8 b = true) :
    isPerm8 (compose8 a b) = true := by
  have hlenb := isPerm8_length hb
  unfold isPerm8 at ha hb
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha hb
  unfold isPerm8 compose8
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
  refine ⟨hlenb, ?_⟩
  intro y hy
  refine List.contains_iff_mem.mpr ?_
  have hya : y ∈ a := List.contains_iff_mem.mp (ha.2 y hy)
  obtain ⟨k, hk, hka⟩ := List.getElem_of_mem hya
  have hkb : k ∈ b := List.contains_iff_mem.mp (hb.2 k (List.mem_range.mpr (by omega)))
  exact List.mem_map.mpr ⟨k, hkb, by rw [getD_eq_getElem_core a 0 k hk, hka]⟩

theorem compose8_assoc {a b c : List Nat} (hc : ∀ x ∈ c, x < b.length) :
    compose8 (compose8 a b) c = compose8 a (compose8 b c) := by
  unfold compose8
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  have hx' := hc x hx
  simp only [Function.comp_apply]
  rw [getD_eq_getElem_core (b.map (fun y => a.getD y 0)) 0 x (by rw [List.length_map]; exact hx'),
      List.getElem_map, getD_eq_getElem_core b 0 x hx']

theorem isPerm8_unpack_get8_lt {p : Nat} (hp : isPerm8 (unpack8 p) = true) :
    ∀ i < 8, get8 p i < 8 := by
  intro i hi
  rw [← getD_unpack8 p i hi]
  exact isPerm8_getD_lt_8 hp i hi

theorem compose32_isPerm8 {a b : Nat}
    (ha : isPerm8 (unpack8 a) = true) (hb : isPerm8 (unpack8 b) = true) :
    unpack8 (compose32 a b) = compose8 (unpack8 a) (unpack8 b) ∧
    isPerm8 (unpack8 (compose32 a b)) = true ∧
    compose32 a b < 2 ^ 32 := by
  have ⟨hu, hlt⟩ := compose32_unpack a b (isPerm8_unpack_get8_lt hb)
  exact ⟨hu, hu ▸ compose8_isPerm8 ha hb, hlt⟩

/-! ## 5. Exact 7-Nibble Cyclic Rotation Lemma (`rowEq32_sound`) & `rowKey8_left_inv` -/

theorem argMinAux_spec (bestIdx bestVal idx : Nat) (xs : List Nat) :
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
            rw [getD_eq_getElem_core xs 0 j' (by omega)]; exact List.getElem_mem _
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

theorem argMin_spec {hd : List Nat} (hne : hd ≠ []) :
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
          rw [getD_eq_getElem_core xs 0 j' (by omega)]; exact List.getElem_mem _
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

theorem rotPrefix_getD (hd : List Nat) (r i : Nat) (hr : r ≤ hd.length) (hi : i < hd.length) :
    (rotPrefix hd r).getD i 0 = hd.getD ((r + i) % hd.length) 0 := by
  unfold rotPrefix
  by_cases h1 : i < hd.length - r
  · rw [getD_eq_getElem_core _ 0 i (by rw [List.length_append, List.length_drop, List.length_take]; omega),
        List.getElem_append_left (by rw [List.length_drop]; omega),
        List.getElem_drop,
        getD_eq_getElem_core hd 0 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [getD_eq_getElem_core _ 0 i (by rw [List.length_append, List.length_drop, List.length_take]; omega),
        List.getElem_append_right (by rw [List.length_drop]; omega),
        List.getElem_take]
    have hmod : (r + i) % hd.length = i - (hd.length - r) := by
      have : r + i = (i - (hd.length - r)) + hd.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have heq := getD_eq_getElem_core hd 0 ((r + i) % hd.length) (Nat.mod_lt _ (by omega))
    rw [heq]; simp only [List.length_drop]; congr 1; exact hmod.symm

theorem rotPrefix_comp (hd : List Nat) (r s : Nat)
    (hr : r ≤ hd.length) (hs : s ≤ hd.length) :
    rotPrefix (rotPrefix hd r) s = rotPrefix hd ((r + s) % hd.length) := by
  apply List.ext_getElem
  · rw [rotPrefix_length, rotPrefix_length, rotPrefix_length]
  · intro i h1 h2
    have hlen : (rotPrefix hd r).length = hd.length := rotPrefix_length hd r
    have hi : i < hd.length := by rw [rotPrefix_length] at h2; exact h2
    rw [← getD_eq_getElem_core _ 0 i h1, ← getD_eq_getElem_core _ 0 i h2,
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

theorem rotPrefix_argMin_eq_of_cyclic7 {hd1 hd2 : List Nat} {r : Nat}
    (hlen : hd1.length = 7) (hnd : hd1.Nodup) (hr : r ≤ 7) (hrot : rotPrefix hd1 r = hd2) :
    rotPrefix hd1 (argMin hd1) = rotPrefix hd2 (argMin hd2) := by
  have hne1 : hd1 ≠ [] := by intro h; rw [h] at hlen; cases hlen
  have hlen2 : hd2.length = 7 := by rw [← hrot, rotPrefix_length, hlen]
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
      have e1 := getD_eq_getElem_core hd1 0 j hj
      have e2 := getD_eq_getElem_core hd1 0 (argMin hd1) hi1
      omega
    exact nodup_getElem_inj hnd hj hi1 heq_val
  rw [hidx_eq]

theorem rot_nibble_lo (chd s t d : Nat)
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

theorem u28_rot_step (chd r : Nat) (hc : chd < 2 ^ 28) (hr1 : 1 ≤ r) (hr6 : r ≤ 6) :
    let d := fun x i => (x / 2 ^ (i * 4)) % 16
    let s := r * 4
    let t := 28 - s
    let ahd := chd / 2 ^ s + (chd % 2 ^ s) * 2 ^ t
    ∀ i < 7, d ahd i = d chd ((r + i) % 7) := by
  intro d s t ahd i hi
  dsimp only [d, ahd]
  by_cases hlo : i < 7 - r
  · have hdiv : 2 ^ t = 2 ^ (i * 4) * (16 * 2 ^ (t - i * 4 - 4)) := by
      rw [← show (2 : Nat) ^ 4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; dsimp only [s, t]; omega
    have h := rot_nibble_lo chd s t (i * 4) hdiv (Nat.pow_add 2 s (i * 4))
    rw [h, show s + i * 4 = ((r + i) % 7) * 4 by
      rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [s]; omega]
  · have hlt1 : chd / 2 ^ s < 2 ^ t := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
      have : t + s = 28 := by dsimp only [s, t]; omega
      rwa [this]
    have hpow : 2 ^ (i * 4) = 2 ^ t * 2 ^ ((i - (7 - r)) * 4) := by
      rw [← Nat.pow_add]; congr 1; dsimp only [s, t]; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
        Nat.div_eq_of_lt hlt1, Nat.zero_add]
    have hs : 2 ^ s = 2 ^ ((i - (7 - r)) * 4) * (16 * 2 ^ (s - (i - (7 - r)) * 4 - 4)) := by
      rw [← show (2 : Nat) ^ 4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; dsimp only [s]; omega
    rw [hs, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    have hmod : (r + i) % 7 = i - (7 - r) := by
      have : r + i = (i - (7 - r)) + 7 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

theorem u28_rot_eq (chd ahd r : Nat)
    (hc : chd < 2 ^ 28) (hr : r < 7)
    (hrot : Nat.land (Nat.lor (Nat.shiftRight chd (Nat.shiftLeft r 2))
                              (Nat.shiftLeft chd (Nat.sub 28 (Nat.shiftLeft r 2)))) 0xfffffff = ahd) :
    let d := fun x i => (x / 2 ^ (i * 4)) % 16
    let l1 := [d chd 0, d chd 1, d chd 2, d chd 3, d chd 4, d chd 5, d chd 6]
    let l2 := [d ahd 0, d ahd 1, d ahd 2, d ahd 3, d ahd 4, d ahd 5, d ahd 6]
    rotPrefix l1 r = l2 := by
  have hmask : ∀ x, Nat.land x 0xfffffff = x % 2 ^ 28 := fun x => by
    change x &&& (2 ^ 28 - 1) = x % 2 ^ 28
    exact Nat.and_two_pow_sub_one_eq_mod x 28
  have hsh : Nat.shiftLeft r 2 = r * 4 := by
    change r <<< 2 = r * 4; rw [Nat.shiftLeft_eq]
  rw [hmask, hsh] at hrot
  have hsr : ∀ k, Nat.shiftRight chd k = chd / 2 ^ k := Nat.shiftRight_eq_div_pow chd
  have hsl : ∀ k, Nat.shiftLeft chd k = chd * 2 ^ k := Nat.shiftLeft_eq chd
  rw [hsr, hsl] at hrot
  have hrot' : ((chd / 2 ^ (r * 4)) % 2 ^ 28 ||| (chd * 2 ^ (28 - r * 4)) % 2 ^ 28) = ahd := by
    change (chd / 2 ^ (r * 4) ||| chd * 2 ^ (28 - r * 4)) % 2 ^ 28 = ahd at hrot
    rwa [mod_two_pow_or] at hrot
  have hsplit : ∀ s t, s + t = 28 →
      ((chd / 2 ^ s) % 2 ^ 28 ||| (chd * 2 ^ t) % 2 ^ 28) = chd / 2 ^ s + (chd % 2 ^ s) * 2 ^ t := by
    intro s t hst
    have hlt_div : chd / 2 ^ s < 2 ^ t := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
      rwa [← Nat.pow_add, Nat.add_comm, hst]
    have hlt28 : chd / 2 ^ s < 2 ^ 28 :=
      Nat.lt_of_lt_of_le hlt_div (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hlt28]
    have hb : (chd * 2 ^ t) % 2 ^ 28 = (chd % 2 ^ s) * 2 ^ t := by
      rw [show (2 : Nat) ^ 28 = 2 ^ s * 2 ^ t by rw [← Nat.pow_add, hst], Nat.mul_mod_mul_right]
    rw [hb]
    exact step_lor_add (chd / 2 ^ s) (chd % 2 ^ s) t hlt_div
  dsimp only
  by_cases hr0 : r = 0
  · subst hr0
    have hm : (chd / 2 ^ 0) % 2 ^ 28 ||| (chd * 2 ^ (28 - 0)) % 2 ^ 28 = chd := by
      have h0 : (chd * 2 ^ 28) % 2 ^ 28 = 0 := Nat.mul_mod_left _ _
      simp [h0, Nat.mod_eq_of_lt hc]
    rw [show 0 * 4 = 0 by decide, hm] at hrot'
    subst hrot'; rfl
  · have hahd : ahd = chd / 2 ^ (r * 4) + (chd % 2 ^ (r * 4)) * 2 ^ (28 - r * 4) :=
      hrot'.symm.trans (hsplit (r * 4) (28 - r * 4) (by omega))
    subst hahd
    have hstep := u28_rot_step chd r hc (by omega) (by omega)
    apply List.ext_getElem
    · rw [rotPrefix_length]; rfl
    · intro i h1 h2
      have hi : i < 7 := by simp at h2; exact h2
      rw [← getD_eq_getElem_core _ 0 i h1, ← getD_eq_getElem_core _ 0 i h2,
          rotPrefix_getD _ r i (by simp; omega) (by simp; exact hi)]
      have hget : ∀ (x j : Nat), j < 7 →
          [(x / 2 ^ (0 * 4)) % 16, (x / 2 ^ (1 * 4)) % 16, (x / 2 ^ (2 * 4)) % 16,
           (x / 2 ^ (3 * 4)) % 16, (x / 2 ^ (4 * 4)) % 16, (x / 2 ^ (5 * 4)) % 16,
           (x / 2 ^ (6 * 4)) % 16].getD j 0 = (x / 2 ^ (j * 4)) % 16 := by
        intro x j hj
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
        | _ + 7 => omega
      change [_, _, _, _, _, _, _].getD ((r + i) % 7) 0 = _
      rw [hget _ ((r + i) % 7) (Nat.mod_lt _ (by decide)), hget _ i hi]
      exact (hstep i hi).symm

theorem rowEq32_unpack_rot {cb ab r : Nat} (hr : r < 7)
    (hok : rowEq32 cb ab r = true) :
    get8 cb 7 = get8 ab 7 ∧
    rotPrefix ((unpack8 cb).take 7) r = (unpack8 ab).take 7 := by
  unfold rowEq32 at hok
  simp only [Bool.and_eq_true] at hok
  have hlast : get8 cb 7 = get8 ab 7 := by
    have hb := Nat.eq_of_beq_eq_true hok.1
    change cb >>> 28 = ab >>> 28 at hb
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hb
    rw [get8_eq_div_mod, get8_eq_div_mod]
    show (cb / 2 ^ 28) % 16 = (ab / 2 ^ 28) % 16
    rw [hb]
  refine ⟨hlast, ?_⟩
  have hrot := Nat.eq_of_beq_eq_true hok.2
  have hchd : Nat.land cb 0xfffffff = cb % 2 ^ 28 := by
    change cb &&& (2 ^ 28 - 1) = cb % 2 ^ 28
    exact Nat.and_two_pow_sub_one_eq_mod cb 28
  have hahd : Nat.land ab 0xfffffff = ab % 2 ^ 28 := by
    change ab &&& (2 ^ 28 - 1) = ab % 2 ^ 28
    exact Nat.and_two_pow_sub_one_eq_mod ab 28
  rw [hchd, hahd] at hrot
  have hu := u28_rot_eq (cb % 2 ^ 28) (ab % 2 ^ 28) r (Nat.mod_lt _ (by decide)) hr hrot
  have hd_mod : ∀ x i, i < 7 → ((x % 2 ^ 28) / 2 ^ (i * 4)) % 16 = (x / 2 ^ (i * 4)) % 16 := by
    intro x i hi
    have hpow : 2 ^ 28 = 2 ^ (i * 4) * (16 * 2 ^ (24 - i * 4)) := by
      have : i * 4 + (4 + (24 - i * 4)) = 28 := by omega
      rw [← show (2 : Nat) ^ 4 = 16 by decide, ← Nat.pow_add, ← Nat.pow_add, this]
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  dsimp only at hu
  simp only [hd_mod cb 0 (by omega), hd_mod cb 1 (by omega), hd_mod cb 2 (by omega),
             hd_mod cb 3 (by omega), hd_mod cb 4 (by omega), hd_mod cb 5 (by omega),
             hd_mod cb 6 (by omega),
             hd_mod ab 0 (by omega), hd_mod ab 1 (by omega), hd_mod ab 2 (by omega),
             hd_mod ab 3 (by omega), hd_mod ab 4 (by omega), hd_mod ab 5 (by omega),
             hd_mod ab 6 (by omega)] at hu
  unfold unpack8
  simp only [List.take, get8_eq_div_mod]
  exact hu

/-- **Left-invariance of `rowKey8`**: applying any permutation `nu0 ∈ S_8` on the left
preserves `rowKey8` equality. -/
theorem rowKey8_left_inv {nu0 p1 p2 rt1 rt2 : List Nat}
    (hnu0 : isPerm8 nu0 = true)
    (hp1 : isPerm8 p1 = true) (hp2 : isPerm8 p2 = true)
    (hrt1 : isPerm8 rt1 = true) (hrt2 : isPerm8 rt2 = true)
    (heq : rowKey8 p1 rt1 = rowKey8 p2 rt2) :
    rowKey8 (compose8 nu0 p1) rt1 = rowKey8 (compose8 nu0 p2) rt2 := by
  unfold rowKey8 at heq ⊢
  simp only [Prod.mk.injEq] at heq ⊢
  have hlen_p1 := isPerm8_length hp1
  have hlen_p2 := isPerm8_length hp2
  have hb1 : compose8 (compose8 nu0 p1) rt1 = compose8 nu0 (compose8 p1 rt1) :=
    compose8_assoc (fun x hx => by rw [hlen_p1]; exact isPerm8_mem_lt hrt1 hx)
  have hb2 : compose8 (compose8 nu0 p2) rt2 = compose8 nu0 (compose8 p2 rt2) :=
    compose8_assoc (fun x hx => by rw [hlen_p2]; exact isPerm8_mem_lt hrt2 hx)
  rw [hb1, hb2]
  have hnb1 := compose8_isPerm8 hp1 hrt1
  have hnb2 := compose8_isPerm8 hp2 hrt2
  have hlen_nb1 := isPerm8_length hnb1
  have hlen_nb2 := isPerm8_length hnb2
  constructor
  · have hmap_get7 : ∀ (l : List Nat), l.length = 8 →
        (compose8 nu0 l).getD 7 0 = nu0.getD (l.getD 7 0) 0 := by
      intro l hl; unfold compose8
      rw [getD_eq_getElem_core _ 0 7 (by rw [List.length_map, hl]; decide),
          List.getElem_map, ← getD_eq_getElem_core l 0 7 (by rw [hl]; decide)]
    rw [hmap_get7 _ hlen_nb1, hmap_get7 _ hlen_nb2, heq.1]
  · have ht1 : (compose8 nu0 (compose8 p1 rt1)).take 7 =
        ((compose8 p1 rt1).take 7).map (fun x => nu0.getD x 0) := by
      unfold compose8; rw [List.map_take]
    have ht2 : (compose8 nu0 (compose8 p2 rt2)).take 7 =
        ((compose8 p2 rt2).take 7).map (fun x => nu0.getD x 0) := by
      unfold compose8; rw [List.map_take]
    let hd1 := (compose8 p1 rt1).take 7
    let hd2 := (compose8 p2 rt2).take 7
    have hlen1 : hd1.length = 7 := by show ((compose8 p1 rt1).take 7).length = 7; rw [List.length_take, hlen_nb1]; decide
    have hlen2 : hd2.length = 7 := by show ((compose8 p2 rt2).take 7).length = 7; rw [List.length_take, hlen_nb2]; decide
    have hmap_rot : ∀ l r, (rotPrefix l r).map (fun x => nu0.getD x 0) =
        rotPrefix (l.map (fun x => nu0.getD x 0)) r := by
      intro l r; unfold rotPrefix; rw [List.map_append, List.map_drop, List.map_take]
    have hcyc : ∃ r ≤ 7, rotPrefix hd1 r = hd2 := by
      have hne1 : hd1 ≠ [] := by intro h; rw [h] at hlen1; cases hlen1
      have hne2 : hd2 ≠ [] := by intro h; rw [h] at hlen2; cases hlen2
      have ⟨ha1, _⟩ := argMin_spec hne1
      have ⟨ha2, _⟩ := argMin_spec hne2
      refine ⟨(argMin hd1 + (7 - argMin hd2)) % 7, Nat.le_of_lt (Nat.mod_lt _ (by decide)), ?_⟩
      have hc := rotPrefix_comp hd1 (argMin hd1) (7 - argMin hd2) (by omega) (by omega)
      rw [hlen1] at hc
      rw [← hc, heq.2, rotPrefix_comp hd2 (argMin hd2) (7 - argMin hd2) (by omega) (by omega), hlen2]
      have hz : (argMin hd2 + (7 - argMin hd2)) % 7 = 0 := by
        rw [show argMin hd2 + (7 - argMin hd2) = 7 by omega]
      rw [hz]; unfold rotPrefix; simp
    obtain ⟨r, hr, hrot⟩ := hcyc
    have hrot_nu : rotPrefix (hd1.map (fun x => nu0.getD x 0)) r =
        hd2.map (fun x => nu0.getD x 0) := by
      rw [← hmap_rot, hrot]
    have hnd_nu : (hd1.map (fun x => nu0.getD x 0)).Nodup := by
      have hnb_full := compose8_isPerm8 hnu0 hnb1
      have htake_nd := (isPerm8_nodup hnb_full).take (i := 7)
      rwa [ht1] at htake_nd
    rw [ht1, ht2]
    exact rotPrefix_argMin_eq_of_cyclic7 (by rw [List.length_map, hlen1]) hnd_nu hr hrot_nu

theorem gPow8_length (k : Nat) : (gPow8 k).length = 8 := by
  induction k with
  | zero => rfl
  | succ k _ => unfold gPow8 compose8; simp only [List.length_map]; rfl

theorem rowTmpl8_elem_perm (j : Nat) (hj : j < 5) :
    isPerm8 (rowTmpl8.getD j []) = true := by
  have hall := rowTmpl8_all_perms
  rw [List.all_eq_true] at hall
  have hm : rowTmpl8.getD j [] ∈ rowTmpl8 := by
    rw [getD_eq_getElem_core rowTmpl8 [] j (by rw [rowTmpl8_count]; exact hj)]
    exact List.getElem_mem _
  exact hall _ hm

theorem rowKey8_via_rtGPow8 (nu idx : Nat) (hidx : idx < 50) :
    rowKey8 (compose8 (unpack8 nu) (gPow8 (idx / 5))) (rowTmpl8.getD (idx % 5) []) =
    ((compose8 (unpack8 nu) (unpack8 (rtGPow8 idx))).getD 7 0,
     rotPrefix ((compose8 (unpack8 nu) (unpack8 (rtGPow8 idx))).take 7)
       (argMin ((compose8 (unpack8 nu) (unpack8 (rtGPow8 idx))).take 7))) := by
  unfold rowKey8
  have hrt_p := rowTmpl8_elem_perm (idx % 5) (Nat.mod_lt _ (by decide))
  have hassoc : compose8 (compose8 (unpack8 nu) (gPow8 (idx / 5))) (rowTmpl8.getD (idx % 5) []) =
      compose8 (unpack8 nu) (compose8 (gPow8 (idx / 5)) (rowTmpl8.getD (idx % 5) [])) := by
    apply compose8_assoc
    intro x hx
    rw [gPow8_length]
    exact isPerm8_mem_lt hrt_p hx
  rw [hassoc, ← rtGPow8_eq_macro ⟨idx, hidx⟩]

/-- **Exact soundness of `rowEq32`**: if `rowEq32 (compose32 nu1 (rtGPow8 i1)) (compose32 nu2 (rtGPow8 i2)) r = true`
for valid `S_8` permutations `nu1, nu2` and indices `i1, i2 < 50`, `r < 7`, then the exact `rowKey8` keys match. -/
theorem rowEq32_sound {nu1 nu2 i1 i2 r : Nat}
    (h1 : isPerm8 (unpack8 nu1) = true) (h2 : isPerm8 (unpack8 nu2) = true)
    (hi1 : i1 < 50) (hi2 : i2 < 50) (hr : r < 7)
    (hok : rowEq32 (compose32 nu1 (rtGPow8 i1)) (compose32 nu2 (rtGPow8 i2)) r = true) :
    rowKey8 (compose8 (unpack8 nu1) (gPow8 (i1 / 5))) (rowTmpl8.getD (i1 % 5) []) =
    rowKey8 (compose8 (unpack8 nu2) (gPow8 (i2 / 5))) (rowTmpl8.getD (i2 % 5) []) := by
  have ⟨hc1, hp1, _⟩ := compose32_isPerm8 h1 (rtGPow8_isPerm8 ⟨i1, hi1⟩)
  have ⟨hc2, _, _⟩ := compose32_isPerm8 h2 (rtGPow8_isPerm8 ⟨i2, hi2⟩)
  have ⟨hlast, hrot⟩ := rowEq32_unpack_rot hr hok
  rw [rowKey8_via_rtGPow8 nu1 i1 hi1, rowKey8_via_rtGPow8 nu2 i2 hi2, ← hc1, ← hc2]
  refine Prod.ext ?_ ?_
  · rw [getD_unpack8 _ 7 (by omega), getD_unpack8 _ 7 (by omega)]; exact hlast
  · have hlen1 : ((unpack8 (compose32 nu1 (rtGPow8 i1))).take 7).length = 7 := by
      rw [List.length_take]; change min 8 7 = 7; decide
    exact rotPrefix_argMin_eq_of_cyclic7 hlen1 (isPerm8_nodup hp1).take (by omega) hrot

/-! ## 6. Packed 38-Bit Stack & Tail-Recursive Witness-Tree Verifier (`n = 8`, `11/21`) -/

/-- Exact `i`-th entry of a packed 38-bit ancestor stack (`nu : 32 | ancLim : 6`). -/
def stkEntry8 (stk i : Nat) : Nat :=
  Nat.land (Nat.shiftRight stk (Nat.mul i 38)) 0x3fffffffff

def cellRowKey8 (nu k j : Nat) : RowKey8 :=
  rowKey8 (compose8 (unpack8 nu) (gPow8 k)) (rowTmpl8.getD j [])

def StkInv8 (stk depth : Nat) : Prop :=
  ∀ i < depth,
    let e := stkEntry8 stk i
    isPerm8 (unpack8 (Nat.land e 0xffffffff)) = true ∧
    Nat.shiftRight e 32 ≤ 50

theorem lor_38_lt {nu lim : Nat} (hnu : nu < 2 ^ 32) (hlim : lim < 2 ^ 6) :
    Nat.lor nu (Nat.shiftLeft lim 32) < 2 ^ 38 := by
  rw [lor_shl_eq_add nu lim 32 hnu]
  have h1 : 2 ^ 32 = 4294967296 := by decide
  have h2 : 2 ^ 38 = 274877906944 := by decide
  have h3 : 2 ^ 6 = 64 := by decide
  rw [h1] at hnu ⊢; rw [h2]; rw [h3] at hlim
  omega

theorem lor_38_lo {nu lim : Nat} (hnu : nu < 2 ^ 32) :
    Nat.land (Nat.lor nu (Nat.shiftLeft lim 32)) 0xffffffff = nu := by
  rw [lor_shl_eq_add nu lim 32 hnu]
  change (nu + lim * 2 ^ 32) &&& (2 ^ 32 - 1) = nu
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnu]

theorem lor_38_hi {nu lim : Nat} (hnu : nu < 2 ^ 32) :
    Nat.shiftRight (Nat.lor nu (Nat.shiftLeft lim 32)) 32 = lim := by
  rw [lor_shl_eq_add nu lim 32 hnu]
  change (nu + lim * 2 ^ 32) >>> 32 = lim
  rw [Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hnu, Nat.zero_add]

theorem stkEntry8_push_zero (stk nu lim : Nat) (hnu : nu < 2 ^ 32) (hlim : lim < 2 ^ 6) :
    stkEntry8 (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft lim 32))) 0 =
      Nat.lor nu (Nat.shiftLeft lim 32) := by
  have he := lor_38_lt hnu hlim
  unfold stkEntry8
  change ((stk <<< 38 ||| Nat.lor nu (Nat.shiftLeft lim 32)) >>> (0 * 38)) &&& (2 ^ 38 - 1) = _
  rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm]
  have hadd := lor_shl_eq_add (Nat.lor nu (Nat.shiftLeft lim 32)) stk 38 he
  change (Nat.lor nu (Nat.shiftLeft lim 32) ||| stk <<< 38) = _ at hadd
  rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

theorem stkEntry8_push_succ (stk nu lim i : Nat) (hnu : nu < 2 ^ 32) (hlim : lim < 2 ^ 6) :
    stkEntry8 (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft lim 32))) (i + 1) =
      stkEntry8 stk i := by
  have he := lor_38_lt hnu hlim
  unfold stkEntry8
  have hadd := lor_shl_eq_add (Nat.lor nu (Nat.shiftLeft lim 32)) stk 38 he
  change (Nat.lor nu (Nat.shiftLeft lim 32) ||| stk <<< 38) = _ at hadd
  change ((stk <<< 38 ||| Nat.lor nu (Nat.shiftLeft lim 32)) >>> ((i + 1) * 38)) &&& 0x3fffffffff =
         (stk >>> (i * 38)) &&& 0x3fffffffff
  rw [Nat.or_comm, hadd, show (i + 1) * 38 = 38 + i * 38 by omega,
      Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 38), Nat.div_eq_of_lt he, Nat.zero_add,
      ← Nat.shiftRight_eq_div_pow]

theorem stkInv8_push {stk depth nu lim : Nat}
    (hstk : StkInv8 stk depth) (hnu : isPerm8 (unpack8 nu) = true)
    (hnu_lt : nu < 2 ^ 32) (hlim : lim ≤ 50) :
    StkInv8 (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft lim 32))) (depth + 1) := by
  intro i hi
  cases i with
  | zero =>
    have h0 := stkEntry8_push_zero stk nu lim hnu_lt (by omega)
    rw [h0]
    have hl := lor_38_lo (nu := nu) (lim := lim) hnu_lt
    have hh := lor_38_hi (nu := nu) (lim := lim) hnu_lt
    dsimp only; rw [hl, hh]; exact ⟨hnu, hlim⟩
  | succ j =>
    rw [stkEntry8_push_succ stk nu lim j hnu_lt (by omega)]
    exact hstk j (Nat.lt_of_succ_lt_succ hi)

def inStk8 (stk depth : Nat) (rk : RowKey8) : Prop :=
  ∃ i < depth,
    let e := stkEntry8 stk i
    ∃ idx < Nat.shiftRight e 32,
      cellRowKey8 (Nat.land e 0xffffffff) (idx / 5) (idx % 5) = rk

/-- Frame carried by the `n = 8` (`11/21`) witness-tree verifier. -/
structure Frame8 where
  nu : Nat
  stk : Nat     -- packed 38-bit entries (nu : 32 | ancLim : 6)
  depth : Nat
  s : Nat       -- accumulated deficit s = -score8 ≤ sMax
  sMax : Nat

def Frame8Inv (f : Frame8) : Prop :=
  isPerm8 (unpack8 f.nu) = true ∧
  f.nu < 2 ^ 32 ∧
  StkInv8 f.stk f.depth ∧
  f.s ≤ f.sMax

/-- Exact soundness predicate for a `pos/neg` `n = 8` (`11 * ell - 21 * endC`) witness-tree frame. -/
inductive TreeSound8 : Nat → Nat → Nat → Nat → Nat → Prop where
  | mk {nu stk depth s sMax : Nat} (lim : Nat) :
    lim ≤ 50 →
    (lim < 50 → inStk8 stk depth (cellRowKey8 nu (lim / 5) (lim % 5))) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 1 ≤ lim →
      s + 11 * ell ≤ 21 ∨ s + 11 * ell - 21 ≤ sMax) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 1 ≤ lim → 21 < s + 11 * ell →
      TreeSound8 (compose32 nu (posStep8 (ell - 1)))
        (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 1) 32)))
        (depth + 1) (s + 11 * ell - 21) sMax) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 2 ≤ lim →
      s + 11 * ell ≤ 42 ∨ s + 11 * ell - 42 ≤ sMax) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 2 ≤ lim → 42 < s + 11 * ell →
      TreeSound8 (compose32 nu (negStep8 (ell - 1)))
        (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 2) 32)))
        (depth + 1) (s + 11 * ell - 42) sMax) →
    TreeSound8 nu stk depth s sMax

def pushRange8 (nu stk depth s sMax lim : Nat) :
    Nat → Nat → List Frame8 → Option (List Frame8)
  | 0, _, acc => some acc
  | cnt + 1, ell, acc =>
    let e := Nat.sub ell 1
    let s11 := Nat.add s (Nat.mul 11 ell)
    let acc1Opt :=
      if Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim then
        if Nat.ble s11 42 then some acc
        else
          let s' := Nat.sub s11 42
          if Nat.ble s' sMax then
            some (⟨compose32 nu (negStep8 e),
                   Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 2) 32)),
                   Nat.add depth 1, s', sMax⟩ :: acc)
          else none
      else some acc
    match acc1Opt with
    | none => none
    | some acc1 =>
      let acc2Opt :=
        if Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim then
          if Nat.ble s11 21 then some acc1
          else
            let s' := Nat.sub s11 21
            if Nat.ble s' sMax then
              some (⟨compose32 nu (posStep8 e),
                     Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 1) 32)),
                     Nat.add depth 1, s', sMax⟩ :: acc1)
            else none
        else some acc1
      match acc2Opt with
      | none => none
      | some acc2 => pushRange8 nu stk depth s sMax lim cnt (Nat.add ell 1) acc2

/-- Tail-recursive packed-stream verifier for `n = 8` (`24`-bit witness words, `64` words/chunk):
- `lim = w &&& 63`: `50` means no collision (`lim = 50`); `< 50` gives colliding row index `lim`
- `akaj = (w >>> 6) &&& 63`: ancestor row index `< ancLim`
- `adm1 = (w >>> 12) &&& 31`: ancestor stack offset `< depth`
- `rot  = (w >>> 17) &&& 7`: 7-nibble cyclic rotation `< 7` -/
def checkLoop8 : Nat → Nat → Nat → List Nat → List Frame8 → Bool
  | 0, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | _ + 1, _, _, _, [] => true
  | n + 1, cur, rem, rest, f :: todo =>
    let (w, cur', rem', rest') :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let lim := Nat.land w 63
    if Nat.beq lim 50 then
      match pushRange8 f.nu f.stk f.depth f.s f.sMax 50 10 1 todo with
      | none => false
      | some todo' => checkLoop8 n cur' rem' rest' todo'
    else
      let akaj := Nat.land (Nat.shiftRight w 6) 63
      let adm1 := Nat.land (Nat.shiftRight w 12) 31
      let rot := Nat.land (Nat.shiftRight w 17) 7
      let entry := stkEntry8 f.stk adm1
      let ancLim := Nat.shiftRight entry 32
      let nuAnc := Nat.land entry 0xffffffff
      if Nat.blt lim 50 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim && Nat.blt rot 7 &&
         rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot then
        match pushRange8 f.nu f.stk f.depth f.s f.sMax lim 10 1 todo with
        | none => false
        | some todo' => checkLoop8 n cur' rem' rest' todo'
      else false

theorem pushRange8_spec {nu stk depth s sMax lim : Nat}
    (hf : Frame8Inv ⟨nu, stk, depth, s, sMax⟩) (hlim : lim ≤ 50) :
    ∀ cnt ell acc res,
      1 ≤ ell → ell + cnt ≤ 11 →
      pushRange8 nu stk depth s sMax lim cnt ell acc = some res →
      (∀ f ∈ acc, f ∈ res) ∧
      (∀ f ∈ res, f ∈ acc ∨ Frame8Inv f) ∧
      (∀ e, ell ≤ e → e < ell + cnt →
        (5 * e - 1 ≤ lim →
          s + 11 * e ≤ 21 ∨
          (s + 11 * e - 21 ≤ sMax ∧
           ⟨compose32 nu (posStep8 (e - 1)),
            Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * e - 1) 32)),
            depth + 1, s + 11 * e - 21, sMax⟩ ∈ res)) ∧
        (5 * e - 2 ≤ lim →
          s + 11 * e ≤ 42 ∨
          (s + 11 * e - 42 ≤ sMax ∧
           ⟨compose32 nu (negStep8 (e - 1)),
            Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * e - 2) 32)),
            depth + 1, s + 11 * e - 42, sMax⟩ ∈ res))) := by
  intro cnt
  induction cnt with
  | zero =>
    intro ell acc res _ _ h
    unfold pushRange8 at h
    injection h with heq; subst heq
    exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ h1 h2 => by omega⟩
  | succ cnt ih =>
    intro ell acc res hell1 hbound h
    unfold pushRange8 at h
    dsimp only at h
    cases h1 : (if Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim then
        if Nat.ble (Nat.add s (Nat.mul 11 ell)) 42 then some acc
        else if Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 42) sMax then
          some (⟨compose32 nu (negStep8 (Nat.sub ell 1)),
                 Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 2) 32)),
                 Nat.add depth 1, Nat.sub (Nat.add s (Nat.mul 11 ell)) 42, sMax⟩ :: acc)
        else none
      else some acc) with
    | none => rw [h1] at h; cases h
    | some acc1 =>
      rw [h1] at h
      cases h2 : (if Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim then
          if Nat.ble (Nat.add s (Nat.mul 11 ell)) 21 then some acc1
          else if Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 21) sMax then
            some (⟨compose32 nu (posStep8 (Nat.sub ell 1)),
                   Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 1) 32)),
                   Nat.add depth 1, Nat.sub (Nat.add s (Nat.mul 11 ell)) 21, sMax⟩ :: acc1)
          else none
        else some acc1) with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        have ⟨hsub_r, hinv_r, hcov_r⟩ := ih (Nat.add ell 1) acc2 res (by show 1 ≤ ell + 1; omega) (by show ell + 1 + cnt ≤ 11; omega) h
        have hneg : (∀ f ∈ acc, f ∈ acc1) ∧ (∀ f ∈ acc1, f ∈ acc ∨ Frame8Inv f) ∧
            (5 * ell - 2 ≤ lim →
              s + 11 * ell ≤ 42 ∨
              (s + 11 * ell - 42 ≤ sMax ∧
               ⟨compose32 nu (negStep8 (ell - 1)),
                Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 2) 32)),
                depth + 1, s + 11 * ell - 42, sMax⟩ ∈ acc1)) := by
          by_cases hcan : 5 * ell - 2 ≤ lim
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim = true := Nat.ble_eq_true_of_le hcan
            rw [hbcan] at h1; simp only [↓reduceIte] at h1
            by_cases h42 : s + 11 * ell ≤ 42
            · have hb42 : Nat.ble (Nat.add s (Nat.mul 11 ell)) 42 = true := Nat.ble_eq_true_of_le h42
              rw [hb42] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
              exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ => Or.inl h42⟩
            · have hb42 : Nat.ble (Nat.add s (Nat.mul 11 ell)) 42 = false := by
                cases hc : Nat.ble (Nat.add s (Nat.mul 11 ell)) 42 with
                | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) h42
              rw [hb42] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
              by_cases hsm : s + 11 * ell - 42 ≤ sMax
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 42) sMax = true := Nat.ble_eq_true_of_le hsm
                rw [hbsm] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
                have he1 : ell - 1 < 10 := by omega
                have ⟨_, hnp, hnlt⟩ := compose32_isPerm8 hf.1 (negStep8_isPerm8 ⟨ell - 1, he1⟩)
                have hfi : Frame8Inv ⟨compose32 nu (negStep8 (ell - 1)),
                    Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 2) 32)),
                    depth + 1, s + 11 * ell - 42, sMax⟩ :=
                  ⟨hnp, hnlt, stkInv8_push hf.2.2.1 hf.1 hf.2.1 (by omega), hsm⟩
                refine ⟨fun _ m => List.mem_cons_of_mem _ m, ?_, fun _ => Or.inr ⟨hsm, List.mem_cons_self⟩⟩
                intro f mf
                cases List.mem_cons.mp mf with
                | inl heq => subst heq; exact Or.inr hfi
                | inr hm => exact Or.inl hm
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 42) sMax = false := by
                  cases hc : Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 42) sMax with
                  | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hsm
                rw [hbsm] at h1; simp at h1
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim = false := by
              cases hc : Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim with
              | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hcan
            rw [hbcan] at h1; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1; subst h1
            exact ⟨fun _ m => m, fun _ m => Or.inl m, fun hc => absurd hc hcan⟩
        have hpos : (∀ f ∈ acc1, f ∈ acc2) ∧ (∀ f ∈ acc2, f ∈ acc1 ∨ Frame8Inv f) ∧
            (5 * ell - 1 ≤ lim →
              s + 11 * ell ≤ 21 ∨
              (s + 11 * ell - 21 ≤ sMax ∧
               ⟨compose32 nu (posStep8 (ell - 1)),
                Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 1) 32)),
                depth + 1, s + 11 * ell - 21, sMax⟩ ∈ acc2)) := by
          by_cases hcan : 5 * ell - 1 ≤ lim
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim = true := Nat.ble_eq_true_of_le hcan
            rw [hbcan] at h2; simp only [↓reduceIte] at h2
            by_cases h21 : s + 11 * ell ≤ 21
            · have hb21 : Nat.ble (Nat.add s (Nat.mul 11 ell)) 21 = true := Nat.ble_eq_true_of_le h21
              rw [hb21] at h2; simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
              exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ => Or.inl h21⟩
            · have hb21 : Nat.ble (Nat.add s (Nat.mul 11 ell)) 21 = false := by
                cases hc : Nat.ble (Nat.add s (Nat.mul 11 ell)) 21 with
                | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) h21
              rw [hb21] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
              by_cases hsm : s + 11 * ell - 21 ≤ sMax
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 21) sMax = true := Nat.ble_eq_true_of_le hsm
                rw [hbsm] at h2; simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
                have he1 : ell - 1 < 10 := by omega
                have ⟨_, hpp, hplt⟩ := compose32_isPerm8 hf.1 (posStep8_isPerm8 ⟨ell - 1, he1⟩)
                have hfi : Frame8Inv ⟨compose32 nu (posStep8 (ell - 1)),
                    Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 1) 32)),
                    depth + 1, s + 11 * ell - 21, sMax⟩ :=
                  ⟨hpp, hplt, stkInv8_push hf.2.2.1 hf.1 hf.2.1 (by omega), hsm⟩
                refine ⟨fun _ m => List.mem_cons_of_mem _ m, ?_, fun _ => Or.inr ⟨hsm, List.mem_cons_self⟩⟩
                intro f mf
                cases List.mem_cons.mp mf with
                | inl heq => subst heq; exact Or.inr hfi
                | inr hm => exact Or.inl hm
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 21) sMax = false := by
                  cases hc : Nat.ble (Nat.sub (Nat.add s (Nat.mul 11 ell)) 21) sMax with
                  | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hsm
                rw [hbsm] at h2; simp at h2
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim = false := by
              cases hc : Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim with
              | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hcan
            rw [hbcan] at h2; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2; subst h2
            exact ⟨fun _ m => m, fun _ m => Or.inl m, fun hc => absurd hc hcan⟩
        refine ⟨fun f mf => hsub_r f (hpos.1 f (hneg.1 f mf)), ?_, ?_⟩
        · intro f mf
          cases hinv_r f mf with
          | inr hfi => exact Or.inr hfi
          | inl m2 =>
            cases hpos.2.1 f m2 with
            | inr hfi => exact Or.inr hfi
            | inl m1 => exact hneg.2.1 f m1
        · intro e h1e h2e
          by_cases he : e = ell
          · subst he
            exact ⟨fun hc => (hpos.2.2 hc).imp id (fun ⟨hsm, hm⟩ => ⟨hsm, hsub_r _ hm⟩),
                   fun hc => (hneg.2.2 hc).imp id (fun ⟨hsm, hm⟩ => ⟨hsm, hsub_r _ (hpos.1 _ hm)⟩)⟩
          · exact hcov_r e (by show ell + 1 ≤ e; omega) (by show e < ell + 1 + cnt; omega)

/-- **Master Pure-Kernel Soundness Theorem (`n = 8`)**: if `checkLoop8 n cur rem rest todo = true`
and every initial frame satisfies `Frame8Inv`, then every frame in `todo` satisfies `TreeSound8`. -/
theorem checkLoop8_sound :
    ∀ (n cur rem : Nat) (rest : List Nat) (todo : List Frame8),
      checkLoop8 n cur rem rest todo = true →
      (∀ f ∈ todo, Frame8Inv f) →
      ∀ f ∈ todo, TreeSound8 f.nu f.stk f.depth f.s f.sMax
  | 0, _, _, _, [], _, _, _, hf => nomatch hf
  | 0, _, _, _, _ :: _, h, _, _, _ => by unfold checkLoop8 at h; cases h
  | _ + 1, _, _, _, [], _, _, _, hf => nomatch hf
  | n + 1, cur, rem, rest, f :: todo, h, hinv, g0, hg0 => by
    suffices hgoal : ∀ g ∈ f :: todo, TreeSound8 g.nu g.stk g.depth g.s g.sMax from hgoal g0 hg0
    unfold checkLoop8 at h
    dsimp only at h
    have hfInv : Frame8Inv f := hinv f List.mem_cons_self
    have htodoInv : ∀ g ∈ todo, Frame8Inv g := fun g mg => hinv g (List.mem_cons_of_mem _ mg)
    let rd :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let w := rd.1
    let cur' := rd.2.1
    let rem' := rd.2.2.1
    let rest' := rd.2.2.2
    let lim := Nat.land w 63
    have finish_lim :
        ∀ (limVal : Nat) (hlim : limVal ≤ 50)
          (hcoll : limVal < 50 → inStk8 f.stk f.depth (cellRowKey8 f.nu (limVal / 5) (limVal % 5))),
          (match pushRange8 f.nu f.stk f.depth f.s f.sMax limVal 10 1 todo with
           | none => false
           | some todo' => checkLoop8 n cur' rem' rest' todo') = true →
          ∀ g ∈ f :: todo, TreeSound8 g.nu g.stk g.depth g.s g.sMax := by
      intro limVal hlim hcoll hbr
      cases hpr : pushRange8 f.nu f.stk f.depth f.s f.sMax limVal 10 1 todo with
      | none => rw [hpr] at hbr; cases hbr
      | some todo' =>
        rw [hpr] at hbr
        have ⟨hsub, hinv_pr, hcov⟩ := pushRange8_spec hfInv hlim 10 1 todo todo' (by omega) (by omega) hpr
        have htodo'Inv : ∀ g ∈ todo', Frame8Inv g := fun g mg => (hinv_pr g mg).elim (htodoInv g) id
        have htodo'S := checkLoop8_sound n cur' rem' rest' todo' hbr htodo'Inv
        intro g mg
        cases List.mem_cons.mp mg with
        | inl heq =>
          subst heq
          refine TreeSound8.mk limVal hlim hcoll ?_ ?_ ?_ ?_
          · intro ell h1 h10 hle
            exact ((hcov ell h1 (by omega)).1 hle).imp id (fun ⟨hsm, _⟩ => hsm)
          · intro ell h1 h10 hle hgt
            cases (hcov ell h1 (by omega)).1 hle with
            | inl hle21 => omega
            | inr hr => exact htodo'S _ hr.2
          · intro ell h1 h10 hle
            exact ((hcov ell h1 (by omega)).2 hle).imp id (fun ⟨hsm, _⟩ => hsm)
          · intro ell h1 h10 hle hgt
            cases (hcov ell h1 (by omega)).2 hle with
            | inl hle42 => omega
            | inr hr => exact htodo'S _ hr.2
        | inr hm => exact htodo'S g (hsub g hm)
    by_cases h50 : lim = 50
    · have hb50 : Nat.beq lim 50 = true := by rw [h50]; decide
      change (if Nat.beq lim 50 then _ else _) = true at h
      rw [ite_eq_left hb50] at h
      exact finish_lim 50 (Nat.le_refl 50) (fun hlt => absurd hlt (Nat.lt_irrefl 50)) h
    · have hb50 : Nat.beq lim 50 = false := by
        cases hc : Nat.beq lim 50 with
        | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hc) h50
      change (if Nat.beq lim 50 then _ else _) = true at h
      rw [ite_eq_right (by rw [hb50]; decide)] at h
      let akaj := Nat.land (Nat.shiftRight w 6) 63
      let adm1 := Nat.land (Nat.shiftRight w 12) 31
      let rot := Nat.land (Nat.shiftRight w 17) 7
      let entry := stkEntry8 f.stk adm1
      let ancLim := Nat.shiftRight entry 32
      let nuAnc := Nat.land entry 0xffffffff
      change (if (Nat.blt lim 50 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim && Nat.blt rot 7 &&
                  rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot)
              then _ else false) = true at h
      by_cases hcond : (Nat.blt lim 50 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim && Nat.blt rot 7 &&
                        rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot) = true
      · rw [ite_eq_left hcond] at h
        simp only [Bool.and_eq_true] at hcond
        have hlim_lt : lim < 50 := Nat.le_of_ble_eq_true hcond.1.1.1.1
        have hadm_lt : adm1 < f.depth := Nat.le_of_ble_eq_true hcond.1.1.1.2
        have hak_lt : akaj < ancLim := Nat.le_of_ble_eq_true hcond.1.1.2
        have hrot_lt : rot < 7 := Nat.le_of_ble_eq_true hcond.1.2
        have hrow : rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot = true := hcond.2
        have ⟨hanc_p, hanc_lim⟩ := hfInv.2.2.1 adm1 hadm_lt
        have hak50 : akaj < 50 := Nat.lt_of_lt_of_le hak_lt hanc_lim
        have hkey := rowEq32_sound hfInv.1 hanc_p hlim_lt hak50 hrot_lt hrow
        exact finish_lim lim (Nat.le_of_lt hlim_lt)
          (fun _ => ⟨adm1, hadm_lt, akaj, hak_lt, hkey.symm⟩) h
      · rw [ite_eq_right hcond] at h; cases h

end Superperm.SmallN.N8Line2HomCore
