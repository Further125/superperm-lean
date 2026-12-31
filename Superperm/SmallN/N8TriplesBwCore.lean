import Superperm.SmallN.N8OverlapCore
import Superperm.SmallN.N8OverlapF54F51

/-!
# `n = 8` 36-Triple Unconditional `B = 15` Backward Verifier (`N8TriplesBwCore`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms only).
Uses a direct 5,040-bit `Nat` bitset `used` (zero witness stream, zero `locMinPack`) to
refute all 36 symmetric surviving disjoint triples of `F(48) × F(48).rev` at `B = 15`
with `dAcc ≤ 120` and `sc20 ≤ 76`.
-/

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8TriplesBwCore

open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Hit48Data0
open Superperm.SmallN.N8Hit48Data1
open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapBs1
open Superperm.SmallN.N8OverlapCore

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

/-! ## 1. Relabeling a 5,040-bit Bitset Under `g32` -/

noncomputable def relabBsAux (g32 src : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | n + 1, c, acc =>
    let acc' := sel(testBit1 src c, setBit acc (applyCid g32 c), acc)
    relabBsAux g32 src n (Nat.add c 1) acc'

noncomputable def relabBs (g32 src : Nat) : Nat :=
  relabBsAux g32 src 5040 0 0

private theorem testBit1_eq_testBit (acc c : Nat) : testBit1 acc c = acc.testBit c := by
  unfold testBit1
  change ((acc >>> c) &&& 1 == 1) = acc.testBit c
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  cases h : (acc / 2 ^ c) % 2 with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k' => have := Nat.mod_lt (acc / 2 ^ c) (by decide : 0 < 2); omega

private theorem testBit1_setBit_self (acc c : Nat) : testBit1 (setBit acc c) c = true := by
  rw [testBit1_eq_testBit]; unfold setBit
  change (acc ||| (1 <<< c)).testBit c = true
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp

private theorem testBit1_setBit_mono {acc c x : Nat} (h : testBit1 acc x = true) :
    testBit1 (setBit acc c) x = true := by
  rw [testBit1_eq_testBit] at h ⊢; unfold setBit
  change (acc ||| (1 <<< c)).testBit x = true
  rw [Nat.testBit_or, h]; rfl

private theorem relabBsAux_mono {g32 src x : Nat} :
    ∀ n c acc, testBit1 acc x = true → testBit1 (relabBsAux g32 src n c acc) x = true := by
  intro n; induction n with
  | zero => intro _ _ h; exact h
  | succ n' ih =>
    intro c acc h
    unfold relabBsAux
    apply ih
    cases htb : testBit1 src c with
    | false => exact h
    | true => exact testBit1_setBit_mono h

private theorem relabBsAux_spec {g32 src : Nat} :
    ∀ n c0 acc c, c0 ≤ c → c < c0 + n → testBit1 src c = true →
      testBit1 (relabBsAux g32 src n c0 acc) (applyCid g32 c) = true := by
  intro n; induction n with
  | zero => intro _ _ _ h1 h2; omega
  | succ n' ih =>
    intro c0 acc c hlo hhi hsrc
    unfold relabBsAux
    by_cases heq : c = c0
    · subst heq
      rw [hsrc]
      exact relabBsAux_mono n' (Nat.add c 1) (setBit acc (applyCid g32 c)) (testBit1_setBit_self acc _)
    · exact ih (c0 + 1) _ c (by omega) (by omega) hsrc

theorem testBit1_relabBs {g32 src c : Nat} (hc : c < 5040) (h : testBit1 src c = true) :
    testBit1 (relabBs g32 src) (applyCid g32 c) = true :=
  relabBsAux_spec 5040 0 0 c (Nat.zero_le c) hc h

@[inline] noncomputable def revCid (c : Nat) : Nat := canonId24 (rev24 (unrank7 c))

noncomputable def revBsAux (src : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | n + 1, c, acc =>
    let acc' := sel(testBit1 src c, setBit acc (revCid c), acc)
    revBsAux src n (Nat.add c 1) acc'

noncomputable def revBs (src : Nat) : Nat :=
  revBsAux src 5040 0 0

private theorem revBsAux_mono {src x : Nat} :
    ∀ n c acc, testBit1 acc x = true → testBit1 (revBsAux src n c acc) x = true := by
  intro n; induction n with
  | zero => intro _ _ h; exact h
  | succ n' ih =>
    intro c acc h
    unfold revBsAux
    apply ih
    cases testBit1 src c with
    | false => exact h
    | true => exact testBit1_setBit_mono h

private theorem revBsAux_spec {src : Nat} :
    ∀ n c0 acc c, c0 ≤ c → c < c0 + n → testBit1 src c = true →
      testBit1 (revBsAux src n c0 acc) (revCid c) = true := by
  intro n; induction n with
  | zero => intro _ _ _ h1 h2; omega
  | succ n' ih =>
    intro c0 acc c hlo hhi hsrc
    unfold revBsAux
    by_cases heq : c = c0
    · subst heq
      rw [hsrc]
      exact revBsAux_mono n' (Nat.add c 1) (setBit acc (revCid c)) (testBit1_setBit_self acc _)
    · exact ih (c0 + 1) _ c (by omega) (by omega) hsrc

theorem testBit1_revBs {src c : Nat} (hc : c < 5040) (h : testBit1 src c = true) :
    testBit1 (revBs src) (revCid c) = true :=
  revBsAux_spec 5040 0 0 c (Nat.zero_le c) hc h

theorem testBit1_lor_left {a b c : Nat} (h : testBit1 a c = true) :
    testBit1 (Nat.lor a b) c = true := by
  rw [testBit1_eq_testBit] at h ⊢
  change (a ||| b).testBit c = true
  rw [Nat.testBit_or, h]; rfl

theorem testBit1_lor_right {a b c : Nat} (h : testBit1 b c = true) :
    testBit1 (Nat.lor a b) c = true := by
  rw [show Nat.lor a b = Nat.lor b a from Nat.or_comm a b]
  exact testBit1_lor_left h

/-! ## 2. Pure-Kernel `B = 15` Bitset Backward Checker (`chkBw15`) -/

@[inline] noncomputable def bw15Ok (sc20 f zrun started d : Nat) : Bool :=
  sel(Nat.beq d 0,
    !(Nat.beq f 1) && Nat.blt zrun 5,
    let cost := Nat.mul 9 d
    let nscGe15 := Nat.ble (Nat.add cost 15) (Nat.add sc20 4)
    sel(nscGe15,
      sel(Nat.beq f 0 && Nat.beq started 1,
        let thr := sel(Nat.beq zrun 5, 35, sel(Nat.beq zrun 4, 31, 29))
        Nat.ble thr sc20 && sel(Nat.beq d 1, Nat.ble (Nat.add cost 29) (Nat.add sc20 4), true),
        true),
      false))

noncomputable def bw15WalkF (go : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool)
    (sc20 dAcc f zrun started wm : Nat) : Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _ => true
  | k + 1, d, D, used =>
    let cid := canonId24 D
    sel(testBit1 used cid, true,
      let used' := sel(Nat.beq k 0, used, setBit used cid)
      let E := exc8 D
      let okMove := Nat.beq (Nat.land (Nat.shiftRight wm d) 1) 1
      let hereOk := sel(okMove,
        let used'' := sel(Nat.beq k 0, setBit used cid, used')
        sel(Nat.beq d 0,
          go E used'' (Nat.add sc20 4) dAcc 0 (Nat.add zrun 1) 1,
          let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
          let nf := sel(Nat.beq started 0 || Nat.beq f 0, sel(Nat.ble 2 d, 2, 1), sel(Nat.ble 2 d, 2, f))
          go E used'' nsc (Nat.add dAcc d) nf 0 1),
        true)
      sel(hereOk,
        sel(Nat.beq k 0, true, bw15WalkF go sc20 dAcc f zrun started wm k (Nat.sub d 1) (doorc8 E) used'),
        false))

noncomputable def needOf (wm : Nat) : Nat :=
  sel(Nat.beq (Nat.land wm 1) 1, 7,
  sel(Nat.beq (Nat.land wm 2) 2, 6,
  sel(Nat.beq (Nat.land wm 4) 4, 5,
  sel(Nat.beq (Nat.land wm 8) 8, 4,
  sel(Nat.beq (Nat.land wm 16) 16, 3,
  sel(Nat.beq (Nat.land wm 32) 32, 2,
  sel(Nat.beq (Nat.land wm 64) 64, 1, 0)))))))

noncomputable def wmOf (sc20 f zrun started : Nat) (allow0 : Bool) : Nat :=
  let b0 := sel(allow0 && bw15Ok sc20 f zrun started 0, 1, 0)
  let b1 := sel(bw15Ok sc20 f zrun started 1, 2, 0)
  let b2 := sel(bw15Ok sc20 f zrun started 2, 4, 0)
  let b3 := sel(bw15Ok sc20 f zrun started 3, 8, 0)
  let b4 := sel(bw15Ok sc20 f zrun started 4, 16, 0)
  let b5 := sel(bw15Ok sc20 f zrun started 5, 32, 0)
  let b6 := sel(bw15Ok sc20 f zrun started 6, 64, 0)
  Nat.lor b0 (Nat.lor b1 (Nat.lor b2 (Nat.lor b3 (Nat.lor b4 (Nat.lor b5 b6)))))

noncomputable def chkBw15 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, y, used, sc20, dAcc, f, zrun, started =>
    sel(Nat.ble dAcc 120 && Nat.ble sc20 76,
      let wm5 := wmOf sc20 f zrun started true
      sel(Nat.beq wm5 0, true,
        let wmO := sel(Nat.beq zrun 0, wm5, Nat.land wm5 126)
        let n5 := needOf wm5
        let go := chkBw15 fuel
        sel(Nat.beq wmO 0,
          bw15WalkF go sc20 dAcc f zrun started wm5 n5 6 (seam8 y 5) used,
          let nO := needOf wmO
          sel(bw15WalkF go sc20 dAcc f zrun started wmO nO 6 (seam8 y 0) used,
          sel(bw15WalkF go sc20 dAcc f zrun started wmO nO 6 (seam8 y 1) used,
          sel(bw15WalkF go sc20 dAcc f zrun started wmO nO 6 (seam8 y 2) used,
          sel(bw15WalkF go sc20 dAcc f zrun started wmO nO 6 (seam8 y 3) used,
          sel(bw15WalkF go sc20 dAcc f zrun started wmO nO 6 (seam8 y 4) used,
              bw15WalkF go sc20 dAcc f zrun started wm5 n5 6 (seam8 y 5) used,
          false), false), false), false), false))),
      false)

def yBwInit : Nat := 0xfac688

noncomputable def tripleInitUsed (g ha hb : Nat) : Nat :=
  Nat.lor (revBs (bs48At hb)) (relabBs (permToG32 g) (bs48At ha))

noncomputable def checkTripleBw15 (g ha hb : Nat) : Bool :=
  let h := hitRecAt hb
  chkBw15 150 yBwInit (tripleInitUsed g ha hb) h.sc20 h.dAcc 0 2 0

noncomputable def checkTripleBw15Seam (g ha hb ek : Nat) : Bool :=
  let h := hitRecAt hb
  let used := tripleInitUsed g ha hb
  sel(Nat.ble h.dAcc 120 && Nat.ble h.sc20 76,
    let wm5 := wmOf h.sc20 0 2 0 true
    sel(Nat.beq ek 5,
      bw15WalkF (chkBw15 149) h.sc20 h.dAcc 0 2 0 wm5 (needOf wm5) 6 (seam8 yBwInit 5) used,
      let wmO := Nat.land wm5 126
      bw15WalkF (chkBw15 149) h.sc20 h.dAcc 0 2 0 wmO (needOf wmO) 6 (seam8 yBwInit ek) used),
    false)

def evenElems {α : Type} : List α -> List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenElems xs

def oddElems {α : Type} : List α -> List α
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: oddElems xs

theorem mem_even_or_odd {α : Type} : ∀ (l : List α) (x : α), x ∈ l → x ∈ evenElems l ∨ x ∈ oddElems l
  | [], _, h => by cases h
  | [a], x, h => Or.inl h
  | a :: b :: xs, x, h => by
    rcases List.mem_cons.mp h with rfl | h1
    · exact Or.inl List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Or.inr List.mem_cons_self
      · rcases mem_even_or_odd xs x h2 with he | ho
        · exact Or.inl (List.mem_cons_of_mem _ he)
        · exact Or.inr (List.mem_cons_of_mem _ ho)

/-! ## 3. Semantic Soundness of `chkBw15` -/

/-- Iterated piece block starting from `D` via `doorc8 ∘ exc8` (exact match with `bw15WalkF`). -/
def stepD : Nat -> Nat -> Nat
  | 0, D => D
  | s + 1, D => stepD s (doorc8 (exc8 D))

noncomputable def pushSteps (used D : Nat) : Nat -> Nat
  | 0 => used
  | n + 1 => pushSteps (setBit used (canonId24 D)) (doorc8 (exc8 D)) n

/-- Semantic soundness of `chkBw15`: no valid `B = 15` backward chain avoiding `used` can
exceed `dAcc > 120`, `sc20 > 76`, or run past `fuel` steps. -/
inductive Bw15Dead : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop where
  | mk {y used sc20 dAcc f zrun started : Nat}
      (hd : dAcc ≤ 120)
      (hsc : sc20 ≤ 76)
      (hstep0 : ∀ ek < 6,
        (zrun ≥ 1 → ek = 5) →
        bw15Ok sc20 f zrun started 0 = true →
        (∀ s < 7, testBit1 (pushSteps used (seam8 y ek) s) (canonId24 (stepD s (seam8 y ek))) = false) →
        Bw15Dead (exc8 (stepD 6 (seam8 y ek))) (pushSteps used (seam8 y ek) 7) (sc20 + 4) dAcc 0 (zrun + 1) 1)
      (hstepPos : ∀ ek < 6, ∀ d, 1 ≤ d → d ≤ 6 →
        bw15Ok sc20 f zrun started d = true →
        (∀ s < 7 - d, testBit1 (pushSteps used (seam8 y ek) s) (canonId24 (stepD s (seam8 y ek))) = false) →
        let p := seam8 y ek
        let used' := pushSteps used p (7 - d)
        let y' := exc8 (stepD (6 - d) p)
        let nsc := sc20 + 4 - 9 * d
        let nf := if started = 0 ∨ f = 0 then (if 2 ≤ d then 2 else 1) else (if 2 ≤ d then 2 else f)
        Bw15Dead y' used' nsc (dAcc + d) nf 0 1) :
      Bw15Dead y used sc20 dAcc f zrun started

private theorem wmBit_of_wmOf {sc20 f zrun started : Nat} {allow0 : Bool} {d : Nat} (hd : d ≤ 6)
    (hallow : d = 0 → allow0 = true) (hok : bw15Ok sc20 f zrun started d = true) :
    Nat.land (Nat.shiftRight (wmOf sc20 f zrun started allow0) d) 1 = 1 := by
  have h1 : ∀ a b : Nat, Nat.land (Nat.shiftRight a d) 1 = 1 → Nat.land (Nat.shiftRight (Nat.lor a b) d) 1 = 1 := by
    intro a b ha
    have : ((a ||| b) >>> d) &&& 1 = 1 := by
      have ha' : (a >>> d) &&& 1 = 1 := ha
      have ht : a.testBit d = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, ha']; rfl
      have htb : (a ||| b).testBit d = true := by rw [Nat.testBit_or, ht]; rfl
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod] at htb
      exact of_decide_eq_true htb
    exact this
  have h2 : ∀ a b : Nat, Nat.land (Nat.shiftRight b d) 1 = 1 → Nat.land (Nat.shiftRight (Nat.lor a b) d) 1 = 1 := by
    intro a b hb; rw [show Nat.lor a b = Nat.lor b a from Nat.or_comm a b]; exact h1 b a hb
  unfold wmOf; dsimp only
  match d with
  | 0 => rw [hallow rfl, hok]; exact h1 _ _ rfl
  | 1 => rw [hok]; exact h2 _ _ (h1 _ _ rfl)
  | 2 => rw [hok]; exact h2 _ _ (h2 _ _ (h1 _ _ rfl))
  | 3 => rw [hok]; exact h2 _ _ (h2 _ _ (h2 _ _ (h1 _ _ rfl)))
  | 4 => rw [hok]; exact h2 _ _ (h2 _ _ (h2 _ _ (h2 _ _ (h1 _ _ rfl))))
  | 5 => rw [hok]; exact h2 _ _ (h2 _ _ (h2 _ _ (h2 _ _ (h2 _ _ (h1 _ _ rfl)))))
  | 6 => rw [hok]; exact h2 _ _ (h2 _ _ (h2 _ _ (h2 _ _ (h2 _ _ (h2 _ _ rfl)))))
  | _ + 7 => omega

private theorem needOf_ge_of_bit {wm d : Nat} (hd : d ≤ 6)
    (hbit : Nat.land (Nat.shiftRight wm d) 1 = 1) : 7 - d ≤ needOf wm := by
  have htb : ∀ k, Nat.land wm (2 ^ k) = 2 ^ k ↔ Nat.land (Nat.shiftRight wm k) 1 = 1 := fun k => by
    constructor
    · intro h
      have ht : (wm &&& 2 ^ k).testBit k = true := by
        change (Nat.land wm (2 ^ k)).testBit k = true; rw [h, Nat.testBit_two_pow_self]
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at ht
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod] at ht
      exact of_decide_eq_true ht
    · intro h
      have h' : (wm >>> k) &&& 1 = 1 := h
      have ht : wm.testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h']; rfl
      apply Nat.eq_of_testBit_eq; intro i
      change (wm &&& 2 ^ k).testBit i = (2 ^ k).testBit i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : k = i
      · subst hi; simp [ht]
      · simp [hi]
  have h2k : Nat.land wm (2 ^ d) = 2 ^ d := (htb d).mpr hbit
  unfold needOf
  cases h0 : Nat.beq (Nat.land wm 1) 1 <;> dsimp only
  · cases h1 : Nat.beq (Nat.land wm 2) 2 <;> dsimp only
    · cases h2 : Nat.beq (Nat.land wm 4) 4 <;> dsimp only
      · cases h3 : Nat.beq (Nat.land wm 8) 8 <;> dsimp only
        · cases h4 : Nat.beq (Nat.land wm 16) 16 <;> dsimp only
          · cases h5 : Nat.beq (Nat.land wm 32) 32 <;> dsimp only
            · cases h6 : Nat.beq (Nat.land wm 64) 64 <;> dsimp only
              · match d with
                | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
                | 1 => rw [show Nat.land wm 2 = 2 from h2k] at h1; cases h1
                | 2 => rw [show Nat.land wm 4 = 4 from h2k] at h2; cases h2
                | 3 => rw [show Nat.land wm 8 = 8 from h2k] at h3; cases h3
                | 4 => rw [show Nat.land wm 16 = 16 from h2k] at h4; cases h4
                | 5 => rw [show Nat.land wm 32 = 32 from h2k] at h5; cases h5
                | 6 => rw [show Nat.land wm 64 = 64 from h2k] at h6; cases h6
                | _ + 7 => omega
              · match d with
                | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
                | 1 => rw [show Nat.land wm 2 = 2 from h2k] at h1; cases h1
                | 2 => rw [show Nat.land wm 4 = 4 from h2k] at h2; cases h2
                | 3 => rw [show Nat.land wm 8 = 8 from h2k] at h3; cases h3
                | 4 => rw [show Nat.land wm 16 = 16 from h2k] at h4; cases h4
                | 5 => rw [show Nat.land wm 32 = 32 from h2k] at h5; cases h5
                | 6 => omega
                | _ + 7 => omega
            · match d with
              | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
              | 1 => rw [show Nat.land wm 2 = 2 from h2k] at h1; cases h1
              | 2 => rw [show Nat.land wm 4 = 4 from h2k] at h2; cases h2
              | 3 => rw [show Nat.land wm 8 = 8 from h2k] at h3; cases h3
              | 4 => rw [show Nat.land wm 16 = 16 from h2k] at h4; cases h4
              | 5 | 6 => omega
              | _ + 7 => omega
          · match d with
            | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
            | 1 => rw [show Nat.land wm 2 = 2 from h2k] at h1; cases h1
            | 2 => rw [show Nat.land wm 4 = 4 from h2k] at h2; cases h2
            | 3 => rw [show Nat.land wm 8 = 8 from h2k] at h3; cases h3
            | 4 | 5 | 6 => omega
            | _ + 7 => omega
        · match d with
          | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
          | 1 => rw [show Nat.land wm 2 = 2 from h2k] at h1; cases h1
          | 2 => rw [show Nat.land wm 4 = 4 from h2k] at h2; cases h2
          | 3 | 4 | 5 | 6 => omega
          | _ + 7 => omega
      · match d with
        | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
        | 1 => rw [show Nat.land wm 2 = 2 from h2k] at h1; cases h1
        | 2 | 3 | 4 | 5 | 6 => omega
        | _ + 7 => omega
    · match d with
      | 0 => rw [show Nat.land wm 1 = 1 from h2k] at h0; cases h0
      | 1 | 2 | 3 | 4 | 5 | 6 => omega
      | _ + 7 => omega
  · omega

private theorem bw15WalkF_sound
    {go : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool}
    {P : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop}
    (hgo : ∀ y u sc da f z st, go y u sc da f z st = true → P y u sc da f z st)
    (sc20 dAcc f zrun started wm : Nat) :
    ∀ k dCur D used,
      bw15WalkF go sc20 dAcc f zrun started wm k dCur D used = true →
      ∀ d, d ≤ dCur → dCur - d < k →
        Nat.land (Nat.shiftRight wm d) 1 = 1 →
        (∀ s < dCur + 1 - d, testBit1 (pushSteps used D s) (canonId24 (stepD s D)) = false) →
        let used' := pushSteps used D (dCur + 1 - d)
        let y' := exc8 (stepD (dCur - d) D)
        if d = 0 then
          P y' used' (sc20 + 4) dAcc 0 (zrun + 1) 1
        else
          let nsc := sc20 + 4 - 9 * d
          let nf := if started = 0 ∨ f = 0 then (if 2 ≤ d then 2 else 1) else (if 2 ≤ d then 2 else f)
          P y' used' nsc (dAcc + d) nf 0 1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ d _ hlt; omega
  | succ k' ih =>
    intro dCur D used h d hle hlt hbit hfree
    unfold bw15WalkF at h; dsimp only at h
    have hD_free : testBit1 used (canonId24 D) = false := hfree 0 (by omega)
    rw [hD_free] at h; dsimp only at h
    have hhere_and_rest :
        (sel(Nat.beq (Nat.land (Nat.shiftRight wm dCur) 1) 1,
          let used'' := sel(Nat.beq k' 0, setBit used (canonId24 D), sel(Nat.beq k' 0, used, setBit used (canonId24 D)))
          sel(Nat.beq dCur 0,
            go (exc8 D) used'' (Nat.add sc20 4) dAcc 0 (Nat.add zrun 1) 1,
            let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 dCur)
            let nf := sel(Nat.beq started 0 || Nat.beq f 0, sel(Nat.ble 2 dCur, 2, 1), sel(Nat.ble 2 dCur, 2, f))
            go (exc8 D) used'' nsc (Nat.add dAcc dCur) nf 0 1),
          true)) = true ∧
        (sel(Nat.beq k' 0, true,
          bw15WalkF go sc20 dAcc f zrun started wm k' (Nat.sub dCur 1) (doorc8 (exc8 D))
            (sel(Nat.beq k' 0, used, setBit used (canonId24 D))))) = true := by
      cases hh : sel(Nat.beq (Nat.land (Nat.shiftRight wm dCur) 1) 1, _, true) with
      | false => rw [hh] at h; cases h
      | true => rw [hh] at h; exact ⟨rfl, h⟩
    by_cases hdeq : d = dCur
    · subst d
      have hsub1 : dCur + 1 - dCur = 1 := by omega
      have hsub0 : dCur - dCur = 0 := by omega
      rw [hsub1, hsub0]
      have hused_eq : sel(Nat.beq k' 0, setBit used (canonId24 D), sel(Nat.beq k' 0, used, setBit used (canonId24 D))) =
          setBit used (canonId24 D) := by cases Nat.beq k' 0 <;> rfl
      have hhere := hhere_and_rest.1
      rw [hbit, Nat.beq_refl, hused_eq] at hhere; dsimp only at hhere
      change (if dCur = 0 then P (exc8 D) (setBit used (canonId24 D)) (sc20 + 4) dAcc 0 (zrun + 1) 1
              else P (exc8 D) (setBit used (canonId24 D)) (sc20 + 4 - 9 * dCur) (dAcc + dCur)
                (if started = 0 ∨ f = 0 then (if 2 ≤ dCur then 2 else 1) else (if 2 ≤ dCur then 2 else f)) 0 1)
      cases dCur with
      | zero =>
        simp only [Nat.beq_refl, ↓reduceIte] at hhere ⊢
        exact hgo _ _ _ _ _ _ _ hhere
      | succ r' =>
        have hne0 : Nat.beq (r' + 1) 0 = false := rfl
        rw [hne0] at hhere; dsimp only at hhere
        have hne0p : ¬ (r' + 1 = 0) := Nat.succ_ne_zero r'
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne0p)]
        have hnf : sel(Nat.beq started 0 || Nat.beq f 0, sel(Nat.ble 2 (r' + 1), 2, 1), sel(Nat.ble 2 (r' + 1), 2, f)) =
            (if started = 0 ∨ f = 0 then (if 2 ≤ r' + 1 then 2 else 1) else (if 2 ≤ r' + 1 then 2 else f)) := by
          by_cases hsf : started = 0 ∨ f = 0
          · have hb : (Nat.beq started 0 || Nat.beq f 0) = true := by
              rcases hsf with h1 | h2
              · rw [Nat.beq_eq.mpr h1]; rfl
              · rw [Nat.beq_eq.mpr h2]; simp
            rw [hb, ite_eq_left_iff.mpr (fun h => absurd hsf h)]; dsimp only
            by_cases h2 : 2 ≤ r' + 1
            · rw [Nat.ble_eq.mpr h2, ite_eq_left_iff.mpr (fun h => absurd h2 h)]
            · have hf : Nat.ble 2 (r' + 1) = false := by
                cases hc : Nat.ble 2 (r' + 1) with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) h2
              rw [hf, ite_eq_right_iff.mpr (fun h => absurd h h2)]
          · have hb : (Nat.beq started 0 || Nat.beq f 0) = false := by
              have h1 : Nat.beq started 0 = false := by
                cases hc : Nat.beq started 0 with | false => rfl | true => exact absurd (Or.inl (Nat.eq_of_beq_eq_true hc)) hsf
              have h2 : Nat.beq f 0 = false := by
                cases hc : Nat.beq f 0 with | false => rfl | true => exact absurd (Or.inr (Nat.eq_of_beq_eq_true hc)) hsf
              rw [h1, h2]; rfl
            rw [hb, ite_eq_right_iff.mpr (fun h => absurd h hsf)]; dsimp only
            by_cases h2 : 2 ≤ r' + 1
            · rw [Nat.ble_eq.mpr h2, ite_eq_left_iff.mpr (fun h => absurd h2 h)]
            · have hf : Nat.ble 2 (r' + 1) = false := by
                cases hc : Nat.ble 2 (r' + 1) with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) h2
              rw [hf, ite_eq_right_iff.mpr (fun h => absurd h h2)]
        rw [← hnf]
        exact hgo _ _ _ _ _ _ _ hhere
    · have hkpos : k' ≠ 0 := by omega
      have hkf : Nat.beq k' 0 = false := by
        cases hc : Nat.beq k' 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hc) hkpos
      have hrest := hhere_and_rest.2
      rw [hkf] at hrest; dsimp only at hrest
      have hfree_next : ∀ s < (dCur - 1) + 1 - d,
          testBit1 (pushSteps (setBit used (canonId24 D)) (doorc8 (exc8 D)) s)
            (canonId24 (stepD s (doorc8 (exc8 D)))) = false :=
        fun s hs => hfree (s + 1) (by omega)
      have hres := ih (dCur - 1) (doorc8 (exc8 D)) (setBit used (canonId24 D)) hrest d (by omega) (by omega) hbit hfree_next
      have hsub1 : dCur + 1 - d = ((dCur - 1) + 1 - d) + 1 := by omega
      have hsub0 : dCur - d = (dCur - 1 - d) + 1 := by omega
      rw [hsub1, hsub0]
      exact hres

theorem chkBw15_sound : ∀ fuel y used sc20 dAcc f zrun started,
    chkBw15 fuel y used sc20 dAcc f zrun started = true →
    Bw15Dead y used sc20 dAcc f zrun started := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro y used sc20 dAcc f zrun started h
    unfold chkBw15 at h; dsimp only at h
    cases hds : (Nat.ble dAcc 120 && Nat.ble sc20 76) with
    | false => rw [hds] at h; cases h
    | true =>
      rw [hds] at h; dsimp only at h
      rw [Bool.and_eq_true] at hds
      rcases hds with ⟨hdB, hscB⟩
      let wm5 := wmOf sc20 f zrun started true
      have hwalk : ∀ ek < 6, ∀ d ≤ 6,
          (d = 0 → zrun ≥ 1 → ek = 5) →
          bw15Ok sc20 f zrun started d = true →
          (∀ s < 7 - d, testBit1 (pushSteps used (seam8 y ek) s) (canonId24 (stepD s (seam8 y ek))) = false) →
          let p := seam8 y ek
          let used' := pushSteps used p (7 - d)
          let y' := exc8 (stepD (6 - d) p)
          if d = 0 then Bw15Dead y' used' (sc20 + 4) dAcc 0 (zrun + 1) 1
          else Bw15Dead y' used' (sc20 + 4 - 9 * d) (dAcc + d)
            (if started = 0 ∨ f = 0 then (if 2 ≤ d then 2 else 1) else (if 2 ≤ d then 2 else f)) 0 1 := by
        intro ek hek d hd h0 hok hfree
        have hbit5 : Nat.land (Nat.shiftRight wm5 d) 1 = 1 := wmBit_of_wmOf hd (fun _ => rfl) hok
        have hwm5_ne : Nat.beq wm5 0 = false := by
          cases hc : Nat.beq wm5 0 with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hc; rw [this] at hbit5; simp at hbit5
        rw [hwm5_ne] at h; dsimp only at h
        let wmO := sel(Nat.beq zrun 0, wm5, Nat.land wm5 126)
        have hbitO : ek < 5 → Nat.land (Nat.shiftRight wmO d) 1 = 1 := fun hlt5 => by
          dsimp only [wmO]
          cases hz0 : Nat.beq zrun 0 with
          | true => exact hbit5
          | false =>
            have hdne0 : d ≠ 0 := fun hd0 => by
              have hzpos : zrun ≥ 1 := by
                cases hc : zrun with | zero => rw [hc] at hz0; cases hz0 | succ _ => omega
              have := h0 hd0 hzpos; omega
            have hbit5' : (wm5 >>> d) &&& 1 = 1 := hbit5
            have ht5 : wm5.testBit d = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, hbit5']; rfl
            have h126 : (126 : Nat).testBit d = true := by
              match d with | 1 | 2 | 3 | 4 | 5 | 6 => decide | 0 | _ + 7 => omega
            have htO : (Nat.land wm5 126).testBit d = true := by
              change (wm5 &&& 126).testBit d = true; rw [Nat.testBit_and, ht5, h126]; rfl
            rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod] at htO
            exact of_decide_eq_true htO
        cases hwmO0 : Nat.beq wmO 0 with
        | true =>
          rw [hwmO0] at h; dsimp only at h
          have hek5 : ek = 5 := by
            by_cases h5 : ek = 5
            · exact h5
            · exfalso
              have hbO := hbitO (by omega)
              rw [Nat.eq_of_beq_eq_true hwmO0] at hbO; simp at hbO
          subst hek5
          exact bw15WalkF_sound ih sc20 dAcc f zrun started wm5 (needOf wm5) 6 (seam8 y 5) used h d hd
            (by have := needOf_ge_of_bit hd hbit5; omega) hbit5 hfree
        | false =>
          rw [hwmO0] at h; dsimp only at h
          have hsel : ∀ {b1 b2 : Bool}, sel(b1, b2, false) = true → b1 = true ∧ b2 = true := fun {b1 b2} hs => by
            cases b1 with | false => cases hs | true => exact ⟨rfl, hs⟩
          rcases hsel h with ⟨hw0, h1⟩
          rcases hsel h1 with ⟨hw1, h2⟩
          rcases hsel h2 with ⟨hw2, h3⟩
          rcases hsel h3 with ⟨hw3, h4⟩
          rcases hsel h4 with ⟨hw4, hw5⟩
          match ek with
          | 0 =>
            exact bw15WalkF_sound ih sc20 dAcc f zrun started wmO (needOf wmO) 6 (seam8 y 0) used hw0 d hd
              (by have := needOf_ge_of_bit hd (hbitO (by omega)); omega) (hbitO (by omega)) hfree
          | 1 =>
            exact bw15WalkF_sound ih sc20 dAcc f zrun started wmO (needOf wmO) 6 (seam8 y 1) used hw1 d hd
              (by have := needOf_ge_of_bit hd (hbitO (by omega)); omega) (hbitO (by omega)) hfree
          | 2 =>
            exact bw15WalkF_sound ih sc20 dAcc f zrun started wmO (needOf wmO) 6 (seam8 y 2) used hw2 d hd
              (by have := needOf_ge_of_bit hd (hbitO (by omega)); omega) (hbitO (by omega)) hfree
          | 3 =>
            exact bw15WalkF_sound ih sc20 dAcc f zrun started wmO (needOf wmO) 6 (seam8 y 3) used hw3 d hd
              (by have := needOf_ge_of_bit hd (hbitO (by omega)); omega) (hbitO (by omega)) hfree
          | 4 =>
            exact bw15WalkF_sound ih sc20 dAcc f zrun started wmO (needOf wmO) 6 (seam8 y 4) used hw4 d hd
              (by have := needOf_ge_of_bit hd (hbitO (by omega)); omega) (hbitO (by omega)) hfree
          | 5 =>
            exact bw15WalkF_sound ih sc20 dAcc f zrun started wm5 (needOf wm5) 6 (seam8 y 5) used hw5 d hd
              (by have := needOf_ge_of_bit hd hbit5; omega) hbit5 hfree
          | _ + 6 => omega
      refine Bw15Dead.mk (Nat.le_of_ble_eq_true hdB) (Nat.le_of_ble_eq_true hscB) ?_ ?_
      · intro ek hek h0 hok hfree
        simpa using hwalk ek hek 0 (by omega) (fun _ => h0) hok hfree
      · intro ek hek d hd1 hd6 hok hfree
        have hne0 : d ≠ 0 := by omega
        have hres := hwalk ek hek d hd6 (fun h => absurd h hne0) hok hfree
        simpa [hne0] using hres

theorem checkTripleBw15_sound {g ha hb : Nat} (h : checkTripleBw15 g ha hb = true) :
    Bw15Dead yBwInit (tripleInitUsed g ha hb) (hitRecAt hb).sc20 (hitRecAt hb).dAcc 0 2 0 :=
  chkBw15_sound 150 yBwInit (tripleInitUsed g ha hb) (hitRecAt hb).sc20 (hitRecAt hb).dAcc 0 2 0 h

theorem checkTripleBw15_of_seams {g ha hb : Nat}
    (h0 : checkTripleBw15Seam g ha hb 0 = true)
    (h1 : checkTripleBw15Seam g ha hb 1 = true)
    (h2 : checkTripleBw15Seam g ha hb 2 = true)
    (h3 : checkTripleBw15Seam g ha hb 3 = true)
    (h4 : checkTripleBw15Seam g ha hb 4 = true)
    (h5 : checkTripleBw15Seam g ha hb 5 = true) :
    Bw15Dead yBwInit (tripleInitUsed g ha hb) (hitRecAt hb).sc20 (hitRecAt hb).dAcc 0 2 0 := by
  apply checkTripleBw15_sound
  unfold checkTripleBw15 chkBw15
  unfold checkTripleBw15Seam at h0 h1 h2 h3 h4 h5
  cases hds : (Nat.ble (hitRecAt hb).dAcc 120 && Nat.ble (hitRecAt hb).sc20 76) with
  | false => dsimp only at h0; rw [hds] at h0; cases h0
  | true =>
    dsimp only at h0 h1 h2 h3 h4 h5 ⊢
    rw [hds] at h0 h1 h2 h3 h4 h5 ⊢
    rw [show Nat.beq 0 5 = false from rfl] at h0
    rw [show Nat.beq 1 5 = false from rfl] at h1
    rw [show Nat.beq 2 5 = false from rfl] at h2
    rw [show Nat.beq 3 5 = false from rfl] at h3
    rw [show Nat.beq 4 5 = false from rfl] at h4
    rw [show Nat.beq 5 5 = true from rfl] at h5
    dsimp only at h0 h1 h2 h3 h4 h5 ⊢
    cases Nat.beq (wmOf (hitRecAt hb).sc20 0 2 0 true) 0 <;> dsimp only
    · rw [show Nat.beq 2 0 = false from rfl]; dsimp only
      cases Nat.beq (Nat.land (wmOf (hitRecAt hb).sc20 0 2 0 true) 126) 0 <;> dsimp only
      · rw [h0, h1, h2, h3, h4, h5]
      · exact h5

/-- Helper: `pushSteps` monotonicity for already-set bits. -/
theorem testBit1_pushSteps_mono {used D x : Nat} :
    ∀ n, testBit1 used x = true → testBit1 (pushSteps used D n) x = true := by
  intro n; induction n generalizing used D with
  | zero => intro h; exact h
  | succ n' ih => intro h; exact ih (testBit1_setBit_mono h)

/-- Helper: if `testBit1 (pushSteps used D s) x = true`, then either `testBit1 used x = true`
    or `x = canonId24 (stepD i D)` for some `i < s`. -/
theorem testBit1_pushSteps_iff {used D x : Nat} :
    ∀ n, testBit1 (pushSteps used D n) x = true →
      testBit1 used x = true ∨ ∃ i < n, x = canonId24 (stepD i D) := by
  intro n; induction n generalizing used D with
  | zero => intro h; exact Or.inl h
  | succ n' ih =>
    intro h
    rcases ih h with h1 | ⟨i, hi, heq⟩
    · rw [testBit1_eq_testBit] at h1
      unfold setBit at h1
      change (used ||| (1 <<< canonId24 D)).testBit x = true at h1
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at h1
      by_cases hx : x = canonId24 D
      · exact Or.inr ⟨0, Nat.zero_lt_succ n', hx⟩
      · left
        rw [testBit1_eq_testBit]
        have h1f : (decide (canonId24 D ≤ x) && (1 : Nat).testBit (x - canonId24 D)) = false := by
          by_cases hle : canonId24 D ≤ x
          · have hne : x - canonId24 D ≠ 0 := by omega
            have ht : (1 : Nat).testBit (x - canonId24 D) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hle, ht]
          · simp [hle]
        rw [h1f, Bool.or_false] at h1
        exact h1
    · exact Or.inr ⟨i + 1, by omega, heq⟩

end Superperm.SmallN.N8TriplesBwCore
