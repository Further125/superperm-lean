import Superperm.Parametric.TropicalDual

/-!
# `n = 9` Quotient DFA Dual Certificate Specification & Soundness (`r18_d02`, `S(9) ≥ 408,470`)

Pure core Lean 4.35.0 formalization (`0 sorry`, `0 native_decide`, zero Mathlib) of the
dual certificate mathematics for `r18_d02`'s compact bisimulation-quotient DFA proving
`S(9) ≥ 408,470` (tying Almanac `#45`):

- Parameters: `n = 9`, `s = 8`, `D = 46 = n² - 4n + 1`, `P = 9`, `Q = 203` (`ρ = 9/203`).
- Scaled potential: `φ(u) = 8 * d(u)` with `d(u) ∈ {0, …, 17}` (only 18 distinct levels!).
- Because `2 * 203 - 46 * 9 = -8` and `8 * 9 = 72`, every edge dual inequality divides
  exactly by `8`, reducing to `d(v) + ℓ ≤ d(u) + 9 * k` where `k ∈ {1, 2, 3, 4}` for
  `(normal_pos, normal_neg, trunc3, trunc4)`.
- Auxiliary edges (`t2h`, `t3h`, `t5`, `t4_15`): `t5` and `t4_15` hold unconditionally for
  all `d(u), d(v) ∈ {0, …, 17}`, while `t2h`/`t3h` reduce to `d(v) ≤ d(u) + 9`.
- Exact arithmetic bridge: `rem_bare = 7! - 8 = 5,032`, `φ_span = 136/203`,
  `raw(5,032) = 45,271 / 203 > 223`, hence `⌈raw⌉ = 224` and `408,246 + 224 = 408,470`.
- Exact Arch-A tie identity: `rem_archA = 5,038` with `φ(S₀ → C₂) = 568/203` yields the
  exact same rational raw defect `45,271 / 203`.
- Explicit zero-slack verification of the 6-edge critical cycle (`cost = 144`, `cov = 3,248`,
  `9 * 3,248 = 203 * 144`, `d : 13 → 11 → 7 → 9 → 4 → 17 → 13`).
-/

namespace Superperm.SmallN.N9DualCert

open Superperm.Parametric

/-! ## 1. Exact Constants for `r18_d02` (`n = 9`, `ρ = 9/203`) -/

def n9N : Nat := 9
def n9S : Nat := 8
def n9D : Nat := 46
def n9POrd : Nat := 15
def n9B : Nat := 14
def n9LoB : Nat := 12

def n9P : Nat := 9
def n9Q : Nat := 203
def n9PhiScale : Nat := 8
def n9MaxD : Nat := 17
def n9V : Nat := 48418

def n9RootH : Nat := 45291
def n9RootC3 : Nat := 47603
def n9RootC2 : Nat := 48414
def n9RootI0 : Nat := 48415
def n9RootI1 : Nat := 48416
def n9RootI2 : Nat := 48417

def n9Roots : List Nat := [n9RootH, n9RootC3, n9RootC2, n9RootI0, n9RootI1, n9RootI2]

def n9LB4Chan : Nat := 408246
def n9RemBare : Nat := 5032
def n9RemArchA : Nat := 5038
def n9TargetLB : Nat := 408470

/-! ## 2. Exact Transition & Dual Inequality Semantics -/

/-- Default reset root for alphabet symbol `a ∈ {0..29}`. -/
def defaultReset (a : Nat) : Nat :=
  if a < 15 then
    let ell := a + 1
    if ell < n9LoB then n9RootI0
    else if ell = n9LoB then n9RootI1
    else n9RootI2
  else n9RootC2

/-- Run length `ℓ ∈ {1..15}` associated with alphabet symbol `a ∈ {0..29}`. -/
def symEll (a : Nat) : Nat :=
  if a < 15 then a + 1 else a - 14

/-- Edge cost `2 * ℓ` for alphabet symbol `a ∈ {0..29}`. -/
def symCost (a : Nat) : Int :=
  2 * (symEll a : Int)

/-- Edge coverage `46 * ℓ - 8 * k` for run length `ℓ` and slot class `k ∈ {1,2,3,4}`. -/
def symCov (ell k : Nat) : Int :=
  46 * (ell : Int) - 8 * (k : Int)

/-- **Exact factor-of-8 cancellation**:
The unscaled `r18_d02` edge dual inequality `203 * (2*ℓ) - 9 * (46*ℓ - 8*k) + 8*du - 8*dv ≥ 0`
is equivalent to the tiny integer inequality `dv + ℓ ≤ du + 9 * k`. -/
theorem edge_dual_iff_scaled (du dv ell k : Nat) :
    (n9Q : Int) * (2 * (ell : Int)) - (n9P : Int) * symCov ell k +
      (n9PhiScale : Int) * (du : Int) - (n9PhiScale : Int) * (dv : Int) ≥ 0 ↔
    dv + ell ≤ du + 9 * k := by
  unfold n9Q n9P n9PhiScale symCov
  omega

/-- Auxiliary `t2h` and `t3h` edges have `(cost = 0, cov = -8)`. -/
theorem aux_t2h_dual_iff (du dv : Nat) :
    (n9Q : Int) * 0 - (n9P : Int) * (-8) +
      (n9PhiScale : Int) * (du : Int) - (n9PhiScale : Int) * (dv : Int) ≥ 0 ↔
    dv ≤ du + 9 := by
  unfold n9Q n9P n9PhiScale
  omega

/-- Auxiliary `t5` edge `(cost = 30, cov = 650)` holds automatically whenever `du ≤ 17`. -/
theorem aux_t5_dual_auto {du dv : Nat} :
    (n9Q : Int) * 30 - (n9P : Int) * 650 +
      (n9PhiScale : Int) * (du : Int) - (n9PhiScale : Int) * (dv : Int) ≥ 0 ↔
    dv ≤ du + 30 := by
  unfold n9Q n9P n9PhiScale
  omega

/-- Auxiliary `t5` holds unconditionally for all `du, dv ≤ 17`. -/
theorem aux_t5_dual_holds {du dv : Nat} (hdv : dv ≤ 17) :
    (n9Q : Int) * 30 - (n9P : Int) * 650 +
      (n9PhiScale : Int) * (du : Int) - (n9PhiScale : Int) * (dv : Int) ≥ 0 := by
  unfold n9Q n9P n9PhiScale
  omega

/-- Auxiliary `t4[15]` edge `(cost = 30, cov = 658)` holds unconditionally for all `dv ≤ 17`. -/
theorem aux_t4_15_dual_holds {du dv : Nat} (hdv : dv ≤ 17) :
    (n9Q : Int) * 30 - (n9P : Int) * 658 +
      (n9PhiScale : Int) * (du : Int) - (n9PhiScale : Int) * (dv : Int) ≥ 0 := by
  unfold n9Q n9P n9PhiScale
  omega

/-- Default reset for a positive symbol (`a < 15`, `k = 1`, `d(target) = 17`). -/
theorem default_pos_ok_iff (du a : Nat) :
    17 + (a + 1) ≤ du + 9 * 1 ↔ a + 9 ≤ du := by
  omega

/-- Default reset for a negative symbol (`15 ≤ a < 30`, `k = 2`, `d(target) = 17`). -/
theorem default_neg_ok_iff (du a : Nat) :
    17 + (a - 14) ≤ du + 9 * 2 ↔ a - 14 ≤ du + 1 := by
  omega

/-- `trunc3` edge to `rootH` (`k = 3`, `d(rootH) = 17`). -/
theorem trunc3_ok_iff (du ell : Nat) :
    17 + ell ≤ du + 9 * 3 ↔ ell ≤ du + 10 := by
  omega

/-- `trunc4` edge to `rootH` (`k = 4`, `d(rootH) = 17`) holds for all `ell ≤ 15`. -/
theorem trunc4_ok_auto (du ell : Nat) (hell : ell ≤ 15) :
    17 + ell ≤ du + 9 * 4 := by
  omega

/-- A normal edge targeting any vertex with `d(v) ≤ 17` holds automatically when `17 + ell ≤ rhs`. -/
theorem normal_upper_auto {du dv ell k : Nat} (hdv : dv ≤ 17) (h : 17 + ell ≤ du + 9 * k) :
    dv + ell ≤ du + 9 * k := by
  omega

/-! ## 3. Exact Dual Check Predicate for Encoded Row Streams -/

/-- Decodes a 16-bit target code in the compact `r18_d02` stream format:
- `0xffff` = forbidden (`-1`),
- `0xfffe` = `trunc3` (`-3`, target `rootH`, `k = 3`),
- `0xfffd` = `trunc4` (`-4`, target `rootH`, `k = 4`),
- `c < 48418` = explicit transition to state `c` (`k = 1` if `a < 15` else `k = 2`). -/
def codeValid (d : Nat → Nat) (du a c : Nat) : Prop :=
  if c = 0xffff then True
  else if c = 0xfffe then symEll a ≤ du + 10
  else if c = 0xfffd then symEll a ≤ du + 19
  else c < n9V ∧ d c + symEll a ≤ du + 9 * (if a < 15 then 1 else 2)

/-- Soundness of the `codeValid` check: every enabled encoded edge satisfies the unscaled
`ρ = 9/203`, `φ = 8 * d` dual inequality in `Superperm.Parametric`. -/
theorem unscaled_dual_of_codeValid
    (d : Nat → Nat) (hrootH : d n9RootH = 17)
    (u a c : Nat) (hcv : codeValid d (d u) a c) (hne : c ≠ 0xffff) :
    let ell := symEll a
    let (v, k) :=
      if c = 0xfffe then (n9RootH, 3)
      else if c = 0xfffd then (n9RootH, 4)
      else (c, if a < 15 then 1 else 2)
    (n9Q : Int) * (2 * (ell : Int)) - (n9P : Int) * symCov ell k +
      (n9PhiScale : Int) * (d u : Int) - (n9PhiScale : Int) * (d v : Int) ≥ 0 := by
  unfold codeValid at hcv
  simp only [hne, ↓reduceIte] at hcv
  by_cases h3 : c = 0xfffe
  · simp only [h3, ↓reduceIte] at hcv ⊢
    rw [edge_dual_iff_scaled, hrootH]
    omega
  · simp only [h3, ↓reduceIte] at hcv
    by_cases h4 : c = 0xfffd
    · simp only [h4, ↓reduceIte] at hcv
      dsimp only
      rw [if_neg h3, if_pos h4, edge_dual_iff_scaled, hrootH]
      omega
    · simp only [h4, ↓reduceIte] at hcv
      dsimp only
      rw [if_neg h3, if_neg h4, edge_dual_iff_scaled]
      exact hcv.2

/-- Soundness of the default-reset rule: if all 6 roots satisfy `d r = 17`, then every
default-reset edge passing the compact inequality check satisfies the unscaled dual inequality. -/
theorem unscaled_dual_of_default
    (d : Nat → Nat)
    (hI0 : d n9RootI0 = 17) (hI1 : d n9RootI1 = 17) (hI2 : d n9RootI2 = 17)
    (hC2 : d n9RootC2 = 17)
    (u a : Nat)
    (hok : if a < 15 then a + 9 ≤ d u else a - 14 ≤ d u + 1) :
    let ell := symEll a
    let v := defaultReset a
    let k := if a < 15 then 1 else 2
    (n9Q : Int) * (2 * (ell : Int)) - (n9P : Int) * symCov ell k +
      (n9PhiScale : Int) * (d u : Int) - (n9PhiScale : Int) * (d v : Int) ≥ 0 := by
  dsimp only
  rw [edge_dual_iff_scaled]
  unfold defaultReset symEll
  split
  · next hlt =>
    simp only [hlt, ↓reduceIte] at hok ⊢
    split
    · rw [hI0]; omega
    · split
      · rw [hI1]; omega
      · rw [hI2]; omega
  · next hge =>
    simp only [hge, ↓reduceIte] at hok ⊢
    rw [hC2]; omega

/-! ## 4. Universal Walk/Cycle Dual Bounds via `TropicalDual` -/

/-- Any `Automaton` whose edges satisfy the `ρ = 9/203`, `φ(u) = 8 * d(u)` dual inequality
with `d(u) ≤ 17` satisfies `203 * walkCost - 9 * walkCov ≥ -136` on every valid walk. -/
theorem n9_walk_dual_bound
    (A : Automaton) (d : Nat → Nat)
    (hEdge : ∀ e ∈ A.edges,
      (n9Q : Int) * e.cost - (n9P : Int) * e.cov +
        (n9PhiScale : Int) * (d e.u : Int) - (n9PhiScale : Int) * (d e.v : Int) ≥ 0)
    (hMax : ∀ u, u < A.numStates → d u ≤ 17)
    {u w : Nat} {es : List Edge}
    (hu : u < A.numStates) (hw_lt : w < A.numStates)
    (hw : ValidWalk A u w es) :
    203 * walkCost es - 9 * walkCov es ≥ -136 := by
  have h := tropical_dual_potential_theorem A 9 203 0 136 (fun x => 8 * (d x : Int))
    (by
      intro e he
      have he' := hEdge e he
      unfold n9Q n9P n9PhiScale at he'
      exact he')
    (fun x _ => by omega)
    (fun x hx => by have := hMax x hx; omega)
    hu hw_lt hw
  omega

/-- Every valid closed cycle in a dual-certified `n = 9` automaton has `9 * cov ≤ 203 * cost`. -/
theorem n9_cycle_ratio_bound
    (A : Automaton) (d : Nat → Nat)
    (hEdge : ∀ e ∈ A.edges,
      (n9Q : Int) * e.cost - (n9P : Int) * e.cov +
        (n9PhiScale : Int) * (d e.u : Int) - (n9PhiScale : Int) * (d e.v : Int) ≥ 0)
    {u : Nat} {es : List Edge} (hw : ValidWalk A u u es) :
    9 * walkCov es ≤ 203 * walkCost es := by
  have h := tropical_dual_walk_slack A 9 203 (fun x => 8 * (d x : Int))
    (by
      intro e he
      have he' := hEdge e he
      unfold n9Q n9P n9PhiScale at he'
      exact he')
    hw
  omega

/-! ## 5. Exact Arithmetic Bridge to `408,470` -/

/-- Pure-core factorial for zero-Mathlib arithmetic checks. -/
def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

/-- `lb_4chan 9 = 9! + 8! + 7! + 9 - 3 = 408,246`. -/
theorem n9_lb4chan_eq :
    factN 9 + factN 8 + factN 7 + 9 - 3 = 408246 := by
  decide

/-- `rem_bare = 7! - 8 = 5,032`. -/
theorem n9_rem_bare_eq : factN 7 - 8 = 5032 := by
  decide

/-- `raw_bare(5,032) = 45,271 / 203`, strictly greater than `223` (`45,271 > 203 * 223`). -/
theorem n9_raw_bare_exact :
    (9 * 5032 - 17 : Int) = 45271 ∧ 203 * 223 < 45271 ∧ 45271 ≤ 203 * 224 := by
  decide

/-- Exact ceiling deduction: any integer `C` satisfying the `r18_d02` dual bound on
`rem_bare = 5,032` (`cov = 8 * 5,032 = 40,256`, `span = 136`) satisfies `224 ≤ C`,
hence `408,246 + C ≥ 408,470`. -/
theorem n9_defect_ge_224 {C : Int} (h : 203 * C - 9 * (8 * 5032) ≥ -136) :
    224 ≤ C := by
  omega

theorem n9_total_lb_408470 {C : Nat} (h : 203 * (C : Int) - 9 * (8 * 5032) ≥ -136) :
    408470 ≤ n9LB4Chan + C := by
  have hC : 224 ≤ C := by
    have := n9_defect_ge_224 h
    omega
  unfold n9LB4Chan
  omega

/-- Exact Arch-A tie identity (`r18_d02`):
`rem_archA = 5,038` and `φ(S₀ → C₂) = (136 + 9 * 48) / 203 = 568 / 203` yield the
exact same numerator `9 * 5,038 - 568 / 8 = 45,271` as bare `rem = 5,032`. -/
theorem n9_archA_exact_eq_bare :
    136 + 9 * (6 * 8) = 568 ∧
    9 * (8 * 5038) - 568 = 9 * (8 * 5032) - 136 ∧
    9 * (8 * 5032) - 136 = 8 * 45271 := by
  decide

/-! ## 6. Explicit 6-Edge Critical Cycle Verification (`144 / 3,248 = 9 / 203`) -/

/-- The 6-edge critical cycle reported in `r18_d02/summary.json`, with `d = φ / 8`. -/
def critCycle : List Edge :=
  [ ⟨37100, 34027, 22, 498⟩
  , ⟨34027, 32129, 26, 590⟩
  , ⟨32129, 29319, 14, 314⟩
  , ⟨29319, 29149, 28, 636⟩
  , ⟨29149, 45291, 28, 620⟩
  , ⟨45291, 37100, 26, 590⟩ ]

def critD (u : Nat) : Nat :=
  if u = 37100 then 13
  else if u = 34027 then 11
  else if u = 32129 then 7
  else if u = 29319 then 9
  else if u = 29149 then 4
  else if u = 45291 then 17
  else 0

theorem critCycle_cost_cov :
    walkCost critCycle = 144 ∧ walkCov critCycle = 3248 ∧ 9 * 3248 = 203 * 144 := by
  decide

theorem critCycle_all_tight :
    ∀ e ∈ critCycle,
      (203 : Int) * e.cost - 9 * e.cov + 8 * (critD e.u : Int) - 8 * (critD e.v : Int) = 0 := by
  decide

theorem critCycle_valid_walk :
    ValidWalk ⟨48418, critCycle⟩ 37100 37100 critCycle := by
  refine .cons _ _ (by decide) rfl ?_
  refine .cons _ _ (by decide) rfl ?_
  refine .cons _ _ (by decide) rfl ?_
  refine .cons _ _ (by decide) rfl ?_
  refine .cons _ _ (by decide) rfl ?_
  refine .cons _ _ (by decide) rfl (.nil _)

end Superperm.SmallN.N9DualCert

#print axioms Superperm.SmallN.N9DualCert.edge_dual_iff_scaled
#print axioms Superperm.SmallN.N9DualCert.unscaled_dual_of_codeValid
#print axioms Superperm.SmallN.N9DualCert.unscaled_dual_of_default
#print axioms Superperm.SmallN.N9DualCert.n9_walk_dual_bound
#print axioms Superperm.SmallN.N9DualCert.n9_cycle_ratio_bound
#print axioms Superperm.SmallN.N9DualCert.n9_total_lb_408470
#print axioms Superperm.SmallN.N9DualCert.n9_archA_exact_eq_bare
#print axioms Superperm.SmallN.N9DualCert.critCycle_all_tight
