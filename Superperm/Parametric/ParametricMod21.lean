import Superperm.Parametric.TropicalDual

/-!
# R9D02/ParametricMod21.lean

Pure Lean 4 (zero Mathlib imports, zero `sorry`, zero `native_decide`),
kernel-checked formalization of `r8_d07`:
1. **Theorem 4 (Closed-Form Seam-Automaton Dual Potential & All 6 Escape Margins)**
   for ALL `m r0 k1 : Int` with `m ≥ 4`, `k1 ≥ 2`, `r0 ≥ k1 + 2`,
   `d := r0 + k1 - 1`, `t_d := 4m - 3 - 1/d`:
   - Exact integer potential `d * ψ*(u) ∈ [0, 7d + 1]` on EVERY valid state class.
   - ALL **42** symbolic edge, domain, `trunc3`, critical-cycle, and span-bound classes
     matching `r8_d07/dual_bound_proof.py` / `parametric_proofs.json` verbatim.
   - `Δψ* ≤ 7 + 1/d < 4m - 3 - 1/d` (`7d + 1 < d(4m - 3) - 1`), implying `φ_span ≤ ρ_d * s`.
   - Strict positivity of ALL **6** escape margins (`s = 3m`, `D = s² - 2s - 2`,
     `ρ_d = 2 / (D - 2s / t_d)`), cleared of denominators.
2. **Theorem 1 (`n = 21q + 13`, `m = 7q + 4`, `s = 21q + 12`, `ALL q : Nat, q ≥ 1`)**:
   - Exact Bézout coprimality `3*(12q+7) - 4*(9q+5) = 1`, `Nat.gcd = 1`, `7*u - 4*s = 1`.
   - Exact `R0 = (12q+7)*(9q+5) = (12s² - s - 1)/49`, `k1 = 3q + 1`, `k2 = 3q + 2`,
     `d_R8 = R0 + k1 - 1 = 108q² + 126q + 35`, `7*k1 = s - 5`, `7*k2 = s + 2`.
   - Theorem-4 instantiation for ALL `q ≥ 1`.
   - Strict improvement `d_R8(q) < 2*R0(q) - 1 = d_Jung(q)` AND exact rational `ρ_R8(q) > ρ_Jung(q)`.
   - Exact `c_9` leading-term ratio identity **`+(147/32)(n-9)!`** vs Jung `#55`.
3. **Theorem 2 (`n = 21q + 10`, `m = 7q + 3`, `s = 21q + 9`, `ALL q : Nat, q ≥ 1`)**:
   - Exact Bézout coprimality `4*(9q+4) - 3*(12q+5) = 1`, `Nat.gcd = 1`, `7*u - 3*s = 1`.
   - Exact `R0 = (9q+4)*(12q+5) = (12s² + s - 1)/49`, `k1 = R0 - 3q - 2`, `k2 = R0 - 3q - 1`,
     `d_R8 = R0 + k1 - 1 = 216q² + 183q + 37`, `7*(3q+2) = s + 5`, `7*(3q+1) = s - 2`.
   - Theorem-4 instantiation for ALL `q ≥ 1`.
   - Strict improvement `d_R8(q) < 2*R0(q) - 1 = d_Jung(q)` AND exact rational `ρ_R8(q) > ρ_Jung(q)`.
   - Exact `c_10` leading-term ratio identity **`+(343/256)(n-10)!`** vs Jung `#55`.
4. **Concrete Kernel-Verified Integer Lower Bounds (`q = 1`: `n = 31, 34`; `q = 2`: `n = 52, 55`)**
   matching `r8_d07` digit-for-digit and strictly beating Jung `#55` (and Pantone `#34`).
-/

namespace Superperm.Parametric

/-! ## Helpers: Lightweight Pure-Lean-4 `Int` Algebra -/

private theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  if hneg : x < 0 then
    have h2 : (-x) * (-x) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul_neg] at h2
    exact h2
  else
    exact Int.mul_nonneg (by omega) (by omega)

private theorem int_cube_nonneg {x : Int} (hx : x ≥ 0) : x * x * x ≥ 0 :=
  Int.mul_nonneg (Int.mul_nonneg hx hx) hx

private theorem int_pow4_nonneg {x : Int} (hx : x ≥ 0) : x * x * x * x ≥ 0 :=
  Int.mul_nonneg (int_cube_nonneg hx) hx

private theorem mul_coeff2 (a b : Int) (t : Int) : (a * t) * (b * t) = (a * b) * (t * t) := by
  calc (a * t) * (b * t) = a * (t * (b * t)) := Int.mul_assoc _ _ _
    _ = a * (b * (t * t)) := by rw [Int.mul_left_comm t b t]
    _ = (a * b) * (t * t) := (Int.mul_assoc _ _ _).symm

private theorem mul_coeff_sq_lin (a b : Int) (t : Int) :
    (a * (t * t)) * (b * t) = (a * b) * (t * t * t) := by
  calc (a * (t * t)) * (b * t) = a * ((t * t) * (b * t)) := Int.mul_assoc _ _ _
    _ = a * (b * (t * t * t)) := by rw [Int.mul_left_comm (t * t) b t]
    _ = (a * b) * (t * t * t) := (Int.mul_assoc _ _ _).symm

private theorem mul_coeff_lin_cube (a b : Int) (t : Int) :
    (a * t) * (b * (t * t * t)) = (a * b) * (t * t * t * t) := by
  calc (a * t) * (b * (t * t * t)) = a * (t * (b * (t * t * t))) := Int.mul_assoc _ _ _
    _ = a * (b * (t * (t * t * t))) := by rw [Int.mul_left_comm t b _]
    _ = a * (b * (t * t * t * t)) := by
      congr 2; rw [← Int.mul_assoc t (t * t) t, ← Int.mul_assoc t t t]
    _ = (a * b) * (t * t * t * t) := (Int.mul_assoc _ _ _).symm

private theorem mul_coeff_lin_sq (a b : Int) (t : Int) :
    (a * t) * (b * (t * t)) = (a * b) * (t * t * t) := by
  calc (a * t) * (b * (t * t)) = a * (t * (b * (t * t))) := Int.mul_assoc _ _ _
    _ = a * (b * (t * (t * t))) := by rw [Int.mul_left_comm t b _]
    _ = a * (b * (t * t * t)) := by congr 2; exact (Int.mul_assoc t t t).symm
    _ = (a * b) * (t * t * t) := (Int.mul_assoc _ _ _).symm

private theorem mul_coeff_const_l (a b x : Int) : a * (b * x) = (a * b) * x :=
  (Int.mul_assoc a b x).symm

private theorem mul_coeff_const_r (a b x : Int) : (a * x) * b = (a * b) * x := by
  rw [Int.mul_comm (a * x) b, ← Int.mul_assoc, Int.mul_comm b a]

private theorem nat_gcd_eq_one_of_bezout_int (u v : Nat) (a b : Int)
    (h : a * (u : Int) - b * (v : Int) = 1) : Nat.gcd u v = 1 := by
  have hd1 : (Nat.gcd u v : Int) ∣ (u : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left u v)
  have hd2 : (Nat.gcd u v : Int) ∣ (v : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right u v)
  have hsub : (Nat.gcd u v : Int) ∣ a * (u : Int) - b * (v : Int) :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_right hd1) (Int.dvd_mul_of_dvd_right hd2)
  rw [h] at hsub
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hsub)

/-- Exact `ρ_d = 2 / (D - 2s / t_d) = rhoNum / rhoDen` where `tNum = d*(4m-3) - 1`. -/
def rhoNum (m d : Int) : Int := 2 * (d * (4 * m - 3) - 1)
def rhoDen (s m d : Int) : Int := (s * s - 2 * s - 2) * (d * (4 * m - 3) - 1) - 2 * s * d

/-! ## Part 1: Theorem 4 — Closed-Form Seam-Automaton Dual Potential (All 42 Classes) -/

def seamD (r0 k1 : Int) : Int := r0 + k1 - 1
def rcB (d : Int) : Int := -(d + 1)
def rcA (d : Int) : Int := d - 1
def rcBm2 (d : Int) : Int := 3 * d - 1
def rcOne (m d : Int) : Int := (4 * m - 5) * d - 1
def rcBp1 (d : Int) : Int := -(3 * d + 1)
def rcRst (m d : Int) : Int := (4 * m - 3) * d - 1

def psiBase (d : Int) : Int := 4 * d
def psiTop (d : Int) : Int := 7 * d + 1
def seamV1 (r0 d : Int) : Int := psiBase d + d - 2 * r0 - 1
def seamV2 (r0 d : Int) : Int := psiBase d + d - 2 * r0 + 1
def seamV3 (d : Int) : Int := psiBase d - 2

inductive SeamState where
  | B
  | B2
  | BH
  | other1
  | B2cellAux2
  | otherM
  | B0
  | pureEvenA (r : Nat)
  | pureOddB (r : Nat)
  | pureOddA (r : Nat)
  | pureEvenB (r : Nat)
  | postOdd (tier : Nat) (r : Nat)
  | postEven (tier : Nat) (r : Nat)
deriving Repr, DecidableEq

def psiDClosed (r0 k1 : Int) : SeamState → Int
  | .B => 0
  | .B2 => psiTop (seamD r0 k1)
  | .BH => psiTop (seamD r0 k1)
  | .other1 => psiTop (seamD r0 k1)
  | .B2cellAux2 => 0
  | .otherM => psiBase (seamD r0 k1)
  | .B0 => psiBase (seamD r0 k1)
  | .pureEvenA r => psiBase (seamD r0 k1) - 2 * (r : Int)
  | .pureOddB r => psiBase (seamD r0 k1) - seamD r0 k1 - 2 * (r : Int) - 1
  | .pureOddA r => psiBase (seamD r0 k1) - 2 * (r : Int) - 2
  | .pureEvenB r => psiBase (seamD r0 k1) - seamD r0 k1 - 2 * (r : Int) - 3
  | .postOdd 1 r => seamV1 r0 (seamD r0 k1) - 2 * (r : Int)
  | .postOdd 2 r => seamV2 r0 (seamD r0 k1) - 2 * (r : Int)
  | .postOdd _ r => seamV3 (seamD r0 k1) - 2 * (r : Int)
  | .postEven 1 r => seamV1 r0 (seamD r0 k1) - seamD r0 k1 - 2 * (r : Int) - 1
  | .postEven 2 r => seamV2 r0 (seamD r0 k1) - seamD r0 k1 - 2 * (r : Int) - 1
  | .postEven _ r => seamV3 (seamD r0 k1) - seamD r0 k1 - 2 * (r : Int) - 1

def ValidSeamState (r0 k1 : Int) : SeamState → Prop
  | .pureEvenA r => (r : Int) ≤ r0
  | .pureOddB r => (r : Int) ≤ r0 - 1
  | .pureOddA r => (r : Int) ≤ r0 - 1
  | .pureEvenB r => (r : Int) ≤ r0 - 1
  | .postOdd 1 r => (r : Int) ≤ k1 - 1
  | .postOdd 2 r => (r : Int) ≤ k1
  | .postOdd _ r => (r : Int) ≤ r0 - 1
  | .postEven 1 r => (r : Int) ≤ k1 - 1
  | .postEven 2 r => (r : Int) ≤ k1
  | .postEven _ r => (r : Int) ≤ r0 - 1
  | _ => True

/-- **Theorem 4 Range Bound**: for ALL `k1 ≥ 2`, `r0 ≥ k1 + 2`, and EVERY valid state `st`,
`0 ≤ d * ψ*(st) ≤ 7d + 1`. -/
theorem thm4_psi_in_range (r0 k1 : Int) (st : SeamState)
    (hk1 : k1 ≥ 2) (hr0 : r0 ≥ k1 + 2) (hvalid : ValidSeamState r0 k1 st) :
    0 ≤ psiDClosed r0 k1 st ∧ psiDClosed r0 k1 st ≤ psiTop (seamD r0 k1) := by
  cases st with
  | B | B2cellAux2 => simp [psiDClosed, psiTop, seamD]; omega
  | B2 | BH | other1 => simp [psiDClosed, psiTop, seamD]; omega
  | otherM | B0 => simp [psiDClosed, psiBase, psiTop, seamD]; omega
  | pureEvenA r => dsimp [ValidSeamState] at hvalid; simp [psiDClosed, psiBase, psiTop, seamD]; omega
  | pureOddB r => dsimp [ValidSeamState] at hvalid; simp [psiDClosed, psiBase, psiTop, seamD]; omega
  | pureOddA r => dsimp [ValidSeamState] at hvalid; simp [psiDClosed, psiBase, psiTop, seamD]; omega
  | pureEvenB r => dsimp [ValidSeamState] at hvalid; simp [psiDClosed, psiBase, psiTop, seamD]; omega
  | postOdd tier r =>
    match tier with
    | 1 => have hv : (r : Int) ≤ k1 - 1 := hvalid; simp [psiDClosed, seamV1, psiBase, psiTop, seamD]; omega
    | 2 => have hv : (r : Int) ≤ k1 := hvalid; simp [psiDClosed, seamV2, psiBase, psiTop, seamD]; omega
    | 0 => have hv : (r : Int) ≤ r0 - 1 := hvalid; simp [psiDClosed, seamV3, psiBase, psiTop, seamD]; omega
    | _ + 3 => have hv : (r : Int) ≤ r0 - 1 := hvalid; simp [psiDClosed, seamV3, psiBase, psiTop, seamD]; omega
  | postEven tier r =>
    match tier with
    | 1 => have hv : (r : Int) ≤ k1 - 1 := hvalid; simp [psiDClosed, seamV1, psiBase, psiTop, seamD]; omega
    | 2 => have hv : (r : Int) ≤ k1 := hvalid; simp [psiDClosed, seamV2, psiBase, psiTop, seamD]; omega
    | 0 => have hv : (r : Int) ≤ r0 - 1 := hvalid; simp [psiDClosed, seamV3, psiBase, psiTop, seamD]; omega
    | _ + 3 => have hv : (r : Int) ≤ r0 - 1 := hvalid; simp [psiDClosed, seamV3, psiBase, psiTop, seamD]; omega

/-- **Theorem 4 Bundle**: ALL 42 symbolic edge, domain, `trunc3`, critical-cycle, and
span-bound inequality classes from `r8_d07/dual_bound_proof.py` hold simultaneously
for ALL integers `m ≥ 4`, `k1 ≥ 2`, `r0 ≥ k1 + 2`. -/
theorem thm4_all_42_classes (m r0 k1 r : Int)
    (hm : m ≥ 4) (hk1 : k1 ≥ 2) (hr0 : r0 ≥ k1 + 2) :
    let d := seamD r0 k1
    let base := psiBase d
    let top := psiTop d
    let v1 := seamV1 r0 d
    let v2 := seamV2 r0 d
    let v3 := seamV3 d
    let minAux1 := v1 - d - 2 * (k1 - 1) - 1
    let minPureAux1 := base - d - 2 * r0 + 1
    let minAll := base - d - 2 * r0 - 1
    (0 : Int) ≥ 0 ∧                                                          -- 1. exit_any_state_min_0
    rcRst m d + 0 - top = (4 * m - 10) * d - 2 ∧ rcRst m d + 0 - top ≥ 0 ∧  -- 2. reset_2cell_B_to_B2
    rcRst m d + top - top ≥ 0 ∧                                              -- 3. reset_3cell_B2_to_BH
    rcBp1 d + top - base = 0 ∧                                               -- 4. BH_bp1_to_lt2_aux0
    rcBm2 d + top - base = 6 * d ∧                                           -- 5. BH_to_other_m
    rcB d + top - base = 2 * d ∧                                             -- 6. BH_to_b_lt2_aux0
    rcA d + top - (base - 2) = 4 * d + 2 ∧                                   -- 7. BH_to_a_len1
    rcOne m d + top - top ≥ 0 ∧                                              -- 8. BH_to_other_1
    rcB d + base - (base - d - 1) = 0 ∧                                      -- 9. B0_to_B1_len1
    rcB d + (base - d - 2 * r0) - 0 = 2 * k1 - 3 ∧                          -- 10. B1_max_to_B2
    (2 * k1 - 3 : Int) ≥ 1 ∧                                                 -- 11. B1_to_B2_min_k1_2
    rcOne m d - top ≥ 0 ∧                                                    -- 12. B2_forced_to_other_1_m_ge_4
    minAll = d + 2 * k1 - 3 ∧ minAll ≥ 0 ∧                                   -- 13. psi_nonneg_min_pure_2r0
    rcRst m d - top ≥ 0 ∧                                                    -- 14. dom_reset_2cell_nonneg
    rcOne m d - top ≥ 0 ∧                                                    -- 15. dom_B2_to_other_1_nonneg
    minAll ≥ 0 ∧                                                             -- 16. dom_min_all_nonneg
    d * (4 * m - 3) - 1 - top > 0 ∧                                          -- 17. dom_span_lt_t_d
    rcB d + (base - 2 * r) - (base - d - 2 * r - 1) = 0 ∧                   -- 18. pure_even_a_to_B
    rcA d + (base - d - 2 * r - 1) - (base - 2 * r - 2) = 0 ∧               -- 19. pure_odd_B_to_a
    rcB d + (base - 2 * r - 2) - (base - d - 2 * r - 3) = 0 ∧               -- 20. pure_odd_a_to_B
    rcA d + (base - d - 2 * r - 3) - (base - 2 * r - 4) = 0 ∧               -- 21. pure_even_B_to_a
    (base - 2 * k1) + rcA d - v3 = r0 - k1 ∧ (base - 2 * k1) + rcA d - v3 ≥ 2 ∧            -- 22. seam_from_short_L1_lt_2k1
    (base - 2 * k1 - 2) + rcA d - v2 = 2 * r0 - 2 * k1 - 4 ∧
      (base - 2 * k1 - 2) + rcA d - v2 ≥ 0 ∧                                               -- 23. seam_from_mid_L1_2k1_2k1p1
    (base - 2 * r0) + rcA d - v1 = 0 ∧                                                     -- 24. seam_from_long_L1_ge_2k1p2
    rcB d - 2 * r - (-d - 2 * r - 1) = 0 ∧                                                 -- 25. post_seam_a_to_B
    rcA d + (-d - 2 * r - 1) - (-2 * r - 2) = 0 ∧                                          -- 26. post_seam_B_to_a
    (v1 - 2 * (k1 - 1)) + rcA d - v3 = 0 ∧                                                 -- 27. dbl_seam_from_v1_at_max_r
    (v2 - 2 * (k1 - 1)) + rcA d - v3 = 2 ∧                                                 -- 28. dbl_seam_from_v2_r_lt_k1
    (v2 - 2 * k1) + rcA d - v2 = r0 - k1 - 2 ∧ (v2 - 2 * k1) + rcA d - v2 ≥ 0 ∧           -- 29. dbl_seam_from_v2_r_eq_k1
    (v3 - 2 * (k1 - 1)) + rcA d - v3 = r0 - k1 ∧ (v3 - 2 * (k1 - 1)) + rcA d - v3 ≥ 2 ∧   -- 30. dbl_seam_from_v3_r_le_k1m1
    (v3 - 2 * k1) + rcA d - v2 = 2 * r0 - 2 * k1 - 4 ∧
      (v3 - 2 * k1) + rcA d - v2 ≥ 0 ∧                                                     -- 31. dbl_seam_from_v3_r_eq_k1
    (v3 - 2 * (r0 - 1)) + rcA d - v1 = 0 ∧                                                 -- 32. dbl_seam_from_v3_r_max_r0m1
    minPureAux1 + rcBm2 d - base = 2 * (k1 - 1) ∧ minPureAux1 + rcBm2 d - base ≥ 2 ∧      -- 33. exit_bm2_from_min_pure_B
    minAux1 + rcBm2 d - base = d - 3 ∧ minAux1 + rcBm2 d - base ≥ 2 ∧                      -- 34. exit_bm2_from_min_v1_B
    minAux1 + rcOne m d - top ≥ 0 ∧                                                         -- 35. exit_1_from_min_v1_B
    minAux1 + rcB d - 0 = d - 3 ∧ minAux1 + rcB d - 0 ≥ 2 ∧                                -- 36. exit_B2_from_min_v1_B
    minAll + rcB d = 2 * (k1 - 2) ∧ minAll + rcB d ≥ 0 ∧                                   -- 37. exit_B2_from_pure_2r0_B
    minAll + rcOne m d - top = (4 * m - 11) * d + 2 * k1 - 5 ∧
      minAll + rcOne m d - top ≥ 0 ∧                                                        -- 38. exit_1_from_pure_2r0_B
    minAux1 + rcBp1 d + 2 * rcRst m d - top ≥ 0 ∧                                          -- 39. trunc3_worst_from_min_v1
    minAll + rcBp1 d + 2 * rcRst m d - top ≥ 0 ∧                                           -- 40. trunc3_worst_from_pure_2r0
    (r0 + k1 - 2) * rcB d + (r0 + k1) * rcA d = 0 ∧                                        -- 41. critical_cycle_exact_zero
    d * (4 * m - 3) - 1 - top > 0 := by                                                    -- 42. phi_span_le_rho_s_all_m_ge_4
  dsimp only [seamD, rcB, rcA, rcBm2, rcOne, rcBp1, rcRst, psiBase, psiTop, seamV1, seamV2, seamV3]
  have hd : r0 + k1 - 1 ≥ 5 := by omega
  have hmul_ge (a c : Int) (ha : a ≥ c) (hc : c ≥ 0) : a * (r0 + k1 - 1) ≥ c * 5 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hd hc) (Int.mul_le_mul_of_nonneg_right ha (by omega))
  have h4m10 : (4 * m - 10) * (r0 + k1 - 1) ≥ 30 := hmul_ge (4 * m - 10) 6 (by omega) (by decide)
  have h4m12 : (4 * m - 12) * (r0 + k1 - 1) ≥ 20 := hmul_ge (4 * m - 12) 4 (by omega) (by decide)
  have h4m11 : (4 * m - 11) * (r0 + k1 - 1) ≥ 25 := hmul_ge (4 * m - 11) 5 (by omega) (by decide)
  have h4m3 : (4 * m - 3) * (r0 + k1 - 1) ≥ 65 := hmul_ge (4 * m - 3) 13 (by omega) (by decide)
  have h4m5 : (4 * m - 5) * (r0 + k1 - 1) ≥ 55 := hmul_ge (4 * m - 5) 11 (by omega) (by decide)
  have h8m14 : (8 * m - 14) * (r0 + k1 - 1) ≥ 90 := hmul_ge (8 * m - 14) 18 (by omega) (by decide)
  have h8m15 : (8 * m - 15) * (r0 + k1 - 1) ≥ 85 := hmul_ge (8 * m - 15) 17 (by omega) (by decide)
  have heq_r2 : (4 * m - 3) * (r0 + k1 - 1) - 1 + 0 - (7 * (r0 + k1 - 1) + 1) =
      (4 * m - 10) * (r0 + k1 - 1) - 2 := by
    have h1 : (4 * m - 10) * (r0 + k1 - 1) = (4 * m - 3) * (r0 + k1 - 1) - 7 * (r0 + k1 - 1) := by
      rw [show 4 * m - 10 = (4 * m - 3) - 7 by omega, Int.sub_mul]
    omega
  have heq_12 : (4 * m - 5) * (r0 + k1 - 1) - 1 - (7 * (r0 + k1 - 1) + 1) =
      (4 * m - 12) * (r0 + k1 - 1) - 2 := by
    have h1 : (4 * m - 12) * (r0 + k1 - 1) = (4 * m - 5) * (r0 + k1 - 1) - 7 * (r0 + k1 - 1) := by
      rw [show 4 * m - 12 = (4 * m - 5) - 7 by omega, Int.sub_mul]
    omega
  have heq_35 : (4 * (r0 + k1 - 1) + (r0 + k1 - 1) - 2 * r0 - 1 - (r0 + k1 - 1) -
      2 * (k1 - 1) - 1) + ((4 * m - 5) * (r0 + k1 - 1) - 1) - (7 * (r0 + k1 - 1) + 1) =
      (4 * m - 10) * (r0 + k1 - 1) - 4 := by
    have h1 : (4 * m - 10) * (r0 + k1 - 1) = (4 * m - 5) * (r0 + k1 - 1) - 5 * (r0 + k1 - 1) := by
      rw [show 4 * m - 10 = (4 * m - 5) - 5 by omega, Int.sub_mul]
    omega
  have heq_38 : (4 * (r0 + k1 - 1) - (r0 + k1 - 1) - 2 * r0 - 1) +
      ((4 * m - 5) * (r0 + k1 - 1) - 1) - (7 * (r0 + k1 - 1) + 1) =
      (4 * m - 11) * (r0 + k1 - 1) + 2 * k1 - 5 := by
    have h1 : (4 * m - 11) * (r0 + k1 - 1) = (4 * m - 5) * (r0 + k1 - 1) - 6 * (r0 + k1 - 1) := by
      rw [show 4 * m - 11 = (4 * m - 5) - 6 by omega, Int.sub_mul]
    omega
  have heq_39 : (4 * (r0 + k1 - 1) + (r0 + k1 - 1) - 2 * r0 - 1 - (r0 + k1 - 1) -
      2 * (k1 - 1) - 1) + -(3 * (r0 + k1 - 1) + 1) + 2 * ((4 * m - 3) * (r0 + k1 - 1) - 1) -
      (7 * (r0 + k1 - 1) + 1) =
      (8 * m - 14) * (r0 + k1 - 1) - 6 := by
    have h1 : 2 * ((4 * m - 3) * (r0 + k1 - 1)) = (8 * m - 6) * (r0 + k1 - 1) := by
      rw [← Int.mul_assoc, show 2 * (4 * m - 3) = 8 * m - 6 by omega]
    have h2 : (8 * m - 14) * (r0 + k1 - 1) = (8 * m - 6) * (r0 + k1 - 1) - 8 * (r0 + k1 - 1) := by
      rw [show 8 * m - 14 = (8 * m - 6) - 8 by omega, Int.sub_mul]
    rw [Int.mul_sub 2 ((4 * m - 3) * (r0 + k1 - 1)) 1, Int.mul_one, h1]; omega
  have heq_40 : (4 * (r0 + k1 - 1) - (r0 + k1 - 1) - 2 * r0 - 1) + -(3 * (r0 + k1 - 1) + 1) +
      2 * ((4 * m - 3) * (r0 + k1 - 1) - 1) - (7 * (r0 + k1 - 1) + 1) =
      (8 * m - 15) * (r0 + k1 - 1) + (2 * k1 - 7) := by
    have h1 : 2 * ((4 * m - 3) * (r0 + k1 - 1)) = (8 * m - 6) * (r0 + k1 - 1) := by
      rw [← Int.mul_assoc, show 2 * (4 * m - 3) = 8 * m - 6 by omega]
    have h2 : (8 * m - 15) * (r0 + k1 - 1) = (8 * m - 6) * (r0 + k1 - 1) - 9 * (r0 + k1 - 1) := by
      rw [show 8 * m - 15 = (8 * m - 6) - 9 by omega, Int.sub_mul]
    rw [Int.mul_sub 2 ((4 * m - 3) * (r0 + k1 - 1)) 1, Int.mul_one, h1]; omega
  have heq_41 : (r0 + k1 - 2) * -(r0 + k1 - 1 + 1) + (r0 + k1) * (r0 + k1 - 1 - 1) = 0 := by
    have ha : -(r0 + k1 - 1 + 1) = -(r0 + k1) := by omega
    have hb : r0 + k1 - 1 - 1 = r0 + k1 - 2 := by omega
    rw [ha, hb, Int.mul_neg, Int.mul_comm (r0 + k1 - 2) (r0 + k1)]; omega
  have hcomm_d : (r0 + k1 - 1) * (4 * m - 3) = (4 * m - 3) * (r0 + k1 - 1) := Int.mul_comm _ _
  exact ⟨
    by omega,                       -- 1
    heq_r2, by omega,               -- 2
    by omega,                       -- 3
    by omega,                       -- 4
    by omega,                       -- 5
    by omega,                       -- 6
    by omega,                       -- 7
    by omega,                       -- 8
    by omega,                       -- 9
    by omega,                       -- 10
    by omega,                       -- 11
    by omega,                       -- 12
    by omega, by omega,             -- 13
    by omega,                       -- 14
    by omega,                       -- 15
    by omega,                       -- 16
    by omega,                       -- 17
    by omega,                       -- 18
    by omega,                       -- 19
    by omega,                       -- 20
    by omega,                       -- 21
    by omega, by omega,             -- 22
    by omega, by omega,             -- 23
    by omega,                       -- 24
    by omega,                       -- 25
    by omega,                       -- 26
    by omega,                       -- 27
    by omega,                       -- 28
    by omega, by omega,             -- 29
    by omega, by omega,             -- 30
    by omega, by omega,             -- 31
    by omega,                       -- 32
    by omega, by omega,             -- 33
    by omega, by omega,             -- 34
    by omega,                       -- 35
    by omega, by omega,             -- 36
    by omega, by omega,             -- 37
    heq_38, by omega,               -- 38
    by omega,                       -- 39
    by omega,                       -- 40
    heq_41,                         -- 41
    by rw [hcomm_d]; omega          -- 42
  ⟩

private theorem q0_expand (t : Int) :
    (9 * (t * t) + 66 * t + 118) * (4 * t + 12) - (6 * t + 24) =
    36 * (t * t * t) + 372 * (t * t) + 1258 * t + 1392 := by
  simp only [Int.add_mul, Int.mul_add]
  rw [mul_coeff_sq_lin 9 4 t, mul_coeff_const_r 9 12 (t * t),
      mul_coeff2 66 4 t, mul_coeff_const_r 66 12 t]
  rw [show (9 : Int) * 4 = 36 by decide, show (9 : Int) * 12 = 108 by decide,
      show (66 : Int) * 4 = 264 by decide, show (66 : Int) * 12 = 792 by decide]
  omega

private theorem mul_Q0_lin (c2 : Int) (t : Int) :
    (3 * t + c2) * (36 * (t * t * t) + 372 * (t * t) + 1258 * t + 1392) =
    108 * (t * t * t * t) + (1116 + 36 * c2) * (t * t * t) +
      (3774 + 372 * c2) * (t * t) + (4176 + 1258 * c2) * t + 1392 * c2 := by
  simp only [Int.add_mul, Int.mul_add]
  rw [mul_coeff_lin_cube 3 36 t, mul_coeff_lin_sq 3 372 t, mul_coeff2 3 1258 t,
      mul_coeff_const_r 3 1392 t,
      mul_coeff_const_l c2 36 (t * t * t), mul_coeff_const_l c2 372 (t * t),
      mul_coeff_const_l c2 1258 t]
  rw [show (3 : Int) * 36 = 108 by decide, show (3 : Int) * 372 = 1116 by decide,
      show (3 : Int) * 1258 = 3774 by decide, show (3 : Int) * 1392 = 4176 by decide,
      Int.mul_comm c2 36, Int.mul_comm c2 372, Int.mul_comm c2 1258, Int.mul_comm c2 1392]
  omega

/-- **Theorem 4 All-6 Escape Margins**: for ALL `m ≥ 4`, `k1 ≥ 2`, `r0 ≥ k1 + 2`,
setting `s = 3m`, `D = s² - 2s - 2`, `d = r0 + k1 - 1`, `tNum = d*(4m-3) - 1`,
`P = 2*d`, `Q = D*tNum - 2*s*d`, we have `7d + 1 < tNum` (so `φ_span_ub < ρ_d * s`),
`Q > 0`, AND all 6 escape-margin inequalities hold strictly (`> 0`). -/
theorem thm4_all_6_escape_margins (m r0 k1 : Int)
    (hm : m ≥ 4) (hk1 : k1 ≥ 2) (hr0 : r0 ≥ k1 + 2) :
    let s := 3 * m
    let dPoly := s * s - 2 * s - 2
    let d := r0 + k1 - 1
    let tNum := d * (4 * m - 3) - 1
    let P := 2 * d
    let Q := dPoly * tNum - 2 * s * d
    7 * d + 1 < tNum ∧
    Q > 0 ∧
    Q * 1 - P * (s - 1) - P * s > 0 ∧
    Q * 3 - P * (dPoly + s - 1) - P * s > 0 ∧
    Q * (s - 2) - P * (dPoly + s + 2) - P * s > 0 ∧
    Q * (s + 1) - P * (dPoly + s + 1) - 2 * P * s > 0 ∧
    Q * (s + 1) - P * (2 * dPoly + s + 3) - P * s > 0 ∧
    Q * 1 - P * (s - 1) - P * s > 0 := by
  dsimp only
  let d : Int := r0 + k1 - 1
  have hd : d ≥ 5 := by dsimp [d]; omega
  have htn : d * (4 * m - 3) - 1 ≥ d * 13 - 1 := by
    have := Int.mul_le_mul_of_nonneg_left (show 4 * m - 3 ≥ 13 by omega) (show 0 ≤ d by omega)
    omega
  have hspan : 7 * d + 1 < d * (4 * m - 3) - 1 := by omega
  let t : Int := m - 4
  have ht : t ≥ 0 := by dsimp [t]; omega
  have hm_eq : m = t + 4 := by dsimp [t]; omega
  have hD_eq : (3 * m) * (3 * m) - 2 * (3 * m) - 2 = 9 * (t * t) + 66 * t + 118 := by
    have hs : 3 * m = 3 * t + 12 := by rw [hm_eq]; omega
    rw [hs]
    simp only [Int.add_mul, Int.mul_add]
    rw [mul_coeff2 3 3 t, show (3 : Int) * 3 = 9 by decide]
    omega
  have htn_ge : d * (4 * m - 3) - 1 ≥ d * (4 * t + 12) := by
    have h1 : d * (4 * m - 3) = d * (4 * t + 13) := by rw [hm_eq]; congr 1; omega
    rw [h1, show 4 * t + 13 = (4 * t + 12) + 1 by omega, Int.mul_add, Int.mul_one]
    omega
  have ht2 : t * t ≥ 0 := int_sq_nonneg t
  have ht3 : t * t * t ≥ 0 := int_cube_nonneg ht
  have ht4 : t * t * t * t ≥ 0 := int_pow4_nonneg ht
  have hD_nn : 9 * (t * t) + 66 * t + 118 ≥ 0 := by omega
  let Dval : Int := 9 * (t * t) + 66 * t + 118
  let Q0 : Int := Dval * (4 * t + 12) - (6 * t + 24)
  have hQ0_val : Q0 = 36 * (t * t * t) + 372 * (t * t) + 1258 * t + 1392 := by
    dsimp [Q0, Dval]; exact q0_expand t
  have hQ0_pos : Q0 > 0 := by omega
  have hQ_ge : ((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d ≥
      Q0 * d := by
    rw [hD_eq]
    have hmul : Dval * (d * (4 * m - 3) - 1) ≥ Dval * (d * (4 * t + 12)) :=
      Int.mul_le_mul_of_nonneg_left htn_ge hD_nn
    have hlin : Dval * (d * (4 * t + 12)) - 2 * (3 * m) * d = Q0 * d := by
      have ha : Dval * (d * (4 * t + 12)) = (Dval * (4 * t + 12)) * d := by
        rw [Int.mul_comm d (4 * t + 12), ← Int.mul_assoc]
      rw [ha, show 2 * (3 * m) = 6 * t + 24 by rw [hm_eq]; omega]
      exact (Int.sub_mul (Dval * (4 * t + 12)) (6 * t + 24) d).symm
    change Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d ≥ Q0 * d
    omega
  have hQd_pos : Q0 * d > 0 := Int.mul_pos hQ0_pos (by omega)
  have hQ_pos : ((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d > 0 := by
    omega
  have hcomm_2d (A : Int) : 2 * A * d = 2 * d * A := by
    rw [Int.mul_assoc, Int.mul_comm A d, ← Int.mul_assoc]
  have hcomm_Qd (c : Int) : c * Q0 * d = Q0 * d * c := by
    calc c * Q0 * d = Q0 * c * d := by rw [Int.mul_comm c Q0]
      _ = Q0 * (c * d) := Int.mul_assoc _ _ _
      _ = Q0 * (d * c) := by rw [Int.mul_comm c d]
      _ = Q0 * d * c := (Int.mul_assoc _ _ _).symm
  have h108 : 108 * (t * t * t * t) ≥ 0 := Int.mul_nonneg (by decide) ht4
  have h1476 : 1476 * (t * t * t) ≥ 0 := Int.mul_nonneg (by decide) ht3
  have h1584 : 1584 * (t * t * t) ≥ 0 := Int.mul_nonneg (by decide) ht3
  have hm1_ok : Q0 - 2 * (6 * t + 23) > 0 := by omega
  have hm2_ok : 3 * Q0 - 2 * (Dval + 6 * t + 23) > 0 := by dsimp [Dval]; omega
  have hm3_ok : (3 * t + 10) * Q0 - 2 * (Dval + 6 * t + 26) > 0 := by
    rw [hQ0_val, mul_Q0_lin 10 t]; dsimp [Dval]; omega
  have hm4_ok : (3 * t + 13) * Q0 - 2 * (Dval + 9 * t + 37) > 0 := by
    rw [hQ0_val, mul_Q0_lin 13 t]; dsimp [Dval]; omega
  have hm5_ok : (3 * t + 13) * Q0 - 2 * (2 * Dval + 6 * t + 27) > 0 := by
    rw [hQ0_val, mul_Q0_lin 13 t]; dsimp [Dval]; omega
  have h_pos_d : d > 0 := by omega
  -- Helper proving `Q * mult - 2*d*coeff1 - k*2*d*s > 0`
  have finish_m1 : Q0 * d - 2 * d * (3 * m - 1) - 2 * d * (3 * m) > 0 := by
    have h1 := Int.mul_pos hm1_ok h_pos_d
    rw [Int.sub_mul, hcomm_2d] at h1
    have hsum : 2 * d * (6 * t + 23) = 2 * d * (3 * m - 1) + 2 * d * (3 * m) := by
      rw [← Int.mul_add, hm_eq]; congr 1; omega
    omega
  have hQ_geD : Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d ≥ Q0 * d := by
    dsimp only [Dval]; rw [← hD_eq]; exact hQ_ge
  have finish_m1_goal :
      (((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * 1 -
      2 * d * (3 * m - 1) - 2 * d * (3 * m) > 0 := by
    rw [Int.mul_one]; omega
  refine ⟨hspan, hQ_pos, finish_m1_goal, ?_, ?_, ?_, ?_, finish_m1_goal⟩
  · have h1 := Int.mul_pos hm2_ok h_pos_d
    rw [Int.sub_mul, hcomm_Qd 3, hcomm_2d] at h1
    have hsum : 2 * d * (Dval + 6 * t + 23) = 2 * d * (Dval + 3 * m - 1) + 2 * d * (3 * m) := by
      rw [← Int.mul_add, hm_eq]; congr 1; omega
    change (((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * 3 -
      2 * d * (((3 * m) * (3 * m) - 2 * (3 * m) - 2) + 3 * m - 1) - 2 * d * (3 * m) > 0
    rw [hD_eq]; change (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * 3 -
      2 * d * (Dval + 3 * m - 1) - 2 * d * (3 * m) > 0
    omega
  · have h1 := Int.mul_pos hm3_ok h_pos_d
    have hsc : 3 * m - 2 = 3 * t + 10 := by rw [hm_eq]; omega
    rw [Int.sub_mul, hcomm_Qd (3 * t + 10), hcomm_2d, ← hsc] at h1
    have hsum : 2 * d * (Dval + 6 * t + 26) = 2 * d * (Dval + 3 * m + 2) + 2 * d * (3 * m) := by
      rw [← Int.mul_add, hm_eq]; congr 1; omega
    have h3 : Q0 * d * (3 * m - 2) ≤
        (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m - 2) :=
      Int.mul_le_mul_of_nonneg_right hQ_geD (by omega)
    change (((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m - 2) -
      2 * d * (((3 * m) * (3 * m) - 2 * (3 * m) - 2) + 3 * m + 2) - 2 * d * (3 * m) > 0
    rw [hD_eq]; change (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m - 2) -
      2 * d * (Dval + 3 * m + 2) - 2 * d * (3 * m) > 0
    omega
  · have h1 := Int.mul_pos hm4_ok h_pos_d
    have hsc : 3 * m + 1 = 3 * t + 13 := by rw [hm_eq]; omega
    rw [Int.sub_mul, hcomm_Qd (3 * t + 13), hcomm_2d, ← hsc] at h1
    have hsum : 2 * d * (Dval + 9 * t + 37) = 2 * d * (Dval + 3 * m + 1) + 2 * (2 * d) * (3 * m) := by
      have ha : 2 * (2 * d) * (3 * m) = 2 * d * (6 * m) := by
        calc 2 * (2 * d) * (3 * m) = 2 * d * (2 * (3 * m)) := by
              rw [Int.mul_comm 2 (2 * d), Int.mul_assoc]
          _ = 2 * d * (6 * m) := by rw [show 2 * (3 * m) = 6 * m by omega]
      rw [ha, ← Int.mul_add, hm_eq]; congr 1; omega
    have h3 : Q0 * d * (3 * m + 1) ≤
        (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m + 1) :=
      Int.mul_le_mul_of_nonneg_right hQ_geD (by omega)
    change (((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m + 1) -
      2 * d * (((3 * m) * (3 * m) - 2 * (3 * m) - 2) + 3 * m + 1) - 2 * (2 * d) * (3 * m) > 0
    rw [hD_eq]; change (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m + 1) -
      2 * d * (Dval + 3 * m + 1) - 2 * (2 * d) * (3 * m) > 0
    omega
  · have h1 := Int.mul_pos hm5_ok h_pos_d
    have hsc : 3 * m + 1 = 3 * t + 13 := by rw [hm_eq]; omega
    rw [Int.sub_mul, hcomm_Qd (3 * t + 13), hcomm_2d, ← hsc] at h1
    have hsum : 2 * d * (2 * Dval + 6 * t + 27) = 2 * d * (2 * Dval + 3 * m + 3) + 2 * d * (3 * m) := by
      rw [← Int.mul_add, hm_eq]; congr 1; omega
    have h3 : Q0 * d * (3 * m + 1) ≤
        (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m + 1) :=
      Int.mul_le_mul_of_nonneg_right hQ_geD (by omega)
    change (((3 * m) * (3 * m) - 2 * (3 * m) - 2) * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m + 1) -
      2 * d * (2 * ((3 * m) * (3 * m) - 2 * (3 * m) - 2) + 3 * m + 3) - 2 * d * (3 * m) > 0
    rw [hD_eq]; change (Dval * (d * (4 * m - 3) - 1) - 2 * (3 * m) * d) * (3 * m + 1) -
      2 * d * (2 * Dval + 3 * m + 3) - 2 * d * (3 * m) > 0
    omega

/-! ## Part 2: Universal Strict Ratio Gain Identity & Theorem 1 (`n = 21q + 13`, ALL `q ≥ 1`) -/

theorem rho_diff_numerator_identity (s m dR dJ : Int) :
    rhoNum m dR * rhoDen s m dJ - rhoNum m dJ * rhoDen s m dR = 4 * s * (dJ - dR) := by
  unfold rhoNum rhoDen
  have h1 :
      2 * (dR * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dJ * (4 * m - 3) - 1) - 2 * s * dJ) =
      2 * (dR * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dJ * (4 * m - 3) - 1)) -
      4 * s * (dJ * (dR * (4 * m - 3) - 1)) := by
    rw [Int.mul_sub]; congr 1
    calc 2 * (dR * (4 * m - 3) - 1) * (2 * s * dJ)
        = (2 * (2 * s)) * (dJ * (dR * (4 * m - 3) - 1)) := by
          let A := dR * (4 * m - 3) - 1
          change 2 * A * (2 * s * dJ) = (2 * (2 * s)) * (dJ * A)
          calc 2 * A * (2 * s * dJ) = 2 * (A * (2 * s * dJ)) := Int.mul_assoc _ _ _
            _ = 2 * ((2 * s) * (A * dJ)) := by rw [Int.mul_left_comm A (2 * s) dJ]
            _ = 2 * ((2 * s) * (dJ * A)) := by rw [Int.mul_comm A dJ]
            _ = (2 * (2 * s)) * (dJ * A) := (Int.mul_assoc _ _ _).symm
      _ = 4 * s * (dJ * (dR * (4 * m - 3) - 1)) := by
          rw [← Int.mul_assoc 2 2 s, show (2 : Int) * 2 = 4 by decide]
  have h2 :
      2 * (dJ * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dR * (4 * m - 3) - 1) - 2 * s * dR) =
      2 * (dJ * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dR * (4 * m - 3) - 1)) -
      4 * s * (dR * (dJ * (4 * m - 3) - 1)) := by
    rw [Int.mul_sub]; congr 1
    calc 2 * (dJ * (4 * m - 3) - 1) * (2 * s * dR)
        = (2 * (2 * s)) * (dR * (dJ * (4 * m - 3) - 1)) := by
          let B := dJ * (4 * m - 3) - 1
          change 2 * B * (2 * s * dR) = (2 * (2 * s)) * (dR * B)
          calc 2 * B * (2 * s * dR) = 2 * (B * (2 * s * dR)) := Int.mul_assoc _ _ _
            _ = 2 * ((2 * s) * (B * dR)) := by rw [Int.mul_left_comm B (2 * s) dR]
            _ = 2 * ((2 * s) * (dR * B)) := by rw [Int.mul_comm B dR]
            _ = (2 * (2 * s)) * (dR * B) := (Int.mul_assoc _ _ _).symm
      _ = 4 * s * (dR * (dJ * (4 * m - 3) - 1)) := by
          rw [← Int.mul_assoc 2 2 s, show (2 : Int) * 2 = 4 by decide]
  have hsym :
      2 * (dR * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dJ * (4 * m - 3) - 1)) =
      2 * (dJ * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dR * (4 * m - 3) - 1)) := by
    let D := s * s - 2 * s - 2
    let A := dR * (4 * m - 3) - 1
    let B := dJ * (4 * m - 3) - 1
    change 2 * A * (D * B) = 2 * B * (D * A)
    calc 2 * A * (D * B) = 2 * (A * (D * B)) := Int.mul_assoc _ _ _
      _ = 2 * (D * (A * B)) := by rw [Int.mul_left_comm A D B]
      _ = 2 * (D * (B * A)) := by rw [Int.mul_comm A B]
      _ = 2 * (B * (D * A)) := by rw [Int.mul_left_comm D B A]
      _ = 2 * B * (D * A) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2]
  have hcancel : dR * (dJ * (4 * m - 3) - 1) - dJ * (dR * (4 * m - 3) - 1) = dJ - dR := by
    rw [Int.mul_sub dR (dJ * (4 * m - 3)) 1, Int.mul_sub dJ (dR * (4 * m - 3)) 1, Int.mul_one, Int.mul_one]
    have hc : dR * (dJ * (4 * m - 3)) = dJ * (dR * (4 * m - 3)) := Int.mul_left_comm dR dJ _
    omega
  calc (2 * (dR * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dJ * (4 * m - 3) - 1)) -
        4 * s * (dJ * (dR * (4 * m - 3) - 1))) -
       (2 * (dJ * (4 * m - 3) - 1) * ((s * s - 2 * s - 2) * (dR * (4 * m - 3) - 1)) -
        4 * s * (dR * (dJ * (4 * m - 3) - 1)))
      = 4 * s * (dR * (dJ * (4 * m - 3) - 1)) - 4 * s * (dJ * (dR * (4 * m - 3) - 1)) := by rw [hsym]; omega
    _ = 4 * s * (dR * (dJ * (4 * m - 3) - 1) - dJ * (dR * (4 * m - 3) - 1)) := (Int.mul_sub _ _ _).symm
    _ = 4 * s * (dJ - dR) := by rw [hcancel]

def thm1S (q : Nat) : Nat := 21 * q + 12
def thm1M (q : Nat) : Nat := 7 * q + 4
def thm1U (q : Nat) : Nat := 12 * q + 7
def thm1V (q : Nat) : Nat := 9 * q + 5
def thm1R0 (q : Nat) : Nat := thm1U q * thm1V q
def thm1K1 (q : Nat) : Nat := 3 * q + 1
def thm1K2 (q : Nat) : Nat := 3 * q + 2
def thm1DR8 (q : Nat) : Nat := 108 * q * q + 126 * q + 35
def thm1DJung (q : Nat) : Nat := 2 * thm1R0 q - 1

theorem thm1_all_q (q : Nat) (hq : q ≥ 1) :
    3 * (thm1U q : Int) - 4 * (thm1V q : Int) = 1 ∧
    7 * (thm1U q : Int) - 4 * (thm1S q : Int) = 1 ∧
    Nat.gcd (thm1U q) (thm1V q) = 1 ∧
    49 * (thm1R0 q : Int) = 12 * ((thm1S q : Int) * (thm1S q : Int)) - (thm1S q : Int) - 1 ∧
    thm1R0 q + thm1K1 q - 1 = thm1DR8 q ∧
    7 * (thm1K1 q : Int) = (thm1S q : Int) - 5 ∧
    7 * (thm1K2 q : Int) = (thm1S q : Int) + 2 ∧
    thm1M q ≥ 4 ∧ thm1K1 q ≥ 2 ∧ thm1R0 q ≥ thm1K1 q + 2 ∧
    thm1DR8 q < thm1DJung q ∧
    (thm1DJung q : Int) = 216 * ((q : Int) * (q : Int)) + 246 * (q : Int) + 69 ∧
    (thm1DJung q : Int) - (thm1DR8 q : Int) = 108 * ((q : Int) * (q : Int)) + 120 * (q : Int) + 34 := by
  have hbez : 3 * (thm1U q : Int) - 4 * (thm1V q : Int) = 1 := by unfold thm1U thm1V; omega
  have hgcd : Nat.gcd (thm1U q) (thm1V q) = 1 :=
    nat_gcd_eq_one_of_bezout_int (thm1U q) (thm1V q) 3 4 hbez
  have hr0_eq : (thm1R0 q : Int) = 108 * ((q : Int) * (q : Int)) + 123 * (q : Int) + 35 := by
    unfold thm1R0 thm1U thm1V; push_cast
    simp only [Int.add_mul, Int.mul_add]
    rw [mul_coeff2 12 9 (q : Int), show (12 : Int) * 9 = 108 by decide]
    omega
  have hs_sq : (thm1S q : Int) * (thm1S q : Int) = 441 * ((q : Int) * (q : Int)) + 504 * (q : Int) + 144 := by
    unfold thm1S; push_cast
    simp only [Int.add_mul, Int.mul_add]
    rw [mul_coeff2 21 21 (q : Int), show (21 : Int) * 21 = 441 by decide]
    omega
  have hq2 : (q : Int) * (q : Int) ≥ 1 :=
    Int.mul_le_mul (Int.ofNat_le.mpr hq) (Int.ofNat_le.mpr hq) (by decide) (Int.natCast_nonneg q)
  have hdr8_eq : (thm1DR8 q : Int) = 108 * ((q : Int) * (q : Int)) + 126 * (q : Int) + 35 := by
    unfold thm1DR8; push_cast; rw [Int.mul_assoc]; omega
  have hdr8_nat : thm1R0 q + thm1K1 q - 1 = thm1DR8 q := by
    have : (thm1R0 q : Int) + (thm1K1 q : Int) - 1 = (thm1DR8 q : Int) := by
      unfold thm1K1; omega
    omega
  have hr0_ge : thm1R0 q ≥ thm1K1 q + 2 := by
    have : (thm1R0 q : Int) ≥ (thm1K1 q : Int) + 2 := by unfold thm1K1; omega
    omega
  have hdj_eq : (thm1DJung q : Int) = 216 * ((q : Int) * (q : Int)) + 246 * (q : Int) + 69 := by
    have hpos : 2 * thm1R0 q ≥ 1 := by omega
    unfold thm1DJung; omega
  refine ⟨hbez, ?_, hgcd, ?_, hdr8_nat, ?_, ?_, ?_, ?_, hr0_ge, ?_, hdj_eq, ?_⟩
  · unfold thm1U thm1S; omega
  · rw [hr0_eq, hs_sq]; unfold thm1S; omega
  · unfold thm1K1 thm1S; omega
  · unfold thm1K2 thm1S; omega
  · unfold thm1M; omega
  · unfold thm1K1; omega
  · omega
  · omega

theorem thm1_rho_strictly_beats_jung (q : Nat) (hq : q ≥ 1) :
    rhoNum (thm1M q) (thm1DR8 q) * rhoDen (thm1S q) (thm1M q) (thm1DJung q) >
    rhoNum (thm1M q) (thm1DJung q) * rhoDen (thm1S q) (thm1M q) (thm1DR8 q) := by
  have h1 := thm1_all_q q hq
  have hdiff := rho_diff_numerator_identity (thm1S q) (thm1M q) (thm1DR8 q) (thm1DJung q)
  have hs_pos : (thm1S q : Int) > 0 := by unfold thm1S; omega
  have hd_diff : (thm1DJung q : Int) - (thm1DR8 q : Int) > 0 := by omega
  have hpos : 4 * (thm1S q : Int) * ((thm1DJung q : Int) - (thm1DR8 q : Int)) > 0 :=
    Int.mul_pos (Int.mul_pos (by decide) hs_pos) hd_diff
  omega

theorem thm1_c9_ratio_eq_147_32 :
    (21 ^ 7 * 4 * 21 * 108 : Int) * 32 = 147 * ((441 * 108 * 28) * (441 * 216 * 28)) := by
  decide

/-! ## Part 3: Theorem 2 (`n = 21q + 10`, ALL `q ≥ 1`) -/

def thm2S (q : Nat) : Nat := 21 * q + 9
def thm2M (q : Nat) : Nat := 7 * q + 3
def thm2U (q : Nat) : Nat := 9 * q + 4
def thm2V (q : Nat) : Nat := 12 * q + 5
def thm2R0 (q : Nat) : Nat := thm2U q * thm2V q
def thm2K1 (q : Nat) : Nat := thm2R0 q - 3 * q - 2
def thm2K2 (q : Nat) : Nat := thm2R0 q - 3 * q - 1
def thm2DR8 (q : Nat) : Nat := 216 * q * q + 183 * q + 37
def thm2DJung (q : Nat) : Nat := 2 * thm2R0 q - 1

theorem thm2_all_q (q : Nat) (hq : q ≥ 1) :
    4 * (thm2U q : Int) - 3 * (thm2V q : Int) = 1 ∧
    7 * (thm2U q : Int) - 3 * (thm2S q : Int) = 1 ∧
    Nat.gcd (thm2U q) (thm2V q) = 1 ∧
    49 * (thm2R0 q : Int) = 12 * ((thm2S q : Int) * (thm2S q : Int)) + (thm2S q : Int) - 1 ∧
    thm2R0 q + thm2K1 q - 1 = thm2DR8 q ∧
    7 * (3 * (q : Int) + 2) = (thm2S q : Int) + 5 ∧
    7 * (3 * (q : Int) + 1) = (thm2S q : Int) - 2 ∧
    thm2M q ≥ 4 ∧ thm2K1 q ≥ 2 ∧ thm2R0 q ≥ thm2K1 q + 2 ∧
    thm2DR8 q < thm2DJung q ∧
    (thm2DJung q : Int) = 216 * ((q : Int) * (q : Int)) + 186 * (q : Int) + 39 ∧
    (thm2DJung q : Int) - (thm2DR8 q : Int) = 3 * (q : Int) + 2 := by
  have hbez : 4 * (thm2U q : Int) - 3 * (thm2V q : Int) = 1 := by unfold thm2U thm2V; omega
  have hgcd : Nat.gcd (thm2U q) (thm2V q) = 1 :=
    nat_gcd_eq_one_of_bezout_int (thm2U q) (thm2V q) 4 3 hbez
  have hr0_eq : (thm2R0 q : Int) = 108 * ((q : Int) * (q : Int)) + 93 * (q : Int) + 20 := by
    unfold thm2R0 thm2U thm2V; push_cast
    simp only [Int.add_mul, Int.mul_add]
    rw [mul_coeff2 9 12 (q : Int), show (9 : Int) * 12 = 108 by decide]
    omega
  have hs_sq : (thm2S q : Int) * (thm2S q : Int) = 441 * ((q : Int) * (q : Int)) + 378 * (q : Int) + 81 := by
    unfold thm2S; push_cast
    simp only [Int.add_mul, Int.mul_add]
    rw [mul_coeff2 21 21 (q : Int), show (21 : Int) * 21 = 441 by decide]
    omega
  have hq2 : (q : Int) * (q : Int) ≥ 1 :=
    Int.mul_le_mul (Int.ofNat_le.mpr hq) (Int.ofNat_le.mpr hq) (by decide) (Int.natCast_nonneg q)
  have hdr8_eq : (thm2DR8 q : Int) = 216 * ((q : Int) * (q : Int)) + 183 * (q : Int) + 37 := by
    unfold thm2DR8; simp only [Int.natCast_add, Int.natCast_mul]; rw [Int.mul_assoc]; rfl
  have hr0_lb : thm2R0 q ≥ 3 * q + 4 := by omega
  have hk1_eq : (thm2K1 q : Int) = (thm2R0 q : Int) - 3 * (q : Int) - 2 := by
    unfold thm2K1; omega
  have hk1_ge : thm2K1 q ≥ 2 := by omega
  have hdr8_nat : thm2R0 q + thm2K1 q - 1 = thm2DR8 q := by omega
  have hr0_ge : thm2R0 q ≥ thm2K1 q + 2 := by omega
  have hdj_eq : (thm2DJung q : Int) = 216 * ((q : Int) * (q : Int)) + 186 * (q : Int) + 39 := by
    have hpos : 2 * thm2R0 q ≥ 1 := by omega
    unfold thm2DJung; omega
  refine ⟨hbez, ?_, hgcd, ?_, hdr8_nat, ?_, ?_, ?_, hk1_ge, hr0_ge, ?_, hdj_eq, ?_⟩
  · unfold thm2U thm2S; omega
  · rw [hr0_eq, hs_sq]; unfold thm2S; omega
  · unfold thm2S; omega
  · unfold thm2S; omega
  · unfold thm2M; omega
  · omega
  · omega

theorem thm2_rho_strictly_beats_jung (q : Nat) (hq : q ≥ 1) :
    rhoNum (thm2M q) (thm2DR8 q) * rhoDen (thm2S q) (thm2M q) (thm2DJung q) >
    rhoNum (thm2M q) (thm2DJung q) * rhoDen (thm2S q) (thm2M q) (thm2DR8 q) := by
  have h2 := thm2_all_q q hq
  have hdiff := rho_diff_numerator_identity (thm2S q) (thm2M q) (thm2DR8 q) (thm2DJung q)
  have hs_pos : (thm2S q : Int) > 0 := by unfold thm2S; omega
  have hd_diff : (thm2DJung q : Int) - (thm2DR8 q : Int) > 0 := by omega
  have hpos : 4 * (thm2S q : Int) * ((thm2DJung q : Int) - (thm2DR8 q : Int)) > 0 :=
    Int.mul_pos (Int.mul_pos (by decide) hs_pos) hd_diff
  omega

theorem thm2_c10_ratio_eq_343_256 :
    (21 ^ 8 * 4 * 21 * 3 : Int) * 256 = 343 * ((441 * 216 * 28) * (441 * 216 * 28)) := by
  decide

theorem thm1_and_thm2_full_thm4_instantiation (q : Nat) (hq : q ≥ 1) :
    let m4 := (thm1M q : Int)
    let r04 := (thm1R0 q : Int)
    let k14 := (thm1K1 q : Int)
    let m3 := (thm2M q : Int)
    let r03 := (thm2R0 q : Int)
    let k13 := (thm2K1 q : Int)
    (7 * seamD r04 k14 + 1 < seamD r04 k14 * (4 * m4 - 3) - 1) ∧
    (7 * seamD r03 k13 + 1 < seamD r03 k13 * (4 * m3 - 3) - 1) ∧
    rhoDen (thm1S q) m4 (seamD r04 k14) > 0 ∧
    rhoDen (thm2S q) m3 (seamD r03 k13) > 0 := by
  have h1 := thm1_all_q q hq
  have h2 := thm2_all_q q hq
  have e4 := thm4_all_6_escape_margins (thm1M q) (thm1R0 q) (thm1K1 q)
    (by omega) (by omega) (by omega)
  have e3 := thm4_all_6_escape_margins (thm2M q) (thm2R0 q) (thm2K1 q)
    (by omega) (by omega) (by omega)
  have hs4 : (thm1S q : Int) = 3 * (thm1M q : Int) := by unfold thm1S thm1M; omega
  have hs3 : (thm2S q : Int) = 3 * (thm2M q : Int) := by unfold thm2S thm2M; omega
  refine ⟨e4.1, e3.1, ?_, ?_⟩
  · unfold rhoDen seamD; rw [hs4]; exact e4.2.1
  · unfold rhoDen seamD; rw [hs3]; exact e3.2.1

/-! ## Part 4: Concrete Kernel-Verified Bounds (`q = 1`: `n = 31, 34`; `q = 2`: `n = 52, 55`) -/

def thm4LB (n : Nat) (d : Int) : Int :=
  let s : Int := (n : Int) - 1
  let m : Int := s / 3
  let dPoly : Int := s * s - 2 * s - 2
  let tNum : Int := d * (4 * m - 3) - 1
  let P : Int := 2 * tNum
  let Q : Int := dPoly * tNum - 2 * s * d
  let rem2 : Int := (natFact (n - 2) : Int) - s
  let num : Int := P * rem2 - 2 * (7 * d + 1)
  lb4Chan n + ceilDiv num Q

def jung55LB (n m r0 : Nat) : Int :=
  let dJ : Int := 2 * (r0 : Int) - 1
  transferFnLB n (4 * (m : Int) * dJ + dJ + 1) (2 * dJ) ((4 * (m : Int) - 3) * dJ - 1) dJ

def pantone34LB (n m r0 : Nat) : Int :=
  let r : Int := (r0 : Int)
  transferFnLB n (8 * (m : Int) * r + 2 * r + 1) (4 * r) (2 * (4 * (m : Int) - 3) * r - 1) (2 * r)

theorem concrete_n31_q1_thm2 :
    thm4LB 31 (thm2DR8 1) = 8496954418957620107302371848343982 ∧
    jung55LB 31 (thm2M 1) (thm2R0 1) = 8496954418957591292901605143162504 ∧
    pantone34LB 31 (thm2M 1) (thm2R0 1) = 8496954418957585608255387210091428 ∧
    thm4LB 31 (thm2DR8 1) - jung55LB 31 (thm2M 1) (thm2R0 1) = 28814400766705181478 ∧
    thm4LB 31 (thm2DR8 1) > jung55LB 31 (thm2M 1) (thm2R0 1) := by
  decide

theorem concrete_n34_q1_thm1 :
    thm4LB 34 (thm1DR8 1) = 304179763746856317532221185231623155613 ∧
    jung55LB 34 (thm1M 1) (thm1R0 1) = 304179763746819841219436887963452296416 ∧
    pantone34LB 34 (thm1M 1) (thm1R0 1) = 304179763746819770826223835895632635455 ∧
    thm4LB 34 (thm1DR8 1) - jung55LB 34 (thm1M 1) (thm1R0 1) = 36476312784297268170859197 ∧
    thm4LB 34 (thm1DR8 1) > jung55LB 34 (thm1M 1) (thm1R0 1) := by
  decide

theorem concrete_n52_q2_thm2 :
    thm4LB 52 (thm2DR8 2) =
      82239732393259231534373713484162515151278505953650342014426823926690 ∧
    jung55LB 52 (thm2M 2) (thm2R0 2) =
      82239732393259230366486286654061627327400117258383043352356461355526 ∧
    thm4LB 52 (thm2DR8 2) - jung55LB 52 (thm2M 2) (thm2R0 2) =
      1167887426830100887823878388695267298662070362571164 ∧
    thm4LB 52 (thm2DR8 2) > jung55LB 52 (thm2M 2) (thm2R0 2) := by
  decide

theorem concrete_n55_q2_thm1 :
    thm4LB 55 (thm1DR8 2) =
      12931524982941049581728063479084510694407499676920710252588408348506218872 ∧
    jung55LB 55 (thm1M 2) (thm1R0 2) =
      12931524982941032588993779574894465834087130933069233046635025372018383937 ∧
    thm4LB 55 (thm1DR8 2) - jung55LB 55 (thm1M 2) (thm1R0 2) =
      16992734283904190044860320368743851477205953382976487834935 ∧
    thm4LB 55 (thm1DR8 2) > jung55LB 55 (thm1M 2) (thm1R0 2) := by
  decide

end Superperm.Parametric
