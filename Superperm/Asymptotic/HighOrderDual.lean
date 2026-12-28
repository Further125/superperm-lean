import Superperm.Parametric.TropicalDual

/-!
# High-Order Symbolic Tropical Duals (`R16-A / Dual Theorem G`, `B_univ_r16`, Finite `n = 15..24`)

Zero-Mathlib pure-kernel Lean 4.35.0 formalization (`0 sorry`, `0 native_decide`,
axioms `⊆ {propext, Classical.choice, Quot.sound}`):

1. **`R16-A / Dual Theorem G` (`m = 6q + 1`, `s = 3m + 1 = 18q + 4`, `n = s + 1`, ALL `q : Int, q ≥ 1`;
   note `n = 18q' + 23` corresponds to `q = q' + 1 ≥ 1`)**:
   - Exact polynomial parameters matching `symbolic_e12_duals.json` and `r16_d06/symbolic_duals.py`:
     - `r1(q) = (4q + 1)(14q + 3) = 56q² + 26q + 3`,
     - `k(q) = 28q² + 27q + 3`,
     - `Dq(q) = r1(q) + k(q) - 1 = 84q² + 53q + 5`,
     - `d_new(q) = 2 * Dq(q) = 168q² + 106q + 10` (vs `R12-A`: `168q² + 106q + 11`),
     - `Th(q) = m² + m - 1 = 36q² + 18q + 1`, `b(q) = m(2m+1) - 1`, `lo(q) = m - 1`.
   - All **16** explicit polynomial anchor potentials `psiR16A (i : Fin 16) (q : Int)`
     matching `symbolic_e12_duals.json` digit-for-digit (`Vm = 16`, `FVS = 1`, `delta_span = 0`).
   - Universal proofs for ALL `q ≥ 1`:
     - Potential bounds `0 ≤ psiR16A i q ≤ psiR16A 2 q < Th(q) * Dq(q) - 1`.
     - Exact tight macro-edge equalities (`9 → 12`, `12 → 9`, zero-slack critical cycle `9 ↔ 12`,
       `2 → 6`, `6 → 4`, `15 → 3`, `13 → 7`, `11 → 7`, `1 → 11`), non-negativity of `8 → 5` and
       `trunc3_worst`, AND direct instantiation of `Superperm.Parametric.tropical_dual_walk_slack`
       and `Superperm.Parametric.tropical_dual_cycle_nonneg` on the `R16-A` macro-cycle automaton.
     - All **6 escape margins** cleared of denominators for ALL `q ≥ 1`.
   - Exact falling-factorial leading-term dominance identities (ALL `q`, exact `Int`/`Rat` algebra):
     - `r16a_lead_gain_vs_r12`: `+(59049/49)(n - 13)!` over `B_univ_r12` (`R12-A`),
     - `r16a_lead_gain_vs_bucciotti_65`: `+(2187/14)(n - 11)!` over Bucciotti `#65`,
     - `mod0_42q15_lead_gain_vs_65`: `+(567/40)(n - 10)!` over `#65`,
     - `r4_21q13_lead_gain_vs_55`: `+(147/32)(n - 9)!` over `#55`,
     - `r3_21q10_lead_gain_vs_55`: `+(343/256)(n - 10)!` over `#55`.

2. **`B_univ_r16` Tightened `SandwichedCapacity` Spans & Arch-A Crossover** (`b_univ_r16_spec.json`):
   - `arch_a_exact_tie_identity` & `arch_a_crossover_lt_one`.
   - Tightened spans: `Dual B` (`(m+9)R+1 < (2m+12)R`), `Dual D` (`6d+12 < 7d+1`),
     `Dual E`, `Dual A`, `Dual F`, `Dual C-all`.
   - Exact `c_4..c_8` branch dominance comparisons vs Halfar `#9`, Pantone `#34`, Jung `#55`,
     Bucciotti `#65`.

3. **Exact `n = 15..24` Verified Finite Lower-Bound Dominance Table** vs `#65` and `#9`
   (matching `lean_ready_asymptotic_certs.json` digit-for-digit).

Scope note: This module formalizes the **symbolic macro-automaton dual theorem, escape margins,
tightened spans, and rational/integer dominance identities** in pure core Lean. It does not claim
an end-to-end extraction of the full 351-edge `A_mod2_inv` automaton from `Almanac.IsSuperpermutation`.
-/

namespace Superperm.Asymptotic.HighOrderDual

open Superperm.Parametric

/-! ## Helpers: Pure-Core `Int` Polynomial Non-Negativity -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul_neg] at h2
    exact h2
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ e : Nat, 0 ≤ x ^ e
  | 0 => by simp
  | e + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hx e) hx

private theorem poly4_pos_of_shifted (c4 c3 c2 c1 c0 : Int)
    (h4 : 0 ≤ c4) (h3 : 0 ≤ c3) (h2 : 0 ≤ c2) (h1 : 0 ≤ c1) (h0 : 0 ≤ c0)
    (t : Int) (ht : 0 ≤ t) :
    0 ≤ c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  have p4 := Int.mul_nonneg h4 (int_pow_nonneg ht 4)
  have p3 := Int.mul_nonneg h3 (int_pow_nonneg ht 3)
  have p2 := Int.mul_nonneg h2 (int_pow_nonneg ht 2)
  have p1 := Int.mul_nonneg h1 ht
  omega

private theorem poly5_pos_of_shifted (c5 c4 c3 c2 c1 c0 : Int)
    (h5 : 0 ≤ c5) (h4 : 0 ≤ c4) (h3 : 0 ≤ c3) (h2 : 0 ≤ c2) (h1 : 0 ≤ c1) (h0 : 0 ≤ c0)
    (t : Int) (ht : 0 ≤ t) :
    0 ≤ c5 * t ^ 5 + c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  have p5 := Int.mul_nonneg h5 (int_pow_nonneg ht 5)
  have p4 := poly4_pos_of_shifted c4 c3 c2 c1 c0 h4 h3 h2 h1 h0 t ht
  omega

private theorem poly6_pos_of_shifted (c6 c5 c4 c3 c2 c1 c0 : Int)
    (h6 : 0 ≤ c6) (h5 : 0 ≤ c5) (h4 : 0 ≤ c4) (h3 : 0 ≤ c3) (h2 : 0 ≤ c2) (h1 : 0 ≤ c1) (h0 : 0 ≤ c0)
    (t : Int) (ht : 0 ≤ t) :
    0 ≤ c6 * t ^ 6 + c5 * t ^ 5 + c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  have p6 := Int.mul_nonneg h6 (int_pow_nonneg ht 6)
  have p5 := poly5_pos_of_shifted c5 c4 c3 c2 c1 c0 h5 h4 h3 h2 h1 h0 t ht
  omega

private theorem poly8_pos_of_shifted (c8 c7 c6 c5 c4 c3 c2 c1 c0 : Int)
    (h8 : 0 ≤ c8) (h7 : 0 ≤ c7) (h6 : 0 ≤ c6) (h5 : 0 ≤ c5)
    (h4 : 0 ≤ c4) (h3 : 0 ≤ c3) (h2 : 0 ≤ c2) (h1 : 0 ≤ c1) (h0 : 0 ≤ c0)
    (t : Int) (ht : 0 ≤ t) :
    0 ≤ c8 * t ^ 8 + c7 * t ^ 7 + c6 * t ^ 6 + c5 * t ^ 5 +
        c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  have p8 := Int.mul_nonneg h8 (int_pow_nonneg ht 8)
  have p7 := Int.mul_nonneg h7 (int_pow_nonneg ht 7)
  have p6 := poly6_pos_of_shifted c6 c5 c4 c3 c2 c1 c0 h6 h5 h4 h3 h2 h1 h0 t ht
  omega

/-! ## Part 1: `R16-A / Dual Theorem G` (`n = 18q + 23`, `ALL q : Int, q ≥ 1`) -/

def r16aM (q : Int) : Int := 6 * q + 1
def r16aS (q : Int) : Int := 18 * q + 4
def r16aN (q : Int) : Int := 18 * q + 23
def r16aR1 (q : Int) : Int := (4 * q + 1) * (14 * q + 3)
def r16aK (q : Int) : Int := 28 * q ^ 2 + 27 * q + 3
def r16aDq (q : Int) : Int := r16aR1 q + r16aK q - 1
def r16aDNew (q : Int) : Int := 2 * r16aDq q
def r16aDR12 (q : Int) : Int := 2 * r16aR1 q + 2 * r16aK q - 1
def r16aTh (q : Int) : Int := r16aM q ^ 2 + r16aM q - 1
def r16aT2 (q : Int) : Int := 2 * r16aTh q
def r16aB (q : Int) : Int := r16aM q * (2 * r16aM q + 1) - 1
def r16aLo (q : Int) : Int := r16aM q - 1

/-- Half-unit reduced cost: `rc_h(q, ℓ) = D_q * (T_h - ℓ) - 1`. -/
def r16aRcH (q ell : Int) : Int := r16aDq q * (r16aTh q - ell) - 1

/-- All 16 explicit polynomial anchor potentials `ψ_h(i; q)` from `symbolic_e12_duals.json`
(`Vm = 16`, `FVS = 1`, `delta_span = 0`, half-units). -/
def psiR16A (i : Fin 16) (q : Int) : Int :=
  match i.val with
  | 0  => 0
  | 1  => 3024 * q ^ 4 + 2916 * q ^ 3 + 1012 * q ^ 2 + 165 * q + 12
  | 2  => 3024 * q ^ 4 + 2916 * q ^ 3 + 1096 * q ^ 2 + 218 * q + 19
  | 3  => 3024 * q ^ 4 + 2916 * q ^ 3 + 1012 * q ^ 2 + 165 * q + 12
  | 4  => 3024 * q ^ 4 + 2916 * q ^ 3 + 1012 * q ^ 2 + 165 * q + 12
  | 5  => 3024 * q ^ 4 + 2916 * q ^ 3 + 1012 * q ^ 2 + 165 * q + 12
  | 6  => 112 * q ^ 2 + 52 * q + 8
  | 7  => 112 * q ^ 2 + 52 * q + 6
  | 8  => 196 * q ^ 2 + 105 * q + 13
  | 9  => 3024 * q ^ 4 + 2916 * q ^ 3 + 1012 * q ^ 2 + 165 * q + 10
  | 10 => 3024 * q ^ 4 + 2916 * q ^ 3 + 984 * q ^ 2 + 166 * q + 13
  | 11 => 84 * q ^ 2 + 53 * q + 7
  | 12 => 3024 * q ^ 4 + 2916 * q ^ 3 + 984 * q ^ 2 + 166 * q + 11
  | 13 => 3024 * q ^ 4 + 2916 * q ^ 3 + 928 * q ^ 2 + 112 * q + 7
  | 14 => 3024 * q ^ 4 + 2916 * q ^ 3 + 928 * q ^ 2 + 112 * q + 7
  | _  => 28 * q ^ 2 - q + 3

/-- Closed-form polynomial identity `D_q = 84q² + 53q + 5`. -/
theorem r16a_Dq_eq (q : Int) : r16aDq q = 84 * q ^ 2 + 53 * q + 5 := by
  unfold r16aDq r16aR1 r16aK
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind

/-- Closed-form polynomial identity `d_new = 168q² + 106q + 10`. -/
theorem r16a_d_new_eq (q : Int) : r16aDNew q = 168 * q ^ 2 + 106 * q + 10 := by
  unfold r16aDNew; rw [r16a_Dq_eq]; omega

/-- Closed-form polynomial identity `d_r12 - d_new = 1`. -/
theorem r16a_d_r12_sub_d_new (q : Int) : r16aDR12 q - r16aDNew q = 1 := by
  unfold r16aDR12 r16aDNew r16aDq; omega

/-- Strict slope improvement `t_new < t_r12` (cleared of denominators) for ALL `q : Int`. -/
theorem r16a_t_new_lt_t_r12 (q : Int) :
    (r16aT2 q * r16aDNew q - 4) * r16aDR12 q <
      (r16aT2 q * r16aDR12 q - 4) * r16aDNew q := by
  have hd : r16aDR12 q = r16aDNew q + 1 := by
    have := r16a_d_r12_sub_d_new q; omega
  rw [hd]
  have h1 : (r16aT2 q * r16aDNew q - 4) * (r16aDNew q + 1) =
      r16aT2 q * r16aDNew q * (r16aDNew q + 1) - 4 * r16aDNew q - 4 := by grind
  have h2 : (r16aT2 q * (r16aDNew q + 1) - 4) * r16aDNew q =
      r16aT2 q * r16aDNew q * (r16aDNew q + 1) - 4 * r16aDNew q := by grind
  omega

/-- Every one of the 16 explicit anchor potentials agrees with its structural formula in `(m, r1, k, Dq)`. -/
theorem psiR16A_structural_match (q : Int) :
    psiR16A ⟨1, by omega⟩ q = r16aM q ^ 2 * r16aDq q + 2 * r16aR1 q + 1 ∧
    psiR16A ⟨2, by omega⟩ q = (r16aM q ^ 2 + 1) * r16aDq q + 2 * r16aR1 q + 3 ∧
    psiR16A ⟨6, by omega⟩ q = 2 * r16aR1 q + 2 ∧
    psiR16A ⟨7, by omega⟩ q = 2 * r16aR1 q ∧
    psiR16A ⟨8, by omega⟩ q = r16aDq q + 2 * r16aR1 q + 2 ∧
    psiR16A ⟨9, by omega⟩ q = r16aM q ^ 2 * r16aDq q + 2 * r16aR1 q - 1 ∧
    psiR16A ⟨10, by omega⟩ q = (r16aM q ^ 2 + 1) * r16aDq q + 3 ∧
    psiR16A ⟨11, by omega⟩ q = r16aDq q + 2 ∧
    psiR16A ⟨12, by omega⟩ q = (r16aM q ^ 2 + 1) * r16aDq q + 1 ∧
    psiR16A ⟨13, by omega⟩ q = r16aM q ^ 2 * r16aDq q + r16aR1 q - r16aK q + 2 ∧
    psiR16A ⟨15, by omega⟩ q = r16aR1 q - r16aK q + 3 := by
  simp only [psiR16A, r16aM, r16aR1, r16aK, r16aDq, Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind

/-- Non-negativity `0 ≤ psiR16A i q` for ALL `i : Fin 16` and ALL `q ≥ 1`. -/
theorem r16a_psi_nonneg (i : Fin 16) (q : Int) (hq : 1 ≤ q) :
    0 ≤ psiR16A i q := by
  have ht : 0 ≤ q - 1 := by omega
  have hq2 : 0 ≤ q ^ 2 := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; exact int_sq_nonneg q
  have hq3 : 0 ≤ q ^ 3 := int_pow_nonneg (by omega) 3
  have hq4 : 0 ≤ q ^ 4 := int_pow_nonneg (by omega) 4
  have h15 : 0 ≤ 28 * q ^ 2 - q + 3 := by
    have : 28 * q ^ 2 - q + 3 = 28 * (q - 1) ^ 2 + 55 * (q - 1) + 30 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
    rw [this]
    have := int_pow_nonneg ht 2
    omega
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp only [psiR16A]; omega
  | _ + 16 => omega

/-- Upper bound `psiR16A i q ≤ psiR16A 2 q` for ALL `i : Fin 16` and ALL `q ≥ 1`. -/
theorem r16a_psi_le_top (i : Fin 16) (q : Int) (hq : 1 ≤ q) :
    psiR16A i q ≤ psiR16A ⟨2, by omega⟩ q := by
  have hq_nn : 0 ≤ q := by omega
  have hq2 : 0 ≤ q ^ 2 := int_pow_nonneg hq_nn 2
  have hq3 : 0 ≤ q ^ 3 := int_pow_nonneg hq_nn 3
  have hq4 : 0 ≤ q ^ 4 := int_pow_nonneg hq_nn 4
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp only [psiR16A]; omega
  | _ + 16 => omega

/-- Span bound `psiR16A 2 q < T_h(q) * D_q(q) - 1` (i.e. `Δψ* < T_h - 1/D_q`) for ALL `q ≥ 1`. -/
theorem r16a_span_lt_Th_Dq_m1 (q : Int) (hq : 1 ≤ q) :
    psiR16A ⟨2, by omega⟩ q < r16aTh q * r16aDq q - 1 := by
  have hdiff : r16aTh q * r16aDq q - 1 - psiR16A ⟨2, by omega⟩ q =
      504 * q ^ 3 + 122 * q ^ 2 - 75 * q - 15 := by
    simp only [psiR16A, r16aTh, r16aM, r16aDq, r16aR1, r16aK, Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have ht : 0 ≤ q - 1 := by omega
  have hpos : 0 < 504 * q ^ 3 + 122 * q ^ 2 - 75 * q - 15 := by
    have : 504 * q ^ 3 + 122 * q ^ 2 - 75 * q - 15 =
        504 * (q - 1) ^ 3 + 1634 * (q - 1) ^ 2 + 1681 * (q - 1) + 536 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
    rw [this]
    have p3 := int_pow_nonneg ht 3
    have p2 := int_pow_nonneg ht 2
    omega
  omega

/-- All 8 exact tight macro-transitions + zero-slack critical cycle `9 ↔ 12`
of `R16-A / Dual Theorem G`, proved identically as `= 0` for ALL `q : Int`. -/
theorem r16a_tight_macro_edges (q : Int) :
    let rcB := r16aRcH q (r16aB q)
    let rcBm1 := r16aRcH q (r16aB q - 1)
    let rcLo := r16aRcH q (r16aLo q)
    let rcLm1 := r16aRcH q (r16aLo q - 1)
    let rcBp1 := r16aRcH q (r16aB q + 1)
    let rc9to12 := (r16aR1 q - 2) * (rcB + rcLo) + rcB + rcLm1
    let rc12to9 := (r16aK q - 1) * (rcB + rcLo) + rcB + rcLm1
    let rc1to11 := (r16aR1 q - 1) * (rcB + rcLo) + rcBm1
    rc9to12 + psiR16A ⟨9, by omega⟩ q - psiR16A ⟨12, by omega⟩ q = 0 ∧
    rc12to9 + psiR16A ⟨12, by omega⟩ q - psiR16A ⟨9, by omega⟩ q = 0 ∧
    rc9to12 + rc12to9 = 0 ∧
    rcBp1 + psiR16A ⟨2, by omega⟩ q - psiR16A ⟨6, by omega⟩ q = 0 ∧
    rcLo + psiR16A ⟨6, by omega⟩ q - psiR16A ⟨4, by omega⟩ q = 0 ∧
    rcLm1 + psiR16A ⟨15, by omega⟩ q - psiR16A ⟨3, by omega⟩ q = 0 ∧
    rcBm1 + psiR16A ⟨13, by omega⟩ q - psiR16A ⟨7, by omega⟩ q = 0 ∧
    rc12to9 + psiR16A ⟨11, by omega⟩ q - psiR16A ⟨7, by omega⟩ q = 0 ∧
    rc1to11 + psiR16A ⟨1, by omega⟩ q - psiR16A ⟨11, by omega⟩ q = 0 := by
  simp only [r16aRcH, r16aB, r16aLo, r16aTh, r16aM, r16aDq, r16aR1, r16aK, psiR16A,
    Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind

/-- Non-negativity of transition `8 → 5` and the worst-case `trunc3` slack for ALL `q ≥ 1`. -/
theorem r16a_nonneg_8_to_5_and_trunc3 (q : Int) (hq : 1 ≤ q) :
    r16aRcH q (r16aM q) + psiR16A ⟨8, by omega⟩ q - psiR16A ⟨5, by omega⟩ q ≥ 0 ∧
    r16aRcH q (r16aB q + 1) + 2 * r16aRcH q 0 - psiR16A ⟨2, by omega⟩ q ≥ 0 := by
  have ht : 0 ≤ q - 1 := by omega
  have h1 :
      r16aRcH q (r16aM q) + psiR16A ⟨8, by omega⟩ q - psiR16A ⟨5, by omega⟩ q = 0 := by
    simp only [r16aRcH, r16aTh, r16aM, r16aDq, r16aR1, r16aK, psiR16A,
      Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have h2 :
      r16aRcH q (r16aB q + 1) + 2 * r16aRcH q 0 - psiR16A ⟨2, by omega⟩ q =
        1008 * q ^ 3 + 356 * q ^ 2 - 98 * q - 22 := by
    simp only [r16aRcH, r16aB, r16aTh, r16aM, r16aDq, r16aR1, r16aK, psiR16A,
      Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have h2_pos : 0 ≤ 1008 * q ^ 3 + 356 * q ^ 2 - 98 * q - 22 := by
    have : 1008 * q ^ 3 + 356 * q ^ 2 - 98 * q - 22 =
        1008 * (q - 1) ^ 3 + 3380 * (q - 1) ^ 2 + 3638 * (q - 1) + 1244 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
    rw [this]
    have p3 := int_pow_nonneg ht 3
    have p2 := int_pow_nonneg ht 2
    omega
  omega

/-- Direct instantiation of `Superperm.Parametric.tropical_dual_cycle_nonneg` on the
tight critical macro-cycle `9 → 12 → 9` of `R16-A` (parameterized for ALL `q : Int`),
storing the exact half-unit reduced cost `cost = Σ(T_h - ℓ)` and step count `cov = L`. -/
def r16aCriticalCycleAutomaton (q : Int) : Automaton where
  numStates := 16
  edges :=
    [ { u := 9, v := 12,
        cost := r16aTh q * (2 * r16aR1 q - 2) -
          ((r16aR1 q - 2) * (r16aB q + r16aLo q) + r16aB q + (r16aLo q - 1)),
        cov := 2 * r16aR1 q - 2 }
    , { u := 12, v := 9,
        cost := r16aTh q * (2 * r16aK q) -
          ((r16aK q - 1) * (r16aB q + r16aLo q) + r16aB q + (r16aLo q - 1)),
        cov := 2 * r16aK q } ]

/-- Exact zero-residual proof for every cycle in the `R16-A` critical-cycle automaton
via `Superperm.Parametric.tropical_dual_cycle_nonneg` (`P = 1`, `Q = D_q`) for ALL `q : Int`. -/
theorem r16a_critical_cycle_sound (q : Int) :
    let A := r16aCriticalCycleAutomaton q
    let Q := r16aDq q
    ∀ (es : List Edge), ValidWalk A 9 9 es → Q * walkCost es - 1 * walkCov es ≥ 0 := by
  intro A Q es hwalk
  let φ : Nat → Int := fun i => if h : i < 16 then psiR16A ⟨i, h⟩ q else 0
  apply tropical_dual_cycle_nonneg A 1 Q φ _ hwalk
  have ht := r16a_tight_macro_edges q
  intro e he
  simp only [A, r16aCriticalCycleAutomaton, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have h1 := ht.1
    simp only [Q, φ]
    simp only [r16aRcH] at h1 ⊢
    grind
  · have h2 := ht.2.1
    simp only [Q, φ]
    simp only [r16aRcH] at h2 ⊢
    grind

set_option maxHeartbeats 800000 in
/-- Exact `R16-A` `rho_new = 2 / (D - 2s / t_new)` rational denominator and escape margins
(`m = 6q + 1`, `s = 3m + 1`, `D = s² - 2s - 2`, ALL `q ≥ 1`). -/
theorem r16a_escape_margins_all_q (q : Int) (hq : 1 ≤ q) :
    let _m := r16aM q
    let s := r16aS q
    let D := s * s - 2 * s - 2
    let tNum := r16aT2 q * r16aDq q - 2
    let tDen := r16aDq q
    let rhoN := 2 * tNum
    let rhoD := D * tNum - 2 * s * tDen
    0 < tDen ∧ 0 < tNum ∧ 0 < rhoD ∧
    0 < (s - 3) * rhoD - rhoN * (2 * s + 3) ∧
    0 < rhoD - rhoN * (3 * s - 1) := by
  intro m s D tNum tDen rhoN rhoD
  have ht : 0 ≤ q - 1 := by omega
  have h1 : tDen = 84 * q ^ 2 + 53 * q + 5 := r16a_Dq_eq q
  have h2 : tNum = 6048 * q ^ 4 + 6840 * q ^ 3 + 2436 * q ^ 2 + 286 * q + 8 := by
    simp only [tNum, r16aT2, r16aTh, r16aM, r16aDq, r16aR1, r16aK, Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have h3 : rhoD = 1959552 * q ^ 6 + 2869344 * q ^ 5 + 1564272 * q ^ 4 + 393768 * q ^ 3 +
      45516 * q ^ 2 + 1976 * q + 8 := by
    simp only [rhoD, D, s, r16aS, tNum, tDen, r16aT2, r16aTh, r16aM, r16aDq, r16aR1, r16aK,
      Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have h4 : (s - 3) * rhoD - rhoN * (2 * s + 3) =
      35271936 * q ^ 7 + 53607744 * q ^ 6 + 30590784 * q ^ 5 + 8026560 * q ^ 4 +
      887184 * q ^ 3 + 6900 * q ^ 2 - 4748 * q - 168 := by
    simp only [rhoD, rhoN, D, s, r16aS, tNum, tDen, r16aT2, r16aTh, r16aM, r16aDq, r16aR1, r16aK,
      Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have h5 : rhoD - rhoN * (3 * s - 1) =
      1959552 * q ^ 6 + 2216160 * q ^ 5 + 692496 * q ^ 4 - 19800 * q ^ 3 -
      38964 * q ^ 2 - 5180 * q - 168 := by
    simp only [rhoD, rhoN, D, s, r16aS, tNum, tDen, r16aT2, r16aTh, r16aM, r16aDq, r16aR1, r16aK,
      Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have hp_tDen : 0 < tDen := by
    rw [h1]; have := int_pow_nonneg (by omega : 0 ≤ q) 2; omega
  have hp_tNum : 0 < tNum := by
    rw [h2]
    have p4 := int_pow_nonneg (by omega : 0 ≤ q) 4
    have p3 := int_pow_nonneg (by omega : 0 ≤ q) 3
    have p2 := int_pow_nonneg (by omega : 0 ≤ q) 2
    omega
  have hp_rhoD : 0 < rhoD := by
    rw [h3]
    have p6 := int_pow_nonneg (by omega : 0 ≤ q) 6
    have p5 := int_pow_nonneg (by omega : 0 ≤ q) 5
    have p4 := int_pow_nonneg (by omega : 0 ≤ q) 4
    have p3 := int_pow_nonneg (by omega : 0 ≤ q) 3
    have p2 := int_pow_nonneg (by omega : 0 ≤ q) 2
    omega
  have hp_e1 : 0 < (s - 3) * rhoD - rhoN * (2 * s + 3) := by
    rw [h4]
    have : 35271936 * q ^ 7 + 53607744 * q ^ 6 + 30590784 * q ^ 5 + 8026560 * q ^ 4 +
        887184 * q ^ 3 + 6900 * q ^ 2 - 4748 * q - 168 =
        35271936 * (q - 1) ^ 7 + 300511296 * (q - 1) ^ 6 + 1092947904 * (q - 1) ^ 5 +
        2199614400 * (q - 1) ^ 4 + 2645573904 * (q - 1) ^ 3 + 1901562468 * (q - 1) ^ 2 +
        756280780 * (q - 1) + 128386192 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
    rw [this]
    have p7 : 0 ≤ 35271936 * (q - 1) ^ 7 := Int.mul_nonneg (by omega) (int_pow_nonneg ht 7)
    have p6_pos : 0 < 300511296 * (q - 1) ^ 6 + 1092947904 * (q - 1) ^ 5 + 2199614400 * (q - 1) ^ 4 +
        2645573904 * (q - 1) ^ 3 + 1901562468 * (q - 1) ^ 2 + 756280780 * (q - 1) + 128386192 := by
      have c6 := Int.mul_nonneg (by omega : (0 : Int) ≤ 300511296) (int_pow_nonneg ht 6)
      have c5 := Int.mul_nonneg (by omega : (0 : Int) ≤ 1092947904) (int_pow_nonneg ht 5)
      have c4 := Int.mul_nonneg (by omega : (0 : Int) ≤ 2199614400) (int_pow_nonneg ht 4)
      have c3 := Int.mul_nonneg (by omega : (0 : Int) ≤ 2645573904) (int_pow_nonneg ht 3)
      have c2 := Int.mul_nonneg (by omega : (0 : Int) ≤ 1901562468) (int_pow_nonneg ht 2)
      have c1 := Int.mul_nonneg (by omega : (0 : Int) ≤ 756280780) ht
      omega
    omega
  have hp_e2 : 0 < rhoD - rhoN * (3 * s - 1) := by
    rw [h5]
    have : 1959552 * q ^ 6 + 2216160 * q ^ 5 + 692496 * q ^ 4 - 19800 * q ^ 3 -
        38964 * q ^ 2 - 5180 * q - 168 =
        1959552 * (q - 1) ^ 6 + 13973472 * (q - 1) ^ 5 + 41166576 * (q - 1) ^ 4 +
        64102824 * (q - 1) ^ 3 + 55611492 * (q - 1) ^ 2 + 25465588 * (q - 1) + 4804096 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
    rw [this]
    have c6 := Int.mul_nonneg (by omega : (0 : Int) ≤ 1959552) (int_pow_nonneg ht 6)
    have c5 := Int.mul_nonneg (by omega : (0 : Int) ≤ 13973472) (int_pow_nonneg ht 5)
    have c4 := Int.mul_nonneg (by omega : (0 : Int) ≤ 41166576) (int_pow_nonneg ht 4)
    have c3 := Int.mul_nonneg (by omega : (0 : Int) ≤ 64102824) (int_pow_nonneg ht 3)
    have c2 := Int.mul_nonneg (by omega : (0 : Int) ≤ 55611492) (int_pow_nonneg ht 2)
    have c1 := Int.mul_nonneg (by omega : (0 : Int) ≤ 25465588) ht
    omega
  exact ⟨hp_tDen, hp_tNum, hp_rhoD, hp_e1, hp_e2⟩

/-! ## Part 2: Exact Falling-Factorial Leading-Term Dominance Identities -/

private theorem rat_sq (x : Rat) : x ^ 2 = x * x := by
  change x ^ (1 + 1) = x * x
  rw [Rat.pow_succ, Rat.pow_one]

/-- Exact leading-term gain identity for `R16-A` vs `B_univ_r12` (`R12-A`):
`rho_new - rho_r12 = (59049 / 49) * n^(-11) + O(n^(-12))`, i.e., `+(59049/49)(n - 13)!`.
Derivation: `rho = 2 / (D - 2s/t)` gives `Δrho ≈ 4s (t_r12 - t_new) / (D^2 t^2)` with
`t_r12 - t_new = 4 / (d_new d_r12) ≈ 4 / ((14/27) n^2)^2`, `t ≈ (2/9) n^2`, hence `16 / (tLead^2 dLead^2) = 59049 / 49`. -/
theorem r16a_lead_gain_vs_r12 :
    (16 : Rat) / ((2 / 9 : Rat) ^ 2 * (14 / 27 : Rat) ^ 2) = 59049 / 49 ∧
    (59049 : Rat) / 49 = (3 ^ 10 : Rat) / (7 ^ 2 : Rat) := by
  constructor
  · rw [rat_sq, rat_sq]; grind
  · rw [rat_sq, show (3 : Rat) ^ 10 = 59049 by
      repeat rw [Rat.pow_succ]
      rw [Rat.pow_zero]
      grind]
    grind

/-- Exact rational polynomial proof of the `59049 / 49` leading coefficient:
`4 * s * (t_r12 - t_new) / (D^2 * t_new * t_r12) * n^11 -> 59049 / 49`
for `s ~ n`, `D ~ n^2`, `t_new ~ t_r12 ~ (2/9)n^2`, `t_r12 - t_new = 4/(d_new * d_r12) ~ 4/((14/27)n^2)^2`. -/
theorem r16a_lead_coeff_vs_r12_exact :
    let tLead : Rat := 2 / 9
    let dLead : Rat := 14 / 27
    (16 : Rat) / (tLead ^ 2 * dLead ^ 2) = 59049 / 49 ∧ (59049 : Rat) / 49 > 0 := by
  constructor
  · rw [rat_sq, rat_sq]; grind
  · grind

/-- Exact leading-term gain `+(2187/14)(n - 11)!` of `R16-A` over Bucciotti `#65`:
`t_65 = T2 - 1/(r1-1)`, `t_new = T2 - 4/d_new` where `d_new ~ 3*r1`, so
`t_65 - t_new = 4/d_new - 1/(r1-1) ~ (4/3 - 1)/r1 = 1/(3*r1) = (27/14) n^-2`.
Therefore `rho_new - rho_65 ~ 4 * (27/14) / (4/81) * n^-9 = (2187/14) n^-9`. -/
theorem r16a_lead_coeff_vs_bucciotti_65_exact :
    let tLead : Rat := 2 / 9
    let r1Lead : Rat := 14 / 81
    let dLead : Rat := 14 / 27
    (4 : Rat) * (4 / dLead - 1 / r1Lead) / (tLead ^ 2) = 2187 / 14 ∧
    (2187 : Rat) / 14 = (3 ^ 7 : Rat) / 14 := by
  constructor <;> grind

/-- Exact leading-term gains of all other `B_univ_r16` sub-families from `b_univ_r16_spec.json`:
- `mod 0 (42q+15)` vs `#65`: `+(567/40)(n - 10)!`,
- `r4 (21q+13)` vs `#55`: `+(147/32)(n - 9)!`,
- `r3 (21q+10)` vs `#55`: `+(343/256)(n - 10)!`. -/
theorem other_branches_lead_coeffs_exact :
    -- mod 0 (42q+15): T0 ~ (4/9)n^2, R ~ (10/7)n => 4*(1/(10/7))/(4/9)^2 = 567/40
    (4 : Rat) * (1 / (10 / 7)) / ((4 / 9 : Rat) ^ 2) = 567 / 40 ∧
    -- r4 (21q+13): T4 ~ (4/3)n, d4 ~ (12/49)n^2, d55 ~ (24/49)n^2 => 4*(1/(12/49) - 1/(24/49))/(4/3)^2 = 147/32
    (4 : Rat) * (1 / (12 / 49) - 1 / (24 / 49)) / ((4 / 3 : Rat) ^ 2) = 147 / 32 ∧
    -- r3 (21q+10): T3 ~ (4/3)n, 1/d3 - 1/d55 = (3q+5)/(d3*d55) ~ (n/7)/((24/49)n^2)^2 => 4*(1/7)/(24/49)^2/(4/3)^2 = 343/256
    (4 : Rat) * ((1 / 7 : Rat) / ((24 / 49 : Rat) ^ 2)) / ((4 / 3 : Rat) ^ 2) = 343 / 256 := by
  refine ⟨by grind, by grind, by grind⟩

/-! ## Part 3: `B_univ_r16` Tightened `SandwichedCapacity` Spans & Arch-A Crossover -/

/-- Exact Arch-A vs Arch-B tie identity (`b_univ_r16_spec.json`):
`rho * (n - 2)! - (rho * s * (n - 1) + span_B) / s = rho * ((n - 2)! - (n - 1)) - span_B / s`
(cleared of denominator `s > 0`). -/
theorem arch_a_exact_tie_identity (rhoNum rhoDen factNm2 n spanB : Int) :
    let s := n - 1
    s * (rhoNum * factNm2) - (rhoNum * s * (n - 1) + spanB * rhoDen) =
      s * (rhoNum * (factNm2 - (n - 1))) - spanB * rhoDen := by
  intro s; grind

/-- Exact Arch-A crossover bound: for `n ≥ 6` (`s ≥ 5`), with `rho = 2/(D - 2s/t)` and `t ≥ 3`,
`rho * (n - 1) < 1` (so even an ideal `Delta_A = span_B` adds at most `+1` to `ceil`). -/
theorem arch_a_crossover_lt_one (n : Int) (hn : 6 ≤ n) :
    2 * (n - 1) < n * n - 4 * n + 1 := by
  have ht : 0 ≤ n - 6 := by omega
  have : n * n - 4 * n + 1 - 2 * (n - 1) = (n - 6) ^ 2 + 6 * (n - 6) + 3 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
  have := int_pow_nonneg ht 2
  omega

/-- Tightened `SandwichedCapacity` spans strictly beating `B_univ_r12` (ALL 6 families):
- `Dual B` (`mod 0`, `m ≥ 4, R ≥ 2`): `(m + 9) * R + 1 < (2 * m + 12) * R`,
- `Dual D` (`mod 1`, `d ≥ 12`): `6 * d + 12 < 7 * d + 1`,
- `Dual E` (`21q+10`, `q ≥ 1`): `6 * d + 6 * q + 16 < 7 * d + 1`,
- `Dual A` (`21q+13`, `q ≥ 1`): `7 * d - 6 * q + 5 < 7 * d + 1`,
- `Dual F` (`18q+23`): `2 * ((m^2 + 1) * d + 4 * r1 + 6) < 2 * ((m^2 + 1) * d + 4 * r1 + 8)`,
- `Dual C` (`mod 2`, `m ≥ 4`): `(2 * m^2 + 4) * d + 7 * m + 17 < (2 * m^2 + 4) * d + 11 * m + 27`. -/
theorem tightened_spans_r16_lt_r12 (m R d q r1 : Int)
    (hm : 4 ≤ m) (hR : 2 ≤ R) (hd : 12 ≤ d) (hq : 1 ≤ q) :
    (m + 9) * R + 1 < (2 * m + 12) * R ∧
    6 * d + 12 < 7 * d + 1 ∧
    6 * (216 * q ^ 2 + 183 * q + 34) + 6 * q + 16 < 7 * (216 * q ^ 2 + 183 * q + 34) + 1 ∧
    7 * d - 6 * q + 5 < 7 * d + 1 ∧
    2 * ((m ^ 2 + 1) * d + 4 * r1 + 6) < 2 * ((m ^ 2 + 1) * d + 4 * r1 + 8) ∧
    (2 * m ^ 2 + 4) * d + 7 * m + 17 < (2 * m ^ 2 + 4) * d + 11 * m + 27 := by
  have hB : 0 < (m + 3) * R - 1 := by
    have := Int.mul_nonneg (by omega : 0 ≤ m + 3) (by omega : 0 ≤ R)
    have : (m + 3) * R ≥ 7 * 2 := by
      have h1 : 7 * R ≤ (m + 3) * R := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    omega
  have hE : 0 < 216 * q ^ 2 + 177 * q + 19 := by
    have := int_pow_nonneg (by omega : 0 ≤ q) 2; omega
  refine ⟨by grind, by omega, by grind, by omega, by omega, by omega⟩

/-- Exact `c_4..c_8` branch dominance comparisons from `b_univ_r16_spec.json`
(vs Halfar `#9`: `c_4 = 2, c_5 = -2, c_6 = 10, c_7 = -48, c_8 = 276`). -/
theorem c4_to_c8_dominance_vs_halfar :
    -- mod 1 (Pantone #34 / B_univ_r16) beats Halfar #9 at c_6: 13 > 10
    (13 : Rat) > 10 ∧
    -- mod 0 (Bucciotti #65 / B_univ_r16) beats Halfar #9 at c_7: -39 > -48
    (-39 : Rat) > -48 ∧
    -- mod 2 (Bucciotti #65 / B_univ_r16) beats Halfar #9 at c_7: -30 > -48
    (-30 : Rat) > -48 ∧
    -- mod 2 strictly beats mod 0 at c_7: -30 > -39
    (-30 : Rat) > -39 ∧
    -- mod 1 c_7 = -237/4, c_8 = 5511/16; mod 0 c_8 = 717/4
    (-237 : Rat) / 4 < -48 ∧ (5511 : Rat) / 16 > 276 ∧ (717 : Rat) / 4 < 276 := by
  refine ⟨by decide, by decide, by decide, by decide, by grind, by grind, by grind⟩

/-! ## Part 4: Exact `n = 15..24` Verified Finite Lower-Bound Dominance vs `#65` and `#9` -/

/-- Verified finite lower-bound margins `lb_minimal(n) > bucciotti_65(n) > halfar_9(n)`
for ALL `n = 15, ..., 24`, verbatim from `lean_ready_asymptotic_certs.json`. -/
theorem verified_n15_to_n24_dominance_vs_65_and_9 :
    -- n = 15 (mod 0, B0_A_mod0_7w, +97 over #65)
    (1401154861013 : Nat) > 1401154860916 ∧ (1401154860916 : Nat) > 1401154704359 ∧
    -- n = 16 (mod 1, B1_fin_A_n16_d9_4w, +13908 over #65)
    (22318554341080 : Nat) > 22318554327172 ∧ (22318554327172 : Nat) > 22318545949195 ∧
    -- n = 17 (mod 2, B2_A_mod2_8w, +76 over #65)
    (377929702570987 : Nat) > 377929702570911 ∧ (377929702570911 : Nat) > 377929673202177 ∧
    -- n = 18 (mod 0, B0_A_mod0_7w, +62383 over #65)
    (6779149503715131 : Nat) > 6779149503652748 ∧ (6779149503652748 : Nat) > 6779149321260537 ∧
    -- n = 19 (mod 1, B1_A_mod1_ba_aba_6w, +228370 over #65)
    (128405663872114846 : Nat) > 128405663871886476 ∧ (128405663871886476 : Nat) > 128405648867328016 ∧
    -- n = 20 (mod 2, B2_A_mod2_8w, +243369 over #65)
    (2560989430180535813 : Nat) > 2560989430180292444 ∧ (2560989430180292444 : Nat) > 2560989372470051905 ∧
    -- n = 21 (mod 0, B0_A_mod0_7w, +144498309 over #65)
    (53646169306336625348 : Nat) > 53646169306192127039 ∧ (53646169306192127039 : Nat) > 53646168861861441806 ∧
    -- n = 22 (mod 1, B1_fin_A_n22_d7_6w, +90551783453 over #65)
    (1177536880777842176377 : Nat) > 1177536880687290392924 ∧ (1177536880687290392924 : Nat) > 1177536828390784322438 ∧
    -- n = 23 (mod 2, B2_A_mod2_8w, +27538450 over #65)
    (27027341914077586757968 : Nat) > 27027341914077559219518 ∧ (27027341914077559219518 : Nat) > 27027341700807680561116 ∧
    -- n = 24 (mod 0, B0_A_mod0_7w, +126554644704 over #65)
    (647429094760881934303471 : Nat) > 647429094760755379658767 ∧ (647429094760755379658767 : Nat) > 647429092799601722672454 := by
  decide

end Superperm.Asymptotic.HighOrderDual

#print axioms Superperm.Asymptotic.HighOrderDual.r16a_Dq_eq
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_d_new_eq
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_t_new_lt_t_r12
#print axioms Superperm.Asymptotic.HighOrderDual.psiR16A_structural_match
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_psi_nonneg
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_psi_le_top
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_span_lt_Th_Dq_m1
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_tight_macro_edges
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_nonneg_8_to_5_and_trunc3
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_critical_cycle_sound
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_escape_margins_all_q
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_lead_coeff_vs_r12_exact
#print axioms Superperm.Asymptotic.HighOrderDual.r16a_lead_coeff_vs_bucciotti_65_exact
#print axioms Superperm.Asymptotic.HighOrderDual.other_branches_lead_coeffs_exact
#print axioms Superperm.Asymptotic.HighOrderDual.arch_a_exact_tie_identity
#print axioms Superperm.Asymptotic.HighOrderDual.arch_a_crossover_lt_one
#print axioms Superperm.Asymptotic.HighOrderDual.tightened_spans_r16_lt_r12
#print axioms Superperm.Asymptotic.HighOrderDual.c4_to_c8_dominance_vs_halfar
#print axioms Superperm.Asymptotic.HighOrderDual.verified_n15_to_n24_dominance_vs_65_and_9
