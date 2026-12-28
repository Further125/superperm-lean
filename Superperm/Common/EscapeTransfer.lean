import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# R9-D01 Module 3a: EscapeTransfer

Formalizes over `ℤ` and `ℚ`:
1. All 10 symbolic escape-shortfall inequalities of `r7_d07` / `r8_d06` for ALL `s ≥ 7`
   (and `s ≥ 6` where sharp), plus global monotonicity for any
   `0 ≤ ρ ≤ 8 / (4 * D(s) - s)` and `φ_span ≤ ρ * s`.
2. Potential telescoping bound along any valid dual automaton walk.
3. The Unconditional Escape Shortfall Transfer Theorem (both exact general `span / (s * Q)`
   form matching `lb_unconditional_from_cert` and divisible-span corollary),
   the Fritsch–Halfar (#9) bound, and Lemma 1B exact algebraic orbit/split identity.
-/

namespace Superperm.Common

/-- The `0-cell` 1-cycle coverage polynomial `D₀(s) = s² - 2s - 2`. -/
def dPoly (s : ℤ) : ℤ := s * s - 2 * s - 2

theorem dPoly_pos_of_ge3 {s : ℤ} (hs : 3 ≤ s) : 0 < dPoly s := by
  unfold dPoly; nlinarith

theorem four_dPoly_sub_s_pos {s : ℤ} (hs : 3 ≤ s) : 0 < 4 * dPoly s - s := by
  unfold dPoly; nlinarith

private theorem sub_div_mul_eq (a num den c : ℚ) (hden : den ≠ 0) :
    a - (num / den) * c = (a * den - num * c) / den := by
  rw [sub_div, mul_div_cancel_right₀ a hden, div_mul_eq_mul_div]

/-- Inequality 1: Halfar `ρ_base = 2 / D(s)` satisfies `1 - ρ_base * (2s - 1) ≥ 0` for all `s ≥ 6`. -/
theorem split_merge_and_q3_halfar {s : ℤ} (hs : 6 ≤ s) :
    (0 : ℚ) ≤ 1 - (2 : ℚ) / (dPoly s : ℚ) * (2 * (s : ℚ) - 1) := by
  have hd : (0 : ℚ) < (dPoly s : ℚ) := by exact_mod_cast dPoly_pos_of_ge3 (by omega)
  have hnum : (0 : ℚ) ≤ (1 : ℚ) * (dPoly s : ℚ) - 2 * (2 * (s : ℚ) - 1) := by
    have : 0 ≤ 1 * dPoly s - 2 * (2 * s - 1) := by unfold dPoly; nlinarith
    exact_mod_cast this
  rw [sub_div_mul_eq _ _ _ _ hd.ne']
  exact div_nonneg hnum hd.le

/-- Inequality 2: At `ρ_cap = 8 / (4D(s) - s)`, split-merge / `q = 3` margin ≥ 0 for all `s ≥ 7`. -/
theorem split_merge_and_q3_rho_cap {s : ℤ} (hs : 7 ≤ s) :
    (0 : ℚ) ≤ 1 - (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)) * (2 * (s : ℚ) - 1) := by
  have hden : (0 : ℚ) < 4 * (dPoly s : ℚ) - (s : ℚ) := by
    exact_mod_cast four_dPoly_sub_s_pos (by omega)
  have hnum : (0 : ℚ) ≤ 1 * (4 * (dPoly s : ℚ) - (s : ℚ)) - 8 * (2 * (s : ℚ) - 1) := by
    have : 0 ≤ 1 * (4 * dPoly s - s) - 8 * (2 * s - 1) := by unfold dPoly; nlinarith
    exact_mod_cast this
  rw [sub_div_mul_eq _ _ _ _ hden.ne']
  exact div_nonneg hnum hden.le

/-- Inequality 3: `(q=2 alone, ROT201/SWAP01, (1, 0^{s-3}))` margin ≥ 0 for all `s ≥ 7`. -/
theorem q2_alone_rot_q1_rho_cap {s : ℤ} (hs : 7 ≤ s) :
    (0 : ℚ) ≤ 3 - (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)) * ((dPoly s : ℚ) + 2 * (s : ℚ) - 1) := by
  have hden : (0 : ℚ) < 4 * (dPoly s : ℚ) - (s : ℚ) := by
    exact_mod_cast four_dPoly_sub_s_pos (by omega)
  have hnum : (0 : ℚ) ≤
      3 * (4 * (dPoly s : ℚ) - (s : ℚ)) - 8 * ((dPoly s : ℚ) + 2 * (s : ℚ) - 1) := by
    have : 0 ≤ 3 * (4 * dPoly s - s) - 8 * (dPoly s + 2 * s - 1) := by unfold dPoly; nlinarith
    exact_mod_cast this
  rw [sub_div_mul_eq _ _ _ _ hden.ne']
  exact div_nonneg hnum hden.le

/-- Inequality 4: `(-1)`-cell margin `s - ρ_cap * (D(s) + 2s + 2) ≥ 0` for all `s ≥ 7`. -/
theorem neg1_cell_rho_cap {s : ℤ} (hs : 7 ≤ s) :
    (0 : ℚ) ≤ (s : ℚ) - (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)) * ((dPoly s : ℚ) + 2 * (s : ℚ) + 2) := by
  have hden : (0 : ℚ) < 4 * (dPoly s : ℚ) - (s : ℚ) := by
    exact_mod_cast four_dPoly_sub_s_pos (by omega)
  have hnum : (0 : ℚ) ≤
      (s : ℚ) * (4 * (dPoly s : ℚ) - (s : ℚ)) - 8 * ((dPoly s : ℚ) + 2 * (s : ℚ) + 2) := by
    have : 0 ≤ s * (4 * dPoly s - s) - 8 * (dPoly s + 2 * s + 2) := by unfold dPoly; nlinarith
    exact_mod_cast this
  rw [sub_div_mul_eq _ _ _ _ hden.ne']
  exact div_nonneg hnum hden.le

/-- Inequality 5: Heavy event `(w ≥ 4 / split / revisit / slack) + (1, 0^{s-3})` margin ≥ 0 (`s ≥ 7`). -/
theorem heavy_w4_plus_q1_rho_cap {s : ℤ} (hs : 7 ≤ s) :
    (0 : ℚ) ≤ ((s : ℚ) + 1) - (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)) * ((dPoly s : ℚ) + 2 * (s : ℚ) + 1) := by
  have hden : (0 : ℚ) < 4 * (dPoly s : ℚ) - (s : ℚ) := by
    exact_mod_cast four_dPoly_sub_s_pos (by omega)
  have hnum : (0 : ℚ) ≤
      ((s : ℚ) + 1) * (4 * (dPoly s : ℚ) - (s : ℚ)) - 8 * ((dPoly s : ℚ) + 2 * (s : ℚ) + 1) := by
    have : 0 ≤ (s + 1) * (4 * dPoly s - s) - 8 * (dPoly s + 2 * s + 1) := by unfold dPoly; nlinarith
    exact_mod_cast this
  rw [sub_div_mul_eq _ _ _ _ hden.ne']
  exact div_nonneg hnum hden.le

/-- Inequality 6: Full 3-cycle `0^{s-1} + w=4 + (1, 0^{s-3})` margin ≥ 0 for all `s ≥ 7`. -/
theorem full_3cyc_w4_plus_q1_rho_cap {s : ℤ} (hs : 7 ≤ s) :
    (0 : ℚ) ≤ ((s : ℚ) + 1) - (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)) * (2 * (dPoly s : ℚ) + 2 * (s : ℚ) + 3) := by
  have hden : (0 : ℚ) < 4 * (dPoly s : ℚ) - (s : ℚ) := by
    exact_mod_cast four_dPoly_sub_s_pos (by omega)
  have hnum : (0 : ℚ) ≤
      ((s : ℚ) + 1) * (4 * (dPoly s : ℚ) - (s : ℚ)) - 8 * (2 * (dPoly s : ℚ) + 2 * (s : ℚ) + 3) := by
    have : 0 ≤ (s + 1) * (4 * dPoly s - s) - 8 * (2 * dPoly s + 2 * s + 3) := by unfold dPoly; nlinarith
    exact_mod_cast this
  rw [sub_div_mul_eq _ _ _ _ hden.ne']
  exact div_nonneg hnum hden.le

/-- Inequality 7: `2 * (2s - 1) ≤ D(s)` for all `s ≥ 6` (equivalently `2 / D(s) ≤ 1 / (2s - 1)`). -/
theorem halfar_rho_le_inv_2sm1 {s : ℤ} (hs : 6 ≤ s) :
    2 * (2 * s - 1) ≤ dPoly s := by
  unfold dPoly; nlinarith

/-- Inequality 8: Exact boundary reservation `s² = (s - 2) * s + 2 * s`. -/
theorem boundary_reservation_exact (s : ℤ) :
    s * s = (s - 2) * s + 2 * s := by ring

/-- Inequality 9: Exact 1-cycle coverage counts of `0-cell`, `1-cell`, and `2-cell`. -/
theorem cell_coverage_identities (s : ℤ) :
    (s - 2) + (s - 3) * s = dPoly s ∧
    (s - 2) + (s - 4) * s = dPoly s - s ∧
    (s - 2) + (s - 5) * s = dPoly s - 2 * s := by
  unfold dPoly
  exact ⟨by ring, by ring, by ring⟩

/-- Inequality 10: Exact 3-term reduced-cost factorization identity over `ℚ`. -/
theorem reduced_cost_exact_factorization (s t ℓ : ℚ) (ht : t ≠ 0)
    (hden : t * (s * s - 2 * s - 2) - 2 * s ≠ 0) :
    2 * ℓ - (2 / ((s * s - 2 * s - 2) - 2 * s / t)) * (ℓ * (s * s - 2 * s - 2) - s) =
      (2 * s / (t * (s * s - 2 * s - 2) - 2 * s)) * (t - 2 * ℓ) := by
  set D : ℚ := s * s - 2 * s - 2
  set E : ℚ := t * D - 2 * s
  have hE : E ≠ 0 := hden
  have hsub : D - 2 * s / t = E / t := by
    change D - 2 * s / t = (t * D - 2 * s) / t
    rw [sub_div, mul_div_cancel_left₀ D ht]
  rw [hsub, div_div_eq_mul_div]
  calc
    2 * ℓ - 2 * t / E * (ℓ * D - s)
        = (2 * ℓ * E) / E - (2 * t * (ℓ * D - s)) / E := by
            rw [mul_div_cancel_right₀ _ hE, div_mul_eq_mul_div]
    _ = (2 * ℓ * E - 2 * t * (ℓ * D - s)) / E := (sub_div _ _ _).symm
    _ = (2 * s * (t - 2 * ℓ)) / E := by congr 1; dsimp [E]; ring
    _ = 2 * s / E * (t - 2 * ℓ) := (div_mul_eq_mul_div _ _ _).symm

/-- Global escape-margin theorem: for ALL `s ≥ 7`, ANY `0 ≤ ρ ≤ 8 / (4D(s) - s)`,
and ANY potential span `φ_span ≤ ρ * s`, all 6 escape-margin inequalities from
`r7_d07`'s `verify_escape_margins` hold unconditionally. -/
theorem all_six_escape_margins_of_rho_span {s : ℤ} (hs : 7 ≤ s) {ρ φ_span : ℚ}
    (_hρ_nonneg : 0 ≤ ρ)
    (hρ_cap : ρ ≤ (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)))
    (hspan : φ_span ≤ ρ * (s : ℚ)) :
    let thresh := max (ρ * (s : ℚ)) φ_span
    0 ≤ 1 - ρ * ((s : ℚ) - 1) - thresh ∧
    0 ≤ 3 - ρ * ((dPoly s : ℚ) + (s : ℚ) - 1) - thresh ∧
    0 ≤ (s : ℚ) - ρ * ((dPoly s : ℚ) + (s : ℚ) + 2) - thresh ∧
    0 ≤ ((s : ℚ) + 1) - ρ * ((dPoly s : ℚ) + (s : ℚ) + 1) - 2 * ρ * (s : ℚ) -
          max 0 (φ_span - ρ * (s : ℚ)) ∧
    0 ≤ ((s : ℚ) + 1) - ρ * (2 * (dPoly s : ℚ) + (s : ℚ) + 3) - thresh ∧
    0 ≤ ((s : ℚ) - 2) - ρ * ((dPoly s : ℚ) + (s : ℚ) + 2) - thresh := by
  have hthresh : max (ρ * (s : ℚ)) φ_span = ρ * (s : ℚ) := max_eq_left hspan
  have hmax0 : max (0 : ℚ) (φ_span - ρ * (s : ℚ)) = 0 := max_eq_left (by linarith)
  have hsq : (0 : ℚ) ≤ s := by exact_mod_cast (show (0 : ℤ) ≤ s by omega)
  have hdq : (0 : ℚ) ≤ (dPoly s : ℚ) := by exact_mod_cast (dPoly_pos_of_ge3 (by omega)).le
  have h1 := split_merge_and_q3_rho_cap hs
  have h2 := q2_alone_rot_q1_rho_cap hs
  have h3 := neg1_cell_rho_cap hs
  have h4 := heavy_w4_plus_q1_rho_cap hs
  have h5 := full_3cyc_w4_plus_q1_rho_cap hs
  have h6 : (0 : ℚ) ≤ ((s : ℚ) - 2) - (8 : ℚ) / (4 * (dPoly s : ℚ) - (s : ℚ)) *
      ((dPoly s : ℚ) + 2 * (s : ℚ) + 2) := by
    have hden : (0 : ℚ) < 4 * (dPoly s : ℚ) - (s : ℚ) := by
      exact_mod_cast four_dPoly_sub_s_pos (by omega)
    have hnum : (0 : ℚ) ≤
        ((s : ℚ) - 2) * (4 * (dPoly s : ℚ) - (s : ℚ)) - 8 * ((dPoly s : ℚ) + 2 * (s : ℚ) + 2) := by
      have : 0 ≤ (s - 2) * (4 * dPoly s - s) - 8 * (dPoly s + 2 * s + 2) := by
        unfold dPoly; nlinarith
      exact_mod_cast this
    rw [sub_div_mul_eq _ _ _ _ hden.ne']
    exact div_nonneg hnum hden.le
  dsimp only
  rw [hthresh, hmax0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- An edge in a cost-coverage dual automaton. -/
structure DualEdge (V : Type*) where
  src : V
  dst : V
  cost : ℤ
  cov : ℤ

/-- Potential telescoping bound: if every edge on a valid chain satisfies
`Q * cost - P * cov + φ src - φ dst ≥ 0` and `0 ≤ φ v ≤ span`, then the sum along
the walk satisfies `Q * totalCost - P * totalCov ≥ φ w - φ u ≥ -span`. -/
theorem potential_telescope_bound {V : Type*} [DecidableEq V] {P Q span : ℤ} (φ : V → ℤ)
    (hφ_lo : ∀ v, 0 ≤ φ v) (hφ_hi : ∀ v, φ v ≤ span) :
    ∀ {u w : V} (path : List (DualEdge V))
      (_hvalid : ∀ e ∈ path, Q * e.cost - P * e.cov + φ e.src - φ e.dst ≥ 0)
      (_hchain : match path with
        | [] => u = w
        | e :: rest => e.src = u ∧
          (rest.foldl (fun prev cur => (prev.1 && decide (prev.2 = cur.src), cur.dst))
            (true, e.dst)) = (true, w)),
      Q * (path.map DualEdge.cost).sum - P * (path.map DualEdge.cov).sum ≥ φ w - φ u ∧
      Q * (path.map DualEdge.cost).sum - P * (path.map DualEdge.cov).sum ≥ -span := by
  have haux : ∀ (ps : List (DualEdge V)) (a b : V),
      (∀ e ∈ ps, Q * e.cost - P * e.cov + φ e.src - φ e.dst ≥ 0) →
      (ps.foldl (fun (acc : Bool × V) cur => (acc.1 && decide (acc.2 = cur.src), cur.dst))
        (true, a)) = (true, b) →
      Q * (ps.map DualEdge.cost).sum - P * (ps.map DualEdge.cov).sum ≥ φ b - φ a := by
    intro ps
    induction ps with
    | nil =>
      intro a b _ hch
      simp only [List.foldl_nil, Prod.mk.injEq, true_and] at hch
      subst hch; simp
    | cons e rest ih =>
      intro a b hval hch
      simp only [List.foldl_cons, Bool.true_and] at hch
      have he : Q * e.cost - P * e.cov + φ e.src - φ e.dst ≥ 0 := hval e (by simp)
      have hrest_val : ∀ e' ∈ rest, Q * e'.cost - P * e'.cov + φ e'.src - φ e'.dst ≥ 0 :=
        fun e' he' => hval e' (by simp [he'])
      have hacc_false : ∀ (xs : List (DualEdge V)) (c : V),
          (xs.foldl (fun (acc : Bool × V) cur => (acc.1 && decide (acc.2 = cur.src), cur.dst))
            (false, c)).1 = false := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs' ihx => intro _; simp [List.foldl_cons, ihx]
      have hae : a = e.src := by
        by_contra hne
        rw [decide_eq_false hne] at hch
        have := hacc_false rest e.dst
        rw [hch] at this
        simp at this
      rw [decide_eq_true hae] at hch
      have ih_res := ih e.dst b hrest_val hch
      simp only [List.map_cons, List.sum_cons]
      rw [hae]
      linarith
  intro u w path hvalid hchain
  have hmain : Q * (path.map DualEdge.cost).sum - P * (path.map DualEdge.cov).sum ≥ φ w - φ u := by
    match path with
    | [] =>
      simp only at hchain
      subst hchain; simp
    | e :: rest =>
      rcases hchain with ⟨hsrc, hrest_ch⟩
      have he : Q * e.cost - P * e.cov + φ e.src - φ e.dst ≥ 0 := hvalid e (by simp)
      have hrest_val : ∀ e' ∈ rest, Q * e'.cost - P * e'.cov + φ e'.src - φ e'.dst ≥ 0 :=
        fun e' he' => hvalid e' (by simp [he'])
      have hrest := haux rest e.dst w hrest_val hrest_ch
      simp only [List.map_cons, List.sum_cons]
      rw [hsrc] at he
      linarith
  have h1 := hφ_lo w
  have h2 := hφ_hi u
  exact ⟨hmain, by linarith⟩

/-- Unconditional Escape Shortfall Transfer Theorem (`r7_d07` / `r8_d06`), exact general form
matching `lb_unconditional_from_cert` in `tropical_engine.py`. -/
theorem escape_shortfall_transfer_general {s lb4 totalLen totalCost totalCov rem2cyc span P Q : ℤ}
    (hs : 1 ≤ s) (hQ : 1 ≤ Q) (hP : 0 ≤ P)
    (hcost : totalCost ≤ s * (totalLen - lb4))
    (hdual : -span ≤ Q * totalCost - P * totalCov)
    (hcov : s * rem2cyc ≤ totalCov) :
    lb4 + ⌈((P * s * rem2cyc - span : ℤ) : ℚ) / ((s * Q : ℤ) : ℚ)⌉ ≤ totalLen := by
  have hsQ_pos : (0 : ℤ) < s * Q := mul_pos (by omega) (by omega)
  have hsQ_pos_q : (0 : ℚ) < ((s * Q : ℤ) : ℚ) := by exact_mod_cast hsQ_pos
  have hint : P * s * rem2cyc - span ≤ (totalLen - lb4) * (s * Q) := by nlinarith
  have hq : ((P * s * rem2cyc - span : ℤ) : ℚ) / ((s * Q : ℤ) : ℚ) ≤ ((totalLen - lb4 : ℤ) : ℚ) := by
    rw [div_le_iff₀ hsQ_pos_q]
    exact_mod_cast hint
  have hceil : ⌈((P * s * rem2cyc - span : ℤ) : ℚ) / ((s * Q : ℤ) : ℚ)⌉ ≤ totalLen - lb4 :=
    Int.ceil_le.mpr hq
  omega

/-- Divisible-span corollary: when `span = s * span_term`, the factor `s` cancels, giving
`totalLen ≥ lb4 + ⌈(P * rem2cyc - span_term) / Q⌉`. -/
theorem escape_shortfall_transfer_divisible
    {s lb4 totalLen totalCost totalCov rem2cyc span_term P Q : ℤ}
    (hs : 1 ≤ s) (hQ : 1 ≤ Q) (hP : 0 ≤ P)
    (hcost : totalCost ≤ s * (totalLen - lb4))
    (hdual : -(s * span_term) ≤ Q * totalCost - P * totalCov)
    (hcov : s * rem2cyc ≤ totalCov) :
    lb4 + ⌈((P * rem2cyc - span_term : ℤ) : ℚ) / (Q : ℚ)⌉ ≤ totalLen := by
  have h := escape_shortfall_transfer_general hs hQ hP hcost hdual hcov
  have hsq : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have heq : ((P * s * rem2cyc - s * span_term : ℤ) : ℚ) / ((s * Q : ℤ) : ℚ) =
      ((P * rem2cyc - span_term : ℤ) : ℚ) / (Q : ℚ) := by
    push_cast
    rw [show (P : ℚ) * (s : ℚ) * (rem2cyc : ℚ) - (s : ℚ) * (span_term : ℚ) =
        (s : ℚ) * ((P : ℚ) * (rem2cyc : ℚ) - (span_term : ℚ)) by ring]
    exact mul_div_mul_left _ _ hsq
  rw [heq] at h
  exact h

/-- Direct Fritsch–Halfar (#9) corollary for all `n ≥ 7`. -/
theorem halfar_9_lower_bound_int {n D_loc fm2 : ℤ} (hn : 7 ≤ n)
    (hcov : 2 * (fm2 - (n - 2)) ≤ (n * n - 4 * n + 1) * D_loc) :
    ⌈((2 * (fm2 - (n - 2)) : ℤ) : ℚ) / ((n * n - 4 * n + 1 : ℤ) : ℚ)⌉ ≤ D_loc := by
  have hden : (0 : ℚ) < ((n * n - 4 * n + 1 : ℤ) : ℚ) := by
    have : 0 < n * n - 4 * n + 1 := by nlinarith
    exact_mod_cast this
  refine Int.ceil_le.mpr ?_
  rw [div_le_iff₀ hden]
  have hcov' : 2 * (fm2 - (n - 2)) ≤ D_loc * (n * n - 4 * n + 1) := by linarith
  exact_mod_cast hcov'

/-- Lemma 1B exact algebraic orbit/split identity and non-negativity of `s * D_loc` over `ℤ`. -/
theorem lemma1b_algebraic_identity
    {s r s_split e_ge3 c_ge3 distinct_1c m_runs num_c_used sum_q_orb sum_m_extra : ℤ}
    (hs : 1 ≤ s)
    (h_edge : e_ge3 = c_ge3 + (m_runs - 1))
    (h_orb : sum_q_orb = s * num_c_used - (distinct_1c + sum_m_extra))
    (h_comp : num_c_used ≤ m_runs + s_split + r)
    (h_cge3 : 0 ≤ c_ge3) (h_qorb : 0 ≤ sum_q_orb) (h_mext : 0 ≤ sum_m_extra) :
    s * (r + s_split + e_ge3 + 1) - distinct_1c =
      s * c_ge3 + s * (m_runs + s_split + r - num_c_used) + sum_q_orb + sum_m_extra ∧
    0 ≤ s * (r + s_split + e_ge3 + 1) - distinct_1c := by
  have hid : s * (r + s_split + e_ge3 + 1) - distinct_1c =
      s * c_ge3 + s * (m_runs + s_split + r - num_c_used) + sum_q_orb + sum_m_extra := by
    rw [h_edge, h_orb]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hcomp_nn : 0 ≤ m_runs + s_split + r - num_c_used := by omega
  nlinarith

end Superperm.Common
