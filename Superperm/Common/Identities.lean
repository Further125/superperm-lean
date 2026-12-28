import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# R9-D01 Module 2a: Identities

Exact algebraic conservation identities `(I)–(VI)` (`r7_d06`) and
`(P-II)–(P-V)` (`r8_d08`) over `ℤ` and `ℚ`, plus the single-anchor `0-cell`
barrier `θ_cap(s) = 1 + 2/(s²(s-3)) > 1` (`r7_d06`) and the fixed-pair `(0, s)`
barrier-break theorem `D ≥ (m - 3)! - 1`, `θ_cap^{(2, fixed s)}(s) < 1` (`r8_d08`).
-/

namespace Superperm.Common

/-- The universal 4chan (2011) lower bound: `1` for `n ≤ 1`,
`n! + (n - 1)! + (n - 2)! + n - 3` for `n ≥ 2`. -/
def lb4chan (n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else n.factorial + (n - 1).factorial + (n - 2).factorial + n - 3

theorem lb4chan_eq_ge2 {n : ℕ} (hn : 2 ≤ n) :
    lb4chan n = n.factorial + (n - 1).factorial + (n - 2).factorial + n - 3 := by
  simp [lb4chan, show ¬(n ≤ 1) by omega]

theorem lb4chan_values :
    lb4chan 1 = 1 ∧ lb4chan 2 = 3 ∧ lb4chan 3 = 9 ∧ lb4chan 4 = 33 ∧
    lb4chan 5 = 152 ∧ lb4chan 6 = 867 ∧ lb4chan 7 = 5884 ∧ lb4chan 8 = 46085 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact defect identity over `ℤ` for any transition walk with edge-weight counts. -/
theorem defect_identity_from_walk
    {n L r s slack e1 e2 e_ge3 excess_ge3 fn fnm1 fnm2 : ℤ}
    (h_len : L = n + slack + e1 + 2 * e2 + 2 * e_ge3 + excess_ge3)
    (h_steps : e1 + e2 + e_ge3 = fn + r - 1)
    (h_splits : e2 + e_ge3 = fnm1 - 1 + s) :
    L - (fn + fnm1 + fnm2 + n - 3) = slack + r + s + excess_ge3 - (fnm2 - 1) := by
  linarith

/-- `(II)` Exact leading-term cancellation `n * F_3(n + 1) = (n + 1) * (n + 1)!`. -/
theorem projection_II_leading_cancel (n fnm2 : ℤ) :
    let fnm1 := (n - 1) * fnm2
    let fn := n * fnm1
    let fnp1 := (n + 1) * fn
    n * (fnp1 + fn + fnm1) = (n + 1) * fnp1 := by
  dsimp only; ring

/-- `(II)` Exact 4chan defect projection shift `n * lb4(n+1) - (n+1) * lb4(n)`. -/
theorem projection_II_defect_shift (n fnm2 : ℤ) :
    let m := n + 1
    let fnm1 := (n - 1) * fnm2
    let fn := n * fnm1
    let fnp1 := (n + 1) * fn
    let lb4_m := fnp1 + fn + fnm1 + m - 3
    let lb4_n := fn + fnm1 + fnm2 + n - 3
    n * lb4_m - m * lb4_n =
      (m - 2) * fnp1 + (m * m - 3 * m + 1) * fnm1 + (m * m - 4 * m + 2) * fnm2 + 3 := by
  dsimp only; ring

/-- `(III)` Exact revisit sum consistency check for 1-symbol deletion. -/
theorem projection_III_revisit_sum
    {m r s e1_tight e1_slack phi walk_sum rev_sum fm fm1 : ℤ}
    (h_walk_sum : walk_sum = m * (fm + r) - e1_tight + phi)
    (h_rev_sum : rev_sum = walk_sum - m * fm1)
    (h_e1 : e1_tight + e1_slack = (fm + r - 1) - (fm1 - 1 + s))
    (h_fm : fm = m * fm1) :
    let n := m - 1
    rev_sum = n * (n * fm1) + n * r + s + e1_slack + phi := by
  dsimp only
  rw [h_rev_sum, h_walk_sum, h_fm]
  have het : e1_tight = m * fm1 + r - fm1 - s - e1_slack := by linarith
  rw [het]
  ring

/-- `(IV)` Exact `P_k` cancellation in `∑_x D(W_x)` and edge-weight length conservation. -/
theorem projection_IV_coeffs (m k : ℤ) :
    let n := m - 1
    k * (m - k) + (k - 1) * k = n * k ∧
    (k - 2) * (m - k) + (k - 3) * k = n * (k - 2) - 2 ∧
    (1 + 1 + (k - 2) - k = 0) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- `(V)` Exact per-symbol split identity and 2-edge cap corollary. -/
theorem projection_V_split_and_e2_cap
    {s_wx s_w e2_x P_ge2_x c3c_x fm1 fm2 : ℤ}
    (h_split_eq : s_wx = (fm1 - fm2) + s_w - e2_x + P_ge2_x)
    (h_sx_nn : 0 ≤ s_wx)
    (h_P_le : P_ge2_x ≤ -c3c_x) :
    e2_x + c3c_x ≤ fm1 - fm2 + s_w := by
  linarith

/-- `(V)` Exact split-sum constant identity for 1-symbol deletion. -/
theorem projection_V_split_sum_const (m fm2 : ℤ) :
    let fm1 := (m - 1) * fm2
    m * (fm1 - fm2) - 2 * (fm1 - 1) = (m * m - 4 * m + 2) * fm2 + 2 := by
  dsimp only; ring

/-- `(VI)` Exact unrotated-deficit sum consistency check. -/
theorem projection_VI_unrotated_sum
    {m fm1 r s e1 : ℤ}
    (h_e1 : e1 = m * fm1 + r - fm1 - s) :
    m * fm1 + r - e1 = fm1 + s := by
  linarith

/-- Single-anchor `0-cell` `θ_cap(s) = 1 + 2 / (s²(s - 3)) > 1` for all `s ≥ 4` (`r7_d06`). -/
theorem r7_d06_single_anchor_theta_cap_gt_one {s : ℚ} (hs : 4 ≤ s) :
    ((s - 1) / s) * (s * s - 2 * s - 2) / (s * s - 3 * s) = 1 + 2 / (s * s * (s - 3)) ∧
    1 < ((s - 1) / s) * (s * s - 2 * s - 2) / (s * s - 3 * s) := by
  have hs0 : s ≠ 0 := by linarith
  have hs3 : s - 3 ≠ 0 := by linarith
  have hden : s * s - 3 * s ≠ 0 := by nlinarith
  have hden2 : s * s * (s - 3) ≠ 0 := by nlinarith
  have heq : ((s - 1) / s) * (s * s - 2 * s - 2) / (s * s - 3 * s) = 1 + 2 / (s * s * (s - 3)) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_iff (mul_ne_zero hs0 hden)]
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    have hmul : s * (s * s - 3 * s) = s * s * (s - 3) := by ring
    rw [hmul, mul_div_cancel_right₀ _ hden2]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < 2 / (s * s * (s - 3)) := div_pos (by norm_num) (by nlinarith)
  linarith

/-- `(P-II)` Exact 2-symbol deletion leading term `F_3(m) = m² (m - 2)!` and defect shift `Δ_2(m)`. -/
theorem pair_projection_PII_delta2 (m fmm4 : ℤ) :
    let fmm3 := (m - 3) * fmm4
    let fmm2 := (m - 2) * fmm3
    let fmm1 := (m - 1) * fmm2
    let fm := m * fmm1
    2 * (fm + fmm1 + fmm2) = 2 * m * m * fmm2 ∧
    (m - 1) * (m - 2) * (fm + fmm1 + fmm2 + m - 3) -
      m * (m - 1) * (fmm2 + fmm3 + fmm4 + m - 5) =
    (m - 1) * (m - 2) * (fm + fmm1) - 2 * (m - 1) * fmm2 -
      m * (m - 1) * (fmm3 + fmm4) + 6 * (m - 1) := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- `(P-IV)` Exact Vandermonde and weighted conservation identities for `P_k^{(2)}`. -/
theorem pair_projection_PIV_vandermonde (m k : ℤ) :
    (m - k) * (m - k - 1) + 2 * k * (m - k) + k * (k - 1) = m * (m - 1) ∧
    k * (m - k) * (m - k - 1) + 2 * (k - 1) * k * (m - k) + (k - 2) * k * (k - 1) =
      k * (m - 1) * (m - 2) := by
  exact ⟨by ring, by ring⟩

/-- `(P-V)` & `(V-CS)` `r8_d08` fixed-pair `(0, s)` `0-cell` barrier-break theorem. -/
theorem r8_d08_fixed_pair_defect_lb
    {D r s e2 e3 e_ge4 excess_ge3 P_ge2_0s s_0s fm1 fm2 fm3 : ℤ}
    (h_defect : D = r + s + excess_ge3 - (fm2 - 1))
    (h_split_total : e2 + e3 + e_ge4 = fm1 - 1 + s)
    (h_e2_cap : e2 ≤ fm1 - fm2 + s)
    (h_s0s : s_0s = (fm1 - fm3) + s - e2 - e3 + P_ge2_0s)
    (h_s0s_nn : 0 ≤ s_0s)
    (h_P0 : P_ge2_0s = 0)
    (h_excess : e3 + 2 * e_ge4 ≤ excess_ge3)
    (h_r_nn : 0 ≤ r) (h_s_nn : 0 ≤ s) :
    fm3 - 1 ≤ D := by
  have he4 : fm3 - 1 ≤ e_ge4 := by linarith
  have he34 : fm2 - 1 ≤ e3 + e_ge4 := by linarith
  linarith

/-- `r8_d08` fixed-pair anchor concentration cap `θ_cap^{(2, fixed s)}(s) = 1 - 1/(s(s-1)) < 1`. -/
theorem r8_d08_fixed_pair_theta_cap_lt_one {s : ℚ} (hs : 2 ≤ s) :
    1 - 1 / (s * (s - 1)) < 1 := by
  have hpos : 0 < 1 / (s * (s - 1)) := div_pos (by norm_num) (by nlinarith)
  linarith

end Superperm.Common
