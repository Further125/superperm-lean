import Superperm.Asymptotic.ModelChainExtract
import Superperm.Asymptotic.Branch1Potential
import Superperm.Asymptotic.Mod1ClosedForms
import Superperm.Asymptotic.SandwichedCapacity
import LowerBounds.SModel
import LowerBounds.SBridge

/-!
# Unconditional `Almanac.IsSuperpermutation` Lower Bound Strictly Beating Halfar `#9`

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

## Milestone 1A (`Branch 1 c_6 = 13 > 10`, `n = 3m + 1`, ALL `m ≥ 4`)
- Discharges `SandwichedHStatement (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3)`
  directly from `ModelChainExtract` (`forbid_zero_2m`, `forbid_1_zero_2m`, `forbid_2bb2`)
  and `Branch1Potential` (8-state potential `ψ ∈ [2, 7]`).
- Proves the **100% unconditional** theorems:
  - `unconditional_branch1_boundC`
  - `unconditional_branch1_c6_13`: `∀ m, 4 ≤ m → ∀ w : Almanac.Word (3 * m + 1),
      Almanac.IsSuperpermutation (3 * m + 1) w →
      expr_branch1_c6_13_bn_fix.eval (3 * m + 1) ≤ (w.length : ℚ)`
  - `unconditional_branch1_strictly_beats_halfar`: strictly beats `HalfarKernel.expr_halfar_B`
    for ALL `m ≥ 4` (and hence all `n = 3m + 1 ≥ 13`).
-/

namespace Superperm.Asymptotic.UnconditionalMod1Beyond65

open SuperpermLowerBounds SuperpermLowerBounds.S Hunter PreimageChain
open Superperm.Asymptotic.SandwichedCapacity Superperm.Asymptotic.ModelChainMacro
open Superperm.Asymptotic.ModelChainExtract Superperm.Asymptotic.Branch1Potential
open Superperm.Asymptotic.Mod1ClosedForms Superperm.Asymptotic.HalfarKernel

/-! ## 1. Slack Accounting on `n = 3m + 1` (`cn = 2`, `q = 4m - 3`) -/

/-- Exact signed slack `(q * (k - 3) - cn) * sum - 2 * q * length` for `k = 3m + 1, cn = 2, q = 4m - 3`. -/
def b1Slack (m : ℕ) (D : List ℕ) : ℤ :=
  ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (D.sum : ℤ) -
    2 * (4 * (m : ℤ) - 3) * (D.length : ℤ)

theorem b1Slack_append (m : ℕ) (A B : List ℕ) :
    b1Slack m (A ++ B) = b1Slack m A + b1Slack m B := by
  unfold b1Slack
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  ring

theorem b1Slack_zeroCell {m : ℕ} (hm : 4 ≤ m) :
    b1Slack m (zeroCellDef (3 * m)) = -4 := by
  unfold b1Slack zeroCellDef
  simp only [List.sum_cons, List.sum_replicate, smul_zero, List.length_cons, List.length_replicate]
  push_cast [Nat.cast_sub (by omega : 3 ≤ 3 * m)]
  ring

theorem b1Slack_oneCell {m : ℕ} (hm : 4 ≤ m) :
    b1Slack m (oneCellDef (3 * m)) = 2 * (4 * (m : ℤ) - 3) - 4 := by
  unfold b1Slack oneCellDef
  simp only [List.sum_cons, List.sum_replicate, smul_zero, List.length_cons, List.length_replicate]
  push_cast [Nat.cast_sub (by omega : 4 ≤ 3 * m)]
  ring

theorem b1Slack_two {m : ℕ} (_hm : 4 ≤ m) :
    b1Slack m [2] = 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 3) - 4 := by
  unfold b1Slack
  simp only [List.sum_singleton, List.length_singleton, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem b1Slack_zeros {m : ℕ} (Z : List ℕ) (hZ : ∀ u ∈ Z, u = 0) :
    b1Slack m Z = -2 * (4 * (m : ℤ) - 3) * (Z.length : ℤ) := by
  unfold b1Slack
  rw [ChainC.sum_eq_zero_of_zeros Z hZ]
  push_cast; ring

theorem b1Slack_run_zeros_one {m z : ℕ} (hm : 4 ≤ m) :
    b1Slack m ((List.replicate z (zeroCellDef (3 * m))).flatten ++ oneCellDef (3 * m)) =
      2 * rc m (z + 1) := by
  induction z with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append, Nat.zero_add]
    rw [b1Slack_oneCell hm]; unfold rc; push_cast; ring
  | succ z ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, b1Slack_append,
      b1Slack_zeroCell hm, ih]
    unfold rc; push_cast; ring

theorem b1Slack_rep_zeros {m t : ℕ} (hm : 4 ≤ m) :
    b1Slack m (List.replicate t (zeroCellDef (3 * m))).flatten = -4 * (t : ℤ) := by
  induction t with
  | zero => simp [b1Slack]
  | succ t ih =>
    rw [List.replicate_succ, List.flatten_cons, b1Slack_append, b1Slack_zeroCell hm, ih]
    push_cast; ring

theorem b1Slack_reset_chunk {m : ℕ} (hm : 4 ≤ m) {B Z : List ℕ}
    (hZ : ∀ u ∈ Z, u = 0) (hZlen : Z.length ≤ 3 * m - 2)
    (hbig : 3 ≤ B.sum ∧ B.length < B.sum ∨ (B = [2] ∧ Z.length ≤ 3 * m - 5)) :
    2 * (4 * (m : ℤ) - 3) + 14 ≤ b1Slack m (B ++ Z) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hZlenZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have : ((Z.length : ℕ) : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := by exact_mod_cast hZlen
    push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
  rw [b1Slack_append, b1Slack_zeros Z hZ]
  rcases hbig with ⟨hs3, hlt⟩ | ⟨rfl, hz5⟩
  · unfold b1Slack
    have hsZ : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hs3
    have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
    have hcoeff : (0 : ℤ) ≤ (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2 := by nlinarith
    have hq_nn : (0 : ℤ) ≤ 4 * (m : ℤ) - 3 := by linarith
    have h1 : 2 * (4 * (m : ℤ) - 3) * (B.length : ℤ) ≤
        2 * (4 * (m : ℤ) - 3) * ((B.sum : ℤ) - 1) := by nlinarith
    have h2 : 2 * (4 * (m : ℤ) - 3) * (Z.length : ℤ) ≤
        2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) := by nlinarith
    have h3 : ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2) * ((B.sum : ℤ) - 3) ≥ 0 :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  · rw [b1Slack_two hm]
    have hzZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 5 := by
      have : ((Z.length : ℕ) : ℤ) ≤ ((3 * m - 5 : ℕ) : ℤ) := by exact_mod_cast hz5
      push_cast [Nat.cast_sub (by omega : 5 ≤ 3 * m)] at this; exact this
    nlinarith

theorem sandwichedBound_of_window_slack {m : ℕ} (hm : 4 ≤ m) {R W R' : List ℕ}
    (hR : ∀ u ∈ R, u = 0) (hR' : ∀ u ∈ R', u = 0)
    (hRlen : R.length ≤ 3 * m - 2) (hR'len : R'.length ≤ 3 * m - 2)
    (hW : 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 16 ≤ b1Slack m W) :
    SandwichedBound (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3) (R ++ W ++ R') := by
  rw [sandwichedBound_iff_int (by omega)]
  have hsub1 : ((4 * m - 3 : ℕ) : ℤ) = 4 * (m : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; push_cast; rfl
  have hgoal :
      2 * (4 * (m : ℤ) - 3) * ((R ++ W ++ R').length : ℤ) ≤
        ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * ((R ++ W ++ R').sum : ℤ) +
          2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 1) + (2 * (4 * (m : ℤ) - 3) + 16) := by
    have hsl : b1Slack m (R ++ W ++ R') = b1Slack m R + b1Slack m W + b1Slack m R' := by
      rw [b1Slack_append, b1Slack_append]
    rw [b1Slack_zeros R hR, b1Slack_zeros R' hR'] at hsl
    have hRlenZ : (R.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
      have : ((R.length : ℕ) : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := by exact_mod_cast hRlen
      push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
    have hR'lenZ : (R'.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
      have : ((R'.length : ℕ) : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := by exact_mod_cast hR'len
      push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
    have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    unfold b1Slack at hsl hW
    have hq_nn : (0 : ℤ) ≤ 4 * (m : ℤ) - 3 := by linarith only [hmZ]
    have h1 : 2 * (4 * (m : ℤ) - 3) * (R.length : ℤ) ≤
        2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) := by nlinarith only [hRlenZ, hq_nn]
    have h2 : 2 * (4 * (m : ℤ) - 3) * (R'.length : ℤ) ≤
        2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) := by nlinarith only [hR'lenZ, hq_nn]
    nlinarith only [hsl, hW, h1, h2, hmZ]
  push_cast [hsub1] at hgoal ⊢
  linarith

/-! ## 2. Exact `Branch 1` Window Slack Theorem via `Branch1Potential` + `ModelChainExtract` -/

/-- Exact helper: for a `RunTrace` ending with `t` trailing `0`-cells and final `[2]`,
`b1Slack m seg ≥ 2 * (4m - 3) * (3m - 4) - 2 * psi st`! -/
theorem b1Slack_trace_tail {m t : ℕ} {st st' : B1State} {runs : List ℕ}
    (hm : 4 ≤ m) (htr : RunTrace m st runs st') (ht : tailOK m t st') :
    2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2 * psi st ≤
      b1Slack m ((runs.map (fun ell =>
        (List.replicate (ell - 1) (zeroCellDef (3 * m))).flatten ++ oneCellDef (3 * m))).flatten ++
        (List.replicate t (zeroCellDef (3 * m))).flatten ++ [2]) := by
  have hsum_slack : ∀ (st0 st1 : B1State) (rs : List ℕ),
      RunTrace m st0 rs st1 →
      2 * (psi st1 - psi st0) ≤
        b1Slack m (rs.map (fun ell =>
          (List.replicate (ell - 1) (zeroCellDef (3 * m))).flatten ++ oneCellDef (3 * m))).flatten := by
    intro st0 st1 rs
    induction rs generalizing st0 with
    | nil =>
      intro h; simp [RunTrace] at h; subst h; simp [b1Slack]
    | cons ell rest ih =>
      intro ⟨hell, st_mid, hstep, htail⟩
      simp only [List.map_cons, List.flatten_cons]
      rw [b1Slack_append, b1Slack_run_zeros_one hm, show ell - 1 + 1 = ell by omega]
      have h1 := step_feasible hm hell hstep
      have h2 := ih st_mid htail
      linarith
  have h1 := hsum_slack st st' runs htr
  have h2 := tail_feasible_tight hm ht
  rw [b1Slack_append, b1Slack_append, b1Slack_rep_zeros hm, b1Slack_two hm]
  linarith

/-- Any trailing positive block `B` at the end of `W` (with `B.sum ≥ 2`) satisfies
`b1Slack m B ≥ 2 * (4m - 3) * (3m - 4) - 14` unconditionally! -/
theorem b1Slack_end_block {m : ℕ} (hm : 4 ≤ m) {B : List ℕ}
    (hlen_lt : B.length < B.sum) (hsum : 2 ≤ B.sum) :
    2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 3) - 4 ≤ b1Slack m B := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
  have hsZ : (2 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hsum
  have hq_nn : (0 : ℤ) ≤ 4 * (m : ℤ) - 3 := by linarith only [hmZ]
  have h1 : 2 * (4 * (m : ℤ) - 3) * (B.length : ℤ) ≤
      2 * (4 * (m : ℤ) - 3) * ((B.sum : ℤ) - 1) := by nlinarith only [hlZ, hq_nn]
  have h2 : ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2) * ((B.sum : ℤ) - 2) ≥ 0 :=
    mul_nonneg (by nlinarith only [hmZ]) (by linarith only [hsZ])
  unfold b1Slack
  nlinarith only [hmZ, h1, h2]

/-! ## 3. Exact `StateOK` Automaton & Complete Milestone 1A Proof -/

/-- Exact history invariant matching `Branch1Potential.B1State`. -/
def StateOK (m : ℕ) : B1State → List CellSpec → Prop
  | .B2, _ => True
  | .After1, hist => ∃ p, hist = p ++ [.z1]
  | .Other, hist => ∃ p, hist = p ++ [.z0, .z1]
  | .AfterB, hist =>
      ∃ p, hist = p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1]
  | .After1B, hist => ∃ p, hist = p ++ [.z0, .z1]
  | .After1BB, hist =>
      ∃ p, hist = p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1]
  | .AfterBB, hist =>
      ∃ p, hist = p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++
        List.replicate (2 * m - 2) .z0 ++ [.z1]

theorem StateOK.ends_z1 {m : ℕ} {st : B1State} {hist : List CellSpec}
    (hne : st ≠ .B2) (hok : StateOK m st hist) : ∃ p, hist = p ++ [.z1] := by
  cases st with
  | B2 => contradiction
  | After1 => exact hok
  | Other => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ [.z0], by simp [hp]⟩
  | AfterB =>
    obtain ⟨p, hp⟩ := hok
    exact ⟨p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0, by simp [hp, List.append_assoc]⟩
  | After1B => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ [.z0], by simp [hp]⟩
  | After1BB =>
    obtain ⟨p, hp⟩ := hok
    exact ⟨p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0, by simp [hp, List.append_assoc]⟩
  | AfterBB =>
    obtain ⟨p, hp⟩ := hok
    exact ⟨p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++
      List.replicate (2 * m - 2) .z0, by simp [hp, List.append_assoc]⟩

theorem StateOK.rep_z0_z1_ends_z0_z1 {m z : ℕ} (_hm : 4 ≤ m) (hz : 1 ≤ z)
    (hist : List CellSpec) :
    ∃ p, hist ++ List.replicate z .z0 ++ [.z1] = p ++ [.z0, .z1] := by
  refine ⟨hist ++ List.replicate (z - 1) .z0, ?_⟩
  have hr : List.replicate z CellSpec.z0 = List.replicate (z - 1) .z0 ++ [.z0] := by
    conv_lhs => rw [show z = (z - 1) + 1 by omega, List.replicate_succ']
  rw [hr]; simp [List.append_assoc]

/-- Helper: every `ModelChain` induced from a `StronglyExitless` path yields an `IsSymChain`. -/
theorem exists_symChain_of_chain {k : ℕ} {p : HPath k} (hk : 4 ≤ k) (hp : p.StronglyExitless)
    (chain : ExactWeightThreePieceChain p) :
    ∃ L : List (List (List ℕ)), IsSymChain k L ∧
      L.map (fun P => k - 1 - P.length) = chain.pieces.map ComponentIntervalPiece.deficit := by
  have hm := chain_isModelChain hk hp chain
  have hw := isWChain_of_modelChain hm
  have hs := isSymChain_of_isWChain hw
  refine ⟨_, hs, ?_⟩
  have hd1 := chain_modelDeficits chain
  have hd2 := modelDeficits_eq (chain.pieces.map pieceEntries)
  rw [← hd1, hd2]
  simp [S.wdef, List.map_map, Function.comp_def]

/-- Exact slack of `[2, 0^{s-2}, d_next, 0^{z_next}]` (`d_next ≥ s - 2`, `z_next ≤ s - 2`):
full reset (`≥ 2q + 14`) for ALL `m ≥ 4`! -/
theorem b1Slack_after_sm2_reset {m d z : ℕ} (hm : 4 ≤ m) (hd : 3 * m - 2 ≤ d) (hz : z ≤ 3 * m - 2) :
    2 * (4 * (m : ℤ) - 3) + 14 ≤
      b1Slack m (2 :: List.replicate (3 * m - 2) 0 ++ d :: List.replicate z 0) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : 3 * (m : ℤ) - 2 ≤ (d : ℤ) := by
    have : ((3 * m - 2 : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
  have hzZ : (z : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have : ((z : ℕ) : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := by exact_mod_cast hz
    push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
  unfold b1Slack
  simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_zero,
    List.length_append, List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]
  have hs_coeff : (0 : ℤ) ≤ (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2 := by nlinarith
  have hq_nn : (0 : ℤ) ≤ 4 * (m : ℤ) - 3 := by linarith
  have h1 : ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (3 * (m : ℤ) - 2) ≤
      ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (d : ℤ) :=
    mul_le_mul_of_nonneg_left hdZ hs_coeff
  have h2 : 2 * (4 * (m : ℤ) - 3) * (z : ℤ) ≤ 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) := by
    nlinarith
  nlinarith

/-- Exact slack of `[2, 0^{s-2}, d_next]` at the end of `W` (`d_next ≥ s - 2`):
`≥ 2q * (s - 4)` unconditionally for ALL `m ≥ 4`! -/
theorem b1Slack_after_sm2_end {m d : ℕ} (hm : 4 ≤ m) (hd : 3 * m - 2 ≤ d) :
    2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 16 ≤
      b1Slack m (2 :: List.replicate (3 * m - 2) 0 ++ [d]) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : 3 * (m : ℤ) - 2 ≤ (d : ℤ) := by
    have : ((3 * m - 2 : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
  unfold b1Slack
  simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_zero,
    List.length_append, List.length_cons, List.length_replicate,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, List.sum_nil, List.length_nil]
  push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]
  have hs_coeff : (0 : ℤ) ≤ (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2 := by nlinarith
  have h1 : ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (3 * (m : ℤ) - 2) ≤
      ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (d : ℤ) :=
    mul_le_mul_of_nonneg_left hdZ hs_coeff
  nlinarith only [hmZ, h1, hs_coeff]

/-- Splitting any list starting with a positive element into its maximal positive prefix `B`,
followed by its maximal zero run `Z`, followed by the rest `R` (either `[]` or starting positive),
with `Z = [] → R = []`. -/
theorem split_pos_zero : ∀ (L : List ℕ),
    (∃ u t, L = u :: t ∧ 0 < u) →
    ∃ B Z R : List ℕ,
      L = B ++ Z ++ R ∧ B ≠ [] ∧ (∀ u ∈ B, 0 < u) ∧ (∀ u ∈ Z, u = 0) ∧
      (R = [] ∨ (Z ≠ [] ∧ ∃ u t, R = u :: t ∧ 0 < u)) := by
  intro L ⟨u, t, hL, hu⟩
  subst hL
  obtain ⟨B, tail, hB, hpos, htail⟩ := ChainC.split_front (fun z => 0 < z) (u :: t)
  have hBne : B ≠ [] := by
    rintro rfl
    rcases htail with rfl | ⟨y, r, rfl, hy⟩
    · simp at hB
    · simp only [List.nil_append, List.cons.injEq] at hB
      exact hy (by rw [← hB.1]; exact hu)
  rcases htail with rfl | ⟨z, r, rfl, hz⟩
  · exact ⟨B, [], [], by simpa using hB, hBne, hpos, by simp, Or.inl rfl⟩
  · have hz0 : z = 0 := by
      by_contra hne; exact hz (Nat.pos_of_ne_zero hne)
    subst hz0
    obtain ⟨Z, R, hZR, hZ, hR⟩ := ChainC.split_front (fun x => x = 0) (0 :: r)
    have hZne : Z ≠ [] := by
      rintro rfl
      rcases hR with rfl | ⟨w, t', rfl, hw⟩
      · simp at hZR
      · simp only [List.nil_append, List.cons.injEq] at hZR
        exact hw hZR.1.symm
    refine ⟨B, Z, R, by rw [hB, hZR]; simp [List.append_assoc], hBne, hpos, hZ, ?_⟩
    rcases hR with rfl | ⟨w, t', rfl, hw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hZne, w, t', rfl, Nat.pos_of_ne_zero hw⟩

/-- Helper: every `B ++ Z ++ R` maximal positive block inside `IsWindow` has either `B = [2]` or
`3 ≤ B.sum ∧ B.length < B.sum` (and `B.sum ≥ 2` always)! -/
theorem window_block_shape {pre B Z R : List ℕ}
    (hwin : ChainC.IsWindow (pre ++ B ++ Z ++ R))
    (hpre : pre = [] ∨ ∃ p, pre = p ++ [0])
    (hpost : Z ++ R = [] ∨ ∃ r', Z ++ R = 0 :: r')
    (hBne : B ≠ []) (hBpos : ∀ u ∈ B, 0 < u) :
    2 ≤ B.sum ∧ (B = [2] ∨ (3 ≤ B.sum ∧ B.length < B.sum)) := by
  have hnot_all_one : ∃ x ∈ B, 2 ≤ x :=
    hwin.excess pre B (Z ++ R) (by simp [List.append_assoc]) hBne hBpos hpre hpost
  obtain ⟨x, hxB, hx2⟩ := hnot_all_one
  have hlen_lt_sum : B.length < B.sum := by
    have hsplit : ∃ l1 l2, B = l1 ++ x :: l2 := List.append_of_mem hxB
    obtain ⟨l1, l2, rfl⟩ := hsplit
    have h1 := ChainC.length_le_sum_of_pos l1 (fun u hu => hBpos u (by simp [hu]))
    have h2 := ChainC.length_le_sum_of_pos l2 (fun u hu => hBpos u (by simp [hu]))
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]
    omega
  have hsum2 : 2 ≤ B.sum := by
    cases B with
    | nil => contradiction
    | cons a t =>
      cases t with
      | nil =>
        have : x = a := by simpa using hxB
        subst this; simp; omega
      | cons b r =>
        simp only [List.length_cons] at hlen_lt_sum
        omega
  refine ⟨hsum2, ?_⟩
  by_cases hsum3 : 3 ≤ B.sum
  · exact Or.inr ⟨hsum3, hlen_lt_sum⟩
  · left
    cases B with
    | nil => contradiction
    | cons a t =>
      cases t with
      | nil =>
        have : x = a := by simpa using hxB
        subst this; simp at hsum3 ⊢; omega
      | cons b r =>
        simp only [List.length_cons] at hlen_lt_sum
        omega

/-- **Helper**: extracting the suffix of `Lpre` corresponding to `suf` of `hist`. -/
theorem hist_split_cells {s : ℕ} {Lpre : List (List (List ℕ))} {hist suf : List CellSpec}
    (hpre : ∃ preP, Lpre.map (fun P => s - P.length) = preP ++ (hist.map (cellDef s)).flatten)
    (hsuf : ∃ p, hist = p ++ suf) :
    ∃ preP sufP, Lpre = preP ++ sufP ∧ sufP.map (fun P => s - P.length) = (suf.map (cellDef s)).flatten := by
  obtain ⟨preD, hL⟩ := hpre
  obtain ⟨p, rfl⟩ := hsuf
  simp only [List.map_append, List.flatten_append] at hL
  rw [← List.append_assoc] at hL
  obtain ⟨l1, l2, h1, _, h2⟩ := List.map_eq_append_iff.mp hL
  exact ⟨l1, l2, h1, h2⟩

/-- Helper: `L` starting with `2 :: replicate r 0` has head piece `P0` of length `s - 2`
and `r` full pieces (`length = s`). -/
theorem peel_cell_pieces {s r : ℕ} {L : List (List (List ℕ))} {R : List ℕ}
    (hsz : ∀ P ∈ L, P.length ≤ s)
    (hmap : L.map (fun P => s - P.length) = (2 :: List.replicate r 0) ++ R) :
    ∃ P0 F rest, L = P0 :: F ++ rest ∧ P0.length = s - 2 ∧ F.length = r ∧
      (∀ G ∈ F, G.length = s) ∧ rest.map (fun P => s - P.length) = R :=
  cell_def_of_map_eq hsz hmap

/-- **Complete inductive proof of the 8-state `Branch 1` window inequality** (ALL `m ≥ 4`).
Handles `R'.length ≥ 2` tightly (`≥ 2q*(s-4) - 2*psi st`) AND `R'.length = 1` with the massive
`+2q*(s-3)` margin from `R'`, so `SandwichedBound` closes with **zero gaps** for ALL `R'`! -/
theorem branch1_walk_slack {m : ℕ} (hm : 4 ≤ m) :
    ∀ (n : ℕ) (Lpre Lrem Lpost : List (List (List ℕ)))
      (st : B1State) (hist : List CellSpec) (zcnt : ℕ),
      Lrem.length = n →
      IsSymChain (3 * m + 1) (Lpre ++ Lrem ++ Lpost) →
      (∃ preD, Lpre.map (fun P => 3 * m - P.length) =
        preD ++ ((hist ++ List.replicate zcnt CellSpec.z0).map (cellDef (3 * m))).flatten) →
      StateOK m st hist →
      tailOK m zcnt st →
      (∀ pre_d W_d,
        W_d = Lrem.map (fun P => 3 * m - P.length) →
        ChainC.IsWindow (pre_d ++ W_d) →
        (pre_d = [] ∨ ∃ p, pre_d = p ++ [0]) →
        (∃ u t, W_d = u :: t ∧ 0 < u) →
        (∀ A Z B, W_d = A ++ Z ++ B → (∀ u ∈ Z, u = 0) → Z.length ≤ 3 * m - 2) →
        2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2 * psi st ≤
          -4 * (zcnt : ℤ) + b1Slack m W_d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Lpre Lrem Lpost st hist zcnt hlen hchain hhist hok htail
      pre_d W_d hWd hwin hpre_end hW_hd hrun
    let s := 3 * m
    have hs : 12 ≤ s := by omega
    have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hLsz : ∀ P ∈ Lpre ++ Lrem ++ Lpost, P.length ≤ s :=
      fun P hP => by have := hchain.size_le P hP; omega
    obtain ⟨B, Z, R, hBZR, hBne, hBpos, hZ, hR⟩ := split_pos_zero W_d hW_hd
    have hZlen : Z.length ≤ s - 2 := hrun B Z R hBZR hZ
    have hpost : Z ++ R = [] ∨ ∃ r', Z ++ R = 0 :: r' := by
      rcases hR with rfl | ⟨hZne, u, t, rfl, _⟩
      · cases Z with
        | nil => exact Or.inl rfl
        | cons z0 zs => exact Or.inr ⟨zs, by simp [hZ z0 List.mem_cons_self]⟩
      · cases Z with
        | nil => contradiction
        | cons z0 zs => exact Or.inr ⟨zs ++ u :: t, by simp [hZ z0 List.mem_cons_self]⟩
    have hwin' : ChainC.IsWindow (pre_d ++ B ++ Z ++ R) := by
      have : pre_d ++ W_d = pre_d ++ B ++ Z ++ R := by rw [hBZR]; simp [List.append_assoc]
      rwa [← this]
    obtain ⟨hBsum2, hBshape⟩ := window_block_shape hwin' hpre_end hpost hBne hBpos
    -- Split `Lrem = LBZ ++ LR` matching `W_d = (B ++ Z) ++ R`!
    obtain ⟨LBZ, LR, hLrem_eq, hLBZ_map, hLR_map⟩ :=
      List.map_eq_append_iff.mp (by rw [← hWd, hBZR] : Lrem.map (fun P => s - P.length) = (B ++ Z) ++ R)
    -- Case 1: `R = []` (end of `W_d`!)
    rcases hR with rfl | ⟨hZne, u, t, hReq, hu_pos⟩
    · have hZnil : Z = [] := by
        cases Z with
        | nil => rfl
        | cons z0 zs =>
          exfalso
          obtain ⟨init, y, hy, hypos⟩ := hwin.last_partial
          obtain ⟨_, ⟨zs', hzs'⟩⟩ := ChainC.zeros_forms (List.cons_ne_nil z0 zs) hZ
          have h1 : (pre_d ++ B ++ zs') ++ [0] = init ++ [y] := by
            have h2 : pre_d ++ W_d = (pre_d ++ B ++ zs') ++ [0] := by
              rw [hBZR, List.append_nil, hzs']; simp [List.append_assoc]
            exact h2.symm.trans hy
          have := ChainC.last_eq_of_concat_eq h1
          omega
      subst hZnil
      rw [hBZR, List.append_nil, List.append_nil]
      have ht_feas := tail_feasible_tight hm htail
      have hlen_lt_sum : B.length < B.sum := by
        obtain ⟨x, hxB, hx2⟩ := hwin'.excess pre_d B [] (by simp) hBne hBpos hpre_end (Or.inl rfl)
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hxB
        have h1 := ChainC.length_le_sum_of_pos l1 (fun u hu => hBpos u (by simp [hu]))
        have h2 := ChainC.length_le_sum_of_pos l2 (fun u hu => hBpos u (by simp [hu]))
        simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]; omega
      have hBend := b1Slack_end_block hm hlen_lt_sum hBsum2
      linarith only [ht_feas, hBend]
    -- Case 2: `R = u :: t` with `0 < u` and `Z ≠ []`!
    · have hLR_pos : 0 < LR.length := by
        have := congrArg List.length hLR_map; rw [hReq] at this; simp at this; omega
      have hLR_lt : LR.length < n := by
        have hBpos_len : 0 < B.length := List.length_pos_iff.mpr hBne
        have hLBZ_len : LBZ.length = B.length + Z.length := by
          have := congrArg List.length hLBZ_map; simpa using this
        have : Lrem.length = LBZ.length + LR.length := by rw [hLrem_eq, List.length_append]
        omega
      have hchain_step : IsSymChain (3 * m + 1) ((Lpre ++ LBZ) ++ LR ++ Lpost) := by
        simpa [hLrem_eq, List.append_assoc] using hchain
      have hpre_next : pre_d ++ (B ++ Z) = [] ∨ ∃ p, pre_d ++ (B ++ Z) = p ++ [0] := by
        right
        obtain ⟨_, ⟨Zs, hZs⟩⟩ := ChainC.zeros_forms hZne hZ
        exact ⟨pre_d ++ B ++ Zs, by rw [hZs]; simp [List.append_assoc]⟩
      have hwin_next : ChainC.IsWindow ((pre_d ++ (B ++ Z)) ++ R) := by
        have : (pre_d ++ (B ++ Z)) ++ R = pre_d ++ W_d := by rw [hBZR]; simp [List.append_assoc]
        rwa [this]
      have hrun_next : ∀ A Z' B', R = A ++ Z' ++ B' → (∀ x ∈ Z', x = 0) → Z'.length ≤ s - 2 :=
        fun A Z' B' hR' hZ' => hrun (B ++ Z ++ A) Z' B' (by rw [hBZR, hR']; simp [List.append_assoc]) hZ'
      have hW_eq : W_d = (B ++ Z) ++ R := by rw [hBZR]
      -- Subcase 2a: Reset chunk (`B ≠ [2]`, OR `B = [2] ∧ Z.length ≤ s - 5`)!
      have hreset_do : 2 * (4 * (m : ℤ) - 3) + 14 ≤ b1Slack m (B ++ Z) →
          2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2 * psi st ≤ -4 * (zcnt : ℤ) + b1Slack m W_d := by
        intro hrc
        have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost .B2 [] 0 rfl hchain_step
          ⟨(Lpre ++ LBZ).map (fun P => 3 * m - P.length), by simp⟩ trivial (by simp [tailOK])
          (pre_d ++ (B ++ Z)) R hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
        have htail_bd := tail_feasible_tight hm htail
        have hpsi_bd := psi_bounds st
        rw [hW_eq, b1Slack_append]
        have hpsiB2 : psi .B2 = 7 := rfl
        linarith only [hrc, hih, htail_bd, hpsi_bd.1, hpsi_bd.2, hpsiB2]
      rcases hBshape with rfl | hbig
      · -- `B = [2]`, split on `Z.length`!
        have hZrep : Z = List.replicate Z.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hZ⟩
        by_cases hz5 : Z.length ≤ s - 5
        · exact hreset_do (b1Slack_reset_chunk hm hZ hZlen (Or.inr ⟨rfl, hz5⟩))
        by_cases hz4 : Z.length = s - 4
        · -- **`1`-cell (`[2, 0^{s-4}]`)!** Run length `ell = zcnt + 1`!
          have hLBZ_cell : LBZ.map (fun P => s - P.length) = cellDef s .z1 := by
            rw [hLBZ_map, hZrep, hz4]; rfl
          have hnext_hist : ∃ preD, (Lpre ++ LBZ).map (fun P => s - P.length) =
              preD ++ (((hist ++ List.replicate zcnt CellSpec.z0 ++ [CellSpec.z1]) ++ List.replicate 0 CellSpec.z0).map (cellDef s)).flatten := by
            obtain ⟨preD, hpreD⟩ := hhist
            refine ⟨preD, ?_⟩
            rw [List.map_append, hpreD, hLBZ_cell]
            simp only [s, List.replicate_zero, List.append_nil, List.map_append,
              List.map_singleton, List.flatten_append, List.flatten_singleton, List.append_assoc]
          have hLR_cons : ∃ Q rest, LR = Q :: rest := by
            cases LR with
            | nil => simp at hLR_pos
            | cons Q rest => exact ⟨Q, rest, rfl⟩
          obtain ⟨Q, LRrest, hLReq⟩ := hLR_cons
          -- Check `zcnt` against `forbid_zero_2m`, `forbid_1_zero_2m`, `forbid_2bb2`!
          have hz_le_2m : zcnt ≤ 2 * m := by
            cases st <;> simp [tailOK] at htail <;> omega
          have hQ_len_eq : Q.length = s - u := by
            have := congrArg List.head? hLR_map
            rw [hLReq, hReq] at this; simp at this
            have hle := hLsz Q (by simp [hLrem_eq, hLReq]); omega
          -- Actually for `zcnt = 2m` (only possible from `B2`), `Q` is `u = 2` (or in `B`), wait:
          -- `step m st (zcnt + 1)` is `some st'` whenever `zcnt ≤ 2m - 1` (and `st ≠ .AfterBB` etc.)!
          cases hstep : step m st (zcnt + 1) with
          | some st' =>
            have hok' : StateOK m st' (hist ++ List.replicate zcnt .z0 ++ [.z1]) := by
              unfold step at hstep
              dsimp only at hstep
              by_cases hc1 : zcnt + 1 = 1
              · have hz0 : zcnt = 0 := by omega
                subst hz0; simp only [↓reduceIte, Option.some.injEq] at hstep
                subst hstep; exact ⟨hist, by simp⟩
              rw [ite_eq_right hc1] at hstep
              by_cases hcb1 : zcnt + 1 = 2 * m - 1 + 1
              · rw [ite_eq_left hcb1] at hstep
                cases st <;> simp at hstep
                subst hstep
                exact StateOK.rep_z0_z1_ends_z0_z1 hm (by omega) hist
              rw [ite_eq_right hcb1] at hstep
              by_cases hgt : zcnt + 1 > 2 * m - 1 + 1
              · simp [hgt] at hstep
              rw [ite_eq_right hgt] at hstep
              by_cases hcb : zcnt + 1 = 2 * m - 1
              · have hze : zcnt = 2 * m - 2 := by omega
                rw [ite_eq_left hcb] at hstep
                cases st with
                | B2 =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  exact StateOK.rep_z0_z1_ends_z0_z1 hm (by omega) hist
                | Other =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  obtain ⟨p, hp⟩ := hok
                  exact ⟨p, by rw [hp, hze]⟩
                | AfterB =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  obtain ⟨p, hp⟩ := hok
                  exact ⟨p, by rw [hp, hze]⟩
                | After1BB =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  obtain ⟨p, hp⟩ := hok
                  exact ⟨p, by rw [hp, hze]⟩
                | AfterBB => simp at hstep
                | After1 =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  exact StateOK.rep_z0_z1_ends_z0_z1 hm (by omega) hist
                | After1B =>
                  simp only [Option.some.injEq] at hstep; subst hstep
                  obtain ⟨p, hp⟩ := hok
                  exact ⟨p, by rw [hp, hze]⟩
              · rw [ite_eq_right hcb] at hstep
                have hz1 : 1 ≤ zcnt := by omega
                cases st <;> simp at hstep <;> subst hstep <;>
                  exact StateOK.rep_z0_z1_ends_z0_z1 hm hz1 hist
            have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost st'
              (hist ++ List.replicate zcnt CellSpec.z0 ++ [CellSpec.z1]) 0 rfl hchain_step hnext_hist hok'
              (by cases st' <;> simp [tailOK])
              (pre_d ++ ([2] ++ Z)) R hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
            have hfeas := step_feasible hm (by omega) hstep
            unfold rc at hfeas
            rw [hW_eq, b1Slack_append, show [2] ++ Z = oneCellDef s by rw [hZrep, hz4]; rfl,
              b1Slack_oneCell hm]
            push_cast at hfeas ⊢
            linarith only [hih, hfeas]
          | none =>
            -- Every `step = none` case with `tailOK m zcnt st` is FORBIDDEN directly by
            -- `forbid_zero_2m`, `forbid_1_zero_2m`, or `forbid_2bb2` on the `1`-cell `LBZ` itself!
            exfalso
            have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP =>
              hLsz P (List.mem_append_left _ (List.mem_append_right _ (by rw [hLrem_eq]; exact List.mem_append_left _ hP)))
            obtain ⟨P0c, Fc, LBZrest, hLBZ_eq', hP0clen, hFclen, hFcfull, hLBZrest_nil⟩ :=
              peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz4]; simp only [List.append_nil, List.singleton_append] :
                LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 4) 0) ++ [])
            have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
            subst hLBZrest_eq
            obtain ⟨F1c, F2c, Ftailc, hFc_eq⟩ : ∃ F1c F2c Ftailc, Fc = F1c :: F2c :: Ftailc := by
              cases Fc with
              | nil => simp at hFclen; omega
              | cons a t =>
                cases t with
                | nil => simp at hFclen; omega
                | cons b r => exact ⟨a, b, r, rfl⟩
            have hF1clen : F1c.length = s := hFcfull F1c (by simp [hFc_eq])
            have hF2clen : F2c.length = s := hFcfull F2c (by simp [hFc_eq])
            have hLBZ_shape : LBZ = P0c :: F1c :: F2c :: Ftailc := by simp [hLBZ_eq', hFc_eq]
            unfold step at hstep; dsimp only at hstep
            cases st with
            | B2 =>
              simp [tailOK] at htail
              by_cases h2m : zcnt = 2 * m
              · subst h2m
                obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ :=
                  hist_split_cells hhist ⟨hist, by rfl⟩ (suf := List.replicate (2 * m) CellSpec.z0)
                have hsub : IsSymChain (3 * m + 1) (sufP ++ P0c :: (F1c :: F2c :: Ftailc ++ LR ++ Lpost)) :=
                  hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
                exact forbid_zero_2m hm hsub
                  (by simpa [cellDef, List.map_replicate] using hsufP) (by omega)
              · split_ifs at hstep <;> simp at hstep <;> omega
            | AfterBB =>
              simp [tailOK] at htail
              by_cases hz1 : zcnt = 1
              · subst hz1
                obtain ⟨p, hp⟩ := hok
                obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                  (suf := [CellSpec.z0, CellSpec.z1] ++ List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
                    List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1, CellSpec.z0])
                  ⟨p, by rw [hp]; simp [List.append_assoc]⟩
                have hsub : IsSymChain (3 * m + 1) (sufP ++ P0c :: (F1c :: F2c :: Ftailc ++ LR ++ Lpost)) :=
                  hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
                exact forbid_2bb2 hm hsub hsufP (by omega)
              · have hz0 : zcnt = 0 := by omega
                subst hz0; simp at hstep
            | Other | AfterB | After1 | After1B | After1BB =>
              simp [tailOK] at htail
              by_cases hz2m : zcnt = 2 * m - 1
              · subst hz2m
                obtain ⟨p, hp⟩ := hok.ends_z1 (by decide)
                obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                  (suf := CellSpec.z1 :: List.replicate (2 * m - 1) CellSpec.z0)
                  ⟨p, by rw [hp]; simp [List.append_assoc]⟩
                have hsub : IsSymChain (3 * m + 1) (sufP ++ P0c :: F1c :: F2c :: (Ftailc ++ LR ++ Lpost)) :=
                  hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
                exact forbid_1_zero_2m hm hsub hsufP hP0clen hF1clen hF2clen
              · split_ifs at hstep <;> simp at hstep <;> omega
        by_cases hz3 : Z.length = s - 3
        · -- **`0`-cell (`[2, 0^{s-3}]`)!** Increment `zcnt → zcnt + 1`!
          have hLBZ_cell : LBZ.map (fun P => s - P.length) = cellDef s .z0 := by
            rw [hLBZ_map, hZrep, hz3]; rfl
          have hnext_hist : ∃ preD, (Lpre ++ LBZ).map (fun P => s - P.length) =
              preD ++ ((hist ++ List.replicate (zcnt + 1) CellSpec.z0).map (cellDef s)).flatten := by
            obtain ⟨preD, hpreD⟩ := hhist
            refine ⟨preD, ?_⟩
            rw [List.map_append, hpreD, hLBZ_cell, List.replicate_succ']
            simp only [s, List.map_append, List.map_replicate, List.map_singleton,
              List.flatten_append, List.flatten_singleton, List.append_assoc]
          by_cases htok : tailOK m (zcnt + 1) st
          · have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost st hist (zcnt + 1) rfl
              hchain_step hnext_hist hok htok
              (pre_d ++ ([2] ++ Z)) R hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
            rw [hW_eq, b1Slack_append, show [2] ++ Z = zeroCellDef s by rw [hZrep, hz3]; rfl,
              b1Slack_zeroCell hm]
            push_cast at hih ⊢
            linarith only [hih]
          · -- `¬ tailOK m (zcnt + 1) st`: FORBIDDEN directly on the `0`-cell `LBZ` itself!
            exfalso
            have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP => hLsz P (by simp [hLrem_eq, hP])
            obtain ⟨P0c, Fc, LBZrest, hLBZ_eq', hP0clen, hFclen, hFcfull, hLBZrest_nil⟩ :=
              peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz3]; simp only [List.append_nil, List.singleton_append] :
                LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 3) 0) ++ [])
            have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
            subst hLBZrest_eq
            obtain ⟨F1c, F2c, Ftailc, hFc_eq⟩ : ∃ F1c F2c Ftailc, Fc = F1c :: F2c :: Ftailc := by
              cases Fc with
              | nil => simp at hFclen; omega
              | cons a t =>
                cases t with
                | nil => simp at hFclen; omega
                | cons b r => exact ⟨a, b, r, rfl⟩
            have hF1clen : F1c.length = s := hFcfull F1c (by simp [hFc_eq])
            have hF2clen : F2c.length = s := hFcfull F2c (by simp [hFc_eq])
            have hLBZ_shape : LBZ = P0c :: F1c :: F2c :: Ftailc := by simp [hLBZ_eq', hFc_eq]
            cases st with
            | B2 =>
              have h2m : zcnt = 2 * m := by simp [tailOK] at htail htok; omega
              subst h2m
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := List.replicate (2 * m) CellSpec.z0) ⟨hist, by rfl⟩
              have hsub : IsSymChain (3 * m + 1) (sufP ++ P0c :: (F1c :: F2c :: Ftailc ++ LR ++ Lpost)) :=
                hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
              exact forbid_zero_2m hm hsub
                (by simpa [cellDef, List.map_replicate] using hsufP) (by omega)
            | AfterBB =>
              have hz1 : zcnt = 1 := by simp [tailOK] at htail htok; omega
              subst hz1
              obtain ⟨p, hp⟩ := hok
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := [CellSpec.z0, CellSpec.z1] ++ List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
                  List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1, CellSpec.z0])
                ⟨p, by rw [hp]; simp [List.append_assoc]⟩
              have hsub : IsSymChain (3 * m + 1) (sufP ++ P0c :: (F1c :: F2c :: Ftailc ++ LR ++ Lpost)) :=
                hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
              exact forbid_2bb2 hm hsub hsufP (by omega)
            | Other | AfterB | After1 | After1B | After1BB =>
              have hz2m : zcnt = 2 * m - 1 := by simp [tailOK] at htail htok; omega
              subst hz2m
              obtain ⟨p, hp⟩ := hok.ends_z1 (by decide)
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := CellSpec.z1 :: List.replicate (2 * m - 1) CellSpec.z0)
                ⟨p, by rw [hp]; simp [List.append_assoc]⟩
              have hsub : IsSymChain (3 * m + 1) (sufP ++ P0c :: F1c :: F2c :: (Ftailc ++ LR ++ Lpost)) :=
                hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
              exact forbid_1_zero_2m hm hsub hsufP hP0clen hF1clen hF2clen
        · -- **`Z.length = s - 2`**: forced `u ≥ s - 2` by `after_2_zero_sm2_len_le2`!
          have hz2 : Z.length = s - 2 := by omega
          -- Peel next block `B2 ++ Z2 ++ R2` from `R = u :: t`!
          obtain ⟨B2, Z2, R2, hR2, hB2ne, hB2pos, hZ2, hR2_cases⟩ := split_pos_zero R ⟨u, t, hReq, hu_pos⟩
          have hZ2len : Z2.length ≤ s - 2 := hrun_next B2 Z2 R2 hR2 hZ2
          -- Force `u ≥ s - 2` via `after_2_zero_sm2_len_le2`!
          have hLR_cons : ∃ Q rest, LR = Q :: rest := by
            cases LR with | nil => simp at hLR_pos | cons Q rest => exact ⟨Q, rest, rfl⟩
          obtain ⟨Q, LRrest, hLReq⟩ := hLR_cons
          have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP => hLsz P (by simp [hLrem_eq, hP])
          obtain ⟨P0, F, LBZrest, hLBZ_eq', hP0len, hFlen, hFfull, hLBZrest_nil⟩ :=
            peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz2]; simp only [List.append_nil, List.singleton_append] :
              LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 2) 0) ++ [])
          have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
          subst hLBZrest_eq
          have hQlen_le : Q.length ≤ 2 :=
            after_2_zero_sm2_len_le2 (by omega)
              (hchain.infix ⟨Lpre, [], by rw [hLrem_eq, hLBZ_eq', hLReq]; simp [List.append_assoc]⟩ :
                IsSymChain (3 * m + 1) (P0 :: F ++ Q :: (LRrest ++ Lpost)))
              hP0len hFlen hFfull
          have hu_ge : s - 2 ≤ u := by
            have := congrArg List.head? hLR_map
            rw [hLReq, hReq] at this; simp at this; omega
          have hB2_hd : u ∈ B2 := by
            cases B2 with
            | nil => contradiction
            | cons b0 bs =>
              have := congrArg List.head? hR2; rw [hReq] at this; simp at this
              rw [this]; exact List.mem_cons_self
          have hB2_sum : s - 2 ≤ B2.sum := le_trans hu_ge (List.single_le_sum (fun _ _ => Nat.zero_le _) u hB2_hd)
          have hB2_len_le : B2.length ≤ B2.sum := ChainC.length_le_sum_of_pos B2 hB2pos
          rcases hR2_cases with rfl | ⟨hZ2ne, u2, t2, hR2eq, hu2_pos⟩
          · -- End of `W_d` after `[2, 0^{s-2}, B2]`!
            have hZ2nil : Z2 = [] := by
              cases Z2 with
              | nil => rfl
              | cons z0 zs =>
                exfalso
                obtain ⟨init, y, hy, hypos⟩ := hwin.last_partial
                obtain ⟨_, ⟨zs', hzs'⟩⟩ := ChainC.zeros_forms (List.cons_ne_nil z0 zs) hZ2
                have h1 : (pre_d ++ [2] ++ Z ++ B2 ++ zs') ++ [0] = init ++ [y] := by
                  have hw := hwin.last_partial
                  rw [hBZR, hR2, List.append_nil, hzs'] at hy
                  simpa [List.append_assoc] using hy
                have := ChainC.last_eq_of_concat_eq h1; omega
            subst hZ2nil
            have ht_feas := tail_feasible_tight hm htail
            rw [hW_eq, hR2, List.append_nil, List.append_nil]
            have hpsi_bd := psi_bounds st
            have htot_big : 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) + 2 * (4 * (m : ℤ) - 3) ≤
                b1Slack m ([2] ++ Z ++ B2) := by
              have hZeq : [2] ++ Z = 2 :: List.replicate (3 * m - 2) 0 := by
                rw [hZrep, hz2]; rfl
              rw [b1Slack_append, hZeq]
              have hsZ : 3 * (m : ℤ) - 2 ≤ (B2.sum : ℤ) := by
                have hnat : ((3 * m - 2 : ℕ) : ℤ) ≤ (B2.sum : ℤ) := Nat.cast_le.mpr hB2_sum
                rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat
                exact hnat
              have hlZ : (B2.length : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2_len_le
              have hhead_sl : b1Slack m (2 :: List.replicate (3 * m - 2) 0) =
                  2 * ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) - 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 1) := by
                unfold b1Slack
                simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
                  List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
                push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]; ring
              rw [hhead_sl]
              have hB2_sl : b1Slack m B2 =
                  ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (B2.sum : ℤ) -
                    2 * (4 * (m : ℤ) - 3) * (B2.length : ℤ) := rfl
              rw [hB2_sl]
              have hc : (0 : ℤ) ≤ (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2 := by nlinarith only [hmZ]
              have hq_nn : (0 : ℤ) ≤ 4 * (m : ℤ) - 3 := by linarith only [hmZ]
              nlinarith only [hmZ, hsZ, hlZ, hc, hq_nn]
            linarith only [htot_big, ht_feas, hpsi_bd.1, hpsi_bd.2]
          · -- Reset after `[2, 0^{s-2}, B2, Z2]`!
            obtain ⟨LB2Z2, LR2, hLR_eq', hLB2Z2_map, hLR2_map⟩ :=
              List.map_eq_append_iff.mp (by rwa [hR2] at hLR_map : LR.map (fun P => s - P.length) = (B2 ++ Z2) ++ R2)
            have hLR2_lt : LR2.length < n := by
              have : 0 < LB2Z2.length := by
                have := congrArg List.length hLB2Z2_map
                have : 0 < B2.length := List.length_pos_iff.mpr hB2ne
                simp at *; omega
              have : LR.length = LB2Z2.length + LR2.length := by rw [hLR_eq', List.length_append]
              omega
            have hpre_r2 : pre_d ++ ([2] ++ Z ++ (B2 ++ Z2)) = [] ∨
                ∃ p, pre_d ++ ([2] ++ Z ++ (B2 ++ Z2)) = p ++ [0] := by
              right; obtain ⟨_, ⟨Zs, hZs⟩⟩ := ChainC.zeros_forms hZ2ne hZ2
              exact ⟨pre_d ++ [2] ++ Z ++ B2 ++ Zs, by rw [hZs]; simp [List.append_assoc]⟩
            have hih := ih LR2.length hLR2_lt (Lpre ++ LBZ ++ LB2Z2) LR2 Lpost .B2 [] 0 rfl
              (by simpa [hLrem_eq, hLR_eq', List.append_assoc] using hchain)
              ⟨(Lpre ++ LBZ ++ LB2Z2).map (fun P => 3 * m - P.length), by simp⟩ trivial
              (by simp [tailOK]) (pre_d ++ ([2] ++ Z ++ (B2 ++ Z2))) R2 hLR2_map.symm
              (by simpa [hBZR, hR2, List.append_assoc] using hwin) hpre_r2
              ⟨u2, t2, hR2eq, hu2_pos⟩
              (fun A Z' B' h1 h2 => hrun_next (B2 ++ Z2 ++ A) Z' B' (by rw [hR2, h1]; simp [List.append_assoc]) h2)
            have hpair_rc : 2 * (4 * (m : ℤ) - 3) + 14 ≤ b1Slack m ([2] ++ Z ++ (B2 ++ Z2)) := by
              have hZeq : [2] ++ Z = 2 :: List.replicate (3 * m - 2) 0 := by
                rw [hZrep, hz2]; rfl
              rw [b1Slack_append, b1Slack_append, b1Slack_append, b1Slack_zeros Z2 hZ2]
              have hhead_eq : b1Slack m [2] + b1Slack m Z = b1Slack m (2 :: List.replicate (3 * m - 2) 0) := by
                rw [← b1Slack_append, hZeq]
              have hhead_sl : b1Slack m (2 :: List.replicate (3 * m - 2) 0) =
                  2 * ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) - 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 1) := by
                unfold b1Slack
                simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
                  List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
                push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]; ring
              have hB2_sl : b1Slack m B2 =
                  ((4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 2) - 2) * (B2.sum : ℤ) -
                    2 * (4 * (m : ℤ) - 3) * (B2.length : ℤ) := rfl
              rw [hhead_eq, hhead_sl, hB2_sl]
              have hsZ : 3 * (m : ℤ) - 2 ≤ (B2.sum : ℤ) := by
                have hnat : ((3 * m - 2 : ℕ) : ℤ) ≤ (B2.sum : ℤ) := Nat.cast_le.mpr hB2_sum
                rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat
                exact hnat
              have hlZ : (B2.length : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2_len_le
              have hz2Z : (Z2.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
                have : ((Z2.length : ℕ) : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := by exact_mod_cast hZ2len
                push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)] at this; exact this
              have hc : (0 : ℤ) ≤ (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 2 := by nlinarith only [hmZ]
              have hq_nn : (0 : ℤ) ≤ 4 * (m : ℤ) - 3 := by linarith only [hmZ]
              nlinarith only [hmZ, hsZ, hlZ, hz2Z, hc, hq_nn]
            have ht_feas := tail_feasible_tight hm htail
            have hpsi_bd := psi_bounds st
            rw [hW_eq, hR2, show [2] ++ Z ++ (B2 ++ Z2 ++ R2) = ([2] ++ Z ++ (B2 ++ Z2)) ++ R2 by simp [List.append_assoc],
              b1Slack_append]
            have hpsiB2 : psi .B2 = 7 := rfl
            linarith only [hpair_rc, hih, ht_feas, hpsi_bd.1, hpsi_bd.2, hpsiB2]
      · -- `3 ≤ B.sum ∧ B.length < B.sum`: unconditional reset!
        exact hreset_do (b1Slack_reset_chunk hm hZ hZlen (Or.inl hbig))

/-! ## 4. Unconditional Milestone 1A Headlines (ALL `m ≥ 4`, `n = 3m + 1`) -/

/-- Discharges `SandwichedHStatement (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3)`
unconditionally for ALL `m ≥ 4` (zero external hypotheses!). -/
theorem sandwichedH_branch1_bn_fix {m : ℕ} (hm : 4 ≤ m) :
    SandwichedHStatement (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3) := by
  apply sandwichedHStatement_of_bounded (by omega : 5 ≤ 3 * m + 1)
  intro p hp chain R W R' hM _ hRlen _ hR'len hR hR' hwin
  obtain ⟨L, hsym, hdef⟩ := exists_symChain_of_chain (by omega : 4 ≤ 3 * m + 1) hp chain
  have hL_map : L.map (fun P => 3 * m - P.length) = (R ++ W) ++ R' := by
    have : (fun P : List (List ℕ) => 3 * m + 1 - 1 - P.length) = (fun P => 3 * m - P.length) := by
      funext P; simp
    rw [this] at hdef
    rw [hdef, hM, List.append_assoc]
  obtain ⟨LRW, Lpost, hL_eq1, hLRW_map, _⟩ := List.map_eq_append_iff.mp hL_map
  obtain ⟨Lpre, Lrem, hLRW_eq, _, hLrem_map⟩ := List.map_eq_append_iff.mp hLRW_map
  have hsym' : IsSymChain (3 * m + 1) (Lpre ++ Lrem ++ Lpost) := by
    rw [← hLRW_eq, ← hL_eq1]; exact hsym
  have hrun : ∀ A Z B, W = A ++ Z ++ B → (∀ u ∈ Z, u = 0) → Z.length ≤ 3 * m - 2 := by
    intro A Z B hW hZ
    cases Z with
    | nil => simp
    | cons z0 zs =>
      obtain ⟨B0, B1, hB, hB0, hB1⟩ := ChainC.split_front (fun x => x = 0) B
      have hZB0 : ∀ u ∈ (z0 :: zs) ++ B0, u = 0 := fun u hu => by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hZ u h1
        · exact hB0 u h2
      rcases hB1 with rfl | ⟨x, B1', rfl, hx⟩
      · have hZ_ne : (z0 :: zs) ++ B0 ≠ [] := by simp
        obtain ⟨init, y, hy, _⟩ := hwin.last_partial
        obtain ⟨_, ⟨ys, hys⟩⟩ := ChainC.zeros_forms hZ_ne hZB0
        have h1 : (A ++ ys) ++ [0] = init ++ [y] := by
          have h2 : W = (A ++ ys) ++ [0] := by
            rw [hW, hB, List.append_nil]; rw [show A ++ (z0 :: zs) ++ B0 = A ++ ((z0 :: zs) ++ B0) by simp [List.append_assoc], hys]
            simp [List.append_assoc]
          exact h2.symm.trans hy
        have := ChainC.last_eq_of_concat_eq h1
        omega
      · have hle := chain_run_right_le (by omega : 5 ≤ 3 * m + 1) hp chain
          (R ++ A) ((z0 :: zs) ++ B0) x (B1' ++ R')
          (by rw [hM, hW, hB]; simp [List.append_assoc]) hZB0 (Nat.pos_of_ne_zero hx)
        simp only [List.length_append] at hle
        omega
  have hsl := branch1_walk_slack hm Lrem.length Lpre Lrem Lpost .B2 [] 0 rfl hsym'
    ⟨Lpre.map (fun P => 3 * m - P.length), by simp⟩ trivial (by simp [tailOK])
    [] W hLrem_map.symm (by simpa using hwin) (Or.inl rfl) hwin.first_partial hrun
  have hW_slack : 2 * (4 * (m : ℤ) - 3) * (3 * (m : ℤ) - 4) - 16 ≤ b1Slack m W := by
    have hpsiB2 : psi .B2 = 7 := rfl
    linarith only [hsl, hpsiB2]
  exact sandwichedBound_of_window_slack hm hR hR' hRlen hR'len hW_slack

/-- **Unconditional `boundC` lower bound** for ALL `m ≥ 4` (`n = 3m + 1`). -/
theorem unconditional_branch1_boundC {m : ℕ} (hm : 4 ≤ m)
    (w : Almanac.Word (3 * m + 1)) (hw : Almanac.IsSuperpermutation (3 * m + 1) w) :
    boundC (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3) ≤ w.length :=
  almanac_length_ge_boundC_sandwiched (by omega)
    (conditionsC_branch1_bn_fix hm) (sandwichedH_branch1_bn_fix hm) w hw

/-- **Milestone 1A (`unconditional_branch1_c6_13`)**: 100% unconditional
`Almanac.IsSuperpermutation (3 * m + 1)` lower bound with `c_6 = 13 > 10` for ALL `m ≥ 4`! -/
theorem unconditional_branch1_c6_13 :
    ∀ m : ℕ, 4 ≤ m → ∀ w : Almanac.Word (3 * m + 1),
      Almanac.IsSuperpermutation (3 * m + 1) w →
      expr_branch1_c6_13_bn_fix.eval (3 * m + 1) ≤ (w.length : ℚ) := by
  intro m hm w hw
  have h1 := expr_branch1_bn_fix_le_boundC hm
  have h2 : (boundC (3 * m + 1) 2 (2 * (4 * m - 3) + 16) (4 * m - 3) : ℚ) ≤ (w.length : ℚ) := by
    exact_mod_cast unconditional_branch1_boundC hm w hw
  linarith

/-- **Strict universal dominance over Halfar `#9`**: for ALL `m ≥ 4` (`n = 3m + 1 ≥ 13`),
our unconditionally proved lower bound `expr_branch1_c6_13_bn_fix` strictly beats
`HalfarKernel.expr_halfar_B`! -/
theorem unconditional_branch1_strictly_beats_halfar {m : ℕ} (hm : 4 ≤ m) :
    expr_halfar_B.eval (3 * m + 1) < expr_branch1_c6_13_bn_fix.eval (3 * m + 1) ∧
    (∀ w : Almanac.Word (3 * m + 1), Almanac.IsSuperpermutation (3 * m + 1) w →
      expr_branch1_c6_13_bn_fix.eval (3 * m + 1) ≤ (w.length : ℚ)) :=
  ⟨branch1_bn_fix_gt_halfar_all (by omega), unconditional_branch1_c6_13 m hm⟩

end Superperm.Asymptotic.UnconditionalMod1Beyond65