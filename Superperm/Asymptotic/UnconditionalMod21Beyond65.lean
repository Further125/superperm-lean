import Superperm.Asymptotic.Mod21Forbid
import Superperm.Asymptotic.Mod21SeamPotential
import Superperm.Asymptotic.Mod1ClosedForms
import Superperm.Asymptotic.UnconditionalMod1Beyond65

/-!
# Unconditional `Almanac.IsSuperpermutation (21 * q + 13)` Bound Strictly Beating Bucciotti `#65`

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

## Milestone 1B (`ParametricMod21 r = 4`, `n = 21 * q + 13`, ALL `q ≥ 1`)
- `m := thm1M q = 7 * q + 4`, `r0 := (9 * q + 5) * (12 * q + 7)`, `k1 := 3 * q + 1`,
  `d := thm1DR8 q = 108 * q^2 + 126 * q + 35 = r0 + k1 - 1`,
  `cn := 2 * d`, `qp := (4 * m - 3) * d - 1`, `bn := 2 * qp + 2 * (7 * d + 1)`.
- Discharges `SandwichedHStatement (21 * q + 13) (2 * d) (2 * qp + 2 * (7 * d + 1)) qp`
  unconditionally for ALL `q ≥ 1`!
- Proves the **100% unconditional** headline theorems:
  - `unconditional_mod21_r4_boundC`
  - `unconditional_mod21_r4_thm4LB`: `thm4LB (21 * q + 13) d ≤ (w.length : ℤ)`
  - `unconditional_mod21_r4_strictly_beats_bucciotti65`: strictly beats Bucciotti `#65`
    (`d_B = 2 * R0 - 2`), Jung `#55`, Pantone `#34`, and Halfar `#9` for ALL `q ≥ 1`!
-/

namespace Superperm.Asymptotic.UnconditionalMod21Beyond65

open SuperpermLowerBounds Hunter
open Superperm.Asymptotic.SandwichedCapacity Superperm.Asymptotic.ModelChainMacro
open Superperm.Asymptotic.ModelChainExtract Superperm.Asymptotic.Mod1ClosedForms
open Superperm.Asymptotic.UnconditionalMod1Beyond65
open Superperm.Asymptotic.Mod21Forbid Superperm.Asymptotic.Mod21SeamPotential
open Superperm.Parametric (thm1M thm1R0 thm1DR8 thm4LB)

/-! ## 1. Slack Accounting on `n = 3m + 1`, `cn = 2d`, `qp = (4m - 3) * d - 1` -/

/-- Exact signed slack `(qp * (3m - 2) - 2d) * sum - 2 * qp * length`. -/
def m21Slack (m d : ℕ) (D : List ℕ) : ℤ :=
  ((((4 * m - 3) * d - 1 : ℕ) : ℤ) * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (D.sum : ℤ) -
    2 * (((4 * m - 3) * d - 1 : ℕ) : ℤ) * (D.length : ℤ)

private theorem qp_cast {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) :
    (((4 * m - 3) * d - 1 : ℕ) : ℤ) = (4 * (m : ℤ) - 3) * (d : ℤ) - 1 := by
  have h1 : 1 ≤ (4 * m - 3) * d := Nat.mul_pos (by omega) hd
  rw [Nat.cast_sub h1]; push_cast [Nat.cast_sub (by omega : 3 ≤ 4 * m)]; rfl

theorem m21Slack_append (m d : ℕ) (A B : List ℕ) :
    m21Slack m d (A ++ B) = m21Slack m d A + m21Slack m d B := by
  unfold m21Slack
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  ring

theorem m21Slack_zeroCell {m d : ℕ} (hm : 4 ≤ m) (_hd : 1 ≤ d) :
    m21Slack m d (zeroCellDef (3 * m)) = -4 * (d : ℤ) := by
  unfold m21Slack zeroCellDef
  simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
    List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  push_cast [Nat.cast_sub (by omega : 3 ≤ 3 * m)]
  ring

theorem m21Slack_oneCell {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) :
    m21Slack m d (oneCellDef (3 * m)) = 2 * rc m d 1 := by
  unfold m21Slack oneCellDef rc
  rw [qp_cast hm hd]
  simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
    List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  push_cast [Nat.cast_sub (by omega : 4 ≤ 3 * m)]
  ring

theorem m21Slack_two {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) :
    m21Slack m d [2] =
      2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 4) + 2 * rc m d 1 := by
  unfold m21Slack rc
  rw [qp_cast hm hd]
  simp only [List.sum_singleton, List.length_singleton, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem m21Slack_zeros {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) (Z : List ℕ) (hZ : ∀ u ∈ Z, u = 0) :
    m21Slack m d Z = -2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (Z.length : ℤ) := by
  unfold m21Slack
  rw [ChainC.sum_eq_zero_of_zeros Z hZ, qp_cast hm hd]
  push_cast; ring

theorem m21Slack_reset_chunk {m d : ℕ} (hm : 4 ≤ m) (hd : 5 ≤ d) {B Z : List ℕ}
    (hZ : ∀ u ∈ Z, u = 0) (hZlen : Z.length ≤ 3 * m - 2)
    (hbig : (3 ≤ B.sum ∧ B.length < B.sum) ∨ (B = [2] ∧ Z.length ≤ 3 * m - 5)) :
    2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) + 2 * (7 * (d : ℤ) + 1) ≤ m21Slack m d (B ++ Z) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hqp : (((4 * m - 3) * d - 1 : ℕ) : ℤ) = (4 * (m : ℤ) - 3) * (d : ℤ) - 1 :=
    qp_cast hm (by omega)
  have hZlenZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have hnat : (Z.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hZlen
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  set Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
  have hQ_lb : 13 * (d : ℤ) - 1 ≤ Q := by nlinarith only [hmZ, hdZ]
  have hQ_pos : 0 < Q := by linarith only [hQ_lb, hdZ]
  rw [m21Slack_append, m21Slack_zeros hm (by omega) Z hZ]
  rcases hbig with ⟨hs3, hlt⟩ | ⟨rfl, hz5⟩
  · have hsZ : (3 : ℤ) ≤ (B.sum : ℤ) := Nat.cast_le.mpr hs3
    have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
    have hB_sl : m21Slack m d B = (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B.sum : ℤ) -
        2 * Q * (B.length : ℤ) := by unfold m21Slack; rw [hqp]
    rw [hB_sl]
    have hc1 : 0 ≤ Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ) := by nlinarith only [hmZ, hdZ, hQ_lb]
    have h1 : 2 * Q * (B.length : ℤ) ≤ 2 * Q * ((B.sum : ℤ) - 1) := by nlinarith only [hlZ, hQ_pos]
    have h2 : 2 * Q * (Z.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 2) := by nlinarith only [hZlenZ, hQ_pos]
    nlinarith only [hmZ, hdZ, hQ_lb, h1, h2, hsZ, hc1]
  · rw [m21Slack_two hm (by omega)]
    have hzZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 5 := by
      have hnat : (Z.length : ℤ) ≤ ((3 * m - 5 : ℕ) : ℤ) := Nat.cast_le.mpr hz5
      rw [Nat.cast_sub (by omega : 5 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
    unfold rc
    change 2 * Q + 2 * (7 * (d : ℤ) + 1) ≤
      2 * Q * (3 * (m : ℤ) - 4) + 2 * (Q - 2 * (d : ℤ) * 1) + -2 * Q * (Z.length : ℤ)
    have h2 : 2 * Q * (Z.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 5) := by nlinarith only [hzZ, hQ_pos]
    nlinarith only [hmZ, hdZ, hQ_lb, h2]

theorem m21Slack_end_block {m d : ℕ} (hm : 4 ≤ m) (hd : 5 ≤ d) {B : List ℕ}
    (hlen_lt : B.length < B.sum) (hsum : 2 ≤ B.sum) :
    2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 4) + 2 * rc m d 1 ≤ m21Slack m d B := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hqp := qp_cast hm (by omega : 1 ≤ d)
  set Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
  have hQ_lb : 13 * (d : ℤ) - 1 ≤ Q := by nlinarith only [hmZ, hdZ]
  have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
  have hsZ : (2 : ℤ) ≤ (B.sum : ℤ) := Nat.cast_le.mpr hsum
  have h1 : 2 * Q * (B.length : ℤ) ≤ 2 * Q * ((B.sum : ℤ) - 1) := by nlinarith only [hlZ, hQ_lb, hdZ]
  have hc : 0 ≤ Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ) := by nlinarith only [hmZ, hdZ, hQ_lb]
  have h2 : 0 ≤ (Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ)) * ((B.sum : ℤ) - 2) :=
    mul_nonneg hc (by linarith only [hsZ])
  unfold m21Slack rc; rw [hqp]
  change 2 * Q * (3 * (m : ℤ) - 4) + 2 * (Q - 2 * (d : ℤ) * 1) ≤
    (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B.sum : ℤ) - 2 * Q * (B.length : ℤ)
  nlinarith only [hmZ, hdZ, hQ_lb, h1, h2, hsZ, hc]

theorem sandwichedBound_of_m21_slack {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) {R W R' : List ℕ}
    (hR : ∀ u ∈ R, u = 0) (hR' : ∀ u ∈ R', u = 0)
    (hRlen : R.length ≤ 3 * m - 2) (hR'len : R'.length ≤ 3 * m - 2)
    (hW : 2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 4) - 2 * (7 * (d : ℤ) + 1) ≤
      m21Slack m d W) :
    SandwichedBound (3 * m + 1) (2 * d)
      (2 * ((4 * m - 3) * d - 1) + 2 * (7 * d + 1))
      ((4 * m - 3) * d - 1) (R ++ W ++ R') := by
  rw [sandwichedBound_iff_int (by omega)]
  have hqp := qp_cast hm hd
  set Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
  have hQ_nn : 0 ≤ Q := by
    have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith only [hmZ, hdZ]
  have hsl : m21Slack m d (R ++ W ++ R') = m21Slack m d R + m21Slack m d W + m21Slack m d R' := by
    rw [m21Slack_append, m21Slack_append]
  rw [m21Slack_zeros hm hd R hR, m21Slack_zeros hm hd R' hR'] at hsl
  have hRlenZ : (R.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have hnat : (R.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hRlen
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  have hR'lenZ : (R'.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have hnat : (R'.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hR'len
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  have h1 : 2 * Q * (R.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 2) := by nlinarith only [hRlenZ, hQ_nn]
  have h2 : 2 * Q * (R'.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 2) := by nlinarith only [hR'lenZ, hQ_nn]
  push_cast [hqp] at hsl hW ⊢
  have hsum_cast : (List.map (Nat.cast (R := ℤ)) (R ++ W ++ R')).sum = ((R ++ W ++ R').sum : ℤ) := by
    have : ∀ l : List ℕ, (l.map (Nat.cast (R := ℤ))).sum = (l.sum : ℤ) := fun l => by
      induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
    exact this _
  have hQdef : (4 * (m : ℤ) - 3) * (d : ℤ) - 1 = Q := rfl
  rw [hsum_cast, show 3 * (m : ℤ) + 1 - 3 = 3 * (m : ℤ) - 2 by ring,
    show 3 * (m : ℤ) + 1 - 2 = 3 * (m : ℤ) - 1 by ring]
  unfold m21Slack at hsl hW
  rw [hqp] at hsl hW
  change (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * ((R ++ W ++ R').sum : ℤ) - 2 * Q * ((R ++ W ++ R').length : ℤ) =
    -2 * Q * (R.length : ℤ) + ((Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (W.sum : ℤ) - 2 * Q * (W.length : ℤ)) +
      -2 * Q * (R'.length : ℤ) at hsl
  change 2 * Q * (3 * (m : ℤ) - 4) - 2 * (7 * (d : ℤ) + 1) ≤
    (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (W.sum : ℤ) - 2 * Q * (W.length : ℤ) at hW
  nlinarith only [hsl, hW, h1, h2]

/-! ## 2. Exact `SeamStateOK` History Invariant & Shift Identities -/

/-- Exact list-shift identities matching `forbid_pure_b_r0` and `forbid_pure_bm1_r0`. -/
theorem rep_BA_append_z0 (m r : ℕ) :
    (List.replicate r (runB m ++ runA m)).flatten ++ List.replicate (2 * m - 2) .z0 =
      List.replicate (2 * m - 2) .z0 ++ (List.replicate r (pairAB_r m)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]
    rw [List.replicate_succ, List.flatten_cons]
    unfold runB runA pairAB_r
    simp [List.append_assoc]

theorem rep_AB_append_z0 (m r : ℕ) :
    (List.replicate r (runA m ++ runB m)).flatten ++ List.replicate (2 * m - 3) .z0 =
      List.replicate (2 * m - 3) .z0 ++ (List.replicate r (pairBA_r m)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]
    rw [List.replicate_succ, List.flatten_cons]
    unfold runA runB pairBA_r
    simp [List.append_assoc]

/-- Exact history suffix invariant for `SeamState` (`m = 7q + 4`, `r0 = (9q+5)*(12q+7)`, `k1 = 3q + 1`). -/
def SeamStateOK (m k1 : ℕ) : SeamState → List CellSpec → Prop
  | .B2, _ => True
  | .Base, hist => ∃ p, hist = p ++ [.z0, .z1]
  | .AfterBB, hist =>
      ∃ p, hist = p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++
        List.replicate (2 * m - 2) .z0 ++ [.z1]
  | .Pure len true, hist =>
      if len % 2 = 0 then
        ∃ p, hist = p ++ (List.replicate (len / 2) (runB m ++ runA m)).flatten
      else
        ∃ p, hist = p ++ runA m ++ (List.replicate (len / 2) (runB m ++ runA m)).flatten
  | .Pure len false, hist =>
      if len % 2 = 0 then
        ∃ p, hist = p ++ (List.replicate (len / 2) (runA m ++ runB m)).flatten
      else if len = 1 then
        ∃ p, hist = p ++ [.z0, .z1] ++ runB m
      else
        ∃ p, hist = p ++ runB m ++ (List.replicate (len / 2) (runA m ++ runB m)).flatten
  | .Seam kind l2, hist =>
      let needL1 :=
        match kind with
        | .short => 0
        | .mid => k1
        | .long => k1 + 1
      if l2 % 2 = 1 then
        ∃ p, hist = p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
          (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m
      else
        ∃ p, hist = p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
          (List.replicate (l2 / 2) (runA m ++ runB m)).flatten

private theorem runB_ends_z0_z1 {m : ℕ} (hm : 4 ≤ m) :
    ∃ r, runB m = r ++ [.z0, .z1] := by
  refine ⟨List.replicate (2 * m - 3) .z0, ?_⟩
  unfold runB
  rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]

private theorem runA_ends_z0_z1 {m : ℕ} (hm : 4 ≤ m) :
    ∃ r, runA m = r ++ [.z0, .z1] := by
  refine ⟨List.replicate (2 * m - 4) .z0, ?_⟩
  unfold runA
  rw [show 2 * m - 3 = (2 * m - 4) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]

private theorem rep_BA_ends_z0_z1 {m k : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) :
    ∃ r, (List.replicate k (runB m ++ runA m)).flatten = r ++ [.z0, .z1] := by
  obtain ⟨ra, hra⟩ := runA_ends_z0_z1 hm
  refine ⟨(List.replicate (k - 1) (runB m ++ runA m)).flatten ++ runB m ++ ra, ?_⟩
  rw [show k = (k - 1) + 1 by omega, List.replicate_succ', List.flatten_append,
    List.flatten_singleton, hra]; simp [List.append_assoc]

private theorem rep_AB_ends_z0_z1 {m k : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) :
    ∃ r, (List.replicate k (runA m ++ runB m)).flatten = r ++ [.z0, .z1] := by
  obtain ⟨rb, hrb⟩ := runB_ends_z0_z1 hm
  refine ⟨(List.replicate (k - 1) (runA m ++ runB m)).flatten ++ runA m ++ rb, ?_⟩
  rw [show k = (k - 1) + 1 by omega, List.replicate_succ', List.flatten_append,
    List.flatten_singleton, hrb]; simp [List.append_assoc]

private theorem rep_z0_z1_ends_z0_z1 {z : ℕ} (hz : 1 ≤ z) (hist : List CellSpec) :
    ∃ p, hist ++ List.replicate z .z0 ++ [.z1] = p ++ [.z0, .z1] := by
  refine ⟨hist ++ List.replicate (z - 1) .z0, ?_⟩
  rw [show z = (z - 1) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]

theorem SeamStateOK.ends_z0_z1 {m r0 k1 : ℕ} {st : SeamState} {hist : List CellSpec}
    (hm : 4 ≤ m) (hne : st ≠ .B2) (hv : ValidState r0 k1 st)
    (hok : SeamStateOK m k1 st hist) :
    ∃ p, hist = p ++ [.z0, .z1] := by
  cases st with
  | B2 => contradiction
  | Base => exact hok
  | AfterBB =>
    obtain ⟨p, hp⟩ := hok
    exact ⟨p ++ [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++
      List.replicate (2 * m - 3) .z0, by
      rw [hp, show 2 * m - 2 = (2 * m - 3) + 1 by omega, List.replicate_succ']; simp [List.append_assoc]⟩
  | Pure len lastA =>
    cases lastA with
    | true =>
      dsimp only [ValidState, SeamStateOK] at hv hok
      by_cases he : len % 2 = 0
      · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
        obtain ⟨r, hr⟩ := rep_BA_ends_z0_z1 hm (by omega : 1 ≤ len / 2)
        exact ⟨p ++ r, by rw [hp, hr]; simp only [List.append_assoc]⟩
      · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
        by_cases hk : 1 ≤ len / 2
        · obtain ⟨r, hr⟩ := rep_BA_ends_z0_z1 hm hk
          exact ⟨p ++ runA m ++ r, by rw [hp, hr]; simp only [List.append_assoc]⟩
        · obtain ⟨ra, hra⟩ := runA_ends_z0_z1 hm
          exact ⟨p ++ ra, by rw [hp, show len / 2 = 0 by omega, List.replicate_zero, List.flatten_nil, List.append_nil, hra]; simp only [List.append_assoc]⟩
    | false =>
      dsimp only [ValidState, SeamStateOK] at hv hok
      by_cases he : len % 2 = 0
      · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
        obtain ⟨r, hr⟩ := rep_AB_ends_z0_z1 hm (by omega : 1 ≤ len / 2)
        exact ⟨p ++ r, by rw [hp, hr]; simp only [List.append_assoc]⟩
      · simp only [he, ite_false] at hok
        by_cases h1 : len = 1
        · simp only [h1, ite_true] at hok; obtain ⟨p, hp⟩ := hok
          obtain ⟨rb, hrb⟩ := runB_ends_z0_z1 hm
          exact ⟨p ++ [.z0, .z1] ++ rb, by rw [hp, hrb]; simp only [List.append_assoc]⟩
        · simp only [h1, ite_false] at hok; obtain ⟨p, hp⟩ := hok
          obtain ⟨r, hr⟩ := rep_AB_ends_z0_z1 hm (by omega : 1 ≤ len / 2)
          exact ⟨p ++ runB m ++ r, by rw [hp, hr]; simp only [List.append_assoc]⟩
  | Seam kind l2 =>
    have hl1 : 1 ≤ l2 := by cases kind <;> dsimp only [ValidState] at hv <;> omega
    dsimp only [SeamStateOK] at hok
    let needL1 := match kind with | .short => 0 | .mid => k1 | .long => k1 + 1
    by_cases ho : l2 % 2 = 1
    · simp only [ho, ite_true] at hok; obtain ⟨p, hp⟩ := hok
      have hhp : hist = p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
          (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m := hp
      obtain ⟨ra, hra⟩ := runA_ends_z0_z1 hm
      refine ⟨p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
        (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ ra, ?_⟩
      rw [hhp]; conv_lhs => arg 2; rw [hra]
      simp only [List.append_assoc]
    · simp only [ho, ite_false] at hok; obtain ⟨p, hp⟩ := hok
      have hhp : hist = p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
          (List.replicate (l2 / 2) (runA m ++ runB m)).flatten := hp
      obtain ⟨r, hr⟩ := rep_AB_ends_z0_z1 hm (by omega : 1 ≤ l2 / 2)
      refine ⟨p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++ r, ?_⟩
      rw [hhp, hr]; simp only [List.append_assoc]

theorem SeamStateOK.ends_z1 {m r0 k1 : ℕ} {st : SeamState} {hist : List CellSpec}
    (hm : 4 ≤ m) (hne : st ≠ .B2) (hv : ValidState r0 k1 st)
    (hok : SeamStateOK m k1 st hist) :
    ∃ p, hist = p ++ [.z1] := by
  obtain ⟨p, hp⟩ := hok.ends_z0_z1 hm hne hv
  exact ⟨p ++ [.z0], by rw [hp]; simp [List.append_assoc]⟩

private theorem rep_split_suffix {α : Type*} (xs : List α) {n k : ℕ} (hle : k ≤ n) :
    (List.replicate n xs).flatten =
      (List.replicate (n - k) xs).flatten ++ (List.replicate k xs).flatten := by
  rw [← List.flatten_append, ← List.replicate_add, show n - k + k = n by omega]

private theorem rep_AB_append_A (m j : ℕ) :
    (List.replicate j (runA m ++ runB m)).flatten ++ runA m =
      runA m ++ (List.replicate j (runB m ++ runA m)).flatten := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc] at ih ⊢; rw [ih]

private theorem rep_BA_append_B (m j : ℕ) :
    (List.replicate j (runB m ++ runA m)).flatten ++ runB m =
      runB m ++ (List.replicate j (runA m ++ runB m)).flatten := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons,
      List.append_assoc, List.append_assoc, ih]
    simp only [List.append_assoc]

private theorem rep_AB_ends_z0_z1_B {m k : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) :
    ∃ r, (List.replicate k (runA m ++ runB m)).flatten = r ++ [.z0, .z1] ++ runB m := by
  obtain ⟨ra, hra⟩ := runA_ends_z0_z1 hm
  refine ⟨(List.replicate (k - 1) (runA m ++ runB m)).flatten ++ ra, ?_⟩
  rw [show k = (k - 1) + 1 by omega, List.replicate_succ', List.flatten_append, List.flatten_singleton, hra]
  simp only [show k - 1 + 1 - 1 = k - 1 by omega, List.append_assoc]

theorem SeamStateOK.step_ok {m r0 k1 zcnt : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st st' : SeamState} {hist : List CellSpec}
    (hv : ValidState r0 k1 st) (hok : SeamStateOK m k1 st hist)
    (hs : step m r0 k1 st (zcnt + 1) = some st') :
    SeamStateOK m k1 st' (hist ++ List.replicate zcnt .z0 ++ [.z1]) := by
  have hrunB : hist ++ List.replicate (2 * m - 2) .z0 ++ [.z1] = hist ++ runB m := by
    unfold runB; simp [List.append_assoc]
  have hrunA : hist ++ List.replicate (2 * m - 3) .z0 ++ [.z1] = hist ++ runA m := by
    unfold runA; simp [List.append_assoc]
  have hcls_ok : ∀ (len : ℕ) (p : List CellSpec),
      hist = p ++ (List.replicate (len / 2) (runB m ++ runA m)).flatten →
      SeamStateOK m k1 (.Seam (classify k1 len) 1) (hist ++ runA m) := by
    intro len p hp
    unfold classify SeamStateOK
    by_cases hlt : len < 2 * k1
    · rw [ite_eq_left hlt]; exact ⟨hist, by simp⟩
    · rw [ite_eq_right hlt]
      by_cases hmid : len ≤ 2 * k1 + 1
      · rw [ite_eq_left hmid]; dsimp only
        have hk_eq : len / 2 = k1 := by omega
        rw [hk_eq] at hp
        exact ⟨p, by rw [hp]; simp [List.append_assoc]⟩
      · rw [ite_eq_right hmid]; dsimp only
        have hk_le : k1 + 1 ≤ len / 2 := by omega
        refine ⟨p ++ (List.replicate (len / 2 - (k1 + 1)) (runB m ++ runA m)).flatten, ?_⟩
        rw [hp, rep_split_suffix (runB m ++ runA m) hk_le]; simp [List.append_assoc]
  unfold step at hs
  by_cases h0 : zcnt + 1 = 0 ∨ zcnt + 1 > 2 * m; · rw [ite_eq_left h0] at hs; simp at hs
  rw [ite_eq_right h0] at hs
  by_cases h1 : zcnt + 1 = 1; · rw [ite_eq_left h1] at hs; cases hs; trivial
  rw [ite_eq_right h1] at hs
  have hz1 : 1 ≤ zcnt := by omega
  cases st with
  | AfterBB => simp at hs
  | B2 =>
    dsimp only at hs
    by_cases hb1 : zcnt + 1 = 2 * m
    · rw [ite_eq_left hb1] at hs; cases hs; exact rep_z0_z1_ends_z0_z1 hz1 hist
    rw [ite_eq_right hb1] at hs
    by_cases hlt : zcnt + 1 < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs; exact rep_z0_z1_ends_z0_z1 hz1 hist
    rw [ite_eq_right hlt] at hs
    by_cases ha : zcnt + 1 = 2 * m - 2
    · rw [ite_eq_left ha] at hs; cases hs
      rw [show zcnt = 2 * m - 3 by omega, hrunA]
      dsimp only [SeamStateOK]; simp only [Nat.one_mod, Nat.one_ne_zero, ite_false]
      exact ⟨hist, by simp⟩
    · rw [ite_eq_right ha] at hs; cases hs
      exact rep_z0_z1_ends_z0_z1 hz1 hist
  | Base =>
    dsimp only at hs
    by_cases hb1 : zcnt + 1 = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : zcnt + 1 < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs; exact rep_z0_z1_ends_z0_z1 hz1 hist
    rw [ite_eq_right hlt] at hs
    by_cases ha : zcnt + 1 = 2 * m - 2
    · rw [ite_eq_left ha] at hs; cases hs
      rw [show zcnt = 2 * m - 3 by omega, hrunA]
      dsimp only [SeamStateOK]; simp only [Nat.one_mod, Nat.one_ne_zero, ite_false]
      exact ⟨hist, by simp⟩
    · rw [ite_eq_right ha] at hs; cases hs
      rw [show zcnt = 2 * m - 2 by omega, hrunB]
      dsimp only [SeamStateOK]; simp only [Nat.one_mod, Nat.one_ne_zero, ite_true]
      obtain ⟨p, hp⟩ := hok
      exact ⟨p, by rw [hp]⟩
  | Pure len lastA =>
    dsimp only at hs
    by_cases hb1 : zcnt + 1 = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : zcnt + 1 < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs; exact rep_z0_z1_ends_z0_z1 hz1 hist
    rw [ite_eq_right hlt] at hs
    by_cases ha : zcnt + 1 = 2 * m - 2
    · rw [ite_eq_left ha] at hs
      rw [show zcnt = 2 * m - 3 by omega, hrunA]
      cases lastA with
      | true =>
        cases hs
        dsimp only [SeamStateOK] at hok
        by_cases he : len % 2 = 0
        · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
          exact hcls_ok len p hp
        · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
          exact hcls_ok len (p ++ runA m) hp
      | false =>
        dsimp only at hs; by_cases hl : len < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
          dsimp only [SeamStateOK] at hok ⊢
          by_cases he : len % 2 = 0
          · simp only [he, ite_true] at hok
            simp only [show (len + 1) % 2 ≠ 0 by omega, ite_false]
            obtain ⟨p, hp⟩ := hok
            refine ⟨p, ?_⟩
            rw [hp, show (len + 1) / 2 = len / 2 by omega, List.append_assoc, rep_AB_append_A]
            simp only [List.append_assoc]
          · simp only [he, ite_false] at hok
            simp only [show (len + 1) % 2 = 0 by omega, ite_true]
            by_cases h1 : len = 1
            · simp only [h1, ite_true] at hok; obtain ⟨p, hp⟩ := hok
              subst h1
              exact ⟨p ++ [.z0, .z1], by rw [hp, show (1 + 1) / 2 = 1 by decide]; simp only [List.replicate_one, List.flatten_singleton, List.append_assoc]⟩
            · simp only [h1, ite_false] at hok; obtain ⟨p, hp⟩ := hok
              refine ⟨p, ?_⟩
              rw [hp, show (len + 1) / 2 = len / 2 + 1 by omega, List.replicate_succ, List.flatten_cons,
                List.append_assoc, List.append_assoc, rep_AB_append_A]
              simp only [List.append_assoc]
        · simp only [hl, ite_false] at hs; simp at hs
    · rw [ite_eq_right ha] at hs
      rw [show zcnt = 2 * m - 2 by omega, hrunB]
      cases lastA with
      | false =>
        cases hs
        dsimp only [ValidState, SeamStateOK] at hv hok
        by_cases he : len % 2 = 0
        · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
          obtain ⟨r, hr⟩ := rep_AB_ends_z0_z1_B hm (by omega : 1 ≤ len / 2)
          refine ⟨p ++ r, ?_⟩
          rw [hp, hr, show runB m = List.replicate (2 * m - 2) .z0 ++ [.z1] from rfl]
          simp only [List.append_assoc]
        · simp only [he, ite_false] at hok
          by_cases h1 : len = 1
          · simp only [h1, ite_true] at hok; obtain ⟨p, hp⟩ := hok
            refine ⟨p, ?_⟩
            rw [hp, show runB m = List.replicate (2 * m - 2) .z0 ++ [.z1] from rfl]
            simp only [List.append_assoc]
          · simp only [h1, ite_false] at hok; obtain ⟨p, hp⟩ := hok
            obtain ⟨r, hr⟩ := rep_AB_ends_z0_z1_B hm (by omega : 1 ≤ len / 2)
            refine ⟨p ++ runB m ++ r, ?_⟩
            rw [hp, hr, show runB m = List.replicate (2 * m - 2) .z0 ++ [.z1] from rfl]
            simp only [List.append_assoc]
      | true =>
        dsimp only at hs; by_cases hl : len < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
          dsimp only [SeamStateOK] at hok ⊢
          by_cases he : len % 2 = 0
          · simp only [he, ite_true] at hok
            simp only [show (len + 1) % 2 ≠ 0 by omega, ite_false]
            have hne1 : len + 1 ≠ 1 := by dsimp only [ValidState] at hv; omega
            simp only [hne1, ite_false]
            obtain ⟨p, hp⟩ := hok
            refine ⟨p, ?_⟩
            rw [hp, show (len + 1) / 2 = len / 2 by omega, List.append_assoc, rep_BA_append_B]
            simp only [List.append_assoc]
          · simp only [he, ite_false] at hok
            simp only [show (len + 1) % 2 = 0 by omega, ite_true]
            obtain ⟨p, hp⟩ := hok
            refine ⟨p, ?_⟩
            rw [hp, show (len + 1) / 2 = len / 2 + 1 by omega, List.replicate_succ, List.flatten_cons,
              List.append_assoc, List.append_assoc, rep_BA_append_B]
            simp only [List.append_assoc]
        · simp only [hl, ite_false] at hs; simp at hs
  | Seam kind l2 =>
    dsimp only at hs
    by_cases hb1 : zcnt + 1 = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : zcnt + 1 < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs; exact rep_z0_z1_ends_z0_z1 hz1 hist
    rw [ite_eq_right hlt] at hs
    by_cases ha : zcnt + 1 = 2 * m - 2
    · rw [ite_eq_left ha] at hs; rw [show zcnt = 2 * m - 3 by omega, hrunA]
      by_cases ho : l2 % 2 = 1
      · simp only [ho, ite_true, Option.some.injEq] at hs; subst hs
        dsimp only [SeamStateOK] at hok; simp only [ho, ite_true] at hok
        obtain ⟨p, hp⟩ := hok
        let needL1 := match kind with | .short => 0 | .mid => k1 | .long => k1 + 1
        refine hcls_ok l2 (p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++ runA m) ?_
        have hhp : hist = p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
            (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m := hp
        rw [hhp, show p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
          (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m =
          p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
          ((List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m) by simp only [List.append_assoc],
          rep_AB_append_A]
        simp only [List.append_assoc]
      · simp only [ho, ite_false] at hs
        dsimp only [SeamStateOK] at hok; simp only [ho, ite_false] at hok
        obtain ⟨p, hp⟩ := hok
        cases kind with
        | short =>
          dsimp only at hs; by_cases hl : l2 < 2 * r0
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [SeamStateOK]; simp only [show (l2 + 1) % 2 = 1 by omega, ite_true,
              show (l2 + 1) / 2 = l2 / 2 by omega]
            exact ⟨p, by rw [hp]⟩
          · simp only [hl, ite_false] at hs; simp at hs
        | mid =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 + 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [SeamStateOK]; simp only [show (l2 + 1) % 2 = 1 by omega, ite_true,
              show (l2 + 1) / 2 = l2 / 2 by omega]
            exact ⟨p, by rw [hp]⟩
          · simp only [hl, ite_false] at hs; simp at hs
        | long =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 - 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [SeamStateOK]; simp only [show (l2 + 1) % 2 = 1 by omega, ite_true,
              show (l2 + 1) / 2 = l2 / 2 by omega]
            exact ⟨p, by rw [hp]⟩
          · simp only [hl, ite_false] at hs; simp at hs
    · rw [ite_eq_right ha] at hs; rw [show zcnt = 2 * m - 2 by omega, hrunB]
      by_cases ho : l2 % 2 = 1
      · simp only [ho, ite_true] at hs
        dsimp only [SeamStateOK] at hok; simp only [ho, ite_true] at hok
        obtain ⟨p, hp⟩ := hok
        cases kind with
        | short =>
          dsimp only at hs; by_cases hl : l2 < 2 * r0
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [SeamStateOK]; simp only [show (l2 + 1) % 2 ≠ 1 by omega, ite_false,
              show (l2 + 1) / 2 = l2 / 2 + 1 by omega, List.replicate_succ', List.flatten_append,
              List.flatten_singleton]
            refine ⟨p, ?_⟩
            have hhp : hist = p ++ (List.replicate 0 (runB m ++ runA m)).flatten ++
                (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m := hp
            rw [hhp]; simp only [List.append_assoc]
          · simp only [hl, ite_false] at hs; simp at hs
        | mid =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 + 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [SeamStateOK]; simp only [show (l2 + 1) % 2 ≠ 1 by omega, ite_false,
              show (l2 + 1) / 2 = l2 / 2 + 1 by omega, List.replicate_succ', List.flatten_append,
              List.flatten_singleton]
            refine ⟨p, ?_⟩
            have hhp : hist = p ++ (List.replicate k1 (runB m ++ runA m)).flatten ++
                (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m := hp
            rw [hhp]; simp only [List.append_assoc]
          · simp only [hl, ite_false] at hs; simp at hs
        | long =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 - 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [SeamStateOK]; simp only [show (l2 + 1) % 2 ≠ 1 by omega, ite_false,
              show (l2 + 1) / 2 = l2 / 2 + 1 by omega, List.replicate_succ', List.flatten_append,
              List.flatten_singleton]
            refine ⟨p, ?_⟩
            have hhp : hist = p ++ (List.replicate (k1 + 1) (runB m ++ runA m)).flatten ++
                (List.replicate (l2 / 2) (runA m ++ runB m)).flatten ++ runA m := hp
            rw [hhp, List.replicate_succ' (n := k1), List.flatten_append, List.flatten_singleton]
            simp only [List.append_assoc]
          · simp only [hl, ite_false] at hs; simp at hs
      · simp only [ho, ite_false, Option.some.injEq] at hs; subst hs
        have hl1 : 1 ≤ l2 := by cases kind <;> dsimp only [ValidState] at hv <;> omega
        dsimp only [SeamStateOK] at hok; simp only [ho, ite_false] at hok
        obtain ⟨p, hp⟩ := hok
        let needL1 := match kind with | .short => 0 | .mid => k1 | .long => k1 + 1
        have hhp : hist = p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++
            (List.replicate (l2 / 2) (runA m ++ runB m)).flatten := hp
        obtain ⟨r, hr⟩ := rep_AB_ends_z0_z1_B hm (by omega : 1 ≤ l2 / 2)
        refine ⟨p ++ (List.replicate needL1 (runB m ++ runA m)).flatten ++ r, ?_⟩
        rw [hhp, hr, show runB m = List.replicate (2 * m - 2) .z0 ++ [.z1] from rfl]
        simp only [List.append_assoc]

/-! ## 3. Exact `tailOK` and Complete `mod21_walk_slack` (ALL `q ≥ 1`) -/

/-- Exact `tailOK` for `SeamState` (`B2` allows `zcnt ≤ 2 * m`, non-`AfterBB` allows `zcnt ≤ 2 * m - 1`). -/
def seamTailOK (m : ℕ) (zcnt : ℕ) (st : SeamState) : Prop :=
  (st = .AfterBB ∧ zcnt ≤ 1) ∨ (st ≠ .AfterBB ∧ zcnt ≤ 2 * m - 1) ∨ (st = .B2 ∧ zcnt ≤ 2 * m)

private theorem seam_tail_feasible {m r0 k1 z : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st : SeamState} (hv : ValidState r0 k1 st)
    (hz : (st = .AfterBB ∧ z ≤ 1) ∨ (st ≠ .AfterBB ∧ z ≤ 2 * m - 2) ∨ (st = .B2 ∧ z ≤ 2 * m)) :
    -psi r0 k1 st ≤ rc m (r0 + k1 - 1) (z + 1) := by
  have hd := d_cast (r0 := r0) hk
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hd_pos : (5 : ℤ) ≤ ((r0 + k1 - 1 : ℕ) : ℤ) := by rw [hd]; omega
  rcases hz with ⟨rfl, hz1⟩ | h | ⟨rfl, hz⟩
  · have hzZ : ((z + 1 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (by omega : z + 1 ≤ 2)
    unfold rc; dsimp only [psi]
    nlinarith only [hmZ, hd_pos, hzZ]
  · exact tail_feasible hm hk hr hv (Or.inr (Or.inl h))
  · have hzZ : ((z + 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ) + 1 := by exact_mod_cast (by omega : z + 1 ≤ 2 * m + 1)
    unfold rc; dsimp only [psi]
    nlinarith only [hzZ, hd_pos]

private theorem m21Slack_reset_z2m1 {m d : ℕ} (hm : 4 ≤ m) (hd : 5 ≤ d) {B Z : List ℕ}
    (hZ : ∀ u ∈ Z, u = 0) (hZlen : Z.length ≤ 3 * m - 2)
    (hshape : (B.length < B.sum ∧ 3 ≤ B.sum) ∨ (B = [2] ∧ Z.length ≤ 3 * m - 5)) :
    8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤ m21Slack m d (B ++ Z) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hqp := qp_cast hm (by omega : 1 ≤ d)
  let Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
  have hQ_lb : 13 * (d : ℤ) - 1 ≤ Q := by dsimp only [Q]; nlinarith only [hmZ, hdZ]
  have hQ_pos : 0 < Q := by linarith only [hQ_lb, hdZ]
  have hZlenZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have hnat : (Z.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hZlen
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  rw [m21Slack_append, m21Slack_zeros hm (by omega) Z hZ]
  change 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤ m21Slack m d B + -2 * Q * (Z.length : ℤ)
  rcases hshape with ⟨hlen_lt, hsum3⟩ | ⟨rfl, hz5⟩
  · have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
    have hsZ : (3 : ℤ) ≤ (B.sum : ℤ) := Nat.cast_le.mpr hsum3
    have hB_sl : m21Slack m d B = (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B.sum : ℤ) - 2 * Q * (B.length : ℤ) := by
      unfold m21Slack; rw [hqp]
    rw [hB_sl]
    have h1 : 2 * Q * (B.length : ℤ) ≤ 2 * Q * ((B.sum : ℤ) - 1) := by nlinarith only [hlZ, hQ_pos]
    have h2 : 2 * Q * (Z.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 2) := by nlinarith only [hZlenZ, hQ_pos]
    have hc : 0 ≤ Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ) := by nlinarith only [hmZ, hdZ, hQ_lb]
    have h3 : 0 ≤ (Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ)) * ((B.sum : ℤ) - 3) :=
      mul_nonneg hc (by linarith only [hsZ])
    have hkey : 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤ Q * (3 * (m : ℤ) - 6) - 6 * (d : ℤ) := by
      dsimp only [Q]
      have hquad : 0 ≤ (m : ℤ) * (m : ℤ) - 4 * (m : ℤ) := by nlinarith only [hmZ]
      have hm4 : 0 ≤ (m : ℤ) - 4 := by linarith only [hmZ]
      nlinarith only [hmZ, hdZ, hquad, hm4, mul_nonneg (by linarith only [hm4] : 0 ≤ (m : ℤ) - 4) (by linarith only [hm4] : 0 ≤ (m : ℤ) - 4),
        mul_nonneg (by linarith only [hdZ] : 0 ≤ (d : ℤ) - 5) (by linarith only [hquad] : 0 ≤ (m : ℤ) * (m : ℤ) - 4 * (m : ℤ))]
    linarith only [h1, h2, h3, hkey]
  · rw [m21Slack_two hm (by omega)]
    have hzZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 5 := by
      have hnat : (Z.length : ℤ) ≤ ((3 * m - 5 : ℕ) : ℤ) := Nat.cast_le.mpr hz5
      rw [Nat.cast_sub (by omega : 5 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
    unfold rc
    change 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤
      2 * Q * (3 * (m : ℤ) - 4) + 2 * (Q - 2 * (d : ℤ) * 1) + -2 * Q * (Z.length : ℤ)
    have h2 : 2 * Q * (Z.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 5) := by nlinarith only [hzZ, hQ_pos]
    have hQeq : Q = (4 * (m : ℤ) - 3) * (d : ℤ) - 1 := rfl
    have hmd : 0 ≤ ((m : ℤ) - 3) * ((d : ℤ) - 1) := mul_nonneg (by linarith only [hmZ]) (by linarith only [hdZ])
    linarith only [h2, hQeq, hmd, hmZ, hdZ]

theorem seamTailOK_zero {m : ℕ} (st : SeamState) : seamTailOK m 0 st := by
  cases st with
  | AfterBB => exact Or.inl ⟨rfl, Nat.zero_le _⟩
  | B2 => exact Or.inr (Or.inl ⟨(by decide), Nat.zero_le _⟩)
  | Base => exact Or.inr (Or.inl ⟨(by decide), Nat.zero_le _⟩)
  | Pure _ _ => exact Or.inr (Or.inl ⟨(by intro h; cases h), Nat.zero_le _⟩)
  | Seam _ _ => exact Or.inr (Or.inl ⟨(by intro h; cases h), Nat.zero_le _⟩)

/-- **Complete inductive proof of the `ParametricMod21` seam-automaton window inequality**
for ALL `q ≥ 1` (`n = 21 * q + 13`, `m = 7q + 4`, `r0 = (9q+5)*(12q+7)`, `k1 = 3q + 1`,
`d = r0 + k1 - 1 = 108q^2 + 126q + 35`). -/
private theorem m21Slack_after_sm2_pair {m d : ℕ} (hm : 4 ≤ m) (hd : 5 ≤ d)
    {B2 Z2 : List ℕ} (hB2sum : 3 * m - 2 ≤ B2.sum) (hB2len : B2.length ≤ B2.sum)
    (hZ2 : ∀ u ∈ Z2, u = 0) (hZ2len : Z2.length ≤ 3 * m - 2) :
    let Qp : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
    2 * Qp * (3 * (m : ℤ) - 4) + 2 * Qp + 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤
      m21Slack m d (2 :: List.replicate (3 * m - 2) 0) + m21Slack m d B2 - 2 * Qp * (3 * (m : ℤ) - 2) ∧
    2 * Qp + 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤
      m21Slack m d (2 :: List.replicate (3 * m - 2) 0) + m21Slack m d B2 + m21Slack m d Z2 := by
  intro Qp
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hQp_lb : 13 * (d : ℤ) - 1 ≤ Qp := by dsimp only [Qp]; nlinarith only [hmZ, hdZ]
  have hQp_pos : 0 < Qp := by linarith only [hQp_lb, hdZ]
  have hqp := qp_cast hm (by omega : 1 ≤ d)
  have hhead_sl : m21Slack m d (2 :: List.replicate (3 * m - 2) 0) =
      2 * (Qp * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) - 2 * Qp * (3 * (m : ℤ) - 1) := by
    unfold m21Slack; rw [hqp]
    simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
      List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]; dsimp only [Qp]; ring
  have hB2_sl : m21Slack m d B2 = (Qp * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B2.sum : ℤ) -
      2 * Qp * (B2.length : ℤ) := by unfold m21Slack; rw [hqp]
  have hsZ : 3 * (m : ℤ) - 2 ≤ (B2.sum : ℤ) := by
    have hnat : ((3 * m - 2 : ℕ) : ℤ) ≤ (B2.sum : ℤ) := Nat.cast_le.mpr hB2sum
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  have hlZ : (B2.length : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2len
  have hz2Z : (Z2.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
    have hnat : (Z2.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hZ2len
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  have hc_pos : 0 ≤ Qp * (3 * (m : ℤ) - 4) - 2 * (d : ℤ) := by nlinarith only [hmZ, hdZ, hQp_lb]
  have h1 : 2 * Qp * (B2.length : ℤ) ≤ 2 * Qp * (B2.sum : ℤ) := by nlinarith only [hlZ, hQp_pos]
  have h2 : (Qp * (3 * (m : ℤ) - 4) - 2 * (d : ℤ)) * (3 * (m : ℤ) - 2) ≤
      (Qp * (3 * (m : ℤ) - 4) - 2 * (d : ℤ)) * (B2.sum : ℤ) := by nlinarith only [hsZ, hc_pos]
  have h3 : (Qp * 8 - 2 * (d : ℤ)) * (3 * (m : ℤ) - 2) ≤
      (Qp * (3 * (m : ℤ) - 4) - 2 * (d : ℤ)) * (3 * (m : ℤ) - 2) := by
    have h8 : Qp * 8 ≤ Qp * (3 * (m : ℤ) - 4) := by nlinarith only [hmZ, hQp_pos]
    nlinarith only [h8, hmZ]
  have hQ_ge_3md : 3 * (m : ℤ) * (d : ℤ) ≤ Qp := by dsimp only [Qp]; nlinarith only [hmZ, hdZ]
  have hmain : 2 * Qp * (3 * (m : ℤ) - 4) + 2 * Qp + 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤
      2 * (Qp * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) - 2 * Qp * (3 * (m : ℤ) - 1) +
        ((Qp * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B2.sum : ℤ) - 2 * Qp * (B2.length : ℤ)) -
        2 * Qp * (3 * (m : ℤ) - 2) := by
    have hgap : 2 * Qp * (3 * (m : ℤ) - 4) + 2 * Qp + 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤
        2 * (Qp * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) - 2 * Qp * (3 * (m : ℤ) - 1) +
          (Qp * 8 - 2 * (d : ℤ)) * (3 * (m : ℤ) - 2) - 2 * Qp * (3 * (m : ℤ) - 2) := by
      have hmd : 14 * (m : ℤ) * (d : ℤ) + 4 * (d : ℤ) ≤ 10 * Qp := by
        have h10 : 30 * (m : ℤ) * (d : ℤ) ≤ 10 * Qp := by linarith only [hQ_ge_3md]
        nlinarith only [h10, hmZ, hdZ]
      have h18 : 0 ≤ (Qp * 6 - 6 * (d : ℤ)) * ((m : ℤ) - 4) :=
        mul_nonneg (by linarith only [hQp_lb, hdZ]) (by linarith only [hmZ])
      nlinarith only [hmd, h18, hmZ, hdZ, hQp_lb]
    linarith only [h1, h2, h3, hgap]
  have hz_lb : -2 * Qp * (3 * (m : ℤ) - 2) ≤ m21Slack m d Z2 := by
    rw [m21Slack_zeros hm (by omega) Z2 hZ2]
    change -2 * Qp * (3 * (m : ℤ) - 2) ≤ -2 * Qp * (Z2.length : ℤ)
    nlinarith only [hz2Z, hQp_pos]
  rw [hhead_sl, hB2_sl]
  have hpos34 : 0 ≤ 2 * Qp * (3 * (m : ℤ) - 4) := by nlinarith only [hmZ, hQp_pos]
  exact ⟨hmain, by linarith only [hmain, hz_lb, hpos34]⟩

theorem mod21_walk_slack {q : ℕ} (hq : 1 ≤ q) :
    let m := 7 * q + 4
    let s := 21 * q + 12
    let r0 := (9 * q + 5) * (12 * q + 7)
    let k1 := 3 * q + 1
    let d := r0 + k1 - 1
    ∀ (n : ℕ) (Lpre Lrem Lpost : List (List (List ℕ)))
      (st : SeamState) (hist : List CellSpec) (zcnt : ℕ),
      Lrem.length = n →
      IsSymChain (21 * q + 13) (Lpre ++ Lrem ++ Lpost) →
      (∃ preD, Lpre.map (fun P => s - P.length) =
        preD ++ ((hist ++ List.replicate zcnt CellSpec.z0).map (cellDef s)).flatten) →
      ValidState r0 k1 st →
      SeamStateOK m k1 st hist →
      seamTailOK m zcnt st →
      (∀ u ∈ Lpost.map (fun P => s - P.length), u = 0) →
      Lpost.length ≤ s - 2 →
      (∀ pre_d W_d,
        W_d = Lrem.map (fun P => s - P.length) →
        ChainC.IsWindow (pre_d ++ W_d) →
        (pre_d = [] ∨ ∃ p, pre_d = p ++ [0]) →
        (∃ u t, W_d = u :: t ∧ 0 < u) →
        (∀ A Z B, W_d = A ++ Z ++ B → (∀ u ∈ Z, u = 0) → Z.length ≤ s - 2) →
        2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 4) - 2 * psi r0 k1 st -
          2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 2) ≤
            -4 * (d : ℤ) * (zcnt : ℤ) + m21Slack m d W_d +
              m21Slack m d (Lpost.map (fun P => s - P.length))) := by
  intro m s r0 k1 d n
  have hm : 4 ≤ m := by omega
  have hs_eq : s = 3 * m := by omega
  have hs : 33 ≤ s := by omega
  have hk : 2 ≤ k1 := by omega
  have hr : k1 + 2 ≤ r0 := by
    have hmul : (9 * q + 5) * 1 ≤ (9 * q + 5) * (12 * q + 7) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [k1, r0]; omega
  have hd : 5 ≤ d := by omega
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdZ : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hd_eq : d = r0 + k1 - 1 := rfl
  have hrm : 7 * (d : ℤ) + 1 ≤ (4 * (m : ℤ) - 3) * (d : ℤ) - 1 := reset_margin hm hk hr
  have hpost_lb : ∀ (Lpost : List (List (List ℕ))),
      (∀ u ∈ Lpost.map (fun P => s - P.length), u = 0) → Lpost.length ≤ s - 2 →
      -2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 2) ≤
        m21Slack m d (Lpost.map (fun P => s - P.length)) := by
    intro Lp hLp0 hLplen
    have hqp := qp_cast hm (by omega : 1 ≤ d)
    let Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
    have hQ_nn : 0 ≤ Q := by dsimp only [Q]; nlinarith only [hmZ, hdZ]
    have hlenZ : (Lp.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
      have hnat : (Lp.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
    rw [m21Slack_zeros hm (by omega) _ hLp0, List.length_map]
    change -2 * Q * (3 * (m : ℤ) - 2) ≤ -2 * Q * (Lp.length : ℤ)
    nlinarith only [hlenZ, hQ_nn]
  have htail_cases : ∀ {st : SeamState} {zcnt : ℕ},
      ValidState r0 k1 st → seamTailOK m zcnt st →
      ((st = .AfterBB ∧ zcnt ≤ 1) ∨ (st ≠ .AfterBB ∧ zcnt ≤ 2 * m - 2) ∨ (st = .B2 ∧ zcnt ≤ 2 * m)) ∨
      (st ≠ .AfterBB ∧ st ≠ .B2 ∧ zcnt = 2 * m - 1) := by
    intro st zcnt _ hz
    rcases hz with h | ⟨hne, hle⟩ | h
    · exact Or.inl (Or.inl h)
    · by_cases hb2 : st = .B2
      · exact Or.inl (Or.inr (Or.inr ⟨hb2, by omega⟩))
      · by_cases h2 : zcnt ≤ 2 * m - 2
        · exact Or.inl (Or.inr (Or.inl ⟨hne, h2⟩))
        · exact Or.inr ⟨hne, hb2, by omega⟩
    · exact Or.inl (Or.inr (Or.inr h))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Lpre Lrem Lpost st hist zcnt hlen hchain hhist hv hok htail hpost0 hpostlen
      pre_d W_d hWd hwin hpre_end hW_hd hrun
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
    obtain ⟨LBZ, LR, hLrem_eq, hLBZ_map, hLR_map⟩ :=
      List.map_eq_append_iff.mp (by rw [← hWd, hBZR] : Lrem.map (fun P => s - P.length) = (B ++ Z) ++ R)
    -- Case 1: `R = []` (end of window `W_d`)
    rcases hR with rfl | ⟨hZne, u, t, hReq, hu_pos⟩
    · have hZnil : Z = [] := by
        cases Z with
        | nil => rfl
        | cons z0 zs =>
          exfalso
          obtain ⟨init, y, hy, _⟩ := hwin.last_partial
          obtain ⟨_, ⟨zs', hzs'⟩⟩ := ChainC.zeros_forms (List.cons_ne_nil z0 zs) hZ
          have h1 : (pre_d ++ B ++ zs') ++ [0] = init ++ [y] := by
            have h2 : pre_d ++ W_d = (pre_d ++ B ++ zs') ++ [0] := by
              rw [hBZR, List.append_nil, hzs']; simp [List.append_assoc]
            exact h2.symm.trans hy
          have := ChainC.last_eq_of_concat_eq h1; omega
      subst hZnil
      rw [hBZR, List.append_nil, List.append_nil]
      have hlen_lt_sum : B.length < B.sum := by
        obtain ⟨x, hxB, hx2⟩ := hwin'.excess pre_d B [] (by simp) hBne hBpos hpre_end (Or.inl rfl)
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hxB
        have h1 := ChainC.length_le_sum_of_pos l1 (fun u hu => hBpos u (by simp [hu]))
        have h2 := ChainC.length_le_sum_of_pos l2 (fun u hu => hBpos u (by simp [hu]))
        simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]; omega
      rcases htail_cases hv htail with hstd | ⟨hne1, hne2, hz2m1⟩
      · have ht_feas : -psi r0 k1 st ≤ rc m d (zcnt + 1) := seam_tail_feasible hm hk hr hv hstd
        have hBend := m21Slack_end_block hm hd hlen_lt_sum hBsum2
        have hplb := hpost_lb Lpost hpost0 hpostlen
        have hrc_eq : rc m d (zcnt + 1) = rc m d 1 - 2 * (d : ℤ) * (zcnt : ℤ) := by
          unfold rc; push_cast; ring
        rw [hrc_eq] at ht_feas
        linarith only [ht_feas, hBend, hplb]
      · subst hz2m1
        have hpsi_ge : (d : ℤ) + 1 ≤ psi r0 k1 st := psi_non_B2_ge hk hr hne1 hne2 hv
        rcases hBshape with rfl | hsum3
        · -- `B = [2]`: `Lpost.length ≥ 2` is FORBIDDEN by `forbid_1_zero_2m`!
          have hLplen1 : Lpost.length ≤ 1 := by
            by_contra hge2
            have hge2' : 2 ≤ Lpost.length := by omega
            obtain ⟨F1, F2, Lp', hLpeq⟩ : ∃ F1 F2 Lp', Lpost = F1 :: F2 :: Lp' := by
              cases Lpost with
              | nil => simp at hge2'
              | cons a t => cases t with | nil => simp at hge2' | cons b r => exact ⟨a, b, r, rfl⟩
            have hF1 : F1.length = s := by
              have h0 := hpost0 (s - F1.length) (by simp [hLpeq])
              have hle := hLsz F1 (by simp [hLpeq]); omega
            have hF2 : F2.length = s := by
              have h0 := hpost0 (s - F2.length) (by simp [hLpeq])
              have hle := hLsz F2 (by simp [hLpeq]); omega
            have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP => hLsz P (by simp [hLrem_eq, hP])
            obtain ⟨P0c, hLBZeq, hP0clen⟩ : ∃ P0c, LBZ = [P0c] ∧ P0c.length = s - 2 := by
              have hbm : LBZ.map (fun P => s - P.length) = [2] := by simpa using hLBZ_map
              match hL : LBZ with
              | [] => simp [hL] at hbm
              | [P0c] =>
                simp [hL] at hbm; have hle := hLBZ_sz P0c (by simp [hL])
                exact ⟨P0c, rfl, by omega⟩
              | _ :: _ :: _ => simp [hL] at hbm
            have hLRnil : LR = [] := by
              have hrm : LR.map (fun P => s - P.length) = [] := by simpa using hLR_map
              exact List.map_eq_nil_iff.mp hrm
            obtain ⟨p, hp⟩ := hok.ends_z1 hm hne2 hv
            obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
              (suf := CellSpec.z1 :: List.replicate (2 * m - 1) CellSpec.z0)
              ⟨p, by rw [hp]; simp [List.append_assoc]⟩
            have hsub : IsSymChain (21 * q + 13) (sufP ++ P0c :: F1 :: F2 :: Lp') :=
              hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZeq, hLRnil, hLpeq]; simp [List.append_assoc]⟩
            exact forbid_1_zero_2m hm
              (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub)
              (by simpa [hs_eq] using hsufP) (by omega) (by omega) (by omega)
          have hqp := qp_cast hm (by omega : 1 ≤ d)
          let Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
          have hQ_pos : 0 < Q := by dsimp only [Q]; nlinarith only [hmZ, hdZ]
          have hLp_lb : -2 * Q ≤ m21Slack m d (Lpost.map (fun P => s - P.length)) := by
            rw [m21Slack_zeros hm (by omega) _ hpost0, List.length_map]
            have : (Lpost.length : ℤ) ≤ 1 := by exact_mod_cast hLplen1
            change -2 * Q ≤ -2 * Q * (Lpost.length : ℤ)
            nlinarith only [this, hQ_pos]
          rw [m21Slack_two hm (by omega)]
          unfold rc
          have hzZ : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
          rw [hzZ]
          change 2 * Q * (3 * (m : ℤ) - 4) - 2 * psi r0 k1 st - 2 * Q * (3 * (m : ℤ) - 2) ≤
            -4 * (d : ℤ) * (2 * (m : ℤ) - 1) + (2 * Q * (3 * (m : ℤ) - 4) + 2 * (Q - 2 * (d : ℤ) * 1)) +
              m21Slack m d (Lpost.map (fun P => s - P.length))
          have hQeq : Q = (4 * (m : ℤ) - 3) * (d : ℤ) - 1 := rfl
          have hbig : 8 * (m : ℤ) * (d : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 2) := by
            have h10 : 8 * (m : ℤ) * (d : ℤ) ≤ Q * 10 := by rw [hQeq]; nlinarith only [hmZ, hdZ]
            have hQ10 : Q * 10 ≤ 2 * Q * (3 * (m : ℤ) - 2) := by nlinarith only [hmZ, hQ_pos]
            linarith only [h10, hQ10]
          linarith only [hLp_lb, hbig, hpsi_ge, hdZ]
        · -- `B.sum ≥ 3`
          have hplb := hpost_lb Lpost hpost0 hpostlen
          have hqp := qp_cast hm (by omega : 1 ≤ d)
          let Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
          have hQ_lb : 13 * (d : ℤ) - 1 ≤ Q := by dsimp only [Q]; nlinarith only [hmZ, hdZ]
          have hQ_pos : 0 < Q := by linarith only [hQ_lb, hdZ]
          have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
          have hsZ : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hsum3.1
          have hc : 0 ≤ Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ) := by nlinarith only [hmZ, hdZ, hQ_lb]
          have h1 : 2 * Q * (B.length : ℤ) ≤ 2 * Q * ((B.sum : ℤ) - 1) := by nlinarith only [hlZ, hQ_pos]
          have h2 : 0 ≤ (Q * (3 * (m : ℤ) - 4) - 2 * (d : ℤ)) * ((B.sum : ℤ) - 3) :=
            mul_nonneg hc (by linarith only [hsZ])
          have hBsl : m21Slack m d B = (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B.sum : ℤ) - 2 * Q * (B.length : ℤ) := by
            unfold m21Slack; rw [hqp]
          have hzZ : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
          rw [hzZ, hBsl]
          change 2 * Q * (3 * (m : ℤ) - 4) - 2 * psi r0 k1 st - 2 * Q * (3 * (m : ℤ) - 2) ≤
            -4 * (d : ℤ) * (2 * (m : ℤ) - 1) +
              ((Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B.sum : ℤ) - 2 * Q * (B.length : ℤ)) +
              m21Slack m d (Lpost.map (fun P => s - P.length))
          have hQ_ge_3md : 3 * (m : ℤ) * (d : ℤ) ≤ Q := by dsimp only [Q]; nlinarith only [hmZ, hdZ]
          have hbig : 8 * (m : ℤ) * (d : ℤ) + 4 * (d : ℤ) ≤ Q * (3 * (m : ℤ) - 2) := by
            have h10 : Q * 10 ≤ Q * (3 * (m : ℤ) - 2) := by nlinarith only [hmZ, hQ_pos]
            have h30 : 30 * (m : ℤ) * (d : ℤ) ≤ Q * 10 := by linarith only [hQ_ge_3md]
            nlinarith only [h10, h30, hmZ, hdZ]
          linarith only [h1, h2, hplb, hbig, hpsi_ge, hdZ]
    -- Case 2: `R = u :: t`, `0 < u`, `Z ≠ []`
    · have hLR_pos : 0 < LR.length := by
        have := congrArg List.length hLR_map; rw [hReq] at this; simp at this; omega
      have hLR_lt : LR.length < n := by
        have hBpos_len : 0 < B.length := List.length_pos_iff.mpr hBne
        have hLBZ_len : LBZ.length = B.length + Z.length := by
          have := congrArg List.length hLBZ_map; simpa using this
        have : Lrem.length = LBZ.length + LR.length := by rw [hLrem_eq, List.length_append]
        omega
      have hchain_step : IsSymChain (21 * q + 13) ((Lpre ++ LBZ) ++ LR ++ Lpost) := by
        simpa [hLrem_eq, List.append_assoc] using hchain
      have hpre_next : pre_d ++ (B ++ Z) = [] ∨ ∃ p, pre_d ++ (B ++ Z) = p ++ [0] := by
        right; obtain ⟨_, ⟨Zs, hZs⟩⟩ := ChainC.zeros_forms hZne hZ
        exact ⟨pre_d ++ B ++ Zs, by rw [hZs]; simp [List.append_assoc]⟩
      have hwin_next : ChainC.IsWindow ((pre_d ++ (B ++ Z)) ++ R) := by
        have : (pre_d ++ (B ++ Z)) ++ R = pre_d ++ W_d := by rw [hBZR]; simp [List.append_assoc]
        rwa [this]
      have hrun_next : ∀ A Z' B', R = A ++ Z' ++ B' → (∀ x ∈ Z', x = 0) → Z'.length ≤ s - 2 :=
        fun A Z' B' hR' hZ' => hrun (B ++ Z ++ A) Z' B' (by rw [hBZR, hR']; simp [List.append_assoc]) hZ'
      have hW_eq : W_d = (B ++ Z) ++ R := by rw [hBZR]
      have hreset_do :
          (2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) + 2 * (7 * (d : ℤ) + 1) ≤ m21Slack m d (B ++ Z)) →
          (8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤ m21Slack m d (B ++ Z)) →
          2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 4) - 2 * psi r0 k1 st -
            2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 2) ≤
              -4 * (d : ℤ) * (zcnt : ℤ) + m21Slack m d W_d +
                m21Slack m d (Lpost.map (fun P => s - P.length)) := by
        intro hrc hrc2
        have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost .B2 [] 0 rfl hchain_step
          ⟨(Lpre ++ LBZ).map (fun P => s - P.length), by simp⟩ trivial trivial (seamTailOK_zero .B2)
          hpost0 hpostlen (pre_d ++ (B ++ Z)) R hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
        have hpsiB2 : psi r0 k1 .B2 = 7 * (d : ℤ) + 1 := rfl
        simp only [Nat.cast_zero, mul_zero, zero_add] at hih
        rw [hW_eq, m21Slack_append]
        rcases htail_cases hv htail with hstd | ⟨hne1, hne2, hz2m1⟩
        · have htail_bd : -psi r0 k1 st ≤ rc m d (zcnt + 1) := seam_tail_feasible hm hk hr hv hstd
          have hrc_eq' : 2 * rc m d (zcnt + 1) =
              2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) - 4 * (d : ℤ) - 4 * (d : ℤ) * (zcnt : ℤ) := by
            unfold rc; push_cast; ring
          linarith only [hrc, hih, hrc_eq', htail_bd, hpsiB2, hdZ]
        · subst hz2m1
          have hpsi_ge : (d : ℤ) + 1 ≤ psi r0 k1 st := psi_non_B2_ge hk hr hne1 hne2 hv
          have hzZ : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
          rw [hzZ]
          linarith only [hrc2, hih, hpsi_ge, hpsiB2, hdZ]
      rcases hBshape with rfl | hbig
      · have hZrep : Z = List.replicate Z.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hZ⟩
        by_cases hz5 : Z.length ≤ s - 5
        · exact hreset_do
            (m21Slack_reset_chunk hm hd hZ (by omega) (Or.inr ⟨rfl, by omega⟩))
            (m21Slack_reset_z2m1 hm hd hZ (by omega) (Or.inr ⟨rfl, by omega⟩))
        by_cases hz4 : Z.length = s - 4
        · -- **`1`-cell (`[2, 0^{s-4}]`)!**
          have hLBZ_cell : LBZ.map (fun P => s - P.length) = cellDef s .z1 := by
            rw [hLBZ_map, hZrep, hz4]; rfl
          have hnext_hist : ∃ preD, (Lpre ++ LBZ).map (fun P => s - P.length) =
              preD ++ (((hist ++ List.replicate zcnt CellSpec.z0 ++ [CellSpec.z1]) ++ List.replicate 0 CellSpec.z0).map (cellDef s)).flatten := by
            obtain ⟨preD, hpreD⟩ := hhist
            refine ⟨preD, ?_⟩
            rw [List.map_append, hpreD, hLBZ_cell]
            simp only [List.replicate_zero, List.append_nil, List.map_append,
              List.map_singleton, List.flatten_append, List.flatten_singleton, List.append_assoc]
          cases hstep : step m r0 k1 st (zcnt + 1) with
          | some st' =>
            have hv' := step_valid hk hr hv hstep
            have hok' := SeamStateOK.step_ok hm hk hr hv hok hstep
            have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost st'
              (hist ++ List.replicate zcnt CellSpec.z0 ++ [CellSpec.z1]) 0 rfl
              hchain_step hnext_hist hv' hok' (seamTailOK_zero st') hpost0 hpostlen
              (pre_d ++ ([2] ++ Z)) R hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
            have hfeas : psi r0 k1 st' - psi r0 k1 st ≤ rc m d (zcnt + 1) :=
              step_feasible hm hk hr hv hstep
            have hrc_eq : rc m d (zcnt + 1) = ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) - 2 * (d : ℤ) * ((zcnt : ℤ) + 1) := by
              unfold rc; push_cast; ring
            rw [hW_eq, m21Slack_append,
              show [2] ++ Z = oneCellDef (3 * m) by rw [hZrep, hz4, hs_eq]; rfl,
              m21Slack_oneCell hm (by omega)]
            simp only [Nat.cast_zero, mul_zero, zero_add] at hih
            rw [hrc_eq] at hfeas
            unfold rc; push_cast
            linarith only [hih, hfeas]
          | none =>
            exfalso
            have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP =>
              hLsz P (List.mem_append_left _ (List.mem_append_right _ (by rw [hLrem_eq]; exact List.mem_append_left _ hP)))
            obtain ⟨P0c, Fc, LBZrest, hLBZ_eq', hP0clen, hFclen, hFcfull, hLBZrest_nil⟩ :=
              peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz4]; simp only [List.append_nil, List.singleton_append] :
                LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 4) 0) ++ [])
            have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
            subst hLBZrest_eq
            have hLBZ_shape : LBZ = P0c :: Fc := by simp [hLBZ_eq']
            have hP0big : 3 < P0c.length := by omega
            have hsub_LBZ : ∀ preP sufP, Lpre = preP ++ sufP →
                IsSymChain (21 * q + 13) (sufP ++ P0c :: (Fc ++ LR ++ Lpost)) := fun preP sufP h =>
              hchain.infix ⟨preP, [], by rw [h, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
            obtain ⟨F1c, F2c, Ftailc, hFc_eq⟩ : ∃ F1c F2c Ftailc, Fc = F1c :: F2c :: Ftailc := by
              cases Fc with
              | nil => simp at hFclen; omega
              | cons a t => cases t with | nil => simp at hFclen; omega | cons b r => exact ⟨a, b, r, rfl⟩
            have hF1clen : F1c.length = s := hFcfull F1c (by simp [hFc_eq])
            have hF2clen : F2c.length = s := hFcfull F2c (by simp [hFc_eq])
            have hsub_1z : ∀ preP sufP, Lpre = preP ++ sufP →
                IsSymChain (21 * q + 13) (sufP ++ P0c :: F1c :: F2c :: (Ftailc ++ LR ++ Lpost)) := fun preP sufP h =>
              hchain.infix ⟨preP, [], by rw [h, hLrem_eq, hLBZ_shape, hFc_eq]; simp [List.append_assoc]⟩
            have hforb_1z2m : st ≠ .B2 → zcnt = 2 * m - 1 → False := by
              intro hne hz2m; subst hz2m
              obtain ⟨p, hp⟩ := hok.ends_z1 hm hne hv
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := CellSpec.z1 :: List.replicate (2 * m - 1) CellSpec.z0)
                ⟨p, by rw [hp]; simp [List.append_assoc]⟩
              exact forbid_1_zero_2m hm
                (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub_1z preP sufP hLpre_eq)
                (by simpa [hs_eq] using hsufP) (by omega) (by omega) (by omega)
            have hforb_pure_b : ∀ (suf : List CellSpec),
                (∃ p, hist ++ List.replicate zcnt .z0 = p ++ (List.replicate r0 (pairAB_r m)).flatten) →
                False := by
              intro _ ⟨p, hp⟩
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells
                (suf := (List.replicate r0 (pairAB_r m)).flatten)
                (by obtain ⟨preD, hpreD⟩ := hhist; exact ⟨preD, hpreD⟩) ⟨p, hp⟩
              exact forbid_pure_b_r0 hq (hsub_LBZ preP sufP hLpre_eq) hsufP hP0big
            have hforb_pure_bm1 :
                (∃ p, hist ++ List.replicate zcnt .z0 = p ++ (List.replicate r0 (pairBA_r m)).flatten) →
                False := by
              intro ⟨p, hp⟩
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells
                (suf := (List.replicate r0 (pairBA_r m)).flatten)
                (by obtain ⟨preD, hpreD⟩ := hhist; exact ⟨preD, hpreD⟩) ⟨p, hp⟩
              exact forbid_pure_bm1_r0 hq (hsub_LBZ preP sufP hLpre_eq) hsufP hP0big
            have hz_bd : seamTailOK m zcnt st := htail
            unfold step at hstep
            cases st with
            | AfterBB =>
              have hnot0 : ¬(zcnt + 1 = 0 ∨ zcnt + 1 > 2 * m) := by rcases hz_bd with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; contradiction; cases h]
              rw [ite_eq_right hnot0] at hstep
              rcases hz_bd with ⟨_, hz1⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · by_cases hc1 : zcnt + 1 = 1
                · rw [ite_eq_left hc1] at hstep; simp at hstep
                · have hz_eq : zcnt = 1 := by omega
                  subst hz_eq
                  obtain ⟨p, hp⟩ := hok
                  obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                    (suf := [CellSpec.z0, CellSpec.z1] ++ List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
                      List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1, CellSpec.z0])
                    ⟨p, by rw [hp]; simp [List.append_assoc]⟩
                  exact forbid_2bb2 hm
                    (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub_LBZ preP sufP hLpre_eq)
                    (by simpa [hs_eq] using hsufP) (by omega)
              · contradiction
              · cases h
            | B2 =>
              have h2m : zcnt = 2 * m := by
                by_contra hne
                have hle : zcnt ≤ 2 * m - 1 := by rcases hz_bd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> [cases h; omega; omega]
                rw [ite_eq_right (by omega : ¬(zcnt + 1 = 0 ∨ zcnt + 1 > 2 * m))] at hstep
                by_cases hc1 : zcnt + 1 = 1; · rw [ite_eq_left hc1] at hstep; simp at hstep
                rw [ite_eq_right hc1] at hstep
                dsimp only at hstep
                split_ifs at hstep <;> simp at hstep
              subst h2m
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := List.replicate (2 * m) CellSpec.z0) ⟨hist, by rfl⟩
              exact forbid_zero_2m hm
                (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub_LBZ preP sufP hLpre_eq)
                (by simpa [hs_eq, cellDef, List.map_replicate] using hsufP) (by omega)
            | Base =>
              have hnot0 : ¬(zcnt + 1 = 0 ∨ zcnt + 1 > 2 * m) := by rcases hz_bd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [cases h; omega; cases h]
              rw [ite_eq_right hnot0] at hstep
              by_cases hc1 : zcnt + 1 = 1; · rw [ite_eq_left hc1] at hstep; simp at hstep
              rw [ite_eq_right hc1] at hstep
              dsimp only at hstep
              by_cases hb1 : zcnt + 1 = 2 * m
              · exact hforb_1z2m (by intro h; cases h) (by omega)
              rw [ite_eq_right hb1] at hstep
              split_ifs at hstep <;> simp at hstep
            | Pure len lastA =>
              have hnot0 : ¬(zcnt + 1 = 0 ∨ zcnt + 1 > 2 * m) := by rcases hz_bd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [cases h; omega; cases h]
              rw [ite_eq_right hnot0] at hstep
              by_cases hc1 : zcnt + 1 = 1; · rw [ite_eq_left hc1] at hstep; simp at hstep
              rw [ite_eq_right hc1] at hstep
              dsimp only at hstep
              by_cases hb1 : zcnt + 1 = 2 * m
              · exact hforb_1z2m (by intro h; cases h) (by omega)
              rw [ite_eq_right hb1] at hstep
              by_cases hlt : zcnt + 1 < 2 * m - 2; · rw [ite_eq_left hlt] at hstep; simp at hstep
              rw [ite_eq_right hlt] at hstep
              by_cases ha : zcnt + 1 = 2 * m - 2
              · rw [ite_eq_left ha] at hstep
                cases lastA with
                | true => simp at hstep
                | false =>
                  dsimp only at hstep; by_cases hl : len < 2 * r0
                  · simp [hl] at hstep
                  have hlen_eq : len = 2 * r0 := by dsimp only [ValidState] at hv; omega
                  subst hlen_eq; dsimp only [SeamStateOK] at hok
                  simp only [show (2 * r0) % 2 = 0 by omega, ite_true, show (2 * r0) / 2 = r0 by omega] at hok
                  obtain ⟨p, hp⟩ := hok
                  apply hforb_pure_bm1
                  refine ⟨p ++ List.replicate (2 * m - 3) .z0, ?_⟩
                  rw [hp, show zcnt = 2 * m - 3 by omega, List.append_assoc, rep_AB_append_z0]
                  simp [List.append_assoc]
              · rw [ite_eq_right ha] at hstep
                cases lastA with
                | false => simp at hstep
                | true =>
                  dsimp only at hstep; by_cases hl : len < 2 * r0
                  · simp [hl] at hstep
                  have hlen_eq : len = 2 * r0 := by dsimp only [ValidState] at hv; omega
                  subst hlen_eq; dsimp only [SeamStateOK] at hok
                  simp only [show (2 * r0) % 2 = 0 by omega, ite_true, show (2 * r0) / 2 = r0 by omega] at hok
                  obtain ⟨p, hp⟩ := hok
                  apply hforb_pure_b (List.replicate r0 (pairAB_r m)).flatten
                  refine ⟨p ++ List.replicate (2 * m - 2) .z0, ?_⟩
                  rw [hp, show zcnt = 2 * m - 2 by omega, List.append_assoc, rep_BA_append_z0]
                  simp [List.append_assoc]
            | Seam kind l2 =>
              have hnot0 : ¬(zcnt + 1 = 0 ∨ zcnt + 1 > 2 * m) := by rcases hz_bd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [cases h; omega; cases h]
              rw [ite_eq_right hnot0] at hstep
              by_cases hc1 : zcnt + 1 = 1; · rw [ite_eq_left hc1] at hstep; simp at hstep
              rw [ite_eq_right hc1] at hstep
              dsimp only at hstep
              by_cases hb1 : zcnt + 1 = 2 * m
              · exact hforb_1z2m (by intro h; cases h) (by omega)
              rw [ite_eq_right hb1] at hstep
              by_cases hlt : zcnt + 1 < 2 * m - 2; · rw [ite_eq_left hlt] at hstep; simp at hstep
              rw [ite_eq_right hlt] at hstep
              by_cases ha : zcnt + 1 = 2 * m - 2
              · rw [ite_eq_left ha] at hstep
                by_cases ho : l2 % 2 = 1; · simp [ho] at hstep
                rw [ite_eq_right ho] at hstep
                cases kind with
                | short =>
                  dsimp only at hstep; by_cases hl : l2 < 2 * r0; · simp [hl] at hstep
                  have hl_eq : l2 = 2 * r0 := by dsimp only [ValidState] at hv; omega
                  subst hl_eq; dsimp only [SeamStateOK] at hok
                  simp only [show (2 * r0) % 2 ≠ 1 by omega, ite_false, show (2 * r0) / 2 = r0 by omega] at hok
                  obtain ⟨p, hp⟩ := hok
                  apply hforb_pure_bm1
                  refine ⟨p ++ (List.replicate 0 (runB m ++ runA m)).flatten ++ List.replicate (2 * m - 3) .z0, ?_⟩
                  rw [hp, show zcnt = 2 * m - 3 by omega, List.append_assoc, rep_AB_append_z0]
                  simp [List.append_assoc]
                | mid =>
                  dsimp only [ValidState] at hv; dsimp only at hstep
                  have hl : l2 < 2 * k1 + 1 := by omega
                  simp [hl] at hstep
                | long =>
                  dsimp only [ValidState] at hv; dsimp only at hstep
                  have hl : l2 < 2 * k1 - 1 := by omega
                  simp [hl] at hstep
              · rw [ite_eq_right ha] at hstep
                by_cases ho : l2 % 2 = 1
                · rw [ite_eq_left ho] at hstep
                  cases kind with
                  | short =>
                    dsimp only [ValidState] at hv; by_cases hl : l2 < 2 * r0; · simp [hl] at hstep
                    omega
                  | mid =>
                    dsimp only [ValidState] at hv; by_cases hl : l2 < 2 * k1 + 1; · simp [hl] at hstep
                    have hl_eq : l2 = 2 * k1 + 1 := by omega
                    subst hl_eq; dsimp only [SeamStateOK] at hok
                    simp only [show (2 * k1 + 1) % 2 = 1 by omega, ite_true,
                      show (2 * k1 + 1) / 2 = k1 by omega] at hok
                    obtain ⟨p, hp⟩ := hok
                    have hz_eq : zcnt = 2 * m - 2 := by omega
                    have hhist_w1 : ∃ p', hist ++ List.replicate zcnt .z0 = p' ++ (w1Pre q ++ [.z0]) := by
                      refine ⟨p, ?_⟩
                      rw [hp, hz_eq, show 2 * m - 2 = (2 * m - 3) + 1 by omega, List.replicate_succ']
                      dsimp only [w1Pre, k1, m]
                      simp only [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
                    obtain ⟨p', hp'⟩ := hhist_w1
                    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                      (suf := w1Pre q ++ [.z0]) ⟨p', hp'⟩
                    simp only [List.map_append, List.map_singleton, List.flatten_append,
                      List.flatten_singleton, cellDef, zeroCellDef] at hsufP
                    obtain ⟨Lw1, Lz0, hsuf_eq, hLw1_map, hLz0_map⟩ := List.map_eq_append_iff.mp hsufP
                    have hLz0_sz : ∀ P ∈ Lz0, P.length ≤ s := fun P hP =>
                      hLsz P (by rw [hLpre_eq, hsuf_eq]; simp [hP])
                    obtain ⟨Pe, Fe, Lz0r, hLz0_eq, hPe_len, hFe_len, hFe_full, hLz0r_nil⟩ :=
                      peel_cell_pieces hLz0_sz (by rw [hLz0_map, List.append_nil] :
                        Lz0.map (fun P => s - P.length) = (2 :: List.replicate (s - 3) 0) ++ [])
                    have hLz0r_eq : Lz0r = [] := List.map_eq_nil_iff.mp hLz0r_nil
                    subst hLz0r_eq
                    have hsub_w1 : IsSymChain (21 * q + 13) (Lw1 ++ (Pe :: Fe ++ P0c :: (Fc ++ LR ++ Lpost))) :=
                      hchain.infix ⟨preP, [], by rw [hLpre_eq, hsuf_eq, hLz0_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
                    exact forbid_w1_r4 hq hsub_w1 hLw1_map hPe_len hFe_len hFe_full hP0big
                  | long =>
                    dsimp only [ValidState] at hv; by_cases hl : l2 < 2 * k1 - 1; · simp [hl] at hstep
                    have hl_eq : l2 = 2 * k1 - 1 := by omega
                    subst hl_eq; dsimp only [SeamStateOK] at hok
                    simp only [show (2 * k1 - 1) % 2 = 1 by omega, ite_true,
                      show (2 * k1 - 1) / 2 = k1 - 1 by omega] at hok
                    obtain ⟨p, hp⟩ := hok
                    have hz_eq : zcnt = 2 * m - 2 := by omega
                    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                      (suf := w2Pre q) ⟨p, by rw [hp, hz_eq]; dsimp only [w2Pre, k1, m]; simp only [List.append_assoc]⟩
                    exact forbid_w2_r4 hq (hsub_LBZ preP sufP hLpre_eq) hsufP hP0big
                · simp [ho] at hstep
        by_cases hz3 : Z.length = s - 3
        · -- **`0`-cell (`[2, 0^{s-3}]`)!**
          have hLBZ_cell : LBZ.map (fun P => s - P.length) = cellDef s .z0 := by
            rw [hLBZ_map, hZrep, hz3]; rfl
          have hnext_hist : ∃ preD, (Lpre ++ LBZ).map (fun P => s - P.length) =
              preD ++ ((hist ++ List.replicate (zcnt + 1) CellSpec.z0).map (cellDef s)).flatten := by
            obtain ⟨preD, hpreD⟩ := hhist
            refine ⟨preD, ?_⟩
            rw [List.map_append, hpreD, hLBZ_cell, List.replicate_succ']
            simp only [List.map_append, List.map_replicate, List.map_singleton,
              List.flatten_append, List.flatten_singleton, List.append_assoc]
          by_cases htok : seamTailOK m (zcnt + 1) st
          · have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost st hist (zcnt + 1) rfl
              hchain_step hnext_hist hv hok htok hpost0 hpostlen
              (pre_d ++ ([2] ++ Z)) R hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
            rw [hW_eq, m21Slack_append,
              show [2] ++ Z = zeroCellDef (3 * m) by rw [hZrep, hz3, hs_eq]; rfl,
              m21Slack_zeroCell hm (by omega)]
            push_cast at hih ⊢
            linarith only [hih]
          · exfalso
            have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP => hLsz P (by simp [hLrem_eq, hP])
            obtain ⟨P0c, Fc, LBZrest, hLBZ_eq', hP0clen, hFclen, hFcfull, hLBZrest_nil⟩ :=
              peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz3]; simp only [List.append_nil, List.singleton_append] :
                LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 3) 0) ++ [])
            have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
            subst hLBZrest_eq
            obtain ⟨F1c, F2c, Ftailc, hFc_eq⟩ : ∃ F1c F2c Ftailc, Fc = F1c :: F2c :: Ftailc := by
              cases Fc with
              | nil => simp at hFclen; omega
              | cons a t => cases t with | nil => simp at hFclen; omega | cons b r => exact ⟨a, b, r, rfl⟩
            have hF1clen : F1c.length = s := hFcfull F1c (by simp [hFc_eq])
            have hF2clen : F2c.length = s := hFcfull F2c (by simp [hFc_eq])
            have hLBZ_shape : LBZ = P0c :: F1c :: F2c :: Ftailc := by simp [hLBZ_eq', hFc_eq]
            cases st with
            | B2 =>
              have h2m : zcnt = 2 * m := by simp [seamTailOK] at htail htok; omega
              subst h2m
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := List.replicate (2 * m) CellSpec.z0) ⟨hist, by rfl⟩
              have hsub : IsSymChain (21 * q + 13) (sufP ++ P0c :: (F1c :: F2c :: Ftailc ++ LR ++ Lpost)) :=
                hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
              exact forbid_zero_2m hm
                (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub)
                (by simpa [hs_eq, cellDef, List.map_replicate] using hsufP) (by omega)
            | AfterBB =>
              have hz1 : zcnt = 1 := by simp [seamTailOK] at htail htok; omega
              subst hz1
              obtain ⟨p, hp⟩ := hok
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := [CellSpec.z0, CellSpec.z1] ++ List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
                  List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1, CellSpec.z0])
                ⟨p, by rw [hp]; simp [List.append_assoc]⟩
              have hsub : IsSymChain (21 * q + 13) (sufP ++ P0c :: (F1c :: F2c :: Ftailc ++ LR ++ Lpost)) :=
                hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
              exact forbid_2bb2 hm
                (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub)
                (by simpa [hs_eq] using hsufP) (by omega)
            | Base | Pure _ _ | Seam _ _ =>
              have hz2m : zcnt = 2 * m - 1 := by simp [seamTailOK] at htail htok; omega
              subst hz2m
              obtain ⟨p, hp⟩ := hok.ends_z1 hm (by intro h; cases h) hv
              obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
                (suf := CellSpec.z1 :: List.replicate (2 * m - 1) CellSpec.z0)
                ⟨p, by rw [hp]; simp [List.append_assoc]⟩
              have hsub : IsSymChain (21 * q + 13) (sufP ++ P0c :: F1c :: F2c :: (Ftailc ++ LR ++ Lpost)) :=
                hchain.infix ⟨preP, [], by rw [hLpre_eq, hLrem_eq, hLBZ_shape]; simp [List.append_assoc]⟩
              exact forbid_1_zero_2m hm
                (by simpa [show 3 * m + 1 = 21 * q + 13 by omega] using hsub)
                (by simpa [hs_eq] using hsufP) (by omega) (by omega) (by omega)
        · -- **`Z.length = s - 2`**: forced `u ≥ s - 2` by `after_2_zero_sm2_len_le2`!
          have hz2 : Z.length = s - 2 := by omega
          obtain ⟨B2, Z2, R2, hR2, hB2ne, hB2pos, hZ2, hR2_cases⟩ := split_pos_zero R ⟨u, t, hReq, hu_pos⟩
          have hZ2len : Z2.length ≤ s - 2 := hrun_next B2 Z2 R2 hR2 hZ2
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
                IsSymChain (21 * q + 13) (P0 :: F ++ Q :: (LRrest ++ Lpost)))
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
          have hhead_sl : m21Slack m d (2 :: List.replicate (3 * m - 2) 0) =
              2 * (((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) -
                2 * ((4 * (m : ℤ) - 3) * (d : ℤ) - 1) * (3 * (m : ℤ) - 1) := by
            unfold m21Slack; rw [qp_cast hm (by omega)]
            simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
              List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
            push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]; ring
          set Qp : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
          have hQp_lb : 13 * (d : ℤ) - 1 ≤ Qp := by nlinarith only [hmZ, hdZ]
          have hQp_pos : 0 < Qp := by linarith only [hQp_lb, hdZ]
          have hsZ : 3 * (m : ℤ) - 2 ≤ (B2.sum : ℤ) := by
            have hnat : ((3 * m - 2 : ℕ) : ℤ) ≤ (B2.sum : ℤ) := Nat.cast_le.mpr (by omega)
            rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
          have hlZ : (B2.length : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2_len_le
          have hB2_sl : m21Slack m d B2 = (Qp * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * (B2.sum : ℤ) -
              2 * Qp * (B2.length : ℤ) := by unfold m21Slack; rw [qp_cast hm (by omega)]
          have hc_pos : 0 ≤ Qp * (3 * (m : ℤ) - 4) - 2 * (d : ℤ) := by nlinarith only [hmZ, hdZ, hQp_lb]
          have hpair := m21Slack_after_sm2_pair hm hd (by omega : 3 * m - 2 ≤ B2.sum) hB2_len_le
            (Z2 := []) (by simp) (by simp)
          rcases hR2_cases with rfl | ⟨hZ2ne, u2, t2, hR2eq, hu2_pos⟩
          · have hZ2nil : Z2 = [] := by
              cases Z2 with
              | nil => rfl
              | cons z0 zs =>
                exfalso
                obtain ⟨init, y, hy, _⟩ := hwin.last_partial
                obtain ⟨_, ⟨zs', hzs'⟩⟩ := ChainC.zeros_forms (List.cons_ne_nil z0 zs) hZ2
                have h1 : (pre_d ++ [2] ++ Z ++ B2 ++ zs') ++ [0] = init ++ [y] := by
                  rw [hBZR, hR2, List.append_nil, hzs'] at hy
                  simpa [List.append_assoc] using hy
                have := ChainC.last_eq_of_concat_eq h1; omega
            subst hZ2nil
            have hplb := hpost_lb Lpost hpost0 hpostlen
            have hpair1 : 2 * Qp * (3 * (m : ℤ) - 4) + 2 * Qp + 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) ≤
                m21Slack m d (2 :: List.replicate (3 * m - 2) 0) + m21Slack m d B2 - 2 * Qp * (3 * (m : ℤ) - 2) :=
              hpair.1
            rw [hW_eq, hR2, List.append_nil, List.append_nil, m21Slack_append,
              show [2] ++ Z = 2 :: List.replicate (3 * m - 2) 0 by rw [hZrep, hz2, hs_eq]; rfl]
            rcases htail_cases hv htail with hstd | ⟨hne1, hne2, hz2m1⟩
            · have ht_feas : -psi r0 k1 st ≤ rc m d (zcnt + 1) := seam_tail_feasible hm hk hr hv hstd
              have hrc_eq : 2 * rc m d (zcnt + 1) = 2 * Qp - 4 * (d : ℤ) - 4 * (d : ℤ) * (zcnt : ℤ) := by
                unfold rc; push_cast; ring
              have hpos3m : 0 ≤ 2 * Qp * (3 * (m : ℤ) - 2) := by nlinarith only [hQp_pos, hmZ]
              have hmd_pos : 0 ≤ 8 * (m : ℤ) * (d : ℤ) := by nlinarith only [hmZ, hdZ]
              linarith only [hpair1, hrc_eq, ht_feas, hplb, hdZ, hmZ, hpos3m, hmd_pos]
            · subst hz2m1
              have hpsi_ge : (d : ℤ) + 1 ≤ psi r0 k1 st := psi_non_B2_ge hk hr hne1 hne2 hv
              have hzZ : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
              rw [hzZ]
              have hpos3m : 0 ≤ 2 * Qp * (3 * (m : ℤ) - 2) := by nlinarith only [hQp_pos, hmZ]
              linarith only [hpair1, hplb, hpsi_ge, hQp_pos, hdZ, hpos3m]
          · obtain ⟨LB2Z2, LR2, hLR_eq', hLB2Z2_map, hLR2_map⟩ :=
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
              ⟨(Lpre ++ LBZ ++ LB2Z2).map (fun P => s - P.length), by simp⟩ trivial trivial
              (seamTailOK_zero .B2) hpost0 hpostlen (pre_d ++ ([2] ++ Z ++ (B2 ++ Z2))) R2 hLR2_map.symm
              (by simpa [hBZR, hR2, List.append_assoc] using hwin) hpre_r2
              ⟨u2, t2, hR2eq, hu2_pos⟩
              (fun A Z' B' h1 h2 => hrun_next (B2 ++ Z2 ++ A) Z' B' (by rw [hR2, h1]; simp [List.append_assoc]) h2)
            have hpair2 := (m21Slack_after_sm2_pair hm hd (by omega : 3 * m - 2 ≤ B2.sum) hB2_len_le
              hZ2 (by omega : Z2.length ≤ 3 * m - 2)).2
            have hpsiB2 : psi r0 k1 .B2 = 7 * (d : ℤ) + 1 := rfl
            simp only [Nat.cast_zero, mul_zero, zero_add] at hih
            rw [hW_eq, hR2,
              show [2] ++ Z ++ (B2 ++ Z2 ++ R2) = ([2] ++ Z ++ (B2 ++ Z2)) ++ R2 by simp [List.append_assoc],
              m21Slack_append, m21Slack_append m d ([2] ++ Z) (B2 ++ Z2), m21Slack_append m d B2 Z2,
              show [2] ++ Z = 2 :: List.replicate (3 * m - 2) 0 by rw [hZrep, hz2, hs_eq]; rfl]
            rcases htail_cases hv htail with hstd | ⟨hne1, hne2, hz2m1⟩
            · have ht_feas : -psi r0 k1 st ≤ rc m d (zcnt + 1) := seam_tail_feasible hm hk hr hv hstd
              have hrc_eq : 2 * rc m d (zcnt + 1) = 2 * Qp - 4 * (d : ℤ) - 4 * (d : ℤ) * (zcnt : ℤ) := by
                unfold rc; push_cast; ring
              have h8md : 14 * (d : ℤ) + 2 ≤ 8 * (m : ℤ) * (d : ℤ) + 8 * (d : ℤ) := by nlinarith only [hmZ, hdZ]
              linarith only [hpair2, hih, hrc_eq, ht_feas, hpsiB2, h8md, hdZ]
            · subst hz2m1
              have hpsi_ge : (d : ℤ) + 1 ≤ psi r0 k1 st := psi_non_B2_ge hk hr hne1 hne2 hv
              have hzZ : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
              rw [hzZ]
              linarith only [hpair2, hih, hpsi_ge, hpsiB2, hQp_pos, hdZ]
      · exact hreset_do
          (m21Slack_reset_chunk hm hd hZ (by omega) (Or.inl hbig))
          (m21Slack_reset_z2m1 hm hd hZ (by omega) (Or.inl ⟨hbig.2, hbig.1⟩))

/-! ## 4. Unconditional Milestone 1B Headlines (`n = 21 * q + 13`, ALL `q ≥ 1`) -/

/-- Discharges `SandwichedHStatement (21 * q + 13) (2 * d) (2 * qp + 2 * (7 * d + 1)) qp`
unconditionally for ALL `q ≥ 1` (zero external hypotheses!). -/
theorem sandwichedH_mod21_r4 {q : ℕ} (hq : 1 ≤ q) :
    let m := thm1M q
    let d := thm1DR8 q
    let qp := (4 * m - 3) * d - 1
    SandwichedHStatement (21 * q + 13) (2 * d) (2 * qp + 2 * (7 * d + 1)) qp := by
  intro m d qp
  have hm : 4 ≤ m := by unfold m thm1M; omega
  have hd_eq : d = (9 * q + 5) * (12 * q + 7) + (3 * q + 1) - 1 := by
    have hpos : 1 ≤ (9 * q + 5) * (12 * q + 7) + (3 * q + 1) := by omega
    unfold d thm1DR8
    have : (108 * q * q + 126 * q + 35 : ℤ) =
        (((9 * q + 5) * (12 * q + 7) + (3 * q + 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    exact_mod_cast this
  have hd : 1 ≤ d := by omega
  apply sandwichedHStatement_of_bounded (by omega : 5 ≤ 21 * q + 13)
  intro p hp chain R W R' hM _ hRlen _ hR'len hR hR' hwin
  obtain ⟨L, hsym, hdef⟩ := exists_symChain_of_chain (by omega : 4 ≤ 21 * q + 13) hp chain
  have hL_map : L.map (fun P => (21 * q + 12) - P.length) = (R ++ W) ++ R' := by
    have : (fun P : List (List ℕ) => 21 * q + 13 - 1 - P.length) =
        (fun P => (21 * q + 12) - P.length) := by funext P; simp
    rw [this] at hdef; rw [hdef, hM, List.append_assoc]
  obtain ⟨LRW, Lpost, hL_eq1, hLRW_map, hLpost_map⟩ := List.map_eq_append_iff.mp hL_map
  obtain ⟨Lpre, Lrem, hLRW_eq, _, hLrem_map⟩ := List.map_eq_append_iff.mp hLRW_map
  have hsym' : IsSymChain (21 * q + 13) (Lpre ++ Lrem ++ Lpost) := by
    rw [← hLRW_eq, ← hL_eq1]; exact hsym
  have hrun : ∀ A Z B, W = A ++ Z ++ B → (∀ u ∈ Z, u = 0) → Z.length ≤ 21 * q + 12 - 2 := by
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
            rw [hW, hB, List.append_nil,
              show A ++ (z0 :: zs) ++ B0 = A ++ ((z0 :: zs) ++ B0) by simp [List.append_assoc], hys]
            simp [List.append_assoc]
          exact h2.symm.trans hy
        have := ChainC.last_eq_of_concat_eq h1; omega
      · have hle := chain_run_right_le (by omega : 5 ≤ 21 * q + 13) hp chain
          (R ++ A) ((z0 :: zs) ++ B0) x (B1' ++ R')
          (by rw [hM, hW, hB]; simp [List.append_assoc]) hZB0 (Nat.pos_of_ne_zero hx)
        simp only [List.length_append] at hle; omega
  have hLpost_len : Lpost.length ≤ 21 * q + 12 - 2 := by
    have := congrArg List.length hLpost_map; simp at this; omega
  have hsl := mod21_walk_slack hq Lrem.length Lpre Lrem Lpost .B2 [] 0 rfl hsym'
    ⟨Lpre.map (fun P => (21 * q + 12) - P.length), by simp⟩ trivial trivial (seamTailOK_zero .B2)
    (by rw [hLpost_map]; exact hR') hLpost_len
    [] W hLrem_map.symm (by simpa using hwin) (Or.inl rfl) hwin.first_partial hrun
  have hsb : SandwichedBound (3 * m + 1) (2 * d)
      (2 * ((4 * m - 3) * d - 1) + 2 * (7 * d + 1))
      ((4 * m - 3) * d - 1) (R ++ W ++ R') := by
    rw [sandwichedBound_iff_int (by omega)]
    have hqp := qp_cast hm hd
    let Q : ℤ := (4 * (m : ℤ) - 3) * (d : ℤ) - 1
    have hQ_nn : 0 ≤ Q := by
      have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      dsimp only [Q]; nlinarith only [hmZ, hdZ]
    have hRlenZ : (R.length : ℤ) ≤ 3 * (m : ℤ) - 2 := by
      have hnat : (R.length : ℤ) ≤ ((3 * m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr (by unfold m thm1M at *; omega)
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
    have hR_lb : 2 * Q * (R.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 2) := by nlinarith only [hRlenZ, hQ_nn]
    have hsum_cast : (List.map (Nat.cast (R := ℤ)) (R ++ W ++ R')).sum = ((R ++ W ++ R').sum : ℤ) := by
      have : ∀ l : List ℕ, (l.map (Nat.cast (R := ℤ))).sum = (l.sum : ℤ) := fun l => by
        induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
      exact this _
    have hm_eq : 7 * q + 4 = m := by unfold m thm1M; omega
    have hLp_eq : Lpost.map (fun P => 21 * q + 12 - P.length) = R' := hLpost_map
    have hsl' : 2 * Q * (3 * (m : ℤ) - 4) - 2 * (7 * (d : ℤ) + 1) - 2 * Q * (3 * (m : ℤ) - 2) ≤
        m21Slack m d W + m21Slack m d R' := by
      rw [← hd_eq, hm_eq, hLp_eq] at hsl
      dsimp only [Mod21SeamPotential.psi] at hsl
      rw [← hd_eq] at hsl
      simp only [Nat.cast_zero, mul_zero, zero_add] at hsl
      exact hsl
    have htot : m21Slack m d (R ++ W ++ R') = m21Slack m d R + m21Slack m d W + m21Slack m d R' := by
      rw [m21Slack_append, m21Slack_append]
    rw [m21Slack_zeros hm hd R hR] at htot
    change m21Slack m d (R ++ W ++ R') = -2 * Q * (R.length : ℤ) + m21Slack m d W + m21Slack m d R' at htot
    conv_lhs at htot => unfold m21Slack; rw [hqp]
    change (Q * (3 * (m : ℤ) - 2) - 2 * (d : ℤ)) * ((R ++ W ++ R').sum : ℤ) - 2 * Q * ((R ++ W ++ R').length : ℤ) =
      -2 * Q * (R.length : ℤ) + m21Slack m d W + m21Slack m d R' at htot
    push_cast [hqp]
    rw [hsum_cast, show 3 * (m : ℤ) + 1 - 3 = 3 * (m : ℤ) - 2 by ring,
      show 3 * (m : ℤ) + 1 - 2 = 3 * (m : ℤ) - 1 by ring]
    linarith only [htot, hsl', hR_lb]
  have hn_eq : 3 * m + 1 = 21 * q + 13 := by unfold m thm1M; omega
  simpa only [hn_eq, qp] using hsb

/-- **Unconditional `boundC` lower bound** for ALL `q ≥ 1` (`n = 21 * q + 13`). -/
theorem unconditional_mod21_r4_boundC {q : ℕ} (hq : 1 ≤ q)
    (w : Almanac.Word (21 * q + 13)) (hw : Almanac.IsSuperpermutation (21 * q + 13) w) :
    let m := thm1M q
    let d := thm1DR8 q
    let qp := (4 * m - 3) * d - 1
    boundC (21 * q + 13) (2 * d) (2 * qp + 2 * (7 * d + 1)) qp ≤ w.length :=
  almanac_length_ge_boundC_sandwiched (by omega)
    (conditionsC_mod21_r4_thm4 hq) (sandwichedH_mod21_r4 hq) w hw

/-- **Milestone 1B (`unconditional_mod21_r4_thm4LB`)**: 100% unconditional
`Almanac.IsSuperpermutation (21 * q + 13)` lower bound matching `ParametricMod21.thm4LB`
verbatim (`d = 108q² + 126q + 35 < 2R_0 - 2`) for ALL `q ≥ 1`! -/
theorem unconditional_mod21_r4_thm4LB :
    ∀ q : ℕ, 1 ≤ q → ∀ w : Almanac.Word (21 * q + 13),
      Almanac.IsSuperpermutation (21 * q + 13) w →
      thm4LB (21 * q + 13) (thm1DR8 q) ≤ (w.length : ℤ) := by
  intro q hq w hw
  rw [thm4LB_eq_boundC_mod21_r4 hq]
  exact_mod_cast unconditional_mod21_r4_boundC hq w hw

/-- **Strict universal dominance over Bucciotti `#65`** (and hence Jung `#55`, Pantone `#34`,
and Halfar `#9`) on the entire infinite congruence class `n = 21 * q + 13` (`q ≥ 1`)! -/
theorem unconditional_mod21_r4_strictly_beats_bucciotti65 {q : ℕ} (hq : 1 ≤ q) :
    bucciotti65LB (21 * q + 13) (thm1M q) (thm1R0 q) <
      thm4LB (21 * q + 13) (thm1DR8 q) ∧
    (∀ w : Almanac.Word (21 * q + 13), Almanac.IsSuperpermutation (21 * q + 13) w →
      thm4LB (21 * q + 13) (thm1DR8 q) ≤ (w.length : ℤ)) :=
  ⟨thm4LB_strictly_beats_bucciotti65 hq, unconditional_mod21_r4_thm4LB q hq⟩

end Superperm.Asymptotic.UnconditionalMod21Beyond65
