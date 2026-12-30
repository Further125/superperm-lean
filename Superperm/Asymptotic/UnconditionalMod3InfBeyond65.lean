import Superperm.Asymptotic.Mod0Collisions
import Superperm.Asymptotic.Mod0Potential
import Superperm.Asymptotic.UnconditionalMod1Beyond65

/-!
# Unconditional Pure-Kernel Beyond-`#65` Theorem for ALL `n = 3 * k ≥ 15` (`k ≥ 5`, 1/3 of ALL Integers!)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

For EVERY `k ≥ 5` (`m := k - 1 ≥ 4`, `s := 3 * m + 2 = 3 * k - 1 ≥ 14`, `n = 3 * k = 3 * m + 3 ≥ 15`),
with `R := m0Order m`, `q := qMod0 m R = (4 * m^2 + 5 * m - 3) * R - 1`, `cn := 2 * R`,
`top := topMod0 m R = (m + 9) * R + 4`, `bn := bnMod0 m R = 2 * q + 2 * top`:
1. Discharges `SandwichedHStatement (3 * m + 3) (2 * R) (bnMod0 m R) (qMod0 m R)` unconditionally
   directly from `IsSymChain (3 * m + 3)` using the 12-constructor `Mod0State` automaton and the
   9 universal collision theorems of `Mod0Collisions`.
2. Proves the **100% unconditional** headline theorems starting directly from
   `Almanac.IsSuperpermutation (3 * k) w`:
   - `unconditional_mod3_0_boundC`
   - `unconditional_mod3_0_beyond65`: `boundCMod0 (k - 1) ≤ w.length` AND
     `halfar9Mod0LB (k - 1) ≤ pantone34Mod0LB (k - 1) ≤ bucciotti65Mod0LB (k - 1) < boundCMod0 (k - 1)`!
-/

namespace Superperm.Asymptotic.UnconditionalMod3InfBeyond65

open SuperpermLowerBounds Hunter
open Superperm.Asymptotic.SandwichedCapacity Superperm.Asymptotic.ModelChainMacro
open Superperm.Asymptotic.ModelChainExtract Superperm.Asymptotic.UnconditionalMod1Beyond65
open Superperm.Asymptotic.Mod0Collisions Superperm.Asymptotic.Mod0Potential

/-! ## 1. Signed Slack Accounting on `n = 3 * m + 3` (`s = 3 * m + 2`) -/

/-- Exact signed slack `(q * (3 * m) - 2 * R) * sum - 2 * q * length`. -/
def m0Slack (m R : ℕ) (D : List ℕ) : ℤ :=
  ((qMod0 m R : ℤ) * (3 * (m : ℤ)) - 2 * (R : ℤ)) * (D.sum : ℤ) -
    2 * (qMod0 m R : ℤ) * (D.length : ℤ)

theorem m0Slack_append (m R : ℕ) (A B : List ℕ) :
    m0Slack m R (A ++ B) = m0Slack m R A + m0Slack m R B := by
  unfold m0Slack
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  ring

theorem m0Slack_zeroCell {m R : ℕ} (hm : 4 ≤ m) :
    m0Slack m R (zeroCellDef (3 * m + 2)) = -4 * (R : ℤ) := by
  unfold m0Slack zeroCellDef
  simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
    List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [show 3 * m + 2 - 3 = 3 * m - 1 by omega]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * m)]
  ring

theorem m0Slack_oneCell {m R : ℕ} (hm : 4 ≤ m) (hR : 1 ≤ R) :
    m0Slack m R (oneCellDef (3 * m + 2)) = 2 * rc m R 1 := by
  unfold m0Slack oneCellDef rc
  rw [qMod0_cast hm hR]
  simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
    List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [show 3 * m + 2 - 4 = 3 * m - 2 by omega]
  push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]
  ring

theorem m0Slack_two {m R : ℕ} (hm : 4 ≤ m) (hR : 1 ≤ R) :
    m0Slack m R [2] =
      2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) + 2 * rc m R 1 := by
  unfold m0Slack rc
  rw [qMod0_cast hm hR]
  simp only [List.sum_singleton, List.length_singleton, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem m0Slack_zeros (m R : ℕ) (Z : List ℕ) (hZ : ∀ u ∈ Z, u = 0) :
    m0Slack m R Z = -2 * (qMod0 m R : ℤ) * (Z.length : ℤ) := by
  unfold m0Slack
  rw [ChainC.sum_eq_zero_of_zeros Z hZ]
  push_cast; ring

theorem m0Slack_reset_chunk {m R : ℕ} (hm : 4 ≤ m) (hR : 3 ≤ R) {B Z : List ℕ}
    (hZ : ∀ u ∈ Z, u = 0) (hZlen : Z.length ≤ 3 * m)
    (hbig : (3 ≤ B.sum ∧ B.length < B.sum) ∨ (B = [2] ∧ Z.length ≤ 3 * m - 3)) :
    2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) ≤ m0Slack m R (B ++ Z) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hqZ := qMod0_cast hm (by omega : 1 ≤ R)
  have hpZ : (pOrd0 m : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) + 1 := by
    unfold pOrd0; push_cast; ring
  let Q : ℤ := (qMod0 m R : ℤ)
  have hT_ge : 81 ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith only [hmZ]
  have hQ_lb : 81 * (R : ℤ) - 1 ≤ Q := by
    change 81 * (R : ℤ) - 1 ≤ (qMod0 m R : ℤ)
    rw [hqZ]; have := mul_le_mul_of_nonneg_right hT_ge (by linarith : (0 : ℤ) ≤ (R : ℤ)); linarith
  have hQ_pos : 0 < Q := by linarith
  have h4Q : 2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) ≤ 4 * Q - 4 * (R : ℤ) := by
    change 2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) ≤ 4 * (qMod0 m R : ℤ) - 4 * (R : ℤ)
    unfold topMod0Z; rw [hpZ, hqZ]
    have hlin : 12 ≤ 8 * (m : ℤ) * (m : ℤ) + 6 * (m : ℤ) - 38 := by nlinarith only [hmZ]
    have hmul := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℤ) ≤ (R : ℤ))
    linarith
  rw [m0Slack_append, m0Slack_zeros m R Z hZ]
  rcases hbig with ⟨hs3, hlt⟩ | ⟨rfl, hz3⟩
  · have hsZ : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hs3
    have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
    have hZlenZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) := by exact_mod_cast hZlen
    have hB_sl : m0Slack m R B = (Q * (3 * (m : ℤ)) - 2 * (R : ℤ)) * (B.sum : ℤ) -
        2 * Q * (B.length : ℤ) := rfl
    rw [hB_sl]
    have hc1 : 0 ≤ Q * (3 * (m : ℤ) - 2) - 2 * (R : ℤ) := by nlinarith only [hmZ, hRZ, hQ_lb]
    have h1 : 2 * Q * (B.length : ℤ) ≤ 2 * Q * ((B.sum : ℤ) - 1) := by nlinarith only [hQ_pos, hlZ]
    have h2 : 2 * Q * (Z.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ)) := by nlinarith only [hQ_pos, hZlenZ]
    have h3 : 4 * Q - 4 * (R : ℤ) ≤ Q * (3 * (m : ℤ) - 4) - 6 * (R : ℤ) := by nlinarith only [hmZ, hRZ, hQ_lb]
    nlinarith only [h4Q, hc1, h1, h2, h3, hsZ]
  · rw [m0Slack_two hm (by omega)]
    have hzZ : (Z.length : ℤ) ≤ 3 * (m : ℤ) - 3 := by
      have hnat : (Z.length : ℤ) ≤ ((3 * m - 3 : ℕ) : ℤ) := Nat.cast_le.mpr hz3
      rw [Nat.cast_sub (by omega : 3 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
    have hrc1 : 2 * rc m R 1 = 2 * Q - 4 * (R : ℤ) := by
      change 2 * rc m R 1 = 2 * (qMod0 m R : ℤ) - 4 * (R : ℤ)
      unfold rc; rw [hqZ]; ring
    rw [hrc1]
    have h2 : 2 * Q * (Z.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ) - 3) := by nlinarith only [hQ_pos, hzZ]
    linarith only [h4Q, h2]

theorem m0Slack_after_big_pair {m R : ℕ} (hm : 4 ≤ m) (hR : 3 ≤ R) {B2 Z2 : List ℕ}
    (hB2sum : 3 * m - 1 ≤ B2.sum) (hB2len : B2.length ≤ B2.sum)
    (hZ2 : ∀ u ∈ Z2, u = 0) (hZ2len : Z2.length ≤ 3 * m) :
    2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) + 2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) +
      4 * (qMod0 m R : ℤ) + 4 * (R : ℤ) ≤
      m0Slack m R B2 + m0Slack m R Z2 := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hqZ := qMod0_cast hm (by omega : 1 ≤ R)
  have hpZ : (pOrd0 m : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) + 1 := by
    unfold pOrd0; push_cast; ring
  let Q : ℤ := (qMod0 m R : ℤ)
  have hT_ge : 81 ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith only [hmZ]
  have hQ_lb : 81 * (R : ℤ) - 1 ≤ Q := by
    change 81 * (R : ℤ) - 1 ≤ (qMod0 m R : ℤ)
    rw [hqZ]; have := mul_le_mul_of_nonneg_right hT_ge (by linarith : (0 : ℤ) ≤ (R : ℤ)); linarith
  have hQ_pos : 0 < Q := by linarith
  have h4Q : 2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) + 4 * (R : ℤ) ≤ 4 * Q := by
    change 2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) + 4 * (R : ℤ) ≤ 4 * (qMod0 m R : ℤ)
    unfold topMod0Z; rw [hpZ, hqZ]
    have hlin : 12 ≤ 8 * (m : ℤ) * (m : ℤ) + 6 * (m : ℤ) - 38 := by nlinarith only [hmZ]
    have hmul := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℤ) ≤ (R : ℤ))
    linarith
  have hB2sZ : 3 * (m : ℤ) - 1 ≤ (B2.sum : ℤ) := by
    have hnat : ((3 * m - 1 : ℕ) : ℤ) ≤ (B2.sum : ℤ) := Nat.cast_le.mpr hB2sum
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat] at hnat; exact hnat
  have hB2lZ : (B2.length : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2len
  have hZ2lZ : (Z2.length : ℤ) ≤ 3 * (m : ℤ) := by exact_mod_cast hZ2len
  have hB2_sl : m0Slack m R B2 = (Q * (3 * (m : ℤ)) - 2 * (R : ℤ)) * (B2.sum : ℤ) -
      2 * Q * (B2.length : ℤ) := rfl
  rw [hB2_sl, m0Slack_zeros m R Z2 hZ2]
  have hc : 0 ≤ Q * (3 * (m : ℤ) - 2) - 2 * (R : ℤ) := by nlinarith only [hmZ, hRZ, hQ_lb]
  have h1 : 2 * Q * (B2.length : ℤ) ≤ 2 * Q * (B2.sum : ℤ) := by nlinarith only [hQ_pos, hB2lZ]
  have h2 : 2 * Q * (Z2.length : ℤ) ≤ 2 * Q * (3 * (m : ℤ)) := by nlinarith only [hQ_pos, hZ2lZ]
  have h3 : (Q * (3 * (m : ℤ) - 2) - 2 * (R : ℤ)) * (3 * (m : ℤ) - 1) ≤
      (Q * (3 * (m : ℤ) - 2) - 2 * (R : ℤ)) * (B2.sum : ℤ) := by nlinarith only [hc, hB2sZ]
  have hQR : 2 * (R : ℤ) * (3 * (m : ℤ) - 1) ≤ Q := by
    change 2 * (R : ℤ) * (3 * (m : ℤ) - 1) ≤ (qMod0 m R : ℤ)
    rw [hqZ]
    have hlin : 6 * (m : ℤ) ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith only [hmZ]
    have hmul := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℤ) ≤ (R : ℤ))
    nlinarith only [hmul, hRZ]
  have hpoly : 12 * (m : ℤ) + 5 ≤ 9 * (m : ℤ) * (m : ℤ) - 9 * (m : ℤ) + 2 := by nlinarith only [hmZ]
  have hmul : Q * (12 * (m : ℤ) + 5) ≤ Q * (9 * (m : ℤ) * (m : ℤ) - 9 * (m : ℤ) + 2) :=
    mul_le_mul_of_nonneg_left hpoly hQ_pos.le
  nlinarith only [h4Q, h1, h2, h3, hQR, hmul]

/-! ## 2. Exact `Mod0StateOK` History Invariant & Pure Cycle Lemmas -/

def Mod0StateOK (m : ℕ) : Mod0State → List CellSpec → Prop
  | .B2, _ => True
  | .PLeM1, hist => ∃ p, hist = p ++ [.z1]
  | .PLeM2, hist => ∃ p, hist = p ++ [.z0, .z1]
  | .Flg1, hist =>
      ∃ p, hist = p ++ List.replicate (m + 1) .z0 ++ [.z1] ++ List.replicate (b0 m - 1) .z0 ++ [.z1]
  | .Flg2, hist =>
      ∃ p, hist = p ++ List.replicate (lo0 m + 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1]
  | .Flg3, hist =>
      ∃ p, hist = p ++ [.z0, .z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1]
  | .BOrBp1, hist => ∃ p, hist = p ++ List.replicate (lo0 m + 1) .z0 ++ [.z1]
  | .Lo, hist => ∃ p, hist = p ++ List.replicate (lo0 m - 1) .z0 ++ [.z1]
  | .LoP1, hist => ∃ p, hist = p ++ List.replicate (lo0 m) .z0 ++ [.z1]
  | .HiMid, hist => ∃ p, hist = p ++ List.replicate (lo0 m + 1) .z0 ++ [.z1]
  | .Other, hist => ∃ p, hist = p ++ List.replicate (m + 1) .z0 ++ [.z1]
  | .Pure len true, hist =>
      if len % 2 = 0 then
        ∃ p, hist = p ++ (List.replicate (len / 2) (runC0 m ++ runA0 m)).flatten
      else
        ∃ p, hist = p ++ runA0 m ++ (List.replicate (len / 2) (runC0 m ++ runA0 m)).flatten
  | .Pure len false, hist =>
      if len % 2 = 0 then
        ∃ p, hist = p ++ (List.replicate (len / 2) (runA0 m ++ runC0 m)).flatten
      else
        ∃ p, hist = p ++ runC0 m ++ (List.replicate (len / 2) (runA0 m ++ runC0 m)).flatten

private theorem rep_z0_split {a b : ℕ} (h : b ≤ a) :
    List.replicate a CellSpec.z0 = List.replicate (a - b) .z0 ++ List.replicate b .z0 := by
  rw [← List.replicate_add, Nat.sub_add_cancel h]

private theorem flatten_rep_succ_end {α : Type} (n : ℕ) (x : List α) :
    (List.replicate (n + 1) x).flatten = (List.replicate n x).flatten ++ x := by
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

private theorem flatten_shift_AC (m k : ℕ) :
    runA0 m ++ (List.replicate k (runC0 m ++ runA0 m)).flatten ++ runC0 m =
      (List.replicate (k + 1) (runA0 m ++ runC0 m)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [flatten_rep_succ_end k, flatten_rep_succ_end (k + 1)]
    calc runA0 m ++ ((List.replicate k (runC0 m ++ runA0 m)).flatten ++ (runC0 m ++ runA0 m)) ++ runC0 m
        = (runA0 m ++ (List.replicate k (runC0 m ++ runA0 m)).flatten ++ runC0 m) ++ (runA0 m ++ runC0 m) := by
          simp [List.append_assoc]
      _ = (List.replicate (k + 1) (runA0 m ++ runC0 m)).flatten ++ (runA0 m ++ runC0 m) := by rw [ih]

private theorem flatten_shift_CA (m k : ℕ) :
    runC0 m ++ (List.replicate k (runA0 m ++ runC0 m)).flatten ++ runA0 m =
      (List.replicate (k + 1) (runC0 m ++ runA0 m)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [flatten_rep_succ_end k, flatten_rep_succ_end (k + 1)]
    calc runC0 m ++ ((List.replicate k (runA0 m ++ runC0 m)).flatten ++ (runA0 m ++ runC0 m)) ++ runA0 m
        = (runC0 m ++ (List.replicate k (runA0 m ++ runC0 m)).flatten ++ runA0 m) ++ (runC0 m ++ runA0 m) := by
          simp [List.append_assoc]
      _ = (List.replicate (k + 1) (runC0 m ++ runA0 m)).flatten ++ (runC0 m ++ runA0 m) := by rw [ih]

private theorem runA0_ge_suf {m k : ℕ} (hm : 4 ≤ m) (hk : k ≤ a0 m - 1) :
    ∃ r, runA0 m = r ++ List.replicate k .z0 ++ [.z1] := by
  refine ⟨List.replicate (a0 m - 1 - k) .z0, ?_⟩
  unfold runA0; rw [rep_z0_split hk, List.append_assoc]

private theorem runC0_ge_suf {m k : ℕ} (hm : 4 ≤ m) (hk : k ≤ c0 m - 1) :
    ∃ r, runC0 m = r ++ List.replicate k .z0 ++ [.z1] := by
  refine ⟨List.replicate (c0 m - 1 - k) .z0, ?_⟩
  unfold runC0; rw [rep_z0_split hk, List.append_assoc]

theorem Mod0StateOK.ends_z1 {m R : ℕ} {st : Mod0State} {hist : List CellSpec}
    (hm : 4 ≤ m) (hne : st ≠ .B2) (hv : ValidState R st) (hok : Mod0StateOK m st hist) :
    ∃ p, hist = p ++ [.z1] := by
  cases st with
  | B2 => contradiction
  | PLeM1 => exact hok
  | PLeM2 => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ [.z0], by rw [hp]; simp [List.append_assoc]⟩
  | Flg1 => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (m + 1) .z0 ++ [.z1] ++ List.replicate (b0 m - 1) .z0, by rw [hp]⟩
  | Flg2 => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (lo0 m + 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 2) .z0, by rw [hp]⟩
  | Flg3 => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ [.z0, .z1] ++ List.replicate (lo0 m - 2) .z0, by rw [hp]⟩
  | BOrBp1 => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (lo0 m + 1) .z0, by rw [hp]⟩
  | Lo => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (lo0 m - 1) .z0, by rw [hp]⟩
  | LoP1 => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (lo0 m) .z0, by rw [hp]⟩
  | HiMid => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (lo0 m + 1) .z0, by rw [hp]⟩
  | Other => obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (m + 1) .z0, by rw [hp]⟩
  | Pure len lastA =>
    dsimp only [ValidState, Mod0StateOK] at hv hok
    have hp_ge : 45 ≤ pOrd0 m := by unfold pOrd0; nlinarith
    cases lastA with
    | true =>
      by_cases he : len % 2 = 0
      · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
        have hk : 1 ≤ len / 2 := by omega
        obtain ⟨r, hr⟩ := runA0_ge_suf hm (k := 0) (by omega)
        refine ⟨p ++ (List.replicate (len / 2 - 1) (runC0 m ++ runA0 m)).flatten ++ runC0 m ++ r, ?_⟩
        rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end, hr]; simp [List.append_assoc]
      · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
        by_cases hk : 1 ≤ len / 2
        · obtain ⟨r, hr⟩ := runA0_ge_suf hm (k := 0) (by omega)
          refine ⟨p ++ runA0 m ++ (List.replicate (len / 2 - 1) (runC0 m ++ runA0 m)).flatten ++ runC0 m ++ r, ?_⟩
          rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end, hr]; simp [List.append_assoc]
        · obtain ⟨r, hr⟩ := runA0_ge_suf hm (k := 0) (by omega)
          refine ⟨p ++ r, ?_⟩
          rw [hp, show len / 2 = 0 by omega, List.replicate_zero, List.flatten_nil, List.append_nil, hr]; simp [List.append_assoc]
    | false =>
      by_cases he : len % 2 = 0
      · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
        have hk : 1 ≤ len / 2 := by omega
        obtain ⟨r, hr⟩ := runC0_ge_suf hm (k := 0) (by omega)
        refine ⟨p ++ (List.replicate (len / 2 - 1) (runA0 m ++ runC0 m)).flatten ++ runA0 m ++ r, ?_⟩
        rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end, hr]; simp [List.append_assoc]
      · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
        by_cases hk : 1 ≤ len / 2
        · obtain ⟨r, hr⟩ := runC0_ge_suf hm (k := 0) (by omega)
          refine ⟨p ++ runC0 m ++ (List.replicate (len / 2 - 1) (runA0 m ++ runC0 m)).flatten ++ runA0 m ++ r, ?_⟩
          rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end, hr]; simp [List.append_assoc]
        · obtain ⟨r, hr⟩ := runC0_ge_suf hm (k := 0) (by omega)
          refine ⟨p ++ r, ?_⟩
          rw [hp, show len / 2 = 0 by omega, List.replicate_zero, List.flatten_nil, List.append_nil, hr]; simp [List.append_assoc]

theorem Mod0StateOK.ends_ge {m R : ℕ} {st : Mod0State} {hist : List CellSpec}
    (hm : 4 ≤ m) (hv : ValidState R st) (hok : Mod0StateOK m st hist) :
    (pGe2 st = true → ∃ p, hist = p ++ [.z0, .z1]) ∧
    (pGeMp2 st = true → ∃ p, hist = p ++ List.replicate (m + 1) .z0 ++ [.z1]) ∧
    (pGeLo st = true → ∃ p, hist = p ++ List.replicate (lo0 m - 1) .z0 ++ [.z1]) ∧
    (pGeLoP1 st = true → ∃ p, hist = p ++ List.replicate (lo0 m) .z0 ++ [.z1]) ∧
    (pGeLoP2 st = true → ∃ p, hist = p ++ List.replicate (lo0 m + 1) .z0 ++ [.z1]) := by
  have hp_ord : m + 1 ≤ c0 m - 1 ∧ c0 m - 1 ≤ lo0 m - 2 ∧ lo0 m - 2 ≤ lo0 m - 1 ∧
      lo0 m + 1 ≤ a0 m - 1 ∧ a0 m - 1 ≤ b0 m - 1 ∧ 1 ≤ m + 1 ∧ 1 ≤ lo0 m - 2 := by
    have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
    have hm2 : 16 ≤ m * m := by nlinarith
    unfold c0 a0 b0 lo0; rw [hp_eq]; omega
  have lift : ∀ {a b : ℕ}, b ≤ a → (∃ p, hist = p ++ List.replicate a .z0 ++ [.z1]) →
      ∃ p, hist = p ++ List.replicate b .z0 ++ [.z1] := fun {a b} hba ⟨p, hp⟩ =>
    ⟨p ++ List.replicate (a - b) .z0, by rw [hp, rep_z0_split hba]; simp [List.append_assoc]⟩
  have lift1 : ∀ {a : ℕ}, 1 ≤ a → (∃ p, hist = p ++ List.replicate a .z0 ++ [.z1]) →
      ∃ p, hist = p ++ [.z0, .z1] := fun ha h => by
    obtain ⟨p, hp⟩ := lift ha h; exact ⟨p, by simpa [List.append_assoc] using hp⟩
  cases st with
  | B2 => simp [pGe2, pGeMp2, pGeLo, pGeLoP1, pGeLoP2]
  | PLeM1 => simp [pGe2, pGeMp2, pGeLo, pGeLoP1, pGeLoP2]
  | PLeM2 => exact ⟨fun _ => hok, by simp [pGeMp2], by simp [pGeLo], by simp [pGeLoP1], by simp [pGeLoP2]⟩
  | Flg1 =>
    have hb : ∃ p, hist = p ++ List.replicate (b0 m - 1) .z0 ++ [.z1] := by
      obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (m + 1) .z0 ++ [.z1], by rw [hp]⟩
    exact ⟨fun _ => lift1 (by omega) hb, fun _ => lift (by omega) hb, by simp [pGeLo], by simp [pGeLoP1], by simp [pGeLoP2]⟩
  | Flg2 =>
    have hl : ∃ p, hist = p ++ List.replicate (lo0 m - 2) .z0 ++ [.z1] := by
      obtain ⟨p, hp⟩ := hok; exact ⟨p ++ List.replicate (lo0 m + 1) .z0 ++ [.z1], by rw [hp]⟩
    exact ⟨fun _ => lift1 (by omega) hl, fun _ => lift (by omega) hl, by simp [pGeLo], by simp [pGeLoP1], by simp [pGeLoP2]⟩
  | Flg3 =>
    have hl : ∃ p, hist = p ++ List.replicate (lo0 m - 2) .z0 ++ [.z1] := by
      obtain ⟨p, hp⟩ := hok; exact ⟨p ++ [.z0, .z1], by rw [hp]⟩
    exact ⟨fun _ => lift1 (by omega) hl, fun _ => lift (by omega) hl, by simp [pGeLo], by simp [pGeLoP1], by simp [pGeLoP2]⟩
  | BOrBp1 =>
    exact ⟨fun _ => lift1 (by omega) hok, fun _ => lift (by omega) hok, fun _ => lift (by omega) hok,
      fun _ => lift (by omega) hok, fun _ => hok⟩
  | Lo =>
    exact ⟨fun _ => lift1 (by omega) hok, fun _ => lift (by omega) hok, fun _ => hok,
      by simp [pGeLoP1], by simp [pGeLoP2]⟩
  | LoP1 =>
    exact ⟨fun _ => lift1 (by omega) hok, fun _ => lift (by omega) hok, fun _ => lift (by omega) hok,
      fun _ => hok, by simp [pGeLoP2]⟩
  | HiMid =>
    exact ⟨fun _ => lift1 (by omega) hok, fun _ => lift (by omega) hok, fun _ => lift (by omega) hok,
      fun _ => lift (by omega) hok, fun _ => hok⟩
  | Other =>
    exact ⟨fun _ => lift1 (by omega) hok, fun _ => hok, by simp [pGeLo], by simp [pGeLoP1], by simp [pGeLoP2]⟩
  | Pure len lastA =>
    dsimp only [ValidState, Mod0StateOK] at hv hok
    cases lastA with
    | true =>
      have ha : ∃ p, hist = p ++ List.replicate (a0 m - 1) .z0 ++ [.z1] := by
        by_cases he : len % 2 = 0
        · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
          refine ⟨p ++ (List.replicate (len / 2 - 1) (runC0 m ++ runA0 m)).flatten ++ runC0 m, ?_⟩
          rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end]; unfold runA0; simp [List.append_assoc]
        · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
          by_cases hk : 1 ≤ len / 2
          · refine ⟨p ++ runA0 m ++ (List.replicate (len / 2 - 1) (runC0 m ++ runA0 m)).flatten ++ runC0 m, ?_⟩
            rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end]; unfold runA0; simp [List.append_assoc]
          · refine ⟨p, ?_⟩
            rw [hp, show len / 2 = 0 by omega, List.replicate_zero, List.flatten_nil, List.append_nil]; unfold runA0; simp [List.append_assoc]
      exact ⟨fun _ => lift1 (by omega) ha, fun _ => lift (by omega) ha, fun _ => lift (by omega) ha,
        fun _ => lift (by omega) ha, fun _ => lift (by omega) ha⟩
    | false =>
      have hc : ∃ p, hist = p ++ List.replicate (c0 m - 1) .z0 ++ [.z1] := by
        by_cases he : len % 2 = 0
        · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
          refine ⟨p ++ (List.replicate (len / 2 - 1) (runA0 m ++ runC0 m)).flatten ++ runA0 m, ?_⟩
          rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end]; unfold runC0; simp [List.append_assoc]
        · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
          by_cases hk : 1 ≤ len / 2
          · refine ⟨p ++ runC0 m ++ (List.replicate (len / 2 - 1) (runA0 m ++ runC0 m)).flatten ++ runA0 m, ?_⟩
            rw [hp, show len / 2 = (len / 2 - 1) + 1 by omega, flatten_rep_succ_end]; unfold runC0; simp [List.append_assoc]
          · refine ⟨p, ?_⟩
            rw [hp, show len / 2 = 0 by omega, List.replicate_zero, List.flatten_nil, List.append_nil]; unfold runC0; simp [List.append_assoc]
      exact ⟨fun _ => lift1 (by omega) hc, fun _ => lift (by omega) hc, by simp [pGeLo], by simp [pGeLoP1], by simp [pGeLoP2]⟩

theorem Mod0StateOK.step_ok {m R : ℕ} {st st' : Mod0State} {hist : List CellSpec} {zcnt : ℕ}
    (hm : 4 ≤ m) (hR : 3 ≤ R) (hv : ValidState R st) (hok : Mod0StateOK m st hist)
    (hstep : step m R st (zcnt + 1) = some st') :
    Mod0StateOK m st' (hist ++ List.replicate zcnt .z0 ++ [.z1]) := by
  have hp_ord : m + 1 < c0 m ∧ c0 m + 1 = lo0 m - 1 ∧ lo0 m + 1 < a0 m ∧ a0 m + 1 = b0 m ∧ b0 m + 1 = pOrd0 m := by
    have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
    have hm2 : 16 ≤ m * m := by nlinarith
    unfold c0 a0 b0 lo0; rw [hp_eq]; omega
  have hge := hok.ends_ge hm hv
  have mk_rep : ∀ {k : ℕ}, k ≤ zcnt →
      ∃ p, hist ++ List.replicate zcnt .z0 ++ [.z1] = p ++ List.replicate k .z0 ++ [.z1] := fun {k} hk =>
    ⟨hist ++ List.replicate (zcnt - k) .z0, by rw [rep_z0_split hk]; simp [List.append_assoc]⟩
  have mk_z0z1 : 1 ≤ zcnt → ∃ p, hist ++ List.replicate zcnt .z0 ++ [.z1] = p ++ [.z0, .z1] := fun h1 => by
    obtain ⟨p, hp⟩ := mk_rep h1; exact ⟨p, by simpa [List.append_assoc] using hp⟩
  have mk_pureA : zcnt + 1 = a0 m → Mod0StateOK m (.Pure 1 true) (hist ++ List.replicate zcnt .z0 ++ [.z1]) := fun ha => by
    dsimp only [Mod0StateOK]; simp only [show (1 : ℕ) % 2 ≠ 0 by omega, ite_false, show (1 : ℕ) / 2 = 0 by omega,
      List.replicate_zero, List.flatten_nil, List.append_nil]
    exact ⟨hist, by unfold runA0; rw [show zcnt = a0 m - 1 by omega]; simp [List.append_assoc]⟩
  have mk_pureC : zcnt + 1 = c0 m → Mod0StateOK m (.Pure 1 false) (hist ++ List.replicate zcnt .z0 ++ [.z1]) := fun hc => by
    dsimp only [Mod0StateOK]; simp only [show (1 : ℕ) % 2 ≠ 0 by omega, ite_false, show (1 : ℕ) / 2 = 0 by omega,
      List.replicate_zero, List.flatten_nil, List.append_nil]
    exact ⟨hist, by unfold runC0; rw [show zcnt = c0 m - 1 by omega]; simp [List.append_assoc]⟩
  obtain ⟨⟨hell1, hellp⟩, ⟨hp, rfl, rfl⟩ | ⟨hell_lt, hflg1, hflg2, hflg3, hplo, hplop1, hbody⟩⟩ :=
    step_peel_guards hstep
  · exact mk_rep (by omega)
  · unfold stepBody at hbody
    cases st with
    | Pure len lastA =>
      dsimp only [ValidState, Mod0StateOK] at hv hok
      cases lastA with
      | true =>
        dsimp only at hbody
        by_cases hc : zcnt + 1 = c0 m
        · rw [if_pos hc] at hbody
          obtain ⟨hne, hbody⟩ := ite_none_eq_some hbody
          cases hbody
          dsimp only [Mod0StateOK]
          have hrc : List.replicate zcnt .z0 ++ [.z1] = runC0 m := by unfold runC0; rw [show zcnt = c0 m - 1 by omega]
          by_cases he : len % 2 = 0
          · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
            simp only [show (len + 1) % 2 ≠ 0 by omega, ite_false, show (len + 1) / 2 = len / 2 by omega]
            have hshift : ∀ k, (List.replicate k (runC0 m ++ runA0 m)).flatten ++ runC0 m =
                runC0 m ++ (List.replicate k (runA0 m ++ runC0 m)).flatten := by
              intro k; induction k with
              | zero => simp
              | succ k ih =>
                rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih,
                  List.replicate_succ, List.flatten_cons]; simp [List.append_assoc]
            exact ⟨p, by
              calc hist ++ List.replicate zcnt .z0 ++ [.z1]
                  = p ++ ((List.replicate (len / 2) (runC0 m ++ runA0 m)).flatten ++ runC0 m) := by
                    rw [hp, List.append_assoc, hrc, List.append_assoc]
                _ = p ++ runC0 m ++ (List.replicate (len / 2) (runA0 m ++ runC0 m)).flatten := by
                    rw [hshift, List.append_assoc]⟩
          · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
            simp only [show (len + 1) % 2 = 0 by omega, ite_true, show (len + 1) / 2 = len / 2 + 1 by omega]
            exact ⟨p, by
              calc hist ++ List.replicate zcnt .z0 ++ [.z1]
                  = p ++ (runA0 m ++ (List.replicate (len / 2) (runC0 m ++ runA0 m)).flatten ++ runC0 m) := by
                    rw [hp, List.append_assoc, hrc]; simp [List.append_assoc]
                _ = p ++ (List.replicate (len / 2 + 1) (runA0 m ++ runC0 m)).flatten := by
                    rw [flatten_shift_AC]⟩
        · rw [if_neg hc] at hbody
          rcases ite_some_eq_some hbody with ⟨hlom1, rfl⟩ | ⟨_, hbody⟩
          · obtain ⟨p, hp⟩ := hge.2.2.2.2 rfl
            exact ⟨p, by rw [hp, show zcnt = lo0 m - 2 by omega]⟩
          rcases ite_some_eq_some hbody with ⟨h1, rfl⟩ | ⟨_, hbody⟩
          · exact ⟨hist ++ List.replicate zcnt .z0, rfl⟩
          rcases ite_some_eq_some hbody with ⟨hle, rfl⟩ | ⟨hgt, hbody⟩
          · exact mk_z0z1 (by omega)
          cases hbody; exact mk_rep (by omega)
      | false =>
        dsimp only at hbody
        by_cases ha : zcnt + 1 = a0 m
        · rw [if_pos ha] at hbody
          obtain ⟨hne, hbody⟩ := ite_none_eq_some hbody
          cases hbody
          dsimp only [Mod0StateOK]
          have hra : List.replicate zcnt .z0 ++ [.z1] = runA0 m := by unfold runA0; rw [show zcnt = a0 m - 1 by omega]
          by_cases he : len % 2 = 0
          · simp only [he, ite_true] at hok; obtain ⟨p, hp⟩ := hok
            simp only [show (len + 1) % 2 ≠ 0 by omega, ite_false, show (len + 1) / 2 = len / 2 by omega]
            have hshift : ∀ k, (List.replicate k (runA0 m ++ runC0 m)).flatten ++ runA0 m =
                runA0 m ++ (List.replicate k (runC0 m ++ runA0 m)).flatten := by
              intro k; induction k with
              | zero => simp
              | succ k ih =>
                rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih,
                  List.replicate_succ, List.flatten_cons]; simp [List.append_assoc]
            exact ⟨p, by
              calc hist ++ List.replicate zcnt .z0 ++ [.z1]
                  = p ++ ((List.replicate (len / 2) (runA0 m ++ runC0 m)).flatten ++ runA0 m) := by
                    rw [hp, List.append_assoc, hra, List.append_assoc]
                _ = p ++ runA0 m ++ (List.replicate (len / 2) (runC0 m ++ runA0 m)).flatten := by
                    rw [hshift, List.append_assoc]⟩
          · simp only [he, ite_false] at hok; obtain ⟨p, hp⟩ := hok
            simp only [show (len + 1) % 2 = 0 by omega, ite_true, show (len + 1) / 2 = len / 2 + 1 by omega]
            exact ⟨p, by
              calc hist ++ List.replicate zcnt .z0 ++ [.z1]
                  = p ++ (runC0 m ++ (List.replicate (len / 2) (runA0 m ++ runC0 m)).flatten ++ runA0 m) := by
                    rw [hp, List.append_assoc, hra]; simp [List.append_assoc]
                _ = p ++ (List.replicate (len / 2 + 1) (runC0 m ++ runA0 m)).flatten := by
                    rw [flatten_shift_CA]⟩
        · rw [if_neg ha] at hbody
          rcases ite_some_eq_some hbody with ⟨hb, rfl⟩ | ⟨_, hbody⟩
          · obtain ⟨p, hp⟩ := hge.2.1 rfl
            exact ⟨p, by rw [hp, show zcnt = b0 m - 1 by omega]⟩
          rcases ite_some_eq_some hbody with ⟨hlom1, rfl⟩ | ⟨_, hbody⟩
          · obtain ⟨p, hp⟩ := hge.1 rfl
            exact ⟨p, by rw [hp, show zcnt = lo0 m - 2 by omega]⟩
          rcases ite_some_eq_some hbody with ⟨h1, rfl⟩ | ⟨_, hbody⟩
          · exact ⟨hist ++ List.replicate zcnt .z0, rfl⟩
          rcases ite_some_eq_some hbody with ⟨hle, rfl⟩ | ⟨hgt, hbody⟩
          · exact mk_z0z1 (by omega)
          rcases ite_some_eq_some hbody with ⟨hc, rfl⟩ | ⟨_, hbody⟩
          · exact mk_pureC hc
          rcases ite_some_eq_some hbody with ⟨hlo, rfl⟩ | ⟨_, hbody⟩
          · exact mk_rep (by omega)
          rcases ite_some_eq_some hbody with ⟨hlop1, rfl⟩ | ⟨_, hbody⟩
          · exact mk_rep (by omega)
          rcases ite_some_eq_some hbody with ⟨hlop2, rfl⟩ | ⟨_, hbody⟩
          · exact mk_rep (by omega)
          cases hbody; exact mk_rep (by omega)
    | _ =>
      dsimp only at hbody
      rcases ite_some_eq_some hbody with ⟨⟨hb, hmp2⟩, rfl⟩ | ⟨_, hbody⟩
      · obtain ⟨p, hp⟩ := hge.2.1 hmp2
        exact ⟨p, by rw [hp, show zcnt = b0 m - 1 by omega]⟩
      rcases ite_some_eq_some hbody with ⟨⟨hlom1, hlop2⟩, rfl⟩ | ⟨_, hbody⟩
      · obtain ⟨p, hp⟩ := hge.2.2.2.2 hlop2
        exact ⟨p, by rw [hp, show zcnt = lo0 m - 2 by omega]⟩
      rcases ite_some_eq_some hbody with ⟨⟨hlom1, hp2⟩, rfl⟩ | ⟨_, hbody⟩
      · obtain ⟨p, hp⟩ := hge.1 hp2
        exact ⟨p, by rw [hp, show zcnt = lo0 m - 2 by omega]⟩
      rcases ite_some_eq_some hbody with ⟨h1, rfl⟩ | ⟨_, hbody⟩
      · exact ⟨hist ++ List.replicate zcnt .z0, rfl⟩
      rcases ite_some_eq_some hbody with ⟨hle, rfl⟩ | ⟨hgt, hbody⟩
      · exact mk_z0z1 (by omega)
      rcases ite_some_eq_some hbody with ⟨hc, rfl⟩ | ⟨_, hbody⟩
      · exact mk_pureC hc
      rcases ite_some_eq_some hbody with ⟨ha, rfl⟩ | ⟨_, hbody⟩
      · exact mk_pureA ha
      rcases ite_some_eq_some hbody with ⟨hb, rfl⟩ | ⟨_, hbody⟩
      · exact mk_rep (by omega)
      rcases ite_some_eq_some hbody with ⟨hlo, rfl⟩ | ⟨_, hbody⟩
      · exact mk_rep (by omega)
      rcases ite_some_eq_some hbody with ⟨hlop1, rfl⟩ | ⟨_, hbody⟩
      · exact mk_rep (by omega)
      rcases ite_some_eq_some hbody with ⟨hlop2, rfl⟩ | ⟨_, hbody⟩
      · exact mk_rep (by omega)
      cases hbody; exact mk_rep (by omega)

/-! ## 3. Loop Invariant & Strong Induction `mod0_walk_slack` -/

/-- Exact maximum `zcnt` before `P0c :: F1c :: F2c` immediately triggers a forbidden pattern. -/
def mod0MaxZ (m : ℕ) : Mod0State → ℕ
  | .B2 => pOrd0 m
  | .Flg1 => m
  | .Flg2 => 0
  | .Flg3 => lo0 m + 1
  | .BOrBp1 | .LoP1 | .HiMid | .Pure _ true => lo0 m - 1
  | .Lo => lo0 m
  | .PLeM1 | .PLeM2 | .Other | .Pure _ false => pOrd0 m - 1

private theorem mod0MaxZ_le_p {m : ℕ} (hm : 4 ≤ m) (st : Mod0State) :
    mod0MaxZ m st ≤ pOrd0 m := by
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 32 ≤ 2 * m * m := by nlinarith only [hm]
  have hlo_eq : lo0 m = 2 * m * m + 2 * m := by unfold lo0; rw [hp_eq]; omega
  cases st with
  | Pure _ lastA => cases lastA <;> (unfold mod0MaxZ; simp only [hp_eq, hlo_eq]; omega)
  | _ => unfold mod0MaxZ; simp only [hp_eq, hlo_eq]; omega

private theorem mod0TailOK_of_lt_maxZ {m : ℕ} (hm : 4 ≤ m) {st : Mod0State} {zcnt : ℕ}
    (hlt : zcnt < mod0MaxZ m st) : mod0TailOK m st zcnt := by
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 32 ≤ 2 * m * m := by nlinarith only [hm]
  have hlo_eq : lo0 m = 2 * m * m + 2 * m := by unfold lo0; rw [hp_eq]; omega
  cases st with
  | Pure _ lastA =>
    cases lastA <;> (dsimp only [mod0MaxZ] at hlt; dsimp only [mod0TailOK]; simp only [hp_eq, hlo_eq] at hlt ⊢; omega)
  | Flg2 => dsimp only [mod0MaxZ] at hlt; omega
  | _ => dsimp only [mod0MaxZ] at hlt; dsimp only [mod0TailOK]; (try simp only [hp_eq, hlo_eq] at hlt ⊢); omega

private theorem ite_some_ne_none {α : Type} {P : Prop} [Decidable P] {a : α} {b : Option α}
    (h : (if P then some a else b) = none) : b = none := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; cases h
  · rwa [ite_eq_right hP] at h

private theorem some_ne_none {α : Type} {a : α} (h : some a = none) : False := by cases h

private theorem stepBody_nonPure_ne_none {m R : ℕ} {st : Mod0State} {ell : ℕ}
    (hnp : ∀ l b, st ≠ .Pure l b) (h : stepBody m R st ell = none) : False := by
  cases st with
  | Pure l b => exact (hnp l b rfl).elim
  | _ =>
    unfold stepBody at h; dsimp only at h
    exact some_ne_none (ite_some_ne_none (ite_some_ne_none (ite_some_ne_none
      (ite_some_ne_none (ite_some_ne_none (ite_some_ne_none (ite_some_ne_none
      (ite_some_ne_none (ite_some_ne_none (ite_some_ne_none (ite_some_ne_none h)))))))))))

private theorem step_ne_none_nonPure {m R : ℕ} (hm : 4 ≤ m) {st : Mod0State} {zcnt : ℕ}
    (hnp : ∀ l b, st ≠ .Pure l b) (hlt : zcnt < mod0MaxZ m st)
    (hnone : step m R st (zcnt + 1) = none) : False := by
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 32 ≤ 2 * m * m := by nlinarith only [hm]
  have hlo_eq : lo0 m = 2 * m * m + 2 * m := by unfold lo0; rw [hp_eq]; omega
  unfold step at hnone; dsimp only at hnone
  have hle_p : zcnt + 1 ≤ pOrd0 m := by
    have := mod0MaxZ_le_p hm st; omega
  rw [ite_eq_right (by omega : ¬ (zcnt + 1 < 1 ∨ zcnt + 1 > pOrd0 m))] at hnone
  by_cases hp : zcnt + 1 = pOrd0 m
  · rw [ite_eq_left hp] at hnone
    cases st with
    | Pure l b => exact (hnp l b rfl).elim
    | B2 => simp at hnone
    | _ => dsimp only [mod0MaxZ] at hlt; simp only [hp_eq, hlo_eq] at hp hlt; omega
  · rw [ite_eq_right hp] at hnone
    have hg1 : ¬ (st = .Flg1 ∧ zcnt + 1 ≥ m + 1) := by
      rintro ⟨rfl, hge⟩; dsimp only [mod0MaxZ] at hlt; omega
    have hg2 : st ≠ .Flg2 := by rintro rfl; dsimp only [mod0MaxZ] at hlt; omega
    have hg3 : ¬ (st = .Flg3 ∧ zcnt + 1 ≥ lo0 m + 2) := by
      rintro ⟨rfl, hge⟩; dsimp only [mod0MaxZ] at hlt; omega
    have hg4 : ¬ (pGeLo st = true ∧ zcnt + 1 ≥ lo0 m + 1) := by
      rintro ⟨hpl, hge⟩
      cases st with
      | Pure l b => exact (hnp l b rfl).elim
      | BOrBp1 | Lo | LoP1 | HiMid => dsimp only [mod0MaxZ] at hlt; rw [hlo_eq] at hlt hge; omega
      | _ => simp [pGeLo] at hpl
    have hg5 : ¬ (pGeLoP1 st = true ∧ zcnt + 1 ≥ lo0 m) := by
      rintro ⟨hpl, hge⟩
      cases st with
      | Pure l b => exact (hnp l b rfl).elim
      | BOrBp1 | LoP1 | HiMid => dsimp only [mod0MaxZ] at hlt; rw [hlo_eq] at hlt hge; omega
      | _ => simp [pGeLoP1] at hpl
    rw [ite_eq_right hg1, ite_eq_right hg2, ite_eq_right hg3, ite_eq_right hg4, ite_eq_right hg5] at hnone
    exact stepBody_nonPure_ne_none hnp hnone

private theorem step_none_pure_true {m R len zcnt : ℕ} (hm : 4 ≤ m)
    (hlt : zcnt < lo0 m - 1) (hnone : step m R (.Pure len true) (zcnt + 1) = none) :
    zcnt + 1 = c0 m ∧ len = 2 * R - 1 := by
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 32 ≤ 2 * m * m := by nlinarith only [hm]
  have hlo_eq : lo0 m = 2 * m * m + 2 * m := by unfold lo0; rw [hp_eq]; omega
  have hne : ∀ (P : Prop) [Decidable P] (a : Mod0State) (b : Option Mod0State),
      (if P then some a else b) = none → b = none := fun P _ a b h => by
    by_cases hP : P; · rw [if_pos hP] at h; cases h
    · rwa [if_neg hP] at h
  unfold step at hnone; dsimp only at hnone
  rw [ite_eq_right (by rw [hp_eq] at *; rw [hlo_eq] at hlt; omega),
    ite_eq_right (by rw [hp_eq] at *; rw [hlo_eq] at hlt; omega),
    ite_eq_right (by rintro ⟨h, _⟩; cases h),
    ite_eq_right (by intro h; cases h),
    ite_eq_right (by rintro ⟨h, _⟩; cases h),
    ite_eq_right (by rintro ⟨_, hge⟩; rw [hlo_eq] at hlt hge; omega),
    ite_eq_right (by rintro ⟨_, hge⟩; rw [hlo_eq] at hlt hge; omega)] at hnone
  unfold stepBody at hnone; dsimp only at hnone
  by_cases hc : zcnt + 1 = c0 m
  · rw [ite_eq_left hc] at hnone
    by_cases hlen : len = 2 * R - 1
    · exact ⟨hc, hlen⟩
    · rw [ite_eq_right hlen] at hnone; cases hnone
  · rw [ite_eq_right hc] at hnone
    have hnone := hne _ _ _ (hne _ _ _ (hne _ _ _ hnone))
    cases hnone

private theorem step_none_pure_false {m R len zcnt : ℕ} (hm : 4 ≤ m)
    (hlt : zcnt < pOrd0 m - 1) (hnone : step m R (.Pure len false) (zcnt + 1) = none) :
    zcnt + 1 = a0 m ∧ len = 2 * R - 1 := by
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 32 ≤ 2 * m * m := by nlinarith only [hm]
  have hne : ∀ (P : Prop) [Decidable P] (a : Mod0State) (b : Option Mod0State),
      (if P then some a else b) = none → b = none := fun P _ a b h => by
    by_cases hP : P; · rw [if_pos hP] at h; cases h
    · rwa [if_neg hP] at h
  unfold step at hnone; dsimp only at hnone
  rw [ite_eq_right (by rw [hp_eq] at hlt ⊢; omega),
    ite_eq_right (by rw [hp_eq] at hlt ⊢; omega),
    ite_eq_right (by rintro ⟨h, _⟩; cases h),
    ite_eq_right (by intro h; cases h),
    ite_eq_right (by rintro ⟨h, _⟩; cases h),
    ite_eq_right (by rintro ⟨h, _⟩; simp [pGeLo] at h),
    ite_eq_right (by rintro ⟨h, _⟩; simp [pGeLoP1] at h)] at hnone
  unfold stepBody at hnone; dsimp only at hnone
  by_cases ha : zcnt + 1 = a0 m
  · rw [ite_eq_left ha] at hnone
    by_cases hlen : len = 2 * R - 1
    · exact ⟨ha, hlen⟩
    · rw [ite_eq_right hlen] at hnone; cases hnone
  · rw [ite_eq_right ha] at hnone
    have hnone := hne _ _ _ (hne _ _ _ (hne _ _ _ (hne _ _ _ (hne _ _ _ (hne _ _ _ (hne _ _ _ (hne _ _ _ hnone)))))))
    cases hnone

/-- Unified refutation at `zcnt = mod0MaxZ m st` before ANY `P0c :: F1c :: F2c :: rest`
(`P0c.length = s - 2`, `F1c.length = s`, `F2c.length = s`)! -/
private theorem refute_at_maxZ {m R : ℕ} (hm : 4 ≤ m)
    {Lpre : List (List (List ℕ))} {P0c F1c F2c : List (List ℕ)} {rest : List (List (List ℕ))}
    {st : Mod0State} {hist : List CellSpec} {zcnt : ℕ}
    (hchain : IsSymChain (3 * m + 3) (Lpre ++ P0c :: F1c :: F2c :: rest))
    (hhist : ∃ preD, Lpre.map (fun P => (3 * m + 2) - P.length) =
      preD ++ ((hist ++ List.replicate zcnt CellSpec.z0).map (cellDef (3 * m + 2))).flatten)
    (hv : ValidState R st) (hok : Mod0StateOK m st hist)
    (hzeq : zcnt = mod0MaxZ m st)
    (hP0 : P0c.length = 3 * m) (hF1 : F1c.length = 3 * m + 2) (hF2 : F2c.length = 3 * m + 2) :
    False := by
  have hsub_P0 : ∀ preP sufP, Lpre = preP ++ sufP →
      IsSymChain (3 * m + 3) (sufP ++ P0c :: (F1c :: F2c :: rest)) := fun preP sufP h =>
    hchain.infix ⟨preP, [], by rw [h]; simp [List.append_assoc]⟩
  have hsub_F12 : ∀ preP sufP, Lpre = preP ++ sufP →
      IsSymChain (3 * m + 3) (sufP ++ P0c :: F1c :: F2c :: rest) := fun preP sufP h =>
    hchain.infix ⟨preP, [], by rw [h]; simp [List.append_assoc]⟩
  have hge := hok.ends_ge hm hv
  cases st with
  | B2 =>
    dsimp only [mod0MaxZ] at hzeq; subst hzeq
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := List.replicate (pOrd0 m) CellSpec.z0) ⟨hist, by rfl⟩
    exact forbid_zero_p hm (hsub_P0 preP sufP hLpre_eq) hsufP (by omega)
  | Flg1 =>
    dsimp only [mod0MaxZ] at hzeq; subst zcnt
    obtain ⟨p, hp⟩ := hok
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := List.replicate (m + 1) .z0 ++ [.z1] ++ List.replicate (b0 m - 1) .z0 ++ [.z1] ++
        List.replicate m .z0)
      ⟨p, by rw [hp]; simp only [List.append_assoc]⟩
    exact forbid_3ch_mp2_b_mp1 hm (hsub_F12 preP sufP hLpre_eq) hsufP hP0 hF1 hF2
  | Flg2 =>
    dsimp only [mod0MaxZ] at hzeq; subst hzeq
    obtain ⟨p, hp⟩ := hok
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := List.replicate (lo0 m + 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1])
      ⟨p, by simp [hp, List.append_assoc]⟩
    exact forbid_3ch_lop2_lom1_1 hm (hsub_F12 preP sufP hLpre_eq) hsufP hP0 hF1 hF2
  | Flg3 =>
    dsimp only [mod0MaxZ] at hzeq; subst hzeq
    obtain ⟨p, hp⟩ := hok
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := [CellSpec.z0, CellSpec.z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1] ++
        List.replicate (lo0 m + 1) .z0)
      ⟨p, by simp [hp, List.append_assoc]⟩
    exact forbid_3ch_2_lom1_lop2 hm (hsub_P0 preP sufP hLpre_eq) hsufP (by omega)
  | BOrBp1 | LoP1 | HiMid =>
    dsimp only [mod0MaxZ] at hzeq; subst hzeq
    obtain ⟨p, hp⟩ := hge.2.2.2.1 rfl
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := List.replicate (lo0 m) .z0 ++ [.z1] ++ List.replicate (lo0 m - 1) .z0)
      ⟨p, by rw [hp]; simp [List.append_assoc]⟩
    exact forbid_lop1_lo hm (hsub_P0 preP sufP hLpre_eq) hsufP (by omega)
  | Lo =>
    dsimp only [mod0MaxZ] at hzeq; subst hzeq
    obtain ⟨p, hp⟩ := hge.2.2.1 rfl
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := List.replicate (lo0 m - 1) .z0 ++ [.z1] ++ List.replicate (lo0 m) .z0)
      ⟨p, by rw [hp]; simp [List.append_assoc]⟩
    exact forbid_lo_lop1 hm (hsub_P0 preP sufP hLpre_eq) hsufP (by omega)
  | PLeM1 | PLeM2 | Other =>
    dsimp only [mod0MaxZ] at hzeq; subst hzeq
    obtain ⟨p, hp⟩ := hok.ends_z1 hm (by intro h; cases h) hv
    obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
      (suf := CellSpec.z1 :: List.replicate (pOrd0 m - 1) CellSpec.z0)
      ⟨p, by rw [hp]; simp [List.append_assoc]⟩
    exact forbid_1_zero_p hm (hsub_F12 preP sufP hLpre_eq) hsufP hP0 hF1 hF2
  | Pure len lastA =>
    cases lastA with
    | true =>
      dsimp only [mod0MaxZ] at hzeq; subst hzeq
      obtain ⟨p, hp⟩ := hge.2.2.2.1 rfl
      obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
        (suf := List.replicate (lo0 m) .z0 ++ [.z1] ++ List.replicate (lo0 m - 1) .z0)
        ⟨p, by rw [hp]; simp [List.append_assoc]⟩
      exact forbid_lop1_lo hm (hsub_P0 preP sufP hLpre_eq) hsufP (by omega)
    | false =>
      dsimp only [mod0MaxZ] at hzeq; subst hzeq
      obtain ⟨p, hp⟩ := hok.ends_z1 hm (by intro h; cases h) hv
      obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hhist
        (suf := CellSpec.z1 :: List.replicate (pOrd0 m - 1) CellSpec.z0)
        ⟨p, by rw [hp]; simp [List.append_assoc]⟩
      exact forbid_1_zero_p hm (hsub_F12 preP sufP hLpre_eq) hsufP hP0 hF1 hF2

set_option maxHeartbeats 600000 in
theorem mod0_walk_slack {m : ℕ} (hm : 4 ≤ m) :
    let s := 3 * m + 2
    let R := m0Order m
    ∀ (n : ℕ) (Lpre Lrem Lpost : List (List (List ℕ)))
      (st : Mod0State) (hist : List CellSpec) (zcnt : ℕ),
      Lrem.length = n →
      IsSymChain (3 * m + 3) (Lpre ++ Lrem ++ Lpost) →
      (∃ preD, Lpre.map (fun P => s - P.length) =
        preD ++ ((hist ++ List.replicate zcnt CellSpec.z0).map (cellDef s)).flatten) →
      ValidState R st →
      Mod0StateOK m st hist →
      zcnt ≤ mod0MaxZ m st →
      (∀ u ∈ Lpost.map (fun P => s - P.length), u = 0) →
      Lpost.length ≤ s - 2 →
      (∀ pre_d W_d,
        W_d = Lrem.map (fun P => s - P.length) →
        ChainC.IsWindow (pre_d ++ W_d) →
        (pre_d = [] ∨ ∃ p, pre_d = p ++ [0]) →
        (∃ u t, W_d = u :: t ∧ 0 < u) →
        (∀ A Z B, W_d = A ++ Z ++ B → (∀ u ∈ Z, u = 0) → Z.length ≤ s - 2) →
        2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) - 2 * psi m R st -
          2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) ≤
            -4 * (R : ℤ) * (zcnt : ℤ) + m0Slack m R W_d +
              m0Slack m R (Lpost.map (fun P => s - P.length))) := by
  intro s R n
  have hR : 3 ≤ R := (m0Order_bounds hm).1
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hqZ := qMod0_cast hm (by omega : 1 ≤ R)
  have hT_ge : 81 ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith
  have hQ_lb : 81 * (R : ℤ) - 1 ≤ (qMod0 m R : ℤ) := by
    rw [hqZ]; have := mul_le_mul_of_nonneg_right hT_ge (by linarith : (0 : ℤ) ≤ (R : ℤ)); linarith
  have hQ_pos : 0 < (qMod0 m R : ℤ) := by linarith
  have hpZ : (pOrd0 m : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) + 1 := by
    unfold pOrd0; push_cast; ring
  have hp_ord : m + 1 < c0 m ∧ c0 m + 1 = lo0 m - 1 ∧ lo0 m + 1 < a0 m ∧ a0 m + 1 = b0 m ∧ b0 m + 1 = pOrd0 m := by
    have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
    have hm2 : 16 ≤ m * m := by nlinarith
    unfold c0 a0 b0 lo0; rw [hp_eq]; omega
  have hpost_lb : ∀ (Lp : List (List (List ℕ))),
      (∀ u ∈ Lp.map (fun P => s - P.length), u = 0) → Lp.length ≤ s - 2 →
      -2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) ≤ m0Slack m R (Lp.map (fun P => s - P.length)) := by
    intro Lp hLp0 hLplen
    rw [m0Slack_zeros m R _ hLp0, List.length_map]
    have hlenZ : (Lp.length : ℤ) ≤ 3 * (m : ℤ) := by exact_mod_cast (by omega : Lp.length ≤ 3 * m)
    nlinarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Lpre Lrem Lpost st hist zcnt hlen hchain hhist hv hok htail hpost0 hpostlen
      pre_d W_d hWd hwin hpre_end hW_hd hrun
    have hLsz : ∀ P ∈ Lpre ++ Lrem ++ Lpost, P.length ≤ s :=
      fun P hP => by have := hchain.size_le P hP; omega
    have hz_le_p : zcnt ≤ pOrd0 m := le_trans htail (mod0MaxZ_le_p hm st)
    have hpsi_nn : 0 ≤ psi m R st := (psi_bounds hm hR hv).1
    obtain ⟨B, Z, Rtail, hBZR, hBne, hBpos, hZ, hRtail⟩ := split_pos_zero W_d hW_hd
    have hZlen : Z.length ≤ s - 2 := hrun B Z Rtail hBZR hZ
    have hpost : Z ++ Rtail = [] ∨ ∃ r', Z ++ Rtail = 0 :: r' := by
      rcases hRtail with rfl | ⟨hZne, u, t, rfl, _⟩
      · cases Z with
        | nil => exact Or.inl rfl
        | cons z0 zs => exact Or.inr ⟨zs, by simp [hZ z0 List.mem_cons_self]⟩
      · cases Z with
        | nil => contradiction
        | cons z0 zs => exact Or.inr ⟨zs ++ u :: t, by simp [hZ z0 List.mem_cons_self]⟩
    have hwin' : ChainC.IsWindow (pre_d ++ B ++ Z ++ Rtail) := by
      have : pre_d ++ W_d = pre_d ++ B ++ Z ++ Rtail := by rw [hBZR]; simp [List.append_assoc]
      rwa [← this]
    obtain ⟨hBsum2, hBshape⟩ := window_block_shape hwin' hpre_end hpost hBne hBpos
    obtain ⟨LBZ, LR, hLrem_eq, hLBZ_map, hLR_map⟩ :=
      List.map_eq_append_iff.mp (by rw [← hWd, hBZR] : Lrem.map (fun P => s - P.length) = (B ++ Z) ++ Rtail)
    -- **Case 1: `Rtail = []` (End of Window `W_d`)**
    rcases hRtail with rfl | ⟨hZne, u, t, hReq, hu_pos⟩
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
      rcases hBshape with rfl | hsum3
      · -- `B = [2]`! Split on `Lpost.length ≤ 1` vs `2 ≤ Lpost.length`!
        by_cases hlp1 : Lpost.length ≤ 1
        · have hLp_lb : -2 * (qMod0 m R : ℤ) ≤ m0Slack m R (Lpost.map (fun P => s - P.length)) := by
            rw [m0Slack_zeros m R _ hpost0, List.length_map]
            have h1 : (Lpost.length : ℤ) ≤ 1 := by exact_mod_cast hlp1
            nlinarith only [hQ_pos, h1]
          rw [m0Slack_two hm (by omega)]
          have hrc1 : 2 * rc m R 1 = 2 * (qMod0 m R : ℤ) - 4 * (R : ℤ) := by
            unfold rc; rw [hqZ]; ring
          have hzZ : (zcnt : ℤ) ≤ (pOrd0 m : ℤ) := by exact_mod_cast hz_le_p
          have hbig : 4 * (R : ℤ) * (pOrd0 m : ℤ) + 4 * (R : ℤ) ≤ 2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) := by
            have h1 : 4 * (R : ℤ) * (pOrd0 m : ℤ) + 4 * (R : ℤ) ≤ 4 * (qMod0 m R : ℤ) := by
              rw [hpZ, hqZ]
              have hlin : 4 ≤ 8 * (m : ℤ) * (m : ℤ) + 8 * (m : ℤ) - 20 := by nlinarith only [hmZ]
              have hmul := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℤ) ≤ (R : ℤ))
              linarith only [hmul, hRZ]
            nlinarith only [h1, hQ_pos, hmZ]
          have hrz : 4 * (R : ℤ) * (zcnt : ℤ) ≤ 4 * (R : ℤ) * (pOrd0 m : ℤ) := by nlinarith only [hRZ, hzZ]
          rw [hrc1]; linarith only [hLp_lb, hbig, hrz, hpsi_nn]
        · -- `2 ≤ Lpost.length`: if `zcnt < mod0MaxZ m st`, use `tail_feasible`; else `refute_at_maxZ`!
          by_cases hlt : zcnt < mod0MaxZ m st
          · have htf := tail_feasible hm hR hv (mod0TailOK_of_lt_maxZ hm hlt)
            have hplb := hpost_lb Lpost hpost0 hpostlen
            have hrc_eq : rc m R (zcnt + 1) = rc m R 1 - 2 * (R : ℤ) * (zcnt : ℤ) := by
              unfold rc; push_cast; ring
            rw [m0Slack_two hm (by omega)]; rw [hrc_eq] at htf
            linarith only [htf, hplb]
          · exfalso
            obtain ⟨F1, F2, Lp', hLpeq⟩ : ∃ F1 F2 Lp', Lpost = F1 :: F2 :: Lp' := by
              cases Lpost with
              | nil => simp at hlp1
              | cons a t => cases t with | nil => simp at hlp1 | cons b r => exact ⟨a, b, r, rfl⟩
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
              | [P0c] => simp [hL] at hbm; have hle := hLBZ_sz P0c (by simp [hL]); exact ⟨P0c, rfl, by omega⟩
              | _ :: _ :: _ => simp [hL] at hbm
            have hLRnil : LR = [] := List.map_eq_nil_iff.mp hLR_map
            have hsub : IsSymChain (3 * m + 3) (Lpre ++ P0c :: F1 :: F2 :: Lp') := by
              simpa [hLrem_eq, hLBZeq, hLRnil, hLpeq, List.append_assoc] using hchain
            exact refute_at_maxZ hm hsub hhist hv hok (by omega) (by omega) hF1 hF2
      · -- `B.sum ≥ 3` (`B.length < B.sum`): huge slack, zero collisions needed!
        have hplb := hpost_lb Lpost hpost0 hpostlen
        have hsZ : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hsum3.1
        have hlZ : (B.length : ℤ) ≤ (B.sum : ℤ) - 1 := by omega
        have hzZ : (zcnt : ℤ) ≤ (pOrd0 m : ℤ) := by exact_mod_cast hz_le_p
        have hB_sl : m0Slack m R B = ((qMod0 m R : ℤ) * (3 * (m : ℤ)) - 2 * (R : ℤ)) * (B.sum : ℤ) -
            2 * (qMod0 m R : ℤ) * (B.length : ℤ) := rfl
        rw [hB_sl]
        have hc : 0 ≤ (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) - 2 * (R : ℤ) := by nlinarith only [hmZ, hRZ, hQ_lb]
        have h1 : 2 * (qMod0 m R : ℤ) * (B.length : ℤ) ≤ 2 * (qMod0 m R : ℤ) * ((B.sum : ℤ) - 1) := by nlinarith only [hQ_pos, hlZ]
        have h2 : 4 * (R : ℤ) * (pOrd0 m : ℤ) + 6 * (R : ℤ) ≤ 3 * (m : ℤ) * (qMod0 m R : ℤ) := by
          have h4q : 4 * (R : ℤ) * (pOrd0 m : ℤ) + 6 * (R : ℤ) ≤ 4 * (qMod0 m R : ℤ) := by
            rw [hpZ, hqZ]
            have hlin : 4 ≤ 8 * (m : ℤ) * (m : ℤ) + 8 * (m : ℤ) - 22 := by nlinarith only [hmZ]
            have hmul := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℤ) ≤ (R : ℤ))
            linarith only [hmul, hRZ]
          nlinarith only [h4q, hQ_pos, hmZ]
        have hrz : 4 * (R : ℤ) * (zcnt : ℤ) ≤ 4 * (R : ℤ) * (pOrd0 m : ℤ) := by nlinarith only [hRZ, hzZ]
        have h3 : (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) * 3 - 6 * (R : ℤ) ≤
            ((qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) - 2 * (R : ℤ)) * (B.sum : ℤ) := by nlinarith only [hc, hsZ]
        linarith only [hplb, h1, h2, hrz, h3, hpsi_nn]
    -- **Case 2: `Rtail = u :: t` (`0 < u`, `Z ≠ []`)**
    · have hLR_pos : 0 < LR.length := by
        have := congrArg List.length hLR_map; rw [hReq] at this; simp at this; omega
      have hLBZ_pos : 0 < LBZ.length := by
        have := congrArg List.length hLBZ_map
        have : 0 < B.length := List.length_pos_iff.mpr hBne
        simp at *; omega
      have hLR_lt : LR.length < n := by
        have : Lrem.length = LBZ.length + LR.length := by rw [hLrem_eq, List.length_append]
        omega
      have hW_eq : W_d = (B ++ Z) ++ Rtail := by rw [hBZR]
      have hpre_next : pre_d ++ (B ++ Z) = [] ∨ ∃ p, pre_d ++ (B ++ Z) = p ++ [0] := by
        right; obtain ⟨_, ⟨Zs, hZs⟩⟩ := ChainC.zeros_forms hZne hZ
        exact ⟨pre_d ++ B ++ Zs, by rw [hZs]; simp [List.append_assoc]⟩
      have hwin_next : ChainC.IsWindow ((pre_d ++ (B ++ Z)) ++ Rtail) := by
        simpa [hBZR, List.append_assoc] using hwin
      have hrun_next : ∀ A Z' B', Rtail = A ++ Z' ++ B' → (∀ x ∈ Z', x = 0) → Z'.length ≤ s - 2 :=
        fun A Z' B' h1 h2 => hrun (B ++ Z ++ A) Z' B' (by rw [hBZR, h1]; simp [List.append_assoc]) h2
      have hchain_step : IsSymChain (3 * m + 3) ((Lpre ++ LBZ) ++ LR ++ Lpost) := by
        simpa [hLrem_eq, List.append_assoc] using hchain
      have hreset_do :
          2 * topMod0Z m R + 4 * (R : ℤ) * (pOrd0 m : ℤ) ≤ m0Slack m R (B ++ Z) →
          2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) - 2 * psi m R st -
            2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) ≤
              -4 * (R : ℤ) * (zcnt : ℤ) + m0Slack m R W_d +
                m0Slack m R (Lpost.map (fun P => s - P.length)) := by
        intro hchunk
        have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost .B2 [] 0 rfl
          hchain_step ⟨(Lpre ++ LBZ).map (fun P => s - P.length), by simp⟩ trivial trivial
          (Nat.zero_le _) hpost0 hpostlen (pre_d ++ (B ++ Z)) Rtail hLR_map.symm
          hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
        have hpsiB2 : psi m R .B2 = topMod0Z m R := rfl
        have hzZ : (zcnt : ℤ) ≤ (pOrd0 m : ℤ) := by exact_mod_cast hz_le_p
        have hrz : 4 * (R : ℤ) * (zcnt : ℤ) ≤ 4 * (R : ℤ) * (pOrd0 m : ℤ) := by nlinarith only [hRZ, hzZ]
        simp only [Nat.cast_zero, mul_zero, zero_add] at hih
        rw [hW_eq, m0Slack_append]
        linarith only [hih, hpsiB2, hchunk, hrz, hpsi_nn]
      have hbig_next : ∀ (hLBZ_lb : -2 * (qMod0 m R : ℤ) - 4 * (R : ℤ) ≤ m0Slack m R (B ++ Z)),
          3 * m - 1 ≤ u →
          2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) - 2 * psi m R st -
            2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) ≤
              -4 * (R : ℤ) * (zcnt : ℤ) + m0Slack m R W_d +
                m0Slack m R (Lpost.map (fun P => s - P.length)) := by
        intro hLBZ_lb hu_ge
        obtain ⟨B2, Z2, R2, hR2, hB2ne, hB2pos, hZ2, hR2_cases⟩ := split_pos_zero Rtail ⟨u, t, hReq, hu_pos⟩
        have hZ2len : Z2.length ≤ s - 2 := hrun_next B2 Z2 R2 hR2 hZ2
        have hB2_hd : u ∈ B2 := by
          cases B2 with
          | nil => contradiction
          | cons b0 bs =>
            have := congrArg List.head? hR2; rw [hReq] at this; simp at this
            rw [this]; exact List.mem_cons_self
        have hB2_sum : 3 * m - 1 ≤ B2.sum := le_trans hu_ge (List.single_le_sum (fun _ _ => Nat.zero_le _) u hB2_hd)
        have hB2_len_le : B2.length ≤ B2.sum := ChainC.length_le_sum_of_pos B2 hB2pos
        have hpair := m0Slack_after_big_pair hm hR hB2_sum hB2_len_le hZ2 (by omega)
        have hzZ : (zcnt : ℤ) ≤ (pOrd0 m : ℤ) := by exact_mod_cast hz_le_p
        rcases hR2_cases with rfl | ⟨hZ2ne, u2, t2, hR2eq, hu2_pos⟩
        · have hZ2nil : Z2 = [] := by
            cases Z2 with
            | nil => rfl
            | cons z0 zs =>
              exfalso
              obtain ⟨init, y, hy, _⟩ := hwin.last_partial
              obtain ⟨_, ⟨zs', hzs'⟩⟩ := ChainC.zeros_forms (List.cons_ne_nil z0 zs) hZ2
              have h1 : (pre_d ++ B ++ Z ++ B2 ++ zs') ++ [0] = init ++ [y] := by
                rw [hBZR, hR2, List.append_nil, hzs'] at hy
                simpa [List.append_assoc] using hy
              have := ChainC.last_eq_of_concat_eq h1; omega
          subst hZ2nil
          have hplb := hpost_lb Lpost hpost0 hpostlen
          have hrz : 4 * (R : ℤ) * (zcnt : ℤ) ≤ 4 * (R : ℤ) * (pOrd0 m : ℤ) := by nlinarith only [hRZ, hzZ]
          rw [hW_eq, hR2, List.append_nil, List.append_nil, m0Slack_append]
          have hZ2sl : m0Slack m R [] = 0 := by simp [m0Slack]
          rw [hZ2sl, add_zero] at hpair
          have htop_nn : 0 ≤ topMod0Z m R := by unfold topMod0Z; nlinarith only [hmZ, hRZ]
          linarith only [hplb, hrz, hpair, hLBZ_lb, hpsi_nn, htop_nn, hQ_pos]
        · obtain ⟨LB2Z2, LR2, hLR_eq', hLB2Z2_map, hLR2_map⟩ :=
            List.map_eq_append_iff.mp (by rwa [hR2] at hLR_map : LR.map (fun P => s - P.length) = (B2 ++ Z2) ++ R2)
          have hLR2_lt : LR2.length < n := by
            have : 0 < LB2Z2.length := by
              have := congrArg List.length hLB2Z2_map
              have : 0 < B2.length := List.length_pos_iff.mpr hB2ne
              simp at *; omega
            have : LR.length = LB2Z2.length + LR2.length := by rw [hLR_eq', List.length_append]
            omega
          have hpre_r2 : pre_d ++ (B ++ Z ++ (B2 ++ Z2)) = [] ∨
              ∃ p, pre_d ++ (B ++ Z ++ (B2 ++ Z2)) = p ++ [0] := by
            right; obtain ⟨_, ⟨Zs, hZs⟩⟩ := ChainC.zeros_forms hZ2ne hZ2
            exact ⟨pre_d ++ B ++ Z ++ B2 ++ Zs, by rw [hZs]; simp [List.append_assoc]⟩
          have hih := ih LR2.length hLR2_lt (Lpre ++ LBZ ++ LB2Z2) LR2 Lpost .B2 [] 0 rfl
            (by simpa [hLrem_eq, hLR_eq', List.append_assoc] using hchain)
            ⟨(Lpre ++ LBZ ++ LB2Z2).map (fun P => s - P.length), by simp⟩ trivial trivial
            (Nat.zero_le _) hpost0 hpostlen (pre_d ++ (B ++ Z ++ (B2 ++ Z2))) R2 hLR2_map.symm
            (by simpa [hBZR, hR2, List.append_assoc] using hwin) hpre_r2
            ⟨u2, t2, hR2eq, hu2_pos⟩
            (fun A Z' B' h1 h2 => hrun_next (B2 ++ Z2 ++ A) Z' B' (by rw [hR2, h1]; simp [List.append_assoc]) h2)
          have hpsiB2 : psi m R .B2 = topMod0Z m R := rfl
          have hrz : 4 * (R : ℤ) * (zcnt : ℤ) ≤ 4 * (R : ℤ) * (pOrd0 m : ℤ) := by nlinarith only [hRZ, hzZ]
          have hqm : 0 ≤ (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) := by nlinarith only [hQ_pos, hmZ]
          simp only [Nat.cast_zero, mul_zero, zero_add] at hih
          rw [hW_eq, hR2,
            show B ++ Z ++ (B2 ++ Z2 ++ R2) = (B ++ Z) ++ (B2 ++ Z2) ++ R2 by simp [List.append_assoc],
            m0Slack_append, m0Slack_append, m0Slack_append m R B2 Z2]
          linarith only [hih, hpsiB2, hrz, hpair, hLBZ_lb, hpsi_nn, hQ_pos, hqm]
      rcases hBshape with rfl | hbig
      · have hZrep : Z = List.replicate Z.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hZ⟩
        by_cases hz5 : Z.length ≤ s - 5
        · exact hreset_do (m0Slack_reset_chunk hm hR hZ (by omega) (Or.inr ⟨rfl, by omega⟩))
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
          cases hstep : step m R st (zcnt + 1) with
          | some st' =>
            have hv' := step_valid hR hv hstep
            have hok' := hok.step_ok hm hR hv hstep
            have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost st'
              (hist ++ List.replicate zcnt CellSpec.z0 ++ [CellSpec.z1]) 0 rfl
              hchain_step hnext_hist hv' hok' (Nat.zero_le _) hpost0 hpostlen
              (pre_d ++ ([2] ++ Z)) Rtail hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
            have hfeas := step_feasible hm hR hv hstep
            have hrc_eq : rc m R (zcnt + 1) = rc m R 1 - 2 * (R : ℤ) * (zcnt : ℤ) := by
              unfold rc; push_cast; ring
            rw [hW_eq, m0Slack_append,
              show [2] ++ Z = oneCellDef (3 * m + 2) by rw [hZrep, hz4]; rfl,
              m0Slack_oneCell hm (by omega)]
            simp only [Nat.cast_zero, mul_zero, zero_add] at hih
            rw [hrc_eq] at hfeas
            linarith only [hih, hfeas]
          | none =>
            by_cases hu_big : 3 * m - 1 ≤ u
            · apply hbig_next _ hu_big
              rw [show [2] ++ Z = oneCellDef (3 * m + 2) by rw [hZrep, hz4]; rfl,
                m0Slack_oneCell hm (by omega)]
              have hrc1 : 2 * rc m R 1 = 2 * (qMod0 m R : ℤ) - 4 * (R : ℤ) := by
                unfold rc; rw [hqZ]; ring
              rw [hrc1]; linarith
            · exfalso
              have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP => hLsz P (by simp [hLrem_eq, hP])
              obtain ⟨P0c, Fc, LBZrest, hLBZ_eq', hP0clen, hFclen, hFcfull, hLBZrest_nil⟩ :=
                peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz4]; simp only [List.append_nil, List.singleton_append] :
                  LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 4) 0) ++ [])
              have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
              subst hLBZrest_eq
              obtain ⟨F1c, F2c, Ftailc, hFc_eq⟩ : ∃ F1c F2c Ftailc, Fc = F1c :: F2c :: Ftailc := by
                cases Fc with
                | nil => simp at hFclen; omega
                | cons a t => cases t with | nil => simp at hFclen; omega | cons b r => exact ⟨a, b, r, rfl⟩
              have hF1clen : F1c.length = s := hFcfull F1c (by simp [hFc_eq])
              have hF2clen : F2c.length = s := hFcfull F2c (by simp [hFc_eq])
              have hLBZ_shape : LBZ = P0c :: F1c :: F2c :: Ftailc := by simp [hLBZ_eq', hFc_eq]
              have hsub_F12 : IsSymChain (3 * m + 3) (Lpre ++ P0c :: F1c :: F2c :: (Ftailc ++ LR ++ Lpost)) := by
                simpa [hLrem_eq, hLBZ_shape, List.append_assoc] using hchain
              by_cases hmax : zcnt = mod0MaxZ m st
              · exact refute_at_maxZ hm hsub_F12 hhist hv hok hmax (by omega) hF1clen hF2clen
              -- Now `zcnt < mod0MaxZ m st`, so ONLY `Pure (2*R - 1) true + c` or `Pure (2*R - 1) false + a` can give `none`!
              obtain ⟨Q, LRrest, hLReq⟩ : ∃ Q LRrest, LR = Q :: LRrest := by
                cases LR with | nil => simp at hLR_pos | cons Q rest => exact ⟨Q, rest, rfl⟩
              have hQbig : 3 < Q.length := by
                have := congrArg List.head? hLR_map
                rw [hLReq, hReq] at this; simp at this
                have hle := hLsz Q (by simp [hLrem_eq, hLReq]); omega
              have hsub_Q : ∀ preP sufP, Lpre ++ LBZ = preP ++ sufP →
                  IsSymChain (3 * m + 3) (sufP ++ Q :: (LRrest ++ Lpost)) := fun preP sufP h =>
                hchain.infix ⟨preP, [], by rw [← List.append_assoc, ← h, hLrem_eq, hLReq]; simp [List.append_assoc]⟩
              cases st with
              | Pure len lastA =>
                dsimp only [ValidState, Mod0StateOK] at hv hok
                cases lastA with
                | true =>
                  dsimp only [mod0MaxZ] at htail hmax
                  obtain ⟨hc, hlen_eq⟩ := step_none_pure_true hm (by omega) hstep
                  subst hlen_eq
                  simp only [show (2 * R - 1) % 2 ≠ 0 by omega, ite_false, show (2 * R - 1) / 2 = R - 1 by omega] at hok
                  obtain ⟨p, hp⟩ := hok
                  have hrc : List.replicate zcnt .z0 ++ [.z1] = runC0 m := by unfold runC0; rw [show zcnt = c0 m - 1 by omega]
                  have hnext_suf : ∃ p', (hist ++ List.replicate zcnt .z0 ++ [.z1]) ++ List.replicate 0 .z0 =
                      p' ++ (List.replicate R (runA0 m ++ runC0 m)).flatten := by
                    refine ⟨p, ?_⟩
                    calc (hist ++ List.replicate zcnt .z0 ++ [.z1]) ++ List.replicate 0 .z0
                        = p ++ (runA0 m ++ (List.replicate (R - 1) (runC0 m ++ runA0 m)).flatten ++ runC0 m) := by
                          rw [List.replicate_zero, List.append_nil, hp, List.append_assoc, hrc]; simp [List.append_assoc]
                      _ = p ++ (List.replicate R (runA0 m ++ runC0 m)).flatten := by
                          rw [flatten_shift_AC, show R - 1 + 1 = R by omega]
                  obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hnext_hist hnext_suf
                  exact forbid_ac_R hm (hsub_Q preP sufP hLpre_eq) hsufP hQbig
                | false =>
                  dsimp only [mod0MaxZ] at htail hmax
                  obtain ⟨ha, hlen_eq⟩ := step_none_pure_false hm (by omega) hstep
                  subst hlen_eq
                  simp only [show (2 * R - 1) % 2 ≠ 0 by omega, ite_false, show (2 * R - 1) / 2 = R - 1 by omega] at hok
                  obtain ⟨p, hp⟩ := hok
                  have hra : List.replicate zcnt .z0 ++ [.z1] = runA0 m := by unfold runA0; rw [show zcnt = a0 m - 1 by omega]
                  have hnext_suf : ∃ p', (hist ++ List.replicate zcnt .z0 ++ [.z1]) ++ List.replicate 0 .z0 =
                      p' ++ (List.replicate R (runC0 m ++ runA0 m)).flatten := by
                    refine ⟨p, ?_⟩
                    calc (hist ++ List.replicate zcnt .z0 ++ [.z1]) ++ List.replicate 0 .z0
                        = p ++ (runC0 m ++ (List.replicate (R - 1) (runA0 m ++ runC0 m)).flatten ++ runA0 m) := by
                          rw [List.replicate_zero, List.append_nil, hp, List.append_assoc, hra]; simp [List.append_assoc]
                      _ = p ++ (List.replicate R (runC0 m ++ runA0 m)).flatten := by
                          rw [flatten_shift_CA, show R - 1 + 1 = R by omega]
                  obtain ⟨preP, sufP, hLpre_eq, hsufP⟩ := hist_split_cells hnext_hist hnext_suf
                  exact forbid_ca_R hm (hsub_Q preP sufP hLpre_eq) hsufP hQbig
              | _ =>
                exact step_ne_none_nonPure hm (by intro l b h; cases h) (by omega) hstep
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
          by_cases hlt : zcnt < mod0MaxZ m st
          · have hih := ih LR.length hLR_lt (Lpre ++ LBZ) LR Lpost st hist (zcnt + 1) rfl
              hchain_step hnext_hist hv hok (by omega) hpost0 hpostlen
              (pre_d ++ ([2] ++ Z)) Rtail hLR_map.symm hwin_next hpre_next ⟨u, t, hReq, hu_pos⟩ hrun_next
            rw [hW_eq, m0Slack_append,
              show [2] ++ Z = zeroCellDef (3 * m + 2) by rw [hZrep, hz3]; rfl,
              m0Slack_zeroCell hm]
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
            have hsub_F12 : IsSymChain (3 * m + 3) (Lpre ++ P0c :: F1c :: F2c :: (Ftailc ++ LR ++ Lpost)) := by
              simpa [hLrem_eq, hLBZ_shape, List.append_assoc] using hchain
            exact refute_at_maxZ hm hsub_F12 hhist hv hok (by omega) (by omega) hF1clen hF2clen
        · -- **`Z.length = s - 2`**: forced `3 * m ≤ u` by `after_2_zero_sm2_len_le2`!
          have hz2 : Z.length = s - 2 := by omega
          obtain ⟨Q, LRrest, hLReq⟩ : ∃ Q LRrest, LR = Q :: LRrest := by
            cases LR with | nil => simp at hLR_pos | cons Q rest => exact ⟨Q, rest, rfl⟩
          have hLBZ_sz : ∀ P ∈ LBZ, P.length ≤ s := fun P hP => hLsz P (by simp [hLrem_eq, hP])
          obtain ⟨P0, F, LBZrest, hLBZ_eq', hP0len, hFlen, hFfull, hLBZrest_nil⟩ :=
            peel_cell_pieces hLBZ_sz (by rw [hLBZ_map, hZrep, hz2]; simp only [List.append_nil, List.singleton_append] :
              LBZ.map (fun P => s - P.length) = (2 :: List.replicate (s - 2) 0) ++ [])
          have hLBZrest_eq : LBZrest = [] := List.map_eq_nil_iff.mp hLBZrest_nil
          subst hLBZrest_eq
          have hQlen_le : Q.length ≤ 2 :=
            after_2_zero_sm2_len_le2 (by omega)
              (hchain.infix ⟨Lpre, [], by rw [hLrem_eq, hLBZ_eq', hLReq]; simp [List.append_assoc]⟩ :
                IsSymChain (3 * m + 3) (P0 :: F ++ Q :: (LRrest ++ Lpost)))
              hP0len hFlen hFfull
          have hu_ge : 3 * m - 1 ≤ u := by
            have := congrArg List.head? hLR_map
            rw [hLReq, hReq] at this; simp at this; omega
          apply hbig_next _ hu_ge
          rw [show [2] ++ Z = 2 :: List.replicate (3 * m) 0 by rw [hZrep, hz2]; rfl]
          unfold m0Slack
          simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero,
            List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          push_cast; linarith
      · exact hreset_do (m0Slack_reset_chunk hm hR hZ (by omega) (Or.inl hbig))

/-! ## 4. Unconditional Headlines for ALL `n = 3 * k ≥ 15` (`k ≥ 5`, 1/3 of ALL Integers!) -/

/-- Discharges `SandwichedHStatement (3 * m + 3) (2 * m0Order m) (bnMod0 m (m0Order m)) (qMod0 m (m0Order m))`
unconditionally for ALL `m ≥ 4`! -/
theorem sandwichedH_mod3_0 {m : ℕ} (hm : 4 ≤ m) :
    SandwichedHStatement (3 * m + 3) (2 * m0Order m) (bnMod0 m (m0Order m)) (qMod0 m (m0Order m)) := by
  let s := 3 * m + 2
  let R := m0Order m
  have hR : 3 ≤ R := (m0Order_bounds hm).1
  apply sandwichedHStatement_of_bounded (by omega : 5 ≤ 3 * m + 3)
  intro p hp chain Rpre W Rpost hM _ hRlen _ hR'len hRpre hRpost hwin
  obtain ⟨L, hsym, hdef⟩ := exists_symChain_of_chain (by omega : 4 ≤ 3 * m + 3) hp chain
  have hL_map : L.map (fun P => s - P.length) = (Rpre ++ W) ++ Rpost := by
    have : (fun P : List (List ℕ) => 3 * m + 3 - 1 - P.length) =
        (fun P => s - P.length) := by funext P; rfl
    rw [this] at hdef; rw [hdef, hM, List.append_assoc]
  obtain ⟨LRW, Lpost, hL_eq1, hLRW_map, hLpost_map⟩ := List.map_eq_append_iff.mp hL_map
  obtain ⟨Lpre, Lrem, hLRW_eq, _, hLrem_map⟩ := List.map_eq_append_iff.mp hLRW_map
  have hsym' : IsSymChain (3 * m + 3) (Lpre ++ Lrem ++ Lpost) := by
    rw [← hLRW_eq, ← hL_eq1]; exact hsym
  have hrun : ∀ A Z B, W = A ++ Z ++ B → (∀ u ∈ Z, u = 0) → Z.length ≤ s - 2 := by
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
      · have hle := chain_run_right_le (by omega : 5 ≤ 3 * m + 3) hp chain
          (Rpre ++ A) ((z0 :: zs) ++ B0) x (B1' ++ Rpost)
          (by rw [hM, hW, hB]; simp [List.append_assoc]) hZB0 (Nat.pos_of_ne_zero hx)
        simp only [List.length_append] at hle; omega
  have hLpost_len : Lpost.length ≤ s - 2 := by
    have := congrArg List.length hLpost_map; simp at this; omega
  have hsl := mod0_walk_slack hm Lrem.length Lpre Lrem Lpost .B2 [] 0 rfl hsym'
    ⟨Lpre.map (fun P => s - P.length), by simp [s]⟩ trivial trivial (Nat.zero_le _)
    (by rw [hLpost_map]; exact hRpost) hLpost_len
    [] W hLrem_map.symm (by simpa using hwin) (Or.inl rfl) hwin.first_partial hrun
  rw [sandwichedBound_iff_int (by omega)]
  have hqZ := qMod0_cast hm (by omega : 1 ≤ R)
  have hQ_nn : 0 ≤ (qMod0 m R : ℤ) := by
    rw [hqZ]
    have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    have hT : 81 ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith only [hmZ]
    have := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℤ) ≤ (R : ℤ))
    linarith
  have hRlenZ : (Rpre.length : ℤ) ≤ 3 * (m : ℤ) := by exact_mod_cast (by omega : Rpre.length ≤ 3 * m)
  have hR_lb : 2 * (qMod0 m R : ℤ) * (Rpre.length : ℤ) ≤ 2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) := by
    nlinarith only [hQ_nn, hRlenZ]
  have hsl' : 2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) - 2 * topMod0Z m R -
      2 * (qMod0 m R : ℤ) * (3 * (m : ℤ)) ≤ m0Slack m R W + m0Slack m R Rpost := by
    rw [hLpost_map] at hsl
    dsimp only [psi] at hsl
    simp only [Nat.cast_zero, mul_zero, zero_add] at hsl
    exact hsl
  have htot : m0Slack m R (Rpre ++ W ++ Rpost) = m0Slack m R Rpre + m0Slack m R W + m0Slack m R Rpost := by
    rw [m0Slack_append, m0Slack_append]
  rw [m0Slack_zeros m R Rpre hRpre] at htot
  have hbnZ : (bnMod0 m R : ℤ) = 2 * (qMod0 m R : ℤ) + 2 * topMod0Z m R := by
    unfold bnMod0 topMod0 topMod0Z; push_cast; ring
  have hsl_tot : -2 * (qMod0 m R : ℤ) * (3 * (m : ℤ) + 1) - (2 * (qMod0 m R : ℤ) + 2 * topMod0Z m R) ≤
      m0Slack m R (Rpre ++ W ++ Rpost) := by
    linarith only [htot, hsl', hR_lb]
  unfold m0Slack at hsl_tot
  dsimp only [R] at hsl_tot hbnZ
  have h3m : ((3 * m + 3 : ℕ) : ℤ) - 3 = 3 * (m : ℤ) := by push_cast; ring
  have h3m1 : ((3 * m + 3 : ℕ) : ℤ) - 2 = 3 * (m : ℤ) + 1 := by push_cast; ring
  have h2R : ((2 * m0Order m : ℕ) : ℤ) = 2 * (m0Order m : ℤ) := by push_cast; ring
  rw [h3m, h3m1, h2R, hbnZ]
  linarith only [hsl_tot]

/-- **Unconditional `boundCMod0` lower bound** for ALL `m ≥ 4` (`n = 3 * m + 3 ≥ 15`). -/
theorem unconditional_mod3_0_boundC_m {m : ℕ} (hm : 4 ≤ m)
    (w : Almanac.Word (3 * m + 3)) (hw : Almanac.IsSuperpermutation (3 * m + 3) w) :
    boundCMod0 m ≤ w.length :=
  almanac_length_ge_boundC_sandwiched (by omega)
    (conditionsC_mod0_all hm (m0Order_bounds hm).1) (sandwichedH_mod3_0 hm) w hw

/-- **Headline Pure-Kernel Unconditional Theorem (1/3 of ALL Integers `≥ 15`)**:
For EVERY `m ≥ 5` (`n = 3 * m ≥ 15`), every superpermutation `w` of `3 * m` symbols satisfies
`boundCMod0 (m - 1) ≤ w.length`! -/
theorem unconditional_mod3_0_boundC :
    ∀ m : ℕ, 5 ≤ m → ∀ w : Almanac.Word (3 * m),
      Almanac.IsSuperpermutation (3 * m) w →
      boundCMod0 (m - 1) ≤ w.length := by
  intro m hm w hw
  generalize hN : 3 * m = N at w hw ⊢
  have heq : 3 * (m - 1) + 3 = N := by omega
  subst heq
  exact unconditional_mod3_0_boundC_m (by omega : 4 ≤ m - 1) w hw

/-- **Headline Pure-Kernel Unconditional Beyond-`#65` Theorem (1/3 of ALL Integers `≥ 15`)**:
For EVERY `m ≥ 5` (`n = 3 * m ≥ 15`), `boundCMod0 (m - 1)` is a 100% unconditional superpermutation
lower bound that **strictly beats Bucciotti `#65`** (and hence Jung `#55` = Pantone `#34` and Halfar `#9`)! -/
theorem unconditional_mod3_0_beyond65 :
    ∀ m : ℕ, 5 ≤ m →
      halfar9Mod0LB (m - 1) ≤ pantone34Mod0LB (m - 1) ∧
      pantone34Mod0LB (m - 1) ≤ bucciotti65Mod0LB (m - 1) ∧
      bucciotti65Mod0LB (m - 1) < (boundCMod0 (m - 1) : ℤ) ∧
      (∀ w : Almanac.Word (3 * m), Almanac.IsSuperpermutation (3 * m) w →
        boundCMod0 (m - 1) ≤ w.length) := by
  intro m hm
  have hdom := halfar_le_pantone_le_bucciotti65 (by omega : 4 ≤ m - 1)
  exact ⟨hdom.1, hdom.2, boundCMod0_strictly_beats_bucciotti65 (by omega : 4 ≤ m - 1),
    unconditional_mod3_0_boundC m hm⟩

end Superperm.Asymptotic.UnconditionalMod3InfBeyond65
