import Superperm.Asymptotic.ModelChainExtract
import Superperm.Asymptotic.Mod21Collisions
import Superperm.Asymptotic.Mod21Cycles
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Parametric Branch 0 (`n = 3m + 3`, `s = 3m + 2`, ALL `m ≥ 4`) Collisions & `M0` Order

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

For ALL `m ≥ 4` (`s = 3 * m + 2`, `p = (m + 1) * (2 * m + 1)`, `b = p - 1`, `a = b - 1`,
`lo = p - m - 1`, `c = lo - 2`):
1. Exact cycle decomposition of `gPerm s`: `(m + 1)`-cycle at `1` and `(2 * m + 1)`-cycle at `2`.
   Proves `gPow_p_id`, `gPow_mp1_eq` (`gMp1Form s`), and `gPow_lo_eq` (`gLoForm s`).
2. Exact closed form `m0Closed s` for `M0 = f_a ∘ f_c`, proving `x < m0Closed s x` for all
   `1 ≤ x ≤ s - 11`, and computable period `m0Order m` satisfying:
   - `3 ≤ m0Order m ∧ m0Order m ≤ (3 * m + 2) ^ 11`,
   - `∀ x ≤ 3 * m + 2, iterPerm (m0Closed (3 * m + 2)) (m0Order m) x = x`,
   - `m0Order 4 = 20`, `m0Order 5 = 24`, `m0Order 6 = 18`, `m0Order 7 = 68`.
3. All 5 universal Branch 0 base collision rules + `forbid_zero_p`, `forbid_1_zero_p`,
   `forbid_ac_R`, `forbid_ca_R` unconditionally on `IsSymChain (3 * m + 3)`!
-/

namespace Superperm.Asymptotic.Mod0Collisions

open SuperpermLowerBounds SuperpermLowerBounds.S
open Superperm.Asymptotic.ModelChainMacro Superperm.Asymptotic.ModelChainExtract
open Superperm.Asymptotic.Mod21Collisions Superperm.Asymptotic.Mod21Cycles

/-! ## 1. Exact `gPerm (3 * m + 2)` Cycle Structure (`p = (m + 1) * (2 * m + 1)`) -/

def pOrd0 (m : ℕ) : ℕ := (m + 1) * (2 * m + 1)
def b0 (m : ℕ) : ℕ := pOrd0 m - 1
def a0 (m : ℕ) : ℕ := pOrd0 m - 2
def lo0 (m : ℕ) : ℕ := pOrd0 m - m - 1
def c0 (m : ℕ) : ℕ := lo0 m - 2

private def gCyc1_0 (m i : ℕ) : ℕ :=
  if i = 0 then 1 else 3 * (m + 1 - i) + 2

private def gCyc2_0 (m i : ℕ) : ℕ :=
  if i = 0 then 2
  else if i ≤ m then 3 * (m + 1 - i)
  else 3 * (2 * m + 1 - i) + 1

private theorem gPerm_gCyc1_0 {m i : ℕ} (hm : 4 ≤ m) (hi : i < m + 1) :
    gPerm (3 * m + 2) (gCyc1_0 m i) = gCyc1_0 m ((i + 1) % (m + 1)) := by
  have gp := fun z hz => gPerm_eval (s := 3 * m + 2) (x := z) hz
  unfold gCyc1_0
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m + 1),
      show (1 : ℕ) ≠ 0 by omega]
    rw [(gp 1 (by omega)).2.1 rfl]; omega
  by_cases hlast : i = m
  · subst i
    rw [Nat.mod_self]
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [show 3 * (m + 1 - m) + 2 = 5 by omega, (gp 5 (by omega)).2.2.2.2.2.1 rfl]
  · simp only [h0, ↓reduceIte, Nat.mod_eq_of_lt (by omega : i + 1 < m + 1),
      show i + 1 ≠ 0 by omega]
    rw [(gp (3 * (m + 1 - i) + 2) (by omega)).2.2.2.2.2.2 (by omega)]; omega

private theorem gPerm_gCyc2_0 {m i : ℕ} (hm : 4 ≤ m) (hi : i < 2 * m + 1) :
    gPerm (3 * m + 2) (gCyc2_0 m i) = gCyc2_0 m ((i + 1) % (2 * m + 1)) := by
  have gp := fun z hz => gPerm_eval (s := 3 * m + 2) (x := z) hz
  unfold gCyc2_0
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1),
      show (1 : ℕ) ≠ 0 by omega, show 1 ≤ m by omega]
    rw [(gp 2 (by omega)).2.2.1 rfl]; omega
  by_cases hm_eq : i = m
  · subst i
    simp only [h0, le_refl, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1),
      show m + 1 ≠ 0 by omega, show ¬(m + 1 ≤ m) by omega]
    rw [show 3 * (m + 1 - m) = 3 by omega, (gp 3 (by omega)).2.2.2.1 rfl]; omega
  by_cases hlt_m : i < m
  · simp only [h0, show i ≤ m by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : i + 1 < 2 * m + 1),
      show i + 1 ≠ 0 by omega, show i + 1 ≤ m by omega]
    rw [(gp (3 * (m + 1 - i)) (by omega)).2.2.2.2.2.2 (by omega)]; omega
  by_cases hlast : i = 2 * m
  · subst hlast
    rw [Nat.mod_self]
    simp only [show 2 * m ≠ 0 by omega, show ¬(2 * m ≤ m) by omega, ↓reduceIte]
    rw [show 3 * (2 * m + 1 - 2 * m) + 1 = 4 by omega, (gp 4 (by omega)).2.2.2.2.1 rfl]
  · simp only [h0, show ¬(i ≤ m) by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : i + 1 < 2 * m + 1),
      show i + 1 ≠ 0 by omega, show ¬(i + 1 ≤ m) by omega]
    rw [(gp (3 * (2 * m + 1 - i) + 1) (by omega)).2.2.2.2.2.2 (by omega)]; omega

private theorem iter_gCyc1_0 {m : ℕ} (hm : 4 ≤ m) (k i : ℕ) (hi : i < m + 1) :
    iterPerm (gPerm (3 * m + 2)) k (gCyc1_0 m i) = gCyc1_0 m ((i + k) % (m + 1)) := by
  induction k with
  | zero => simp [iterPerm, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [iterPerm, ih, gPerm_gCyc1_0 hm (Nat.mod_lt _ (by omega))]
    congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem iter_gCyc2_0 {m : ℕ} (hm : 4 ≤ m) (k i : ℕ) (hi : i < 2 * m + 1) :
    iterPerm (gPerm (3 * m + 2)) k (gCyc2_0 m i) = gCyc2_0 m ((i + k) % (2 * m + 1)) := by
  induction k with
  | zero => simp [iterPerm, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [iterPerm, ih, gPerm_gCyc2_0 hm (Nat.mod_lt _ (by omega))]
    congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Exact closed form of `g^{m + 1}` on `s = 3 * m + 2`. -/
def gMp1Form (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 1
  else if x = 2 then s - 1
  else if x = 3 then 2
  else if x % 3 = 2 then x
  else if x % 3 = 0 then x - 2
  else x - 1

/-- Exact closed form of `g^{lo}` (`lo = p - m - 1`) on `s = 3 * m + 2` (inverse of `gMp1Form`). -/
def gLoForm (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 1
  else if x = 2 then 3
  else if x = s - 1 then 2
  else if x % 3 = 2 then x
  else if x % 3 = 0 then x + 1
  else x + 2

theorem gLoForm_le {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gLoForm (3 * m + 2) x ≤ 3 * m + 2 := by
  unfold gLoForm; split_ifs <;> omega

theorem gMp1Form_le {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gMp1Form (3 * m + 2) x ≤ 3 * m + 2 := by
  unfold gMp1Form; split_ifs <;> omega

theorem gMp1Form_gLoForm {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gMp1Form (3 * m + 2) (gLoForm (3 * m + 2) x) = x := by
  suffices ∀ z, gLoForm (3 * m + 2) x = z → gMp1Form (3 * m + 2) z = x from this _ rfl
  intro z hz; unfold gLoForm at hz; unfold gMp1Form
  repeat (first | omega | (split at hz <;> try omega) | (split <;> try omega))

theorem gLoForm_gMp1Form {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gLoForm (3 * m + 2) (gMp1Form (3 * m + 2) x) = x := by
  suffices ∀ z, gMp1Form (3 * m + 2) x = z → gLoForm (3 * m + 2) z = x from this _ rfl
  intro z hz; unfold gMp1Form at hz; unfold gLoForm
  repeat (first | omega | (split at hz <;> try omega) | (split <;> try omega))

/-- Exact order theorem: `g^p = id` on `{0..3*m+2}` for ALL `m ≥ 4`! -/
theorem gPow_p_id {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (pOrd0 m) x = x := by
  show iterPerm (gPerm (3 * m + 2)) ((m + 1) * (2 * m + 1)) x = x
  by_cases h0 : x = 0
  · subst h0
    have hf : ∀ k, iterPerm (gPerm (3 * m + 2)) k 0 = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => simp [iterPerm, ih, gPerm]
    exact hf _
  by_cases h1 : x = 1
  · subst h1
    have h := iter_gCyc1_0 hm ((m + 1) * (2 * m + 1)) 0 (by omega)
    simpa [gCyc1_0, Nat.mul_mod_right] using h
  by_cases h2 : x = 2
  · subst h2
    have h := iter_gCyc2_0 hm ((m + 1) * (2 * m + 1)) 0 (by omega)
    simpa [gCyc2_0, Nat.mul_mod_left] using h
  by_cases hr2 : x % 3 = 2
  · let i := m + 1 - (x - 2) / 3
    have hi : i < m + 1 := by omega
    have hxi : gCyc1_0 m i = x := by unfold gCyc1_0; split_ifs <;> omega
    have h := iter_gCyc1_0 hm ((m + 1) * (2 * m + 1)) i hi
    rw [hxi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi] at h
    exact h.trans hxi
  by_cases hr0 : x % 3 = 0
  · let i := m + 1 - x / 3
    have hi : i < 2 * m + 1 := by omega
    have hxi : gCyc2_0 m i = x := by unfold gCyc2_0; split_ifs <;> omega
    have h := iter_gCyc2_0 hm ((m + 1) * (2 * m + 1)) i hi
    rw [hxi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi] at h
    exact h.trans hxi
  · let i := 2 * m + 1 - (x - 1) / 3
    have hi : i < 2 * m + 1 := by omega
    have hxi : gCyc2_0 m i = x := by unfold gCyc2_0; split_ifs <;> omega
    have h := iter_gCyc2_0 hm ((m + 1) * (2 * m + 1)) i hi
    rw [hxi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi] at h
    exact h.trans hxi

/-- Exact closed form `g^{m + 1} = gMp1Form (3 * m + 2)` for ALL `m ≥ 4`. -/
theorem gPow_mp1_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (m + 1) x = gMp1Form (3 * m + 2) x := by
  show iterPerm (gPerm (3 * m + 2)) (m + 1) x = gMp1Form (3 * m + 2) x
  by_cases h0 : x = 0
  · subst h0
    have hf : ∀ k, iterPerm (gPerm (3 * m + 2)) k 0 = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => simp [iterPerm, ih, gPerm]
    simp [hf, gMp1Form]
  by_cases h1 : x = 1
  · subst h1
    have h := iter_gCyc1_0 hm (m + 1) 0 (by omega)
    simpa [gCyc1_0, gMp1Form] using h
  by_cases h2 : x = 2
  · subst h2
    have h := iter_gCyc2_0 hm (m + 1) 0 (by omega)
    rw [show gCyc2_0 m 0 = 2 from rfl, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1)] at h
    rw [h]; unfold gCyc2_0 gMp1Form; split_ifs <;> omega
  by_cases hr2 : x % 3 = 2
  · let i := m + 1 - (x - 2) / 3
    have hi : i < m + 1 := by omega
    have hxi : gCyc1_0 m i = x := by unfold gCyc1_0; split_ifs <;> omega
    have h := iter_gCyc1_0 hm (m + 1) i hi
    rw [hxi, Nat.add_mod_right, Nat.mod_eq_of_lt hi, hxi] at h
    rw [h]; unfold gMp1Form; split_ifs <;> omega
  by_cases hr0 : x % 3 = 0
  · let i := m + 1 - x / 3
    have hi : i < 2 * m + 1 := by omega
    have hxi : gCyc2_0 m i = x := by unfold gCyc2_0; split_ifs <;> omega
    have h := iter_gCyc2_0 hm (m + 1) i hi
    rw [hxi] at h; rw [h]
    by_cases h3 : x = 3
    · subst h3
      have him : i = m := by omega
      rw [him, show m + (m + 1) = 2 * m + 1 by omega, Nat.mod_self]
      unfold gCyc2_0 gMp1Form; simp
    · have him : i < m := by omega
      rw [Nat.mod_eq_of_lt (by omega : i + (m + 1) < 2 * m + 1)]
      unfold gCyc2_0 gMp1Form
      repeat (first | omega | (split <;> try omega))
  · let i := 2 * m + 1 - (x - 1) / 3
    have hi : i < 2 * m + 1 := by omega
    have hxi : gCyc2_0 m i = x := by unfold gCyc2_0; split_ifs <;> omega
    have h := iter_gCyc2_0 hm (m + 1) i hi
    rw [hxi] at h; rw [h]
    have hmod : (i + (m + 1)) % (2 * m + 1) = i - m := by
      have : i + (m + 1) = (2 * m + 1) + (i - m) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; unfold gCyc2_0 gMp1Form; split_ifs <;> omega

/-- Exact closed form `g^{lo} = gLoForm (3 * m + 2)` for ALL `m ≥ 4`. -/
theorem gPow_lo_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m) x = gLoForm (3 * m + 2) x := by
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hsum : (m + 1) + lo0 m = pOrd0 m := by unfold lo0; omega
  have h1 : gPow (3 * m + 2) (m + 1) (gPow (3 * m + 2) (lo0 m) x) = x := by
    have := gPow_p_id hm hx
    unfold gPow at this ⊢; rw [← iterPerm_add, hsum]; exact this
  rw [gPow_mp1_eq hm (gPow_le hx)] at h1
  rw [← gLoForm_gMp1Form hm (gPow_le hx), h1]

theorem gPow_sub1_eq_gInv {s k x : ℕ} (hs : 9 ≤ s) (hk : 1 ≤ k) (hx : x ≤ s) :
    gPow s (k - 1) x = gInv s (gPow s k x) := by
  have hstep : gPow s k x = gPerm s (gPow s (k - 1) x) := by
    unfold gPow; conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rfl
  rw [hstep, gInv_gPerm hs (gPow_le hx)]

theorem gPow_p_sub1 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (pOrd0 m - 1) x = gInv (3 * m + 2) x := by
  have hp : 1 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  rw [gPow_sub1_eq_gInv (by omega) hp hx, gPow_p_id hm hx]

theorem gPow_p_sub2 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (pOrd0 m - 2) x = gInv (3 * m + 2) (gInv (3 * m + 2) x) := by
  have hp : 2 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  rw [show pOrd0 m - 2 = (pOrd0 m - 1) - 1 by omega,
    gPow_sub1_eq_gInv (by omega) (by omega) hx, gPow_p_sub1 hm hx]

theorem gPow_p_sub3 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (pOrd0 m - 3) x = gInv (3 * m + 2) (gInv (3 * m + 2) (gInv (3 * m + 2) x)) := by
  have hp : 3 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  rw [show pOrd0 m - 3 = (pOrd0 m - 2) - 1 by omega,
    gPow_sub1_eq_gInv (by omega) (by omega) hx, gPow_p_sub2 hm hx]

theorem gPow_lo_sub1 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m - 1) x = gInv (3 * m + 2) (gLoForm (3 * m + 2) x) := by
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hlo : 1 ≤ lo0 m := by unfold lo0; omega
  rw [gPow_sub1_eq_gInv (by omega) hlo hx, gPow_lo_eq hm hx]

theorem gPow_lo_sub2 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m - 2) x = gInv (3 * m + 2) (gInv (3 * m + 2) (gLoForm (3 * m + 2) x)) := by
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hlo : 2 ≤ lo0 m := by unfold lo0; omega
  rw [show lo0 m - 2 = (lo0 m - 1) - 1 by omega,
    gPow_sub1_eq_gInv (by omega) (by omega) hx, gPow_lo_sub1 hm hx]

theorem gPow_lo_sub3 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m - 3) x =
      gInv (3 * m + 2) (gInv (3 * m + 2) (gInv (3 * m + 2) (gLoForm (3 * m + 2) x))) := by
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hlo : 3 ≤ lo0 m := by unfold lo0; omega
  rw [show lo0 m - 3 = (lo0 m - 2) - 1 by omega,
    gPow_sub1_eq_gInv (by omega) (by omega) hx, gPow_lo_sub2 hm hx]

/-! ## 2. Exact `gInv^2`, `gInv^3`, `fA0`, `fB0`, `fC0`, `m0Closed`, and Computable `m0Order` -/

private def gInv2Form (s y : ℕ) : ℕ :=
  if y = 0 then 0 else if y = 1 then 8 else if y = 2 then 7
  else if y = s - 5 then 2 else if y = s - 4 then 3 else if y = s - 3 then 1
  else if y = s - 2 then 4 else if y = s - 1 then 6 else if y = s then 5
  else y + 6

private def gInv3Form (s y : ℕ) : ℕ :=
  if y = 0 then 0 else if y = 1 then 11 else if y = 2 then 10
  else if y = s - 8 then 2 else if y = s - 7 then 3 else if y = s - 6 then 1
  else if y = s - 5 then 4 else if y = s - 4 then 6 else if y = s - 3 then 5
  else if y = s - 2 then 7 else if y = s - 1 then 9 else if y = s then 8
  else y + 9

private theorem gInv2_eq {s y : ℕ} (hs : 14 ≤ s) (hy : y ≤ s) :
    gInv s (gInv s y) = gInv2Form s y := by
  suffices ∀ z, gInv s y = z → gInv s z = gInv2Form s y from this _ rfl
  intro z hz; unfold gInv at hz; unfold gInv gInv2Form
  repeat (first | omega | (split at hz <;> try omega) | (split <;> try omega))

private theorem ite_le_elim {c : Prop} [Decidable c] {a b n : ℕ}
    (h1 : c → a ≤ n) (h2 : ¬ c → b ≤ n) : (if c then a else b) ≤ n := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

private theorem ite_ge_elim {c : Prop} [Decidable c] {a b n : ℕ}
    (h1 : c → n ≤ a) (h2 : ¬ c → n ≤ b) : n ≤ (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

private theorem ite_lt_elim {c : Prop} [Decidable c] {a b n : ℕ}
    (h1 : c → n < a) (h2 : ¬ c → n < b) : n < (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

private theorem ite_ne_elim {c : Prop} [Decidable c] {a b n : ℕ}
    (h1 : c → a ≠ n) (h2 : ¬ c → b ≠ n) : (if c then a else b) ≠ n := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

private theorem ite_eqL_elim {c : Prop} [Decidable c] {a b rhs : ℕ}
    (h1 : c → a = rhs) (h2 : ¬ c → b = rhs) : (if c then a else b) = rhs := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

private theorem ite_eqR_elim {c : Prop} [Decidable c] {a b lhs : ℕ}
    (h1 : c → lhs = a) (h2 : ¬ c → lhs = b) : lhs = (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

private theorem ite_imp_elim {c : Prop} [Decidable c] {a b z : ℕ} {P : Prop}
    (h1 : c → a = z → P) (h2 : ¬ c → b = z → P) : (if c then a else b) = z → P := by
  intro h; by_cases hc : c
  · exact h1 hc (by rwa [ite_eq_left hc] at h)
  · exact h2 hc (by rwa [ite_eq_right hc] at h)

local macro "rw_ite" : tactic =>
  `(tactic| ((repeat first | rw [ite_eq_right (by omega)] | rw [ite_eq_left (by omega)]); try omega))

local macro "rw_ite_at" h:ident : tactic =>
  `(tactic| (repeat first | rw [ite_eq_right (by omega)] at $h:ident | rw [ite_eq_left (by omega)] at $h:ident))

set_option maxHeartbeats 800000 in
private theorem gInv3_eq {s y : ℕ} (hs : 14 ≤ s) (hy : y ≤ s) :
    gInv s (gInv s (gInv s y)) = gInv3Form s y := by
  rw [gInv2_eq hs (gInv_le (by omega) hy)]
  suffices ∀ z, gInv s y = z → gInv2Form s z = gInv3Form s y from this _ rfl
  intro z hz
  have go : gInv s y = z → gInv2Form s z = gInv3Form s y := by
    intro h1
    by_cases h0 : y = 0; · subst h0; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases h1c : y = 1; · subst h1c; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases h2 : y = 2; · subst h2; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm8 : y = s - 8; · subst hm8; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm7 : y = s - 7; · subst hm7; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm6 : y = s - 6; · subst hm6; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm5 : y = s - 5; · subst hm5; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm4 : y = s - 4; · subst hm4; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm3 : y = s - 3; · subst hm3; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm2 : y = s - 2; · subst hm2; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hm1 : y = s - 1; · subst hm1; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    by_cases hss : y = s; · subst hss; unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
    unfold gInv at h1; rw_ite_at h1; subst h1; unfold gInv2Form gInv3Form; rw_ite
  exact go hz

private theorem ghPerm_eq_ite {s x : ℕ} (hs : 14 ≤ s) (hx : x ≤ s) :
    ghPerm s x =
      if x = 0 then 0 else if x = 1 then s else if x = 2 then s - 3
      else if x = 3 then s - 2 else if x = 4 then s - 1 else if x = 5 then 2
      else if x = 6 then 1 else x - 4 := by
  have hge := ghPerm_eval (by omega) hx
  by_cases h0 : x = 0; · rw [hge.1 h0, ite_eq_left h0]
  by_cases h1 : x = 1; · rw [hge.2.1 h1, ite_eq_right h0, ite_eq_left h1]
  by_cases h2 : x = 2; · rw [hge.2.2.1 h2, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
  by_cases h3 : x = 3; · rw [hge.2.2.2.1 h3, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  by_cases h4 : x = 4; · rw [hge.2.2.2.2.1 h4, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
  by_cases h5 : x = 5; · rw [hge.2.2.2.2.2.1 h5, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
  by_cases h6 : x = 6; · rw [hge.2.2.2.2.2.2.1 h6, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
  rw [hge.2.2.2.2.2.2.2 (by omega), ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

set_option maxHeartbeats 800000 in
/-- Exact `O(1)` evaluator for `f_a(x) = g^{p - 3}(gh(x))` on `s = 3 * m + 2 ≥ 14`. -/
theorem fA0_eq_fbm1Form {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (a0 m - 1) (ghPerm (3 * m + 2) x) = fbm1Form (3 * m + 2) x := by
  let s := 3 * m + 2
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have ha : a0 m - 1 = pOrd0 m - 3 := by unfold a0; omega
  rw [ha, gPow_p_sub3 hm (ghPerm_le hx), gInv3_eq (by omega) (ghPerm_le hx)]
  suffices ∀ z, ghPerm s x = z → gInv3Form s z = fbm1Form s x from this _ rfl
  intro z h1; rw [ghPerm_eq_ite (by omega) hx] at h1
  by_cases h0 : x = 0; · subst h0; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases h1c : x = 1; · subst h1c; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases h2 : x = 2; · subst h2; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases h3 : x = 3; · subst h3; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases h4 : x = 4; · subst h4; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases h5 : x = 5; · subst h5; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases h6 : x = 6; · subst h6; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm7 : x = s - 7; · subst hm7; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm6 : x = s - 6; · subst hm6; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm5 : x = s - 5; · subst hm5; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  by_cases hss : x = s; · subst hss; rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite
  rw_ite_at h1; subst h1; unfold gInv3Form fbm1Form; rw_ite

/-- Exact `O(1)` evaluator for `f_b(x) = g^{p - 2}(gh(x))` on `s = 3 * m + 2 ≥ 14`. -/
theorem fB0_eq_fBForm {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (b0 m - 1) (ghPerm (3 * m + 2) x) = fBForm (3 * m + 2) x := by
  let s := 3 * m + 2
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hb : b0 m - 1 = pOrd0 m - 2 := by unfold b0; omega
  rw [hb, gPow_p_sub2 hm (ghPerm_le hx), gInv2_eq (by omega) (ghPerm_le hx)]
  suffices ∀ z, ghPerm s x = z → gInv2Form s z = fBForm s x from this _ rfl
  intro z h1; rw [ghPerm_eq_ite (by omega) hx] at h1
  by_cases h0 : x = 0; · subst h0; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases h1c : x = 1; · subst h1c; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases h2 : x = 2; · subst h2; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases h3 : x = 3; · subst h3; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases h4 : x = 4; · subst h4; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases h5 : x = 5; · subst h5; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases h6 : x = 6; · subst h6; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  by_cases hss : x = s; · subst hss; rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite
  rw_ite_at h1; subst h1; unfold gInv2Form fBForm; rw_ite

/-- Exact `O(1)` evaluator for `f_c(x) = g^{lo - 3}(gh(x))` on `s = 3 * m + 2 ≥ 14`. -/
def fC0Form (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 8
  else if x = 2 then 5
  else if x = 3 then 9
  else if x = 4 then 10
  else if x = s then 7
  else if x = s - 1 then 6
  else if x = s - 2 then 1
  else if x = s - 3 then 4
  else if x = s - 4 then 3
  else if x = s - 5 then s
  else if x = s - 6 then 2
  else if x % 3 = 2 then x + 7
  else if x % 3 = 0 then x + 5
  else x + 6

theorem fC0Form_le {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    fC0Form (3 * m + 2) x ≤ 3 * m + 2 := by
  unfold fC0Form
  repeat (any_goals (first | omega | (apply ite_le_elim <;> intro _)))

set_option maxHeartbeats 800000 in
theorem fC0_eq_fC0Form {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (c0 m - 1) (ghPerm (3 * m + 2) x) = fC0Form (3 * m + 2) x := by
  let s := 3 * m + 2
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hc : c0 m - 1 = lo0 m - 3 := by unfold c0 lo0; omega
  rw [hc, gPow_lo_sub3 hm (ghPerm_le hx), gInv3_eq (by omega) (gLoForm_le hm (ghPerm_le hx))]
  suffices ∀ z1 z2, ghPerm s x = z1 → gLoForm s z1 = z2 → gInv3Form s z2 = fC0Form s x from
    this _ _ rfl rfl
  intro z1 z2 h1 h2; rw [ghPerm_eq_ite (by omega) hx] at h1
  by_cases h0 : x = 0; · subst h0; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases h1c : x = 1; · subst h1c; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases h2c : x = 2; · subst h2c; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases h3 : x = 3; · subst h3; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases h4 : x = 4; · subst h4; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases h5 : x = 5; · subst h5; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases h6 : x = 6; · subst h6; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hm6 : x = s - 6; · subst hm6; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hm5 : x = s - 5; · subst hm5; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  by_cases hss : x = s; · subst hss; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr <;>
    (rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv3Form fC0Form; rw_ite)

/-- Exact closed form of `M0 = f_a ∘ f_c` on `{0..s}`, `s = 3 * m + 2 ≥ 14`. -/
def m0Closed (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 13
  else if x = 2 then 10
  else if x = 3 then 14
  else if x = s then 12
  else if x = s - 1 then 11
  else if x = s - 2 then 8
  else if x = s - 3 then 9
  else if x = s - 5 then 6
  else if x = s - 6 then 5
  else if x = s - 8 then 3
  else if x = s - 9 then 1
  else if x = s - 10 then 2
  else if x % 3 = 2 then sh x 12 s
  else if x % 3 = 0 then sh x 10 s
  else sh x 11 s

theorem m0Closed_le {s x : ℕ} (hs : 14 ≤ s) (hx : x ≤ s) : m0Closed s x ≤ s := by
  unfold m0Closed
  by_cases h0 : x = 0; · rw [ite_eq_left h0]; omega
  rw [ite_eq_right h0]
  repeat (any_goals (first | omega | exact (sh_pos_le (by omega) h0).2 | (apply ite_le_elim <;> intro _)))

theorem m0Closed_pos {s x : ℕ} (hs : 14 ≤ s) (hx1 : 1 ≤ x) (hx2 : x ≤ s) :
    1 ≤ m0Closed s x := by
  unfold m0Closed
  have h0 : x ≠ 0 := by omega
  rw [ite_eq_right h0]
  repeat (any_goals (first | omega | exact (sh_pos_le (by omega) h0).1 | (apply ite_ge_elim <;> intro _)))

private theorem sh_10 {s v : ℕ} (hs : 14 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v 10 s = if v + 10 ≤ s then v + 10 else v + 10 - s :=
  sh_eq_ite (d := 10) (by omega) (by omega) hv1 hv2

private theorem sh_11 {s v : ℕ} (hs : 14 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v 11 s = if v + 11 ≤ s then v + 11 else v + 11 - s :=
  sh_eq_ite (d := 11) (by omega) (by omega) hv1 hv2

private theorem sh_12 {s v : ℕ} (hs : 14 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v 12 s = if v + 12 ≤ s then v + 12 else v + 12 - s :=
  sh_eq_ite (d := 12) (by omega) (by omega) hv1 hv2

set_option maxHeartbeats 800000 in
/-- Exact identity `f_a (f_c x) = m0Closed (3 * m + 2) x` for ALL `m ≥ 4` and `x ≤ 3 * m + 2`! -/
theorem fA0_fC0_eq_m0Closed {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    fbm1Form (3 * m + 2) (fC0Form (3 * m + 2) x) = m0Closed (3 * m + 2) x := by
  let s := 3 * m + 2
  suffices ∀ z, fC0Form s x = z → fbm1Form s z = m0Closed s x from this _ rfl
  intro z h1
  by_cases h0 : x = 0; · subst h0; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases h1c : x = 1; · subst h1c; unfold fC0Form at h1; rw_ite_at h1; subst h1; by_cases hm4 : m = 4 <;> (try subst hm4) <;> (unfold fbm1Form m0Closed; rw_ite)
  by_cases h2 : x = 2; · subst h2; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases h3 : x = 3; · subst h3; unfold fC0Form at h1; rw_ite_at h1; subst h1; by_cases hm4 : m = 4 <;> (try subst hm4) <;> (unfold fbm1Form m0Closed; rw_ite)
  by_cases h4 : x = 4
  · subst h4; unfold fC0Form at h1; rw_ite_at h1; subst h1
    by_cases hm4 : m = 4; · subst hm4; unfold fbm1Form m0Closed; rw_ite
    by_cases hm5 : m = 5; · subst hm5; unfold fbm1Form m0Closed; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
    unfold fbm1Form m0Closed; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
  by_cases hm13 : x = s - 13; · subst hm13; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
  by_cases hm12 : x = s - 12; · subst hm12; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_12 (by omega) (by omega) (by omega)]; rw_ite
  by_cases hm11 : x = s - 11; · subst hm11; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_10 (by omega) (by omega) (by omega)]; rw_ite
  by_cases hm10 : x = s - 10; · subst hm10; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm9 : x = s - 9; · subst hm9; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm8 : x = s - 8; · subst hm8; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm7 : x = s - 7; · subst hm7; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
  by_cases hm6 : x = s - 6; · subst hm6; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm5 : x = s - 5; · subst hm5; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite
  by_cases hss : x = s; · subst hss; unfold fC0Form at h1; rw_ite_at h1; subst h1; by_cases hm4 : m = 4 <;> (try subst hm4) <;> (unfold fbm1Form m0Closed; rw_ite)
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr
  · unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_10 (by omega) (by omega) (by omega)]; rw_ite
  · unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
  · unfold fC0Form at h1; rw_ite_at h1; subst h1; unfold fbm1Form m0Closed; rw_ite; rw [sh_12 (by omega) (by omega) (by omega)]; rw_ite

/-- Key monotonicity outside the 11-element top window `{s - 10, ..., s}` for `s = 3 * m + 2`! -/
theorem m0Closed_gt {m x : ℕ} (hm : 4 ≤ m) (hx1 : 1 ≤ x) (hx2 : x + 11 ≤ 3 * m + 2) :
    x < m0Closed (3 * m + 2) x := by
  let s := 3 * m + 2
  unfold m0Closed
  by_cases h1 : x = 1; · subst h1; rw_ite
  by_cases h2 : x = 2; · subst h2; rw_ite
  by_cases h3 : x = 3; · subst h3; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr
  · rw_ite; rw [sh_10 (by omega) hx1 (by omega)]; rw_ite
  · rw_ite; rw [sh_11 (by omega) hx1 (by omega)]; rw_ite
  · rw_ite; rw [sh_12 (by omega) hx1 (by omega)]; rw_ite

/-- Run token cell specifications for `a = b - 1` and `c = lo - 2`. -/
def runA0 (m : ℕ) : List CellSpec := List.replicate (a0 m - 1) .z0 ++ [.z1]
def runC0 (m : ℕ) : List CellSpec := List.replicate (c0 m - 1) .z0 ++ [.z1]

theorem cellSeqPerm_runA0 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    cellSeqPerm (3 * m + 2) (runA0 m) x = fbm1Form (3 * m + 2) x := by
  unfold runA0
  simp only [cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]
  exact fA0_eq_fbm1Form hm hx

theorem cellSeqPerm_runC0 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    cellSeqPerm (3 * m + 2) (runC0 m) x = fC0Form (3 * m + 2) x := by
  unfold runC0
  simp only [cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]
  exact fC0_eq_fC0Form hm hx

theorem cellSeqPerm_AC0 {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    cellSeqPerm (3 * m + 2) (runA0 m ++ runC0 m) x = m0Closed (3 * m + 2) x := by
  rw [cellSeqPerm_append, cellSeqPerm_runC0 hm hx, cellSeqPerm_runA0 hm (fC0Form_le hm hx)]
  exact fA0_fC0_eq_m0Closed hm hx

/-- `m0Closed (3 * m + 2)` is injective on `{0..3*m+2}` (since `runA0 ++ runC0` is a bijection!). -/
theorem m0Closed_inj {m x y : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) (hy : y ≤ 3 * m + 2)
    (heq : m0Closed (3 * m + 2) x = m0Closed (3 * m + 2) y) : x = y := by
  have hbij := (cellSeq_bij (s := 3 * m + 2) (by omega) (runA0 m ++ runC0 m)).1
  rw [← cellSeqPerm_AC0 hm hx, ← cellSeqPerm_AC0 hm hy] at heq
  have h1 := (hbij x (by omega)).2
  have h2 := (hbij y (by omega)).2
  rw [← h1, heq, h2]

theorem iterPerm_m0Closed_le {s k x : ℕ} (hs : 14 ≤ s) (hx : x ≤ s) :
    iterPerm (m0Closed s) k x ≤ s := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [iterPerm]; exact m0Closed_le hs ih

theorem iterPerm_m0Closed_pos {s k x : ℕ} (hs : 14 ≤ s) (hx1 : 1 ≤ x) (hx2 : x ≤ s) :
    1 ≤ iterPerm (m0Closed s) k x := by
  induction k with
  | zero => exact hx1
  | succ k ih => rw [iterPerm]; exact m0Closed_pos hs ih (iterPerm_m0Closed_le hs hx2)

/-- Computable orbit-length search with fuel `fuel`. -/
def orbitLenAux (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, step, cur =>
      if cur = start then step
      else orbitLenAux f start fuel (step + 1) (f cur)

/-- Computable orbit length of `x` under `f` (bounded by `s`). -/
def orbitLen (f : ℕ → ℕ) (s x : ℕ) : ℕ :=
  orbitLenAux f x s 1 (f x)

/-- Computable period `R(m) = lcm` of orbit lengths of `{s - 10, ..., s}` under `m0Closed s`. -/
def m0Order (m : ℕ) : ℕ :=
  let s := 3 * m + 2
  let f := m0Closed s
  (List.range 11).foldl (fun acc i => Nat.lcm acc (orbitLen f s (s - i))) 1

private theorem orbitLenAux_bounds (f : ℕ → ℕ) (start fuel step cur : ℕ) (hstep : 1 ≤ step) :
    1 ≤ orbitLenAux f start fuel step cur ∧ orbitLenAux f start fuel step cur ≤ step + fuel := by
  induction fuel generalizing step cur with
  | zero => simp [orbitLenAux]; omega
  | succ fuel ih =>
    unfold orbitLenAux
    split_ifs
    · omega
    · have := ih (step + 1) (f cur) (by omega); omega

theorem orbitLen_bounds (f : ℕ → ℕ) (s x : ℕ) (hs : 1 ≤ s) :
    1 ≤ orbitLen f s x ∧ orbitLen f s x ≤ s := by
  have haux : ∀ fuel step cur, 1 ≤ step →
      1 ≤ orbitLenAux f x fuel step cur ∧
      orbitLenAux f x fuel step cur ≤ max 1 (step + fuel - 1) := by
    intro fuel
    induction fuel with
    | zero => intro step cur _; simp [orbitLenAux]
    | succ fuel ihf =>
      intro step cur hst
      unfold orbitLenAux
      split_ifs
      · omega
      · have := ihf (step + 1) (f cur) (by omega); omega
  have := haux s 1 (f x) le_rfl
  unfold orbitLen; omega

/-- Exact soundness of `orbitLenAux`: if `iterPerm f k start = start` for some `step ≤ k < step + fuel`,
then `orbitLenAux f start fuel step (iterPerm f step start)` returns a `L` with `iterPerm f L start = start`! -/
private theorem orbitLenAux_fix (f : ℕ → ℕ) (start : ℕ) :
    ∀ (fuel step : ℕ),
      (∃ k, step ≤ k ∧ k < step + fuel ∧ iterPerm f k start = start) →
      iterPerm f (orbitLenAux f start fuel step (iterPerm f step start)) start = start
  | 0, _, ⟨_, h1, h2, _⟩ => by omega
  | fuel + 1, step, ⟨k, h1, h2, hk⟩ => by
    unfold orbitLenAux
    by_cases heq : iterPerm f step start = start
    · rw [ite_eq_left heq]; exact heq
    · rw [ite_eq_right heq]
      have hkgt : step + 1 ≤ k := by
        by_contra hlt; have : k = step := by omega
        subst this; exact heq hk
      have hnext : f (iterPerm f step start) = iterPerm f (step + 1) start := rfl
      rw [hnext]
      exact orbitLenAux_fix f start fuel (step + 1) ⟨k, hkgt, by omega, hk⟩

/-- By pigeonhole on `{1..s}`, every `x ∈ {1..s}` returns to `x` in `1 ≤ k ≤ s` steps! -/
theorem m0Closed_exists_return {m x : ℕ} (hm : 4 ≤ m) (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * m + 2) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 * m + 2 ∧ iterPerm (m0Closed (3 * m + 2)) k x = x := by
  let s := 3 * m + 2
  let g : Fin (s + 1) → Fin s := fun i =>
    ⟨iterPerm (m0Closed s) i.val x - 1, by
      have h1 := iterPerm_m0Closed_pos (s := s) (k := i.val) (by omega) hx1 hx2
      have h2 := iterPerm_m0Closed_le (s := s) (k := i.val) (by omega) hx2
      omega⟩
  have hcard : Fintype.card (Fin s) < Fintype.card (Fin (s + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hval_eq : iterPerm (m0Closed s) i.val x = iterPerm (m0Closed s) j.val x := by
    have hv := congrArg Fin.val heq
    dsimp only [g] at hv
    have hi1 := iterPerm_m0Closed_pos (s := s) (k := i.val) (by omega) hx1 hx2
    have hj1 := iterPerm_m0Closed_pos (s := s) (k := j.val) (by omega) hx1 hx2
    omega
  have hcancel : ∀ a b, iterPerm (m0Closed s) a x = iterPerm (m0Closed s) (a + b) x →
      iterPerm (m0Closed s) b x = x := by
    intro a b
    induction a with
    | zero => intro h; simp [iterPerm] at h; exact h.symm
    | succ a ih =>
      intro h
      have h1 : m0Closed s (iterPerm (m0Closed s) a x) = m0Closed s (iterPerm (m0Closed s) (a + b) x) := by
        simpa [Nat.succ_add, iterPerm] using h
      exact ih (m0Closed_inj hm (iterPerm_m0Closed_le (by omega) hx2) (iterPerm_m0Closed_le (by omega) hx2) h1)
  by_cases hij : i.val < j.val
  · refine ⟨j.val - i.val, by omega, by omega, hcancel i.val (j.val - i.val) ?_⟩
    simpa [show i.val + (j.val - i.val) = j.val by omega] using hval_eq
  · have hji : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    refine ⟨i.val - j.val, by omega, by omega, hcancel j.val (i.val - j.val) ?_⟩
    simpa [show j.val + (i.val - j.val) = i.val by omega] using hval_eq.symm

theorem orbitLen_m0Closed_fix {m x : ℕ} (hm : 4 ≤ m) (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * m + 2) :
    iterPerm (m0Closed (3 * m + 2)) (orbitLen (m0Closed (3 * m + 2)) (3 * m + 2) x) x = x := by
  obtain ⟨k, hk1, hk2, hfix⟩ := m0Closed_exists_return hm hx1 hx2
  exact orbitLenAux_fix (m0Closed (3 * m + 2)) x (3 * m + 2) 1 ⟨k, hk1, by omega, hfix⟩

/-- `m0Order m` fixes EVERY `x ≤ 3 * m + 2` under `m0Closed (3 * m + 2)`! -/
theorem m0Closed_pow_m0Order_id {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    iterPerm (m0Closed (3 * m + 2)) (m0Order m) x = x := by
  let s := 3 * m + 2
  let f := m0Closed s
  by_cases h0 : x = 0
  · subst h0
    have hf0 : ∀ k, iterPerm f k 0 = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => rw [iterPerm, ih]; simp [f, m0Closed]
    exact hf0 _
  -- Helper: foldl of lcm is divisible by every element in the list.
  have hdvd_foldl : ∀ (L : List ℕ) (init : ℕ),
      init ∣ L.foldl (fun acc i => Nat.lcm acc (orbitLen f s (s - i))) init ∧
      ∀ j ∈ L, orbitLen f s (s - j) ∣ L.foldl (fun acc i => Nat.lcm acc (orbitLen f s (s - i))) init := by
    intro L
    induction L with
    | nil => intro init; exact ⟨dvd_refl _, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (Nat.lcm init (orbitLen f s (s - a)))
      refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
      · exact h2 j hjt
  -- Take the maximum `y` of the finite orbit `{iterPerm f k x | k < L}`!
  obtain ⟨L, hL1, hL2, hLfix⟩ := m0Closed_exists_return hm (by omega) hx
  let orbSet : Finset ℕ := (Finset.range L).image (fun k => iterPerm f k x)
  have hne : orbSet.Nonempty := ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let y := orbSet.max' hne
  have hy_mem : y ∈ orbSet := Finset.max'_mem orbSet hne
  obtain ⟨k0, hk0, hy_eq⟩ := Finset.mem_image.mp hy_mem
  have hk0_lt : k0 < L := Finset.mem_range.mp hk0
  have hy1 : 1 ≤ y := by rw [← hy_eq]; exact iterPerm_m0Closed_pos (by omega) (by omega) hx
  have hy2 : y ≤ s := by rw [← hy_eq]; exact iterPerm_m0Closed_le (by omega) hx
  -- `f y ∈ orbSet`, hence `f y ≤ y`!
  have hfy_mem : f y ∈ orbSet := by
    rw [← hy_eq, show f (iterPerm f k0 x) = iterPerm f (k0 + 1) x from rfl]
    by_cases hlast : k0 + 1 = L
    · rw [hlast, hLfix]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr ⟨k0 + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hfy_le : f y ≤ y := Finset.le_max' orbSet (f y) hfy_mem
  have hy_top : s - 10 ≤ y := by
    by_contra hlt
    have hgt := m0Closed_gt hm hy1 (by omega)
    dsimp only [f, s] at hfy_le; omega
  -- Therefore `y = s - i` for some `i < 11`!
  let i := s - y
  have hi_mem : i ∈ List.range 11 := List.mem_range.mpr (by omega)
  have hy_si : s - i = y := by omega
  have hdvd : orbitLen f s y ∣ m0Order m := by
    rw [← hy_si]; exact (hdvd_foldl (List.range 11) 1).2 i hi_mem
  obtain ⟨q, hq⟩ := hdvd
  have hy_fix : iterPerm f (m0Order m) y = y := by
    rw [hq, Nat.mul_comm]
    exact iterPerm_mul_fix (orbitLen_m0Closed_fix hm hy1 hy2) q
  -- Shift back from `y = iterPerm f k0 x` to `x = iterPerm f (L - k0) y`!
  have hx_from_y : iterPerm f (L - k0) y = x := by
    rw [← hy_eq, ← iterPerm_add, show L - k0 + k0 = L by omega, hLfix]
  rw [← hx_from_y]
  exact iterPerm_fix_shift hy_fix

/-- Bounds `3 ≤ m0Order m` and `m0Order m ≤ (3 * m + 2) ^ 11` for ALL `m ≥ 4`! -/
theorem m0Order_bounds {m : ℕ} (hm : 4 ≤ m) :
    3 ≤ m0Order m ∧ m0Order m ≤ (3 * m + 2) ^ 11 := by
  let s := 3 * m + 2
  let f := m0Closed s
  have hpos_le : ∀ (L : List ℕ) (init : ℕ), 1 ≤ init →
      1 ≤ L.foldl (fun acc i => Nat.lcm acc (orbitLen f s (s - i))) init ∧
      L.foldl (fun acc i => Nat.lcm acc (orbitLen f s (s - i))) init ≤ init * s ^ L.length := by
    intro L
    induction L with
    | nil => intro init hi; simp; omega
    | cons a t ih =>
      intro init hi
      simp only [List.foldl_cons, List.length_cons]
      have ho : 1 ≤ orbitLen f s (s - a) ∧ orbitLen f s (s - a) ≤ s := by
        -- Wait: prove `orbitLen f s z ≤ s` directly from `orbitLenAux`!
        have haux : ∀ fuel step cur, 1 ≤ step →
            1 ≤ orbitLenAux f (s - a) fuel step cur ∧
            orbitLenAux f (s - a) fuel step cur ≤ max 1 (step + fuel - 1) := by
          intro fuel
          induction fuel with
          | zero => intro step cur _; simp [orbitLenAux]
          | succ fuel ihf =>
            intro step cur hs
            unfold orbitLenAux
            split_ifs
            · omega
            · have := ihf (step + 1) (f cur) (by omega); omega
        have := haux s 1 (f (s - a)) le_rfl
        unfold orbitLen; omega
      have hlcm_pos : 1 ≤ Nat.lcm init (orbitLen f s (s - a)) :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hlcm_le : Nat.lcm init (orbitLen f s (s - a)) ≤ init * s := by
        have h1 : Nat.lcm init (orbitLen f s (s - a)) ≤ init * orbitLen f s (s - a) := by
          have hg := Nat.gcd_mul_lcm init (orbitLen f s (s - a))
          have hgp : 1 ≤ Nat.gcd init (orbitLen f s (s - a)) :=
            Nat.gcd_pos_of_pos_left _ (by omega)
          nlinarith
        exact le_trans h1 (Nat.mul_le_mul_left init ho.2)
      have ⟨h1, h2⟩ := ih (Nat.lcm init (orbitLen f s (s - a))) hlcm_pos
      refine ⟨h1, le_trans h2 ?_⟩
      calc Nat.lcm init (orbitLen f s (s - a)) * s ^ t.length
          ≤ (init * s) * s ^ t.length := Nat.mul_le_mul_right _ hlcm_le
        _ = init * s ^ (t.length + 1) := by rw [Nat.pow_succ]; ring
  have ⟨h1, h2⟩ := hpos_le (List.range 11) 1 le_rfl
  rw [List.length_range, one_mul] at h2
  refine ⟨?_, h2⟩
  -- Prove `m0Order m ≠ 1` and `m0Order m ≠ 2` using `iterPerm f (m0Order m) 1 = 1`!
  have hfix1 := m0Closed_pow_m0Order_id (m := m) (x := 1) hm (by omega)
  have hf1 : m0Closed s 1 = 13 := by unfold m0Closed; simp
  have hf13 : m0Closed s 13 ≠ 1 := by
    unfold m0Closed
    by_cases hm4 : m = 4; · subst hm4; rw_ite
    by_cases hm5 : m = 5; · subst hm5; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
    by_cases hm6 : m = 6; · subst hm6; rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
    by_cases hm7 : m = 7; · subst hm7; rw_ite
    rw_ite; rw [sh_11 (by omega) (by omega) (by omega)]; rw_ite
  by_contra hlt
  have h12 : m0Order m = 1 ∨ m0Order m = 2 := by
    have hm1 : 1 ≤ m0Order m := h1
    omega
  rcases h12 with he | he
  · rw [he] at hfix1; dsimp only [iterPerm] at hfix1; rw [hf1] at hfix1; omega
  · rw [he] at hfix1; dsimp only [iterPerm] at hfix1; rw [hf1] at hfix1; exact hf13 hfix1

theorem m0Order_4 : m0Order 4 = 20 := by decide
theorem m0Order_5 : m0Order 5 = 24 := by decide
theorem m0Order_6 : m0Order 6 = 18 := by decide
theorem m0Order_7 : m0Order 7 = 68 := by decide

/-! ## 3. Exact 5 Universal Base Collision Permutations (`P1..P5`) & Word Actions -/

def P1_0 (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 6 else if x = 2 then 5
  else if 3 ≤ x ∧ x ≤ s - 4 then x + 4
  else if x = s - 3 then 2 else if x = s - 2 then 3
  else if x = s - 1 then 4 else 1

def P2_0 (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 3 else if x = 2 then 1
  else if 3 ≤ x ∧ x ≤ s - 2 then x + 1
  else if x = s - 1 then 2 else s

def P3_0 (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 2 else if x = 2 then s - 2
  else if x = 3 then 1 else if 4 ≤ x ∧ x ≤ s - 2 then x - 1
  else if x = s - 1 then s else s - 1

def P4_0 (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then s - 1 else if x = 2 then s - 3
  else if x = 3 then s else if x = 4 then 2 else if x = 5 then 1
  else if 6 ≤ x ∧ x ≤ s - 1 then x - 3 else s - 2

def P5_0 (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then s - 4 else if x = 2 then s - 5
  else if x = 3 then s - 3 else if x = 4 then s else if x = 5 then s - 2
  else if x = 6 then s - 1 else if x = 7 then 2 else if x = 8 then 1
  else x - 6

private theorem gInv_eq_ite {s x : ℕ} (_hs : 14 ≤ s) (hx : x ≤ s) :
    gInv s x =
      if x = 0 then 0 else if x = 1 then 5 else if x = 2 then 4
      else if x = s - 2 then 2 else if x = s - 1 then 3 else if x = s then 1
      else x + 3 := by
  unfold gInv; split_ifs <;> omega

private theorem gPerm_eq_ite {s x : ℕ} (_hs : 14 ≤ s) (hx : x ≤ s) :
    gPerm s x =
      if x = 0 then 0 else if x = 1 then s else if x = 2 then s - 2
      else if x = 3 then s - 1 else if x = 4 then 2 else if x = 5 then 1
      else x - 3 := by
  unfold gPerm; split_ifs <;> omega

set_option maxHeartbeats 800000 in
/-- Exact closed form of `P1 = f_lo ∘ g^{lo - 1}` for `(lo, lo + 1)`. -/
theorem P1_0_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m - 1) (ghPerm (3 * m + 2) (gPow (3 * m + 2) (lo0 m - 1) x)) =
      P1_0 (3 * m + 2) x := by
  let s := 3 * m + 2
  rw [gPow_lo_sub1 hm hx, gPow_lo_sub1 hm (ghPerm_le (gInv_le (by omega) (gLoForm_le hm hx)))]
  suffices ∀ z1 z2 z3 z4, gLoForm s x = z1 → gInv s z1 = z2 → ghPerm s z2 = z3 →
      gLoForm s z3 = z4 → gInv s z4 = P1_0 s x from this _ _ _ _ rfl rfl rfl rfl
  intro z1 z2 z3 z4 h1 h2 h3 h4
  have hz1 : z1 ≤ s := by rw [← h1]; exact gLoForm_le hm hx
  have hz2 : z2 ≤ s := by rw [← h2]; exact gInv_le (by omega) hz1
  have hz3 : z3 ≤ s := by rw [← h3]; exact ghPerm_le hz2
  have hz4 : z4 ≤ s := by rw [← h4]; exact gLoForm_le hm hz3
  rw [gInv_eq_ite (by omega) hz1] at h2
  rw [ghPerm_eq_ite (by omega) hz2] at h3
  rw [gInv_eq_ite (by omega) hz4]
  by_cases c0 : x = 0; · subst c0; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases c1 : x = 1; · subst c1; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases c2 : x = 2; · subst c2; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases c3 : x = 3; · subst c3; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases c4 : x = 4; · subst c4; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases cm6 : x = s - 6; · subst cm6; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases cm5 : x = s - 5; · subst cm5; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases cm4 : x = s - 4; · subst cm4; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases cm3 : x = s - 3; · subst cm3; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases cm2 : x = s - 2; · subst cm2; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases cm1 : x = s - 1; · subst cm1; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  by_cases css : x = s; · subst css; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr <;>
    (unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; rw_ite_at h3; subst h3; unfold gLoForm at h4; rw_ite_at h4; subst h4; unfold P1_0; rw_ite)

/-- Exact closed form of `P2 = f_{lo + 1} ∘ g^{lo - 1} = g ∘ P1` for `(lo + 1, lo)`. -/
theorem P2_0_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m) (ghPerm (3 * m + 2) (gPow (3 * m + 2) (lo0 m - 1) x)) =
      P2_0 (3 * m + 2) x := by
  let s := 3 * m + 2
  have hp : m + 10 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hstep : gPow s (lo0 m) (ghPerm s (gPow s (lo0 m - 1) x)) =
      gPerm s (gPow s (lo0 m - 1) (ghPerm s (gPow s (lo0 m - 1) x))) := by
    have hlo : 1 ≤ lo0 m := by unfold lo0; omega
    unfold gPow; conv_lhs => rw [show lo0 m = (lo0 m - 1) + 1 by omega]
    rfl
  rw [hstep, P1_0_eq hm hx]
  have hp1_le : P1_0 s x ≤ s := by unfold P1_0; repeat (any_goals (first | omega | (apply ite_le_elim <;> intro _)))
  suffices ∀ z, P1_0 s x = z → gPerm s z = P2_0 s x from this _ rfl
  intro z h1
  have hz_le : z ≤ s := by rw [← h1]; exact hp1_le
  rw [gPerm_eq_ite (by omega) hz_le]
  by_cases c0 : x = 0; · subst c0; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  by_cases c1 : x = 1; · subst c1; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  by_cases c2 : x = 2; · subst c2; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  by_cases cm3 : x = s - 3; · subst cm3; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  by_cases cm2 : x = s - 2; · subst cm2; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  by_cases cm1 : x = s - 1; · subst cm1; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  by_cases css : x = s; · subst css; unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite
  unfold P1_0 at h1; rw_ite_at h1; subst h1; unfold P2_0; rw_ite

set_option maxHeartbeats 800000 in
/-- Exact closed form of `P3 = f_{m + 2} ∘ f_b ∘ g^m` for `(m + 2, b, m + 1)`. -/
theorem P3_0_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (m + 1) (ghPerm (3 * m + 2)
      (gPow (3 * m + 2) (b0 m - 1) (ghPerm (3 * m + 2) (gPow (3 * m + 2) m x)))) =
      P3_0 (3 * m + 2) x := by
  let s := 3 * m + 2
  have hgm : gPow s m x = gInv s (gMp1Form s x) := by
    rw [show m = (m + 1) - 1 by omega, gPow_sub1_eq_gInv (by omega) (by omega) hx, gPow_mp1_eq hm hx]
  have hgm_le : gInv s (gMp1Form s x) ≤ s := gInv_le (by omega) (gMp1Form_le hm hx)
  rw [hgm, fB0_eq_fBForm hm hgm_le]
  have hfb_le : fBForm s (gInv s (gMp1Form s x)) ≤ s := by
    unfold fBForm; repeat (any_goals (first | omega | (apply ite_le_elim <;> intro _)))
  rw [gPow_mp1_eq hm (ghPerm_le hfb_le)]
  suffices ∀ z1 z2 z3 z4, gMp1Form s x = z1 → gInv s z1 = z2 → fBForm s z2 = z3 →
      ghPerm s z3 = z4 → gMp1Form s z4 = P3_0 s x from this _ _ _ _ rfl rfl rfl rfl
  intro z1 z2 z3 z4 h1 h2 h3 h4
  have hz1 : z1 ≤ s := by rw [← h1]; exact gMp1Form_le hm hx
  have hz2 : z2 ≤ s := by rw [← h2]; exact gInv_le (by omega) hz1
  have hz3 : z3 ≤ s := by rw [← h3]; unfold fBForm; repeat (any_goals (first | omega | (apply ite_le_elim <;> intro _)))
  rw [gInv_eq_ite (by omega) hz1] at h2
  rw [ghPerm_eq_ite (by omega) hz3] at h4
  by_cases c0 : x = 0; · subst c0; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases c1 : x = 1; · subst c1; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases c2 : x = 2; · subst c2; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases c3 : x = 3; · subst c3; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases c4 : x = 4; · subst c4; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases c5 : x = 5; · subst c5; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases cm6 : x = s - 6; · subst cm6; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases cm5 : x = s - 5; · subst cm5; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases cm4 : x = s - 4; · subst cm4; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases cm3 : x = s - 3; · subst cm3; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases cm2 : x = s - 2; · subst cm2; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases cm1 : x = s - 1; · subst cm1; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  by_cases css : x = s; · subst css; unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr <;>
    (unfold gMp1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fBForm at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold gMp1Form P3_0; rw_ite)

/-- Helper closed form for `f_{lo - 1} = g^{lo - 2} ∘ gh` on `s = 3 * m + 2 ≥ 14`. -/
private def fLoM1Form (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 5 else if x = 2 then 1
  else if x = 3 then 6 else if x = 4 then 7
  else if x = s then 4 else if x = s - 1 then 3 else if x = s - 2 then s
  else if x = s - 3 then 2 else if x % 3 = 2 then x + 4
  else if x % 3 = 0 then x + 2 else x + 3

private theorem fLoM1Form_le {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    fLoM1Form (3 * m + 2) x ≤ 3 * m + 2 := by
  unfold fLoM1Form; repeat (any_goals (first | omega | (apply ite_le_elim <;> intro _)))

set_option maxHeartbeats 800000 in
private theorem fLoM1_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m - 2) (ghPerm (3 * m + 2) x) = fLoM1Form (3 * m + 2) x := by
  let s := 3 * m + 2
  rw [gPow_lo_sub2 hm (ghPerm_le hx), gInv2_eq (by omega) (gLoForm_le hm (ghPerm_le hx))]
  suffices ∀ z1 z2, ghPerm s x = z1 → gLoForm s z1 = z2 → gInv2Form s z2 = fLoM1Form s x from
    this _ _ rfl rfl
  intro z1 z2 h1 h2; rw [ghPerm_eq_ite (by omega) hx] at h1
  by_cases c0 : x = 0; · subst c0; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases c1 : x = 1; · subst c1; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases c2 : x = 2; · subst c2; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases c3 : x = 3; · subst c3; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases c4 : x = 4; · subst c4; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases c5 : x = 5; · subst c5; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases c6 : x = 6; · subst c6; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases cm5 : x = s - 5; · subst cm5; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases cm4 : x = s - 4; · subst cm4; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases cm3 : x = s - 3; · subst cm3; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases cm2 : x = s - 2; · subst cm2; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases cm1 : x = s - 1; · subst cm1; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  by_cases css : x = s; · subst css; rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr <;>
    (rw_ite_at h1; subst h1; unfold gLoForm at h2; rw_ite_at h2; subst h2; unfold gInv2Form fLoM1Form; rw_ite)

set_option maxHeartbeats 800000 in
/-- Exact closed form of `P4 = f_{lo + 2} ∘ f_{lo - 1}` for `(lo + 2, lo - 1, 1)`. -/
theorem P4_0_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPow (3 * m + 2) (lo0 m + 1) (ghPerm (3 * m + 2)
      (gPow (3 * m + 2) (lo0 m - 2) (ghPerm (3 * m + 2) x))) =
      P4_0 (3 * m + 2) x := by
  let s := 3 * m + 2
  rw [fLoM1_eq hm hx]
  have hf_le := fLoM1Form_le hm hx
  have hstep : gPow s (lo0 m + 1) (ghPerm s (fLoM1Form s x)) =
      gPerm s (gLoForm s (ghPerm s (fLoM1Form s x))) := by
    have h1 : gPow s (lo0 m + 1) (ghPerm s (fLoM1Form s x)) =
        gPerm s (gPow s (lo0 m) (ghPerm s (fLoM1Form s x))) := rfl
    rw [h1, gPow_lo_eq hm (ghPerm_le hf_le)]
  rw [hstep]
  suffices ∀ z1 z2 z3, fLoM1Form s x = z1 → ghPerm s z1 = z2 → gLoForm s z2 = z3 →
      gPerm s z3 = P4_0 s x from this _ _ _ rfl rfl rfl
  intro z1 z2 z3 h1 h2 h3
  have hz1 : z1 ≤ s := by rw [← h1]; exact hf_le
  have hz2 : z2 ≤ s := by rw [← h2]; exact ghPerm_le hz1
  have hz3 : z3 ≤ s := by rw [← h3]; exact gLoForm_le hm hz2
  rw [ghPerm_eq_ite (by omega) hz1] at h2
  rw [gPerm_eq_ite (by omega) hz3]
  by_cases c0 : x = 0; · subst c0; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases c1 : x = 1; · subst c1; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases c2 : x = 2; · subst c2; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases c3 : x = 3; · subst c3; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases c4 : x = 4; · subst c4; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases c5 : x = 5; · subst c5; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases cm5 : x = s - 5; · subst cm5; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases cm4 : x = s - 4; · subst cm4; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases cm3 : x = s - 3; · subst cm3; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases cm2 : x = s - 2; · subst cm2; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases cm1 : x = s - 1; · subst cm1; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  by_cases css : x = s; · subst css; unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr <;>
    (unfold fLoM1Form at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold gLoForm at h3; rw_ite_at h3; subst h3; unfold P4_0; rw_ite)

set_option maxHeartbeats 800000 in
/-- Exact closed form of `P5 = f_2 ∘ f_{lo - 1} ∘ g^{lo + 1}` for `(2, lo - 1, lo + 2)`. -/
theorem P5_0_eq {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m + 2) :
    gPerm (3 * m + 2) (ghPerm (3 * m + 2)
      (gPow (3 * m + 2) (lo0 m - 2) (ghPerm (3 * m + 2) (gPow (3 * m + 2) (lo0 m + 1) x)))) =
      P5_0 (3 * m + 2) x := by
  let s := 3 * m + 2
  have hstep : gPow s (lo0 m + 1) x = gPerm s (gLoForm s x) := by
    have h1 : gPow s (lo0 m + 1) x = gPerm s (gPow s (lo0 m) x) := rfl
    rw [h1, gPow_lo_eq hm hx]
  have hgl_le : gPerm s (gLoForm s x) ≤ s := gPerm_le (gLoForm_le hm hx)
  rw [hstep, fLoM1_eq hm hgl_le]
  suffices ∀ z1 z2 z3 z4, gLoForm s x = z1 → gPerm s z1 = z2 → fLoM1Form s z2 = z3 →
      ghPerm s z3 = z4 → gPerm s z4 = P5_0 s x from this _ _ _ _ rfl rfl rfl rfl
  intro z1 z2 z3 z4 h1 h2 h3 h4
  have hz1 : z1 ≤ s := by rw [← h1]; exact gLoForm_le hm hx
  have hz2 : z2 ≤ s := by rw [← h2]; exact gPerm_le hz1
  have hz3 : z3 ≤ s := by rw [← h3]; exact fLoM1Form_le hm hz2
  have hz4 : z4 ≤ s := by rw [← h4]; exact ghPerm_le hz3
  rw [gPerm_eq_ite (by omega) hz1] at h2
  rw [ghPerm_eq_ite (by omega) hz3] at h4
  rw [gPerm_eq_ite (by omega) hz4]
  by_cases c0 : x = 0; · subst c0; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c1 : x = 1; · subst c1; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c2 : x = 2; · subst c2; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c3 : x = 3; · subst c3; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c4 : x = 4; · subst c4; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c5 : x = 5; · subst c5; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c6 : x = 6; · subst c6; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c7 : x = 7; · subst c7; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases c8 : x = 8; · subst c8; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases cm3 : x = s - 3; · subst cm3; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases cm2 : x = s - 2; · subst cm2; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases cm1 : x = s - 1; · subst cm1; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  by_cases css : x = s; · subst css; unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite
  have hrm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hrm with hr | hr | hr <;>
    (unfold gLoForm at h1; rw_ite_at h1; subst h1; rw_ite_at h2; subst h2; unfold fLoM1Form at h3; rw_ite_at h3; subst h3; rw_ite_at h4; subst h4; unfold P5_0; rw_ite)

/-! ## 4. Exact Word-Action Lemmas for `P1..P5` and `1, 0^{p-1}` (ALL `s ≥ 14`) -/

private theorem range'_add_local (a m n : ℕ) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [List.range']
    rw [ih (a + 1), List.cons_append, show a + 1 + m = a + (m + 1) by omega]

private theorem rowStart_sm3_eq {s : ℕ} (hs : 14 ≤ s) :
    rowStart s (s - 3) = [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s, 0] := by
  unfold rowStart t1Pref
  rw [ite_eq_right (by omega : s - 3 ≠ 0)]
  have hsplit : List.range' 3 (s - 3) = List.range' 3 (s - 6) ++ [s - 3, s - 2, s - 1] := by
    rw [show s - 3 = (s - 6) + 3 by omega, range'_add_local, show 3 + (s - 6) = s - 3 by omega]
    have h3 : List.range' (s - 3) 3 = [s - 3, s - 3 + 1, s - 3 + 1 + 1] := rfl
    congr 1; rw [h3]; simp only [List.cons.injEq, and_true]; exact ⟨by omega, by omega, by omega⟩
  have h1 : (1 :: List.range' 3 (s - 3) ++ [2]) =
      (1 :: List.range' 3 (s - 6) ++ [s - 3]) ++ [s - 2, s - 1, 2] := by
    rw [hsplit]; simp [List.append_assoc]
  have hlen : (1 :: List.range' 3 (s - 6) ++ [s - 3]).length = s - 3 - 1 := by simp; omega
  rw [h1, ← hlen, List.rotate_append_length_eq]; simp [List.append_assoc]

theorem P1_0_action {s : ℕ} (hs : 14 ≤ s) :
    (rowStart s (s - 3)).map (P1_0 s) = t0Word s := by
  rw [rowStart_sm3_eq hs]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hm : (List.range' 3 (s - 6)).map (P1_0 s) = List.range' 7 (s - 6) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < s - 6 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold P1_0; split_ifs <;> omega
  have hv : P1_0 s (s - 2) = 3 ∧ P1_0 s (s - 1) = 4 ∧ P1_0 s 2 = 5 ∧ P1_0 s 1 = 6 ∧
      P1_0 s (s - 3) = 2 ∧ P1_0 s s = 1 ∧ P1_0 s 0 = 0 := by
    unfold P1_0; repeat (first | constructor | (split_ifs <;> omega))
  rw [hm, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
  unfold t0Word
  have hr : List.range' 3 (s - 2) = [3, 4, 5, 6] ++ List.range' 7 (s - 6) := by
    rw [show s - 2 = 4 + (s - 6) by omega, range'_add_local]; rfl
  rw [hr]

theorem P2_0_action {s : ℕ} (hs : 14 ≤ s) :
    (t0Word s).map (P2_0 s) = (t1Pref s ++ [s]).rotate 2 ++ [0] := by
  unfold t0Word
  have hsplit : List.range' 3 (s - 2) = List.range' 3 (s - 4) ++ [s - 1, s] := by
    rw [show s - 2 = (s - 4) + 2 by omega, range'_add_local, show 3 + (s - 4) = s - 1 by omega]
    simp only [List.range'_succ, List.range'_zero, show s - 1 + 1 = s by omega]
  rw [hsplit]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hm : (List.range' 3 (s - 4)).map (P2_0 s) = List.range' 4 (s - 4) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < s - 4 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold P2_0; split_ifs <;> omega
  have hv : P2_0 s (s - 1) = 2 ∧ P2_0 s s = s ∧ P2_0 s 2 = 1 ∧ P2_0 s 1 = 3 ∧ P2_0 s 0 = 0 := by
    unfold P2_0; repeat (first | constructor | (split_ifs <;> omega))
  rw [hm, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
  unfold t1Pref
  have htr : List.range' 3 (s - 3) = 3 :: List.range' 4 (s - 4) := by
    rw [show s - 3 = 1 + (s - 4) by omega, range'_add_local]; rfl
  rw [htr]; simp [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]

theorem P3_0_action {s : ℕ} (hs : 14 ≤ s) :
    (rowStart s 1).map (P3_0 s) = ((t1Pref s).rotate (s - 4) ++ [s]).rotate 2 ++ [0] := by
  have hrow1 : rowStart s 1 = [1, 3] ++ List.range' 4 (s - 5) ++ [s - 1, 2, s, 0] := by
    unfold rowStart t1Pref; simp only [show (1 : ℕ) ≠ 0 by omega, ite_false, Nat.sub_self, List.rotate_zero]
    have hr : List.range' 3 (s - 3) = [3] ++ List.range' 4 (s - 5) ++ [s - 1] := by
      rw [show s - 3 = 1 + ((s - 5) + 1) by omega, range'_add_local, range'_add_local,
        show 3 + 1 = 4 by rfl, show 4 + (s - 5) = s - 1 by omega]
      simp [List.append_assoc]
    rw [hr]; simp [List.append_assoc]
  rw [hrow1]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hm : (List.range' 4 (s - 5)).map (P3_0 s) = List.range' 3 (s - 5) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < s - 5 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold P3_0; split_ifs <;> omega
  have hv : P3_0 s 1 = 2 ∧ P3_0 s 3 = 1 ∧ P3_0 s (s - 1) = s ∧ P3_0 s 2 = s - 2 ∧
      P3_0 s s = s - 1 ∧ P3_0 s 0 = 0 := by
    unfold P3_0; repeat (first | constructor | (split_ifs <;> omega))
  rw [hm, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
  -- Simplify RHS: `(t1Pref s).rotate (s - 4) = [s - 2, s - 1, 2, 1] ++ range' 3 (s - 5)`!
  have ht1 : (t1Pref s).rotate (s - 4) = [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 5) := by
    have h := rowStart_sm3_eq hs
    unfold rowStart at h; rw [ite_eq_right (by omega : s - 3 ≠ 0)] at h
    have hsub : s - 3 - 1 = s - 4 := by omega
    rw [hsub] at h
    have htake := congrArg (List.take (s - 1)) h
    have hl1 : ((t1Pref s).rotate (s - 4)).length = s - 1 := by rw [List.length_rotate, t1Pref_length (by omega)]
    have hl2 : ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3]).length = s - 1 := by simp; omega
    have hr5 : List.range' 3 (s - 6) ++ [s - 3] = List.range' 3 (s - 5) := by
      rw [show s - 5 = (s - 6) + 1 by omega, range'_add_local, show 3 + (s - 6) = s - 3 by omega]; rfl
    rw [List.take_left' hl1] at htake
    have h2 : ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s, 0]).take (s - 1) =
        [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3] := by
      rw [show [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s, 0] =
        ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3]) ++ [s, 0] by simp [List.append_assoc],
        List.take_left' hl2]
    rw [h2, List.append_assoc, hr5] at htake
    exact htake
  rw [ht1]; simp [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]

theorem P4_0_action {s : ℕ} (hs : 14 ≤ s) :
    (rowStart s 1).map (P4_0 s) = (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 4) ++ [0] := by
  have hrow1 : rowStart s 1 = [1, 3, 4, 5] ++ List.range' 6 (s - 6) ++ [2, s, 0] := by
    unfold rowStart t1Pref; simp only [show (1 : ℕ) ≠ 0 by omega, ite_false, Nat.sub_self, List.rotate_zero]
    have hr : List.range' 3 (s - 3) = [3, 4, 5] ++ List.range' 6 (s - 6) := by
      rw [show s - 3 = 3 + (s - 6) by omega, range'_add_local]; rfl
    rw [hr]; simp [List.append_assoc]
  rw [hrow1]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hm : (List.range' 6 (s - 6)).map (P4_0 s) = List.range' 3 (s - 6) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < s - 6 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold P4_0; split_ifs <;> omega
  have hv : P4_0 s 1 = s - 1 ∧ P4_0 s 3 = s ∧ P4_0 s 4 = 2 ∧ P4_0 s 5 = 1 ∧
      P4_0 s 2 = s - 3 ∧ P4_0 s s = s - 2 ∧ P4_0 s 0 = 0 := by
    unfold P4_0; repeat (first | constructor | (split_ifs <;> omega))
  rw [hm, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
  have hr : List.range' 3 (s - 2) = List.range' 3 (s - 4) ++ [s - 1, s] := by
    rw [show s - 2 = (s - 4) + 2 by omega, range'_add_local, show 3 + (s - 4) = s - 1 by omega]
    simp only [List.range'_succ, List.range'_zero, show s - 1 + 1 = s by omega]
  have hr2 : List.range' 3 (s - 4) = List.range' 3 (s - 6) ++ [s - 3, s - 2] := by
    rw [show s - 4 = (s - 6) + 2 by omega, range'_add_local, show 3 + (s - 6) = s - 3 by omega]
    simp only [List.range'_succ, List.range'_zero, show s - 3 + 1 = s - 2 by omega]
  have hlen : (List.range' 3 (s - 4)).length = s - 4 := by simp
  have hrot : (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 4) = [s - 1, s, 2, 1] ++ List.range' 3 (s - 4) := by
    rw [hr, List.append_assoc, show [s - 1, s] ++ [2, 1] = [s - 1, s, 2, 1] from rfl]
    simpa [hlen] using List.rotate_append_length_eq (List.range' 3 (s - 4)) [s - 1, s, 2, 1]
  rw [hrot, hr2]; simp [List.append_assoc]

theorem P5_0_action {s : ℕ} (hs : 14 ≤ s) :
    (t0Word s).map (P5_0 s) = ((t1Pref s).rotate (s - 4) ++ [s]).rotate (s - 2) ++ [0] := by
  unfold t0Word
  have hr : List.range' 3 (s - 2) = [3, 4, 5, 6, 7, 8] ++ List.range' 9 (s - 8) := by
    rw [show s - 2 = 6 + (s - 8) by omega, range'_add_local]; rfl
  rw [hr]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hm : (List.range' 9 (s - 8)).map (P5_0 s) = List.range' 3 (s - 8) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < s - 8 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold P5_0; split_ifs <;> omega
  have hv : P5_0 s 3 = s - 3 ∧ P5_0 s 4 = s ∧ P5_0 s 5 = s - 2 ∧ P5_0 s 6 = s - 1 ∧
      P5_0 s 7 = 2 ∧ P5_0 s 8 = 1 ∧ P5_0 s 2 = s - 5 ∧ P5_0 s 1 = s - 4 ∧ P5_0 s 0 = 0 := by
    unfold P5_0; repeat (first | constructor | (split_ifs <;> omega))
  rw [hm, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]
  -- Simplify RHS: `(t1Pref s).rotate (s - 4) ++ [s] = ([s - 2, s - 1, 2, 1] ++ range' 3 (s - 8) ++ [s - 5, s - 4]) ++ [s - 3, s]`
  have ht1 : (t1Pref s).rotate (s - 4) ++ [s] =
      ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 8) ++ [s - 5, s - 4]) ++ [s - 3, s] := by
    have h := rowStart_sm3_eq hs
    unfold rowStart at h; rw [ite_eq_right (by omega : s - 3 ≠ 0)] at h
    rw [show s - 3 - 1 = s - 4 by omega] at h
    have htake := congrArg (List.take s) h
    have hl1 : ((t1Pref s).rotate (s - 4) ++ [s]).length = s := by
      simp [t1Pref]; omega
    have hl2 : ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s]).length = s := by simp; omega
    have hL : (((t1Pref s).rotate (s - 4) ++ [s, 0]).take s) = (t1Pref s).rotate (s - 4) ++ [s] := by
      rw [show (t1Pref s).rotate (s - 4) ++ [s, 0] = ((t1Pref s).rotate (s - 4) ++ [s]) ++ [0] by simp [List.append_assoc],
        List.take_left' hl1]
    have hR : (([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s, 0]).take s) =
        [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s] := by
      rw [show [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s, 0] =
        ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3, s]) ++ [0] by simp [List.append_assoc],
        List.take_left' hl2]
    rw [hL, hR] at htake
    have hr6 : List.range' 3 (s - 6) = List.range' 3 (s - 8) ++ [s - 5, s - 4] := by
      rw [show s - 6 = (s - 8) + 2 by omega, range'_add_local, show 3 + (s - 8) = s - 5 by omega]
      simp only [List.range'_succ, List.range'_zero, show s - 5 + 1 = s - 4 by omega]
    rw [htake, hr6]; simp [List.append_assoc]
  have hlen : ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 8) ++ [s - 5, s - 4]).length = s - 2 := by simp; omega
  have hrot : ((t1Pref s).rotate (s - 4) ++ [s]).rotate (s - 2) =
      [s - 3, s] ++ ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 8) ++ [s - 5, s - 4]) := by
    rw [ht1]
    have h := List.rotate_append_length_eq ([s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 8) ++ [s - 5, s - 4]) [s - 3, s]
    rwa [hlen] at h
  rw [hrot]; simp [List.append_assoc]

/-- Exact block-2 action of `g ∘ h ∘ gInv` for `1, 0^{p-1}` (works for ALL `s ≥ 14`). -/
theorem perm_1_zero_p_block2_eq_t0 {s : ℕ} (hs : 14 ≤ s) :
    (((t1Pref s).rotate 0 ++ [s]).rotate 2 ++ [0]).map (fun x => ghPerm s (gInv s x)) = t0Word s := by
  have hpe : ∀ x ≤ s, ghPerm s (gInv s x) =
      if x = 0 then 0 else if x = 1 then 2 else if x = 2 then s - 1
      else if x = 3 then 1 else if x = s then s else x - 1 := by
    intro x hx
    suffices ∀ z, gInv s x = z → ghPerm s z =
        if x = 0 then 0 else if x = 1 then 2 else if x = 2 then s - 1
        else if x = 3 then 1 else if x = s then s else x - 1 from this _ rfl
    intro z h1
    have hz : z ≤ s := by rw [← h1]; exact gInv_le (by omega) hx
    rw [gInv_eq_ite hs hx] at h1
    rw [ghPerm_eq_ite hs hz]
    by_cases h0 : x = 0; · subst h0; rw_ite_at h1; subst h1; rw_ite
    by_cases h1c : x = 1; · subst h1c; rw_ite_at h1; subst h1; rw_ite
    by_cases h2 : x = 2; · subst h2; rw_ite_at h1; subst h1; rw_ite
    by_cases h3 : x = 3; · subst h3; rw_ite_at h1; subst h1; rw_ite
    by_cases hm2 : x = s - 2; · subst hm2; rw_ite_at h1; subst h1; rw_ite
    by_cases hm1 : x = s - 1; · subst hm1; rw_ite_at h1; subst h1; rw_ite
    by_cases hss : x = s; · subst hss; rw_ite_at h1; subst h1; rw_ite
    rw_ite_at h1; subst h1; rw_ite
  have hbl : ((t1Pref s).rotate 0 ++ [s]).rotate 2 ++ [0] =
      List.range' 4 (s - 4) ++ [2, s, 1, 3, 0] := by
    unfold t1Pref
    have hr1 : List.range' 3 (s - 3) = 3 :: List.range' 4 (s - 4) := by
      rw [show s - 3 = 1 + (s - 4) by omega, range'_add_local]; rfl
    rw [hr1]; simp [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
  rw [hbl]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hm : (List.range' 4 (s - 4)).map (fun x => ghPerm s (gInv s x)) = List.range' 3 (s - 4) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < s - 4 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [hpe (4 + i) (by omega)]; split_ifs <;> omega
  have ht : List.range' 3 (s - 4) ++ [s - 1, s] = List.range' 3 (s - 2) := by
    rw [show s - 2 = (s - 4) + 2 by omega, range'_add_local, show 3 + (s - 4) = s - 1 by omega]
    simp only [List.range'_succ, List.range'_zero, show s - 1 + 1 = s by omega]
  rw [hm, hpe 2 (by omega), hpe s (by omega), hpe 1 (by omega), hpe 3 (by omega), hpe 0 (by omega)]
  unfold t0Word; rw [← ht]
  simp [ite_eq_right (by omega : (2 : ℕ) ≠ s), ite_eq_right (by omega : (1 : ℕ) ≠ s),
    ite_eq_right (by omega : (3 : ℕ) ≠ s), ite_eq_right (by omega : s ≠ 0),
    ite_eq_right (by omega : s ≠ 1), ite_eq_right (by omega : s ≠ 2),
    ite_eq_right (by omega : s ≠ 3), List.append_assoc]

/-! ## 5. Unconditional All-`m ≥ 4` Forbidden Macro-Cell Theorems on `IsSymChain (3 * m + 3)` -/

/-- Generic `forbid` from `cellSeqPerm s cs = id` on `{0..s}`. -/
theorem forbid_of_cellSeqPerm_id {s : ℕ} (hs : 9 ≤ s) {cs : List CellSpec}
    (hcs_ne : cs ≠ []) (hid : ∀ x ≤ s, cellSeqPerm s cs x = x)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (L ++ Q :: rest))
    (hmap : L.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten)
    (hQbig : 3 < Q.length) : False := by
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    cases cs with
    | nil => contradiction
    | cons c _ => cases c <;> simp [cellDef, zeroCellDef, oneCellDef] at hmap
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Q' :: rest') := by simpa [L', Q', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = (t0Word s).map id := by
    intro hne
    have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩
    simp only [hLhd, List.head_map, hvf, List.map_id]
  have hL'ne : L' ≠ [] := by simpa [L'] using hLne
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract hs cs (id_bij (s + 1)).1 (id_bij (s + 1)).2
    hrel' hmap' (by simpa [Q'] using hQbig) hstart hL'ne
  have hQeq : Q'.head hQ'ne = t0Word s := by
    rw [hQ'h]; conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx =>
      hid x (by have := ((t0Word_perm0 (by omega)).2.2 x).mp hx; omega)
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v) (L'.flatten ++ (Q' :: rest').flatten) by
    rw [← List.flatten_append]; exact hrel'.classes)
  obtain ⟨hP0'ne, hP0'h⟩ := hstart hL'ne
  have hP0mem : t0Word s ∈ L'.flatten := by
    rw [← show (L'.head hL'ne).head hP0'ne = t0Word s by simpa using hP0'h]
    exact List.mem_flatten.mpr ⟨L'.head hL'ne, List.head_mem hL'ne, List.head_mem hP0'ne⟩
  have hQmem : t0Word s ∈ (Q' :: rest').flatten := by
    rw [← hQeq]
    exact List.mem_flatten.mpr ⟨Q', List.mem_cons_self, List.head_mem hQ'ne⟩
  exact hpw.2.2 _ hP0mem _ hQmem (List.IsRotated.refl _)

/-- **Rule 1 (`forbid_zero_p`)**: `0^p` followed by `Q` (`3 < Q.length`) is forbidden for ALL `m ≥ 4`. -/
theorem forbid_zero_p {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      ((List.replicate (pOrd0 m) CellSpec.z0).map (cellDef (3 * m + 2))).flatten)
    (hQbig : 3 < Q.length) : False := by
  have hp : 1 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  exact forbid_of_cellSeqPerm_id (s := 3 * m + 2) (by omega)
    (by intro h; have := congrArg List.length h; simp at this; omega)
    (fun x hx => by rw [cellSeqPerm_rep_z0]; exact gPow_p_id hm hx)
    hchain hmap hQbig

/-- Helper: extract `F1.head = (rowStart s 1).map ν` and `F1[j]` from `Q :: F1 :: F2` after `cs`. -/
private theorem extract_F1_after_cs {s : ℕ} (hs : 14 ≤ s) (cs : List CellSpec) (hcs_ne : cs ≠ [])
    {L : List (List (List ℕ))} {Q F1 F2 : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (L ++ Q :: F1 :: F2 :: rest))
    (hmap : L.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten)
    (hQlen : Q.length = s - 2) (hF1len : F1.length = s) (hF2len : F2.length = s) :
    ∃ (f : ℕ → ℕ),
      let L' := L.map (List.map (List.map f))
      let Q' := Q.map (List.map f)
      let F1' := F1.map (List.map f)
      let F2' := F2.map (List.map f)
      let rest' := rest.map (List.map (List.map f))
      IsSymChain (s + 1) (L' ++ Q' :: F1' :: F2' :: rest') ∧
      L'.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten ∧
      (∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = t0Word s) ∧
      (∃ hne : F1' ≠ [], F1'.head hne = (rowStart s 1).map (cellSeqPerm s cs)) ∧
      F1'[2]'(by simp [F1', hF1len]; omega) =
        (((t1Pref s).rotate 0 ++ [s]).rotate 2 ++ [0]).map (cellSeqPerm s cs) := by
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    cases cs with | nil => contradiction | cons c _ => cases c <;> simp [cellDef, zeroCellDef, oneCellDef] at hmap
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  refine ⟨f, ?_⟩
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let F1' := F1.map (List.map f)
  let F2' := F2.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Q' :: F1' :: F2' :: rest') := by
    simpa [L', Q', F1', F2', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = t0Word s := by
    intro hne; have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩; simp only [hLhd, List.head_map, hvf]
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract (by omega : 9 ≤ s) cs (id_bij (s + 1)).1 (id_bij (s + 1)).2
    hrel' hmap' (by simp [Q', hQlen]; omega)
    (fun hne => by obtain ⟨hp, hh⟩ := hstart hne; exact ⟨hp, by simpa using hh⟩)
    (by simpa [L'] using hLne)
  let ν := cellSeqPerm s cs
  let νi := cellSeqInv s cs
  have hνbij := cellSeq_bij (by omega : 9 ≤ s) cs
  have hQsub : IsSymChain (s + 1) (Q' :: [F1', F2'] ++ rest') :=
    hrel'.infix ⟨L', [], by simp [List.append_assoc]⟩
  have hQrel : IsSymChain (s + 1) ((Q' :: [F1', F2'] ++ rest').map (List.map (List.map νi))) :=
    hQsub.map_bij hνbij.2 hνbij.1
  let Qr := Q'.map (List.map νi)
  let F1r := F1'.map (List.map νi)
  let F2r := F2'.map (List.map νi)
  have hQrne : Qr ≠ [] := by simpa [Qr] using hQ'ne
  have hQrh : Qr.head hQrne = t0Word s := by
    rw [List.head_map, hQ'h, List.map_map]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx => (hνbij.1 x (((t0Word_perm0 (by omega)).2.2 x).mp hx)).2
  have hF1rne : F1r ≠ [] := hQrel.pieces_ne F1r (by simp [F1r])
  have hF2rne : F2r ≠ [] := hQrel.pieces_ne F2r (by simp [F2r])
  have hQrd : List.IsChain (DoorEq (s + 1)) Qr :=
    isChain_doorEq_of_sym (by omega) (hQrel.words Qr (by simp [Qr]))
      (hQrel.doors Qr (by simp [Qr])) (hQrel.classes.sublist (List.sublist_flatten_of_mem (by simp [Qr])))
  have hF1rd : List.IsChain (DoorEq (s + 1)) F1r :=
    isChain_doorEq_of_sym (by omega) (hQrel.words F1r (by simp [F1r]))
      (hQrel.doors F1r (by simp [F1r])) (hQrel.classes.sublist (List.sublist_flatten_of_mem (by simp [F1r])))
  have hF2rd : List.IsChain (DoorEq (s + 1)) F2r :=
    isChain_doorEq_of_sym (by omega) (hQrel.words F2r (by simp [F2r]))
      (hQrel.doors F2r (by simp [F2r])) (hQrel.classes.sublist (List.sublist_flatten_of_mem (by simp [F2r])))
  have hdisj_3 : ∀ i j (_ : i < 3) (_ : j < 3), i < j →
      ∀ u ∈ ([Qr, F1r, F2r][i]'(by omega)), ∀ v ∈ ([Qr, F1r, F2r][j]'(by omega)), ¬ u ~r v := by
    intro i j hi hj hij u hu v hv
    have hcl : List.Pairwise (fun a b => ¬ a ~r b) (Qr ++ (F1r ++ F2r)) := by
      have hsub := hQrel.infix (L' := [Qr, F1r, F2r]) ⟨[], rest'.map (List.map (List.map νi)), by simp [Qr, F1r, F2r]⟩
      simpa [List.flatten_cons, List.append_assoc] using hsub.classes
    have hpw := List.pairwise_append.mp hcl
    interval_cases i <;> interval_cases j <;> try omega
    · exact hpw.2.2 u hu v (List.mem_append_left _ hv)
    · exact hpw.2.2 u hu v (List.mem_append_right _ hv)
    · exact (List.pairwise_append.mp hpw.2.1).2.2 u hu v hv
  have hseam1 : WLink (s + 1) 3 (Qr.getLast hQrne) (F1r.head hF1rne) :=
    (List.isChain_cons_cons.mp hQrel.seams).1 hQrne hF1rne
  have hseam2 : WLink (s + 1) 3 (F1r.getLast hF1rne) (F2r.head hF2rne) :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hQrel.seams).2).1 hF1rne hF2rne
  have hcba := d2_to_full_run_is_cba_0 (U := List.range' 3 (s - 2) ++ [2]) (a := 1) (c := 0)
    (by omega : 5 ≤ s + 1) (by simp; omega)
    hQrne (by rw [hQrh, t0Word_split (by omega)]) hQrd (by simp [Qr, Q', hQlen])
    hF1rne hF1rd (by simp [F1r, F1', hF1len]) hF2rne hF2rd (by simp [F2r, F2', hF2len])
    (hQrel.words Qr (by simp [Qr])) (hQrel.words F1r (by simp [F1r])) (hQrel.words F2r (by simp [F2r]))
    hseam1 hseam2 (hdisj_3 0 1 (by omega) (by omega) (by omega))
    (hdisj_3 0 2 (by omega) (by omega) (by omega))
    (hdisj_3 1 2 (by omega) (by omega) (by omega))
  have hF1rh : F1r.head hF1rne = rowStart s 1 := by
    rw [hcba, Nat.add_sub_cancel, cbaW_t0_exit (by omega) hQrne hQrh hQrd (by simp [Qr, Q', hQlen])]
  have hF1'ne : F1' ≠ [] := by simpa [F1r] using hF1rne
  have hF1'h : F1'.head hF1'ne = (rowStart s 1).map ν := by
    have hm := congrArg (List.map ν) hF1rh
    rw [List.head_map, List.map_map] at hm
    have hL : (F1'.head hF1'ne).map (ν ∘ νi) = F1'.head hF1'ne := by
      conv_rhs => rw [← List.map_id (F1'.head hF1'ne)]
      exact List.map_congr_left fun x hx =>
        (hνbij.2 x (((hrel'.words F1' (by simp) _ (List.head_mem hF1'ne)).2.2 x).mp hx)).2
    rw [hL] at hm; exact hm
  have hB1 : ((t1Pref s).rotate 0 ++ [s]).length = s := by simp [t1Pref]; omega
  have hF1r_blk2 : F1r[2]'(by simp [F1r, F1', hF1len]; omega) =
      ((t1Pref s).rotate 0 ++ [s]).rotate 2 ++ [0] :=
    getElem_of_door_chain (by omega : 2 ≤ s + 1) F1r ((t1Pref s).rotate 0 ++ [s]) 0 hB1
      (head?_of_head hF1rne (by simpa [rowStart] using hF1rh)) hF1rd 2 (by simp [F1r, F1', hF1len]; omega)
  have hF1'_blk2 : F1'[2]'(by simp [F1', hF1len]; omega) =
      (((t1Pref s).rotate 0 ++ [s]).rotate 2 ++ [0]).map ν := by
    have hm := congrArg (List.map ν) hF1r_blk2
    have hL : (F1r[2]'(by simp [F1r, F1', hF1len]; omega)).map ν =
        F1'[2]'(by simp [F1', hF1len]; omega) := by
      simp only [F1r, List.getElem_map, List.map_map]
      conv_rhs => rw [← List.map_id (F1'[2]'(by simp [F1', hF1len]; omega))]
      exact List.map_congr_left fun x hx =>
        (hνbij.2 x (((hrel'.words F1' (by simp) _ (List.getElem_mem _)).2.2 x).mp hx)).2
    rw [hL] at hm; exact hm
  exact ⟨hrel', hmap', hstart, ⟨hF1'ne, hF1'h⟩, hF1'_blk2⟩

/-- **Rule 2 (`forbid_1_zero_p`)**: `1, 0^{p-1}` followed by `Q :: F1 :: F2` is forbidden for ALL `m ≥ 4`. -/
theorem forbid_1_zero_p {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q F1 F2 : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: F1 :: F2 :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      ((CellSpec.z1 :: List.replicate (pOrd0 m - 1) CellSpec.z0).map (cellDef (3 * m + 2))).flatten)
    (hQlen : Q.length = 3 * m) (hF1len : F1.length = 3 * m + 2) (hF2len : F2.length = 3 * m + 2) :
    False := by
  let s := 3 * m + 2
  let cs : List CellSpec := .z1 :: List.replicate (pOrd0 m - 1) .z0
  obtain ⟨f, hrel', _, hstart, _, hblk2⟩ :=
    extract_F1_after_cs (s := s) (by omega) cs (by simp [cs]) hchain hmap hQlen hF1len hF2len
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let F1' := F1.map (List.map f)
  let F2' := F2.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hblk_eq : F1'[2]'(by simp [F1', hF1len]; omega) = t0Word s := by
    have hperm : ∀ x ∈ (((t1Pref s).rotate 0 ++ [s]).rotate 2 ++ [0]),
        cellSeqPerm s cs x = ghPerm s (gInv s x) := by
      intro x hx
      have hxle : x ≤ s := by
        simp only [List.mem_append, List.mem_rotate, List.mem_cons, List.not_mem_nil, or_false,
          t1Pref, List.mem_range'_1] at hx
        omega
      show ghPerm s (cellSeqPerm s (List.replicate (pOrd0 m - 1) .z0) x) = _
      rw [cellSeqPerm_rep_z0, gPow_p_sub1 hm hxle]
    rw [hblk2, List.map_congr_left hperm, perm_1_zero_p_block2_eq_t0 (by omega)]
  have hL'ne : L' ≠ [] := by
    intro h; have hLnil : L = [] := List.map_eq_nil_iff.mp h
    subst hLnil; simp [cs, cellDef, oneCellDef] at hmap
  obtain ⟨hP0'ne, hP0'h⟩ := hstart hL'ne
  have hP0mem : t0Word s ∈ L'.flatten := by
    rw [← hP0'h]; exact List.mem_flatten.mpr ⟨L'.head hL'ne, List.head_mem hL'ne, List.head_mem hP0'ne⟩
  have hF1mem : t0Word s ∈ (Q' :: F1' :: F2' :: rest').flatten := by
    rw [← hblk_eq]; exact List.mem_flatten.mpr ⟨F1', by simp, List.getElem_mem _⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
    (L'.flatten ++ (Q' :: F1' :: F2' :: rest').flatten) by rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hP0mem _ hF1mem (List.IsRotated.refl _)

/-- **Rule 3 (`forbid_ac_R`)**: `(a, c)^R` followed by `Q` (`3 < Q.length`) is forbidden for ALL `m ≥ 4`. -/
theorem forbid_ac_R {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      (((List.replicate (m0Order m) (runA0 m ++ runC0 m)).flatten).map (cellDef (3 * m + 2))).flatten)
    (hQbig : 3 < Q.length) : False := by
  have hRpos : 3 ≤ m0Order m := (m0Order_bounds hm).1
  have hne : (List.replicate (m0Order m) (runA0 m ++ runC0 m)).flatten ≠ [] := by
    rw [show m0Order m = (m0Order m - 1) + 1 by omega, List.replicate_succ, List.flatten_cons]
    unfold runA0; simp
  have hid : ∀ x ≤ 3 * m + 2,
      cellSeqPerm (3 * m + 2) (List.replicate (m0Order m) (runA0 m ++ runC0 m)).flatten x = x := by
    intro x hx
    have hrep : ∀ k, cellSeqPerm (3 * m + 2) (List.replicate k (runA0 m ++ runC0 m)).flatten x =
        iterPerm (m0Closed (3 * m + 2)) k x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, cellSeqPerm_append, ih, iterPerm]
        exact cellSeqPerm_AC0 hm (iterPerm_m0Closed_le (by omega) hx)
    rw [hrep, m0Closed_pow_m0Order_id hm hx]
  exact forbid_of_cellSeqPerm_id (s := 3 * m + 2) (by omega) hne hid hchain hmap hQbig

/-- **Rule 4 (`forbid_ca_R`)**: `(c, a)^R` followed by `Q` (`3 < Q.length`) is forbidden for ALL `m ≥ 4`. -/
theorem forbid_ca_R {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      (((List.replicate (m0Order m) (runC0 m ++ runA0 m)).flatten).map (cellDef (3 * m + 2))).flatten)
    (hQbig : 3 < Q.length) : False := by
  let s := 3 * m + 2
  have hRpos : 3 ≤ m0Order m := (m0Order_bounds hm).1
  have hne : (List.replicate (m0Order m) (runC0 m ++ runA0 m)).flatten ≠ [] := by
    rw [show m0Order m = (m0Order m - 1) + 1 by omega, List.replicate_succ, List.flatten_cons]
    unfold runC0; simp
  have hconj : ∀ (k : ℕ),
      (List.replicate k (runC0 m ++ runA0 m)).flatten ++ runC0 m =
        runC0 m ++ (List.replicate k (runA0 m ++ runC0 m)).flatten := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih,
        List.replicate_succ, List.flatten_cons]; simp [List.append_assoc]
  have hid : ∀ x ≤ s,
      cellSeqPerm s (List.replicate (m0Order m) (runC0 m ++ runA0 m)).flatten x = x := by
    intro x hx
    have hbij := cellSeq_bij (s := s) (by omega) (runC0 m)
    let y := cellSeqInv s (runC0 m) x
    have hy : y ≤ s := by have := (hbij.2 x (by omega)).1; omega
    have hcy : cellSeqPerm s (runC0 m) y = x := (hbij.2 x (by omega)).2
    have h1 : cellSeqPerm s ((List.replicate (m0Order m) (runC0 m ++ runA0 m)).flatten ++ runC0 m) y =
        cellSeqPerm s (runC0 m ++ (List.replicate (m0Order m) (runA0 m ++ runC0 m)).flatten) y := by
      rw [hconj]
    simp only [cellSeqPerm_append, hcy] at h1
    have hrep : ∀ k, cellSeqPerm s (List.replicate k (runA0 m ++ runC0 m)).flatten y =
        iterPerm (m0Closed s) k y := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, cellSeqPerm_append, ih, iterPerm]
        exact cellSeqPerm_AC0 hm (iterPerm_m0Closed_le (by omega) hy)
    rw [hrep, m0Closed_pow_m0Order_id hm hy, hcy] at h1
    exact h1
  exact forbid_of_cellSeqPerm_id (s := s) (by omega) hne hid hchain hmap hQbig

/-- Helper: extract first cell's piece `P0'`, its full pieces `F'`, and `Q'` after `cs = .z0 :: cs'`. -/
private theorem extract_first_z0_and_Q {s : ℕ} (hs : 14 ≤ s) (cs' : List CellSpec)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (L ++ Q :: rest))
    (hmap : L.map (fun P => s - P.length) = ((CellSpec.z0 :: cs').map (cellDef s)).flatten)
    (hQbig : 3 < Q.length) :
    ∃ (f : ℕ → ℕ),
      let L' := L.map (List.map (List.map f))
      let Q' := Q.map (List.map f)
      let rest' := rest.map (List.map (List.map f))
      IsSymChain (s + 1) (L' ++ Q' :: rest') ∧
      (∀ (r : ℕ), r < s - 2 → (List.range' 3 (s - 2) ++ [2, 1]).rotate r ++ [0] ∈ L'.flatten) ∧
      (∀ (j : ℕ) (r : ℕ), 1 ≤ j → j ≤ s - 3 → r < s →
        ((t1Pref s).rotate (j - 1) ++ [s]).rotate r ++ [0] ∈ L'.flatten) ∧
      (∃ hQne : Q' ≠ [], Q'.head hQne = (t0Word s).map (cellSeqPerm s (.z0 :: cs'))) := by
  have hLne : L ≠ [] := by
    intro h; subst h; simp [cellDef, zeroCellDef] at hmap
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  refine ⟨f, ?_⟩
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = ((CellSpec.z0 :: cs').map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Q' :: rest') := by simpa [L', Q', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = (t0Word s).map id := by
    intro hne; have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩; simp only [hLhd, List.head_map, hvf, List.map_id]
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract (by omega : 9 ≤ s) (.z0 :: cs')
    (id_bij (s + 1)).1 (id_bij (s + 1)).2 hrel' hmap' (by simpa [Q'] using hQbig) hstart (by simpa [L'] using hLne)
  have hL'sz : ∀ P ∈ L', P.length ≤ s := fun P hP => hrel'.size_le P (by simp [hP])
  obtain ⟨P0', F', Ltail', hL'eq, hP0'len, hF'len, hF'full, hLtail_map⟩ :=
    cell_def_of_map_eq hL'sz (by simpa [cellDef, zeroCellDef] using hmap')
  have hP0'ne : P0' ≠ [] := hrel'.pieces_ne P0' (by simp [hL'eq])
  have hP0'h : P0'.head hP0'ne = t0Word s := by
    obtain ⟨_, hh⟩ := hstart (by simp [hL'eq]); simpa [hL'eq] using hh
  have hP0'door : List.IsChain (DoorEq (s + 1)) P0' :=
    isChain_doorEq_of_sym (by omega) (hrel'.words P0' (by simp [hL'eq]))
      (hrel'.doors P0' (by simp [hL'eq]))
      (hrel'.classes.sublist (List.sublist_flatten_of_mem (by simp [hL'eq])))
  -- Next piece after `P0' :: F'` has length `> 2` (either head of `Ltail'` or `Q'`!):
  have hnext_cell : ∃ Q1 R1, Ltail' ++ Q' :: rest' = Q1 :: R1 ∧ 2 < Q1.length := by
    cases Ltail' with
    | nil => exact ⟨Q', rest', rfl, by simp [Q']; omega⟩
    | cons Q1 t =>
      refine ⟨Q1, t ++ Q' :: rest', rfl, ?_⟩
      cases cs' with
      | nil => simp at hLtail_map
      | cons c' _ =>
        have hq1d : s - Q1.length = 2 := by
          cases c' <;> simp [cellDef, zeroCellDef, oneCellDef] at hLtail_map <;> exact hLtail_map.1
        have hle := hL'sz Q1 (by simp [hL'eq]); omega
  obtain ⟨Q1, R1, hQR1, hQ1big⟩ := hnext_cell
  have hchain_c0 : IsSymChain (s + 1) (P0' :: F' ++ Q1 :: R1) := by
    have : L' ++ Q' :: rest' = P0' :: F' ++ (Ltail' ++ Q' :: rest') := by simp [hL'eq, List.append_assoc]
    rwa [this, hQR1] at hrel'
  obtain ⟨hF'heads, _⟩ := cell_extract_core (s := s) (r := s - 3) (by omega) (by omega) le_rfl
    hchain_c0 ⟨hP0'ne, hP0'h⟩ hP0'len hF'len hF'full (by omega)
  refine ⟨hrel', ?_, ?_, ⟨hQ'ne, hQ'h⟩⟩
  · intro r hr
    have hB : (List.range' 3 (s - 2) ++ [2, 1]).length = s := by simp; omega
    have hblk := getElem_of_door_chain (by omega : 2 ≤ s + 1) P0' (List.range' 3 (s - 2) ++ [2, 1]) 0 hB
      (head?_of_head hP0'ne (by rw [hP0'h]; unfold t0Word; simp [List.append_assoc])) hP0'door r (by omega)
    rw [← hblk]; exact List.mem_flatten.mpr ⟨P0', by show P0' ∈ L'; simp [hL'eq], List.getElem_mem (by omega)⟩
  · intro j r hj1 hj2 hr
    have hj_lt : j - 1 < F'.length := by omega
    obtain ⟨hFne, hFh⟩ := hF'heads (j - 1) (by omega)
    have hFmem : F'[j - 1]'hj_lt ∈ L' := by simp [hL'eq, List.getElem_mem]
    have hFdoor : List.IsChain (DoorEq (s + 1)) (F'[j - 1]'hj_lt) :=
      isChain_doorEq_of_sym (by omega) (hrel'.words _ (by simp [hFmem]))
        (hrel'.doors _ (by simp [hFmem]))
        (hrel'.classes.sublist (List.sublist_flatten_of_mem (by simp [hFmem])))
    have hB : ((t1Pref s).rotate (j - 1) ++ [s]).length = s := by
      simp [t1Pref]; omega
    have hFh' : (F'[j - 1]'hj_lt).head hFne = ((t1Pref s).rotate (j - 1) ++ [s]) ++ [0] := by
      rw [hFh]; unfold rowStart; rw [ite_eq_right (by omega : j - 1 + 1 ≠ 0)]
      simp [show j - 1 + 1 - 1 = j - 1 by omega, List.append_assoc]
    have hFlen_j : (F'[j - 1]'hj_lt).length = s := hF'full _ (List.getElem_mem _)
    have hblk := getElem_of_door_chain (by omega : 2 ≤ s + 1) (F'[j - 1]'hj_lt)
      ((t1Pref s).rotate (j - 1) ++ [s]) 0 hB (head?_of_head hFne hFh') hFdoor r (by omega)
    rw [← hblk]; exact List.mem_flatten.mpr ⟨F'[j - 1]'hj_lt, hFmem, List.getElem_mem (by omega)⟩

/-- **Rule 5 (`forbid_lo_lop1`)**: `(lo, 0^{lo})` followed by `Q` (`3 < Q.length`) is forbidden for ALL `m ≥ 4`. -/
theorem forbid_lo_lop1 {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      (((List.replicate (lo0 m - 1) CellSpec.z0 ++ [CellSpec.z1] ++ List.replicate (lo0 m) CellSpec.z0).map
        (cellDef (3 * m + 2))).flatten))
    (hQbig : 3 < Q.length) : False := by
  let s := 3 * m + 2
  have hp : m + 11 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hlo : 10 ≤ lo0 m := by unfold lo0; omega
  -- Split `L = L1 ++ L2` where `L1` is `lo ++ 0^{lo - 1}` and `L2` is the final `0`-cell!
  let cs1 : List CellSpec := List.replicate (lo0 m - 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 1) .z0
  have hcs_eq : List.replicate (lo0 m - 1) CellSpec.z0 ++ [CellSpec.z1] ++ List.replicate (lo0 m) CellSpec.z0 =
      cs1 ++ [.z0] := by
    rw [show lo0 m = (lo0 m - 1) + 1 by omega, List.replicate_succ']
    simp [cs1, List.append_assoc]
  rw [hcs_eq, List.map_append, List.flatten_append] at hmap
  obtain ⟨L1, L2, rfl, hL1map, hL2map⟩ := List.map_eq_append_iff.mp hmap
  have hL1ne : L1 ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hL1map
    dsimp only [cs1] at hL1map
    rw [show lo0 m - 1 = (lo0 m - 2) + 1 by omega, List.replicate_succ] at hL1map
    simp [cellDef, zeroCellDef] at hL1map
  have hP0ne : L1.head hL1ne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L1.head hL1ne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let L1' := L1.map (List.map (List.map f))
  let L2' := L2.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hrel' : IsSymChain (s + 1) (L1' ++ (L2' ++ Q' :: rest')) := by
    simpa [L1', L2', Q', rest', List.map_append, List.append_assoc] using hrel
  have hL2'map : L2'.map (fun P => s - P.length) = 2 :: List.replicate (s - 3) 0 ++ [] := by
    simp only [L2', List.map_map, Function.comp_def, List.length_map, List.append_nil]
    simpa [s, cellDef, zeroCellDef] using hL2map
  have hL2'sz : ∀ P ∈ L2', P.length ≤ s := fun P hP => hrel'.size_le P (by simp [hP])
  obtain ⟨P2, F2, L2r, hL2eq, hP2len, hF2len, hF2full, hL2r_nil⟩ := cell_def_of_map_eq hL2'sz hL2'map
  have hL2r_eq : L2r = [] := List.map_eq_nil_iff.mp hL2r_nil
  subst hL2r_eq
  have hL1'map : L1'.map (fun P => s - P.length) = (cs1.map (cellDef s)).flatten := by
    simp only [L1', List.map_map, Function.comp_def, List.length_map]; exact hL1map
  have hstart : ∀ hne : L1' ≠ [], ∃ hp : L1'.head hne ≠ [], (L1'.head hne).head hp = (t0Word s).map id := by
    intro hne; have hLhd : L1'.head hne = (L1.head hL1ne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩; simp only [hLhd, List.head_map, hvf, List.map_id]
  have hrel_split : IsSymChain (s + 1) (L1' ++ P2 :: (F2 ++ Q' :: rest')) := by
    simpa [hL2eq, List.append_assoc] using hrel'
  obtain ⟨hP2ne, hP2h⟩ := cell_seq_extract (by omega : 9 ≤ s) cs1 (id_bij (s + 1)).1 (id_bij (s + 1)).2
    hrel_split hL1'map (by omega) hstart (by simpa [L1'] using hL1ne)
  -- Relabel `P2 :: F2 ++ Q' :: rest'` by `νi = cellSeqInv s cs1` to get `F2[s - 4].head = (rowStart s (s - 3)).map ν`!
  let ν := cellSeqPerm s cs1
  let νi := cellSeqInv s cs1
  have hνbij := cellSeq_bij (by omega : 9 ≤ s) cs1
  have hsub : IsSymChain (s + 1) (P2 :: F2 ++ Q' :: rest') := hrel_split.infix ⟨L1', [], by simp⟩
  have hsub_r : IsSymChain (s + 1) ((P2 :: F2 ++ Q' :: rest').map (List.map (List.map νi))) :=
    hsub.map_bij hνbij.2 hνbij.1
  let P2r := P2.map (List.map νi)
  let F2r := F2.map (List.map (List.map νi))
  let Qr := Q'.map (List.map νi)
  have hP2rne : P2r ≠ [] := by simpa [P2r] using hP2ne
  have hP2rh : P2r.head hP2rne = t0Word s := by
    rw [List.head_map, hP2h, List.map_map]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx => (hνbij.1 x (((t0Word_perm0 (by omega)).2.2 x).mp hx)).2
  obtain ⟨hF2r_heads, _⟩ := cell_extract_core (s := s) (r := s - 3) (by omega) (by omega) le_rfl
    (by simpa [P2r, F2r, Qr, List.map_append] using hsub_r) ⟨hP2rne, hP2rh⟩
    (by simp [P2r, hP2len]) (by simp [F2r, hF2len])
    (fun G hG => by obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG; simpa using hF2full G0 hG0)
    (by simp [Qr, Q']; omega)
  obtain ⟨hFlne, hFlh⟩ := hF2r_heads (s - 4) (by omega)
  have hF2ne : F2[s - 4]'(by omega) ≠ [] := by simpa [F2r] using hFlne
  have hFl_eq : (F2[s - 4]'(by omega)).head hF2ne = (rowStart s (s - 3)).map ν := by
    have hm := congrArg (List.map ν) hFlh
    simp only [F2r, List.getElem_map, List.head_map, List.map_map, show s - 4 + 1 = s - 3 by omega] at hm
    have hL : ((F2[s - 4]'(by omega)).head hF2ne).map (ν ∘ νi) = (F2[s - 4]'(by omega)).head hF2ne := by
      conv_rhs => rw [← List.map_id ((F2[s - 4]'(by omega)).head hF2ne)]
      exact List.map_congr_left fun x hx =>
        (hνbij.2 x (((hrel_split.words (F2[s - 4]'(by omega)) (by simp [List.getElem_mem])
          ((F2[s - 4]'(by omega)).head hF2ne) (List.head_mem hF2ne)).2.2 x).mp hx)).2
    rw [hL] at hm; exact hm
  have hperm_eq : ∀ x ∈ rowStart s (s - 3), ν x = P1_0 s x := by
    intro x hx
    have hxle : x ≤ s := by
      rw [rowStart_sm3_eq (by omega)] at hx
      simp [List.mem_range'_1] at hx; omega
    show cellSeqPerm s (List.replicate (lo0 m - 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 1) .z0) x = _
    simp only [cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]
    exact P1_0_eq hm hxle
  have hhit : (F2[s - 4]'(by omega)).head hF2ne = t0Word s := by
    rw [hFl_eq, List.map_congr_left hperm_eq, P1_0_action (by omega)]
  have hL1'ne : L1' ≠ [] := by simpa [L1'] using hL1ne
  obtain ⟨hP0'ne, hP0'h⟩ := hstart hL1'ne
  have hP0mem : t0Word s ∈ L1'.flatten := by
    rw [← show (L1'.head hL1'ne).head hP0'ne = t0Word s by simpa using hP0'h]
    exact List.mem_flatten.mpr ⟨L1'.head hL1'ne, List.head_mem hL1'ne, List.head_mem hP0'ne⟩
  have hF2mem : t0Word s ∈ (P2 :: (F2 ++ Q' :: rest')).flatten := by
    rw [← hhit]
    exact List.mem_flatten.mpr ⟨F2[s - 4]'(by omega), by simp [List.getElem_mem], List.head_mem hF2ne⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
    (L1'.flatten ++ (P2 :: (F2 ++ Q' :: rest')).flatten) by rw [← List.flatten_append]; exact hrel_split.classes)
  exact hpw.2.2 _ hP0mem _ hF2mem (List.IsRotated.refl _)

/-- **Rule 6 (`forbid_lop1_lo`)**: `(lo + 1, 0^{lo - 1})` followed by `Q` (`3 < Q.length`) is forbidden for ALL `m ≥ 4`. -/
theorem forbid_lop1_lo {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      (((List.replicate (lo0 m) CellSpec.z0 ++ [CellSpec.z1] ++ List.replicate (lo0 m - 1) CellSpec.z0).map
        (cellDef (3 * m + 2))).flatten))
    (hQbig : 3 < Q.length) : False := by
  let s := 3 * m + 2
  have hp : m + 11 ≤ pOrd0 m := by unfold pOrd0; nlinarith
  have hlo : 10 ≤ lo0 m := by unfold lo0; omega
  let cs' : List CellSpec := List.replicate (lo0 m - 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 1) .z0
  have hcs_eq : List.replicate (lo0 m) CellSpec.z0 ++ [CellSpec.z1] ++ List.replicate (lo0 m - 1) CellSpec.z0 =
      .z0 :: cs' := by
    rw [show lo0 m = (lo0 m - 1) + 1 by omega, List.replicate_succ]; simp [cs']
  rw [hcs_eq] at hmap
  obtain ⟨f, hrel', _, hFmem, hQ'ne, hQ'h⟩ := extract_first_z0_and_Q (by omega) cs' hchain hmap hQbig
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hperm : ∀ x ∈ t0Word s, cellSeqPerm s (.z0 :: cs') x = P2_0 s x := by
    intro x hx
    have hxle : x ≤ s := by have := ((t0Word_perm0 (s := s) (by omega)).2.2 x).mp hx; omega
    rw [← hcs_eq]
    simp only [cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]
    exact P2_0_eq hm hxle
  have hQeq : Q'.head hQ'ne = (t1Pref s ++ [s]).rotate 2 ++ [0] := by
    rw [hQ'h, List.map_congr_left hperm, P2_0_action (by omega)]
  have hLmem : (t1Pref s ++ [s]).rotate 2 ++ [0] ∈ L'.flatten := by
    simpa [L'] using hFmem 1 2 le_rfl (by omega) (by omega)
  have hQmem : (t1Pref s ++ [s]).rotate 2 ++ [0] ∈ (Q' :: rest').flatten := by
    rw [← hQeq]; exact List.mem_flatten.mpr ⟨Q', List.mem_cons_self, List.head_mem hQ'ne⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
    (L'.flatten ++ (Q' :: rest').flatten) by rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hLmem _ hQmem (List.IsRotated.refl _)

/-- **Rule 7 (`forbid_3ch_mp2_b_mp1`)**: `(m + 2, b, 0^m)` followed by `Q :: F1 :: F2` is forbidden for ALL `m ≥ 4`. -/
theorem forbid_3ch_mp2_b_mp1 {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q F1 F2 : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: F1 :: F2 :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      (((List.replicate (m + 1) CellSpec.z0 ++ [CellSpec.z1] ++ List.replicate (b0 m - 1) CellSpec.z0 ++ [CellSpec.z1] ++
        List.replicate m CellSpec.z0).map (cellDef (3 * m + 2))).flatten))
    (hQlen : Q.length = 3 * m) (hF1len : F1.length = 3 * m + 2) (hF2len : F2.length = 3 * m + 2) :
    False := by
  let s := 3 * m + 2
  let cs : List CellSpec :=
    List.replicate (m + 1) .z0 ++ [.z1] ++ List.replicate (b0 m - 1) .z0 ++ [.z1] ++ List.replicate m .z0
  let cs' : List CellSpec :=
    List.replicate m .z0 ++ [.z1] ++ List.replicate (b0 m - 1) .z0 ++ [.z1] ++ List.replicate m .z0
  have hcs_eq : cs = .z0 :: cs' := by
    simp [cs, cs', List.replicate_succ]
  obtain ⟨f, hrel', hmap', hstart, ⟨hF1'ne, hF1'h⟩, _⟩ :=
    extract_F1_after_cs (s := s) (by omega) cs (by rw [hcs_eq]; simp) hchain hmap hQlen hF1len hF2len
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let F1' := F1.map (List.map f)
  let F2' := F2.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  change IsSymChain (s + 1) (L' ++ Q' :: F1' :: F2' :: rest') at hrel'
  change L'.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten at hmap'
  change ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = t0Word s at hstart
  change F1'.head hF1'ne = (rowStart s 1).map (cellSeqPerm s cs) at hF1'h
  -- Extract `F[s - 4][2]` from the first `0`-cell of `L'`!
  have hL'sz : ∀ P ∈ L', P.length ≤ s := fun P hP => hrel'.size_le P (by simp [hP])
  obtain ⟨P0', F0', Ltail', hL'eq, hP0'len, hF0'len, hF0'full, hLtail_map⟩ :=
    cell_def_of_map_eq hL'sz (by rw [hcs_eq] at hmap'; simpa [cellDef, zeroCellDef] using hmap')
  have hP0'ne : P0' ≠ [] := hrel'.pieces_ne P0' (by simp [hL'eq])
  have hP0'h : P0'.head hP0'ne = t0Word s := by
    obtain ⟨_, hh⟩ := hstart (by simp [hL'eq]); simpa [hL'eq] using hh
  have hnext_c : ∃ Q1 R1, Ltail' ++ Q' :: F1' :: F2' :: rest' = Q1 :: R1 ∧ 2 < Q1.length := by
    cases Ltail' with
    | nil => exact ⟨Q', F1' :: F2' :: rest', rfl, by simp [Q', hQlen]; omega⟩
    | cons Q1 t =>
      refine ⟨Q1, t ++ Q' :: F1' :: F2' :: rest', rfl, ?_⟩
      have hcs'_ne : cs' ≠ [] := by simp [cs']
      obtain ⟨c', cs'', hcs''⟩ := List.exists_cons_of_ne_nil hcs'_ne
      rw [hcs''] at hLtail_map
      have hq1d : s - Q1.length = 2 := by
        cases c' <;> simp [cellDef, zeroCellDef, oneCellDef] at hLtail_map <;> exact hLtail_map.1
      have hle := hL'sz Q1 (by simp [hL'eq]); omega
  obtain ⟨Q1, R1, hQR1, hQ1big⟩ := hnext_c
  have hchain_c0 : IsSymChain (s + 1) (P0' :: F0' ++ Q1 :: R1) := by
    have : L' ++ Q' :: F1' :: F2' :: rest' = P0' :: F0' ++ (Ltail' ++ Q' :: F1' :: F2' :: rest') := by
      simp [hL'eq, List.append_assoc]
    rwa [this, hQR1] at hrel'
  obtain ⟨hF0heads, _⟩ := cell_extract_core (s := s) (r := s - 3) (by omega) (by omega) le_rfl
    hchain_c0 ⟨hP0'ne, hP0'h⟩ hP0'len hF0'len hF0'full (by omega)
  obtain ⟨hFlne, hFlh⟩ := hF0heads (s - 4) (by omega)
  have hFlmem : F0'[s - 4]'(by omega) ∈ L' := by simp [hL'eq, List.getElem_mem]
  have hFldoor : List.IsChain (DoorEq (s + 1)) (F0'[s - 4]'(by omega)) :=
    isChain_doorEq_of_sym (by omega) (hrel'.words _ (by simp [hFlmem]))
      (hrel'.doors _ (by simp [hFlmem]))
      (hrel'.classes.sublist (List.sublist_flatten_of_mem (by simp [hFlmem])))
  have hB : ((t1Pref s).rotate (s - 4) ++ [s]).length = s := by simp [t1Pref]; omega
  have hFlh' : (F0'[s - 4]'(by omega)).head hFlne = ((t1Pref s).rotate (s - 4) ++ [s]) ++ [0] := by
    rw [hFlh]; unfold rowStart; rw [ite_eq_right (by omega : s - 4 + 1 ≠ 0)]
    simp [show s - 4 + 1 - 1 = s - 4 by omega, List.append_assoc]
  have hblk := getElem_of_door_chain (by omega : 2 ≤ s + 1) (F0'[s - 4]'(by omega))
    ((t1Pref s).rotate (s - 4) ++ [s]) 0 hB (head?_of_head hFlne hFlh') hFldoor 2
    (by have := hF0'full _ (List.getElem_mem (by omega : s - 4 < F0'.length)); omega)
  have hLmem : ((t1Pref s).rotate (s - 4) ++ [s]).rotate 2 ++ [0] ∈ L'.flatten := by
    rw [← hblk]; exact List.mem_flatten.mpr ⟨F0'[s - 4]'(by omega), hFlmem, List.getElem_mem _⟩
  have hperm : ∀ x ∈ rowStart s 1, cellSeqPerm s cs x = P3_0 s x := by
    intro x hx
    have hxle : x ≤ s := by
      unfold rowStart t1Pref at hx; simp [List.mem_range'_1] at hx; omega
    simp only [cs, cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]
    exact P3_0_eq hm hxle
  have hF1eq : F1'.head hF1'ne = ((t1Pref s).rotate (s - 4) ++ [s]).rotate 2 ++ [0] := by
    rw [hF1'h, List.map_congr_left hperm, P3_0_action (by omega)]
  have hF1mem : ((t1Pref s).rotate (s - 4) ++ [s]).rotate 2 ++ [0] ∈ (Q' :: F1' :: F2' :: rest').flatten := by
    rw [← hF1eq]; exact List.mem_flatten.mpr ⟨F1', by simp, List.head_mem hF1'ne⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
    (L'.flatten ++ (Q' :: F1' :: F2' :: rest').flatten) by rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hLmem _ hF1mem (List.IsRotated.refl _)

/-- **Rule 8 (`forbid_3ch_lop2_lom1_1`)**: `(lo + 2, lo - 1)` followed by `Q :: F1 :: F2` is forbidden for ALL `m ≥ 4`. -/
theorem forbid_3ch_lop2_lom1_1 {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q F1 F2 : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: F1 :: F2 :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      (((List.replicate (lo0 m + 1) CellSpec.z0 ++ [CellSpec.z1] ++ List.replicate (lo0 m - 2) CellSpec.z0 ++ [CellSpec.z1]).map
        (cellDef (3 * m + 2))).flatten))
    (hQlen : Q.length = 3 * m) (hF1len : F1.length = 3 * m + 2) (hF2len : F2.length = 3 * m + 2) :
    False := by
  let s := 3 * m + 2
  let cs : List CellSpec :=
    List.replicate (lo0 m + 1) .z0 ++ [.z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1]
  let cs' : List CellSpec :=
    List.replicate (lo0 m) .z0 ++ [.z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1]
  have hcs_eq : cs = .z0 :: cs' := by simp [cs, cs', List.replicate_succ]
  obtain ⟨f, hrel', hmap', hstart, ⟨hF1'ne, hF1'h⟩, _⟩ :=
    extract_F1_after_cs (s := s) (by omega) cs (by rw [hcs_eq]; simp) hchain hmap hQlen hF1len hF2len
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let F1' := F1.map (List.map f)
  let F2' := F2.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  change IsSymChain (s + 1) (L' ++ Q' :: F1' :: F2' :: rest') at hrel'
  change L'.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten at hmap'
  change ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = t0Word s at hstart
  change F1'.head hF1'ne = (rowStart s 1).map (cellSeqPerm s cs) at hF1'h
  have hL'sz : ∀ P ∈ L', P.length ≤ s := fun P hP => hrel'.size_le P (by simp [hP])
  obtain ⟨P0', F0', Ltail', hL'eq, hP0'len, _, _, _⟩ :=
    cell_def_of_map_eq hL'sz (by rw [hcs_eq] at hmap'; simpa [cellDef, zeroCellDef] using hmap')
  have hP0'ne : P0' ≠ [] := hrel'.pieces_ne P0' (by simp [hL'eq])
  have hP0'h : P0'.head hP0'ne = t0Word s := by
    obtain ⟨_, hh⟩ := hstart (by simp [hL'eq]); simpa [hL'eq] using hh
  have hP0'door : List.IsChain (DoorEq (s + 1)) P0' :=
    isChain_doorEq_of_sym (by omega) (hrel'.words P0' (by simp [hL'eq]))
      (hrel'.doors P0' (by simp [hL'eq]))
      (hrel'.classes.sublist (List.sublist_flatten_of_mem (by simp [hL'eq])))
  have hB : (List.range' 3 (s - 2) ++ [2, 1]).length = s := by simp; omega
  have hblk := getElem_of_door_chain (by omega : 2 ≤ s + 1) P0' (List.range' 3 (s - 2) ++ [2, 1]) 0 hB
    (head?_of_head hP0'ne (by rw [hP0'h]; unfold t0Word; simp [List.append_assoc])) hP0'door (s - 4) (by omega)
  have hLmem : (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 4) ++ [0] ∈ L'.flatten := by
    rw [← hblk]; exact List.mem_flatten.mpr ⟨P0', by show P0' ∈ L'; simp [hL'eq], List.getElem_mem (by omega)⟩
  have hperm : ∀ x ∈ rowStart s 1, cellSeqPerm s cs x = P4_0 s x := by
    intro x hx
    have hxle : x ≤ s := by unfold rowStart t1Pref at hx; simp [List.mem_range'_1] at hx; omega
    simp only [cs, cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]
    exact P4_0_eq hm hxle
  have hF1eq : F1'.head hF1'ne = (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 4) ++ [0] := by
    rw [hF1'h, List.map_congr_left hperm, P4_0_action (by omega)]
  have hF1mem : (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 4) ++ [0] ∈ (Q' :: F1' :: F2' :: rest').flatten := by
    rw [← hF1eq]; exact List.mem_flatten.mpr ⟨F1', by simp, List.head_mem hF1'ne⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
    (L'.flatten ++ (Q' :: F1' :: F2' :: rest').flatten) by rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hLmem _ hF1mem (List.IsRotated.refl _)

/-- **Rule 9 (`forbid_3ch_2_lom1_lop2`)**: `(2, lo - 1, 0^{lo + 1})` followed by `Q` (`3 < Q.length`) is forbidden for ALL `m ≥ 4`. -/
theorem forbid_3ch_2_lom1_lop2 {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 3) (L ++ Q :: rest))
    (hmap : L.map (fun P => (3 * m + 2) - P.length) =
      ((([CellSpec.z0, CellSpec.z1] ++ List.replicate (lo0 m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
        List.replicate (lo0 m + 1) CellSpec.z0).map (cellDef (3 * m + 2))).flatten))
    (hQbig : 3 < Q.length) : False := by
  let s := 3 * m + 2
  let cs' : List CellSpec := [.z1] ++ List.replicate (lo0 m - 2) .z0 ++ [.z1] ++ List.replicate (lo0 m + 1) .z0
  have hcs_eq : [CellSpec.z0, CellSpec.z1] ++ List.replicate (lo0 m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
      List.replicate (lo0 m + 1) CellSpec.z0 = .z0 :: cs' := by simp [cs']
  rw [hcs_eq] at hmap
  obtain ⟨f, hrel', _, hFmem, hQ'ne, hQ'h⟩ := extract_first_z0_and_Q (by omega) cs' hchain hmap hQbig
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hperm : ∀ x ∈ t0Word s, cellSeqPerm s (.z0 :: cs') x = P5_0 s x := by
    intro x hx
    have hxle : x ≤ s := by have := ((t0Word_perm0 (s := s) (by omega)).2.2 x).mp hx; omega
    simp only [cs', cellSeqPerm, cellPerm, cellSeqPerm_append, cellSeqPerm_rep_z0]
    exact P5_0_eq hm hxle
  have hQeq : Q'.head hQ'ne = ((t1Pref s).rotate (s - 4) ++ [s]).rotate (s - 2) ++ [0] := by
    rw [hQ'h, List.map_congr_left hperm, P5_0_action (by omega)]
  have hLmem : ((t1Pref s).rotate (s - 4) ++ [s]).rotate (s - 2) ++ [0] ∈ L'.flatten := by
    have h := hFmem (s - 3) (s - 2) (by omega) le_rfl (by omega)
    simpa [L', show s - 3 - 1 = s - 4 by omega] using h
  have hQmem : ((t1Pref s).rotate (s - 4) ++ [s]).rotate (s - 2) ++ [0] ∈ (Q' :: rest').flatten := by
    rw [← hQeq]; exact List.mem_flatten.mpr ⟨Q', List.mem_cons_self, List.head_mem hQ'ne⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
    (L'.flatten ++ (Q' :: rest').flatten) by rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hLmem _ hQmem (List.IsRotated.refl _)

end Superperm.Asymptotic.Mod0Collisions

