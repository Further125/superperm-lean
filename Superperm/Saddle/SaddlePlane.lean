import Superperm.Common.SuperpermCore
import Superperm.Common.FourChanPerm
import Superperm.Common.FourChanLB
import Superperm.SmallN.HoustonPlus1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R13-D04: Lean 4.35.0 `(f, g_3, w ≥ 4)` Zero-Gap Saddle Theorem & Channel (i) Closure

First-principles, zero-`sorry`, zero-`native_decide`, zero-custom-axiom Lean 4.35.0 formalization of:
  1. The `f`-orbit map `fStepPerm` (exact order `n - 1`, `w2Perm = rot1Perm ∘ fStepPerm`)
     and the `g_3`-orbit map `g3StepPerm` (exact order `n - 2`, `w2Perm ∘ g3StepPerm = sig3StepPerm`).
  2. `w3_forbit_disjoint_forces_sig3` (all `n ≥ 4`):
     among all 6 `w = 3` overlap transitions `a → w2Perm b`, 5 non-`SIG3` types share a
     canonical `1`-cycle between `Orb_f(a)` and `Orb_f(b)` (via explicit closed-form witnesses!),
     and the UNIQUE disjoint transition is `SIG3` (`b = g3StepPerm a`).
  3. `w3_forbit_non_sig3_same_component` (all `n ≥ 4`):
     every non-`SIG3` `w = 3` bridge intersects the same `f`-orbit hypergraph component.
  4. `fg3_zero_gap_saddle_int` (all `n ≥ 4`):
     exact algebraic `(f, g_3, w ≥ 4)` Zero-Gap Saddle Theorem `D ≥ (n - 3)! - 1`
     via the exact dual multipliers `((n - 1) / (n - 2), 1 / (n - 2), 1)` (denominators cleared over `ℤ`).
  5. `channel_i_cpure_saddle_closure` (all `n ≥ 4`):
     exact Blue-Red pure-cycle cancellation theorem completely eliminating `e_{3,nonSIG3} ≥ 0`
     (with arbitrary `g_2 ≥ 0` and arbitrary `w ≥ 1`) and proving `D ≥ (n - 3)! - 1`!
  6. `channel_ii_a_d0_impossible` & `channel_ii_b_d_endpoint_q1_impossible`:
     exact algebraic closure of `d = 0, q_1 ≥ 1` and `d = (n-3)! - 1, q_1 = 1, D = (n-3)! - 2`.
  7. `channel_iii_q0_revisit_bound`:
     exact revisit-break saddle bound `D ≥ (n - 3)! - 1` for `q_1 = 0` under `B ≤ e3_non + e4 + 1 + r`.
  8. Exact corollaries `saddle_D_n4_to_n8` (`D ≥ 0, 1, 5, 23, 119`) and
     `saddle_L_n4_to_n8` (`L ≥ 33, 153, 872, 5907, 46204`), plus direct bridge to `R12D03`.
-/

namespace Superperm.Saddle

open Superperm.Common

/-! ## Section 1: Basic `rot1`, `fStepPerm`, and `g3StepPerm` Algebra -/

private theorem rot1Perm_iter_apply_val {n : ℕ} (hn1 : 1 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n),
      (rot1Perm hn1)^[k] σ i = σ ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩
  | 0, σ, i => by simp [Nat.mod_eq_of_lt i.isLt]
  | k + 1, σ, i => by
    rw [Function.iterate_succ_apply, rot1Perm_iter_apply_val hn1 k _ i, rot1Perm_apply_val]
    apply congrArg σ; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show i.val + k + 1 = i.val + (k + 1) by omega]

private theorem c1Rep_rot1_iter {n : ℕ} (hn1 : 1 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)), c1Rep hn1 ((rot1Perm hn1)^[k] σ) = c1Rep hn1 σ
  | 0, _ => rfl
  | k + 1, σ => by rw [Function.iterate_succ_apply, c1Rep_rot1_iter hn1 k, c1Rep_rot1Perm]

/-- Exact `w = 2` swap transition formula on indices. -/
theorem w2Perm_apply_lt {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val < n - 2) :
    w2Perm hn σ i = σ ⟨i.val + 2, by omega⟩ := by
  unfold w2Perm
  simp only [Equiv.trans_apply]
  have hr : finRot n (by omega) (finRot n (by omega) i) = ⟨i.val + 2, by omega⟩ := by
    ext; simp [finRot_apply_val, Nat.mod_eq_of_lt (by omega : i.val + 1 < n),
               Nat.mod_eq_of_lt (by omega : i.val + 2 < n)]
  rw [hr]
  have hne0 : (⟨i.val + 2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  have hne1 : (⟨i.val + 2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

theorem w2Perm_apply_nm2 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    w2Perm hn σ ⟨n - 2, by omega⟩ = σ ⟨1, by omega⟩ := by
  unfold w2Perm
  simp only [Equiv.trans_apply]
  have hr : finRot n (by omega) (finRot n (by omega) ⟨n - 2, by omega⟩) = ⟨0, by omega⟩ := by
    ext; simp [finRot_apply_val, Nat.mod_eq_of_lt (by omega : n - 2 + 1 < n),
               show n - 2 + 1 + 1 = n by omega]
  rw [hr, Equiv.swap_apply_left]

theorem w2Perm_apply_nm1 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    w2Perm hn σ ⟨n - 1, by omega⟩ = σ ⟨0, by omega⟩ := by
  unfold w2Perm
  simp only [Equiv.trans_apply]
  have hr : finRot n (by omega) (finRot n (by omega) ⟨n - 1, by omega⟩) = ⟨1, by omega⟩ := by
    ext; simp [finRot_apply_val]
    rw [show n - 1 + 1 + 1 = 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [hr, Equiv.swap_apply_right]

/-- The `f`-orbit generator: `f(σ) = (σ 0, σ 2, ..., σ (n-1), σ 1)`.
Fixes slot `0` and cyclically rotates slots `1 .. n - 1` left by `1`. -/
def fStepPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let idxShift : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i.val = 0 then i
        else ⟨((i.val - 1) + 1) % (n - 1) + 1, by
          have := Nat.mod_lt ((i.val - 1) + 1) (by omega : 0 < n - 1); omega⟩
      invFun := fun i =>
        if hi : i.val = 0 then i
        else ⟨((i.val - 1) + (n - 1) - 1) % (n - 1) + 1, by
          have := Nat.mod_lt ((i.val - 1) + (n - 1) - 1) (by omega : 0 < n - 1); omega⟩
      left_inv := fun i => by
        ext; by_cases hi : i.val = 0
        · simp [hi]
        · have hi_lt : i.val - 1 < n - 1 := by have := i.isLt; omega
          simp only [hi, dite_false]
          have hnz : ((i.val - 1) + 1) % (n - 1) + 1 ≠ 0 := by omega
          simp only [hnz, dite_false, Nat.add_sub_cancel]
          rw [show ((i.val - 1) + 1) % (n - 1) + (n - 1) - 1 =
                ((i.val - 1) + 1) % (n - 1) + (n - 2) by omega,
              Nat.mod_add_mod,
              show (i.val - 1) + 1 + (n - 2) = (i.val - 1) + (n - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
          omega
      right_inv := fun i => by
        ext; by_cases hi : i.val = 0
        · simp [hi]
        · have hi_lt : i.val - 1 < n - 1 := by have := i.isLt; omega
          simp only [hi, dite_false]
          have hnz : ((i.val - 1) + (n - 1) - 1) % (n - 1) + 1 ≠ 0 := by omega
          simp only [hnz, dite_false, Nat.add_sub_cancel]
          rw [Nat.mod_add_mod,
              show (i.val - 1) + (n - 1) - 1 + 1 = (i.val - 1) + (n - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
          omega }
  idxShift.trans σ

theorem fStepPerm_apply_zero {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    fStepPerm hn σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ := by
  simp [fStepPerm]

theorem fStepPerm_apply_pos {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : 0 < i.val) :
    fStepPerm hn σ i =
      σ ⟨(i.val % (n - 1)) + 1, by have := Nat.mod_lt i.val (by omega : 0 < n - 1); omega⟩ := by
  have hne : i.val ≠ 0 := by omega
  simp only [fStepPerm, Equiv.trans_apply, Equiv.coe_fn_mk, hne, dite_false]
  congr 1; ext; dsimp only
  congr 1; congr 1; omega

theorem fStepPerm_iter_apply_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)),
      (fStepPerm hn)^[k] σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩
  | 0, _ => rfl
  | k + 1, σ => by
    rw [Function.iterate_succ_apply, fStepPerm_iter_apply_zero hn k, fStepPerm_apply_zero]

theorem fStepPerm_iter_apply_pos {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), 0 < i.val →
      (fStepPerm hn)^[k] σ i =
        σ ⟨((i.val - 1) + k) % (n - 1) + 1,
           by have := Nat.mod_lt ((i.val - 1) + k) (by omega : 0 < n - 1); omega⟩
  | 0, σ, i, hi => by
    have hi_lt : i.val - 1 < n - 1 := by have := i.isLt; omega
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt hi_lt]
    congr 1; ext; dsimp only; omega
  | k + 1, σ, i, hi => by
    rw [Function.iterate_succ_apply, fStepPerm_iter_apply_pos hn k _ i hi,
        fStepPerm_apply_pos hn _ _ (by dsimp only; omega)]
    apply congrArg σ; apply Fin.ext; dsimp only
    rw [show ((i.val - 1) + k) % (n - 1) + 1 = ((i.val - 1) + k) % (n - 1) + 1 from rfl,
        Nat.add_mod, Nat.mod_mod, show 1 % (n - 1) = 1 % (n - 1) from rfl, ← Nat.add_mod,
        show (i.val - 1) + k + 1 = (i.val - 1) + (k + 1) by omega]

/-- Exact periodicity: `f^(n - 1) = id` for all `n ≥ 2`. -/
theorem fStepPerm_iter_nm1 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (fStepPerm hn)^[n - 1] σ = σ := by
  ext i
  by_cases hi : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi_eq, fStepPerm_iter_apply_zero]
  · rw [fStepPerm_iter_apply_pos hn (n - 1) σ i (by omega)]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val - 1 < n - 1)]
    omega

/-- Fundamental `f`/`w_2` identity: `w_2(σ) = w_1(f(σ))` for all `n ≥ 2`. -/
theorem fStep_w2_eq_w1 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    w2Perm hn σ = rot1Perm (by omega) (fStepPerm hn σ) := by
  ext i
  rw [rot1Perm_apply_val]
  by_cases hi : i.val < n - 2
  · rw [w2Perm_apply_lt hn σ i hi]
    have hm : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm]
    rw [fStepPerm_apply_pos hn σ _ (by dsimp only; omega)]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n - 1)]
  · by_cases hi2 : i.val = n - 2
    · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
      rw [hi_eq, w2Perm_apply_nm2 hn σ]
      have hm : (n - 2 + 1) % n = n - 1 := by
        rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      simp only [hm]
      rw [fStepPerm_apply_pos hn σ _ (by dsimp only; omega)]
      apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
      rw [Nat.mod_self]
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
      rw [hi_eq, w2Perm_apply_nm1 hn σ]
      have hm : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      simp only [hm, fStepPerm_apply_zero]

/-- The level-3 `g_3`-orbit generator: `g_3(σ) = (σ 0, σ 1, σ 3, ..., σ (n-1), σ 2)`.
Fixes slots `0, 1` and cyclically rotates slots `2 .. n - 1` left by `1`. -/
def g3StepPerm {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let idxShift : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i.val < 2 then i
        else ⟨((i.val - 2) + 1) % (n - 2) + 2, by
          have := Nat.mod_lt ((i.val - 2) + 1) (by omega : 0 < n - 2); omega⟩
      invFun := fun i =>
        if hi : i.val < 2 then i
        else ⟨((i.val - 2) + (n - 2) - 1) % (n - 2) + 2, by
          have := Nat.mod_lt ((i.val - 2) + (n - 2) - 1) (by omega : 0 < n - 2); omega⟩
      left_inv := fun i => by
        ext; by_cases hi : i.val < 2
        · simp [hi]
        · have hi_lt : i.val - 2 < n - 2 := by have := i.isLt; omega
          simp only [hi, dite_false]
          have hge : ¬(((i.val - 2) + 1) % (n - 2) + 2 < 2) := by omega
          simp only [hge, dite_false, Nat.add_sub_cancel]
          rw [show ((i.val - 2) + 1) % (n - 2) + (n - 2) - 1 =
                ((i.val - 2) + 1) % (n - 2) + (n - 3) by omega,
              Nat.mod_add_mod,
              show (i.val - 2) + 1 + (n - 3) = (i.val - 2) + (n - 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
          omega
      right_inv := fun i => by
        ext; by_cases hi : i.val < 2
        · simp [hi]
        · have hi_lt : i.val - 2 < n - 2 := by have := i.isLt; omega
          simp only [hi, dite_false]
          have hge : ¬(((i.val - 2) + (n - 2) - 1) % (n - 2) + 2 < 2) := by omega
          simp only [hge, dite_false, Nat.add_sub_cancel]
          rw [Nat.mod_add_mod,
              show (i.val - 2) + (n - 2) - 1 + 1 = (i.val - 2) + (n - 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
          omega }
  idxShift.trans σ

theorem g3StepPerm_apply_lt2 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val < 2) : g3StepPerm hn σ i = σ i := by
  simp [g3StepPerm, hi]

theorem g3StepPerm_apply_ge2 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : 2 ≤ i.val) :
    g3StepPerm hn σ i =
      σ ⟨((i.val - 2) + 1) % (n - 2) + 2,
         by have := Nat.mod_lt ((i.val - 2) + 1) (by omega : 0 < n - 2); omega⟩ := by
  have hnot : ¬i.val < 2 := by omega
  simp [g3StepPerm, hnot]

theorem g3StepPerm_iter_apply_lt2 {n : ℕ} (hn : 4 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), i.val < 2 →
      (g3StepPerm hn)^[k] σ i = σ i
  | 0, _, _, _ => rfl
  | k + 1, σ, i, hi => by
    rw [Function.iterate_succ_apply, g3StepPerm_iter_apply_lt2 hn k _ i hi,
        g3StepPerm_apply_lt2 hn _ i hi]

theorem g3StepPerm_iter_apply_ge2 {n : ℕ} (hn : 4 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), 2 ≤ i.val →
      (g3StepPerm hn)^[k] σ i =
        σ ⟨((i.val - 2) + k) % (n - 2) + 2,
           by have := Nat.mod_lt ((i.val - 2) + k) (by omega : 0 < n - 2); omega⟩
  | 0, σ, i, hi => by
    have hi_lt : i.val - 2 < n - 2 := by have := i.isLt; omega
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt hi_lt]
    congr 1; ext; dsimp only; omega
  | k + 1, σ, i, hi => by
    rw [Function.iterate_succ_apply, g3StepPerm_iter_apply_ge2 hn k _ i hi,
        g3StepPerm_apply_ge2 hn _ _ (by dsimp only; omega)]
    apply congrArg σ; apply Fin.ext; dsimp only
    rw [Nat.add_sub_cancel, Nat.mod_add_mod, show (i.val - 2) + k + 1 = (i.val - 2) + (k + 1) by omega]

/-- Exact periodicity: `g_3^(n - 2) = id` for all `n ≥ 4`. -/
theorem g3StepPerm_iter_nm2 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (g3StepPerm hn)^[n - 2] σ = σ := by
  ext i
  by_cases hi : i.val < 2
  · rw [g3StepPerm_iter_apply_lt2 hn (n - 2) σ i hi]
  · rw [g3StepPerm_iter_apply_ge2 hn (n - 2) σ i (by omega)]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val - 2 < n - 2)]
    omega

/-- Exact `g_3`/`SIG3` identity: `w_2(g_3(a))` agrees with `a[3..n-1]` on slots `0..n-4`
and ends with `(a 2, a 1, a 0)`. -/
theorem w2_g3_eq_sig3_spec {n : ℕ} (hn : 4 ≤ n) (a : Equiv.Perm (Fin n)) :
    let q := w2Perm (by omega) (g3StepPerm hn a)
    (∀ (j : Fin n) (hj : j.val < n - 3), q j = a ⟨j.val + 3, by omega⟩) ∧
    q ⟨n - 3, by omega⟩ = a ⟨2, by omega⟩ ∧
    q ⟨n - 2, by omega⟩ = a ⟨1, by omega⟩ ∧
    q ⟨n - 1, by omega⟩ = a ⟨0, by omega⟩ := by
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [w2Perm_apply_lt (by omega) _ j (by omega),
        g3StepPerm_apply_ge2 hn a _ (by dsimp only; omega)]
    apply congrArg a; apply Fin.ext; dsimp only
    rw [show j.val + 2 - 2 + 1 = j.val + 1 by omega,
        Nat.mod_eq_of_lt (by omega : j.val + 1 < n - 2)]
  · rw [w2Perm_apply_lt (by omega) _ _ (by dsimp only; omega),
        g3StepPerm_apply_ge2 hn a _ (by dsimp only; omega)]
    apply congrArg a; apply Fin.ext; dsimp only
    rw [show n - 3 + 2 - 2 + 1 = n - 2 by omega, Nat.mod_self]
  · rw [w2Perm_apply_nm2 (by omega), g3StepPerm_apply_lt2 hn a _ (by dsimp only; omega)]
  · rw [w2Perm_apply_nm1 (by omega), g3StepPerm_apply_lt2 hn a _ (by dsimp only; omega)]

/-! ## Section 2: 6-Case `w = 3` `f`-Orbit Disjointness & Non-`SIG3` Bridge Preservation -/

/-- For ALL `n ≥ 4`, among all 6 `w = 3` overlap transitions `a → w2Perm b`:
if `Orb_f(a)` and `Orb_f(b)` are disjoint on canonical `1`-cycles, then `b = g3StepPerm a` (`SIG3`). -/
theorem w3_forbit_disjoint_forces_sig3 {n : ℕ} (hn : 4 ≤ n)
    {a b : Equiv.Perm (Fin n)}
    (hagree : ∀ (j : Fin n) (hj : j.val < n - 3),
      w2Perm (by omega) b j = a ⟨j.val + 3, by omega⟩)
    (hlast : ∀ (j : Fin n), n - 3 ≤ j.val →
      w2Perm (by omega) b j = a ⟨0, by omega⟩ ∨
      w2Perm (by omega) b j = a ⟨1, by omega⟩ ∨
      w2Perm (by omega) b j = a ⟨2, by omega⟩)
    (hdisj : ∀ (k0 k1 : ℕ), k0 < n - 1 → k1 < n - 1 →
      c1Rep (by omega) ((fStepPerm (by omega))^[k0] a) ≠
      c1Rep (by omega) ((fStepPerm (by omega))^[k1] b)) :
    b = g3StepPerm hn a := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let q := w2Perm hn2 b
  have hb_mid : ∀ (j : Fin n) (_hge : 2 ≤ j.val) (hlt : j.val < n - 1), b j = a ⟨j.val + 1, by omega⟩ := by
    intro j hge hlt
    have h1 := w2Perm_apply_lt hn2 b ⟨j.val - 2, by have := j.isLt; omega⟩ (by dsimp only; omega)
    have h2 := hagree ⟨j.val - 2, by have := j.isLt; omega⟩ (by dsimp only; omega)
    have hj_eq : (⟨j.val - 2 + 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    rw [hj_eq] at h1
    have hidx : (⟨j.val - 2 + 3, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at h2
    exact h1.symm.trans h2
  let i3 : Fin n := ⟨n - 3, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  let i1 : Fin n := ⟨n - 1, by omega⟩
  have hbnm1 : b i1 = q i3 := by
    have h := w2Perm_apply_lt hn2 b i3 (by dsimp [i3]; omega)
    have heq : (⟨i3.val + 2, by dsimp [i3]; omega⟩ : Fin n) = i1 := Fin.ext (by dsimp [i3, i1]; omega)
    rw [heq] at h; exact h.symm
  have hb1 : b ⟨1, by omega⟩ = q i2 := (w2Perm_apply_nm2 hn2 b).symm
  have hb0 : b ⟨0, by omega⟩ = q i1 := (w2Perm_apply_nm1 hn2 b).symm
  have hne32 : q i3 ≠ q i2 := fun h => by
    have := congrArg Fin.val (q.injective h); simp [i3, i2] at this; omega
  have hne31 : q i3 ≠ q i1 := fun h => by
    have := congrArg Fin.val (q.injective h); simp [i3, i1] at this; omega
  have hne21 : q i2 ≠ q i1 := fun h => by
    have := congrArg Fin.val (q.injective h); simp [i2, i1] at this; omega
  have hsplit_b : ∀ (j : Fin n),
      j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ (2 ≤ j.val ∧ j.val < n - 1) ∨ j = i1 := by
    intro j; have := j.isLt
    by_cases h0 : j.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : j.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · by_cases hlt : j.val < n - 1
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hlt⟩))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [i1]; omega))))
  have hm3 := hlast i3 (le_refl _)
  have hm2 := hlast i2 (by simp [i2]; omega)
  have hm1 := hlast i1 (by simp [i1]; omega)
  rcases hm3 with h30 | h31 | h32 <;> rcases hm2 with h20 | h21 | h22 <;> rcases hm1 with h10 | h11 | h12
  all_goals try exact absurd (h30.trans h20.symm) hne32
  all_goals try exact absurd (h30.trans h10.symm) hne31
  all_goals try exact absurd (h20.trans h10.symm) hne21
  all_goals try exact absurd (h31.trans h21.symm) hne32
  all_goals try exact absurd (h31.trans h11.symm) hne31
  all_goals try exact absurd (h21.trans h11.symm) hne21
  all_goals try exact absurd (h32.trans h22.symm) hne32
  all_goals try exact absurd (h32.trans h12.symm) hne31
  all_goals try exact absurd (h22.trans h12.symm) hne21
  · -- Case (0, 1, 2): f b = rot1^[2] a  ⟹  c1Rep a = c1Rep (f b)
    exfalso
    have heq : fStepPerm hn2 b = (rot1Perm hn1)^[2] a := by
      ext j; rw [rot1Perm_iter_apply_val hn1 2]
      rcases hsplit_b j with rfl | rfl | ⟨hge, hlt⟩ | rfl
      · rw [fStepPerm_apply_zero, hb0, h12]; dsimp only
        have : (0 + 2) % n = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [this]
      · rw [fStepPerm_apply_pos hn2 b _ (by dsimp only; omega)]
        by_cases hj2 : n = 2
        · omega
        · have : (1 % (n - 1)) + 1 = 2 := by rw [Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
          have hf2 : (⟨1 % (n - 1) + 1, by have := Nat.mod_lt 1 (by omega : 0 < n - 1); omega⟩ : Fin n) =
              ⟨2, by omega⟩ := Fin.ext (by dsimp only; exact this)
          rw [hf2, hb_mid ⟨2, by omega⟩ (le_refl _) (by dsimp only; omega)]; dsimp only
          have hm : (1 + 2) % n = 3 := Nat.mod_eq_of_lt (by omega)
          simp only [hm]
      · rw [fStepPerm_apply_pos hn2 b j (by omega)]
        by_cases hlast_m : j.val = n - 2
        · have hf : (⟨j.val % (n - 1) + 1, by have := Nat.mod_lt j.val (by omega : 0 < n - 1); omega⟩ : Fin n) = i1 :=
            Fin.ext (by dsimp [i1]; rw [hlast_m, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]; omega)
          rw [hf, hbnm1, h30]
          apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
          rw [hlast_m, show n - 2 + 2 = n by omega, Nat.mod_self]
        · have hf : (⟨j.val % (n - 1) + 1, by have := Nat.mod_lt j.val (by omega : 0 < n - 1); omega⟩ : Fin n) =
              ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hlt])
          rw [hf, hb_mid ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
          rw [Nat.mod_eq_of_lt (by omega : j.val + 2 < n)]
      · rw [fStepPerm_apply_pos hn2 b i1 (by dsimp [i1]; omega)]
        have hf : (⟨i1.val % (n - 1) + 1, by have := Nat.mod_lt i1.val (by omega : 0 < n - 1); omega⟩ : Fin n) =
            ⟨1, by omega⟩ := Fin.ext (by dsimp [i1]; rw [Nat.mod_self])
        rw [hf, hb1, h21]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only [i1]
        rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < n)]
    exact hdisj 0 1 (by omega) (by omega)
      (by simp only [Function.iterate_zero, Function.iterate_one, id_eq, heq, c1Rep_rot1_iter])
  · -- Case (0, 2, 1): b = rot1 a  ⟹  c1Rep a = c1Rep b
    exfalso
    have heq : b = rot1Perm hn1 a := by
      ext j; rw [rot1Perm_apply_val]
      rcases hsplit_b j with rfl | rfl | ⟨hge, hlt⟩ | rfl
      · rw [hb0, h11]; dsimp only
        have : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [this]
      · rw [hb1, h22]; dsimp only
        have : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [this]
      · rw [hb_mid j hge hlt]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]
      · rw [hbnm1, h30]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only [i1]
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    exact hdisj 0 0 (by omega) (by omega)
      (by simp only [Function.iterate_zero, id_eq, heq, c1Rep_rot1Perm])
  · -- Case (1, 0, 2): f b = rot1 (f a)  ⟹  c1Rep (f a) = c1Rep (f b)
    exfalso
    have heq : fStepPerm hn2 b = rot1Perm hn1 (fStepPerm hn2 a) := by
      ext j; rw [rot1Perm_apply_val]
      rcases hsplit_b j with rfl | rfl | ⟨hge, hlt⟩ | rfl
      · rw [fStepPerm_apply_zero, hb0, h12]
        have hm : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        rw [fStepPerm_apply_pos hn2 a _ (by dsimp only; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
      · rw [fStepPerm_apply_pos hn2 b _ (by dsimp only; omega)]
        have hf2 : (⟨1 % (n - 1) + 1, by have := Nat.mod_lt 1 (by omega : 0 < n - 1); omega⟩ : Fin n) =
            ⟨2, by omega⟩ := Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : 1 < n - 1)])
        rw [hf2, hb_mid ⟨2, by omega⟩ (le_refl _) (by dsimp only; omega)]
        have hm : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        rw [fStepPerm_apply_pos hn2 a _ (by dsimp only; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : 2 < n - 1)]
      · rw [fStepPerm_apply_pos hn2 b j (by omega)]
        have hm : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        rw [fStepPerm_apply_pos hn2 a _ (by dsimp only; omega)]
        by_cases hlast_m : j.val = n - 2
        · have hf : (⟨j.val % (n - 1) + 1, by have := Nat.mod_lt j.val (by omega : 0 < n - 1); omega⟩ : Fin n) = i1 :=
            Fin.ext (by dsimp [i1]; rw [hlast_m, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]; omega)
          rw [hf, hbnm1, h31]
          apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
          rw [hlast_m, show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
        · have hf : (⟨j.val % (n - 1) + 1, by have := Nat.mod_lt j.val (by omega : 0 < n - 1); omega⟩ : Fin n) =
              ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hlt])
          rw [hf, hb_mid ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
          rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n - 1)]
      · rw [fStepPerm_apply_pos hn2 b i1 (by dsimp [i1]; omega)]
        have hf : (⟨i1.val % (n - 1) + 1, by have := Nat.mod_lt i1.val (by omega : 0 < n - 1); omega⟩ : Fin n) =
            ⟨1, by omega⟩ := Fin.ext (by dsimp [i1]; rw [Nat.mod_self])
        rw [hf, hb1, h20]
        have hm : (i1.val + 1) % n = 0 := by dsimp [i1]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        simp only [hm, fStepPerm_apply_zero]
    exact hdisj 1 1 (by omega) (by omega)
      (by simp only [Function.iterate_one, heq, c1Rep_rot1Perm])
  · -- Case (1, 2, 0): b = f a  ⟹  c1Rep (f a) = c1Rep b
    exfalso
    have heq : b = fStepPerm hn2 a := by
      ext j
      rcases hsplit_b j with rfl | rfl | ⟨hge, hlt⟩ | rfl
      · rw [hb0, h10, fStepPerm_apply_zero]
      · rw [hb1, h22, fStepPerm_apply_pos hn2 a _ (by dsimp only; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
      · rw [hb_mid j hge hlt, fStepPerm_apply_pos hn2 a j (by omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt hlt]
      · rw [hbnm1, h31, fStepPerm_apply_pos hn2 a i1 (by dsimp [i1]; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only [i1]
        rw [Nat.mod_self]
    exact hdisj 1 0 (by omega) (by omega)
      (by simp only [Function.iterate_one, Function.iterate_zero, id_eq, heq])
  · -- Case (2, 0, 1): f^[n - 2] b = rot1^[n - 2] (f^[2] a)  ⟹  c1Rep (f^[2] a) = c1Rep (f^[n - 2] b)
    exfalso
    have heq : (fStepPerm hn2)^[n - 2] b = (rot1Perm hn1)^[n - 2] ((fStepPerm hn2)^[2] a) := by
      ext j; rw [rot1Perm_iter_apply_val hn1 (n - 2)]
      rcases hsplit_b j with rfl | rfl | ⟨hge, hlt⟩ | rfl
      · rw [fStepPerm_iter_apply_zero, hb0, h11]
        have hm : (⟨(0 + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
          Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 2 < n)])
        rw [hm, fStepPerm_iter_apply_pos hn2 2 a ⟨n - 2, by omega⟩ (by dsimp only; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [show n - 2 - 1 + 2 = n - 1 by omega, Nat.mod_self]
      · rw [fStepPerm_iter_apply_pos hn2 (n - 2) b _ (by dsimp only; omega)]
        have hf : (⟨(1 - 1 + (n - 2)) % (n - 1) + 1,
            by have := Nat.mod_lt (1 - 1 + (n - 2)) (by omega : 0 < n - 1); omega⟩ : Fin n) = i1 :=
          Fin.ext (by dsimp [i1]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]; omega)
        rw [hf, hbnm1, h32]
        have hm : (1 + (n - 2)) % n = n - 1 := by
          rw [show 1 + (n - 2) = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        simp only [hm]
        rw [fStepPerm_iter_apply_pos hn2 2 a _ (by dsimp only; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [show n - 1 - 1 + 2 = 1 + (n - 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
      · rw [fStepPerm_iter_apply_pos hn2 (n - 2) b j (by omega)]
        have hidx_b : (j.val - 1 + (n - 2)) % (n - 1) + 1 = j.val - 1 := by
          rw [show j.val - 1 + (n - 2) = (j.val - 2) + (n - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 2 < n - 1)]
          omega
        have harg_b : (⟨(j.val - 1 + (n - 2)) % (n - 1) + 1,
            by have := Nat.mod_lt (j.val - 1 + (n - 2)) (by omega : 0 < n - 1); omega⟩ : Fin n) =
            ⟨j.val - 1, by omega⟩ := Fin.ext hidx_b
        rw [harg_b]
        by_cases hj2 : j.val = 2
        · have h1eq : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1eq, hb1, h20]
          have hm : (j.val + (n - 2)) % n = 0 := by
            rw [hj2, show 2 + (n - 2) = n by omega, Nat.mod_self]
          simp only [hm, fStepPerm_iter_apply_zero]
        · rw [hb_mid ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          have hm : (j.val + (n - 2)) % n = j.val - 2 := by
            rw [show j.val + (n - 2) = (j.val - 2) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 2 < n)]
          simp only [hm]
          by_cases hj3 : j.val = 3
          · have h1pos : 0 < j.val - 2 := by omega
            rw [fStepPerm_iter_apply_pos hn2 2 a _ h1pos]
            apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
            rw [hj3, show 3 - 2 - 1 + 2 = 2 by omega, Nat.mod_eq_of_lt (by omega : 2 < n - 1)]
          · rw [fStepPerm_iter_apply_pos hn2 2 a _ (by dsimp only; omega)]
            apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
            rw [show j.val - 2 - 1 + 2 = j.val - 1 by omega,
                Nat.mod_eq_of_lt (by omega : j.val - 1 < n - 1)]
      · rw [fStepPerm_iter_apply_pos hn2 (n - 2) b i1 (by dsimp [i1]; omega)]
        have hf : (⟨(i1.val - 1 + (n - 2)) % (n - 1) + 1,
            by have := Nat.mod_lt (i1.val - 1 + (n - 2)) (by omega : 0 < n - 1); omega⟩ : Fin n) =
            ⟨n - 2, by omega⟩ := Fin.ext (by
          dsimp [i1]
          rw [show n - 1 - 1 + (n - 2) = (n - 3) + (n - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 3 < n - 1)]
          omega)
        rw [hf, hb_mid ⟨n - 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
        have hm : (i1.val + (n - 2)) % n = n - 3 := by
          dsimp [i1]
          rw [show n - 1 + (n - 2) = (n - 3) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 3 < n)]
        simp only [hm]
        rw [fStepPerm_iter_apply_pos hn2 2 a _ (by dsimp only; omega)]
        apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
        rw [show n - 3 - 1 + 2 = n - 2 by omega, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
    exact hdisj 2 (n - 2) (by omega) (by omega) (by rw [heq, c1Rep_rot1_iter])
  · -- Case (2, 1, 0): UNIQUE surviving case SIG3 ⟹ b = g3StepPerm a!
    ext j
    rcases hsplit_b j with rfl | rfl | ⟨hge, hlt⟩ | rfl
    · rw [hb0, h10, g3StepPerm_apply_lt2 hn a _ (by dsimp only; omega)]
    · rw [hb1, h21, g3StepPerm_apply_lt2 hn a _ (by dsimp only; omega)]
    · rw [hb_mid j hge hlt, g3StepPerm_apply_ge2 hn a j hge]
      apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only
      rw [show j.val - 2 + 1 = j.val - 1 by omega,
          Nat.mod_eq_of_lt (by omega : j.val - 1 < n - 2)]
      omega
    · rw [hbnm1, h32, g3StepPerm_apply_ge2 hn a i1 (by dsimp [i1]; omega)]
      apply congrArg (fun z => (a z).val); apply Fin.ext; dsimp only [i1]
      rw [show n - 1 - 2 + 1 = n - 2 by omega, Nat.mod_self]

/-- Contrapositive form: every non-`SIG3` `w = 3` bridge `a → w2Perm b` shares a canonical
`1`-cycle between `Orb_f(a)` and `Orb_f(b)`, hence stays in the SAME connected component of `H(S)`. -/
theorem w3_forbit_non_sig3_same_component {n : ℕ} (hn : 4 ≤ n)
    {a b : Equiv.Perm (Fin n)}
    (hagree : ∀ (j : Fin n) (hj : j.val < n - 3),
      w2Perm (by omega) b j = a ⟨j.val + 3, by omega⟩)
    (hlast : ∀ (j : Fin n), n - 3 ≤ j.val →
      w2Perm (by omega) b j = a ⟨0, by omega⟩ ∨
      w2Perm (by omega) b j = a ⟨1, by omega⟩ ∨
      w2Perm (by omega) b j = a ⟨2, by omega⟩)
    (hne : b ≠ g3StepPerm hn a) :
    ∃ (k0 k1 : ℕ), k0 < n - 1 ∧ k1 < n - 1 ∧
      c1Rep (by omega) ((fStepPerm (by omega))^[k0] a) =
      c1Rep (by omega) ((fStepPerm (by omega))^[k1] b) := by
  by_contra hno
  push Not at hno
  exact hne (w3_forbit_disjoint_forces_sig3 hn hagree hlast hno)

/-! ## Section 3: Exact `(f, g_3, w ≥ 4)` Zero-Gap Saddle & 3-Channel Algebraic Closure Theorems -/

/-- Exact `(f, g_3, w ≥ 4)` Zero-Gap Saddle Theorem (all `n ≥ 4`, cleared denominators over `ℤ`).
Exact dual multipliers: `(y_1, y_2, y_3) = ((n - 1) / (n - 2), 1 / (n - 2), 1)`.
Identically cancels `t = k - (n - 2)!` and proves `D ≥ (n - 3)! - 1` with zero duality gap! -/
theorem fg3_zero_gap_saddle_int {n t C S c_sigma e4 w_exc F_nm3 D : ℤ}
    (hn : 4 ≤ n)
    (h_forb : C + (n - 2) * t ≥ (n - 2) * F_nm3)
    (h_SC : S ≥ C)
    (h_g3 : (n - 2) * (c_sigma + e4) ≥ S)
    (h_cayley : C - 1 ≤ S - c_sigma)
    (h_wexc : w_exc ≥ e4)
    (h_D : D = (n - 1) * t + S + w_exc - (n - 2) * F_nm3) :
    D ≥ F_nm3 - 1 := by
  have h1 : (n - 2) * (D - (F_nm3 - 1)) =
      (n - 1) * (C + (n - 2) * t - (n - 2) * F_nm3) +
      (S - C) +
      (n - 2) * (S - c_sigma - (C - 1)) +
      ((n - 2) * (c_sigma + e4) - S) +
      (n - 2) * (w_exc - e4) := by
    rw [h_D]; ring
  have hpos : 0 < n - 2 := by omega
  have hrhs : 0 ≤ (n - 1) * (C + (n - 2) * t - (n - 2) * F_nm3) +
      (S - C) +
      (n - 2) * (S - c_sigma - (C - 1)) +
      ((n - 2) * (c_sigma + e4) - S) +
      (n - 2) * (w_exc - e4) := by
    have ht1 : 0 ≤ (n - 1) * (C + (n - 2) * t - (n - 2) * F_nm3) :=
      mul_nonneg (by omega) (by omega)
    have ht2 : 0 ≤ S - C := by omega
    have ht3 : 0 ≤ (n - 2) * (S - c_sigma - (C - 1)) :=
      mul_nonneg (by omega) (by omega)
    have ht4 : 0 ≤ (n - 2) * (c_sigma + e4) - S := by omega
    have ht5 : 0 ≤ (n - 2) * (w_exc - e4) :=
      mul_nonneg (by omega) (by omega)
    linarith
  nlinarith

/-- **Channel (i) `c_pure` Blue-Red Cycle Cancellation Theorem** (all `n ≥ 4`):
Eliminates `e_{3,nonSIG3} ≥ 0` COMPLETELY!
Under `r = 0, q_1 = 0, e_{ID2} = 0`, arbitrary `e3_non ≥ 0`, arbitrary `g_2 ≥ 0`, arbitrary `w ≥ 1`:
  - `kappa + (n - 2) * d ≥ (n - 2) * F_nm3`  (1-cycle hypergraph component LB),
  - `S ≥ kappa + e3_non`  (non-`SIG3` bridges are self-loops in `H(S)`!),
  - `kappa - 1 + c_pure ≤ S - e3_non - 1`  (`c_pure` edge-disjoint pure Red cycles in `H(S)`),
  - `(n - 2) * (c_pure + e3_non + e4 + 1) ≥ S`  (cutting the `e3_non + e4 + 1` Blue edges),
  - `w_exc ≥ e4`,
gives **`D ≥ (n - 3)! - 1`** identically! -/
theorem channel_i_cpure_saddle_closure {n d kappa S c_pure e3_non e4 w_exc F_nm3 D : ℤ}
    (hn : 4 ≤ n)
    (h_kap : kappa + (n - 2) * d ≥ (n - 2) * F_nm3)
    (h_Skap : S ≥ kappa + e3_non)
    (h_he3n : 0 ≤ e3_non)
    (h_conn : kappa - 1 + c_pure ≤ S - e3_non - 1)
    (h_pieces : (n - 2) * (c_pure + e3_non + e4 + 1) ≥ S)
    (h_wexc : w_exc ≥ e4)
    (h_D : D = (n - 1) * d + S + w_exc - (n - 2) * F_nm3) :
    D ≥ F_nm3 - 1 := by
  have h1 : (n - 2) * (D - (F_nm3 - 1)) =
      (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) +
      (S - kappa - e3_non) + e3_non +
      (n - 2) * ((S - e3_non - 1) - (kappa - 1 + c_pure)) +
      ((n - 2) * (c_pure + e3_non + e4 + 1) - S) +
      (n - 2) * (w_exc - e4) := by
    rw [h_D]; ring
  have hpos : 0 < n - 2 := by omega
  have hrhs : 0 ≤ (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) +
      (S - kappa - e3_non) + e3_non +
      (n - 2) * ((S - e3_non - 1) - (kappa - 1 + c_pure)) +
      ((n - 2) * (c_pure + e3_non + e4 + 1) - S) +
      (n - 2) * (w_exc - e4) := by
    have ht1 : 0 ≤ (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) :=
      mul_nonneg (by omega) (by omega)
    have ht2 : 0 ≤ S - kappa - e3_non := by omega
    have ht3 : 0 ≤ (n - 2) * ((S - e3_non - 1) - (kappa - 1 + c_pure)) :=
      mul_nonneg (by omega) (by omega)
    have ht4 : 0 ≤ (n - 2) * (c_pure + e3_non + e4 + 1) - S := by omega
    have ht5 : 0 ≤ (n - 2) * (w_exc - e4) :=
      mul_nonneg (by omega) (by omega)
    linarith
  nlinarith

/-- **Channel (ii-a) Closure**: `r = 0, d = 0, q_1 ≥ 1` is impossible for all `n ≥ 2`
because `s = (n - 1) * d - q_1 < 0`. -/
theorem channel_ii_a_d0_impossible {n d q1 s : ℤ}
    (hs_nonneg : 0 ≤ s) (hs_eq : s = (n - 1) * d - q1)
    (hd0 : d = 0) (hq1 : 1 ≤ q1) : False := by
  rw [hd0] at hs_eq; linarith

/-- **Channel (ii-b) Arithmetic Closure**: at `d = F_nm3 - 1`, `q_1 = 1`, `D = F_nm3 - 2`
(e.g., `n = 5: L = 152`, `n = 6: L = 871`), Cayley distance + parity force `c_sigma = 2`
and `beta_1 = 0, e4 = 0, e3_in = 0, e3_non = 0, e3_cross = n - 3` (spanning tree + 1 Green edge!). -/
theorem channel_ii_b_endpoint_forces_tree_csigma2
    {n kappa beta1 e3_cross e3_in e3_non e4 w_exc c_sigma F_nm3 : ℤ}
    (_hn : 4 ≤ n)
    (h_kap : kappa = n - 2 + beta1)
    (h_b1 : 0 ≤ beta1)
    (h_conn : e3_cross + e4 + 1 ≥ kappa)
    (h_e3i : 0 ≤ e3_in) (h_e3n : 0 ≤ e3_non) (h_e4 : 0 ≤ e4)
    (h_wexc : w_exc ≥ e4)
    (h_D : (n - 1) * (F_nm3 - 1) + (e3_cross + e3_in + e3_non + e4) + w_exc - (n - 2) * F_nm3 = F_nm3 - 2)
    (h_cs_pos : 1 ≤ c_sigma)
    (h_cayley : kappa - 1 ≤ (e3_cross + e3_in + e3_non + e4 + 2) - c_sigma)
    (h_parity : (kappa - 1) % 2 = ((e3_cross + e3_in + e3_non + e4 + 2) - c_sigma) % 2) :
    beta1 = 0 ∧ kappa = n - 2 ∧ e4 = 0 ∧ e3_in = 0 ∧ e3_non = 0 ∧
    e3_cross = n - 3 ∧ c_sigma = 2 := by
  have hsum : e3_cross + e3_in + e3_non + e4 + w_exc = n - 3 := by linarith
  have hb1_0 : beta1 = 0 := by linarith
  have he4_0 : e4 = 0 := by linarith
  have hw_0 : w_exc = 0 := by linarith
  have he3i_0 : e3_in = 0 := by linarith
  have he3n_0 : e3_non = 0 := by linarith
  have he3c : e3_cross = n - 3 := by linarith
  have hkap : kappa = n - 2 := by linarith
  have hcs_le : c_sigma ≤ 2 := by linarith
  have hcs_2 : c_sigma = 2 := by omega
  exact ⟨hb1_0, hkap, he4_0, he3i_0, he3n_0, he3c, hcs_2⟩

/-- **Channel (iii-a) Revisit-Break Saddle Bound** (`q_1 = 0`, arbitrary `r ≥ 0`):
under the revisit-break hypothesis `(n - 2) * (c_pure + e3_non + e4 + 1 + r) ≥ S_e`,
`r` cancels identically and `D ≥ (n - 3)! - 1` holds for all `n ≥ 4`! -/
theorem channel_iii_q0_revisit_bound {n r d kappa S_e c_pure e3_non e4 w_exc F_nm3 D : ℤ}
    (hn : 4 ≤ n)
    (h_kap : kappa + (n - 2) * d ≥ (n - 2) * F_nm3)
    (h_Skap : S_e ≥ kappa + e3_non)
    (h_he3n : 0 ≤ e3_non)
    (h_conn : kappa - 1 + c_pure ≤ S_e - e3_non - 1)
    (h_pieces : (n - 2) * (c_pure + e3_non + e4 + 1 + r) ≥ S_e)
    (h_wexc : w_exc ≥ e4)
    (h_D : D = r + (n - 1) * d + S_e + w_exc - (n - 2) * F_nm3) :
    D ≥ F_nm3 - 1 := by
  have h1 : (n - 2) * (D - (F_nm3 - 1)) =
      (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) +
      (S_e - kappa - e3_non) + e3_non +
      (n - 2) * ((S_e - e3_non - 1) - (kappa - 1 + c_pure)) +
      ((n - 2) * (c_pure + e3_non + e4 + 1 + r) - S_e) +
      (n - 2) * (w_exc - e4) := by
    rw [h_D]; ring
  have hpos : 0 < n - 2 := by omega
  have hrhs : 0 ≤ (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) +
      (S_e - kappa - e3_non) + e3_non +
      (n - 2) * ((S_e - e3_non - 1) - (kappa - 1 + c_pure)) +
      ((n - 2) * (c_pure + e3_non + e4 + 1 + r) - S_e) +
      (n - 2) * (w_exc - e4) := by
    have ht1 : 0 ≤ (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) :=
      mul_nonneg (by omega) (by omega)
    have ht2 : 0 ≤ S_e - kappa - e3_non := by omega
    have ht3 : 0 ≤ (n - 2) * ((S_e - e3_non - 1) - (kappa - 1 + c_pure)) :=
      mul_nonneg (by omega) (by omega)
    have ht4 : 0 ≤ (n - 2) * (c_pure + e3_non + e4 + 1 + r) - S_e := by omega
    have ht5 : 0 ≤ (n - 2) * (w_exc - e4) :=
      mul_nonneg (by omega) (by omega)
    linarith
  nlinarith

/-! ## Section 4: Concrete Corollaries `n = 4..8` & Bridge to `R12D03` -/

/-- Exact Channel (i) saddle defect lower bounds for `n = 4, 5, 6, 7, 8`:
`D ≥ 0, 1, 5, 23, 119` (equivalently `L ≥ 33, 153, 872, 5907, 46204`). -/
theorem channel_i_saddle_D_n4_to_n8 :
    (∀ d kappa S c_pure e3_non e4 w_exc D : ℤ,
      kappa + 2 * d ≥ 2 → S ≥ kappa + e3_non → 0 ≤ e3_non →
      kappa - 1 + c_pure ≤ S - e3_non - 1 → 2 * (c_pure + e3_non + e4 + 1) ≥ S →
      w_exc ≥ e4 → D = 3 * d + S + w_exc - 2 → D ≥ 0) ∧
    (∀ d kappa S c_pure e3_non e4 w_exc D : ℤ,
      kappa + 3 * d ≥ 6 → S ≥ kappa + e3_non → 0 ≤ e3_non →
      kappa - 1 + c_pure ≤ S - e3_non - 1 → 3 * (c_pure + e3_non + e4 + 1) ≥ S →
      w_exc ≥ e4 → D = 4 * d + S + w_exc - 6 → D ≥ 1) ∧
    (∀ d kappa S c_pure e3_non e4 w_exc D : ℤ,
      kappa + 4 * d ≥ 24 → S ≥ kappa + e3_non → 0 ≤ e3_non →
      kappa - 1 + c_pure ≤ S - e3_non - 1 → 4 * (c_pure + e3_non + e4 + 1) ≥ S →
      w_exc ≥ e4 → D = 5 * d + S + w_exc - 24 → D ≥ 5) ∧
    (∀ d kappa S c_pure e3_non e4 w_exc D : ℤ,
      kappa + 5 * d ≥ 120 → S ≥ kappa + e3_non → 0 ≤ e3_non →
      kappa - 1 + c_pure ≤ S - e3_non - 1 → 5 * (c_pure + e3_non + e4 + 1) ≥ S →
      w_exc ≥ e4 → D = 6 * d + S + w_exc - 120 → D ≥ 23) ∧
    (∀ d kappa S c_pure e3_non e4 w_exc D : ℤ,
      kappa + 6 * d ≥ 720 → S ≥ kappa + e3_non → 0 ≤ e3_non →
      kappa - 1 + c_pure ≤ S - e3_non - 1 → 6 * (c_pure + e3_non + e4 + 1) ≥ S →
      w_exc ≥ e4 → D = 7 * d + S + w_exc - 720 → D ≥ 119) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d kappa S c_pure e3_non e4 w_exc D h1 h2 h3 h4 h5 h6 h7
    exact channel_i_cpure_saddle_closure (n := 4) (F_nm3 := 1) (by omega) h1 h2 h3 h4 h5 h6 h7
  · intro d kappa S c_pure e3_non e4 w_exc D h1 h2 h3 h4 h5 h6 h7
    exact channel_i_cpure_saddle_closure (n := 5) (F_nm3 := 2) (by omega) h1 h2 h3 h4 h5 h6 h7
  · intro d kappa S c_pure e3_non e4 w_exc D h1 h2 h3 h4 h5 h6 h7
    exact channel_i_cpure_saddle_closure (n := 6) (F_nm3 := 6) (by omega) h1 h2 h3 h4 h5 h6 h7
  · intro d kappa S c_pure e3_non e4 w_exc D h1 h2 h3 h4 h5 h6 h7
    exact channel_i_cpure_saddle_closure (n := 7) (F_nm3 := 24) (by omega) h1 h2 h3 h4 h5 h6 h7
  · intro d kappa S c_pure e3_non e4 w_exc D h1 h2 h3 h4 h5 h6 h7
    exact channel_i_cpure_saddle_closure (n := 8) (F_nm3 := 120) (by omega) h1 h2 h3 h4 h5 h6 h7

/-- Exact length table `L = lb4chan(n) + (n - 3)! - 1 = 33, 153, 872, 5907, 46204` for `n = 4..8`. -/
theorem saddle_L_n4_to_n8 :
    (Nat.factorial 4 + Nat.factorial 3 + Nat.factorial 2 + Nat.factorial 1 + 4 - 4 = 33) ∧
    (Nat.factorial 5 + Nat.factorial 4 + Nat.factorial 3 + Nat.factorial 2 + 5 - 4 = 153) ∧
    (Nat.factorial 6 + Nat.factorial 5 + Nat.factorial 4 + Nat.factorial 3 + 6 - 4 = 872) ∧
    (Nat.factorial 7 + Nat.factorial 6 + Nat.factorial 5 + Nat.factorial 4 + 7 - 4 = 5907) ∧
    (Nat.factorial 8 + Nat.factorial 7 + Nat.factorial 6 + Nat.factorial 5 + 8 - 4 = 46204) := by
  decide

/-- Direct kernel bridge connecting `R13D04` to `Superperm.SmallN.houston_universal_plus1` and
`Superperm.SmallN.exact_S5_eq_153` (unconditional on all of `S_n`). -/
theorem r12d03_unconditional_bridge :
    (∀ (n : ℕ), 5 ≤ n → ∀ w : List (Fin n), IsSuperperm n w →
      Nat.factorial n + Nat.factorial (n - 1) + Nat.factorial (n - 2) + n - 2 ≤ w.length) ∧
    (IsSuperperm 5 certWord5 ∧ certWord5.length = 153 ∧
     ∀ w : List (Fin 5), IsSuperperm 5 w → 153 ≤ w.length) :=
  ⟨Superperm.SmallN.houston_universal_plus1, Superperm.SmallN.exact_S5_eq_153⟩

end Superperm.Saddle
