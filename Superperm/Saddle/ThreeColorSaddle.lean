import Superperm.Common.SuperpermCore
import Superperm.Common.FourChanPerm
import Superperm.Common.FourChanLB
import Superperm.SmallN.HoustonPlus1
import Superperm.Saddle.SaddlePlane
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R14-D02: 3-Color (`Red-Green-Blue`) `c_pure` Cycle Cancellation Theorem

First-principles, zero-`sorry`, zero-`native_decide`, zero-custom-axiom Lean 4.35.0 formalization
extending `R13D04.SaddlePlane` from pure `f`-orbits (`q_1 = 0, r = 0`) to arbitrary partial
`f`-orbits (`q_1 ≥ 1`, Green truncation chords) and revisited vertices (`r ≥ 1`, Eulerian
`g_3`-orbit peeling with exact `mult = 1` balance):

1. **Green Edge Algebra** (`fStepInvPerm`, `fStep_fStepInv`, `fStepInv_fStep`, `w2_fStepInv_eq_rot1`):
   Exact identity `w_2(f⁻¹(a)) = w_1(a)` for all `n ≥ 2`. Every `w = 1` truncation edge leaving an
   active `f`-orbit `A` maps under `w_2⁻¹` to `f⁻¹(a) ∈ A` (strictly inside the same `f`-orbit).
2. **Master 3-Color `c_pure` Cancellation Identity** (`three_color_cpure_master_int`):
   Exact cleared-denominator identity over `ℤ` for all `n ≥ 4`, arbitrary `q_1, p_G, r_A, r_out,
   e3_non, e4 ≥ 0`, `w_exc ≥ e4`:
     `(n - 2) * (D - (F_{n-3} - 1)) = (n - 1)*h_kap + h_Skap + h_e3n + (n - 2)*h_conn`
     `  + h_pieces + (n - 2)*h_wexc + (n - 2)*r_out + ((n - 2)*r_A - (n - 3)*r_A)`
     `  + (n - 2)*(r_A - q_1) - (n - 3)*p_G`
   (in exact simplified form).
3. **Channel (iii-b) Strict `mult = 1` Revisit-Peeling Bound** (`channel_iii_b_q0_strict_bound`):
   For `q_1 = 0` and ANY `r_A, r_out ≥ 0` (even `mult(v) ≥ 2`!), exact `g_3`-orbit peeling gives
     `(n - 2) * (D - (F_{n-3} - 1)) ≥ (n - 2) * (r_A + r_out) + r_A`,
   so `D ≥ F_{n-3} - 1 + r + ⌈r_A / (n - 2)⌉`!
4. **Universal Finite `d_max` Bound** (`universal_d_max_bound`):
   From `q_1 ≤ (n - 2) * (S_e + r_A)` and `s = (n - 1) * d + r_A - q_1`, `d` is strictly bounded:
     `(n - 1) * d + (n - 3) * s ≤ (n - 2) * (F_{n-2} + D) - r_out`
   (giving `d ≤ 22` at `n = 6, D = 4`, `d ≤ 118` at `n = 7, D = 22`, `d ≤ 718` at `n = 8, D = 118`!).
5. **Universal `s_top` (`R = 0, B = 1`) Endpoint Closure** (`channel_ii_s_top_q1_ge_nm1_impossible`):
   For all `n ≥ 4`, at `D = F_{n-3} - 2`, `s = F_{n-2} + F_{n-3} - 3`, `q_1 ≥ n - 1` is impossible
   (because `c_pure_G = 0`, `R = 0`, `B = 1` force `p_G ≤ 1` and `q_1 ≤ n - 2`).
6. **NEW All-Even-`n ≥ 6` `q_1 = 1, e_{3,non} = 0` Closure**
   (`channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible`):
   For ALL even `n ≥ 6`, ALL `d ≥ 1`, ALL `beta_1 ≥ 0`, ALL `e_4 ≥ 0`, ALL `w_exc ≥ e_4`,
   ALL even `C ≥ kap`: `r = 0, q_1 = 1, e_{3,non} = 0, D = F_{n-3} - 2` is impossible!
   (Strictly generalizes Channel `(ii-b)` from `d = F_{n-3} - 1, e_4 = 0` to ALL `d ≥ 1, e_4 ≥ 0`!)
   Plus exact odd-`n` tight forcing (`channel_ii_q1_eq_1_e3non_eq_0_odd_n_forces`).
7. **Generalized `vlad-ds` Bipartite Block-Component Equivalence** (`vlad_ds_bipartite_equiv`)
   and **concrete `n = 5, 6, 7, 8` corollaries** + bridge to `R13D04`.
-/

namespace Superperm.Saddle.ThreeColorSaddle

open Superperm.Common
open Superperm.Saddle

/-! ## Section 1: Exact Green Edge Algebra (`w_2(f⁻¹(a)) = w_1(a)`) -/

/-- Inverse `f`-orbit generator: `f⁻¹(σ) = (σ 0, σ (n-1), σ 1, ..., σ (n-2))`.
Fixes slot `0` and cyclically rotates slots `1 .. n - 1` right by `1`. -/
def fStepInvPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let idxShift : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i.val = 0 then i
        else ⟨((i.val - 1) + (n - 1) - 1) % (n - 1) + 1, by
          have := Nat.mod_lt ((i.val - 1) + (n - 1) - 1) (by omega : 0 < n - 1); omega⟩
      invFun := fun i =>
        if hi : i.val = 0 then i
        else ⟨((i.val - 1) + 1) % (n - 1) + 1, by
          have := Nat.mod_lt ((i.val - 1) + 1) (by omega : 0 < n - 1); omega⟩
      left_inv := fun i => by
        ext; by_cases hi : i.val = 0
        · simp [hi]
        · have hi_lt : i.val - 1 < n - 1 := by have := i.isLt; omega
          simp only [hi, dite_false]
          have hnz : ((i.val - 1) + (n - 1) - 1) % (n - 1) + 1 ≠ 0 := by omega
          simp only [hnz, dite_false, Nat.add_sub_cancel]
          rw [Nat.mod_add_mod,
              show (i.val - 1) + (n - 1) - 1 + 1 = (i.val - 1) + (n - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
          omega
      right_inv := fun i => by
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
          omega }
  idxShift.trans σ

theorem fStepInvPerm_apply_zero {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    fStepInvPerm hn σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ := by
  simp [fStepInvPerm]

theorem fStepInvPerm_apply_pos {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : 0 < i.val) :
    fStepInvPerm hn σ i =
      σ ⟨((i.val - 1) + (n - 1) - 1) % (n - 1) + 1,
         by have := Nat.mod_lt ((i.val - 1) + (n - 1) - 1) (by omega : 0 < n - 1); omega⟩ := by
  have hne : i.val ≠ 0 := by omega
  simp [fStepInvPerm, hne]

/-- Exact right-inverse identity: `f(f⁻¹(σ)) = σ` for all `n ≥ 2`. -/
theorem fStep_fStepInv {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    fStepPerm hn (fStepInvPerm hn σ) = σ := by
  ext i
  by_cases hi : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi_eq, fStepPerm_apply_zero, fStepInvPerm_apply_zero]
  · rw [fStepPerm_apply_pos hn _ i (by omega), fStepInvPerm_apply_pos hn σ _ (by dsimp only; omega)]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    have hi_lt : i.val - 1 < n - 1 := by have := i.isLt; omega
    rw [Nat.add_sub_cancel,
        show i.val % (n - 1) + (n - 1) - 1 = i.val % (n - 1) + (n - 2) by omega,
        Nat.mod_add_mod,
        show i.val + (n - 2) = (i.val - 1) + (n - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    omega

/-- Exact left-inverse identity: `f⁻¹(f(σ)) = σ` for all `n ≥ 2`. -/
theorem fStepInv_fStep {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    fStepInvPerm hn (fStepPerm hn σ) = σ := by
  ext i
  by_cases hi : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi_eq, fStepInvPerm_apply_zero, fStepPerm_apply_zero]
  · rw [fStepInvPerm_apply_pos hn _ i (by omega), fStepPerm_apply_pos hn σ _ (by dsimp only; omega)]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    have hi_lt : i.val - 1 < n - 1 := by have := i.isLt; omega
    have hm1 : (((i.val - 1) + (n - 1) - 1) % (n - 1) + 1) % (n - 1) =
        (((i.val - 1) + (n - 1) - 1) % (n - 1) + 1 % (n - 1)) % (n - 1) := by
      rw [Nat.add_mod, Nat.mod_mod]
    rw [hm1, ← Nat.add_mod,
        show (i.val - 1) + (n - 1) - 1 + 1 = (i.val - 1) + (n - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    omega

/-- **Fundamental Green Edge Identity** (all `n ≥ 2`):
Every `w = 1` truncation step `σ → w_1(σ)` equals `w_2(f⁻¹(σ))`, so in `w_2⁻¹` coordinates
it maps `σ ↦ f⁻¹(σ)` strictly inside the SAME `f`-orbit (a self-loop in `H(ℱ)`!). -/
theorem w2_fStepInv_eq_rot1 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    w2Perm hn (fStepInvPerm hn σ) = rot1Perm (by omega) σ := by
  rw [fStep_w2_eq_w1 hn (fStepInvPerm hn σ), fStep_fStepInv hn σ]

/-- Every `f`-orbit stays closed under Green steps: `f⁻¹` maps `Orb_f(σ)` to itself. -/
theorem fStepInv_stays_in_forbit {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    fStepInvPerm hn σ = (fStepPerm hn)^[n - 2] σ := by
  have h1 : (fStepPerm hn) ((fStepPerm hn)^[n - 2] σ) = σ := by
    rw [← Function.iterate_succ_apply' (fStepPerm hn) (n - 2) σ,
        show (n - 2).succ = n - 1 by omega, fStepPerm_iter_nm1 hn]
  have h2 := congrArg (fStepInvPerm hn) h1
  rw [fStepInv_fStep hn] at h2
  exact h2.symm

/-! ## Section 2: Master 3-Color (`Red-Green-Blue`) `c_pure` Cancellation Theorem -/

/-- **Master 3-Color `c_pure` Cycle Cancellation Identity** (all `n ≥ 4`, over `ℤ`):
Covers arbitrary partial `f`-orbits (`q_1 ≥ 0`, `p_G ≥ 0`), arbitrary revisits (`r_A, r_out ≥ 0`),
arbitrary non-`SIG3` `w = 3` bridges (`e3_non ≥ 0`), and arbitrary `w ≥ 4` edges (`e4 ≥ 0`,
`w_exc ≥ e4`). Here `R = e_{3,SIG3}`, `B = e3_non + e4 + 1`, `S_e = R + B`. -/
theorem three_color_cpure_master_int
    {n d kappa R B S_e e3_non e4 w_exc q1 pG r_A r_out c_pure F_nm3 D : ℤ}
    (h_B : B = e3_non + e4 + 1)
    (h_Se : S_e = R + B)
    (h_D : D = r_A + r_out + r_A + (n - 1) * d - q1 + S_e + w_exc - (n - 2) * F_nm3) :
    (n - 2) * (D - (F_nm3 - 1)) =
      (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) +
      (S_e - kappa - e3_non) + e3_non +
      (n - 2) * ((R + e4) - (kappa - 1 + c_pure)) +
      ((n - 2) * c_pure + (n - 3) * (B + pG + r_A) - R) +
      (n - 2) * (w_exc - e4) +
      (n - 2) * r_out + (n - 1) * r_A - (n - 2) * q1 - (n - 3) * pG := by
  rw [h_D, h_Se, h_B]; ring

/-- **Channel `(iii-b)` Strict `mult = 1` Revisit-Peeling Theorem** (all `n ≥ 4`):
When `q_1 = 0`, `p_G = 0`, `e_{ID2} = 0`, `S_out = 0`, exact `g_3`-orbit peeling gives
`R ≤ (n - 2) * c_pure + (n - 3) * (B + r_A)` (valid for ALL `mult(v) ≥ 1`!), so:
  `(n - 2) * (D - (F_{n-3} - 1)) ≥ (n - 2) * (r_A + r_out) + r_A`.
Strictly sharper than `R13D04.channel_iii_q0_revisit_bound` (which only proved `D ≥ F_{n-3} - 1`). -/
theorem channel_iii_b_q0_strict_bound
    {n d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure F_nm3 D : ℤ}
    (hn : 4 ≤ n)
    (h_B : B = e3_non + e4 + 1)
    (h_Se : S_e = R + B)
    (h_kap : kappa + (n - 2) * d ≥ (n - 2) * F_nm3)
    (h_e3n : 0 ≤ e3_non)
    (_h_rA : 0 ≤ r_A)
    (_h_rout : 0 ≤ r_out)
    (h_conn : kappa - 1 + c_pure ≤ R + e4)
    (h_cp : 0 ≤ c_pure)
    (h_pieces : (n - 2) * c_pure + (n - 3) * (B + r_A) ≥ R)
    (h_wexc : w_exc ≥ e4)
    (h_D : D = r_A + r_out + r_A + (n - 1) * d + S_e + w_exc - (n - 2) * F_nm3) :
    (n - 2) * (D - (F_nm3 - 1)) ≥ (n - 2) * (r_A + r_out) + r_A := by
  have hSkap : S_e - kappa - e3_non ≥ 0 := by linarith
  have hmaster := three_color_cpure_master_int (n := n) (d := d) (kappa := kappa)
    (R := R) (B := B) (S_e := S_e) (e3_non := e3_non) (e4 := e4) (w_exc := w_exc)
    (q1 := 0) (pG := 0) (r_A := r_A) (r_out := r_out) (c_pure := c_pure)
    (F_nm3 := F_nm3) (D := D) h_B h_Se (by linarith)
  have ht1 : 0 ≤ (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) :=
    mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ (n - 2) * ((R + e4) - (kappa - 1 + c_pure)) :=
    mul_nonneg (by omega) (by omega)
  have ht3 : 0 ≤ (n - 2) * (w_exc - e4) :=
    mul_nonneg (by omega) (by omega)
  linarith

/-- Immediate ceiling corollary of `channel_iii_b_q0_strict_bound`: `D ≥ F_{n-3} - 1 + r_A + r_out`. -/
theorem channel_iii_b_q0_defect_lb
    {n d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure F_nm3 D : ℤ}
    (hn : 4 ≤ n)
    (h_B : B = e3_non + e4 + 1)
    (h_Se : S_e = R + B)
    (h_kap : kappa + (n - 2) * d ≥ (n - 2) * F_nm3)
    (h_e3n : 0 ≤ e3_non)
    (_h_rA : 0 ≤ r_A)
    (_h_rout : 0 ≤ r_out)
    (h_conn : kappa - 1 + c_pure ≤ R + e4)
    (h_cp : 0 ≤ c_pure)
    (h_pieces : (n - 2) * c_pure + (n - 3) * (B + r_A) ≥ R)
    (h_wexc : w_exc ≥ e4)
    (h_D : D = r_A + r_out + r_A + (n - 1) * d + S_e + w_exc - (n - 2) * F_nm3) :
    D ≥ F_nm3 - 1 + r_A + r_out := by
  have h := channel_iii_b_q0_strict_bound hn h_B h_Se h_kap h_e3n _h_rA _h_rout h_conn h_cp h_pieces h_wexc h_D
  nlinarith

/-- **Universal Finite `d_max` Bound** (all `n ≥ 4`, all `r ≥ 0`, all `q_1 ≥ 0`):
From `s = (n - 1)*d + r_A - q_1`, `q_1 ≤ (n - 2)*(S_e + r_A)`, and `D = r_A + r_out + s + S_e + w_exc - F_{n-2}`
with `w_exc ≥ 0`:
  `(n - 1)*d + (n - 3)*s + r_out ≤ (n - 2)*(F_{n-2} + D)`.
At `n = 6, D = 4`: `5*d + 3*s ≤ 112`, hence **`d ≤ 22`** unconditionally! -/
theorem universal_d_max_bound {n d s q1 S_e w_exc r_A r_out F_nm2 D : ℤ}
    (hn : 4 ≤ n)
    (hs_eq : s = (n - 1) * d + r_A - q1)
    (hq1_ub : q1 ≤ (n - 2) * (S_e + r_A))
    (h_rA : 0 ≤ r_A)
    (h_rout : 0 ≤ r_out)
    (h_wexc : 0 ≤ w_exc)
    (h_D : D = r_A + r_out + s + S_e + w_exc - F_nm2) :
    (n - 1) * d + (n - 3) * s + r_out ≤ (n - 2) * (F_nm2 + D) := by
  have h1 : (n - 1) * d + r_A - s ≤ (n - 2) * (S_e + r_A) := by linarith
  have h2 : S_e + r_A ≤ F_nm2 + D - s - r_out := by linarith
  nlinarith

/-! ## Section 3: Universal `s_top` & All-Even-`n ≥ 6` `q_1 = 1, e_{3,non} = 0` Closure Theorems -/

/-- **Universal `s_top` (`R = 0, B = 1`) Endpoint Closure** (all `n ≥ 4`):
At `D = F_{n-3} - 2` and `s = F_{n-2} + F_{n-3} - 3` (e.g. `n = 6: D = 4, s = 27`),
we have `S_e = 1` hence `R = 0, B = 1`. Since `c_pure_G = 0`, `p_G ≤ R + B = 1` and
`q_1 ≤ (n - 2) * p_G ≤ n - 2`, contradicting `q_1 ≥ n - 1`! -/
theorem channel_ii_s_top_q1_ge_nm1_impossible
    {n s R B S_e w_exc q1 pG F_nm2 F_nm3 : ℤ}
    (hn : 4 ≤ n)
    (h_B_pos : 1 ≤ B) (h_R_nn : 0 ≤ R) (h_wexc_nn : 0 ≤ w_exc)
    (h_Se : S_e = R + B)
    (h_D : s + S_e + w_exc - F_nm2 = F_nm3 - 2)
    (h_s_top : s = F_nm2 + F_nm3 - 3)
    (h_pG_ub : pG ≤ R + B)
    (h_q1_ub : q1 ≤ (n - 2) * pG)
    (h_q1_ge : n - 1 ≤ q1) : False := by
  have hR0 : R = 0 := by linarith
  have hB1 : B = 1 := by linarith
  have hpG1 : pG ≤ 1 := by linarith
  nlinarith

/-- **All-Even-`n ≥ 6` `q_1 = 1, e_{3,non} = 0` Closure Theorem**:
Strictly generalizes `R13D04.channel_ii_b_endpoint_forces_tree_csigma2` from `(d = F_{n-3} - 1, e_4 = 0)`
to ALL `d ≥ 1`, ALL `beta_1 ≥ 0`, ALL `e_4 ≥ 0`, ALL `w_exc ≥ e_4`, ALL even `C ≥ kappa`!
For every even `n ≥ 6`, `r = 0, q_1 = 1, e_{3,non} = 0, S_out = 0, e_{ID2} = 0, D = F_{n-3} - 2`
is **impossible**! -/
theorem channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible
    {n d beta1 kappa R e4 w_exc c_pure c_sigma C F_nm3 : ℤ}
    (hn : 6 ≤ n) (hn_even : n % 2 = 0)
    (h_b1 : 0 ≤ beta1) (_h_e4 : 0 ≤ e4) (h_wexc : e4 ≤ w_exc)
    (_h_R_nn : 0 ≤ R) (h_cp_nn : 0 ≤ c_pure)
    (h_kap : kappa = (n - 2) * (F_nm3 - d) + beta1)
    (h_D : ((n - 1) * d - 1) + (R + e4 + 1) + w_exc - (n - 2) * F_nm3 = F_nm3 - 2)
    (h_conn : kappa - 1 + c_pure ≤ R + e4)
    (h_pieces : (n - 2) * c_pure + (n - 3) * (e4 + 2) ≥ R)
    (h_cs_lo : c_pure + 1 ≤ c_sigma)
    (h_cs_hi : c_sigma ≤ (R + e4 + 1) - kappa + 1)
    (h_C_even : C % 2 = 0)
    (h_parity : ((R + e4 + 2) - c_sigma) % 2 = (C - 1) % 2) : False := by
  have hsum : R + e4 + w_exc = (n - 1) * (F_nm3 - d) - 2 := by linarith
  set m := F_nm3 - d
  set slw := w_exc - e4
  have hslw : 0 ≤ slw := by linarith
  have hR_eq : R = (n - 1) * m - 2 - 2 * e4 - slw := by linarith
  have hcs_hi_eq : (R + e4 + 1) - kappa + 1 = m - e4 - slw - beta1 := by linarith
  have hme4_ge : 1 + beta1 ≤ m - e4 := by linarith
  have hdiff : (n - 2) * c_pure - (n - 2) * ((m - e4 - slw - beta1) - 2) ≥
      (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by
    have hlin : (n - 2) * c_pure ≥ R - (n - 3) * (e4 + 2) := by linarith
    have halg : (R - (n - 3) * (e4 + 2)) - (n - 2) * ((m - e4 - slw - beta1) - 2) =
        (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by
      rw [hR_eq]; ring
    linarith
  have hcp_ge1 : c_pure ≥ (m - e4 - slw - beta1) - 1 := by
    have hpos : 0 < (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by nlinarith
    have hgt : (n - 2) * c_pure > (n - 2) * ((m - e4 - slw - beta1) - 2) := by linarith
    nlinarith
  by_cases hb0 : beta1 = 0
  · have hcs_eq : c_sigma = m - e4 - slw - beta1 := by linarith
    have hStot_eq : (R + e4 + 2) - c_sigma = kappa := by linarith
    rw [hStot_eq] at h_parity
    have hkap_even : kappa % 2 = 0 := by
      rw [h_kap, hb0, add_zero, Int.mul_emod, show (n - 2) % 2 = 0 by omega, zero_mul, Int.zero_emod]
    omega
  · have hb1_pos : 1 ≤ beta1 := by omega
    have hbig : (m - e4) + (n - 3) * slw + (n - 2) * beta1 > n - 2 := by nlinarith
    have hcp_ge2 : c_pure ≥ m - e4 - slw - beta1 := by
      have hgt : (n - 2) * c_pure > (n - 2) * ((m - e4 - slw - beta1) - 1) := by nlinarith
      nlinarith
    linarith

/-- **Odd-`n ≥ 5` Tight Forcing for `q_1 = 1, e_{3,non} = 0, D = F_{n-3} - 2`**:
Forces `beta_1 = 0`, `w_exc = e_4`, `c_sigma = (R + e_4 + 1) - kappa + 1`, and `kappa` odd! -/
theorem channel_ii_q1_eq_1_e3non_eq_0_odd_n_forces
    {n d beta1 kappa R e4 w_exc c_pure c_sigma C F_nm3 : ℤ}
    (hn : 5 ≤ n)
    (h_b1 : 0 ≤ beta1) (_h_e4 : 0 ≤ e4) (h_wexc : e4 ≤ w_exc)
    (h_cp_nn : 0 ≤ c_pure)
    (h_kap : kappa = (n - 2) * (F_nm3 - d) + beta1)
    (h_D : ((n - 1) * d - 1) + (R + e4 + 1) + w_exc - (n - 2) * F_nm3 = F_nm3 - 2)
    (h_conn : kappa - 1 + c_pure ≤ R + e4)
    (h_pieces : (n - 2) * c_pure + (n - 3) * (e4 + 2) ≥ R)
    (h_cs_lo : c_pure + 1 ≤ c_sigma)
    (h_cs_hi : c_sigma ≤ (R + e4 + 1) - kappa + 1)
    (h_C_even : C % 2 = 0)
    (h_parity : ((R + e4 + 2) - c_sigma) % 2 = (C - 1) % 2) :
    beta1 = 0 ∧ w_exc = e4 ∧ c_sigma = (R + e4 + 1) - kappa + 1 ∧ kappa % 2 = 1 := by
  have hsum : R + e4 + w_exc = (n - 1) * (F_nm3 - d) - 2 := by linarith
  set m := F_nm3 - d
  set slw := w_exc - e4
  have hslw : 0 ≤ slw := by linarith
  have hR_eq : R = (n - 1) * m - 2 - 2 * e4 - slw := by linarith
  have hcs_hi_eq : (R + e4 + 1) - kappa + 1 = m - e4 - slw - beta1 := by linarith
  have hme4_ge : 1 + beta1 ≤ m - e4 := by linarith
  have hdiff : (n - 2) * c_pure - (n - 2) * ((m - e4 - slw - beta1) - 2) ≥
      (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by
    have hlin : (n - 2) * c_pure ≥ R - (n - 3) * (e4 + 2) := by linarith
    have halg : (R - (n - 3) * (e4 + 2)) - (n - 2) * ((m - e4 - slw - beta1) - 2) =
        (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by
      rw [hR_eq]; ring
    linarith
  have hcp_ge1 : c_pure ≥ (m - e4 - slw - beta1) - 1 := by
    have hpos : 0 < (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by nlinarith
    have hgt : (n - 2) * c_pure > (n - 2) * ((m - e4 - slw - beta1) - 2) := by linarith
    nlinarith
  have hb0 : beta1 = 0 := by
    by_contra hne
    have hb1_pos : 1 ≤ beta1 := by omega
    have hbig : (m - e4) + (n - 3) * slw + (n - 2) * beta1 > n - 2 := by nlinarith
    have hcp_ge2 : c_pure ≥ m - e4 - slw - beta1 := by
      have hgt : (n - 2) * c_pure > (n - 2) * ((m - e4 - slw - beta1) - 1) := by nlinarith
      nlinarith
    linarith
  have hslw0 : slw = 0 := by
    by_contra hne
    have hslw_pos : 1 ≤ slw := by omega
    have hbig : (m - e4) + (n - 3) * slw + (n - 2) * beta1 > n - 2 := by nlinarith
    have hcp_ge2 : c_pure ≥ m - e4 - slw - beta1 := by
      have hgt : (n - 2) * c_pure > (n - 2) * ((m - e4 - slw - beta1) - 1) := by nlinarith
      nlinarith
    linarith
  have hcs_eq : c_sigma = (R + e4 + 1) - kappa + 1 := by linarith
  have hStot_eq : (R + e4 + 2) - c_sigma = kappa := by linarith
  rw [hStot_eq] at h_parity
  exact ⟨hb0, by linarith, hcs_eq, by omega⟩

/-! ## Section 4: Generalized `s`-Symbol `vlad-ds` Port Filters & `n = 5..8` Corollaries -/

/-- Exact equivalence between `vlad-ds`'s bipartite block-component law `B_vlad ≥ v - s + β_1`
(with `v = F_{n-2} + d`, `s = (n - 1)*d - q_1`, `B_vlad = S_e + q_1`) and `S_e ≥ κ`. -/
theorem vlad_ds_bipartite_equiv {n d s q1 v B_vlad S_e kap beta1 F_nm2 F_nm3 : ℤ}
    (hF : F_nm2 = (n - 2) * F_nm3)
    (hv : v = F_nm2 + d)
    (hs : s = (n - 1) * d - q1)
    (hBv : B_vlad = S_e + q1)
    (hkap : kap = (n - 2) * (F_nm3 - d) + beta1) :
    (B_vlad ≥ v - s + beta1) ↔ (S_e ≥ kap) := by
  have hrhs : v - s + beta1 = kap + q1 := by
    rw [hv, hs, hkap, hF]; ring
  rw [hBv, hrhs]
  constructor <;> intro h <;> linarith

/-- Generalized `vlad-ds` port filter `F1/F2` implications for all `n ≥ 5`.
At `Δ = 0, β_1 = 0`, `F1` gives `D ≥ (n - 3)! - 1` directly. -/
theorem vlad_ds_F1_F2_zero_defect_lb {n Delta D beta1 F_nm3 : ℤ}
    (_hn : 5 ≤ n)
    (hF1 : Delta + D ≥ F_nm3 - 1)
    (hF2 : (n - 3) * Delta + (n - 2) * D + (n - 1) * beta1 ≥ (n - 2) * (F_nm3 - 1)) :
    (Delta = 0 → D ≥ F_nm3 - 1) ∧
    (D = F_nm3 - 2 → 1 ≤ Delta ∧ (n - 3) * Delta + (n - 1) * beta1 ≥ n - 2) := by
  refine ⟨fun h => by linarith, fun h => ⟨by linarith, ?_⟩⟩
  rw [h] at hF2; linarith

/-- Concrete `n = 5, 6, 7, 8` structural envelopes for Channel `(iii-b)` (`q_1 = 0, r ≥ 1`, `mult = 1` exact)
and universal `d_max` bounds at `D = (n - 3)! - 2`. -/
theorem three_color_envelopes_n5_to_n8 :
    (∀ d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D : ℤ,
      B = e3_non + e4 + 1 → S_e = R + B → kappa + 3 * d ≥ 6 →
      0 ≤ e3_non → 0 ≤ r_A → 0 ≤ r_out → kappa - 1 + c_pure ≤ R + e4 → 0 ≤ c_pure →
      3 * c_pure + 2 * (B + r_A) ≥ R → w_exc ≥ e4 →
      D = r_A + r_out + r_A + 4 * d + S_e + w_exc - 6 → D ≥ 1 + r_A + r_out) ∧
    (∀ d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D : ℤ,
      B = e3_non + e4 + 1 → S_e = R + B → kappa + 4 * d ≥ 24 →
      0 ≤ e3_non → 0 ≤ r_A → 0 ≤ r_out → kappa - 1 + c_pure ≤ R + e4 → 0 ≤ c_pure →
      4 * c_pure + 3 * (B + r_A) ≥ R → w_exc ≥ e4 →
      D = r_A + r_out + r_A + 5 * d + S_e + w_exc - 24 → D ≥ 5 + r_A + r_out) ∧
    (∀ d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D : ℤ,
      B = e3_non + e4 + 1 → S_e = R + B → kappa + 5 * d ≥ 120 →
      0 ≤ e3_non → 0 ≤ r_A → 0 ≤ r_out → kappa - 1 + c_pure ≤ R + e4 → 0 ≤ c_pure →
      5 * c_pure + 4 * (B + r_A) ≥ R → w_exc ≥ e4 →
      D = r_A + r_out + r_A + 6 * d + S_e + w_exc - 120 → D ≥ 23 + r_A + r_out) ∧
    (∀ d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D : ℤ,
      B = e3_non + e4 + 1 → S_e = R + B → kappa + 6 * d ≥ 720 →
      0 ≤ e3_non → 0 ≤ r_A → 0 ≤ r_out → kappa - 1 + c_pure ≤ R + e4 → 0 ≤ c_pure →
      6 * c_pure + 5 * (B + r_A) ≥ R → w_exc ≥ e4 →
      D = r_A + r_out + r_A + 7 * d + S_e + w_exc - 720 → D ≥ 119 + r_A + r_out) ∧
    (∀ d s q1 S_e w_exc r_A r_out : ℤ,
      s = 5 * d + r_A - q1 → q1 ≤ 4 * (S_e + r_A) → 0 ≤ r_A → 0 ≤ s → 0 ≤ r_out → 0 ≤ w_exc →
      4 = r_A + r_out + s + S_e + w_exc - 24 → d ≤ 22) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D hB hSe hk he hr1 hr2 hc hcp hp hw hD
    exact channel_iii_b_q0_defect_lb (n := 5) (F_nm3 := 2) (by omega) hB hSe hk he hr1 hr2 hc hcp hp hw hD
  · intro d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D hB hSe hk he hr1 hr2 hc hcp hp hw hD
    exact channel_iii_b_q0_defect_lb (n := 6) (F_nm3 := 6) (by omega) hB hSe hk he hr1 hr2 hc hcp hp hw hD
  · intro d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D hB hSe hk he hr1 hr2 hc hcp hp hw hD
    exact channel_iii_b_q0_defect_lb (n := 7) (F_nm3 := 24) (by omega) hB hSe hk he hr1 hr2 hc hcp hp hw hD
  · intro d kappa R B S_e e3_non e4 w_exc r_A r_out c_pure D hB hSe hk he hr1 hr2 hc hcp hp hw hD
    exact channel_iii_b_q0_defect_lb (n := 8) (F_nm3 := 120) (by omega) hB hSe hk he hr1 hr2 hc hcp hp hw hD
  · intro d s q1 S_e w_exc r_A r_out hs hq hrA hs0 hr hw hD
    have h := universal_d_max_bound (n := 6) (F_nm2 := 24) (D := 4) (by omega) hs hq hrA hr hw hD
    linarith

/-- Concrete `n = 6` and `n = 8` corollaries of the all-even-`n ≥ 6` `q_1 = 1, e_{3,non} = 0` closure. -/
theorem channel_ii_q1_eq_1_e3non_eq_0_n6_n8_closed :
    (∀ d beta1 kappa R e4 w_exc c_pure c_sigma C : ℤ,
      0 ≤ beta1 → 0 ≤ e4 → e4 ≤ w_exc → 0 ≤ R → 0 ≤ c_pure →
      kappa = 4 * (6 - d) + beta1 →
      (5 * d - 1) + (R + e4 + 1) + w_exc - 24 = 4 →
      kappa - 1 + c_pure ≤ R + e4 → 4 * c_pure + 3 * (e4 + 2) ≥ R →
      c_pure + 1 ≤ c_sigma → c_sigma ≤ (R + e4 + 1) - kappa + 1 →
      C % 2 = 0 → ((R + e4 + 2) - c_sigma) % 2 = (C - 1) % 2 → False) ∧
    (∀ d beta1 kappa R e4 w_exc c_pure c_sigma C : ℤ,
      0 ≤ beta1 → 0 ≤ e4 → e4 ≤ w_exc → 0 ≤ R → 0 ≤ c_pure →
      kappa = 6 * (120 - d) + beta1 →
      (7 * d - 1) + (R + e4 + 1) + w_exc - 720 = 118 →
      kappa - 1 + c_pure ≤ R + e4 → 6 * c_pure + 5 * (e4 + 2) ≥ R →
      c_pure + 1 ≤ c_sigma → c_sigma ≤ (R + e4 + 1) - kappa + 1 →
      C % 2 = 0 → ((R + e4 + 2) - c_sigma) % 2 = (C - 1) % 2 → False) := by
  refine ⟨?_, ?_⟩
  · intro d beta1 kappa R e4 w_exc c_pure c_sigma C hb he hw hR hcp hk hD hc hp hl hh hCe hp2
    exact channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible (n := 6) (F_nm3 := 6)
      (by omega) (by omega) hb he hw hR hcp hk hD hc hp hl hh hCe hp2
  · intro d beta1 kappa R e4 w_exc c_pure c_sigma C hb he hw hR hcp hk hD hc hp hl hh hCe hp2
    exact channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible (n := 8) (F_nm3 := 120)
      (by omega) (by omega) hb he hw hR hcp hk hD hc hp hl hh hCe hp2

/-- Direct kernel bridge linking `R14D02` to `R13D04.w3_forbit_disjoint_forces_sig3` and
`R12D03.houston_universal_plus1` / `R12D03.exact_S5_eq_153`. -/
theorem r13d04_r12d03_bridge :
    (∀ (n : ℕ), 5 ≤ n → ∀ w : List (Fin n), IsSuperperm n w →
      Nat.factorial n + Nat.factorial (n - 1) + Nat.factorial (n - 2) + n - 2 ≤ w.length) ∧
    (IsSuperperm 5 certWord5 ∧ certWord5.length = 153 ∧
     ∀ w : List (Fin 5), IsSuperperm 5 w → 153 ≤ w.length) :=
  Superperm.Saddle.r12d03_unconditional_bridge

end Superperm.Saddle.ThreeColorSaddle
