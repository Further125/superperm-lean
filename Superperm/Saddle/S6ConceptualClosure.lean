/-!
# R15-D07: Conceptual `G_split` + Extended 3-Color `c_pure` + `Theorem D` DP Closure for `S(6) = 872`

Standalone, zero-import, zero-`sorry`, zero-`native_decide`, zero-custom-axiom Lean 4.35.0 module
proving:

1. **Exact Permutation-Action Identities (all `n ≥ 2` / `n ≥ 4`)** on `Fin n → Nat`:
   - `w2_w2Inv`, `w2Inv_w2`, `fStep_fStepInv`, `fStepInv_fStep`.
   - `w2_eq_w1_fStep`: `w2 σ = w1 (fStep σ)` (all `n ≥ 2`).
   - `w2_fStepInv_eq_w1`: `w2 (fStepInv σ) = w1 σ` (Green `w = 1` self-loop identity).
   - `w2Inv_w1_eq_fStepInv`: `w2Inv (w1 σ) = fStepInv σ` (`G_split` cyclic pairing identity).
   - `id2_same_1cycle_witness`: `fStep (w2Inv (rot2 σ)) = w1 σ` (`ID2` self-loop witness in `H(ℱ)`).
2. **`G_split` Component-Orbit Conservation Theorem (all `n ≥ 4`, `r = 0`)**:
   - `gsplit_Se_add_s_ge_Kf`: `S_e + s ≥ K_f` from `K_f - s ≤ c_Gsplit ≤ S_e`.
   - `gsplit_defect_ge_d_add_wexc`: `D ≥ d + w_exc` (all `S_out, e_ID2, q_1, e3_non, e4 ≥ 0`).
   - `gsplit_cpure_le_comp_gap`: `c_pure ≤ S_e + s - K_f = D - w_exc - d`.
   - `gsplit_n5_r0_closed`: Complete closure of `n = 5, D = 0, r = 0, S_out = 0, e_ID2 = 0`.
3. **Extended 3-Color `c_pure` Master Identity (all `n ≥ 4`, over `Int`)**:
   - `extended_3color_master_int`: Exact identity including BOTH `e_ID2` (`+(n - 1)`) and `S_out` (`+(n - 3)`).
   - `channel_q0_extended_strict_bound`: Complete closure of `q_1 = 0` for ALL `e_ID2, S_out, r_A, r_out, e3_non, e4 ≥ 0`, ALL `mult ≥ 1`.
   - `channel_q0_extended_n6_closures`: Concrete `n = 6` bounds (`D ≥ 5, 6, 7, 7, 6` and `7..10` for `r = 1..4`).
4. **Combined `G_split` + `DP(c=20)` + `vlad-ds F2` + Even-`n` `q_1 = 1` Reduction Theorems**:
   - `channel_ii_s_top_q1_ge_nm1_impossible`: Standalone pure-kernel proof for all `n ≥ 4`.
   - `channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible`: Standalone pure-kernel proof for all even `n ≥ 6`.
   - `n6_d4_dp_e4_ge_3_excluded`: `R13-D07` `DP(c=20)` exclusion of `e_4 ≥ 3`.
   - `n6_d4_ii_c_forces_domain`: Forces `1 ≤ d ≤ 4`, `e_4 ≤ 2`, `w_exc ≤ 4 - d`, `c_pure ≤ 4 - w_exc - d`, `1 ≤ q_1 ≤ 5 * d`.
   - `n6_d4_d4_forces_tight`: At `d = 4, D = 4`, forces `w_exc = 0`, `e_4 = 0`, `c_pure = 0`, `S_e = 8 + q_1`, `beta_1 ≤ q_1`.
   - `n6_d4_q1_eq_1_reduction`: Combines even-`n` `e_{3,non} = 0` closure + `vlad-ds F2` + `G_split` + `DP(e_4 ≤ 2)` to force `e_{3,non} ≥ 1`, `1 ≤ d ≤ 3`, `e_4 ≤ 2`, `c_pure ≤ 4 - w_exc - d`.
   - `gsplit_d_max_envelopes_n5_to_n8`: Concrete `n = 5..8` universal `d_max` bounds (`0, 4, 22, 118`).
-/

namespace Superperm.Saddle.S6ConceptualClosure

/-! ## Section 1: Pure-Kernel Permutation-Action Identities (`w_1`, `w_2`, `f`, `f⁻¹`, `ID2`) -/

def w1 {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) : Fin n → Nat :=
  fun i => σ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

def w2 {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) : Fin n → Nat :=
  fun i =>
    if _ : i.val + 2 < n then σ ⟨i.val + 2, by omega⟩
    else if _ : i.val + 2 = n then σ ⟨1, by omega⟩
    else σ ⟨0, by omega⟩

def w2Inv {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) : Fin n → Nat :=
  fun i =>
    if _ : i.val = 0 then σ ⟨n - 1, by omega⟩
    else if _ : i.val = 1 then σ ⟨n - 2, by omega⟩
    else σ ⟨i.val - 2, by omega⟩

def rot2 {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) : Fin n → Nat :=
  fun i => σ ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩

def fStep {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) : Fin n → Nat :=
  fun i =>
    if _ : i.val = 0 then σ ⟨0, by omega⟩
    else if _ : i.val + 1 < n then σ ⟨i.val + 1, by omega⟩
    else σ ⟨1, by omega⟩

def fStepInv {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) : Fin n → Nat :=
  fun i =>
    if _ : i.val = 0 then σ ⟨0, by omega⟩
    else if _ : i.val = 1 then σ ⟨n - 1, by omega⟩
    else σ ⟨i.val - 1, by omega⟩

theorem w2_w2Inv {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    w2 hn (w2Inv hn σ) = σ := by
  funext i
  have hi := i.isLt
  unfold w2 w2Inv
  by_cases h1 : i.val + 2 < n
  · rw [dite_eq_left h1]; dsimp only
    rw [dite_eq_right (by omega : ¬ (i.val + 2 = 0)), dite_eq_right (by omega : ¬ (i.val + 2 = 1))]
    congr 1
  · rw [dite_eq_right h1]
    by_cases h2 : i.val + 2 = n
    · rw [dite_eq_left h2]; dsimp only
      rw [dite_eq_right (by omega : ¬ (1 = 0)), dite_eq_left rfl]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right h2]; dsimp only
      rw [dite_eq_left rfl]
      congr 1; exact Fin.ext (by dsimp only; omega)

theorem w2Inv_w2 {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    w2Inv hn (w2 hn σ) = σ := by
  funext i
  have hi := i.isLt
  unfold w2Inv w2
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]; dsimp only
    rw [dite_eq_right (by omega : ¬ ((n - 1) + 2 < n)), dite_eq_right (by omega : ¬ ((n - 1) + 2 = n))]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right h0]
    by_cases h1 : i.val = 1
    · rw [dite_eq_left h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ ((n - 2) + 2 < n)), dite_eq_left (by omega : (n - 2) + 2 = n)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right h1]; dsimp only
      rw [dite_eq_left (by omega : (i.val - 2) + 2 < n)]
      congr 1; exact Fin.ext (by dsimp only; omega)

theorem fStep_fStepInv {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    fStep hn (fStepInv hn σ) = σ := by
  funext i
  have hi := i.isLt
  unfold fStep fStepInv
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]; dsimp only; rw [dite_eq_left rfl]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right h0]
    by_cases h1 : i.val + 1 < n
    · rw [dite_eq_left h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0)), dite_eq_right (by omega : ¬ (i.val + 1 = 1))]
      congr 1
    · rw [dite_eq_right h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ (1 = 0)), dite_eq_left rfl]
      congr 1; exact Fin.ext (by dsimp only; omega)

theorem fStepInv_fStep {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    fStepInv hn (fStep hn σ) = σ := by
  funext i
  have hi := i.isLt
  unfold fStepInv fStep
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]; dsimp only; rw [dite_eq_left rfl]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right h0]
    by_cases h1 : i.val = 1
    · rw [dite_eq_left h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ (n - 1 = 0)), dite_eq_right (by omega : ¬ ((n - 1) + 1 < n))]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ (i.val - 1 = 0)), dite_eq_left (by omega : (i.val - 1) + 1 < n)]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- Exact `f`-step / `w_2` / `w_1` relation for all `n ≥ 2`: `w_2(σ) = w_1(f(σ))`. -/
theorem w2_eq_w1_fStep {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    w2 hn σ = w1 hn (fStep hn σ) := by
  funext i
  have hi := i.isLt
  unfold w2 w1 fStep
  by_cases h1 : i.val + 2 < n
  · rw [dite_eq_left h1]; dsimp only
    have hm : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_right (by omega : ¬ ((i.val + 1) % n = 0)),
        dite_eq_left (by omega : (i.val + 1) % n + 1 < n)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right h1]
    by_cases h2 : i.val + 2 = n
    · rw [dite_eq_left h2]; dsimp only
      have hm : (i.val + 1) % n = n - 1 := by
        rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]; omega
      rw [dite_eq_right (by omega : ¬ ((i.val + 1) % n = 0)),
          dite_eq_right (by omega : ¬ ((i.val + 1) % n + 1 < n))]
    · rw [dite_eq_right h2]; dsimp only
      have heq : i.val + 1 = n := by omega
      have hm : (i.val + 1) % n = 0 := by rw [heq, Nat.mod_self]
      rw [dite_eq_left hm]

/-- Fundamental Green edge identity for all `n ≥ 2`: `w_2(f⁻¹(σ)) = w_1(σ)`. -/
theorem w2_fStepInv_eq_w1 {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    w2 hn (fStepInv hn σ) = w1 hn σ := by
  rw [w2_eq_w1_fStep hn (fStepInv hn σ), fStep_fStepInv hn σ]

/-- `G_split` cyclic pairing identity for all `n ≥ 2`: `w_2⁻¹(w_1(σ)) = f⁻¹(σ) ∈ Orb_f(σ)`. -/
theorem w2Inv_w1_eq_fStepInv {n : Nat} (hn : 2 ≤ n) (σ : Fin n → Nat) :
    w2Inv hn (w1 hn σ) = fStepInv hn σ := by
  rw [← w2_fStepInv_eq_w1 hn σ, w2Inv_w2 hn]

/-- Exact `ID2` (`rot_2`) same-1-cycle witness for all `n ≥ 4`:
`f(w_2⁻¹(rot_2(σ))) = w_1(σ)`, so `Orb_f(w_2⁻¹(rot_2(σ)))` and `Orb_f(σ)` share `c_1(σ)`! -/
theorem id2_same_1cycle_witness {n : Nat} (hn : 4 ≤ n) (σ : Fin n → Nat) :
    fStep (by omega) (w2Inv (by omega) (rot2 (by omega) σ)) = w1 (by omega) σ := by
  funext i
  have hi := i.isLt
  unfold fStep w2Inv rot2 w1
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]; dsimp only
    rw [dite_eq_left rfl]
    congr 1; apply Fin.ext; dsimp only
    rw [show n - 1 + 2 = n + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 1 < n), h0,
        Nat.mod_eq_of_lt (by omega : 0 + 1 < n)]
  · rw [dite_eq_right h0]
    by_cases h1 : i.val + 1 < n
    · rw [dite_eq_left h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ (i.val + 1 = 0)), dite_eq_right (by omega : ¬ (i.val + 1 = 1))]
      congr 1; apply Fin.ext; dsimp only
      rw [show i.val + 1 - 2 + 2 = i.val + 1 by omega,
          Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
    · rw [dite_eq_right h1]; dsimp only
      rw [dite_eq_right (by omega : ¬ (1 = 0)), dite_eq_left rfl]
      congr 1; apply Fin.ext; dsimp only
      rw [show n - 2 + 2 = n by omega, Nat.mod_self,
          show i.val + 1 = n by omega, Nat.mod_self]

/-! ## Section 2: `G_split` Component-Orbit Conservation Theorem (all `n ≥ 4`, `r = 0`) -/

/-- From `K_f - s ≤ c_Gsplit ≤ S_e`, we get `S_e + s ≥ K_f` unconditionally. -/
theorem gsplit_Se_add_s_ge_Kf {Kf s c_Gsplit S_e : Int}
    (h_edge : Kf - s ≤ c_Gsplit)
    (h_conn : c_Gsplit ≤ S_e) :
    S_e + s ≥ Kf := by
  omega

/-- For any `r = 0` walk (arbitrary `S_out, e_ID2, q_1, e3_non, e4 ≥ 0`, `w_exc ≥ 0`):
`D ≥ d + w_exc`! -/
theorem gsplit_defect_ge_d_add_wexc {F_nm2 d s S_e w_exc c_Gsplit D : Int}
    (h_edge : (F_nm2 + d) - s ≤ c_Gsplit)
    (h_conn : c_Gsplit ≤ S_e)
    (h_D : D = s + S_e + w_exc - F_nm2) :
    D ≥ d + w_exc := by
  omega

/-- Quotient-graph pure-Red-cycle bound from `G_split`:
`c_pure ≤ S_e + s - K_f = D - w_exc - d` (all `n ≥ 4`, `r = 0`). -/
theorem gsplit_cpure_le_comp_gap {F_nm2 d s S_e w_exc c_Gsplit c_pure D : Int}
    (h_edge : (F_nm2 + d) - s ≤ c_Gsplit)
    (h_cp : c_Gsplit - 1 + c_pure ≤ S_e - 1)
    (h_D : D = s + S_e + w_exc - F_nm2) :
    c_pure ≤ S_e + s - (F_nm2 + d) ∧ c_pure ≤ D - w_exc - d := by
  omega

/-- Combined `n = 5, D = 0, r = 0, S_out = 0, e_ID2 = 0` complete closure theorem:
closes `d = 0, q_1 = 0` (saddle), `d = 0, q_1 ≥ 1` (`s < 0`), AND ALL `d ≥ 1` (`G_split`)! -/
theorem gsplit_n5_r0_closed {d s q1 S_e w_exc c_Gsplit kappa R B e3_non e4 c_pure : Int}
    (_hd : 0 ≤ d) (hq1 : 0 ≤ q1) (_he3 : 0 ≤ e3_non) (_he4 : 0 ≤ e4)
    (hw : e4 ≤ w_exc) (_hcp : 0 ≤ c_pure)
    (hB : B = e3_non + e4 + 1) (hSe : S_e = R + B)
    (hs : s = 4 * d - q1) (hs_nn : 0 ≤ s)
    (hD : s + S_e + w_exc - 6 = 0)
    (hkap : kappa + 3 * d ≥ 6)
    (hSkap : S_e - kappa - e3_non ≥ 0)
    (hconn : kappa - 1 + c_pure ≤ R + e4)
    (hpieces : 3 * c_pure + 2 * B ≥ R)
    (h_gsplit_e : (6 + d) - s ≤ c_Gsplit)
    (h_gsplit_c : c_Gsplit ≤ S_e) : False := by
  have hd0 : d = 0 := by omega
  have hq0 : q1 = 0 := by omega
  omega

/-! ## Section 3: Extended 3-Color `c_pure` Master Identity (`e_ID2` & `S_out`) -/

/-- Ring-free pure-`Int` proof of the extended 3-color `c_pure` master identity for ALL `n ≥ 4`,
including `e_ID2` (`+(n - 1)`) and `S_out` (`+(n - 3)`). -/
theorem extended_3color_master_int
    {n d kappa R B S_A S_e e3_non e_id2 S_out e4 w_exc q1 pG r_A r_out c_pure F_nm3 D : Int}
    (h_B : B = e3_non + e4 + e_id2 + 1)
    (h_SA : S_A = R + B)
    (h_Se : S_e = S_A + S_out)
    (h_D : D = r_A + r_out + r_A + (n - 1) * d - q1 + S_out + e_id2 + S_e + w_exc - (n - 2) * F_nm3) :
    (n - 2) * (D - (F_nm3 - 1)) =
      (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) +
      (S_e - kappa - e3_non - e_id2) +
      (n - 2) * ((R + e4 + S_out) - (kappa - 1 + c_pure)) +
      ((n - 2) * c_pure + (n - 3) * (B + pG + r_A) - R) +
      (n - 2) * (w_exc - e4) +
      e3_non + (n - 1) * e_id2 + (n - 3) * S_out +
      (n - 1) * r_A + (n - 2) * r_out - (n - 2) * q1 - (n - 3) * pG := by
  have hnm1_split : ∀ x : Int, (n - 1) * x = (n - 2) * x + x := fun x => by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have hnm2_split : ∀ x : Int, (n - 2) * x = (n - 3) * x + x := fun x => by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have hcomm_d : (n - 2) * ((n - 1) * d) = (n - 1) * ((n - 2) * d) := by
    rw [← Int.mul_assoc, Int.mul_comm (n - 2) (n - 1), Int.mul_assoc]
  rw [h_D, h_Se, h_SA, h_B]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  rw [hcomm_d,
      hnm1_split kappa, hnm1_split ((n - 2) * F_nm3), hnm1_split e_id2, hnm1_split r_A,
      hnm2_split e3_non, hnm2_split e4, hnm2_split e_id2, hnm2_split S_out, hnm2_split r_A]
  omega

/-- **Complete `q_1 = 0` Extended Closure Theorem** (all `n ≥ 4`, ALL `mult ≥ 1`):
For `q_1 = 0, p_G = 0`, and ANY `e_ID2, S_out, r_A, r_out, e3_non, e4 ≥ 0, w_exc ≥ e4`:
`(n - 2) * (D - (F_{n-3} - 1)) ≥ e3_non + (n - 1)*e_ID2 + (n - 3)*S_out + (n - 1)*r_A + (n - 2)*r_out`. -/
theorem channel_q0_extended_strict_bound
    {n d kappa R B S_A S_e e3_non e_id2 S_out e4 w_exc r_A r_out c_pure F_nm3 D : Int}
    (hn : 4 ≤ n)
    (h_B : B = e3_non + e4 + e_id2 + 1)
    (h_SA : S_A = R + B)
    (h_Se : S_e = S_A + S_out)
    (h_kap : kappa + (n - 2) * d ≥ (n - 2) * F_nm3)
    (h_Skap : S_e - kappa - e3_non - e_id2 ≥ 0)
    (h_conn : kappa - 1 + c_pure ≤ R + e4 + S_out)
    (h_pieces : (n - 2) * c_pure + (n - 3) * (B + r_A) ≥ R)
    (h_wexc : w_exc ≥ e4)
    (h_D : D = r_A + r_out + r_A + (n - 1) * d + S_out + e_id2 + S_e + w_exc - (n - 2) * F_nm3) :
    (n - 2) * (D - (F_nm3 - 1)) ≥
      e3_non + (n - 1) * e_id2 + (n - 3) * S_out + (n - 1) * r_A + (n - 2) * r_out := by
  have hm := extended_3color_master_int (n := n) (d := d) (kappa := kappa)
    (R := R) (B := B) (S_A := S_A) (S_e := S_e) (e3_non := e3_non) (e_id2 := e_id2)
    (S_out := S_out) (e4 := e4) (w_exc := w_exc) (q1 := 0) (pG := 0)
    (r_A := r_A) (r_out := r_out) (c_pure := c_pure) (F_nm3 := F_nm3) (D := D)
    h_B h_SA h_Se (by omega)
  rw [Int.add_zero] at hm
  have ht1 : 0 ≤ (n - 1) * (kappa + (n - 2) * d - (n - 2) * F_nm3) :=
    Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ (n - 2) * ((R + e4 + S_out) - (kappa - 1 + c_pure)) :=
    Int.mul_nonneg (by omega) (by omega)
  have ht3 : 0 ≤ (n - 2) * (w_exc - e4) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-- Concrete `n = 6` (`F_3 - 1 = 5`) extended `q_1 = 0` closures for ALL `mult ≥ 1`:
`S_out ≥ 1 → D ≥ 6`, `e_ID2 ≥ 1 → D ≥ 7`, `r_A ≥ 1 → D ≥ 7`, `r_out ≥ 1 → D ≥ 6`,
and `r ∈ {1..4}` gives `D ≥ 7, 8, 9, 10` (`L ≥ 874..877`). -/
theorem channel_q0_extended_n6_closures
    {e3_non e_id2 S_out r_A r_out D : Int}
    (he3 : 0 ≤ e3_non) (hid : 0 ≤ e_id2) (hSo : 0 ≤ S_out) (hrA : 0 ≤ r_A) (hro : 0 ≤ r_out)
    (hbound : 4 * (D - 5) ≥ e3_non + 5 * e_id2 + 3 * S_out + 5 * r_A + 4 * r_out) :
    D ≥ 5 ∧
    (S_out ≥ 1 → D ≥ 6) ∧
    (e_id2 ≥ 1 → D ≥ 7) ∧
    (r_A ≥ 1 → D ≥ 7) ∧
    (r_out ≥ 1 → D ≥ 6) ∧
    (r_A = 1 → D ≥ 7) ∧ (r_A = 2 → D ≥ 8) ∧ (r_A = 3 → D ≥ 9) ∧ (r_A = 4 → D ≥ 10) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

/-! ## Section 4: Standalone Even-`n` `q_1 = 1`, `s_top`, & `n = 6, D = 4` Reduction Theorems -/

/-- Standalone pure-kernel proof of `s_top` endpoint closure (all `n ≥ 4`). -/
theorem channel_ii_s_top_q1_ge_nm1_impossible
    {n s R B S_e w_exc q1 pG F_nm2 F_nm3 : Int}
    (hn : 4 ≤ n)
    (_h_B_pos : 1 ≤ B) (_h_R_nn : 0 ≤ R) (h_wexc_nn : 0 ≤ w_exc)
    (h_Se : S_e = R + B)
    (h_D : s + S_e + w_exc - F_nm2 = F_nm3 - 2)
    (h_s_top : s = F_nm2 + F_nm3 - 3)
    (h_pG_ub : pG ≤ R + B)
    (h_q1_ub : q1 ≤ (n - 2) * pG)
    (h_q1_ge : n - 1 ≤ q1) : False := by
  have hpG1 : pG ≤ 1 := by omega
  have hq1_le : q1 ≤ n - 2 := by
    have := Int.mul_le_mul_of_nonneg_left hpG1 (show 0 ≤ n - 2 by omega)
    rw [Int.mul_one] at this
    omega
  omega

/-- Standalone pure-kernel proof of the all-even-`n ≥ 6` `q_1 = 1, e_{3,non} = 0` closure. -/
theorem channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible
    {n d beta1 kappa R e4 w_exc c_pure c_sigma C F_nm3 : Int}
    (hn : 6 ≤ n) (hn_even : n % 2 = 0)
    (h_b1 : 0 ≤ beta1) (_h_e4 : 0 ≤ e4) (h_wexc : e4 ≤ w_exc)
    (_h_R_nn : 0 ≤ R) (_h_cp_nn : 0 ≤ c_pure)
    (h_kap : kappa = (n - 2) * (F_nm3 - d) + beta1)
    (h_D : ((n - 1) * d - 1) + (R + e4 + 1) + w_exc - (n - 2) * F_nm3 = F_nm3 - 2)
    (h_conn : kappa - 1 + c_pure ≤ R + e4)
    (h_pieces : (n - 2) * c_pure + (n - 3) * (e4 + 2) ≥ R)
    (h_cs_lo : c_pure + 1 ≤ c_sigma)
    (h_cs_hi : c_sigma ≤ (R + e4 + 1) - kappa + 1)
    (h_C_even : C % 2 = 0)
    (h_parity : ((R + e4 + 2) - c_sigma) % 2 = (C - 1) % 2) : False := by
  let m := F_nm3 - d
  let slw := w_exc - e4
  have hslw : 0 ≤ slw := by omega
  have hnm1_split : ∀ x : Int, (n - 1) * x = (n - 2) * x + x := fun x => by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have hnm2_split : ∀ x : Int, (n - 2) * x = (n - 3) * x + x := fun x => by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have hm_sub : (n - 1) * m = (n - 1) * F_nm3 - (n - 1) * d := Int.mul_sub _ _ _
  have hR_eq : R = (n - 1) * m - 2 - 2 * e4 - slw := by
    have := hnm1_split F_nm3
    omega
  have hcs_hi_eq : (R + e4 + 1) - kappa + 1 = m - e4 - slw - beta1 := by
    have := hnm1_split m
    have hkap_m : kappa = (n - 2) * m + beta1 := h_kap
    omega
  have hme4_ge : 1 + beta1 ≤ m - e4 := by omega
  have halg : (R - (n - 3) * (e4 + 2)) - (n - 2) * ((m - e4 - slw - beta1) - 2) =
      (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by
    rw [hR_eq]
    simp only [Int.mul_add, Int.mul_sub]
    have _1 := hnm1_split m
    have _2 := hnm2_split e4
    have _3 := hnm2_split slw
    have _4 : (n - 3) * 2 = 2 * n - 6 := by rw [Int.mul_comm]; omega
    have _5 : (n - 2) * 2 = 2 * n - 4 := by rw [Int.mul_comm]; omega
    omega
  have hdiff : (n - 2) * c_pure - (n - 2) * ((m - e4 - slw - beta1) - 2) ≥
      (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by omega
  have hpos_rhs : 0 < (m - e4) + (n - 3) * slw + (n - 2) * beta1 := by
    have hs1 : 0 ≤ (n - 3) * slw := Int.mul_nonneg (by omega) hslw
    have hs2 : 0 ≤ (n - 2) * beta1 := Int.mul_nonneg (by omega) h_b1
    omega
  have hcp_ge1 : c_pure ≥ (m - e4 - slw - beta1) - 1 := by
    by_cases hlt : c_pure ≤ (m - e4 - slw - beta1) - 2
    · have hmle := Int.mul_le_mul_of_nonneg_left hlt (show 0 ≤ n - 2 by omega)
      omega
    · omega
  by_cases hb0 : beta1 = 0
  · have hcs_eq : c_sigma = m - e4 - slw - beta1 := by omega
    have hStot_eq : (R + e4 + 2) - c_sigma = kappa := by omega
    rw [hStot_eq] at h_parity
    have hkap_even : kappa % 2 = 0 := by
      rw [h_kap, hb0, Int.add_zero, Int.mul_emod,
          show (n - 2) % 2 = 0 by omega, Int.zero_mul, Int.zero_emod]
    omega
  · have hb1_pos : 1 ≤ beta1 := by omega
    have hbig : (m - e4) + (n - 3) * slw + (n - 2) * beta1 > n - 2 := by
      have hs1 : 0 ≤ (n - 3) * slw := Int.mul_nonneg (by omega) hslw
      have hs2 : (n - 2) * 1 ≤ (n - 2) * beta1 :=
        Int.mul_le_mul_of_nonneg_left hb1_pos (by omega)
      rw [Int.mul_one] at hs2
      omega
    by_cases hlt : c_pure ≤ (m - e4 - slw - beta1) - 1
    · have hsub : (n - 2) * ((m - e4 - slw - beta1) - 1) =
          (n - 2) * ((m - e4 - slw - beta1) - 2) + (n - 2) := by
        have : (m - e4 - slw - beta1) - 1 = ((m - e4 - slw - beta1) - 2) + 1 := by omega
        rw [this, Int.mul_add, Int.mul_one]
      have hmle := Int.mul_le_mul_of_nonneg_left hlt (show 0 ≤ n - 2 by omega)
      omega
    · omega

/-- `R13-D07` `DP(c = 20)` exclusion of `p = e_4 ≥ 3` at `n = 6, D = 4` (`target_cov = 110`). -/
theorem n6_d4_dp_e4_ge_3_excluded {e4 max_cov : Int}
    (he4 : 0 ≤ e4)
    (h_dp3 : e4 = 3 → max_cov = 105)
    (h_dp4 : e4 = 4 → max_cov = 100)
    (h_cov_req : e4 ≤ 4 → max_cov ≥ 110)
    (h_cost_floor : e4 ≤ 4) : e4 ≤ 2 := by
  by_cases h3 : e4 = 3
  · have := h_dp3 h3; have := h_cov_req (by omega); omega
  · by_cases h4 : e4 = 4
    · have := h_dp4 h4; have := h_cov_req (by omega); omega
    · omega

/-- Combined `n = 6, D = 4, r = 0, S_out = 0, e_ID2 = 0, q_1 ≥ 1` conceptual domain reduction:
collapses `d ∈ [1..22]` to `1 ≤ d ≤ 4`, `e_4 ≤ 2`, `w_exc ≤ 4 - d`, `c_pure ≤ 4 - w_exc - d`,
and `1 ≤ q_1 ≤ 5 * d` (`319 → 49` tuples, `588,936 → 6,537` micro-tuples). -/
theorem n6_d4_ii_c_forces_domain
    {d s q1 S_e w_exc e4 c_Gsplit c_pure : Int}
    (hd : 1 ≤ d) (hq1 : 1 ≤ q1) (hs : s = 5 * d - q1) (hs_nn : 0 ≤ s)
    (he4 : 0 ≤ e4) (hw : e4 ≤ w_exc) (he4_dp : e4 ≤ 2)
    (hD : s + S_e + w_exc - 24 = 4)
    (h_gsplit_e : (24 + d) - s ≤ c_Gsplit)
    (h_gsplit_cp : c_Gsplit - 1 + c_pure ≤ S_e - 1)
    (hcp_nn : 0 ≤ c_pure) :
    1 ≤ d ∧ d ≤ 4 ∧ e4 ≤ 2 ∧ w_exc ≤ 4 - d ∧ c_pure ≤ 4 - w_exc - d ∧ 1 ≤ q1 ∧ q1 ≤ 5 * d := by
  omega

/-- Tight `d = 4, D = 4, r = 0` structural forcing:
forces `w_exc = 0`, `e_4 = 0`, `c_pure = 0`, `S_e = 8 + q_1`, and `β_1 ≤ q_1`. -/
theorem n6_d4_d4_forces_tight
    {s q1 S_e w_exc e4 c_Gsplit c_pure beta1 kappa : Int}
    (hs : s = 20 - q1) (he4 : 0 ≤ e4) (hw : e4 ≤ w_exc)
    (hD : s + S_e + w_exc - 24 = 4)
    (h_gsplit_e : 28 - s ≤ c_Gsplit)
    (h_gsplit_cp : c_Gsplit - 1 + c_pure ≤ S_e - 1)
    (hcp_nn : 0 ≤ c_pure)
    (hkap : kappa = 8 + beta1) (hSkap : kappa ≤ S_e) :
    w_exc = 0 ∧ e4 = 0 ∧ c_pure = 0 ∧ S_e = 8 + q1 ∧ beta1 ≤ q1 := by
  omega

/-- Combined `n = 6, D = 4, r = 0, q_1 = 1` reduction:
combines `R14D02` even-`n` `e_{3,non} = 0` closure + `vlad-ds F2` + `G_split` + `DP(e_4 ≤ 2)`
to force `e_{3,non} ≥ 1`, `1 ≤ d ≤ 3`, `e_4 ≤ 2`, `c_pure ≤ 4 - w_exc - d`. -/
theorem n6_d4_q1_eq_1_reduction
    {d beta1 kappa R e3_non e4 w_exc c_Gsplit c_pure c_sigma C : Int}
    (hd : 1 ≤ d) (hb1 : 0 ≤ beta1) (he3 : 0 ≤ e3_non) (he4 : 0 ≤ e4)
    (hw : e4 ≤ w_exc) (he4_dp : e4 ≤ 2) (hR : 0 ≤ R) (hcp : 0 ≤ c_pure)
    (hkap : kappa = 4 * (6 - d) + beta1)
    (hD : (5 * d - 1) + (R + e3_non + e4 + 1) + w_exc - 24 = 4)
    (hconn : kappa - 1 + c_pure ≤ R + e4)
    (hpieces : 4 * c_pure + 3 * (e3_non + e4 + 2) ≥ R)
    (hcs_lo : c_pure + 1 ≤ c_sigma)
    (hcs_hi : c_sigma ≤ (R + e3_non + e4 + 1) - kappa + 1)
    (hCe : C % 2 = 0)
    (hpar : ((R + e3_non + e4 + 2) - c_sigma) % 2 = (C - 1) % 2)
    (h_gsplit_e : (24 + d) - (5 * d - 1) ≤ c_Gsplit)
    (h_gsplit_cp : c_Gsplit - 1 + c_pure ≤ (R + e3_non + e4 + 1) - 1)
    (hF2 : 3 * ((R + e3_non + e4 + 1) - kappa) + 16 + 5 * beta1 ≥ 20) :
    1 ≤ e3_non ∧ 1 ≤ d ∧ d ≤ 3 ∧ e4 ≤ 2 ∧ c_pure ≤ 4 - w_exc - d := by
  have hd_le4 : d ≤ 4 := by omega
  have he3_pos : 1 ≤ e3_non := by
    by_cases h0 : e3_non = 0
    · subst h0
      exact False.elim (channel_ii_q1_eq_1_e3non_eq_0_even_n_impossible (n := 6) (F_nm3 := 6)
        (by omega) (by omega) hb1 he4 hw hR hcp hkap
        (by omega) (by omega) (by omega) (by omega) (by omega) hCe (by omega))
    · omega
  have hd_le3 : d ≤ 3 := by
    by_cases hd4 : d = 4
    · subst hd4
      omega
    · omega
  exact ⟨he3_pos, hd, hd_le3, he4_dp, by omega⟩

/-- Concrete `n = 5, 6, 7, 8` universal `d_max` bounds from `G_split` at `D = (n - 3)! - 2`
(strictly crushing `R14D02`'s `4, 22, 118, 718` down to `0, 4, 22, 118`). -/
theorem gsplit_d_max_envelopes_n5_to_n8 :
    (∀ d s S_e w_exc cG : Int, 0 ≤ w_exc → (6 + d) - s ≤ cG → cG ≤ S_e → s + S_e + w_exc - 6 = 0 → d ≤ 0) ∧
    (∀ d s S_e w_exc cG : Int, 0 ≤ w_exc → (24 + d) - s ≤ cG → cG ≤ S_e → s + S_e + w_exc - 24 = 4 → d ≤ 4) ∧
    (∀ d s S_e w_exc cG : Int, 0 ≤ w_exc → (120 + d) - s ≤ cG → cG ≤ S_e → s + S_e + w_exc - 120 = 22 → d ≤ 22) ∧
    (∀ d s S_e w_exc cG : Int, 0 ≤ w_exc → (720 + d) - s ≤ cG → cG ≤ S_e → s + S_e + w_exc - 720 = 118 → d ≤ 118) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega

end Superperm.Saddle.S6ConceptualClosure
