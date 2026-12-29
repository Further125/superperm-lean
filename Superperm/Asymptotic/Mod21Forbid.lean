import Superperm.Asymptotic.ModelChainExtract
import Superperm.Asymptotic.Mod21Cycles

/-!
# Exact Parametric Forbidden Patterns for `n = 21q + 13` (ALL `q ≥ 1`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).
Proves all 4 parametric forbidden rules on `IsSymChain (21 * q + 13)` (`s = 21q + 12`,
`m = 7q + 4`, `b = 2m - 1`, `a = 2m - 2`, `k1 = 3q + 1`, `k2 = 3q + 2`,
`r0 = (9q + 5) * (12q + 7)`):
1. `forbid_pure_b_r0`: forbids `(b, a)^{r0} b` followed by `Q` (`3 < Q.length`).
2. `forbid_pure_bm1_r0`: forbids `(a, b)^{r0} a` followed by `Q` (`3 < Q.length`).
3. `forbid_w1_r4`: forbids `W1 = (b, a)^{k1} (a, b)^{k2}` followed by `Q` (`3 < Q.length`).
4. `forbid_w2_r4`: forbids `W2 = (b, a)^{k2} (a, b)^{k1}` followed by `Q` (`3 < Q.length`).
-/

namespace Superperm.Asymptotic.Mod21Forbid

open Superperm.Asymptotic.ModelChainMacro Superperm.Asymptotic.ModelChainExtract
open Superperm.Asymptotic.Mod21Collisions Superperm.Asymptotic.Mod21Cycles

/-- Run token `b = [0^{2m-2}, 1]` (`cellSeqPerm = fBPerm`). -/
def runB (m : ℕ) : List CellSpec := List.replicate (2 * m - 2) .z0 ++ [.z1]

/-- Run token `a = [0^{2m-3}, 1]` (`cellSeqPerm = fbm1`). -/
def runA (m : ℕ) : List CellSpec := List.replicate (2 * m - 3) .z0 ++ [.z1]

/-- Shifted pair `[1, 0^{2m-3}, 1, 0^{2m-2}]` (conjugate of `runA ++ runB` by `gh`). -/
def pairAB_r (m : ℕ) : List CellSpec :=
  [.z1] ++ List.replicate (2 * m - 3) .z0 ++ [.z1] ++ List.replicate (2 * m - 2) .z0

/-- Shifted pair `[1, 0^{2m-2}, 1, 0^{2m-3}]` (conjugate of `runB ++ runA` by `gh`). -/
def pairBA_r (m : ℕ) : List CellSpec :=
  [.z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++ List.replicate (2 * m - 3) .z0

theorem cellSeqPerm_runB {m x : ℕ} (hm : 4 ≤ m) :
    cellSeqPerm (3 * m) (runB m) x = fBPerm (3 * m) x := by
  unfold runB fBPerm
  simp only [cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm,
    show 2 * (3 * m / 3) - 2 = 2 * m - 2 by omega]

theorem cellSeqPerm_runA {m x : ℕ} (hm : 4 ≤ m) :
    cellSeqPerm (3 * m) (runA m) x = gPow (3 * m) (2 * m - 3) (ghPerm (3 * m) x) := by
  unfold runA
  simp only [cellSeqPerm_append, cellSeqPerm_rep_z0, cellSeqPerm, cellPerm]

theorem cellSeqPerm_BA {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    cellSeqPerm (3 * m) (runB m ++ runA m) x = mClosed (3 * m) x := by
  rw [cellSeqPerm_append, cellSeqPerm_runB hm, cellSeqPerm_runA hm]
  exact fB_fbm1_eq_mClosed hm hx

theorem cellSeqPerm_AB {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    cellSeqPerm (3 * m) (runA m ++ runB m) x = mpClosed (3 * m) x := by
  rw [cellSeqPerm_append, cellSeqPerm_runA hm, cellSeqPerm_runB hm]
  exact fbm1_fB_eq_mpClosed hm hx

theorem mClosed_le {s y : ℕ} (hs : 12 ≤ s) (hy : y ≤ s) : mClosed s y ≤ s := by
  unfold mClosed
  by_cases h0 : y = 0; · rw [ite_eq_left h0]; omega
  rw [ite_eq_right h0]
  by_cases h1 : y = 1; · rw [ite_eq_left h1]; omega
  rw [ite_eq_right h1]
  by_cases h2 : y = 2; · rw [ite_eq_left h2]; omega
  rw [ite_eq_right h2]
  by_cases h3 : y = 3; · rw [ite_eq_left h3]; omega
  rw [ite_eq_right h3]
  by_cases hsx : y = s; · rw [ite_eq_left hsx]; omega
  rw [ite_eq_right hsx]
  by_cases h6 : y = s - 6; · rw [ite_eq_left h6]; omega
  rw [ite_eq_right h6]
  by_cases h5 : y = s - 5; · rw [ite_eq_left h5]; omega
  rw [ite_eq_right h5]
  by_cases h4 : y = s - 4; · rw [ite_eq_left h4]; omega
  rw [ite_eq_right h4]
  exact (sh_pos_le (by omega) h0).2

theorem mpClosed_le {s y : ℕ} (hs : 12 ≤ s) (hy : y ≤ s) : mpClosed s y ≤ s := by
  unfold mpClosed
  by_cases h0 : y = 0; · rw [ite_eq_left h0]; omega
  rw [ite_eq_right h0]
  by_cases h1 : y = 1; · rw [ite_eq_left h1]; omega
  rw [ite_eq_right h1]
  by_cases h2 : y = 2; · rw [ite_eq_left h2]; omega
  rw [ite_eq_right h2]
  by_cases h3 : y = 3; · rw [ite_eq_left h3]; omega
  rw [ite_eq_right h3]
  by_cases hm2 : y = s - 2; · rw [ite_eq_left hm2]; omega
  rw [ite_eq_right hm2]
  by_cases hm1 : y = s - 1; · rw [ite_eq_left hm1]; omega
  rw [ite_eq_right hm1]
  by_cases h6 : y = s - 6; · rw [ite_eq_left h6]; omega
  rw [ite_eq_right h6]
  by_cases h5 : y = s - 5; · rw [ite_eq_left h5]; omega
  rw [ite_eq_right h5]
  by_cases h4 : y = s - 4; · rw [ite_eq_left h4]; omega
  rw [ite_eq_right h4]
  exact (sh_pos_le (by omega) h0).2

theorem cellSeqPerm_rep_BA {m k x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    cellSeqPerm (3 * m) (List.replicate k (runB m ++ runA m)).flatten x =
      iterPerm (mClosed (3 * m)) k x := by
  induction k with
  | zero => simp [cellSeqPerm, iterPerm]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, cellSeqPerm_append, ih, iterPerm]
    have hle : ∀ j, iterPerm (mClosed (3 * m)) j x ≤ 3 * m := by
      intro j; induction j with
      | zero => exact hx
      | succ j ihj => rw [iterPerm]; exact mClosed_le (by omega) ihj
    exact cellSeqPerm_BA hm (hle k)

theorem cellSeqPerm_rep_AB {m k x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    cellSeqPerm (3 * m) (List.replicate k (runA m ++ runB m)).flatten x =
      iterPerm (mpClosed (3 * m)) k x := by
  induction k with
  | zero => simp [cellSeqPerm, iterPerm]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, cellSeqPerm_append, ih, iterPerm]
    have hle : ∀ j, iterPerm (mpClosed (3 * m)) j x ≤ 3 * m := by
      intro j; induction j with
      | zero => exact hx
      | succ j ihj => rw [iterPerm]; exact mpClosed_le (by omega) ihj
    exact cellSeqPerm_AB hm (hle k)

private theorem rep_pair_conj (xs : List CellSpec) (k : ℕ) :
    (List.replicate k ([.z1] ++ xs)).flatten ++ [.z1] =
      [.z1] ++ (List.replicate k (xs ++ [.z1])).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih,
      List.replicate_succ, List.flatten_cons]
    simp [List.append_assoc]

private theorem cellSeqPerm_conj_id {s : ℕ} (hs : 9 ≤ s) (xs : List CellSpec)
    (k : ℕ) (hfix : ∀ y ≤ s, cellSeqPerm s (List.replicate k (xs ++ [.z1])).flatten y = y)
    {x : ℕ} (hx : x ≤ s) :
    cellSeqPerm s (List.replicate k ([.z1] ++ xs)).flatten x = x := by
  have hgh_inv : ∀ z ≤ s, ghPerm s (ghInv s z) = z := fun z hz => ghPerm_ghInv hs hz
  have hgi_le : ghInv s x ≤ s := by
    unfold ghInv; split_ifs <;> omega
  have h1 : cellSeqPerm s ((List.replicate k ([.z1] ++ xs)).flatten ++ [.z1]) (ghInv s x) =
      cellSeqPerm s ([.z1] ++ (List.replicate k (xs ++ [.z1])).flatten) (ghInv s x) := by
    rw [rep_pair_conj]
  simp only [cellSeqPerm_append, cellSeqPerm, cellPerm] at h1
  rw [hgh_inv x hx, hfix (ghInv s x) hgi_le, hgh_inv x hx] at h1
  exact h1

/-- Generic `forbid` from `cellSeqPerm s cs = id` on `{0..s}`. -/
private theorem forbid_of_cellSeqPerm_id {s : ℕ} (hs : 9 ≤ s) {cs : List CellSpec}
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

/-- **Forbidden Rule 1 (`forbid_pure_b_r0`)**: for ALL `q ≥ 1` (`s = 21q + 12`, `m = 7q + 4`,
`r0 = (9q+5)*(12q+7)`), `pairAB_r m` repeated `r0` times followed by `Q` (`3 < Q.length`) is forbidden. -/
theorem forbid_pure_b_r0 {q : ℕ} (hq : 1 ≤ q)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (21 * q + 13) (L ++ Q :: rest))
    (hmap : L.map (fun P => (21 * q + 12) - P.length) =
      (((List.replicate ((9 * q + 5) * (12 * q + 7)) (pairAB_r (7 * q + 4))).flatten).map
        (cellDef (21 * q + 12))).flatten)
    (hQbig : 3 < Q.length) : False := by
  let s := 21 * q + 12
  let m := 7 * q + 4
  let r0 := (9 * q + 5) * (12 * q + 7)
  have hs_eq : s = 3 * m := by omega
  have hcs_ne : (List.replicate r0 (pairAB_r m)).flatten ≠ [] := by
    have hr0 : 0 < r0 := Nat.mul_pos (by omega) (by omega)
    rw [show r0 = (r0 - 1) + 1 by omega, List.replicate_succ, List.flatten_cons]
    simp [pairAB_r]
  have hid : ∀ x ≤ s, cellSeqPerm s (List.replicate r0 (pairAB_r m)).flatten x = x := by
    intro x hx
    have hxs : pairAB_r m = [.z1] ++ (List.replicate (2 * m - 3) .z0 ++ [.z1] ++ List.replicate (2 * m - 2) .z0) := by
      unfold pairAB_r; simp [List.append_assoc]
    rw [hxs]
    apply cellSeqPerm_conj_id (by omega) _ r0 _ hx
    intro y hy
    have heq : List.replicate (2 * m - 3) CellSpec.z0 ++ [.z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] =
        runA m ++ runB m := by unfold runA runB; simp [List.append_assoc]
    rw [heq, hs_eq, cellSeqPerm_rep_AB (by omega) (by omega), ← hs_eq]
    exact mpClosed_pow_r0_eq_id hq hy
  exact forbid_of_cellSeqPerm_id (s := s) (by omega) hcs_ne hid hchain hmap hQbig

/-- **Forbidden Rule 2 (`forbid_pure_bm1_r0`)**: for ALL `q ≥ 1`, `pairBA_r m` repeated `r0` times
followed by `Q` (`3 < Q.length`) is forbidden. -/
theorem forbid_pure_bm1_r0 {q : ℕ} (hq : 1 ≤ q)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (21 * q + 13) (L ++ Q :: rest))
    (hmap : L.map (fun P => (21 * q + 12) - P.length) =
      (((List.replicate ((9 * q + 5) * (12 * q + 7)) (pairBA_r (7 * q + 4))).flatten).map
        (cellDef (21 * q + 12))).flatten)
    (hQbig : 3 < Q.length) : False := by
  let s := 21 * q + 12
  let m := 7 * q + 4
  let r0 := (9 * q + 5) * (12 * q + 7)
  have hs_eq : s = 3 * m := by omega
  have hcs_ne : (List.replicate r0 (pairBA_r m)).flatten ≠ [] := by
    have hr0 : 0 < r0 := Nat.mul_pos (by omega) (by omega)
    rw [show r0 = (r0 - 1) + 1 by omega, List.replicate_succ, List.flatten_cons]
    simp [pairBA_r]
  have hid : ∀ x ≤ s, cellSeqPerm s (List.replicate r0 (pairBA_r m)).flatten x = x := by
    intro x hx
    have hxs : pairBA_r m = [.z1] ++ (List.replicate (2 * m - 2) .z0 ++ [.z1] ++ List.replicate (2 * m - 3) .z0) := by
      unfold pairBA_r; simp [List.append_assoc]
    rw [hxs]
    apply cellSeqPerm_conj_id (by omega) _ r0 _ hx
    intro y hy
    have heq : List.replicate (2 * m - 2) CellSpec.z0 ++ [.z1] ++ List.replicate (2 * m - 3) .z0 ++ [.z1] =
        runB m ++ runA m := by unfold runB runA; simp [List.append_assoc]
    rw [heq, hs_eq, cellSeqPerm_rep_BA (by omega) (by omega), ← hs_eq]
    exact mClosed_pow_r0_eq_id hq hy
  exact forbid_of_cellSeqPerm_id (s := s) (by omega) hcs_ne hid hchain hmap hQbig

/-- Exact `W1` cell sequence (`(b, a)^{k1} (a, b)^{k2}` minus its trailing `[.z0, .z1]`). -/
def w1Pre (q : ℕ) : List CellSpec :=
  let m := 7 * q + 4
  let k1 := 3 * q + 1
  (List.replicate k1 (runB m ++ runA m)).flatten ++
    (List.replicate k1 (runA m ++ runB m)).flatten ++
    runA m ++ List.replicate (2 * m - 3) .z0

/-- Exact `W2` cell sequence (`(b, a)^{k2} (a, b)^{k1}` minus its trailing `[.z1]`). -/
def w2Pre (q : ℕ) : List CellSpec :=
  let m := 7 * q + 4
  let k1 := 3 * q + 1
  (List.replicate (k1 + 1) (runB m ++ runA m)).flatten ++
    (List.replicate (k1 - 1) (runA m ++ runB m)).flatten ++
    runA m ++ List.replicate (2 * m - 2) .z0

theorem w1Pre_append_z0_z1 (q : ℕ) :
    let m := 7 * q + 4
    let k1 := 3 * q + 1
    w1Pre q ++ [.z0, .z1] =
      (List.replicate k1 (runB m ++ runA m)).flatten ++
        (List.replicate (k1 + 1) (runA m ++ runB m)).flatten := by
  intro m k1
  unfold w1Pre
  have hrb : List.replicate (2 * m - 3) CellSpec.z0 ++ [.z0, .z1] = runB m := by
    unfold runB
    rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, List.replicate_succ']
    simp [List.append_assoc]
  rw [List.append_assoc, hrb, List.replicate_succ' (n := k1), List.flatten_append, List.flatten_singleton]
  simp only [m, k1, List.append_assoc]

theorem w2Pre_append_z1 (q : ℕ) :
    let m := 7 * q + 4
    let k1 := 3 * q + 1
    w2Pre q ++ [.z1] =
      (List.replicate (k1 + 1) (runB m ++ runA m)).flatten ++
        (List.replicate k1 (runA m ++ runB m)).flatten := by
  intro m k1
  unfold w2Pre
  have hrb : List.replicate (2 * m - 2) CellSpec.z0 ++ [.z1] = runB m := rfl
  rw [List.append_assoc, hrb, show k1 = (k1 - 1) + 1 by omega,
    List.replicate_succ' (n := k1 - 1), List.flatten_append, List.flatten_singleton]
  simp only [m, k1, List.append_assoc]
  rw [show 3 * q + 1 - 1 + 1 + 1 = 3 * q + 1 + 1 by omega]

theorem cellSeqPerm_w1Pre {q x : ℕ} (hq : 1 ≤ q) (hx : x ≤ 21 * q + 12) :
    cellSeqPerm (21 * q + 12) (w1Pre q) x = q1Target (21 * q + 12) x := by
  let s := 21 * q + 12
  let m := 7 * q + 4
  have hs_eq : s = 3 * m := by omega
  have hgi_le : gInv s x ≤ s := by unfold gInv; split_ifs <;> omega
  have hgg_le : ghInv s (gInv s x) ≤ s := by unfold ghInv; split_ifs <;> omega
  have h1 := w1Pre_append_z0_z1 q
  have h2 := congrArg (fun cs => cellSeqPerm s cs (ghInv s (gInv s x))) h1
  simp only [cellSeqPerm_append, cellSeqPerm, cellPerm] at h2
  rw [ghPerm_ghInv (by omega) hgi_le, gPerm_gInv (by omega) hx] at h2
  have hle_ab : ∀ j, iterPerm (mpClosed s) j (ghInv s (gInv s x)) ≤ s := by
    intro j; induction j with
    | zero => exact hgg_le
    | succ j ih => rw [iterPerm]; exact mpClosed_le (by omega) ih
  have hab : cellSeqPerm s (List.replicate (3 * q + 1 + 1) (runA m ++ runB m)).flatten (ghInv s (gInv s x)) =
      iterPerm (mpClosed s) (3 * q + 1 + 1) (ghInv s (gInv s x)) := by
    rw [hs_eq]; exact cellSeqPerm_rep_AB (by omega) (by rw [← hs_eq]; exact hgg_le)
  have hba : ∀ y ≤ s, cellSeqPerm s (List.replicate (3 * q + 1) (runB m ++ runA m)).flatten y =
      iterPerm (mClosed s) (3 * q + 1) y := by
    intro y hy; rw [hs_eq]; exact cellSeqPerm_rep_BA (by omega) (by rw [← hs_eq]; exact hy)
  rw [h2, hab, hba _ (hle_ab _)]
  exact q1_mod21_r4_eq_target hq hx

theorem cellSeqPerm_w2Pre {q x : ℕ} (hq : 1 ≤ q) (hx : x ≤ 21 * q + 12) :
    cellSeqPerm (21 * q + 12) (w2Pre q) x = q2Target (21 * q + 12) x := by
  let s := 21 * q + 12
  let m := 7 * q + 4
  have hs_eq : s = 3 * m := by omega
  have hgh_le : ghInv s x ≤ s := by unfold ghInv; split_ifs <;> omega
  have h1 := w2Pre_append_z1 q
  have h2 := congrArg (fun cs => cellSeqPerm s cs (ghInv s x)) h1
  simp only [cellSeqPerm_append, cellSeqPerm, cellPerm] at h2
  rw [ghPerm_ghInv (by omega) hx] at h2
  have hle_ab : ∀ j, iterPerm (mpClosed s) j (ghInv s x) ≤ s := by
    intro j; induction j with
    | zero => exact hgh_le
    | succ j ih => rw [iterPerm]; exact mpClosed_le (by omega) ih
  have hab : cellSeqPerm s (List.replicate (3 * q + 1) (runA m ++ runB m)).flatten (ghInv s x) =
      iterPerm (mpClosed s) (3 * q + 1) (ghInv s x) := by
    rw [hs_eq]; exact cellSeqPerm_rep_AB (by omega) (by rw [← hs_eq]; exact hgh_le)
  have hba : ∀ y ≤ s, cellSeqPerm s (List.replicate (3 * q + 1 + 1) (runB m ++ runA m)).flatten y =
      iterPerm (mClosed s) (3 * q + 1 + 1) y := by
    intro y hy; rw [hs_eq]; exact cellSeqPerm_rep_BA (by omega) (by rw [← hs_eq]; exact hy)
  rw [h2, hab, hba _ (hle_ab _)]
  exact q2_mod21_r4_eq_target hq hx

/-- **Forbidden Rule 3 (`forbid_w1_r4`)**: for ALL `q ≥ 1` (`n = 21q + 13`),
`w1Pre q` followed by a `0`-cell `P_end :: F_end` and `Q` (`3 < Q.length`) is forbidden! -/
theorem forbid_w1_r4 {q : ℕ} (hq : 1 ≤ q)
    {L : List (List (List ℕ))} {P_end : List (List ℕ)} {F_end : List (List (List ℕ))}
    {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (21 * q + 13) (L ++ (P_end :: F_end ++ Q :: rest)))
    (hmap : L.map (fun P => (21 * q + 12) - P.length) = ((w1Pre q).map (cellDef (21 * q + 12))).flatten)
    (hPend : P_end.length = (21 * q + 12) - 2)
    (hFlen : F_end.length = (21 * q + 12) - 3)
    (hFfull : ∀ G ∈ F_end, G.length = 21 * q + 12)
    (hQbig : 3 < Q.length) : False := by
  let s := 21 * q + 12
  have hs : 33 ≤ s := by omega
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    unfold w1Pre at hmap; dsimp only at hmap
    rw [show 3 * q + 1 = (3 * q) + 1 by omega, List.replicate_succ, List.flatten_cons] at hmap
    simp [runB, cellDef, zeroCellDef] at hmap
    omega
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let L' := L.map (List.map (List.map f))
  let Pe' := P_end.map (List.map f)
  let Fe' := F_end.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = ((w1Pre q).map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Pe' :: Fe' ++ Q' :: rest') := by
    simpa [L', Pe', Fe', Q', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = (t0Word s).map id := by
    intro hne
    have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩
    simp only [hLhd, List.head_map, hvf, List.map_id]
  have hL'ne : L' ≠ [] := by simpa [L'] using hLne
  obtain ⟨hPe'ne, hPe'h⟩ := cell_seq_extract (by omega : 9 ≤ s) (w1Pre q)
    (id_bij (s + 1)).1 (id_bij (s + 1)).2
    (by simpa [List.append_assoc] using hrel') hmap'
    (by simp [Pe', hPend]) hstart hL'ne
  -- Align `Pe'` (`Q1(t0)`) using `q1Inv` so `cell_extract_core` gives `Fe'[s-4].head = q1Target(ts3) = t0Word s`!
  let q1 := q1Target s
  let q1i := fun x =>
    if x = 0 then 0 else if x = 6 then 1 else if x = 5 then 2
    else if 7 ≤ x ∧ x ≤ s then x - 4
    else if x = 2 then s - 3 else if x = 3 then s - 2 else if x = 4 then s - 1
    else s
  have hq1_pt : ∀ v, q1Target s v =
      if v = 0 then 0 else if v = 1 then 6 else if v = 2 then 5
      else if 3 ≤ v ∧ v ≤ s - 4 then v + 4 else if v = s - 3 then 2
      else if v = s - 2 then 3 else if v = s - 1 then 4 else 1 := fun _ => rfl
  have hq1i_pt : ∀ v, q1i v =
      if v = 0 then 0 else if v = 6 then 1 else if v = 5 then 2
      else if 7 ≤ v ∧ v ≤ s then v - 4 else if v = 2 then s - 3
      else if v = 3 then s - 2 else if v = 4 then s - 1 else s := fun _ => rfl
  have hq1_inv : ∀ x ≤ s, q1i (q1 x) = x := by
    intro x hx; change q1i (q1Target s x) = x
    by_cases h0 : x = 0; · subst h0; rw [show q1Target s 0 = 0 by rw [hq1_pt 0]; simp, hq1i_pt 0]; simp
    by_cases h1 : x = 1; · subst h1; rw [show q1Target s 1 = 6 by rw [hq1_pt 1]; simp, hq1i_pt 6]; simp
    by_cases h2 : x = 2; · subst h2; rw [show q1Target s 2 = 5 by rw [hq1_pt 2]; simp, hq1i_pt 5]; simp
    by_cases hm : 3 ≤ x ∧ x ≤ s - 4
    · rw [show q1Target s x = x + 4 by rw [hq1_pt x, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left hm],
        hq1i_pt (x + 4), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨by omega, by omega⟩]; omega
    by_cases hm3 : x = s - 3; · subst hm3; rw [show q1Target s (s - 3) = 2 by rw [hq1_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1i_pt 2]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    by_cases hm2 : x = s - 2; · subst hm2; rw [show q1Target s (s - 2) = 3 by rw [hq1_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1i_pt 3]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    by_cases hm1 : x = s - 1; · subst hm1; rw [show q1Target s (s - 1) = 4 by rw [hq1_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1i_pt 4]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    have hss : x = s := (by omega); subst hss
    rw [show q1Target s s = 1 by rw [hq1_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1i_pt 1]
    repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
  have hq1_bij : ∀ y ≤ s, q1 (q1i y) = y := by
    intro y hy; change q1Target s (q1i y) = y
    by_cases h0 : y = 0; · subst h0; rw [show q1i 0 = 0 by rw [hq1i_pt 0]; simp, hq1_pt 0]; simp
    by_cases h6 : y = 6; · subst h6; rw [show q1i 6 = 1 by rw [hq1i_pt 6]; simp, hq1_pt 1]; simp
    by_cases h5 : y = 5; · subst h5; rw [show q1i 5 = 2 by rw [hq1i_pt 5]; simp, hq1_pt 2]; simp
    by_cases hm : 7 ≤ y ∧ y ≤ s
    · rw [show q1i y = y - 4 by rw [hq1i_pt y, ite_eq_right h0, ite_eq_right h6, ite_eq_right h5, ite_eq_left hm],
        hq1_pt (y - 4), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨by omega, by omega⟩]; omega
    by_cases h2 : y = 2; · subst h2; rw [show q1i 2 = s - 3 by rw [hq1i_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1_pt (s - 3)]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    by_cases h3 : y = 3; · subst h3; rw [show q1i 3 = s - 2 by rw [hq1i_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1_pt (s - 2)]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    by_cases h4 : y = 4; · subst h4; rw [show q1i 4 = s - 1 by rw [hq1i_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1_pt (s - 1)]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    have h1 : y = 1 := (by omega); subst h1
    rw [show q1i 1 = s by rw [hq1i_pt]; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], hq1_pt s]
    repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
  have ht0_le : ∀ x ∈ t0Word s, x ≤ s := fun x hx => by
    have := ((t0Word_perm0 (by omega : 3 ≤ s)).2.2 x).mp hx; omega
  have hPe'_eq : Pe'.head hPe'ne = (t0Word s).map q1 := by
    rw [hPe'h]
    refine List.map_congr_left fun x hx => ?_
    dsimp only [id_eq, q1, s]
    exact cellSeqPerm_w1Pre hq (ht0_le x hx)
  have hsub_end : IsSymChain (s + 1) (Pe' :: Fe' ++ Q' :: rest') :=
    hrel'.infix ⟨L', [], by simp [List.append_assoc]⟩
  have hq1_le : ∀ x ≤ s, q1 x ≤ s := by
    intro x hx; change q1Target s x ≤ s
    rw [hq1_pt]; split_ifs <;> omega
  have hq1i_le : ∀ y ≤ s, q1i y ≤ s := by
    intro y hy; rw [hq1i_pt]; split_ifs <;> omega
  have hsub_al := hsub_end.map_bij (f := q1i) (g := q1)
    (fun y hy => ⟨by have := hq1i_le y (by omega); omega, hq1_bij y (by omega)⟩)
    (fun x hx => ⟨by have := hq1_le x (by omega); omega, hq1_inv x (by omega)⟩)
  have hPe_al_h : ∃ hne, (Pe'.map (List.map q1i)).head hne = t0Word s := by
    refine ⟨by simpa using hPe'ne, ?_⟩
    rw [List.head_map, hPe'_eq, List.map_map]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx =>
      hq1_inv x (by have := ((t0Word_perm0 (by omega)).2.2 x).mp hx; omega)
  have hcore := cell_extract_core (s := s) (r := s - 3) (by omega) (by omega) (le_refl _)
    (by simpa [List.map_append] using hsub_al) hPe_al_h
    (by simp [Pe', hPend, s]) (by simp [Fe', hFlen, s])
    (by
      intro G hG
      obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
      obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG0
      simp [hFfull G1 hG1, s])
    (by simp [Q']; omega)
  obtain ⟨hFmem_ne, hFmem_h⟩ := hcore.1 (s - 4) (by omega)
  have hF_orig_ne : Fe'[s - 4]'(by simp [Fe', hFlen]; omega) ≠ [] := by
    intro h; apply hFmem_ne; simp [h]
  have hF_orig_h : (Fe'[s - 4]'(by simp [Fe', hFlen]; omega)).head hF_orig_ne = t0Word s := by
    have hmap_h := congrArg (List.map q1) hFmem_h
    simp only [List.getElem_map, List.head_map, List.map_map] at hmap_h
    have hlhs : ((Fe'[s - 4]'(by simp [Fe', hFlen]; omega)).head hF_orig_ne).map (fun x => q1 (q1i x)) =
        (Fe'[s - 4]'(by simp [Fe', hFlen]; omega)).head hF_orig_ne := by
      conv_rhs => rw [← List.map_id ((Fe'[s - 4]'(by simp [Fe', hFlen]; omega)).head hF_orig_ne)]
      have hperm := hrel'.words _ (by
        have : Fe'[s - 4]'(by simp [Fe', hFlen]; omega) ∈ Fe' := List.getElem_mem _
        simp [this]) _ (List.head_mem hF_orig_ne)
      exact List.map_congr_left fun x hx =>
        hq1_bij x (by have := (hperm.2.2 x).mp hx; omega)
    rw [show rowStart s (s - 4 + 1) = (t1Pref s).rotate (s - 4) ++ [s, 0] by
      unfold rowStart; rw [ite_eq_right (by omega), show s - 4 + 1 - 1 = s - 4 by omega]] at hmap_h
    rw [q1Target_ts3_eq_t0 (by omega)] at hmap_h
    simpa [Function.comp_def, hlhs] using hmap_h
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v)
      (L'.flatten ++ (Pe' :: Fe' ++ Q' :: rest').flatten) by
    rw [← List.flatten_append]; simpa [List.append_assoc] using hrel'.classes)
  obtain ⟨hP0'ne, hP0'h⟩ := hstart hL'ne
  have hP0mem : t0Word s ∈ L'.flatten := by
    rw [← show (L'.head hL'ne).head hP0'ne = t0Word s by simpa using hP0'h]
    exact List.mem_flatten.mpr ⟨L'.head hL'ne, List.head_mem hL'ne, List.head_mem hP0'ne⟩
  have hFmem : t0Word s ∈ (Pe' :: Fe' ++ Q' :: rest').flatten := by
    rw [← hF_orig_h]
    exact List.mem_flatten.mpr ⟨Fe'[s - 4]'(by simp [Fe', hFlen]; omega),
      by simp [List.getElem_mem], List.head_mem hF_orig_ne⟩
  exact hpw.2.2 _ hP0mem _ hFmem (List.IsRotated.refl _)

/-- **Forbidden Rule 4 (`forbid_w2_r4`)**: for ALL `q ≥ 1` (`n = 21q + 13`),
`w2Pre q` followed by `Q` (`3 < Q.length`) is forbidden! -/
theorem forbid_w2_r4 {q : ℕ} (hq : 1 ≤ q)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (21 * q + 13) (L ++ Q :: rest))
    (hmap : L.map (fun P => (21 * q + 12) - P.length) = ((w2Pre q).map (cellDef (21 * q + 12))).flatten)
    (hQbig : 3 < Q.length) : False := by
  let s := 21 * q + 12
  let m := 7 * q + 4
  have hs : 33 ≤ s := by omega
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    unfold w2Pre at hmap; dsimp only at hmap
    rw [show 3 * q + 1 + 1 = (3 * q + 1) + 1 by omega, List.replicate_succ, List.flatten_cons] at hmap
    simp [runB, cellDef, zeroCellDef] at hmap
    omega
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = ((w2Pre q).map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Q' :: rest') := by simpa [L', Q', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = (t0Word s).map id := by
    intro hne
    have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩
    simp only [hLhd, List.head_map, hvf, List.map_id]
  have hL'ne : L' ≠ [] := by simpa [L'] using hLne
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract (by omega : 9 ≤ s) (w2Pre q)
    (id_bij (s + 1)).1 (id_bij (s + 1)).2 hrel' hmap' (by simpa [Q'] using hQbig) hstart hL'ne
  have ht0_le : ∀ x ∈ t0Word s, x ≤ s := fun x hx => by
    have := ((t0Word_perm0 (by omega : 3 ≤ s)).2.2 x).mp hx; omega
  have hQeq : Q'.head hQ'ne = (t1Pref s ++ [s]).rotate 2 ++ [0] := by
    rw [hQ'h]
    have h1 : (t0Word s).map (fun x => id (cellSeqPerm s (w2Pre q) x)) = (t0Word s).map (q2Target s) := by
      refine List.map_congr_left fun x hx => ?_
      dsimp only [id_eq, s]
      exact cellSeqPerm_w2Pre hq (ht0_le x hx)
    rw [h1, q2Target_t0_eq_rot_t1 (by omega)]
  -- Peel the first `0`-cell `P0' :: F'` of `L'` and extract `F'[0][2] = (t1Pref s ++ [s]).rotate 2 ++ [0]`!
  have hL'sz : ∀ P ∈ L', P.length ≤ s := fun P hP => hrel'.size_le P (by simp [hP])
  have hw2_hd2 : ∃ cs_tail2, w2Pre q = .z0 :: .z0 :: cs_tail2 := by
    have hdef : w2Pre q =
        (List.replicate ((3 * q + 1) + 1) (runB m ++ runA m)).flatten ++
          (List.replicate ((3 * q + 1) - 1) (runA m ++ runB m)).flatten ++
          runA m ++ List.replicate (2 * m - 2) .z0 := rfl
    rw [hdef, List.replicate_succ, List.flatten_cons]
    unfold runB
    rw [show 2 * m - 2 = (2 * m - 4) + 2 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨cs_tail2, hcs_hd2⟩ := hw2_hd2
  rw [hcs_hd2] at hmap'
  simp only [List.map_cons, List.flatten_cons, cellDef, zeroCellDef, List.cons_append] at hmap'
  obtain ⟨P0', F', Ltail', hL'eq, hP0'len, hF'len, hF'full, htail_map⟩ := cell_def_of_map_eq hL'sz hmap'
  have hP0'h : ∃ hp, P0'.head hp = t0Word s := by
    obtain ⟨hp, hh⟩ := hstart (by simp [hL'eq] : L' ≠ [])
    have hhd : L'.head (by simp [hL'eq] : L' ≠ []) = P0' := by simp [hL'eq]
    exact ⟨hhd ▸ hp, by simpa [hhd] using hh⟩
  cases Ltail' with
  | nil => simp at htail_map
  | cons Q1 Ltail2 =>
    have hQ1big : 3 < Q1.length := by
      simp only [List.map_cons, List.cons.injEq] at htail_map
      have hQ1sz : Q1.length ≤ s := hL'sz Q1 (by simp [hL'eq])
      omega
    have hcore := cell_extract_core (s := s) (r := s - 3) (by omega) (by omega) (le_refl _)
      (by simpa [hL'eq, List.append_assoc] using hrel') hP0'h hP0'len hF'len hF'full (by omega : s - 1 - (s - 3) < Q1.length)
    obtain ⟨hF0ne, hF0h⟩ := hcore.1 0 (by omega)
    have hF0len : (F'[0]'(by omega)).length = s := hF'full _ (List.getElem_mem _)
    have hF0door : List.IsChain (SuperpermLowerBounds.S.DoorEq (s + 1)) (F'[0]'(by omega)) := by
      have hsub : List.Sublist (F'[0]'(by omega)) (L' ++ Q' :: rest').flatten :=
        List.sublist_flatten_of_mem (by simp [hL'eq, List.getElem_mem])
      exact isChain_doorEq_of_sym (by omega) (hrel'.words _ (by simp [hL'eq, List.getElem_mem]))
        (hrel'.doors _ (by simp [hL'eq, List.getElem_mem])) (hrel'.classes.sublist hsub)
    have hBlen : (t1Pref s ++ [s]).length = s := by rw [List.length_append, t1Pref_length (by omega)]; simp; omega
    have hF0hd' : (F'[0]'(by omega)).head hF0ne = (t1Pref s ++ [s]) ++ [0] := by
      rw [hF0h]; unfold rowStart; simp [List.append_assoc]
    have hblk := getElem_of_door_chain (by omega : 2 ≤ s + 1) (F'[0]'(by omega))
      (t1Pref s ++ [s]) 0 hBlen (head?_of_head hF0ne hF0hd') hF0door 2 (by omega)
    have hFmem : (t1Pref s ++ [s]).rotate 2 ++ [0] ∈ L'.flatten := by
      rw [← hblk]
      exact List.mem_flatten.mpr ⟨F'[0]'(by omega), by simp [hL'eq, List.getElem_mem], List.getElem_mem (by omega)⟩
    have hQmem : (t1Pref s ++ [s]).rotate 2 ++ [0] ∈ (Q' :: rest').flatten := by
      rw [← hQeq]
      exact List.mem_flatten.mpr ⟨Q', List.mem_cons_self, List.head_mem hQ'ne⟩
    have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v) (L'.flatten ++ (Q' :: rest').flatten) by
      rw [← List.flatten_append]; exact hrel'.classes)
    exact hpw.2.2 _ hFmem _ hQmem (List.IsRotated.refl _)

end Superperm.Asymptotic.Mod21Forbid
