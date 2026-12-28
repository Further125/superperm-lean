import Superperm.Common.SuperpermCore
import Superperm.Common.FourChanPerm
import Superperm.Common.FourChanGraph
import Superperm.Common.FourChanLB
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R12-D03: Houston Universal +1 Lower Bound (`D(n) ≥ 1` for all `n ≥ 5`) & Exact `S(5) = 153`

First-principles, zero-brute-force, zero-`native_decide`, zero-`sorry` Lean 4.35.0 proof that:
  1. `houston_universal_plus1`: `∀ n ≥ 5, ∀ w : List (Fin n), IsSuperperm n w →
     n! + (n - 1)! + (n - 2)! + n - 2 ≤ w.length` (`D(n) ≥ 1` unconditionally on all of `S_n`).
  2. `exact_lb_n5`: `∀ w : List (Fin 5), IsSuperperm 5 w → 153 ≤ w.length`.
  3. `exact_S5_eq_153`: combines `Superperm.Common.cert_n5_153` with `exact_lb_n5`.
  4. `exact_small_values_n1_to_n5`: exact minimal superpermutation lengths `1, 3, 9, 33, 153`.

Proof architecture (pure `f`/`T`-orbit + self-loop collapse + 6-case `w = 3` disjointness):
  - At `D(n) = 0`, equality holds in the 4chan bound:
      `(M - n!) + (starts.card - (n-1)!) + S3.card + 1 = (n - 2)!`
    and termwise `posAt (t+1) - posAt t = cost t ∈ {1, 2, 3}`.
  - Since `(n-2)! ≤ |C_used| ≤ 1 + S3.card + (starts.card - (n-1)!) + (M - n!) = (n-2)!`,
    we have `|C_used| = (n-2)!`. Since each `T`-orbit hits `≤ n-1` `1`-cycles and
    `(n-1)! = (n-1) * (n-2)!`, the `T`-orbits in `C_used` are PAIRWISE DISJOINT on `1`-cycles.
  - Every split edge (`E_split`) and every revisit edge (`E_rev`) links two orbits in `C_used`
    that share a `1`-cycle, so EVERY edge in `E_split ++ E_rev` is a self-loop!
  - Hence `(n-2)! = |C_used| ≤ |seeds| = 1 + S3.card`, forcing `M = n!`,
    `starts.card = (n-1)!` (`s = 0`), and `S3.card = (n-2)! - 1`.
  - Double gap-forcing (`all gaps ≤ L, sum = K * L ⟹ every gap = L`):
    * Every `w = 1` run has exact length `n` (starts at `q * n`, ends at `rotEndPerm`).
    * Every `w = 2` step must be `w2Perm` (since `rot2Perm` preserves `c1Rep`), i.e. `tStepPerm`.
    * Every `w = 2` block has exact length `n - 1` (starts at `b * (n - 1) * n`).
  - Between consecutive blocks `b` and `b + 1`, the step from `e = rotEndPerm (T^{n-2} s)` to
    `s'` is a `w = 3` overlap transition with pairwise disjoint `T`-orbits.
  - Among all 6 permutations of `(e 0, e 1, e 2)`, the 5 non-`SIG3` transitions have explicit
    closed-form `1`-cycle collisions for ALL `n ≥ 4`.
  - The unique surviving transition `SIG3` preserves slots `n - 2` and `n - 1` and cyclically
    rotates slots `0 .. n - 3`, so its `(n - 2)`-th iterate is the identity.
  - For all `n ≥ 5`, `n - 2 < (n - 2)!`, so block `n - 2` exists and repeats `s_0`, contradiction!
-/

namespace Superperm.SmallN

open Superperm.Common

/-! ## Section 1: Basic Window, Rotation, and `SIG3` Block Lemmas -/

private theorem windowAt_eq_permList_getElem' {n : ℕ} {w : List (Fin n)} {p : ℕ}
    {σ : Equiv.Perm (Fin n)} (hp : p + n ≤ w.length) (h : windowAt n w p = permList σ)
    (j : ℕ) (hj : j < n) :
    w[p + j]'(by omega) = σ ⟨j, hj⟩ := by
  have hjw : j < (windowAt n w p).length := by rw [windowAt_length hp]; exact hj
  have h1 : (windowAt n w p)[j]'hjw = w[p + j]'(by omega) := by
    simp [windowAt, List.getElem_take, List.getElem_drop]
  have h2 : (windowAt n w p)[j]'hjw = (permList σ)[j]'(by rw [permList_length]; exact hj) := by
    simp [h]
  exact h1.symm.trans (h2.trans (by simp [permList, List.getElem_ofFn]))

private theorem window_step3_spec {n : ℕ} (hn : 4 ≤ n) (w : List (Fin n))
    {p1 p2 : ℕ} (hp1 : p1 + n ≤ w.length) (hp2 : p2 + n ≤ w.length)
    (hd : p2 = p1 + 3)
    {σ1 σ2 : Equiv.Perm (Fin n)}
    (h1 : windowAt n w p1 = permList σ1) (h2 : windowAt n w p2 = permList σ2) :
    (∀ (j : Fin n) (hj : j.val < n - 3), σ2 j = σ1 ⟨j.val + 3, by omega⟩) ∧
    (∀ (j : Fin n), n - 3 ≤ j.val →
      σ2 j = σ1 ⟨0, by omega⟩ ∨ σ2 j = σ1 ⟨1, by omega⟩ ∨ σ2 j = σ1 ⟨2, by omega⟩) := by
  have hagree : ∀ (j : Fin n) (hj : j.val < n - 3), σ2 j = σ1 ⟨j.val + 3, by omega⟩ := by
    intro j hj
    have hL := windowAt_eq_permList_getElem' hp2 h2 j.val j.isLt
    have hR := windowAt_eq_permList_getElem' hp1 h1 (j.val + 3) (by omega)
    have hw : w[p2 + j.val]'(by have := j.isLt; omega) = w[p1 + (j.val + 3)]'(by omega) := by congr 1; omega
    exact hL.symm.trans (hw.trans hR)
  refine ⟨hagree, fun j hj => ?_⟩
  let k := σ1.symm (σ2 j)
  by_cases hk : k.val < 3
  · have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hcases with h0 | h1k | h2k
    · left; have : k = ⟨0, by omega⟩ := Fin.ext h0; have := congrArg σ1 this; simpa [k] using this
    · right; left; have : k = ⟨1, by omega⟩ := Fin.ext h1k; have := congrArg σ1 this; simpa [k] using this
    · right; right; have : k = ⟨2, by omega⟩ := Fin.ext h2k; have := congrArg σ1 this; simpa [k] using this
  · have hlt : k.val - 3 < n - 3 := by have := k.isLt; omega
    have hbad := hagree ⟨k.val - 3, by omega⟩ hlt
    have hk_eq : (⟨k.val - 3 + 3, by have := k.isLt; omega⟩ : Fin n) = k :=
      Fin.ext (show k.val - 3 + 3 = k.val by omega)
    rw [hk_eq] at hbad
    have hsame : σ2 ⟨k.val - 3, by omega⟩ = σ2 j := by simpa [k] using hbad
    have := congrArg Fin.val (σ2.injective hsame)
    simp at this; have := k.isLt; omega

private theorem rot1Perm_iter_apply_val {n : ℕ} (hn1 : 1 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n),
      (rot1Perm hn1)^[k] σ i = σ ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩
  | 0, σ, i => by simp [Nat.mod_eq_of_lt i.isLt]
  | k + 1, σ, i => by
    rw [Function.iterate_succ_apply, rot1Perm_iter_apply_val hn1 k _ i, rot1Perm_apply_val]
    apply congrArg σ; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show i.val + k + 1 = i.val + (k + 1) by omega]

private theorem rot1Perm_iter_n {n : ℕ} (hn1 : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (rot1Perm hn1)^[n] σ = σ := by
  ext i
  rw [rot1Perm_iter_apply_val hn1 n σ i]
  apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem rot1Perm_iter_pred_eq_rotEnd {n : ℕ} (hn1 : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (rot1Perm hn1)^[n - 1] σ = rotEndPerm hn1 σ := by
  ext i
  rw [rot1Perm_iter_apply_val hn1 (n - 1) σ i]
  change (σ ⟨(i.val + (n - 1)) % n, _⟩).val = (σ ((finRot n hn1).symm i)).val
  apply congrArg (fun z => (σ z).val); apply Fin.ext
  dsimp only
  rw [finRot_symm_apply_val]
  congr 1; omega

private theorem tStepPerm_iter_pred {n : ℕ} (hn2 : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (tStepPerm hn2)^[n - 1] σ = σ := by
  ext i
  by_cases hi : i.val < n - 1
  · rw [tStepPerm_iter_apply_lt hn2 (n - 1) σ i hi]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
    rw [hi_eq, tStepPerm_iter_apply_last]

private theorem c1Rep_rot1_iter {n : ℕ} (hn1 : 1 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)), c1Rep hn1 ((rot1Perm hn1)^[k] σ) = c1Rep hn1 σ
  | 0, _ => rfl
  | k + 1, σ => by rw [Function.iterate_succ_apply, c1Rep_rot1_iter hn1 k, c1Rep_rot1Perm]

private theorem mem_c1_of_tOrbRep_eq {n : ℕ} (hn2 : 2 ≤ n) {σ τ : Equiv.Perm (Fin n)}
    (h : tOrbRep hn2 σ = τ) :
    c1Rep (by omega) σ ∈
      (Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) => tOrbRep hn2 ρ = τ)).image
        (c1Rep (by omega)) :=
  Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- If every edge in `E` is a self-loop, then every reachable vertex is a seed. -/
private theorem self_loop_reachable_le {α : Type*} [DecidableEq α]
    (V : Finset α) (seeds : List α) (E : List (α × α))
    (hloop : ∀ e ∈ E, e.1 = e.2)
    (hreach : ∀ v ∈ V, ∃ s ∈ seeds,
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) s v) :
    V.card ≤ seeds.length := by
  have hsub : V ⊆ seeds.toFinset := by
    intro v hv
    rcases hreach v hv with ⟨s, hs, hp⟩
    have heq : ∀ x, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) s x → s = x := by
      intro x hpx
      induction hpx with
      | refl => rfl
      | @tail b c _ hbc ih =>
        have hbc_eq : b = c := by
          rcases hbc with h1 | h2
          · exact hloop (b, c) h1
          · exact (hloop (c, b) h2).symm
        exact ih.trans hbc_eq
    rw [← heq v hp]; exact List.mem_toFinset.mpr hs
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le seeds)

/-- The cyclic block shift induced by the unique disjoint `SIG3` transition:
shifts `0 .. n - 3` left by 1 modulo `n - 2` and fixes `n - 2` and `n - 1`. -/
private def sig3BlockPerm {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let idxShift : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i.val < n - 2 then
          ⟨(i.val + 1) % (n - 2), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
        else i
      invFun := fun i =>
        if hi : i.val < n - 2 then
          ⟨(i.val + (n - 2) - 1) % (n - 2), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
        else i
      left_inv := fun i => by
        ext; by_cases hi : i.val < n - 2
        · simp only [hi, dite_true, Nat.mod_lt (i.val + 1) (by omega : 0 < n - 2)]
          rw [show (i.val + 1) % (n - 2) + (n - 2) - 1 = (i.val + 1) % (n - 2) + (n - 3) by omega,
              Nat.mod_add_mod, show i.val + 1 + (n - 3) = i.val + (n - 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · simp only [hi, dite_false]
      right_inv := fun i => by
        ext; by_cases hi : i.val < n - 2
        · simp only [hi, dite_true, Nat.mod_lt (i.val + (n - 2) - 1) (by omega : 0 < n - 2)]
          rw [Nat.mod_add_mod, show i.val + (n - 2) - 1 + 1 = i.val + (n - 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · simp only [hi, dite_false] }
  idxShift.trans σ

private theorem sig3BlockPerm_apply_lt {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val < n - 2) :
    sig3BlockPerm hn σ i =
      σ ⟨(i.val + 1) % (n - 2), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
  simp [sig3BlockPerm, hi]

private theorem sig3BlockPerm_apply_ge {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : n - 2 ≤ i.val) :
    sig3BlockPerm hn σ i = σ i := by
  have hnot : ¬i.val < n - 2 := by omega
  simp [sig3BlockPerm, hnot]

private theorem sig3BlockPerm_iter_apply_lt {n : ℕ} (hn : 4 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), i.val < n - 2 →
      (sig3BlockPerm hn)^[k] σ i =
        σ ⟨(i.val + k) % (n - 2), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
  | 0, σ, i, hi => by simp [Nat.mod_eq_of_lt hi]
  | k + 1, σ, i, hi => by
    rw [Function.iterate_succ_apply, sig3BlockPerm_iter_apply_lt hn k _ i hi,
        sig3BlockPerm_apply_lt hn _ _ (Nat.mod_lt _ (by omega))]
    apply congrArg σ; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show i.val + k + 1 = i.val + (k + 1) by omega]

private theorem sig3BlockPerm_iter_apply_ge {n : ℕ} (hn : 4 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), n - 2 ≤ i.val →
      (sig3BlockPerm hn)^[k] σ i = σ i
  | 0, _, _, _ => rfl
  | k + 1, σ, i, hi => by
    rw [Function.iterate_succ_apply, sig3BlockPerm_iter_apply_ge hn k _ i hi,
        sig3BlockPerm_apply_ge hn _ i hi]

private theorem sig3BlockPerm_pow_nm2 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (sig3BlockPerm hn)^[n - 2] σ = σ := by
  ext i
  by_cases hi : i.val < n - 2
  · rw [sig3BlockPerm_iter_apply_lt hn (n - 2) σ i hi]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [sig3BlockPerm_iter_apply_ge hn (n - 2) σ i (by omega)]

/-! ## Section 2: The 6-Case `w = 3` Disjointness Lemma (All `n ≥ 4`) -/

private theorem rotEnd_tStep_nm2_apply {n : ℕ} (hn : 4 ≤ n) (s : Equiv.Perm (Fin n)) :
    let e := rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s)
    e ⟨0, by omega⟩ = s ⟨n - 1, by omega⟩ ∧
    e ⟨1, by omega⟩ = s ⟨n - 2, by omega⟩ ∧
    e ⟨2, by omega⟩ = s ⟨0, by omega⟩ ∧
    ∀ (j : Fin n) (hj : j.val < n - 3), e ⟨j.val + 3, by omega⟩ = s ⟨j.val + 1, by omega⟩ := by
  have hT_lt : ∀ (i : Fin n), i.val < n - 1 →
      (tStepPerm (by omega : 2 ≤ n))^[n - 2] s i =
        s ⟨(i.val + (n - 2)) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ :=
    fun i hi => tStepPerm_iter_apply_lt (by omega) (n - 2) s i hi
  have h0 : rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨0, by omega⟩ =
      s ⟨n - 1, by omega⟩ := by
    change ((tStepPerm (by omega : 2 ≤ n))^[n - 2] s) ((finRot n (by omega)).symm ⟨0, by omega⟩) = _
    have hf : (finRot n (by omega)).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
      ext; simp [finRot_symm_apply_val, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    rw [hf, tStepPerm_iter_apply_last]
  have h1 : rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨1, by omega⟩ =
      s ⟨n - 2, by omega⟩ := by
    change ((tStepPerm (by omega : 2 ≤ n))^[n - 2] s) ((finRot n (by omega)).symm ⟨1, by omega⟩) = _
    have hf : (finRot n (by omega)).symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [finRot_symm_apply_val]
    rw [hf, hT_lt ⟨0, by omega⟩ (by dsimp only; omega)]
    congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
  have h2 : rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨2, by omega⟩ =
      s ⟨0, by omega⟩ := by
    change ((tStepPerm (by omega : 2 ≤ n))^[n - 2] s) ((finRot n (by omega)).symm ⟨2, by omega⟩) = _
    have hf : (finRot n (by omega)).symm ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp [finRot_symm_apply_val, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [hf, hT_lt ⟨1, by omega⟩ (by dsimp only; omega)]
    congr 1; ext; dsimp only
    rw [show 1 + (n - 2) = n - 1 by omega, Nat.mod_self]
  refine ⟨h0, h1, h2, fun j hj => ?_⟩
  change ((tStepPerm (by omega : 2 ≤ n))^[n - 2] s) ((finRot n (by omega)).symm ⟨j.val + 3, by omega⟩) = _
  have hf : (finRot n (by omega)).symm ⟨j.val + 3, by omega⟩ = ⟨j.val + 2, by omega⟩ := by
    ext; simp [finRot_symm_apply_val, Nat.mod_eq_of_lt (by omega : j.val + 2 < n)]
  rw [hf, hT_lt ⟨j.val + 2, by omega⟩ (by dsimp only; omega)]
  congr 1; ext; dsimp only
  rw [show j.val + 2 + (n - 2) = (j.val + 1) + (n - 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.val + 1 < n - 1)]

private theorem w3_disjoint_forces_sig3Block {n : ℕ} (hn : 4 ≤ n)
    {s s' : Equiv.Perm (Fin n)}
    (hagree : ∀ (j : Fin n) (hj : j.val < n - 3),
      s' j = rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨j.val + 3, by omega⟩)
    (hlast : ∀ (j : Fin n), n - 3 ≤ j.val →
      s' j = rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨0, by omega⟩ ∨
      s' j = rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨1, by omega⟩ ∨
      s' j = rotEndPerm (by omega) ((tStepPerm (by omega))^[n - 2] s) ⟨2, by omega⟩)
    (hdisj : ∀ (k0 k1 : ℕ), k0 < n - 1 → k1 < n - 1 →
      c1Rep (by omega) ((tStepPerm (by omega))^[k0] s) ≠
      c1Rep (by omega) ((tStepPerm (by omega))^[k1] s')) :
    s' = sig3BlockPerm hn s := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  rcases rotEnd_tStep_nm2_apply hn s with ⟨he0, he1, he2, he_gt⟩
  have hprefix : ∀ (j : Fin n) (hj : j.val < n - 3), s' j = s ⟨j.val + 1, by omega⟩ :=
    fun j hj => (hagree j hj).trans (he_gt j hj)
  have hmem : ∀ (j : Fin n), n - 3 ≤ j.val →
      s' j = s ⟨n - 1, by omega⟩ ∨ s' j = s ⟨n - 2, by omega⟩ ∨ s' j = s ⟨0, by omega⟩ := by
    intro j hj
    rcases hlast j hj with h | h | h
    · left; exact h.trans he0
    · right; left; exact h.trans he1
    · right; right; exact h.trans he2
  let i3 : Fin n := ⟨n - 3, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  let i1 : Fin n := ⟨n - 1, by omega⟩
  have hne32 : s' i3 ≠ s' i2 := fun h => by
    have := congrArg Fin.val (s'.injective h); simp [i3, i2] at this; omega
  have hne31 : s' i3 ≠ s' i1 := fun h => by
    have := congrArg Fin.val (s'.injective h); simp [i3, i1] at this; omega
  have hne21 : s' i2 ≠ s' i1 := fun h => by
    have := congrArg Fin.val (s'.injective h); simp [i2, i1] at this; omega
  have hsplit_idx : ∀ (j : Fin n), j.val < n - 3 ∨ j = i3 ∨ j = i2 ∨ j = i1 := by
    intro j; have := j.isLt
    by_cases h1 : j.val < n - 3
    · exact Or.inl h1
    · by_cases h2 : j.val = n - 3
      · exact Or.inr (Or.inl (Fin.ext h2))
      · by_cases h3 : j.val = n - 2
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [i1]; omega))))
  have hm3 := hmem i3 (le_refl _)
  have hm2 := hmem i2 (by simp [i2]; omega)
  have hm1 := hmem i1 (by simp [i1]; omega)
  rcases hm3 with h3a | h3b | h30 <;> rcases hm2 with h2a | h2b | h20 <;> rcases hm1 with h1a | h1b | h10
  all_goals try exact absurd (h3a.trans h2a.symm) hne32
  all_goals try exact absurd (h3a.trans h1a.symm) hne31
  all_goals try exact absurd (h2a.trans h1a.symm) hne21
  all_goals try exact absurd (h3b.trans h2b.symm) hne32
  all_goals try exact absurd (h3b.trans h1b.symm) hne31
  all_goals try exact absurd (h2b.trans h1b.symm) hne21
  all_goals try exact absurd (h30.trans h20.symm) hne32
  all_goals try exact absurd (h30.trans h10.symm) hne31
  all_goals try exact absurd (h20.trans h10.symm) hne21
  · -- Case 1: (a, x_{n-2}, x_0) → s' = rot1^2 (T^{n-2} s)
    exfalso
    have heq : s' = (rot1Perm hn1)^[2] ((tStepPerm hn2)^[n - 2] s) := by
      ext j; rw [rot1Perm_iter_apply_val hn1 2]
      rcases hsplit_idx j with hj | rfl | rfl | rfl
      · rw [hprefix j hj, tStepPerm_iter_apply_lt hn2 (n - 2) s _ (by
          dsimp only; rw [Nat.mod_eq_of_lt (by omega : j.val + 2 < n)]; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : j.val + 2 < n),
            show j.val + 2 + (n - 2) = (j.val + 1) + (n - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val + 1 < n - 1)]
      · rw [h3a]; dsimp only [i3]
        have hm : (n - 3 + 2) % n = n - 1 := by
          rw [show n - 3 + 2 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        simp only [hm, tStepPerm_iter_apply_last]
      · rw [h2b]; dsimp only [i2]
        have hm : (n - 2 + 2) % n = 0 := by rw [show n - 2 + 2 = n by omega, Nat.mod_self]
        simp only [hm]
        rw [tStepPerm_iter_apply_lt hn2 (n - 2) s _ (by dsimp only; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        simp [Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
      · rw [h10]; dsimp only [i1]
        have hm : (n - 1 + 2) % n = 1 := by
          rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < n)]
        simp only [hm]
        rw [tStepPerm_iter_apply_lt hn2 (n - 2) s _ (by dsimp only; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [show 1 + (n - 2) = n - 1 by omega, Nat.mod_self]
    exact hdisj (n - 2) 0 (by omega) (by omega)
      (by simp only [Function.iterate_zero, id_eq, heq, c1Rep_rot1_iter])
  · -- Case 2: (a, x_0, x_{n-2}) → T^{n-2} s' = rot1 (T^{n-2} s)
    exfalso
    have heq : (tStepPerm hn2)^[n - 2] s' = rot1Perm hn1 ((tStepPerm hn2)^[n - 2] s) := by
      ext j; rw [rot1Perm_apply_val]
      by_cases hj : j.val < n - 1
      · rw [tStepPerm_iter_apply_lt hn2 (n - 2) s' j hj]
        by_cases hj0 : j.val = 0
        · have hf : (⟨(j.val + (n - 2)) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = i2 := by
            ext; dsimp only [i2]; rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
          rw [hf, h20]
          have hR : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := by
            ext; dsimp only; rw [hj0, Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [hR, tStepPerm_iter_apply_lt hn2 (n - 2) s _ (by dsimp only; omega)]
          apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
          rw [show 1 + (n - 2) = n - 1 by omega, Nat.mod_self]
        · by_cases hjm2 : j.val = n - 2
          · have hf : (⟨(j.val + (n - 2)) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = i3 := by
              ext; dsimp only [i3]
              rw [hjm2, show n - 2 + (n - 2) = (n - 3) + (n - 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 3 < n - 1)]
            rw [hf, h3a]
            have hR : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
              ext; dsimp only; rw [hjm2, show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            rw [hR, tStepPerm_iter_apply_last]
          · have hidx : (j.val + (n - 2)) % (n - 1) = j.val - 1 := by
              rw [show j.val + (n - 2) = (j.val - 1) + (n - 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < n - 1)]
            have hlt3 : (j.val + (n - 2)) % (n - 1) < n - 3 := by rw [hidx]; omega
            rw [hprefix _ hlt3]
            have hR : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := by
              ext; exact Nat.mod_eq_of_lt (by omega)
            rw [hR, tStepPerm_iter_apply_lt hn2 (n - 2) s _ (by dsimp only; omega)]
            apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
            rw [hidx, show j.val + 1 + (n - 2) = j.val + (n - 1) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            omega
      · have hj_eq : j = i1 := Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
        rw [hj_eq, tStepPerm_iter_apply_last, h1b]
        have hR : (⟨(i1.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
          ext; dsimp only [i1]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [hR, tStepPerm_iter_apply_lt hn2 (n - 2) s _ (by dsimp only; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
    exact hdisj (n - 2) (n - 2) (by omega) (by omega) (by rw [heq, c1Rep_rot1Perm])
  · -- Case 3: (x_{n-2}, a, x_0) → s' = rot1 s
    exfalso
    have heq : s' = rot1Perm hn1 s := by
      ext j; rw [rot1Perm_apply_val]
      rcases hsplit_idx j with hj | rfl | rfl | rfl
      · rw [hprefix j hj]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]
      · rw [h3b]; dsimp only [i3]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [show n - 3 + 1 = n - 2 by omega, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
      · rw [h2a]; dsimp only [i2]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      · rw [h10]; dsimp only [i1]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    exact hdisj 0 0 (by omega) (by omega)
      (by simp only [Function.iterate_zero, id_eq, heq, c1Rep_rot1Perm])
  · -- Case 4: (x_{n-2}, x_0, a) → s' = tStepPerm s
    exfalso
    have heq : s' = tStepPerm hn2 s := by
      ext j
      rcases hsplit_idx j with hj | rfl | rfl | rfl
      · rw [hprefix j hj, tStepPerm_apply_lt hn2 s j (by omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n - 1)]
      · rw [h3b, tStepPerm_apply_lt hn2 s i3 (by dsimp [i3]; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp [i3]
        rw [show n - 3 + 1 = n - 2 by omega, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
      · rw [h20, tStepPerm_apply_lt hn2 s i2 (by dsimp [i2]; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp [i2]
        rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
      · rw [h1a]; dsimp [i1]; rw [tStepPerm_apply_last]
    exact hdisj 1 0 (by omega) (by omega)
      (by simp only [Function.iterate_one, Function.iterate_zero, id_eq, heq])
  · -- Case 5: (x_0, a, x_{n-2}) → T^{n-3} s' = rot1^{n-2} (T s)
    exfalso
    have heq : (tStepPerm hn2)^[n - 3] s' = (rot1Perm hn1)^[n - 2] (tStepPerm hn2 s) := by
      ext j; rw [rot1Perm_iter_apply_val hn1 (n - 2)]
      by_cases hj : j.val < n - 1
      · rw [tStepPerm_iter_apply_lt hn2 (n - 3) s' j hj]
        by_cases hj0 : j.val = 0
        · have hf : (⟨(j.val + (n - 3)) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = i3 := by
            ext; dsimp [i3]; rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 3 < n - 1)]
          rw [hf, h30]
          have hR : (⟨(j.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
            ext; dsimp only; rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
          rw [hR, tStepPerm_apply_lt hn2 s _ (by dsimp only; omega)]
          apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
          rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
        · by_cases hj1 : j.val = 1
          · have hf : (⟨(j.val + (n - 3)) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = i2 := by
              ext; dsimp [i2]; rw [hj1, show 1 + (n - 3) = n - 2 by omega, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
            rw [hf, h2a]
            have hR : (⟨(j.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
              ext; dsimp only; rw [hj1, show 1 + (n - 2) = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            rw [hR, tStepPerm_apply_last]
          · have hidx : (j.val + (n - 3)) % (n - 1) = j.val - 2 := by
              rw [show j.val + (n - 3) = (j.val - 2) + (n - 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 2 < n - 1)]
            have hlt3 : (j.val + (n - 3)) % (n - 1) < n - 3 := by rw [hidx]; omega
            rw [hprefix _ hlt3]
            have hR : (⟨(j.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val - 2, by omega⟩ := by
              ext; dsimp only; rw [show j.val + (n - 2) = (j.val - 2) + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 2 < n)]
            rw [hR, tStepPerm_apply_lt hn2 s _ (by dsimp only; omega)]
            apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
            rw [hidx, show j.val - 2 + 1 = j.val - 1 by omega, Nat.mod_eq_of_lt (by omega : j.val - 1 < n - 1)]
      · have hj_eq : j = i1 := Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
        rw [hj_eq, tStepPerm_iter_apply_last, h1b]
        have hR : (⟨(i1.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 3, by omega⟩ := by
          ext; dsimp [i1]; rw [show n - 1 + (n - 2) = (n - 3) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 3 < n)]
        rw [hR, tStepPerm_apply_lt hn2 s _ (by dsimp only; omega)]
        apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
        rw [show n - 3 + 1 = n - 2 by omega, Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
    exact hdisj 1 (n - 3) (by omega) (by omega) (by simp only [Function.iterate_one, heq, c1Rep_rot1_iter])
  · -- Case 6: (x_0, x_{n-2}, a) → exact `sig3BlockPerm hn s`!
    ext j
    rcases hsplit_idx j with hj | rfl | rfl | rfl
    · rw [hprefix j hj, sig3BlockPerm_apply_lt hn s j (by omega)]
      apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n - 2)]
    · rw [h30, sig3BlockPerm_apply_lt hn s i3 (by dsimp [i3]; omega)]
      apply congrArg (fun z => (s z).val); apply Fin.ext; dsimp [i3]
      rw [show n - 3 + 1 = n - 2 by omega, Nat.mod_self]
    · rw [h2b, sig3BlockPerm_apply_ge hn s i2 (by dsimp [i2]; omega)]
    · rw [h1a, sig3BlockPerm_apply_ge hn s i1 (by dsimp [i1]; omega)]

/-! ## Section 3: Self-Loop Collapse at `D = 0` (`r = 0, s = 0, S_3 = (n-2)! - 1`) -/

private noncomputable def runStartAux' {M : ℕ} (starts : Finset (Fin M)) :
    ∀ (k : ℕ), k < M → Fin M
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk => by
    classical
    exact if (⟨k + 1, hk⟩ : Fin M) ∈ starts then ⟨k + 1, hk⟩ else runStartAux' starts k (by omega)

private theorem runStartAux'_mem {M : ℕ} (starts : Finset (Fin M)) (hM : 0 < M)
    (h0 : (⟨0, hM⟩ : Fin M) ∈ starts) :
    ∀ (k : ℕ) (hk : k < M), runStartAux' starts k hk ∈ starts
  | 0, _ => h0
  | k + 1, hk => by
    classical
    unfold runStartAux'
    by_cases h : (⟨k + 1, hk⟩ : Fin M) ∈ starts
    · simp only [h, ite_true]
    · simp only [h, ite_false]; exact runStartAux'_mem starts hM h0 k (by omega)

private theorem runStartAux'_self {M : ℕ} (starts : Finset (Fin M)) (u : Fin M) (hu : u ∈ starts) :
    runStartAux' starts u.val u.isLt = u := by
  classical
  rcases u with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k' => unfold runStartAux'; simp only [hu, ite_true]

private theorem runStartAux'_succ_not {M : ℕ} (starts : Finset (Fin M)) (k : ℕ) (hk : k + 1 < M)
    (h : (⟨k + 1, hk⟩ : Fin M) ∉ starts) :
    runStartAux' starts (k + 1) hk = runStartAux' starts k (by omega) := by
  classical
  conv_lhs => unfold runStartAux'
  simp only [h, ite_false]

private theorem fac_eq_pred_mul (n : ℕ) (hn : 1 ≤ n) :
    n.factorial = (n - 1).factorial * n := by
  cases n with
  | zero => omega
  | succ m => simp [Nat.factorial_succ, Nat.mul_comm]

private theorem pred_fac_eq_pred2_mul (n : ℕ) (hn : 2 ≤ n) :
    (n - 1).factorial = (n - 2).factorial * (n - 1) := by
  have := fac_eq_pred_mul (n - 1) (by omega)
  rwa [show n - 1 - 1 = n - 2 by omega] at this

private theorem nm2_lt_factorial : ∀ n, 5 ≤ n → n - 2 < (n - 2).factorial := by
  have haux : ∀ k, 3 ≤ k → k < k.factorial := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 3
      · have : m = 2 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        rw [Nat.factorial_succ]
        have hpos : 0 < m.factorial := Nat.factorial_pos m
        calc m + 1 < m.factorial + 1 := by omega
          _ ≤ m * m.factorial + m.factorial := by
              have : 1 ≤ m := by omega
              have := Nat.mul_le_mul_right m.factorial this
              omega
          _ = (m + 1) * m.factorial := by ring
  intro n hn; exact haux (n - 2) (by omega)

/-- Exact zero-defect structure: if `(M - n!) + (starts.card - (n-1)!) + S3.card + 1 = (n-2)!`,
then `M = n!`, `starts.card = (n-1)!` (`s = 0`), and `S3.card = (n-2)! - 1`. -/
private theorem d0_forces_r0_s0 {n M : ℕ} (hn3 : 3 ≤ n) (hM_pos : 0 < M)
    (permAt : Fin M → Equiv.Perm (Fin n)) (hsurj : Function.Surjective permAt)
    (hM_ge : n.factorial ≤ M)
    (starts : Finset (Fin M)) (h0_mem : (⟨0, hM_pos⟩ : Fin M) ∈ starts)
    (hstarts_mem_iff : ∀ (k : ℕ) (hk : k + 1 < M),
      (⟨k + 1, hk⟩ : Fin M) ∈ starts ↔
        permAt ⟨k + 1, hk⟩ ≠ rot1Perm (by omega) (permAt ⟨k, by omega⟩))
    (hstarts_cov : starts.image (fun u => c1Rep (by omega) (permAt u)) =
      Finset.univ.image (c1Rep (by omega)))
    (hstarts_ge : (n - 1).factorial ≤ starts.card)
    (hd0 : (M - n.factorial) + (starts.card - (n - 1).factorial) +
      (Finset.univ.filter (fun t : Fin (M - 1) =>
        permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
          rot1Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
        permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
          rot2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
        permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
          w2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))).card + 1 =
      (n - 2).factorial) :
    M = n.factorial ∧ starts.card = (n - 1).factorial ∧
    (Finset.univ.filter (fun t : Fin (M - 1) =>
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
        rot1Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
        rot2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
        w2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))).card =
      (n - 2).factorial - 1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let isW1 (t : Fin (M - 1)) : Prop :=
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
      rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
  let isW2 (t : Fin (M - 1)) : Prop :=
    ¬isW1 t ∧
    (permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∨
     permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))
  let S3 := Finset.univ.filter (fun t : Fin (M - 1) =>
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))
  let orbOf (u : Fin M) := tOrbRep hn2 (permAt u)
  let c1Of (u : Fin M) := c1Rep hn1 (permAt u)
  let all1C := Finset.univ.image (c1Rep hn1)
  let C_used := starts.image orbOf
  -- Step 1: Lower bound `C_used.card ≥ (n-2)!`
  have hsub_all : all1C ⊆ C_used.biUnion (fun C =>
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => tOrbRep hn2 σ = C)).image (c1Rep hn1)) := by
    intro O hO
    have hO' : O ∈ starts.image (fun u => c1Rep hn1 (permAt u)) := by rwa [hstarts_cov]
    rcases Finset.mem_image.mp hO' with ⟨u, hu, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨orbOf u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
      Finset.mem_image.mpr ⟨permAt u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  have hC_ge : (n - 2).factorial ≤ C_used.card := by
    have hall_le : (n - 1).factorial ≤ (n - 1) * C_used.card :=
      le_trans (le_trans ((card_c1Rep_image hn1).symm.le.trans (Finset.card_le_card hsub_all))
        Finset.card_biUnion_le)
        (le_trans (Finset.sum_le_sum (fun C _ => card_c1Rep_in_tOrb_le hn2 C))
          (by simp [Finset.sum_const, Nat.mul_comm]))
    rw [pred_fac_eq_pred2_mul n hn2, Nat.mul_comm (n - 2).factorial (n - 1)] at hall_le
    exact Nat.le_of_mul_le_mul_left hall_le (by omega)
  -- Step 2: Construct `E_split`, `E_rev`, and `seeds` with `C_used.card ≤ seeds.length + E.length`
  let baseRun (O : Equiv.Perm (Fin n)) (hO : O ∈ all1C) : Fin M :=
    Classical.choose (Finset.mem_image.mp (by rwa [hstarts_cov]))
  have hbase_mem : ∀ O hO, baseRun O hO ∈ starts :=
    fun O hO => (Classical.choose_spec (Finset.mem_image.mp (by rwa [hstarts_cov]))).1
  have hbase_c1 : ∀ O hO, c1Of (baseRun O hO) = O :=
    fun O hO => (Classical.choose_spec (Finset.mem_image.mp (by rwa [hstarts_cov]))).2
  let baseSet := all1C.attach.image (fun x => baseRun x.val x.property)
  have hbase_sub : baseSet ⊆ starts := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact hbase_mem x.val x.property
  have hbase_card : baseSet.card = (n - 1).factorial := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach]; exact card_c1Rep_image hn1
    · intro x y hxy; apply Subtype.ext
      have := congrArg c1Of hxy; rwa [hbase_c1 x.val x.property, hbase_c1 y.val y.property] at this
  let nonBase := starts \ baseSet
  have hnonBase_card : nonBase.card = starts.card - (n - 1).factorial := by
    have := Finset.card_sdiff_add_card_eq_card hbase_sub; rw [hbase_card] at this; exact Nat.eq_sub_of_add_eq this
  let E_split : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    nonBase.toList.map (fun u =>
      (orbOf (baseRun (c1Of u) (Finset.mem_image.mpr ⟨permAt u, Finset.mem_univ _, rfl⟩)), orbOf u))
  have hE_split_len : E_split.length = starts.card - (n - 1).factorial := by
    simp [E_split, Finset.length_toList, hnonBase_card]
  have hnonstart_prev : ∀ m : Fin M, m ∉ starts →
      0 < m.val ∧ permAt m = rot1Perm hn1 (permAt ⟨m.val - 1, by omega⟩) := by
    intro m hm
    have hm0 : 0 < m.val := by
      by_contra h0
      exact hm ((Fin.ext (show m.val = 0 by omega) : m = ⟨0, hM_pos⟩) ▸ h0_mem)
    refine ⟨hm0, ?_⟩
    by_contra hnot
    have hk : m.val - 1 + 1 < M := by have := m.isLt; omega
    have hmem := (hstarts_mem_iff (m.val - 1) hk).mpr (by
      have heq : (⟨m.val - 1 + 1, hk⟩ : Fin M) = m := Fin.ext (by dsimp only; omega)
      rwa [heq])
    exact hm ((Fin.ext (by dsimp only; omega) : (⟨m.val - 1 + 1, hk⟩ : Fin M) = m) ▸ hmem)
  -- `C2Set` and its injection into `dupSet` (card = M - n!)
  let isCaseC2 (t : Fin (M - 1)) : Prop :=
    isW2 t ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
      w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    ∀ u ∈ starts, permAt u ≠
      rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
  let C2Set := Finset.univ.filter isCaseC2
  have hC2_le : C2Set.card ≤ M - n.factorial := by
    let isFirstIdx (i : Fin M) : Prop := ∀ j : Fin M, permAt j = permAt i → i.val ≤ j.val
    let firstSet := Finset.univ.filter isFirstIdx
    let dupSet := Finset.univ.filter (fun i : Fin M => ¬isFirstIdx i)
    have hdup_card : dupSet.card = M - n.factorial := by
      have hfirst_card : firstSet.card = n.factorial := by
        have hbij : firstSet.image permAt = Finset.univ := by
          ext σ; simp only [Finset.mem_image, firstSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro _; trivial
          · intro _
            have hex : ∃ k : ℕ, ∃ hk : k < M, permAt ⟨k, hk⟩ = σ := by
              rcases hsurj σ with ⟨j, hj⟩; exact ⟨j.val, j.isLt, hj⟩
            let m0 := Nat.find hex; have hm0 := Nat.find_spec hex
            exact ⟨⟨m0, hm0.1⟩, fun j hj => Nat.find_min' hex ⟨j.isLt, hj.trans hm0.2⟩, hm0.2⟩
        have hinj : Set.InjOn permAt firstSet := fun a ha b hb hab =>
          Fin.ext (le_antisymm ((Finset.mem_filter.mp ha).2 b hab.symm) ((Finset.mem_filter.mp hb).2 a hab))
        rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have hdisj : Disjoint firstSet dupSet :=
        Finset.disjoint_left.mpr (fun i h1 h2 =>
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      have hunion : firstSet ∪ dupSet = Finset.univ := by
        ext i; simp [firstSet, dupSet]; exact Classical.em _
      have hpart := (Finset.card_union_of_disjoint hdisj).symm
      rw [hunion, hfirst_card, Finset.card_univ, Fintype.card_fin] at hpart; omega
    let witness (t : Fin (M - 1)) (ht : t ∈ C2Set) : Fin M :=
      if isFirstIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ then
        let m := Classical.choose (hsurj (rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)))
        ⟨m.val - 1, by
          have hm_eq : permAt m = rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) :=
            Classical.choose_spec (hsurj (rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)))
          have hm_ns : m ∉ starts := fun hms => (Finset.mem_filter.mp ht).2.2.2 m hms hm_eq
          have := (hnonstart_prev m hm_ns).1; omega⟩
      else ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩
    have hw_spec : ∀ t (ht : t ∈ C2Set),
        witness t ht ∈ dupSet ∧
        permAt (witness t ht) = permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
      intro t ht
      by_cases hfst : isFirstIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩
      · let y := rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
        let m := Classical.choose (hsurj y)
        have hm_eq : permAt m = y := Classical.choose_spec (hsurj y)
        have hm_ns : m ∉ starts := fun hms => (Finset.mem_filter.mp ht).2.2.2 m hms hm_eq
        rcases hnonstart_prev m hm_ns with ⟨hm0, hm_rot⟩
        have hw_eq : witness t ht = ⟨m.val - 1, by omega⟩ := by dsimp only [witness]; rw [ite_eq_left hfst]
        have hprev_eq : permAt (witness t ht) = permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
          rw [hw_eq]
          have h1 : rotEndPerm hn1 (rot1Perm hn1 (permAt ⟨m.val - 1, by omega⟩)) = rotEndPerm hn1 y := by
            rw [← hm_rot, hm_eq]
          rw [rotEndPerm_rot1Perm] at h1; dsimp only [y] at h1; rwa [rotEndPerm_rot1Perm] at h1
        have hm_ne_t : m.val - 1 ≠ t.val := fun heq =>
          (Finset.mem_filter.mp ht).2.1.1 (by
            unfold isW1
            have hmeq : m = ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ := Fin.ext (by dsimp only; omega)
            rw [← hmeq, hm_eq])
        have hnotf : ¬isFirstIdx (witness t ht) := fun hf => by
          have h1 := hf ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ hprev_eq.symm
          have h2 := hfst (witness t ht) hprev_eq
          have hwv : (witness t ht).val = m.val - 1 := congrArg Fin.val hw_eq
          exact hm_ne_t (le_antisymm (hwv ▸ h1) (hwv ▸ h2))
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotf⟩, hprev_eq⟩
      · have hw_eq : witness t ht = ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
          dsimp only [witness]; rw [ite_eq_right hfst]
        rw [hw_eq]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩, rfl⟩
    let wfun : C2Set → dupSet := fun x => ⟨witness x.val x.property, (hw_spec x.val x.property).1⟩
    have hw_inj : Function.Injective wfun := by
      intro x y hxy; apply Subtype.ext
      have heq_w : witness x.val x.property = witness y.val y.property := congrArg Subtype.val hxy
      have hxlt : x.val.val < M := Nat.lt_of_lt_of_le x.val.isLt (Nat.sub_le _ _)
      have hylt : y.val.val < M := Nat.lt_of_lt_of_le y.val.isLt (Nat.sub_le _ _)
      by_cases hx : isFirstIdx ⟨x.val.val, hxlt⟩ <;> by_cases hy : isFirstIdx ⟨y.val.val, hylt⟩
      · have hp : permAt ⟨x.val.val, hxlt⟩ = permAt ⟨y.val.val, hylt⟩ := by
          rw [← (hw_spec x.val x.property).2, ← (hw_spec y.val y.property).2, heq_w]
        exact Fin.ext (le_antisymm (hx _ hp.symm) (hy _ hp))
      · let m := Classical.choose (hsurj (rot1Perm hn1 (permAt ⟨x.val.val, hxlt⟩)))
        have hm_eq := Classical.choose_spec (hsurj (rot1Perm hn1 (permAt ⟨x.val.val, hxlt⟩)))
        have hm_ns : m ∉ starts := fun hms => (Finset.mem_filter.mp x.property).2.2.2 m hms hm_eq
        rcases hnonstart_prev m hm_ns with ⟨_, hm_rot⟩
        have hy_val : y.val.val = m.val - 1 := by
          have := congrArg Fin.val heq_w; dsimp only [witness] at this
          rw [ite_eq_left hx, ite_eq_right hy] at this; exact this.symm
        exact absurd (by
          unfold isW1
          have h1 : (⟨y.val.val + 1, Nat.lt_sub_iff_add_lt.mp y.val.isLt⟩ : Fin M) = m := Fin.ext (by dsimp only; omega)
          have h2 : (⟨y.val.val, hylt⟩ : Fin M) = ⟨m.val - 1, by omega⟩ := Fin.ext hy_val
          rw [h1, h2]; exact hm_rot : isW1 y.val) (Finset.mem_filter.mp y.property).2.1.1
      · let m := Classical.choose (hsurj (rot1Perm hn1 (permAt ⟨y.val.val, hylt⟩)))
        have hm_eq := Classical.choose_spec (hsurj (rot1Perm hn1 (permAt ⟨y.val.val, hylt⟩)))
        have hm_ns : m ∉ starts := fun hms => (Finset.mem_filter.mp y.property).2.2.2 m hms hm_eq
        rcases hnonstart_prev m hm_ns with ⟨_, hm_rot⟩
        have hx_val : x.val.val = m.val - 1 := by
          have := congrArg Fin.val heq_w; dsimp only [witness] at this
          rw [ite_eq_right hx, ite_eq_left hy] at this; exact this
        exact absurd (by
          unfold isW1
          have h1 : (⟨x.val.val + 1, Nat.lt_sub_iff_add_lt.mp x.val.isLt⟩ : Fin M) = m := Fin.ext (by dsimp only; omega)
          have h2 : (⟨x.val.val, hxlt⟩ : Fin M) = ⟨m.val - 1, by omega⟩ := Fin.ext hx_val
          rw [h1, h2]; exact hm_rot : isW1 x.val) (Finset.mem_filter.mp x.property).2.1.1
      · have := congrArg Fin.val heq_w; dsimp only [witness] at this
        rw [ite_eq_right hx, ite_eq_right hy] at this; exact Fin.ext this
    have hc := Fintype.card_le_of_injective wfun hw_inj
    simp only [Fintype.card_coe, hdup_card] at hc; exact hc
  let E_rev : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    C2Set.toList.map (fun t =>
      (orbOf (runStartAux' starts t.val (Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))),
       orbOf ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩))
  have hE_rev_len : E_rev.length ≤ M - n.factorial := by
    simp [E_rev, Finset.length_toList]; exact hC2_le
  let E := E_split ++ E_rev
  let seeds : List (Equiv.Perm (Fin n)) :=
    orbOf ⟨0, hM_pos⟩ :: S3.toList.map (fun t => orbOf ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩)
  have hseeds_len : seeds.length = 1 + S3.card := by
    simp [seeds, Finset.length_toList, Nat.add_comm]
  have hrunStart_c1 : ∀ (k : ℕ) (hk : k < M), c1Of ⟨k, hk⟩ = c1Of (runStartAux' starts k hk) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      by_cases h : (⟨k + 1, hk⟩ : Fin M) ∈ starts
      · rw [runStartAux'_self starts ⟨k + 1, hk⟩ h]
      · rw [runStartAux'_succ_not starts k hk h]
        have h1 : permAt ⟨k + 1, hk⟩ = rot1Perm hn1 (permAt ⟨k, by omega⟩) := by
          by_contra hnot; exact h ((hstarts_mem_iff k hk).mpr hnot)
        change c1Rep hn1 (permAt ⟨k + 1, hk⟩) = _; rw [h1, c1Rep_rot1Perm]; exact ih (by omega)
  have hsame_c1 : ∀ u1 u2, u1 ∈ starts → u2 ∈ starts → c1Of u1 = c1Of u2 →
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (orbOf u1) (orbOf u2) := by
    have hstar : ∀ u ∈ starts, ∀ hO : c1Of u ∈ all1C,
        Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (orbOf (baseRun (c1Of u) hO)) (orbOf u) := by
      intro u hu hO
      by_cases hb : u ∈ baseSet
      · rcases Finset.mem_image.mp hb with ⟨x, _, rfl⟩
        have hx := hbase_c1 x.val x.property
        have hbeq : baseRun (c1Of (baseRun x.val x.property)) hO = baseRun x.val x.property := by simp only [hx]
        rw [hbeq]
      · have hm : (orbOf (baseRun (c1Of u) hO), orbOf u) ∈ E_split :=
          List.mem_map.mpr ⟨u, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hu, hb⟩), rfl⟩
        exact Relation.ReflTransGen.single (Or.inl (List.mem_append_left _ hm))
    intro u1 u2 hu1 hu2 hc
    have hO1 : c1Of u1 ∈ all1C := Finset.mem_image.mpr ⟨permAt u1, Finset.mem_univ _, rfl⟩
    have hO2 : c1Of u2 ∈ all1C := Finset.mem_image.mpr ⟨permAt u2, Finset.mem_univ _, rfl⟩
    have p1 := hstar u1 hu1 hO1; have p2 := hstar u2 hu2 hO2
    rw [show baseRun (c1Of u1) hO1 = baseRun (c1Of u2) hO2 by simp only [hc]] at p1
    have hsym : ∀ {a b}, Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) a b →
        Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) b a := by
      intro a b h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
    exact (hsym p1).trans p2
  have hreach : ∀ v ∈ C_used, ∃ s ∈ seeds,
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) s v := by
    have hind : ∀ (k : ℕ) (hk : k < M), ∃ s ∈ seeds,
        Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) s (orbOf (runStartAux' starts k hk)) := by
      intro k; induction k with
      | zero => intro _; exact ⟨orbOf ⟨0, hM_pos⟩, List.mem_cons_self, Relation.ReflTransGen.refl⟩
      | succ k ih =>
        intro hk
        by_cases h1 : isW1 ⟨k, by omega⟩
        · have hns : (⟨k + 1, hk⟩ : Fin M) ∉ starts := fun h => ((hstarts_mem_iff k hk).mp h) h1
          rw [runStartAux'_succ_not starts k hk hns]; exact ih (by omega)
        · have hst : (⟨k + 1, hk⟩ : Fin M) ∈ starts := (hstarts_mem_iff k hk).mpr h1
          rw [runStartAux'_self starts ⟨k + 1, hk⟩ hst]
          by_cases h2 : isW2 ⟨k, by omega⟩
          · rcases ih (by omega) with ⟨s, hs, hsp⟩
            refine ⟨s, hs, ?_⟩
            rcases h2.2 with hrot2 | hw2
            · have hc : c1Of (runStartAux' starts k (by omega)) = c1Of ⟨k + 1, hk⟩ := by
                rw [← hrunStart_c1 k (by omega)]; change c1Rep hn1 _ = c1Rep hn1 _; rw [hrot2, c1Rep_rot2Perm]
              exact hsp.trans (hsame_c1 _ _ (runStartAux'_mem starts hM_pos h0_mem k (by omega)) hst hc)
            · by_cases hc1 : ∃ u ∈ starts, permAt u = rot1Perm hn1 (permAt ⟨k, by omega⟩)
              · rcases hc1 with ⟨u, hu, hequ⟩
                have hc_prev : c1Of (runStartAux' starts k (by omega)) = c1Of u := by
                  rw [← hrunStart_c1 k (by omega)]; change c1Rep hn1 _ = c1Rep hn1 _; rw [hequ, c1Rep_rot1Perm]
                have horb_eq : orbOf u = orbOf ⟨k + 1, hk⟩ := by
                  change tOrbRep hn2 _ = tOrbRep hn2 _; rw [hequ, hw2, tOrbRep_w2Perm_eq_rot1]
                exact hsp.trans ((hsame_c1 _ _ (runStartAux'_mem starts hM_pos h0_mem k (by omega)) hu hc_prev).trans
                  (by rw [horb_eq]))
              · have hc2 : (⟨k, by omega⟩ : Fin (M - 1)) ∈ C2Set :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hw2, fun u hu heq => hc1 ⟨u, hu, heq⟩⟩
                have hedge : (orbOf (runStartAux' starts k (by omega)), orbOf ⟨k + 1, hk⟩) ∈ E :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hc2, rfl⟩)
                exact hsp.trans (Relation.ReflTransGen.single (Or.inl hedge))
          · have h3 : (⟨k, by omega⟩ : Fin (M - 1)) ∈ S3 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_, ?_⟩
              · intro hr; exact h2 ⟨h1, Or.inl hr⟩
              · intro hw; exact h2 ⟨h1, Or.inr hw⟩
            exact ⟨orbOf ⟨k + 1, hk⟩,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr h3, rfl⟩),
              Relation.ReflTransGen.refl⟩
    intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have h := hind u.val u.isLt; rwa [runStartAux'_self starts u hu] at h
  -- Step 3: `C_used.card = (n-2)!` forces pairwise disjointness of `C_used` on `1`-cycles!
  have hC_le : C_used.card ≤ (n - 2).factorial := by
    have hC_le_s := reachable_card_le C_used seeds E hreach
    rw [hseeds_len, List.length_append, hE_split_len] at hC_le_s
    have hS3_eq_def : S3.card = (Finset.univ.filter (fun t : Fin (M - 1) =>
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
        rot1Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
        rot2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
        w2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))).card := rfl
    have hC_le_tot : C_used.card ≤ 1 + S3.card + (starts.card - (n - 1).factorial) + (M - n.factorial) := by
      omega
    exact le_trans hC_le_tot (by omega)
  have hC_eq : C_used.card = (n - 2).factorial := le_antisymm hC_le hC_ge
  let fiber (C : Equiv.Perm (Fin n)) :=
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => tOrbRep hn2 σ = C)).image (c1Rep hn1)
  have hsum_fiber : ∑ C ∈ C_used, (fiber C).card = (n - 1).factorial := by
    have hle_sum : ∑ C ∈ C_used, (fiber C).card ≤ (n - 1).factorial := by
      calc ∑ C ∈ C_used, (fiber C).card
          ≤ ∑ _C ∈ C_used, (n - 1) := Finset.sum_le_sum (fun C _ => card_c1Rep_in_tOrb_le hn2 C)
        _ = C_used.card * (n - 1) := by simp [Finset.sum_const]
        _ = (n - 1).factorial := by rw [hC_eq, pred_fac_eq_pred2_mul n hn2]
    have hge_sum : (n - 1).factorial ≤ ∑ C ∈ C_used, (fiber C).card :=
      le_trans ((card_c1Rep_image hn1).symm.le.trans (Finset.card_le_card hsub_all)) Finset.card_biUnion_le
    exact le_antisymm hle_sum hge_sum
  have hbiu_eq_sum : (C_used.biUnion fiber).card = ∑ C ∈ C_used, (fiber C).card := by
    have hsub_u : C_used.biUnion fiber ⊆ all1C := by
      intro O hO; rcases Finset.mem_biUnion.mp hO with ⟨C, _, hOC⟩
      rcases Finset.mem_image.mp hOC with ⟨σ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
    have hge : (n - 1).factorial ≤ (C_used.biUnion fiber).card :=
      (card_c1Rep_image hn1).symm.le.trans (Finset.card_le_card hsub_all)
    have hle : (C_used.biUnion fiber).card ≤ (n - 1).factorial :=
      (Finset.card_le_card hsub_u).trans (card_c1Rep_image hn1).le
    rw [hsum_fiber]; exact le_antisymm hle hge
  have hdisj_orbs : ∀ C1 ∈ C_used, ∀ C2 ∈ C_used, ∀ O, O ∈ fiber C1 → O ∈ fiber C2 → C1 = C2 := by
    intro C1 h1 C2 h2 O hO1 hO2
    by_contra hne
    have hlt_pair : (fiber C1 ∪ fiber C2).card < (fiber C1).card + (fiber C2).card := by
      have hcard_u := Finset.card_union_add_card_inter (fiber C1) (fiber C2)
      have hpos_i : 0 < (fiber C1 ∩ fiber C2).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_inter.mpr ⟨hO1, hO2⟩⟩
      omega
    have hsub_pair : ({C1, C2} : Finset (Equiv.Perm (Fin n))) ⊆ C_used := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · rwa [Finset.mem_singleton.mp hx2]
    have hsplit_union : C_used.biUnion fiber =
        (fiber C1 ∪ fiber C2) ∪ (C_used \ {C1, C2}).biUnion fiber := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨C, hC, hxC⟩
        by_cases hc1 : C = C1
        · subst hc1; exact Or.inl (Or.inl hxC)
        · by_cases hc2 : C = C2
          · subst hc2; exact Or.inl (Or.inr hxC)
          · exact Or.inr ⟨C, ⟨hC, fun h => h.elim hc1 hc2⟩, hxC⟩
      · rintro ((h | h) | ⟨C, ⟨hC, _⟩, hxC⟩)
        · exact ⟨C1, h1, h⟩
        · exact ⟨C2, h2, h⟩
        · exact ⟨C, hC, hxC⟩
    have hsum_split : ∑ C ∈ C_used, (fiber C).card =
        (fiber C1).card + (fiber C2).card + ∑ C ∈ C_used \ {C1, C2}, (fiber C).card := by
      have hsd := Finset.sum_sdiff (f := fun C => (fiber C).card) hsub_pair
      have hpair : ∑ C ∈ ({C1, C2} : Finset (Equiv.Perm (Fin n))), (fiber C).card =
          (fiber C1).card + (fiber C2).card := Finset.sum_pair hne
      omega
    have hbiu_lt : (C_used.biUnion fiber).card < ∑ C ∈ C_used, (fiber C).card := by
      rw [hsplit_union, hsum_split]
      calc ((fiber C1 ∪ fiber C2) ∪ (C_used \ {C1, C2}).biUnion fiber).card
          ≤ (fiber C1 ∪ fiber C2).card + ((C_used \ {C1, C2}).biUnion fiber).card := Finset.card_union_le _ _
        _ ≤ (fiber C1 ∪ fiber C2).card + ∑ C ∈ C_used \ {C1, C2}, (fiber C).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ < (fiber C1).card + (fiber C2).card + ∑ C ∈ C_used \ {C1, C2}, (fiber C).card :=
            Nat.add_lt_add_right hlt_pair _
    omega
  -- Step 4: Every edge in `E = E_split ++ E_rev` is a self-loop!
  have hloop : ∀ e ∈ E, e.1 = e.2 := by
    intro e he
    rcases List.mem_append.mp he with hsp | hrev
    · rcases List.mem_map.mp hsp with ⟨u, hu, rfl⟩
      have hu_s : u ∈ starts := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hu)).1
      let O := c1Of u
      have hO : O ∈ all1C := Finset.mem_image.mpr ⟨permAt u, Finset.mem_univ _, rfl⟩
      have hb_s : baseRun O hO ∈ starts := hbase_mem O hO
      apply hdisj_orbs _ (Finset.mem_image.mpr ⟨_, hb_s, rfl⟩) _ (Finset.mem_image.mpr ⟨u, hu_s, rfl⟩) O
      · have hbc : c1Of (baseRun O hO) = O := hbase_c1 O hO
        have hm := mem_c1_of_tOrbRep_eq hn2 (rfl : tOrbRep hn2 (permAt (baseRun O hO)) = orbOf (baseRun O hO))
        rwa [show c1Rep hn1 (permAt (baseRun O hO)) = O from hbc] at hm
      · exact mem_c1_of_tOrbRep_eq hn2 rfl
    · rcases List.mem_map.mp hrev with ⟨t, ht, rfl⟩
      have ht_c2 := (Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2
      let u := runStartAux' starts t.val (Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))
      have hu_s : u ∈ starts := runStartAux'_mem starts hM_pos h0_mem t.val _
      have hv_s : (⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ : Fin M) ∈ starts :=
        (hstarts_mem_iff t.val (Nat.lt_sub_iff_add_lt.mp t.isLt)).mpr ht_c2.1.1
      let eσ := permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩
      apply hdisj_orbs _ (Finset.mem_image.mpr ⟨u, hu_s, rfl⟩) _ (Finset.mem_image.mpr ⟨_, hv_s, rfl⟩) (c1Rep hn1 eσ)
      · have hce : c1Rep hn1 eσ = c1Of u := hrunStart_c1 t.val _
        rw [hce]; exact mem_c1_of_tOrbRep_eq hn2 rfl
      · have horb : orbOf ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ = tOrbRep hn2 (rot1Perm hn1 eσ) := by
          change tOrbRep hn2 _ = _; rw [ht_c2.2.1, tOrbRep_w2Perm_eq_rot1]
        rw [horb, ← c1Rep_rot1Perm hn1 eσ]
        exact mem_c1_of_tOrbRep_eq hn2 rfl
  -- Step 5: Self-loop collapse gives `C_used.card ≤ 1 + S3.card`, forcing `M = n!` and `s = 0`!
  have hle_seeds := self_loop_reachable_le C_used seeds E hloop hreach
  rw [hseeds_len] at hle_seeds
  have hS3_eq_def : S3.card = (Finset.univ.filter (fun t : Fin (M - 1) =>
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      rot1Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      rot2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      w2Perm (by omega) (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))).card := rfl
  exact ⟨by omega, by omega, by omega⟩

/-! ## Section 4: Uniform Block Forcing, Main Theorem `D(n) ≥ 1` (`∀ n ≥ 5`), & Exact `S(5) = 153` -/

private theorem uniform_blocks_of_le {M K L : ℕ} (hL : 0 < L) (hM : M = K * L)
    (isBreak : Fin (M - 1) → Prop) [DecidablePred isBreak]
    (hcard : (Finset.univ.filter isBreak).card + 1 = K)
    (hmax : ∀ (a b : ℕ), a < b → b ≤ M →
      (∀ t : Fin (M - 1), a ≤ t.val → t.val < b - 1 → ¬isBreak t) →
      b - a ≤ L) :
    ∀ (t : Fin (M - 1)), isBreak t ↔ (t.val + 1) % L = 0 := by
  by_cases hK0 : K = 0
  · subst hK0; simp at hcard
  let B : Finset ℕ := (Finset.univ.filter isBreak).image Fin.val
  have hB_card : B.card = K - 1 := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]; omega
  let sorted : List ℕ := B.sort (· ≤ ·)
  have hlen : sorted.length = K - 1 := by
    change (B.sort (· ≤ ·)).length = K - 1
    rw [Finset.length_sort, hB_card]
  have hnd : sorted.Nodup := Finset.sort_nodup _ _
  have hpw_le : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hpw_lt : sorted.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hpw_le i j hi hj hij
      have hne : sorted[i] ≠ sorted[j] := fun he => by
        have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) he
        have hv := congrArg Fin.val hfin; simp at hv; omega
      exact lt_of_le_of_ne hle hne)
  let bd (q : ℕ) : ℕ :=
    if q = 0 then 0
    else if h : q - 1 < sorted.length then sorted[q - 1] + 1
    else M
  have hbd_mem : ∀ q, 1 ≤ q → q < K → bd q - 1 ∈ B := by
    intro q h1 h2
    have hqlt : q - 1 < sorted.length := by omega
    have hbd_eq : bd q = sorted[q - 1] + 1 := by simp [bd, show q ≠ 0 by omega, hqlt]
    rw [hbd_eq, Nat.add_sub_cancel]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hqlt)
  have hbd_lt : ∀ q, q < K → bd q < bd (q + 1) := by
    intro q hq
    by_cases h0 : q = 0
    · subst h0
      simp only [bd, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.sub_self]
      split_ifs with h
      · omega
      · have : 0 < K * L := Nat.mul_pos (by omega) hL; omega
    · by_cases hlast : q + 1 < K
      · have h1 : q - 1 < sorted.length := by omega
        have h2 : q < sorted.length := by omega
        have hq_eq : bd q = sorted[q - 1] + 1 := by simp [bd, show q ≠ 0 by omega, h1]
        have hq1_eq : bd (q + 1) = sorted[q] + 1 := by simp [bd, h2]
        rw [hq_eq, hq1_eq]
        have := List.pairwise_iff_getElem.mp hpw_lt (q - 1) q h1 h2 (by omega)
        omega
      · have h1 : q - 1 < sorted.length := by omega
        have h2 : ¬q < sorted.length := by omega
        simp only [bd, show q ≠ 0 by omega, show q + 1 ≠ 0 by omega, ite_false,
          Nat.add_sub_cancel, h1, h2, dite_true, dite_false]
        have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
        rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        have := t.isLt; omega
  have hbd_le_M : ∀ q, q ≤ K → bd q ≤ M := by
    intro q hq
    by_cases h0 : q = 0
    · subst h0; simp [bd]
    · by_cases hl : q < K
      · have h1 : q - 1 < sorted.length := by omega
        simp only [bd, h0, ite_false, h1, dite_true]
        have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
        rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        have := t.isLt; omega
      · have h1 : ¬q - 1 < sorted.length := by omega
        simp [bd, h0, h1]
  have hgap_le : ∀ q, q < K → bd (q + 1) - bd q ≤ L := by
    intro q hq
    apply hmax (bd q) (bd (q + 1)) (hbd_lt q hq) (hbd_le_M (q + 1) (by omega))
    intro t hat htb hbt
    have ht_in_B : t.val ∈ B := Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩, rfl⟩
    have ht_in_s : t.val ∈ sorted := (Finset.mem_sort (· ≤ ·)).mpr ht_in_B
    rcases List.getElem_of_mem ht_in_s with ⟨idx, hidx, heq⟩
    by_cases hlt_i : idx + 1 ≤ q
    · have h1 : q - 1 < sorted.length := by omega
      have hbdq : bd q = sorted[q - 1] + 1 := by simp [bd, show q ≠ 0 by omega, h1]
      have hle_s : sorted[idx] ≤ sorted[q - 1] := by
        by_cases he : idx = q - 1
        · subst he; exact le_refl _
        · exact le_of_lt (List.pairwise_iff_getElem.mp hpw_lt idx (q - 1) hidx h1 (by omega))
      omega
    · by_cases hlast : q + 1 < K
      · have h2 : q < sorted.length := by omega
        have hbdq1 : bd (q + 1) = sorted[q] + 1 := by simp [bd, show q + 1 ≠ 0 by omega, h2]
        have hle_s : sorted[q] ≤ sorted[idx] := by
          by_cases he : q = idx
          · subst he; exact le_refl _
          · exact le_of_lt (List.pairwise_iff_getElem.mp hpw_lt q idx h2 hidx (by omega))
        omega
      · omega
  have hsum_eq : ∑ q ∈ Finset.range K, (bd (q + 1) - bd q) = K * L := by
    have htel : ∀ r, r ≤ K → ∑ q ∈ Finset.range r, (bd (q + 1) - bd q) = bd r := by
      intro r; induction r with
      | zero => intro _; simp [bd]
      | succ r ih =>
        intro hr
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlt_r := hbd_lt r (by omega); omega
    rw [htel K (le_refl _)]
    have hK_eq : bd K = M := by
      have : ¬K - 1 < sorted.length := by omega
      simp [bd, hK0, this]
    rw [hK_eq, hM]
  have hgap_eq : ∀ q, q < K → bd (q + 1) - bd q = L := by
    intro q hq; by_contra hne
    have hlt_q : bd (q + 1) - bd q < L := lt_of_le_of_ne (hgap_le q hq) hne
    have hsum_lt : ∑ r ∈ Finset.range K, (bd (r + 1) - bd r) < ∑ _r ∈ Finset.range K, L :=
      Finset.sum_lt_sum (fun r hr => hgap_le r (Finset.mem_range.mp hr))
        ⟨q, Finset.mem_range.mpr hq, hlt_q⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt; omega
  have hbd_eq : ∀ q, q ≤ K → bd q = q * L := by
    intro q; induction q with
    | zero => intro _; simp [bd]
    | succ q ih =>
      intro hq
      have h1 := ih (by omega); have h2 := hgap_eq q (by omega); have hlt_q := hbd_lt q (by omega)
      have hmul : (q + 1) * L = q * L + L := by ring
      omega
  have hB_iff : ∀ x, x ∈ B ↔ ∃ q, 1 ≤ q ∧ q < K ∧ x + 1 = q * L := by
    intro x; constructor
    · intro hx
      have hxs : x ∈ sorted := (Finset.mem_sort (· ≤ ·)).mpr hx
      rcases List.getElem_of_mem hxs with ⟨idx, hidx, heq⟩
      refine ⟨idx + 1, by omega, by omega, ?_⟩
      have h1 : bd (idx + 1) = sorted[idx] + 1 := by simp [bd, hidx]
      rw [← heq, ← h1, hbd_eq (idx + 1) (by omega)]
    · rintro ⟨q, h1, h2, hxq⟩
      have hmem := hbd_mem q h1 h2; rw [hbd_eq q (by omega)] at hmem
      rwa [show x = q * L - 1 by omega]
  intro t
  have ht_in : isBreak t ↔ t.val ∈ B := by
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨t, h, rfl⟩
    · rintro ⟨t', ht', he⟩; rwa [← Fin.ext he]
  rw [ht_in, hB_iff]; constructor
  · rintro ⟨q, _, _, hq⟩; rw [hq, Nat.mul_mod_left]
  · intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
    have hqeq : t.val + 1 = q * L := by rw [hq, Nat.mul_comm]
    refine ⟨q, ?_, ?_, hqeq⟩
    · by_contra h0; have : q = 0 := by omega
      rw [this, Nat.zero_mul] at hqeq; omega
    · by_contra hge
      have := Nat.mul_le_mul_right L (show K ≤ q by omega)
      have := t.isLt; omega

private noncomputable def seqCost' {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 ≤ n)
    (permAt : Fin M → Equiv.Perm (Fin n)) (t : Fin (M - 1)) : ℕ := by
  classical
  exact
    if permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
    then 1
    else if permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
          rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∨
        permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
          w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
    then 2 else 3

private theorem sum_diff_telescope' {M : ℕ} (f : Fin M → ℕ)
    (hmono : ∀ t : Fin (M - 1),
      f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ <
      f ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩)
    (hM : 0 < M) :
    ∑ t : Fin (M - 1),
      (f ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
       f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) =
    f ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ - f ⟨0, hM⟩ := by
  let g (i : ℕ) : ℕ := if h : i < M then f ⟨i, h⟩ else 0
  have hbij :
      ∑ t : Fin (M - 1),
        (f ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
         f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) =
      ∑ i ∈ Finset.range (M - 1), (g (i + 1) - g i) :=
    Finset.sum_bij (fun t _ => t.val)
      (fun t _ => Finset.mem_range.mpr t.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun t _ => by
        have h0 : t.val < M := Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)
        have h1 : t.val + 1 < M := Nat.lt_sub_iff_add_lt.mp t.isLt
        simp only [g, h0, h1, dite_true])
  rw [hbij]
  have haux : ∀ k, k ≤ M - 1 → ∑ i ∈ Finset.range k, (g (i + 1) - g i) = g k - g 0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Finset.sum_range_succ, ih (by omega)]
      have hle0 : ∀ j, j < M → g 0 ≤ g j := by
        intro j; induction j with
        | zero => intro _; exact le_refl _
        | succ j' ihj =>
          intro hj'
          have h1 : j' < M := by omega
          have hm : g j' < g (j' + 1) := by simp only [g, h1, hj', dite_true]; exact hmono ⟨j', by omega⟩
          exact le_trans (ihj h1) (le_of_lt hm)
      have h0k := hle0 k (by omega)
      have hlt_k : g k < g (k + 1) := by
        simp only [g, show k < M by omega, show k + 1 < M by omega, dite_true]; exact hmono ⟨k, by omega⟩
      omega
  rw [haux (M - 1) (le_refl _)]
  simp only [g, Nat.sub_lt hM Nat.one_pos, hM, dite_true]

private theorem nodupBool_eq_true_of_nodup' {n : ℕ} :
    ∀ (l : List (Fin n)), l.Nodup → nodupBool l = true
  | [], _ => rfl
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, hrest⟩
    simp [nodupBool, nodupBool_eq_true_of_nodup' rest hrest, List.any_eq_false]
    intro b hb heq; exact hnot (by rwa [Fin.ext heq])

private theorem list_pairwise_succ_lt' {l : List ℕ} (h : l.Pairwise (· < ·))
    (t : Fin (l.length - 1)) :
    l[t.val]'(Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)) <
    l[t.val + 1]'(Nat.lt_sub_iff_add_lt.mp t.isLt) :=
  List.pairwise_iff_getElem.mp h t.val (t.val + 1)
    (Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))
    (Nat.lt_sub_iff_add_lt.mp t.isLt)
    (Nat.lt_succ_self t.val)

/-- **Universal Houston +1 Lower Bound (`D(n) ≥ 1`, `∀ n ≥ 5`)**:
`∀ n ≥ 5, ∀ w : List (Fin n), IsSuperperm n w → n! + (n - 1)! + (n - 2)! + n - 2 ≤ w.length`. -/
theorem houston_universal_plus1 (n : ℕ) (hn : 5 ≤ n) (w : List (Fin n)) (hw : IsSuperperm n w) :
    n.factorial + (n - 1).factorial + (n - 2).factorial + n - 2 ≤ w.length := by
  classical
  have hbase := lb_4chan_universal n (by omega) w hw
  by_contra hlt
  have hlen_eq : w.length = n.factorial + (n - 1).factorial + (n - 2).factorial + n - 3 := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hnw : n ≤ w.length := length_ge_n_of_isSuperperm hw
  let posList : List ℕ :=
    (List.range (w.length - n + 1)).filter (fun i => nodupBool (windowAt n w i))
  have hpos_pw : posList.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hpos_valid : ∀ i ∈ posList, i + n ≤ w.length ∧ (windowAt n w i).Nodup := by
    intro i hi
    rcases List.mem_filter.mp hi with ⟨hr, hnd⟩
    have := List.mem_range.mp hr; exact ⟨by omega, nodup_of_nodupBool hnd⟩
  let M := posList.length
  let posAt (t : Fin M) : ℕ := posList[t.val]
  let permAt (t : Fin M) : Equiv.Perm (Fin n) :=
    let hv := hpos_valid (posAt t) (List.getElem_mem t.isLt)
    permOfNodupList (windowAt n w (posAt t)) (windowAt_length hv.1) hv.2
  have hpermAt_win : ∀ t : Fin M, windowAt n w (posAt t) = permList (permAt t) :=
    fun t => (permList_permOfNodupList _ _ _).symm
  have hsurj : Function.Surjective permAt := by
    intro σ
    rcases (isSuperperm_iff_exists_window.mp hw) σ with ⟨i, hilen, hwin⟩
    have hnd : nodupBool (windowAt n w i) = true := by
      rw [hwin]; exact nodupBool_eq_true_of_nodup' _ (permList_nodup σ)
    have himem : i ∈ posList := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hnd⟩
    rcases List.getElem_of_mem himem with ⟨t, ht, hteq⟩
    refine ⟨⟨t, ht⟩, permList_injective ?_⟩
    rw [← hpermAt_win ⟨t, ht⟩]; simpa [posAt, hteq] using hwin
  have hM_ge : n.factorial ≤ M := by
    have := Fintype.card_le_of_surjective permAt hsurj
    simpa [Fintype.card_perm, Fintype.card_fin] using this
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.factorial_pos n) hM_ge
  let cost := seqCost' hn1 hn2 permAt
  have hpos_mono : ∀ t : Fin (M - 1),
      posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ <
      posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ :=
    list_pairwise_succ_lt' hpos_pw
  have hstep_le : ∀ t : Fin (M - 1),
      cost t ≤
        posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
        posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
    intro t
    have ht0 : t.val < M := Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)
    have ht1 : t.val + 1 < M := Nat.lt_sub_iff_add_lt.mp t.isLt
    have hlt_p := hpos_mono t
    have hv1 := (hpos_valid (posAt ⟨t.val, ht0⟩) (List.getElem_mem ht0)).1
    have hv2 := (hpos_valid (posAt ⟨t.val + 1, ht1⟩) (List.getElem_mem ht1)).1
    dsimp [cost, seqCost']
    split_ifs with h1 h2
    · exact Nat.sub_pos_of_lt hlt_p
    · by_contra hbad
      have hd1 : posAt ⟨t.val + 1, ht1⟩ = posAt ⟨t.val, ht0⟩ + 1 :=
        Nat.le_antisymm (Nat.sub_le_iff_le_add'.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hbad))) hlt_p
      exact h1 (window_step1_eq_rot1 hn1 w hv1 hv2 hd1 (hpermAt_win ⟨t.val, ht0⟩) (hpermAt_win ⟨t.val + 1, ht1⟩))
    · by_contra hbad
      have hd_le := Nat.sub_le_iff_le_add'.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hbad))
      by_cases hd1 : posAt ⟨t.val + 1, ht1⟩ = posAt ⟨t.val, ht0⟩ + 1
      · exact h1 (window_step1_eq_rot1 hn1 w hv1 hv2 hd1 (hpermAt_win ⟨t.val, ht0⟩) (hpermAt_win ⟨t.val + 1, ht1⟩))
      · have hd2 : posAt ⟨t.val + 1, ht1⟩ = posAt ⟨t.val, ht0⟩ + 2 :=
          Nat.le_antisymm hd_le (Nat.lt_of_le_of_ne hlt_p (Ne.symm hd1))
        exact h2 (window_step2_eq_rot2_or_w2 hn2 w hv1 hv2 hd2 (hpermAt_win ⟨t.val, ht0⟩) (hpermAt_win ⟨t.val + 1, ht1⟩))
  have hcost_ge := lb_4chan_of_perm_seq hn3 permAt hsurj cost (fun t => by
    dsimp only [cost, seqCost']
    by_cases h1 : permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
    · simp [h1]
    · simp [h1])
  have hlast_le : posAt ⟨M - 1, Nat.sub_lt hM_pos Nat.one_pos⟩ + n ≤ w.length :=
    (hpos_valid _ (List.getElem_mem _)).1
  have hsum_diff_le :
      ∑ t : Fin (M - 1),
        (posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
         posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ≤ w.length - n := by
    rw [sum_diff_telescope' posAt hpos_mono hM_pos]; omega
  have hsum_le : ∑ t : Fin (M - 1), cost t ≤ w.length - n :=
    le_trans (Finset.sum_le_sum (fun t _ => hstep_le t)) hsum_diff_le
  have hf1_pos : 1 ≤ (n - 1).factorial := Nat.factorial_pos _
  have hf2_pos : 1 ≤ (n - 2).factorial := Nat.factorial_pos _
  have hsum_eq_target : ∑ t : Fin (M - 1), cost t = n.factorial + (n - 1).factorial + (n - 2).factorial - 3 := by
    omega
  -- Exact termwise gap equality
  have hgap_eq_cost : ∀ t : Fin (M - 1),
      posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
      posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ = cost t := by
    intro t; by_contra hne
    have hlt_t := lt_of_le_of_ne (hstep_le t) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun s _ => hstep_le s) ⟨t, Finset.mem_univ _, hlt_t⟩
    omega
  let isBreak1 (t : Fin (M - 1)) : Prop :=
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
  let isW3 (t : Fin (M - 1)) : Prop :=
    isBreak1 t ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
      w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
  let Sbreak := Finset.univ.filter isBreak1
  let S3 := Finset.univ.filter isW3
  have hcost_decomp : ∑ t : Fin (M - 1), cost t = (M - 1) + Sbreak.card + S3.card := by
    have hpt : ∀ t : Fin (M - 1),
        cost t = 1 + (if isBreak1 t then 1 else 0) + (if isW3 t then 1 else 0) := by
      intro t; dsimp [cost, seqCost']
      by_cases h1 : permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
          rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
      · simp [h1, isBreak1, isW3]
      · by_cases h2 : permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
            rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∨
            permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
            w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
        · rcases h2 with h2r | h2w
          · rw [ite_eq_right h1, ite_eq_left (Or.inl h2r)]
            have hnb : isBreak1 t := h1
            have hnw3 : ¬isW3 t := fun hx => hx.2.1 h2r
            simp [hnb, hnw3]
          · rw [ite_eq_right h1, ite_eq_left (Or.inr h2w)]
            have hnb : isBreak1 t := h1
            have hnw3 : ¬isW3 t := fun hx => hx.2.2 h2w
            simp [hnb, hnw3]
        · have h2r : permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
              rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) :=
            fun hx => h2 (Or.inl hx)
          have h2w : permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ ≠
              w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) :=
            fun hx => h2 (Or.inr hx)
          simp [h1, h2r, h2w, isBreak1, isW3]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsb : ∑ x : Fin (M - 1), (if isBreak1 x then 1 else 0) = Sbreak.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hs3 : ∑ x : Fin (M - 1), (if isW3 x then 1 else 0) = S3.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsb, hs3, Finset.sum_const, Finset.card_fin]; simp
  let starts : Finset (Fin M) :=
    insert ⟨0, hM_pos⟩ (Sbreak.image (fun t => ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩))
  have hstarts_card : starts.card = 1 + Sbreak.card := by
    have h0_not : (⟨0, hM_pos⟩ : Fin M) ∉
        Sbreak.image (fun t => ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, he⟩
      have := congrArg Fin.val he; simp at this
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective]
    · omega
    · intro a b hab; exact Fin.ext (Nat.succ.inj (congrArg Fin.val hab))
  have hstarts_mem_iff : ∀ (k : ℕ) (hk : k + 1 < M),
      (⟨k + 1, hk⟩ : Fin M) ∈ starts ↔ permAt ⟨k + 1, hk⟩ ≠ rot1Perm hn1 (permAt ⟨k, by omega⟩) := by
    intro k hk; constructor
    · intro h
      rcases Finset.mem_insert.mp h with h0 | hi
      · have := congrArg Fin.val h0; simp at this
      · rcases Finset.mem_image.mp hi with ⟨t, ht, hte⟩
        have htf : t = ⟨k, by omega⟩ := Fin.ext (Nat.succ.inj (congrArg Fin.val hte))
        have ht_b : isBreak1 t := (Finset.mem_filter.mp ht).2
        rwa [htf] at ht_b
    · intro hnot
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩)
  have hstarts_cov : starts.image (fun u => c1Rep hn1 (permAt u)) =
      Finset.univ.image (c1Rep hn1) := by
    ext O; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, _, rfl⟩; exact ⟨permAt u, rfl⟩
    · rintro ⟨σ, rfl⟩
      rcases hsurj σ with ⟨i, rfl⟩
      have haux : ∀ (k : ℕ) (hk : k < M),
          ∃ u ∈ starts, c1Rep hn1 (permAt ⟨k, hk⟩) = c1Rep hn1 (permAt u) := by
        intro k; induction k with
        | zero => intro hk; exact ⟨⟨0, hk⟩, Finset.mem_insert_self _ _, rfl⟩
        | succ k ih =>
          intro hk
          by_cases h1 : permAt ⟨k + 1, hk⟩ = rot1Perm hn1 (permAt ⟨k, by omega⟩)
          · rcases ih (by omega) with ⟨u, hu, heq⟩
            exact ⟨u, hu, by rw [h1, c1Rep_rot1Perm, heq]⟩
          · exact ⟨⟨k + 1, hk⟩, (hstarts_mem_iff k hk).mpr h1, rfl⟩
      rcases haux i.val i.isLt with ⟨u, hu, heq⟩; exact ⟨u, hu, heq.symm⟩
  have hstarts_ge : (n - 1).factorial ≤ starts.card := by
    have := Finset.card_image_le (f := fun u => c1Rep hn1 (permAt u)) (s := starts)
    rwa [hstarts_cov, card_c1Rep_image hn1] at this
  -- Apply self-loop collapse to deduce exact `r = 0, s = 0, S_3 = (n-2)! - 1`!
  have hd0_eq : (M - n.factorial) + (starts.card - (n - 1).factorial) + S3.card + 1 = (n - 2).factorial := by
    omega
  rcases d0_forces_r0_s0 hn3 hM_pos permAt hsurj hM_ge starts (Finset.mem_insert_self _ _)
      hstarts_mem_iff hstarts_cov hstarts_ge hd0_eq with ⟨hM_eq, hstarts_eq, hS3_eq⟩
  -- `permAt` is injective (`M = n!`) and `c1Rep ∘ permAt` is injective on `starts` (`s = 0`)!
  have hperm_inj : Function.Injective permAt :=
    ((Fintype.bijective_iff_surjective_and_card permAt).mpr
      ⟨hsurj, by rw [Fintype.card_fin, hM_eq, Fintype.card_perm, Fintype.card_fin]⟩).1
  have hc1_inj : Set.InjOn (fun u => c1Rep hn1 (permAt u)) starts := by
    refine (Finset.card_image_iff (s := starts) (f := fun u => c1Rep hn1 (permAt u))).mp ?_
    rw [hstarts_cov, card_c1Rep_image hn1, hstarts_eq]
  have hSbreak_eq : Sbreak.card + 1 = (n - 1).factorial := by
    have : Sbreak.card = (Finset.univ.filter isBreak1).card := rfl; omega
  -- GAP-FORCING 1: Every `w = 1` run has exact length `n`!
  have hrun1_iff : ∀ t : Fin (M - 1), isBreak1 t ↔ (t.val + 1) % n = 0 := by
    apply uniform_blocks_of_le (K := (n - 1).factorial) (L := n) (by omega)
      (by rw [hM_eq, fac_eq_pred_mul n hn1]) isBreak1 hSbreak_eq
    intro a b hab hb hno
    by_contra hgt
    have han_lt : a + n < M := by omega
    have hrot : ∀ r (hr : r ≤ n),
        permAt ⟨a + r, by omega⟩ =
        (rot1Perm hn1)^[r] (permAt ⟨a, by omega⟩) := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hstep : ¬isBreak1 ⟨a + r, by omega⟩ := hno ⟨a + r, by omega⟩ (Nat.le_add_right a r) (by dsimp only; omega)
        have heq_s : permAt ⟨a + (r + 1), by omega⟩ = rot1Perm hn1 (permAt ⟨a + r, by omega⟩) := by
          by_contra hne; exact hstep hne
        rw [heq_s, ih (by omega), Function.iterate_succ_apply']
    have hrep : permAt ⟨a + n, han_lt⟩ = permAt ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a n) han_lt⟩ := by
      rw [hrot n (le_refl _), rot1Perm_iter_n]
    have := congrArg Fin.val (hperm_inj hrep); simp at this; omega
  -- Define `blkStart q := permAt (q * n)` for `q < (n - 1)!`
  let Q := (n - 1).factorial
  have hQ_mul : Q * n = M := by rw [hM_eq, fac_eq_pred_mul n hn1]
  have hq_end_le : ∀ (q : ℕ), q < Q → q * n + n ≤ M := fun q hq => by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at this; omega
  have hq_lt_M : ∀ (q : ℕ), q < Q → q * n < M := fun q hq => by
    have := hq_end_le q hq; omega
  let blkStart (q : Fin Q) : Equiv.Perm (Fin n) := permAt ⟨q.val * n, hq_lt_M q.val q.isLt⟩
  have hblk_in_starts : ∀ q : Fin Q, (⟨q.val * n, hq_lt_M q.val q.isLt⟩ : Fin M) ∈ starts := by
    intro q
    by_cases hq0 : q.val = 0
    · have : (⟨q.val * n, hq_lt_M q.val q.isLt⟩ : Fin M) = ⟨0, hM_pos⟩ := Fin.ext (by simp [hq0])
      rw [this]; exact Finset.mem_insert_self _ _
    · have hpos_qn : 1 ≤ q.val * n := Nat.mul_pos (Nat.pos_of_ne_zero hq0) (by omega)
      have hqn_lt : q.val * n < M := hq_lt_M q.val q.isLt
      have hsub_lt : q.val * n - 1 < M - 1 := by omega
      have hprev_b : isBreak1 ⟨q.val * n - 1, hsub_lt⟩ := by
        rw [hrun1_iff]; dsimp only
        rw [Nat.sub_add_cancel hpos_qn, Nat.mul_mod_left]
      have hmem := (hstarts_mem_iff (q.val * n - 1) (by omega)).mpr (by
        have h1 : permAt ⟨q.val * n - 1 + 1, by omega⟩ ≠ rot1Perm hn1 (permAt ⟨q.val * n - 1, by omega⟩) := by
          exact hprev_b
        exact h1)
      have heq_idx : (⟨q.val * n - 1 + 1, by omega⟩ : Fin M) = ⟨q.val * n, hqn_lt⟩ :=
        Fin.ext (Nat.sub_add_cancel hpos_qn)
      rwa [heq_idx] at hmem
  have hblk_c1_inj : Function.Injective (fun q : Fin Q => c1Rep hn1 (blkStart q)) := by
    intro q1 q2 h12
    have hfin := hc1_inj (hblk_in_starts q1) (hblk_in_starts q2) h12
    have hv := congrArg Fin.val hfin
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hv)
  -- Last perm of run `q` is `rotEndPerm (blkStart q)`
  have hblk_end : ∀ q : Fin Q,
      permAt ⟨q.val * n + (n - 1), by have := hq_end_le q.val q.isLt; omega⟩ =
      rotEndPerm hn1 (blkStart q) := by
    intro q
    have hqe := hq_end_le q.val q.isLt
    have hrot : ∀ r (hr : r < n),
        permAt ⟨q.val * n + r, by omega⟩ = (rot1Perm hn1)^[r] (blkStart q) := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hnb : ¬isBreak1 ⟨q.val * n + r, by omega⟩ := by
          rw [hrun1_iff]; dsimp only
          rw [show q.val * n + r + 1 = q.val * n + (r + 1) by omega, Nat.add_mod,
              Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
          omega
        have heq_s : permAt ⟨q.val * n + (r + 1), by omega⟩ =
            rot1Perm hn1 (permAt ⟨q.val * n + r, by omega⟩) := by
          by_contra hne; exact hnb hne
        rw [heq_s, ih (by omega), Function.iterate_succ_apply']
    rw [hrot (n - 1) (by omega), rot1Perm_iter_pred_eq_rotEnd]
  -- Define `isBreak2` on `Fin (Q - 1)` corresponding to `w = 3` transitions between runs `q` and `q + 1`
  have htrans_lt : ∀ (q : Fin (Q - 1)), q.val * n + (n - 1) < M - 1 := fun q => by
    have h1 := hq_end_le (q.val + 1) (by omega)
    rw [Nat.succ_mul] at h1; omega
  let transIdx (q : Fin (Q - 1)) : Fin (M - 1) := ⟨q.val * n + (n - 1), htrans_lt q⟩
  let isBreak2 (q : Fin (Q - 1)) : Prop := isW3 (transIdx q)
  have hS3_eq_B2 : (Finset.univ.filter isBreak2).card = S3.card := by
    refine Finset.card_bij (fun q _ => transIdx q)
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun q1 _ q2 _ h12 => by
        have hv := congrArg Fin.val h12; dsimp [transIdx] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (by omega)))
      (fun t ht => by
        have ht_b1 : isBreak1 t := (Finset.mem_filter.mp ht).2.1
        have hmod : (t.val + 1) % n = 0 := (hrun1_iff t).mp ht_b1
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0; have hk0 : k = 0 := by omega
          rw [hk0, Nat.mul_zero] at hk; omega
        have hk_lt : k < Q := by
          by_contra hge
          have h1 := Nat.mul_le_mul_left n (show Q ≤ k by omega)
          rw [Nat.mul_comm n Q, hQ_mul, ← hk] at h1
          have := t.isLt; omega
        have hmul_eq : (k - 1) * n + (n - 1) = t.val := by
          have hsm : (k - 1) * n + n = k * n := by
            have := Nat.succ_mul (k - 1) n
            rw [show (k - 1).succ = k by omega] at this
            exact this.symm
          rw [Nat.mul_comm n k] at hk; omega
        refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have heq_t : transIdx ⟨k - 1, by omega⟩ = t := Fin.ext hmul_eq
          rw [show isBreak2 ⟨k - 1, by omega⟩ = isW3 (transIdx ⟨k - 1, by omega⟩) from rfl, heq_t]
          exact (Finset.mem_filter.mp ht).2
        · exact Fin.ext hmul_eq)
  -- Every non-`isBreak2` step moves `blkStart q ↦ tStepPerm (blkStart q)`!
  have hstep2_eq_T : ∀ q : Fin (Q - 1), ¬isBreak2 q →
      blkStart ⟨q.val + 1, Nat.lt_sub_iff_add_lt.mp q.isLt⟩ =
        tStepPerm hn2 (blkStart ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _)⟩) := by
    intro q hnb
    have hq0 : q.val < Q := Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _)
    have hq1 : q.val + 1 < Q := Nat.lt_sub_iff_add_lt.mp q.isLt
    have ht_b1 : isBreak1 (transIdx q) := by
      rw [hrun1_iff]; dsimp [transIdx]
      have hsum : q.val * n + (n - 1) + 1 = (q.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hsum, Nat.mul_mod_left]
    have hnot_w3 : ¬(permAt ⟨(transIdx q).val + 1, Nat.lt_sub_iff_add_lt.mp (transIdx q).isLt⟩ ≠
        rot2Perm hn1 (permAt ⟨(transIdx q).val, Nat.lt_of_lt_of_le (transIdx q).isLt (Nat.sub_le _ _)⟩) ∧
      permAt ⟨(transIdx q).val + 1, Nat.lt_sub_iff_add_lt.mp (transIdx q).isLt⟩ ≠
        w2Perm hn2 (permAt ⟨(transIdx q).val, Nat.lt_of_lt_of_le (transIdx q).isLt (Nat.sub_le _ _)⟩)) :=
      fun h => hnb ⟨ht_b1, h⟩
    have hidx_next : (⟨(transIdx q).val + 1, Nat.lt_sub_iff_add_lt.mp (transIdx q).isLt⟩ : Fin M) =
        ⟨(q.val + 1) * n, hq_lt_M (q.val + 1) hq1⟩ :=
      Fin.ext (by dsimp [transIdx]; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hprev_eq := hblk_end ⟨q.val, hq0⟩
    have hd : blkStart ⟨q.val + 1, hq1⟩ = rot2Perm hn1 (rotEndPerm hn1 (blkStart ⟨q.val, hq0⟩)) ∨
        blkStart ⟨q.val + 1, hq1⟩ = w2Perm hn2 (rotEndPerm hn1 (blkStart ⟨q.val, hq0⟩)) := by
      by_cases h1 : permAt ⟨(transIdx q).val + 1, Nat.lt_sub_iff_add_lt.mp (transIdx q).isLt⟩ =
          rot2Perm hn1 (permAt ⟨(transIdx q).val, Nat.lt_of_lt_of_le (transIdx q).isLt (Nat.sub_le _ _)⟩)
      · left; rw [hidx_next] at h1; exact h1.trans (congrArg (rot2Perm hn1) hprev_eq)
      · right
        have h2 : permAt ⟨(transIdx q).val + 1, Nat.lt_sub_iff_add_lt.mp (transIdx q).isLt⟩ =
            w2Perm hn2 (permAt ⟨(transIdx q).val, Nat.lt_of_lt_of_le (transIdx q).isLt (Nat.sub_le _ _)⟩) := by
          by_contra h2n; exact hnot_w3 ⟨h1, h2n⟩
        rw [hidx_next] at h2; exact h2.trans (congrArg (w2Perm hn2) hprev_eq)
    rcases hd with hrot2 | hw2
    · exfalso
      have hc : c1Rep hn1 (blkStart ⟨q.val + 1, hq1⟩) = c1Rep hn1 (blkStart ⟨q.val, hq0⟩) := by
        rw [hrot2, c1Rep_rot2Perm, ← c1Rep_rot1Perm hn1 (rotEndPerm hn1 _), rot1Perm_rotEndPerm]
      have := congrArg Fin.val (hblk_c1_inj hc); simp at this
    · exact hw2
  -- GAP-FORCING 2: Every `w = 2` block has exact length `n - 1`!
  let B := (n - 2).factorial
  have hB_mul : B * (n - 1) = Q := by
    have := pred_fac_eq_pred2_mul n hn2
    exact this.symm
  have hb_end_le : ∀ (b : ℕ), b < B → b * (n - 1) + (n - 1) ≤ Q := fun b hb => by
    have := Nat.mul_le_mul_right (n - 1) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; omega
  have hrun2_iff : ∀ q : Fin (Q - 1), isBreak2 q ↔ (q.val + 1) % (n - 1) = 0 := by
    apply uniform_blocks_of_le (K := B) (L := n - 1) (by omega) hB_mul.symm isBreak2
      (by rw [hS3_eq_B2, hS3_eq]; omega)
    intro a b hab hb hno
    by_contra hgt
    have han_lt : a + (n - 1) < Q := by omega
    have hT : ∀ r (hr : r ≤ n - 1),
        blkStart ⟨a + r, by omega⟩ =
        (tStepPerm hn2)^[r] (blkStart ⟨a, by omega⟩) := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hstep : ¬isBreak2 ⟨a + r, by omega⟩ :=
          hno ⟨a + r, by omega⟩ (Nat.le_add_right a r) (by dsimp only; omega)
        have hstep_eq := hstep2_eq_T ⟨a + r, by omega⟩ hstep
        have hlhs : blkStart ⟨a + (r + 1), by omega⟩ =
            blkStart ⟨(⟨a + r, by omega⟩ : Fin (Q - 1)).val + 1, by dsimp only; omega⟩ := by
          congr 1
        rw [hlhs, hstep_eq, ih (by omega), Function.iterate_succ_apply']
    have hrep : blkStart ⟨a + (n - 1), han_lt⟩ = blkStart ⟨a, by omega⟩ := by
      rw [hT (n - 1) (le_refl _), tStepPerm_iter_pred]
    have := congrArg Fin.val (hblk_c1_inj (congrArg (c1Rep hn1) hrep)); simp at this; omega
  -- Define `orbStart b := blkStart (b * (n - 1))` for `b < B = (n - 2)!`
  let orbStart (b : Fin B) : Equiv.Perm (Fin n) :=
    blkStart ⟨b.val * (n - 1), by have := hb_end_le b.val b.isLt; omega⟩
  have horb_elem : ∀ (b : Fin B) (k : ℕ) (hk : k < n - 1),
      blkStart ⟨b.val * (n - 1) + k, by have := hb_end_le b.val b.isLt; omega⟩ =
        (tStepPerm hn2)^[k] (orbStart b) := by
    intro b k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hbe := hb_end_le b.val b.isLt
      have hnb : ¬isBreak2 ⟨b.val * (n - 1) + k, by omega⟩ := by
        rw [hrun2_iff]; dsimp only
        rw [show b.val * (n - 1) + k + 1 = b.val * (n - 1) + (k + 1) by omega,
            Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]; omega
      have hs := hstep2_eq_T ⟨b.val * (n - 1) + k, by omega⟩ hnb
      have hlhs : blkStart ⟨b.val * (n - 1) + (k + 1), by omega⟩ =
          blkStart ⟨(⟨b.val * (n - 1) + k, by omega⟩ : Fin (Q - 1)).val + 1, by dsimp only; omega⟩ := by
        congr 1
      rw [hlhs, hs, ih (by omega), Function.iterate_succ_apply']
  -- By induction on `b < B`, EVERY `orbStart b = (sig3BlockPerm hn)^[b] (orbStart 0)`!
  have horb_sig3 : ∀ (b : ℕ) (hb : b < B),
      orbStart ⟨b, hb⟩ = (sig3BlockPerm hn4)^[b] (orbStart ⟨0, Nat.factorial_pos _⟩) := by
    intro b; induction b with
    | zero => intro _; rfl
    | succ b ih =>
      intro hb
      have hbe := hb_end_le b (by omega)
      have hbe1 := hb_end_le (b + 1) hb
      let q_last : Fin (Q - 1) := ⟨b * (n - 1) + (n - 2), by
        rw [Nat.succ_mul] at hbe1; omega⟩
      let t_b : Fin (M - 1) := transIdx q_last
      have ht_w3 : isW3 t_b := by
        change isBreak2 q_last; rw [hrun2_iff]; dsimp [q_last]
        have hsum : b * (n - 1) + (n - 2) + 1 = (b + 1) * (n - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsum, Nat.mul_mod_left]
      have hcost3 : cost t_b = 3 := by
        dsimp [cost, seqCost']
        rcases ht_w3 with ⟨h1, h2r, h2w⟩
        have h1' : ¬(permAt ⟨t_b.val + 1, Nat.lt_sub_iff_add_lt.mp t_b.isLt⟩ =
            rot1Perm hn1 (permAt ⟨t_b.val, Nat.lt_of_lt_of_le t_b.isLt (Nat.sub_le _ _)⟩)) := h1
        simp [h1', h2r, h2w]
      have hgap3 : posAt ⟨t_b.val + 1, Nat.lt_sub_iff_add_lt.mp t_b.isLt⟩ =
          posAt ⟨t_b.val, Nat.lt_of_lt_of_le t_b.isLt (Nat.sub_le _ _)⟩ + 3 := by
        have hg := (hgap_eq_cost t_b).trans hcost3
        have hm := hpos_mono t_b; omega
      have hprev_eq : permAt ⟨t_b.val, Nat.lt_of_lt_of_le t_b.isLt (Nat.sub_le _ _)⟩ =
          rotEndPerm hn1 ((tStepPerm hn2)^[n - 2] (orbStart ⟨b, by omega⟩)) := by
        have h1 := hblk_end ⟨q_last.val, Nat.lt_of_lt_of_le q_last.isLt (Nat.sub_le _ _)⟩
        have h2 := horb_elem ⟨b, by omega⟩ (n - 2) (by omega)
        exact h1.trans (congrArg (rotEndPerm hn1) h2)
      have hnext_eq : permAt ⟨t_b.val + 1, Nat.lt_sub_iff_add_lt.mp t_b.isLt⟩ = orbStart ⟨b + 1, hb⟩ := by
        congr 1; apply Fin.ext; dsimp [t_b, transIdx, q_last]
        have h1 : b * (n - 1) + (n - 2) + 1 = (b + 1) * (n - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (b * (n - 1) + (n - 2)) * n + (n - 1) + 1 = (b * (n - 1) + (n - 2) + 1) * n := by
          calc (b * (n - 1) + (n - 2)) * n + (n - 1) + 1
              = (b * (n - 1) + (n - 2)) * n + n := by omega
            _ = (b * (n - 1) + (n - 2)) * n + 1 * n := by rw [Nat.one_mul]
            _ = (b * (n - 1) + (n - 2) + 1) * n := (Nat.add_mul _ _ _).symm
        rw [h2, h1]
      have hv1 := (hpos_valid (posAt ⟨t_b.val, Nat.lt_of_lt_of_le t_b.isLt (Nat.sub_le _ _)⟩) (List.getElem_mem _)).1
      have hv2 := (hpos_valid (posAt ⟨t_b.val + 1, Nat.lt_sub_iff_add_lt.mp t_b.isLt⟩) (List.getElem_mem _)).1
      have hw3 := window_step3_spec hn4 w hv1 hv2 hgap3 (hpermAt_win ⟨t_b.val, _⟩) (hpermAt_win ⟨t_b.val + 1, _⟩)
      rw [hprev_eq, hnext_eq] at hw3
      have hdisj : ∀ (k0 k1 : ℕ), k0 < n - 1 → k1 < n - 1 →
          c1Rep hn1 ((tStepPerm hn2)^[k0] (orbStart ⟨b, by omega⟩)) ≠
          c1Rep hn1 ((tStepPerm hn2)^[k1] (orbStart ⟨b + 1, hb⟩)) := by
        intro k0 k1 hk0 hk1 heq
        rw [← horb_elem ⟨b, by omega⟩ k0 hk0, ← horb_elem ⟨b + 1, hb⟩ k1 hk1] at heq
        have hv := congrArg Fin.val (hblk_c1_inj heq); dsimp only at hv
        rw [Nat.succ_mul] at hv; omega
      have hstep_sig3 : orbStart ⟨b + 1, hb⟩ = sig3BlockPerm hn4 (orbStart ⟨b, by omega⟩) :=
        w3_disjoint_forces_sig3Block hn4 hw3.1 hw3.2 hdisj
      rw [hstep_sig3, ih (by omega), Function.iterate_succ_apply']
  -- Final contradiction: for all `n ≥ 5`, `n - 2 < (n - 2)! = B`, so `orbStart (n - 2) = orbStart 0`!
  have hlt_B : n - 2 < B := nm2_lt_factorial n hn
  have hcoll : orbStart ⟨n - 2, hlt_B⟩ = orbStart ⟨0, Nat.factorial_pos _⟩ := by
    rw [horb_sig3 (n - 2) hlt_B, sig3BlockPerm_pow_nm2]
  have hv := congrArg Fin.val (hblk_c1_inj (congrArg (c1Rep hn1) hcoll))
  dsimp only at hv
  have hpos_prod : 0 < (n - 2) * (n - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Exact lower bound `S(5) ≥ 153` derived from `houston_universal_plus1`. -/
theorem exact_lb_n5 (w : List (Fin 5)) (hw : IsSuperperm 5 w) : 153 ≤ w.length := by
  have h := houston_universal_plus1 5 (by omega) w hw
  simpa [Nat.factorial] using h

/-- Exact determination `S(5) = 153` (combining `Superperm.Common.cert_n5_153` and `exact_lb_n5`). -/
theorem exact_S5_eq_153 :
    IsSuperperm 5 certWord5 ∧ certWord5.length = 153 ∧ ∀ w, IsSuperperm 5 w → 153 ≤ w.length :=
  ⟨cert_n5_153.1, cert_n5_153.2, exact_lb_n5⟩

/-- Exact minimal superpermutation lengths `S(1) = 1, S(2) = 3, S(3) = 9, S(4) = 33, S(5) = 153`
proved completely from first principles (`0 sorry`, `0 native_decide`, `0 custom axioms`). -/
theorem exact_small_values_n1_to_n5 :
    (IsSuperperm 1 certWord1 ∧ certWord1.length = 1 ∧ ∀ w, IsSuperperm 1 w → 1 ≤ w.length) ∧
    (IsSuperperm 2 certWord2 ∧ certWord2.length = 3 ∧ ∀ w, IsSuperperm 2 w → 3 ≤ w.length) ∧
    (IsSuperperm 3 certWord3 ∧ certWord3.length = 9 ∧ ∀ w, IsSuperperm 3 w → 9 ≤ w.length) ∧
    (IsSuperperm 4 certWord4 ∧ certWord4.length = 33 ∧ ∀ w, IsSuperperm 4 w → 33 ≤ w.length) ∧
    (IsSuperperm 5 certWord5 ∧ certWord5.length = 153 ∧ ∀ w, IsSuperperm 5 w → 153 ≤ w.length) :=
  ⟨exact_small_values_n1_to_n4.1,
   exact_small_values_n1_to_n4.2.1,
   exact_small_values_n1_to_n4.2.2.1,
   exact_small_values_n1_to_n4.2.2.2,
   exact_S5_eq_153⟩

end Superperm.SmallN
