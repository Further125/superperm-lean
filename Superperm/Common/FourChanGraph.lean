import Superperm.Common.FourChanPerm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# R9-D01 Module 2c-ii: FourChanGraph

Modular, opaque-lemma graph-connectivity and orbit-counting core of the universal
4chan (2011) lower bound: given any surjective sequence
`permAt : Fin M → Equiv.Perm (Fin n)` (`n ≥ 3`),
`n! + (n - 1)! + (n - 2)! - 3 ≤ ∑ t, cost t`.
-/

namespace Superperm.Common

private def isW1Step {n M : ℕ} (hn1 : 1 ≤ n) (permAt : Fin M → Equiv.Perm (Fin n))
    (t : Fin (M - 1)) : Prop :=
  permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
    rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)

private def isW2Step {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 ≤ n) (permAt : Fin M → Equiv.Perm (Fin n))
    (t : Fin (M - 1)) : Prop :=
  ¬isW1Step hn1 permAt t ∧
  (permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
      rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∨
   permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
      w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))

private def isWge3Step {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 ≤ n) (permAt : Fin M → Equiv.Perm (Fin n))
    (t : Fin (M - 1)) : Prop :=
  ¬isW1Step hn1 permAt t ∧ ¬isW2Step hn1 hn2 permAt t

private noncomputable def runStartAux {M : ℕ} (starts : Finset (Fin M)) :
    ∀ (k : ℕ), k < M → Fin M
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk => by
    classical
    exact if (⟨k + 1, hk⟩ : Fin M) ∈ starts then ⟨k + 1, hk⟩ else runStartAux starts k (by omega)

private theorem runStartAux_mem {M : ℕ} (starts : Finset (Fin M)) (hM : 0 < M)
    (h0 : (⟨0, hM⟩ : Fin M) ∈ starts) :
    ∀ (k : ℕ) (hk : k < M), runStartAux starts k hk ∈ starts
  | 0, hk => h0
  | k + 1, hk => by
    classical
    unfold runStartAux
    by_cases h : (⟨k + 1, hk⟩ : Fin M) ∈ starts
    · simp only [h, ite_true]
    · simp only [h, ite_false]; exact runStartAux_mem starts hM h0 k (by omega)

private theorem runStartAux_self {M : ℕ} (starts : Finset (Fin M)) (u : Fin M) (hu : u ∈ starts) :
    runStartAux starts u.val u.isLt = u := by
  classical
  rcases u with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k' => unfold runStartAux; simp only [hu, ite_true]

private theorem runStartAux_succ_not {M : ℕ} (starts : Finset (Fin M)) (k : ℕ) (hk : k + 1 < M)
    (h : (⟨k + 1, hk⟩ : Fin M) ∉ starts) :
    runStartAux starts (k + 1) hk = runStartAux starts k (by omega) := by
  classical
  conv_lhs => unfold runStartAux
  simp only [h, ite_false]

private theorem card_dup_eq {n M : ℕ} (permAt : Fin M → Equiv.Perm (Fin n))
    (hsurj : Function.Surjective permAt) :
    letI : DecidablePred (fun i : Fin M => ¬∀ j : Fin M, permAt j = permAt i → i.val ≤ j.val) :=
      Classical.decPred _
    (Finset.univ.filter (fun i : Fin M => ¬∀ j : Fin M, permAt j = permAt i → i.val ≤ j.val)).card =
      M - n.factorial := by
  classical
  let isFirstIdx (i : Fin M) : Prop := ∀ j : Fin M, permAt j = permAt i → i.val ≤ j.val
  let firstSet := Finset.univ.filter isFirstIdx
  let dupSet := Finset.univ.filter (fun i : Fin M => ¬isFirstIdx i)
  have hfirst_card : firstSet.card = n.factorial := by
    have hbij : firstSet.image permAt = Finset.univ := by
      ext σ; simp only [Finset.mem_image, firstSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _
        have hex : ∃ k : ℕ, ∃ hk : k < M, permAt ⟨k, hk⟩ = σ := by
          rcases hsurj σ with ⟨j, hj⟩; exact ⟨j.val, j.isLt, hj⟩
        let m0 := Nat.find hex
        have hm0 := Nat.find_spec hex
        refine ⟨⟨m0, hm0.1⟩, fun j hj => Nat.find_min' hex ⟨j.isLt, hj.trans hm0.2⟩, hm0.2⟩
    have hinj : Set.InjOn permAt firstSet := by
      intro a ha b hb hab
      exact Fin.ext (le_antisymm ((Finset.mem_filter.mp ha).2 b hab.symm)
        ((Finset.mem_filter.mp hb).2 a hab))
    rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
  have hdisj : Disjoint firstSet dupSet :=
    Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
  have hunion : firstSet ∪ dupSet = Finset.univ := by
    ext i; simp only [Finset.mem_union, firstSet, dupSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em (isFirstIdx i)
  have hpart := (Finset.card_union_of_disjoint hdisj).symm
  rw [hunion, hfirst_card, Finset.card_univ, Fintype.card_fin] at hpart
  have hdup_eq : dupSet.card = M - n.factorial := by omega
  convert hdup_eq

private theorem card_C2_le {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 ≤ n)
    (permAt : Fin M → Equiv.Perm (Fin n))
    (hsurj : Function.Surjective permAt)
    (starts : Finset (Fin M))
    (hnonstart_prev : ∀ m : Fin M, m ∉ starts →
      0 < m.val ∧ permAt m = rot1Perm hn1 (permAt ⟨m.val - 1, by omega⟩)) :
    letI : DecidablePred (fun t : Fin (M - 1) =>
      isW2Step hn1 hn2 permAt t ∧
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
      ∀ u ∈ starts, permAt u ≠
        rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)) :=
      Classical.decPred _
    (Finset.univ.filter (fun t : Fin (M - 1) =>
      isW2Step hn1 hn2 permAt t ∧
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
      ∀ u ∈ starts, permAt u ≠
        rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))).card ≤
      M - n.factorial := by
  classical
  let isFirstIdx (i : Fin M) : Prop := ∀ j : Fin M, permAt j = permAt i → i.val ≤ j.val
  let dupSet := Finset.univ.filter (fun i : Fin M => ¬isFirstIdx i)
  have hdup_card : dupSet.card = M - n.factorial := by
    convert card_dup_eq permAt hsurj
  let isCaseC2 (t : Fin (M - 1)) : Prop :=
    isW2Step hn1 hn2 permAt t ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
      w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    ∀ u ∈ starts, permAt u ≠
      rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
  let C2Set := Finset.univ.filter isCaseC2
  let witness (t : Fin (M - 1)) (ht : t ∈ C2Set) : Fin M :=
    if isFirstIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ then
      let y := rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
      let m := Classical.choose (hsurj y)
      ⟨m.val - 1, by
        have hm_ns : m ∉ starts := fun hms =>
          (Finset.mem_filter.mp ht).2.2.2 m hms (Classical.choose_spec (hsurj y))
        have := (hnonstart_prev m hm_ns).1; omega⟩
    else ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩
  have hw_pos : ∀ t (ht : t ∈ C2Set)
      (hf : isFirstIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩),
      (witness t ht).val =
        (Classical.choose (hsurj (rot1Perm hn1
          (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)))).val - 1 := by
    intro t ht hf; dsimp only [witness]; rw [ite_eq_left hf]
  have hw_neg : ∀ t (ht : t ∈ C2Set)
      (hf : ¬isFirstIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩),
      witness t ht = ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
    intro t ht hf; dsimp only [witness]; rw [ite_eq_right hf]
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
      have hw_eq : witness t ht = ⟨m.val - 1, by omega⟩ :=
        Fin.ext (hw_pos t ht hfst)
      have hprev_eq : permAt (witness t ht) =
          permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
        rw [hw_eq]
        have h1 : rotEndPerm hn1 (rot1Perm hn1 (permAt ⟨m.val - 1, by omega⟩)) =
            rotEndPerm hn1 y := by rw [← hm_rot, hm_eq]
        rw [rotEndPerm_rot1Perm] at h1
        dsimp only [y] at h1
        rwa [rotEndPerm_rot1Perm] at h1
      have hm_ne_t : m.val - 1 ≠ t.val := by
        intro heq
        have : isW1Step hn1 permAt t := by
          unfold isW1Step
          have hmeq : m = ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [← hmeq, hm_eq]
        exact (Finset.mem_filter.mp ht).2.1.1 this
      have hnotf : ¬isFirstIdx (witness t ht) := by
        intro hf
        have h1 := hf ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ hprev_eq.symm
        have h2 := hfst (witness t ht) hprev_eq
        have hwv : (witness t ht).val = m.val - 1 := congrArg Fin.val hw_eq
        exact hm_ne_t (le_antisymm (hwv ▸ h1) (hwv ▸ h2))
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotf⟩, hprev_eq⟩
    · rw [hw_neg t ht hfst]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩, rfl⟩
  let wfun : C2Set → dupSet := fun x => ⟨witness x.val x.property, (hw_spec x.val x.property).1⟩
  have hw_inj : Function.Injective wfun := by
    intro x y hxy
    apply Subtype.ext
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
      rcases hnonstart_prev m hm_ns with ⟨hm0, hm_rot⟩
      have hy_val : y.val.val = m.val - 1 :=
        (congrArg Fin.val (heq_w.trans (hw_neg y.val y.property hy))).symm.trans
          (hw_pos x.val x.property hx)
      have hy_w1 : isW1Step hn1 permAt y.val := by
        unfold isW1Step
        have h1 : (⟨y.val.val + 1, Nat.lt_sub_iff_add_lt.mp y.val.isLt⟩ : Fin M) = m :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨y.val.val, hylt⟩ : Fin M) = ⟨m.val - 1, by omega⟩ := Fin.ext hy_val
        rw [h1, h2]; exact hm_rot
      exact absurd hy_w1 (Finset.mem_filter.mp y.property).2.1.1
    · let m := Classical.choose (hsurj (rot1Perm hn1 (permAt ⟨y.val.val, hylt⟩)))
      have hm_eq := Classical.choose_spec (hsurj (rot1Perm hn1 (permAt ⟨y.val.val, hylt⟩)))
      have hm_ns : m ∉ starts := fun hms => (Finset.mem_filter.mp y.property).2.2.2 m hms hm_eq
      rcases hnonstart_prev m hm_ns with ⟨hm0, hm_rot⟩
      have hx_val : x.val.val = m.val - 1 :=
        (congrArg Fin.val ((hw_neg x.val x.property hx).symm.trans heq_w)).trans
          (hw_pos y.val y.property hy)
      have hx_w1 : isW1Step hn1 permAt x.val := by
        unfold isW1Step
        have h1 : (⟨x.val.val + 1, Nat.lt_sub_iff_add_lt.mp x.val.isLt⟩ : Fin M) = m :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨x.val.val, hxlt⟩ : Fin M) = ⟨m.val - 1, by omega⟩ := Fin.ext hx_val
        rw [h1, h2]; exact hm_rot
      exact absurd hx_w1 (Finset.mem_filter.mp x.property).2.1.1
    · have hv : x.val.val = y.val.val :=
        congrArg (Fin.val (n := M)) ((hw_neg x.val x.property hx).symm.trans
          (heq_w.trans (hw_neg y.val y.property hy)))
      exact Fin.ext hv
  have hcard := Fintype.card_le_of_injective wfun hw_inj
  simp only [Fintype.card_coe, hdup_card] at hcard
  convert hcard

private theorem card_C_used_le {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 ≤ n) (hM_pos : 0 < M)
    (permAt : Fin M → Equiv.Perm (Fin n)) (hsurj : Function.Surjective permAt)
    (starts : Finset (Fin M)) (h0_mem : (⟨0, hM_pos⟩ : Fin M) ∈ starts)
    (hstarts_mem_iff : ∀ (k : ℕ) (hk : k + 1 < M),
      (⟨k + 1, hk⟩ : Fin M) ∈ starts ↔ ¬isW1Step hn1 permAt ⟨k, by omega⟩)
    (hstarts_cov : starts.image (fun u => c1Rep hn1 (permAt u)) =
      Finset.univ.image (c1Rep hn1)) :
    letI : DecidablePred (isWge3Step hn1 hn2 permAt) := Classical.decPred _
    (starts.image (fun u => tOrbRep hn2 (permAt u))).card ≤
      1 + (Finset.univ.filter (isWge3Step hn1 hn2 permAt)).card +
      (starts.card - (n - 1).factorial) + (M - n.factorial) := by
  classical
  let all1C := Finset.univ.image (c1Rep hn1)
  let S3 := Finset.univ.filter (isWge3Step hn1 hn2 permAt)
  let orbOf (u : Fin M) := tOrbRep hn2 (permAt u)
  let c1Of (u : Fin M) := c1Rep hn1 (permAt u)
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
      have := congrArg c1Of hxy
      rwa [hbase_c1 x.val x.property, hbase_c1 y.val y.property] at this
  let nonBase := starts \ baseSet
  have hnonBase_card : nonBase.card = starts.card - (n - 1).factorial := by
    have := Finset.card_sdiff_add_card_eq_card hbase_sub
    rw [hbase_card] at this
    exact Nat.eq_sub_of_add_eq this
  let E_split : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    nonBase.toList.map (fun u =>
      (orbOf (baseRun (c1Of u) (Finset.mem_image.mpr ⟨permAt u, Finset.mem_univ _, rfl⟩)),
       orbOf u))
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
      unfold isW1Step
      have heq : (⟨m.val - 1 + 1, Nat.lt_sub_iff_add_lt.mp (by omega)⟩ : Fin M) = m :=
        Fin.ext (by dsimp only; omega)
      rwa [heq])
    have heq : (⟨m.val - 1 + 1, hk⟩ : Fin M) = m := Fin.ext (by dsimp only; omega)
    exact hm (heq ▸ hmem)
  let isCaseC2 (t : Fin (M - 1)) : Prop :=
    isW2Step hn1 hn2 permAt t ∧
    permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
      w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∧
    ∀ u ∈ starts, permAt u ≠
      rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
  let C2Set := Finset.univ.filter isCaseC2
  have hC2_le : C2Set.card ≤ M - n.factorial := by
    convert card_C2_le hn1 hn2 permAt hsurj starts hnonstart_prev
  let E_rev : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    C2Set.toList.map (fun t =>
      (orbOf (runStartAux starts t.val (Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))),
       orbOf ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩))
  have hE_rev_len : E_rev.length ≤ M - n.factorial := by
    simp [E_rev, Finset.length_toList]; exact hC2_le
  let E := E_split ++ E_rev
  let seeds : List (Equiv.Perm (Fin n)) :=
    orbOf ⟨0, hM_pos⟩ :: S3.toList.map (fun t => orbOf ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩)
  have hseeds_len : seeds.length = 1 + S3.card := by
    simp [seeds, Finset.length_toList, Nat.add_comm]
  have hrunStart_c1 : ∀ (k : ℕ) (hk : k < M),
      c1Of ⟨k, hk⟩ = c1Of (runStartAux starts k hk) := by
    intro k; induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      by_cases h : (⟨k + 1, hk⟩ : Fin M) ∈ starts
      · rw [runStartAux_self starts ⟨k + 1, hk⟩ h]
      · rw [runStartAux_succ_not starts k hk h]
        have h1 : isW1Step hn1 permAt ⟨k, by omega⟩ := by
          by_contra hnot; exact h ((hstarts_mem_iff k hk).mpr hnot)
        change c1Rep hn1 (permAt ⟨k + 1, hk⟩) = _
        have hp : permAt ⟨k + 1, hk⟩ = rot1Perm hn1 (permAt ⟨k, by omega⟩) := h1
        rw [hp, c1Rep_rot1Perm]; exact ih (by omega)
  have hstar_edge : ∀ u ∈ starts, ∀ hO : c1Of u ∈ all1C,
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E)
        (orbOf (baseRun (c1Of u) hO)) (orbOf u) := by
    intro u hu hO
    by_cases hb : u ∈ baseSet
    · rcases Finset.mem_image.mp hb with ⟨x, _, rfl⟩
      have hx := hbase_c1 x.val x.property
      have hbeq : baseRun (c1Of (baseRun x.val x.property)) hO = baseRun x.val x.property := by
        simp only [hx]
      rw [hbeq]
    · have hmem : (orbOf (baseRun (c1Of u) hO), orbOf u) ∈ E_split :=
        List.mem_map.mpr ⟨u, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hu, hb⟩), rfl⟩
      exact Relation.ReflTransGen.single (Or.inl (List.mem_append_left _ hmem))
  have hsame_c1 : ∀ u1 u2, u1 ∈ starts → u2 ∈ starts → c1Of u1 = c1Of u2 →
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (orbOf u1) (orbOf u2) := by
    intro u1 u2 hu1 hu2 hc
    have hO1 : c1Of u1 ∈ all1C := Finset.mem_image.mpr ⟨permAt u1, Finset.mem_univ _, rfl⟩
    have hO2 : c1Of u2 ∈ all1C := Finset.mem_image.mpr ⟨permAt u2, Finset.mem_univ _, rfl⟩
    have p1 := hstar_edge u1 hu1 hO1
    have p2 := hstar_edge u2 hu2 hO2
    have heq_b : baseRun (c1Of u1) hO1 = baseRun (c1Of u2) hO2 := by simp only [hc]
    rw [heq_b] at p1
    have hsym : ∀ {a b}, Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) a b →
        Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) b a := by
      intro a b h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
    exact (hsym p1).trans p2
  have hind : ∀ (k : ℕ) (hk : k < M),
      ∃ s ∈ seeds, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E)
        s (orbOf (runStartAux starts k hk)) := by
    intro k; induction k with
    | zero =>
      intro hk
      exact ⟨orbOf ⟨0, hM_pos⟩, List.mem_cons_self, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro hk
      by_cases h1 : isW1Step hn1 permAt ⟨k, by omega⟩
      · have hns : (⟨k + 1, hk⟩ : Fin M) ∉ starts := fun h =>
          ((hstarts_mem_iff k hk).mp h) h1
        rw [runStartAux_succ_not starts k hk hns]
        exact ih (by omega)
      · have hst : (⟨k + 1, hk⟩ : Fin M) ∈ starts := (hstarts_mem_iff k hk).mpr h1
        rw [runStartAux_self starts ⟨k + 1, hk⟩ hst]
        by_cases h2 : isW2Step hn1 hn2 permAt ⟨k, by omega⟩
        · rcases ih (by omega) with ⟨s, hs, hsp⟩
          refine ⟨s, hs, ?_⟩
          rcases h2.2 with hrot2 | hw2
          · have hc : c1Of (runStartAux starts k (by omega)) = c1Of ⟨k + 1, hk⟩ := by
              rw [← hrunStart_c1 k (by omega)]
              change c1Rep hn1 (permAt ⟨k, by omega⟩) = c1Rep hn1 (permAt ⟨k + 1, hk⟩)
              rw [hrot2, c1Rep_rot2Perm]
            exact hsp.trans (hsame_c1 _ _ (runStartAux_mem starts hM_pos h0_mem k (by omega)) hst hc)
          · by_cases hc1 : ∃ u ∈ starts, permAt u = rot1Perm hn1 (permAt ⟨k, by omega⟩)
            · rcases hc1 with ⟨u, hu, hequ⟩
              have hc_prev : c1Of (runStartAux starts k (by omega)) = c1Of u := by
                rw [← hrunStart_c1 k (by omega)]
                change c1Rep hn1 (permAt ⟨k, by omega⟩) = c1Rep hn1 (permAt u)
                rw [hequ, c1Rep_rot1Perm]
              have horb_eq : orbOf u = orbOf ⟨k + 1, hk⟩ := by
                change tOrbRep hn2 (permAt u) = tOrbRep hn2 (permAt ⟨k + 1, hk⟩)
                rw [hequ, hw2, tOrbRep_w2Perm_eq_rot1]
              exact hsp.trans ((hsame_c1 _ _ (runStartAux_mem starts hM_pos h0_mem k (by omega)) hu hc_prev).trans
                (by rw [horb_eq]))
            · have hc2 : (⟨k, by omega⟩ : Fin (M - 1)) ∈ C2Set :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hw2,
                  fun u hu heq => hc1 ⟨u, hu, heq⟩⟩
              have hedge : (orbOf (runStartAux starts k (by omega)), orbOf ⟨k + 1, hk⟩) ∈ E :=
                List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hc2, rfl⟩)
              exact hsp.trans (Relation.ReflTransGen.single (Or.inl hedge))
        · have h3 : (⟨k, by omega⟩ : Fin (M - 1)) ∈ S3 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          exact ⟨orbOf ⟨k + 1, hk⟩,
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr h3, rfl⟩),
            Relation.ReflTransGen.refl⟩
  have hreach := reachable_card_le (starts.image orbOf) seeds E (fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have h := hind u.val u.isLt
    rwa [runStartAux_self starts u hu] at h)
  rw [hseeds_len, List.length_append, hE_split_len] at hreach
  have hfin := le_trans hreach (Nat.add_le_add_left (Nat.add_le_add_left hE_rev_len _) _)
  have : 1 + S3.card + (starts.card - (n - 1).factorial + (M - n.factorial)) =
      1 + S3.card + (starts.card - (n - 1).factorial) + (M - n.factorial) := by omega
  rw [this] at hfin
  convert hfin

/-- Universal 4chan (2011) lower bound on any surjective permutation sequence with
transition costs `1` (on `rot1`), `2` (on `rot2` or `w2`), and `3` (otherwise). -/
theorem lb_4chan_of_perm_seq {n M : ℕ} (hn : 3 ≤ n) (permAt : Fin M → Equiv.Perm (Fin n))
    (hsurj : Function.Surjective permAt) :
    let hn1 : 1 ≤ n := by omega
    let hn2 : 2 ≤ n := by omega
    let isW1 (t : Fin (M - 1)) : Prop :=
      permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
    let isW2 (t : Fin (M - 1)) : Prop :=
      ¬isW1 t ∧
      (permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
          rot2Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) ∨
       permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
          w2Perm hn2 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩))
    ∀ (cost : Fin (M - 1) → ℕ),
      (∀ t, cost t = by classical exact if isW1 t then 1 else if isW2 t then 2 else 3) →
      n.factorial + (n - 1).factorial + (n - 2).factorial - 3 ≤ ∑ t : Fin (M - 1), cost t := by
  classical
  intro hn1 hn2 isW1 isW2 cost hcost_eq
  have hM_ge_fac : n.factorial ≤ M := by
    have := Fintype.card_le_of_surjective permAt hsurj
    simpa [Fintype.card_perm, Fintype.card_fin] using this
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.factorial_pos n) hM_ge_fac
  let S3 := Finset.univ.filter (isWge3Step hn1 hn2 permAt)
  let Sbreak := Finset.univ.filter (fun t => ¬isW1Step hn1 permAt t)
  have hcost_decomp : ∑ t : Fin (M - 1), cost t = (M - 1) + Sbreak.card + S3.card := by
    have hpt : ∀ t : Fin (M - 1),
        cost t = 1 + (if ¬isW1Step hn1 permAt t then 1 else 0) +
          (if isWge3Step hn1 hn2 permAt t then 1 else 0) := by
      intro t; rw [hcost_eq t]
      by_cases h1 : isW1Step hn1 permAt t
      · have h1' : isW1 t := h1
        simp [h1', h1, isWge3Step]
      · have h1' : ¬isW1 t := h1
        by_cases h2 : isW2Step hn1 hn2 permAt t
        · have h2' : isW2 t := h2
          simp [h1', h2', h1, h2, isWge3Step]
        · have h2' : ¬isW2 t := h2
          simp [h1', h2', h1, h2, isWge3Step]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsb : ∑ x : Fin (M - 1), (if ¬isW1Step hn1 permAt x then 1 else 0) = Sbreak.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hs3 : ∑ x : Fin (M - 1), (if isWge3Step hn1 hn2 permAt x then 1 else 0) = S3.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsb, hs3, Finset.sum_const, Finset.card_fin]
    simp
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
      (⟨k + 1, hk⟩ : Fin M) ∈ starts ↔ ¬isW1Step hn1 permAt ⟨k, by omega⟩ := by
    intro k hk; constructor
    · intro h
      rcases Finset.mem_insert.mp h with h0 | hi
      · have := congrArg Fin.val h0; simp at this
      · rcases Finset.mem_image.mp hi with ⟨t, ht, hte⟩
        have htf : t = ⟨k, by omega⟩ := Fin.ext (Nat.succ.inj (congrArg Fin.val hte))
        exact htf ▸ (Finset.mem_filter.mp ht).2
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
          by_cases h1 : isW1Step hn1 permAt ⟨k, by omega⟩
          · rcases ih (by omega) with ⟨u, hu, heq⟩
            refine ⟨u, hu, ?_⟩
            have hp : permAt ⟨k + 1, hk⟩ = rot1Perm hn1 (permAt ⟨k, by omega⟩) := h1
            rw [hp, c1Rep_rot1Perm, heq]
          · exact ⟨⟨k + 1, hk⟩, (hstarts_mem_iff k hk).mpr h1, rfl⟩
      rcases haux i.val i.isLt with ⟨u, hu, heq⟩
      exact ⟨u, hu, heq.symm⟩
  have hstarts_ge : (n - 1).factorial ≤ starts.card := by
    have := Finset.card_image_le (f := fun u => c1Rep hn1 (permAt u)) (s := starts)
    rwa [hstarts_cov, card_c1Rep_image hn1] at this
  have hC_card_le : (starts.image (fun u => tOrbRep hn2 (permAt u))).card ≤
      1 + S3.card + (starts.card - (n - 1).factorial) + (M - n.factorial) := by
    convert card_C_used_le hn1 hn2 hM_pos permAt hsurj starts
      (Finset.mem_insert_self _ _) hstarts_mem_iff hstarts_cov
  have hC_ge : (n - 2).factorial ≤ (starts.image (fun u => tOrbRep hn2 (permAt u))).card := by
    let C_used := starts.image (fun u => tOrbRep hn2 (permAt u))
    have hsub : Finset.univ.image (c1Rep hn1) ⊆ C_used.biUnion (fun C =>
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => tOrbRep hn2 σ = C)).image
          (c1Rep hn1)) := by
      intro O hO; rw [← hstarts_cov] at hO
      rcases Finset.mem_image.mp hO with ⟨u, hu, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨tOrbRep hn2 (permAt u), Finset.mem_image.mpr ⟨u, hu, rfl⟩,
        Finset.mem_image.mpr ⟨permAt u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    have hall_le : (n - 1).factorial ≤ (n - 1) * C_used.card :=
      le_trans (le_trans ((card_c1Rep_image hn1).symm.le.trans (Finset.card_le_card hsub))
        Finset.card_biUnion_le)
        (le_trans (Finset.sum_le_sum (fun C _ => card_c1Rep_in_tOrb_le hn2 C))
          (by simp [Finset.sum_const, Nat.mul_comm]))
    have hfac_eq : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      cases n with
      | zero => exact absurd hn (by decide)
      | succ m =>
        cases m with
        | zero => exact absurd hn (by decide)
        | succ k => simp [Nat.factorial_succ]
    rw [hfac_eq] at hall_le
    exact Nat.le_of_mul_le_mul_left hall_le (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn))
  rw [hcost_decomp]
  have hf1 : 1 ≤ (n - 1).factorial := Nat.factorial_pos _
  have hf2 : 1 ≤ (n - 2).factorial := Nat.factorial_pos _
  omega

end Superperm.Common
