import Superperm.Common.SuperpermCore
import Superperm.Common.FourChanGraph

/-!
# R9-D01 Module 2c-iii: FourChanLB

First-principles universal proof of the 4chan (2011) lower bound
`∀ n ≥ 2, ∀ w : List (Fin n), IsSuperperm n w → n! + (n - 1)! + (n - 2)! + n - 3 ≤ w.length`,
yielding exact minimal lengths `S(1) = 1`, `S(2) = 3`, `S(3) = 9`, `S(4) = 33`.
-/

namespace Superperm.Common

private theorem windowAt_eq_permList_getElem {n : ℕ} {w : List (Fin n)} {p : ℕ}
    {σ : Equiv.Perm (Fin n)} (hp : p + n ≤ w.length) (h : windowAt n w p = permList σ)
    (j : ℕ) (hj : j < n) :
    w[p + j]'(by omega) = σ ⟨j, hj⟩ := by
  have hjw : j < (windowAt n w p).length := by rw [windowAt_length hp]; exact hj
  have h1 : (windowAt n w p)[j]'hjw = w[p + j]'(by omega) := by
    simp [windowAt, List.getElem_take, List.getElem_drop]
  have h2 : (windowAt n w p)[j]'hjw = (permList σ)[j]'(by rw [permList_length]; exact hj) := by
    simp [h]
  exact h1.symm.trans (h2.trans (by simp [permList, List.getElem_ofFn]))

/-- If two valid length-`n` windows at `p1 < p2` have `p2 - p1 = 1`, then `σ2 = rot1 σ1`. -/
theorem window_step1_eq_rot1 {n : ℕ} (hn : 1 ≤ n) (w : List (Fin n))
    {p1 p2 : ℕ} (hp1 : p1 + n ≤ w.length) (hp2 : p2 + n ≤ w.length)
    (hd : p2 = p1 + 1)
    {σ1 σ2 : Equiv.Perm (Fin n)}
    (h1 : windowAt n w p1 = permList σ1) (h2 : windowAt n w p2 = permList σ2) :
    σ2 = rot1Perm hn σ1 := by
  ext i
  rw [rot1Perm_apply_val]
  by_cases hi : i.val < n - 1
  · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hL := windowAt_eq_permList_getElem hp2 h2 i.val i.isLt
    have hR := windowAt_eq_permList_getElem hp1 h1 (i.val + 1) (by omega)
    have hw : w[p2 + i.val]'(by omega) = w[p1 + (i.val + 1)]'(by omega) := by congr 1; omega
    have hval : σ2 i = σ1 ⟨i.val + 1, by omega⟩ := hL.symm.trans (hw.trans hR)
    have hfin : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext hmod
    rw [hfin, hval]
  · have hin : i.val = n - 1 := by have := i.isLt; omega
    have hmod : (i.val + 1) % n = 0 := by rw [hin, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hfin : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rw [hfin]
    by_contra hne
    have hne_fin : σ2 i ≠ σ1 ⟨0, by omega⟩ := fun h => hne (congrArg Fin.val h)
    let k := σ1.symm (σ2 i)
    have hk_ne0 : k.val ≠ 0 := by
      intro h0
      have : k = ⟨0, by omega⟩ := Fin.ext h0
      exact hne_fin (by have := congrArg σ1 this; simpa [k] using this)
    have hlt : k.val - 1 < n - 1 := by have := k.isLt; omega
    have hL := windowAt_eq_permList_getElem hp2 h2 (k.val - 1) (by omega)
    have hR := windowAt_eq_permList_getElem hp1 h1 k.val k.isLt
    have hw : w[p2 + (k.val - 1)]'(by omega) = w[p1 + k.val]'(by omega) := by congr 1; omega
    have hσ2_eq : σ2 ⟨k.val - 1, by omega⟩ = σ2 i := by
      simpa [k] using hL.symm.trans (hw.trans hR)
    have := congrArg Fin.val (σ2.injective hσ2_eq)
    simp at this; omega

/-- If two valid length-`n` windows at `p1 < p2` have `p2 - p1 = 2`, then
`σ2 = rot2 σ1 ∨ σ2 = w2 σ1`. -/
theorem window_step2_eq_rot2_or_w2 {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n))
    {p1 p2 : ℕ} (hp1 : p1 + n ≤ w.length) (hp2 : p2 + n ≤ w.length)
    (hd : p2 = p1 + 2)
    {σ1 σ2 : Equiv.Perm (Fin n)}
    (h1 : windowAt n w p1 = permList σ1) (h2 : windowAt n w p2 = permList σ2) :
    σ2 = rot2Perm (by omega) σ1 ∨ σ2 = w2Perm hn σ1 := by
  have hagree : ∀ (j : Fin n) (hj : j.val < n - 2), σ2 j = σ1 ⟨j.val + 2, by omega⟩ := by
    intro j hj
    have hL := windowAt_eq_permList_getElem hp2 h2 j.val j.isLt
    have hR := windowAt_eq_permList_getElem hp1 h1 (j.val + 2) (by omega)
    have hw : w[p2 + j.val]'(by omega) = w[p1 + (j.val + 2)]'(by omega) := by congr 1; omega
    exact hL.symm.trans (hw.trans hR)
  have hmem01 : ∀ j : Fin n, n - 2 ≤ j.val →
      σ2 j = σ1 ⟨0, by omega⟩ ∨ σ2 j = σ1 ⟨1, by omega⟩ := by
    intro j hj
    let k := σ1.symm (σ2 j)
    by_cases hk : k.val < 2
    · have hk01 : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk01 with h0 | h1k
      · left; have : k = ⟨0, by omega⟩ := Fin.ext h0; have := congrArg σ1 this; simpa [k] using this
      · right; have : k = ⟨1, by omega⟩ := Fin.ext h1k; have := congrArg σ1 this; simpa [k] using this
    · have hlt : k.val - 2 < n - 2 := by have := k.isLt; omega
      have hbad := hagree ⟨k.val - 2, by omega⟩ hlt
      have : (⟨k.val - 2 + 2, by have := k.isLt; omega⟩ : Fin n) = k :=
        Fin.ext (show k.val - 2 + 2 = k.val by omega)
      rw [this] at hbad
      have : σ2 ⟨k.val - 2, by omega⟩ = σ2 j := by simpa [k] using hbad
      have := congrArg Fin.val (σ2.injective this)
      simp at this; omega
  have hrot2_lt : ∀ (j : Fin n) (hj : j.val < n - 2),
      rot2Perm (by omega) σ1 j = σ1 ⟨j.val + 2, by omega⟩ := by
    intro j hj
    simp only [rot2Perm, rot1Perm_apply_val]
    congr 1; ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n), Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < n)]
  have hrot2_m2 : rot2Perm (by omega) σ1 ⟨n - 2, by omega⟩ = σ1 ⟨0, by omega⟩ := by
    simp only [rot2Perm, rot1Perm_apply_val]; congr 1; ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega : n - 2 + 1 < n), show n - 2 + 1 + 1 = n by omega, Nat.mod_self]
  have hrot2_m1 : rot2Perm (by omega) σ1 ⟨n - 1, by omega⟩ = σ1 ⟨1, by omega⟩ := by
    simp only [rot2Perm, rot1Perm_apply_val]; congr 1; ext; dsimp only
    rw [show n - 1 + 1 = n by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hw2_lt : ∀ (j : Fin n) (hj : j.val < n - 2),
      w2Perm hn σ1 j = σ1 ⟨j.val + 2, by omega⟩ := by
    intro j hj
    change σ1 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      (finRot n (by omega) (finRot n (by omega) j))) = _
    have hrot_eq : finRot n (by omega) (finRot n (by omega) j) = ⟨j.val + 2, by omega⟩ := by
      ext; simp only [finRot_apply_val]
      rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n),
          Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < n)]
    rw [hrot_eq, Equiv.swap_apply_of_ne_of_ne]
    · intro he; have hv := congrArg Fin.val he; simp at hv
    · intro he; have hv := congrArg Fin.val he; simp at hv
  have hw2_m2 : w2Perm hn σ1 ⟨n - 2, by omega⟩ = σ1 ⟨1, by omega⟩ := by
    change σ1 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      (finRot n (by omega) (finRot n (by omega) ⟨n - 2, by omega⟩))) = _
    have h0 : finRot n (by omega) (finRot n (by omega) ⟨n - 2, by omega⟩) = ⟨0, by omega⟩ := by
      ext; simp only [finRot_apply_val]
      rw [Nat.mod_eq_of_lt (by omega : n - 2 + 1 < n), show n - 2 + 1 + 1 = n by omega, Nat.mod_self]
    rw [h0, Equiv.swap_apply_left]
  have hw2_m1 : w2Perm hn σ1 ⟨n - 1, by omega⟩ = σ1 ⟨0, by omega⟩ := by
    change σ1 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      (finRot n (by omega) (finRot n (by omega) ⟨n - 1, by omega⟩))) = _
    have h1' : finRot n (by omega) (finRot n (by omega) ⟨n - 1, by omega⟩) = ⟨1, by omega⟩ := by
      ext; simp only [finRot_apply_val]
      rw [show n - 1 + 1 = n by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [h1', Equiv.swap_apply_right]
  have hm2 := hmem01 ⟨n - 2, by omega⟩ (le_refl _)
  have hm1 := hmem01 ⟨n - 1, by omega⟩ (show n - 2 ≤ n - 1 by omega)
  have hne_last : σ2 ⟨n - 2, by omega⟩ ≠ σ2 ⟨n - 1, by omega⟩ := by
    intro he; have hv : n - 2 = n - 1 := congrArg Fin.val (σ2.injective he); omega
  rcases hm2 with h20 | h21
  · rcases hm1 with h10 | h11
    · exact absurd (h20.trans h10.symm) hne_last
    · left; ext j
      by_cases hj : j.val < n - 2
      · rw [hagree j hj, hrot2_lt j hj]
      · by_cases h : j.val = n - 2
        · have hj2 : j = ⟨n - 2, by omega⟩ := Fin.ext h
          rw [hj2, h20, hrot2_m2]
        · have hj1 : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
          rw [hj1, h11, hrot2_m1]
  · rcases hm1 with h10 | h11
    · right; ext j
      by_cases hj : j.val < n - 2
      · rw [hagree j hj, hw2_lt j hj]
      · by_cases h : j.val = n - 2
        · have hj2 : j = ⟨n - 2, by omega⟩ := Fin.ext h
          rw [hj2, h21, hw2_m2]
        · have hj1 : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
          rw [hj1, h10, hw2_m1]
    · exact absurd (h21.trans h11.symm) hne_last

private theorem nodupBool_eq_true_of_nodup {n : ℕ} :
    ∀ (l : List (Fin n)), l.Nodup → nodupBool l = true
  | [], _ => rfl
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, hrest⟩
    simp [nodupBool, nodupBool_eq_true_of_nodup rest hrest, List.any_eq_false]
    intro b hb heq; exact hnot (by rwa [Fin.ext heq])

private theorem list_pairwise_succ_lt {l : List ℕ} (h : l.Pairwise (· < ·))
    (t : Fin (l.length - 1)) :
    l[t.val]'(Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)) <
    l[t.val + 1]'(Nat.lt_sub_iff_add_lt.mp t.isLt) :=
  List.pairwise_iff_getElem.mp h t.val (t.val + 1)
    (Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))
    (Nat.lt_sub_iff_add_lt.mp t.isLt)
    (Nat.lt_succ_self t.val)

private noncomputable def seqCost {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 ≤ n)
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

private theorem sum_diff_telescope {M : ℕ} (f : Fin M → ℕ)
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
      ∑ i ∈ Finset.range (M - 1), (g (i + 1) - g i) := by
    refine Finset.sum_bij (fun t _ => t.val)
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
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have hle0 : ∀ j, j < M → g 0 ≤ g j := by
        intro j; induction j with
        | zero => intro _; exact le_refl _
        | succ j' ihj =>
          intro hj'
          have h1 : j' < M := by omega
          have hm : g j' < g (j' + 1) := by
            simp only [g, h1, hj', dite_true]; exact hmono ⟨j', by omega⟩
          exact le_trans (ihj h1) (le_of_lt hm)
      have h0k := hle0 k (by omega)
      have hlt : g k < g (k + 1) := by
        have h1 : k < M := by omega
        have h2 : k + 1 < M := by omega
        simp only [g, h1, h2, dite_true]; exact hmono ⟨k, by omega⟩
      omega
  rw [haux (M - 1) (le_refl _)]
  simp only [g, Nat.sub_lt hM Nat.one_pos, hM, dite_true]

/-- **Universal 4chan (2011) Lower Bound Theorem (proved from first principles on `IsSuperperm`!)**:
`∀ n ≥ 2, ∀ w : List (Fin n), IsSuperperm n w → n! + (n - 1)! + (n - 2)! + n - 3 ≤ w.length`. -/
theorem lb_4chan_universal (n : ℕ) (hn : 2 ≤ n) (w : List (Fin n)) (hw : IsSuperperm n w) :
    n.factorial + (n - 1).factorial + (n - 2).factorial + n - 3 ≤ w.length := by
  classical
  by_cases hn2 : n = 2
  · subst hn2; simpa using trivial_lb 2 (by omega) w hw
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2' : 2 ≤ n := hn
  have hnw : n ≤ w.length := length_ge_n_of_isSuperperm hw
  let posList : List ℕ :=
    (List.range (w.length - n + 1)).filter (fun i => nodupBool (windowAt n w i))
  have hpos_pw : posList.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hpos_valid : ∀ i ∈ posList, i + n ≤ w.length ∧ (windowAt n w i).Nodup := by
    intro i hi
    rcases List.mem_filter.mp hi with ⟨hr, hnd⟩
    have hlt := List.mem_range.mp hr
    exact ⟨by omega, nodup_of_nodupBool hnd⟩
  let posAt (t : Fin posList.length) : ℕ := posList[t.val]
  let permAt (t : Fin posList.length) : Equiv.Perm (Fin n) :=
    let hv := hpos_valid (posAt t) (List.getElem_mem t.isLt)
    permOfNodupList (windowAt n w (posAt t)) (windowAt_length hv.1) hv.2
  have hpermAt_win : ∀ t : Fin posList.length, windowAt n w (posAt t) = permList (permAt t) :=
    fun t => (permList_permOfNodupList _ _ _).symm
  have hsurj : Function.Surjective permAt := by
    intro σ
    rcases (isSuperperm_iff_exists_window.mp hw) σ with ⟨i, hilen, hwin⟩
    have hnd : nodupBool (windowAt n w i) = true := by
      rw [hwin]; exact nodupBool_eq_true_of_nodup _ (permList_nodup σ)
    have himem : i ∈ posList := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hnd⟩
    rcases List.getElem_of_mem himem with ⟨t, ht, hteq⟩
    refine ⟨⟨t, ht⟩, permList_injective ?_⟩
    rw [← hpermAt_win ⟨t, ht⟩]; simpa [posAt, hteq] using hwin
  have hM_pos : 0 < posList.length := by
    have := Fintype.card_le_of_surjective permAt hsurj
    have hge : n.factorial ≤ posList.length := by
      simpa [Fintype.card_perm, Fintype.card_fin] using this
    exact lt_of_lt_of_le (Nat.factorial_pos n) hge
  let cost := seqCost hn1 hn2' permAt
  have hpos_mono : ∀ t : Fin (posList.length - 1),
      posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ <
      posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ :=
    list_pairwise_succ_lt hpos_pw
  have hstep_le : ∀ t : Fin (posList.length - 1),
      cost t ≤
        posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
        posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩ := by
    intro t
    have ht0 : t.val < posList.length := Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)
    have ht1 : t.val + 1 < posList.length := Nat.lt_sub_iff_add_lt.mp t.isLt
    have hlt := hpos_mono t
    have hv1 := (hpos_valid (posAt ⟨t.val, ht0⟩) (List.getElem_mem ht0)).1
    have hv2 := (hpos_valid (posAt ⟨t.val + 1, ht1⟩) (List.getElem_mem ht1)).1
    dsimp [cost, seqCost]
    split_ifs with h1 h2
    · exact Nat.sub_pos_of_lt hlt
    · by_contra hbad
      have hd1 : posAt ⟨t.val + 1, ht1⟩ = posAt ⟨t.val, ht0⟩ + 1 :=
        Nat.le_antisymm (Nat.sub_le_iff_le_add'.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hbad))) hlt
      exact h1 (window_step1_eq_rot1 hn1 w hv1 hv2 hd1
        (hpermAt_win ⟨t.val, ht0⟩) (hpermAt_win ⟨t.val + 1, ht1⟩))
    · by_contra hbad
      have hd_le := Nat.sub_le_iff_le_add'.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hbad))
      by_cases hd1 : posAt ⟨t.val + 1, ht1⟩ = posAt ⟨t.val, ht0⟩ + 1
      · exact h1 (window_step1_eq_rot1 hn1 w hv1 hv2 hd1
          (hpermAt_win ⟨t.val, ht0⟩) (hpermAt_win ⟨t.val + 1, ht1⟩))
      · have hd2 : posAt ⟨t.val + 1, ht1⟩ = posAt ⟨t.val, ht0⟩ + 2 :=
          Nat.le_antisymm hd_le (Nat.lt_of_le_of_ne hlt (Ne.symm hd1))
        exact h2 (window_step2_eq_rot2_or_w2 hn2' w hv1 hv2 hd2
          (hpermAt_win ⟨t.val, ht0⟩) (hpermAt_win ⟨t.val + 1, ht1⟩))
  have hcost_ge := lb_4chan_of_perm_seq hn3 permAt hsurj cost (fun t => by
    dsimp only [cost, seqCost]
    by_cases h1 : permAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ =
        rot1Perm hn1 (permAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
    · simp [h1]
    · simp [h1])
  have hlast_le : posAt ⟨posList.length - 1, Nat.sub_lt hM_pos Nat.one_pos⟩ + n ≤ w.length :=
    (hpos_valid _ (List.getElem_mem _)).1
  have hsum_le : ∑ t : Fin (posList.length - 1), cost t ≤ w.length - n := by
    calc
      ∑ t : Fin (posList.length - 1), cost t
          ≤ ∑ t : Fin (posList.length - 1),
              (posAt ⟨t.val + 1, Nat.lt_sub_iff_add_lt.mp t.isLt⟩ -
               posAt ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩) :=
            Finset.sum_le_sum (fun t _ => hstep_le t)
      _ = posAt ⟨posList.length - 1, Nat.sub_lt hM_pos Nat.one_pos⟩ - posAt ⟨0, hM_pos⟩ :=
            sum_diff_telescope posAt hpos_mono hM_pos
      _ ≤ w.length - n := by omega
  have hfac2_pos : 1 ≤ (n - 2).factorial := Nat.factorial_pos _
  have hfac1_pos : 1 ≤ (n - 1).factorial := Nat.factorial_pos _
  omega

/-- Exact lower bound `S(3) ≥ 9` derived from `lb_4chan_universal`. -/
theorem exact_lb_n3 (w : List (Fin 3)) (hw : IsSuperperm 3 w) : 9 ≤ w.length := by
  have h := lb_4chan_universal 3 (by omega) w hw
  simpa [Nat.factorial] using h

/-- Exact lower bound `S(4) ≥ 33` derived from `lb_4chan_universal`. -/
theorem exact_lb_n4 (w : List (Fin 4)) (hw : IsSuperperm 4 w) : 33 ≤ w.length := by
  have h := lb_4chan_universal 4 (by omega) w hw
  simpa [Nat.factorial] using h

/-- Exact minimal superpermutation lengths `S(1) = 1`, `S(2) = 3`, `S(3) = 9`, `S(4) = 33`
proved completely from first principles (`0 sorry`, `0 native_decide`). -/
theorem exact_small_values_n1_to_n4 :
    (IsSuperperm 1 certWord1 ∧ certWord1.length = 1 ∧ ∀ w, IsSuperperm 1 w → 1 ≤ w.length) ∧
    (IsSuperperm 2 certWord2 ∧ certWord2.length = 3 ∧ ∀ w, IsSuperperm 2 w → 3 ≤ w.length) ∧
    (IsSuperperm 3 certWord3 ∧ certWord3.length = 9 ∧ ∀ w, IsSuperperm 3 w → 9 ≤ w.length) ∧
    (IsSuperperm 4 certWord4 ∧ certWord4.length = 33 ∧ ∀ w, IsSuperperm 4 w → 33 ≤ w.length) :=
  ⟨⟨cert_n1_1.1, cert_n1_1.2, exact_lb_n1⟩,
   ⟨cert_n2_3.1, cert_n2_3.2, exact_lb_n2⟩,
   ⟨cert_n3_9.1, cert_n3_9.2, exact_lb_n3⟩,
   ⟨cert_n4_33.1, cert_n4_33.2, exact_lb_n4⟩⟩

end Superperm.Common
