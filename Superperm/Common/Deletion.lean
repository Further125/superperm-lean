import Superperm.Common.SuperpermCore

/-!
# R9-D01 Module 2b: Deletion

First-principles 1-symbol and 2-symbol deletion multiplicity theorems (
7_d06, 
8_d08),
sharpness counterexamples (certWord2, certWord3), length conservation (I) and (P-I),
and the Level-0 recurrence (n + 1) * L_n ≤ n * S(n + 1).
-/

namespace Superperm.Common

/-! ## First-Principles 1-Symbol & 2-Symbol Deletion Theorems (`r7_d06` & `r8_d08`) -/

/-- Drop symbol `x` from `Fin (n + 1)` and relabel the remaining symbols order-preservingly
to `Fin n` (exact inverse of `x.succAbove`). -/
def uninsert {n : ℕ} (x a : Fin (n + 1)) : Option (Fin n) :=
  if h : a = x then none
  else some (if hlt : a.val < x.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩)

@[simp]
theorem uninsert_self {n : ℕ} (x : Fin (n + 1)) : uninsert x x = none := by
  simp [uninsert]

@[simp]
theorem uninsert_succAbove {n : ℕ} (x : Fin (n + 1)) (j : Fin n) :
    uninsert x (x.succAbove j) = some j := by
  have hne : x.succAbove j ≠ x := Fin.succAbove_ne x j
  unfold uninsert
  simp only [hne, dite_false, Option.some.injEq]
  by_cases hj : j.castSucc < x
  · have hval : (x.succAbove j).val = j.val := by
      rw [Fin.succAbove_of_castSucc_lt x j hj]; rfl
    have hlt : j.val < x.val := hj
    ext; simp [hval, hlt]
  · have hxle : x ≤ j.castSucc := le_of_not_gt hj
    have hval : (x.succAbove j).val = j.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc x j hxle]; rfl
    have hnlt : ¬(j.val + 1 < x.val) := by
      have : x.val ≤ j.val := hxle; omega
    ext; simp [hval, hnlt]

theorem uninsert_eq_none_iff {n : ℕ} (x a : Fin (n + 1)) :
    uninsert x a = none ↔ a = x := by
  unfold uninsert
  by_cases h : a = x <;> simp [h]

/-- Delete all occurrences of symbol `x` from word `w`, relabeling to `Fin n`. -/
def dropSym {n : ℕ} (x : Fin (n + 1)) (w : List (Fin (n + 1))) : List (Fin n) :=
  w.filterMap (uninsert x)

theorem dropSym_append {n : ℕ} (x : Fin (n + 1)) (u v : List (Fin (n + 1))) :
    dropSym x (u ++ v) = dropSym x u ++ dropSym x v := by
  simp [dropSym, List.filterMap_append]

theorem dropSym_length_eq_filter {n : ℕ} (x : Fin (n + 1)) (w : List (Fin (n + 1))) :
    (dropSym x w).length = (w.filter (· ≠ x)).length := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a = x
    · subst h; simp only [dropSym, List.filterMap_cons, uninsert_self, List.filter_cons,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [dropSym, List.filterMap_cons, List.filter_cons]
      have hne : decide (a ≠ x) = true := decide_eq_true h
      rw [hne]
      cases hu : uninsert x a with
      | none => exact absurd ((uninsert_eq_none_iff x a).mp hu) h
      | some j => simp [dropSym] at ih ⊢; exact ih

/-- `(I)` First-principles length conservation directly on `dropSym`:
`∑ x : Fin (n + 1), (dropSym x w).length = n * w.length`. -/
theorem conservation_I_length {n : ℕ} (w : List (Fin (n + 1))) :
    ∑ x : Fin (n + 1), (dropSym x w).length = n * w.length := by
  induction w with
  | nil => simp [dropSym]
  | cons a rest ih =>
    have hstep : ∀ x : Fin (n + 1),
        (dropSym x (a :: rest)).length =
          (if x = a then 0 else 1) + (dropSym x rest).length := by
      intro x
      by_cases h : x = a
      · subst h; simp [dropSym]
      · have hax : a ≠ x := fun he => h he.symm
        simp only [h, ite_false, dropSym, List.filterMap_cons]
        cases hu : uninsert x a with
        | none => exact absurd ((uninsert_eq_none_iff x a).mp hu) hax
        | some j => simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    have hind : ∑ x : Fin (n + 1), (if x = a then (0 : ℕ) else 1) = n := by
      have : (Finset.univ.filter (fun x : Fin (n + 1) => x ≠ a)).card = n := by
        rw [show Finset.univ.filter (fun x : Fin (n + 1) => x ≠ a) = Finset.univ.erase a by
          ext x; simp]
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
        omega
      calc
        ∑ x : Fin (n + 1), (if x = a then (0 : ℕ) else 1)
            = ∑ x : Fin (n + 1), (if x ≠ a then (1 : ℕ) else 0) := by
              congr 1; funext x; by_cases h : x = a <;> simp [h]
        _ = (Finset.univ.filter (fun x : Fin (n + 1) => x ≠ a)).card := by
              rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
        _ = n := this
    rw [hind, List.length_cons]
    ring

/-- `(I)` First-principles deleted-character conservation:
`∑ x : Fin (n + 1), (w.length - (dropSym x w).length) = w.length`. -/
theorem conservation_I_deleted {n : ℕ} (w : List (Fin (n + 1))) :
    ∑ x : Fin (n + 1), (w.length - (dropSym x w).length) = w.length := by
  have hle : ∀ x : Fin (n + 1), (dropSym x w).length ≤ w.length := by
    intro x; rw [dropSym_length_eq_filter]; exact List.length_filter_le _ _
  have hsum :
      ∑ x : Fin (n + 1), (w.length - (dropSym x w).length) +
        ∑ x : Fin (n + 1), (dropSym x w).length =
      ∑ _x : Fin (n + 1), w.length := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (hle x))
  rw [conservation_I_length, Finset.sum_const, Finset.card_fin] at hsum
  simp only [Nat.nsmul_eq_mul] at hsum
  have hmul : (n + 1) * w.length = w.length + n * w.length := by ring
  omega

/-- `(P-I)` First-principles ordered-pair length conservation directly on iterated `dropSym`:
`∑ x : Fin (n + 2), ∑ y : Fin (n + 1), (dropSym y (dropSym x w)).length = (n + 1) * n * w.length`. -/
theorem pair_conservation_PI_length {n : ℕ} (w : List (Fin (n + 2))) :
    ∑ x : Fin (n + 2), ∑ y : Fin (n + 1), (dropSym y (dropSym x w)).length =
      (n + 1) * n * w.length := by
  have h1 : ∀ x : Fin (n + 2),
      ∑ y : Fin (n + 1), (dropSym y (dropSym x w)).length = n * (dropSym x w).length :=
    fun x => conservation_I_length (dropSym x w)
  have h2 : ∑ x : Fin (n + 2), n * (dropSym x w).length =
      n * ∑ x : Fin (n + 2), (dropSym x w).length := by
    induction (Finset.univ : Finset (Fin (n + 2))) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, Nat.mul_add]
  simp_rw [h1]
  rw [h2, conservation_I_length]
  ring

/-- Insert `x` into `permList σ` (mapped via `x.succAbove`) at position `p`. -/
def insertPermList {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    List (Fin (n + 1)) :=
  ((permList σ).map x.succAbove).insertIdx p.val x

theorem insertPermList_length {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) :
    (insertPermList x σ p).length = n + 1 := by
  unfold insertPermList
  rw [List.length_insertIdx_of_le_length]
  · simp
  · simp; omega

theorem insertPermList_nodup {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) :
    (insertPermList x σ p).Nodup := by
  unfold insertPermList
  have hmap_nd : ((permList σ).map x.succAbove).Nodup :=
    (permList_nodup σ).map (Fin.succAbove_right_injective)
  have hx_not_mem : x ∉ (permList σ).map x.succAbove := by
    intro hm
    rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    exact Fin.succAbove_ne x j hj
  have hle : p.val ≤ ((permList σ).map x.succAbove).length := by simp; omega
  have hins_nodup : ∀ (l : List (Fin (n + 1))) (k : ℕ) (a : Fin (n + 1)),
      k ≤ l.length → a ∉ l → l.Nodup → (l.insertIdx k a).Nodup := by
    intro l; induction l with
    | nil =>
      intro k a hk _ _
      have : k = 0 := by simpa using hk
      subst this; simp
    | cons b bs ih =>
      intro k a hk hna hnd
      cases k with
      | zero =>
        simp only [List.insertIdx_zero]
        exact List.nodup_cons.mpr ⟨hna, hnd⟩
      | succ k' =>
        simp only [List.insertIdx_succ_cons]
        rcases List.nodup_cons.mp hnd with ⟨hb, hbs⟩
        have hba : b ≠ a := fun he => hna (he ▸ List.mem_cons_self)
        have hna' : a ∉ bs := fun hm => hna (List.mem_cons_of_mem _ hm)
        refine List.nodup_cons.mpr ⟨?_, ih k' a (by simp at hk; omega) hna' hbs⟩
        intro hm
        rcases (List.mem_insertIdx (by simp at hk; omega)).mp hm with rfl | hmb
        · exact hba rfl
        · exact hb hmb
  exact hins_nodup _ p.val x hle hx_not_mem hmap_nd

/-- Perm formed by inserting `x` into `σ` at position `p`. -/
noncomputable def insertPerm {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  permOfNodupList (insertPermList x σ p) (insertPermList_length x σ p)
    (insertPermList_nodup x σ p)

theorem permList_insertPerm {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) :
    permList (insertPerm x σ p) = insertPermList x σ p :=
  permList_permOfNodupList _ _ _

theorem dropSym_insertPermList {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) :
    dropSym x (insertPermList x σ p) = permList σ := by
  unfold dropSym insertPermList
  have haux : ∀ (l : List (Fin n)) (k : ℕ), k ≤ l.length →
      ((l.map x.succAbove).insertIdx k x).filterMap (uninsert x) = l := by
    intro l
    induction l with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [uninsert]
    | cons a rest ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.map_cons, List.insertIdx_zero, List.filterMap_cons, uninsert_self,
          uninsert_succAbove, List.filterMap_map]
        have : ∀ (t : List (Fin n)), t.filterMap (uninsert x ∘ x.succAbove) = t := by
          intro t; induction t with
          | nil => rfl
          | cons b bs ihb => simp [Function.comp, uninsert_succAbove]
        exact congrArg (a :: ·) (this rest)
      | succ k' =>
        simp only [List.map_cons, List.insertIdx_succ_cons, List.filterMap_cons,
          uninsert_succAbove]
        congr 1
        exact ih k' (by simp at hk; omega)
  exact haux (permList σ) p.val (by simp; omega)

theorem insertPermList_head_ne_x {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (q : Fin n) :
    (insertPermList x σ q.succ)[0]'(by rw [insertPermList_length]; omega) ≠ x := by
  unfold insertPermList
  have hlen : 0 < (permList σ).length := by simp; omega
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen) with ⟨a, rest, heq⟩
  simp [heq, Fin.succAbove_ne]

theorem insertPermList_injective_pos {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun p : Fin (n + 1) => insertPermList x σ p) := by
  intro p1 p2 heq
  have hidx : ∀ p : Fin (n + 1),
      (insertPermList x σ p)[p.val]'(by rw [insertPermList_length]; exact p.isLt) = x := by
    intro p
    unfold insertPermList
    exact List.getElem_insertIdx_self _
  have h1 := hidx p1
  have h2 := hidx p2
  have hnd := insertPermList_nodup x σ p2
  have heq' : insertPermList x σ p1 = insertPermList x σ p2 := heq
  have hget : (insertPermList x σ p2)[p1.val]'(by rw [insertPermList_length]; exact p1.isLt) =
      (insertPermList x σ p2)[p2.val]'(by rw [insertPermList_length]; exact p2.isLt) := by
    calc
      (insertPermList x σ p2)[p1.val]'(by rw [insertPermList_length]; exact p1.isLt)
          = (insertPermList x σ p1)[p1.val]'(by rw [insertPermList_length]; exact p1.isLt) := by
              congr 1; exact heq'.symm
      _ = x := h1
      _ = (insertPermList x σ p2)[p2.val]'(by rw [insertPermList_length]; exact p2.isLt) := h2.symm
  have hfe := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨p1.val, by rw [insertPermList_length]; exact p1.isLt⟩)
    (a₂ := ⟨p2.val, by rw [insertPermList_length]; exact p2.isLt⟩) hget
  exact Fin.ext (by simpa using congrArg Fin.val hfe)

theorem dropSym_take_strict_lt {n : ℕ} (x : Fin (n + 1)) (w : List (Fin (n + 1)))
    {i1 i2 : ℕ} (hlt : i1 < i2) (hi1 : i1 < w.length) (hne : w[i1] ≠ x) :
    (dropSym x (w.take i1)).length < (dropSym x (w.take i2)).length := by
  have hsplit : w.take i2 = w.take i1 ++ (w[i1] :: (w.drop (i1 + 1)).take (i2 - i1 - 1)) := by
    have h1 : w.take i2 = (w.take i1) ++ (w.drop i1).take (i2 - i1) := by
      have : i2 = i1 + (i2 - i1) := by omega
      conv_lhs => rw [this]
      exact List.take_add
    rw [h1]
    congr 1
    rw [show i2 - i1 = (i2 - i1 - 1) + 1 by omega, List.drop_eq_getElem_cons hi1,
        List.take_succ_cons, Nat.add_sub_cancel]
  rw [hsplit, dropSym_append]
  simp only [dropSym, List.filterMap_cons, List.length_append]
  cases hu : uninsert x w[i1] with
  | none => exact absurd ((uninsert_eq_none_iff x w[i1]).mp hu) hne
  | some j => simp

/-- **Weighted 1-symbol deletion multiplicity theorem (`r7_d06`)**:
for any word `w : List (Fin (n + 1))` (`n ≥ 1`), any symbol `x`, and any `σ : Equiv.Perm (Fin n)`,
the `n` distinct insertion positions `p = q.succ` (`q : Fin n`, excluding `p = 0`) yield
pairwise distinct occurrences of `σ` in `dropSym x w`. -/
theorem one_sym_deletion_mult_weighted (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1))
    (w : List (Fin (n + 1))) (σ : Equiv.Perm (Fin n)) :
    ∑ q : Fin n, permMult w (insertPerm x σ q.succ) ≤ permMult (dropSym x w) σ := by
  classical
  let S : Finset ((q : Fin n) × ℕ) :=
    Finset.univ.sigma (fun q => occPositions w (insertPerm x σ q.succ))
  have hS_card : S.card = ∑ q : Fin n, permMult w (insertPerm x σ q.succ) := by
    simp [S, permMult]
  let f : (q : Fin n) × ℕ → ℕ := fun z => (dropSym x (w.take z.2)).length
  have hwin_info : ∀ z ∈ S,
      ∃ hlt : z.2 < w.length,
        z.2 + (n + 1) ≤ w.length ∧
        windowAt (n + 1) w z.2 = insertPermList x σ z.1.succ ∧
        w[z.2]'hlt ≠ x := by
    intro z hz
    have hmem := (Finset.mem_sigma.mp hz).2
    have hwin : windowAt (n + 1) w z.2 = insertPermList x σ z.1.succ := by
      have := (Finset.mem_filter.mp hmem).2
      rwa [permList_insertPerm] at this
    have hlen : z.2 + (n + 1) ≤ w.length := by
      have hw0 : (windowAt (n + 1) w z.2).length = n + 1 := by
        rw [hwin, insertPermList_length]
      simp [windowAt, List.length_take, List.length_drop] at hw0
      omega
    have hlt : z.2 < w.length := by omega
    have hhead : w[z.2]'hlt ≠ x := by
      have h0 : (windowAt (n + 1) w z.2)[0]'(by rw [hwin, insertPermList_length]; omega) =
          w[z.2]'hlt := by
        simp [windowAt, List.getElem_take, List.getElem_drop]
      rw [← h0]
      have hne := insertPermList_head_ne_x hn x σ z.1
      simpa [hwin] using hne
    exact ⟨hlt, hlen, hwin, hhead⟩
  have hmaps : ∀ z ∈ S, f z ∈ occPositions (dropSym x w) σ := by
    intro z hz
    rcases hwin_info z hz with ⟨_, hlen, hwin, _⟩
    have hw_split : w = w.take z.2 ++ windowAt (n + 1) w z.2 ++ w.drop (z.2 + (n + 1)) := by
      have h1 : w = w.take z.2 ++ w.drop z.2 := (List.take_append_drop z.2 w).symm
      have h2 : w.drop z.2 = (w.drop z.2).take (n + 1) ++ (w.drop z.2).drop (n + 1) :=
        (List.take_append_drop (n + 1) (w.drop z.2)).symm
      rw [List.drop_drop] at h2
      calc
        w = w.take z.2 ++ w.drop z.2 := h1
        _ = w.take z.2 ++ (windowAt (n + 1) w z.2 ++ w.drop (z.2 + (n + 1))) := by
              rw [h2]; rfl
        _ = w.take z.2 ++ windowAt (n + 1) w z.2 ++ w.drop (z.2 + (n + 1)) :=
              (List.append_assoc _ _ _).symm
    have hd_split :
        dropSym x w =
          dropSym x (w.take z.2) ++ permList σ ++ dropSym x (w.drop (z.2 + (n + 1))) := by
      conv_lhs => rw [hw_split]
      rw [dropSym_append, dropSym_append, hwin, dropSym_insertPermList]
    have hwin_d : windowAt n (dropSym x w) (f z) = permList σ := by
      unfold windowAt f
      rw [hd_split, List.append_assoc, List.drop_left' rfl,
          List.take_left' (permList_length σ)]
    have hlen_d : f z + n ≤ (dropSym x w).length := by
      have : (dropSym x w).length =
          f z + n + (dropSym x (w.drop (z.2 + (n + 1)))).length := by
        rw [hd_split]; simp [f, permList_length, Nat.add_assoc]
      omega
    exact (mem_occPositions_iff (by omega)).mpr ⟨hlen_d, hwin_d⟩
  have hinj : Set.InjOn f S := by
    intro z1 hz1 z2 hz2 heq
    rcases hwin_info z1 hz1 with ⟨hlt1, hl1, hw1, hne1⟩
    rcases hwin_info z2 hz2 with ⟨hlt2, hl2, hw2, hne2⟩
    have hi_eq : z1.2 = z2.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := dropSym_take_strict_lt x w hlt (by omega) hne1
        exact absurd heq (ne_of_lt this)
      · have := dropSym_take_strict_lt x w hgt (by omega) hne2
        exact absurd heq (ne_of_gt this)
    have hq_eq : z1.1 = z2.1 := by
      have hlist : insertPermList x σ z1.1.succ = insertPermList x σ z2.1.succ := by
        rw [← hw1, ← hw2, hi_eq]
      have hps : z1.1.succ = z2.1.succ := insertPermList_injective_pos x σ hlist
      exact Fin.succ_inj.mp hps
    cases z1; cases z2; simp_all
  calc
    ∑ q : Fin n, permMult w (insertPerm x σ q.succ) = S.card := hS_card.symm
    _ = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (occPositions (dropSym x w) σ).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = permMult (dropSym x w) σ := rfl

/-- **`r7_d06` 1-symbol deletion multiplicity theorem (sharp bound `n`, NOT `n + 1`)**:
deleting any single symbol `x : Fin (n + 1)` from an `(n + 1)`-superpermutation yields a
word in which every `σ : Equiv.Perm (Fin n)` occurs with multiplicity `≥ n`. -/
theorem one_sym_deletion_mult (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1))
    (w : List (Fin (n + 1))) (hw : IsSuperperm (n + 1) w) (σ : Equiv.Perm (Fin n)) :
    n ≤ permMult (dropSym x w) σ := by
  have hnw : n + 1 ≤ w.length := length_ge_n_of_isSuperperm hw
  have hpos := (isSuperperm_iff_pos_mult hnw).mp hw
  calc
    n = ∑ _q : Fin n, 1 := by simp [Finset.sum_const]
    _ ≤ ∑ q : Fin n, permMult w (insertPerm x σ q.succ) :=
          Finset.sum_le_sum (fun q _ => hpos _)
    _ ≤ permMult (dropSym x w) σ := one_sym_deletion_mult_weighted n hn x w σ

/-- **`r7_d06` corollary**: deleting any single symbol yields a valid `n`-superpermutation. -/
theorem one_sym_deletion_superperm (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1))
    (w : List (Fin (n + 1))) (hw : IsSuperperm (n + 1) w) :
    IsSuperperm n (dropSym x w) := by
  have hm := one_sym_deletion_mult n hn x w hw
  have hnw : n ≤ (dropSym x w).length := by
    have h1 : 0 < (occPositions (dropSym x w) 1).card := by
      have := hm 1; unfold permMult at this; omega
    rcases Finset.card_pos.mp h1 with ⟨i, hi⟩
    have hwin := (Finset.mem_filter.mp hi).2
    have hlen : (windowAt n (dropSym x w) i).length = n := by rw [hwin, permList_length]
    simp [windowAt, List.length_take, List.length_drop] at hlen
    omega
  exact (isSuperperm_iff_pos_mult hnw).mpr (fun σ => le_trans hn (hm σ))

/-- **`r8_d08` 2-symbol deletion multiplicity theorem (sharp bound `(n + 1) * n`)**:
iterating 1-symbol deletion twice on an `(n + 2)`-superpermutation (`n ≥ 1`) yields an
`n`-superpermutation in which every `σ : Equiv.Perm (Fin n)` occurs with multiplicity
`≥ (n + 1) * n = (m - 1) * (m - 2)`. -/
theorem two_sym_deletion_mult (n : ℕ) (hn : 1 ≤ n)
    (x : Fin (n + 2)) (y : Fin (n + 1))
    (w : List (Fin (n + 2))) (hw : IsSuperperm (n + 2) w) (σ : Equiv.Perm (Fin n)) :
    (n + 1) * n ≤ permMult (dropSym y (dropSym x w)) σ := by
  have hwx : IsSuperperm (n + 1) (dropSym x w) :=
    one_sym_deletion_superperm (n + 1) (by omega) x w hw
  have hmult1 : ∀ τ : Equiv.Perm (Fin (n + 1)), n + 1 ≤ permMult (dropSym x w) τ :=
    fun τ => one_sym_deletion_mult (n + 1) (by omega) x w hw τ
  calc
    (n + 1) * n = ∑ _q : Fin n, (n + 1) := by
      simp [Finset.sum_const, Nat.mul_comm]
    _ ≤ ∑ q : Fin n, permMult (dropSym x w) (insertPerm y σ q.succ) :=
          Finset.sum_le_sum (fun q _ => hmult1 _)
    _ ≤ permMult (dropSym y (dropSym x w)) σ :=
          one_sym_deletion_mult_weighted n hn y (dropSym x w) σ

/-- **`r8_d08` corollary**: deleting any two symbols yields a valid `n`-superpermutation. -/
theorem two_sym_deletion_superperm (n : ℕ) (hn : 1 ≤ n)
    (x : Fin (n + 2)) (y : Fin (n + 1))
    (w : List (Fin (n + 2))) (hw : IsSuperperm (n + 2) w) :
    IsSuperperm n (dropSym y (dropSym x w)) :=
  one_sym_deletion_superperm n hn y (dropSym x w)
    (one_sym_deletion_superperm (n + 1) (by omega) x w hw)

/-- Sharpness counterexample for 1-symbol deletion: on the optimal `n = 2` superpermutation
`certWord2 = [0, 1, 0]`, deleting `0` yields `[0]`, where `1 : Equiv.Perm (Fin 1)` has
multiplicity `1 = n` (strictly `< n + 1 = 2`). -/
theorem one_sym_deletion_sharp_n1 :
    dropSym 0 certWord2 = [0] ∧ permMult (dropSym 0 certWord2) 1 = 1 := by
  have hd : dropSym 0 certWord2 = [0] := rfl
  refine ⟨hd, ?_⟩
  rw [hd]
  unfold permMult occPositions
  have h1 : permList (1 : Equiv.Perm (Fin 1)) = [0] := by
    simp [permList, List.ofFn_succ]
  rw [h1]
  simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
    Finset.range_one, Finset.filter_singleton, windowAt, List.drop_zero,
    List.take_succ_cons, List.take_zero, ↓reduceIte, Finset.card_singleton]

/-- Sharpness counterexample for 2-symbol deletion: on the optimal `n = 3` superpermutation
`certWord3 = [0, 1, 2, 0, 1, 0, 2, 1, 0]`, deleting `0` then `0` (i.e. symbols `{0, 1}`)
yields `[0, 0]`, where `1 : Equiv.Perm (Fin 1)` has multiplicity `2 = (n + 1) * n`
(strictly `< (n + 2) * (n + 1) = 6`). -/
theorem two_sym_deletion_sharp_n1 :
    dropSym 0 (dropSym 0 certWord3) = [0, 0] ∧
      permMult (dropSym 0 (dropSym 0 certWord3)) 1 = 2 := by
  have hd : dropSym 0 (dropSym 0 certWord3) = [0, 0] := rfl
  refine ⟨hd, ?_⟩
  rw [hd]
  unfold permMult occPositions
  have h1 : permList (1 : Equiv.Perm (Fin 1)) = [0] := by
    simp [permList, List.ofFn_succ]
  rw [h1]
  have hr : Finset.range (([0, 0] : List (Fin 1)).length - 1 + 1) = {0, 1} := by decide
  rw [hr]
  have hf : ({0, 1} : Finset ℕ).filter (fun i => windowAt 1 [0, 0] i = [0]) = {0, 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> rfl
  rw [hf]; decide

/-- **`r7_d06` Level-0 recurrence**: if every `n`-superpermutation has length `≥ L_n`,
then every `(n + 1)`-superpermutation satisfies `(n + 1) * L_n ≤ n * w.length`. -/
theorem level0_recurrence (n L_n : ℕ) (hn : 1 ≤ n)
    (hLn : ∀ u : List (Fin n), IsSuperperm n u → L_n ≤ u.length)
    (w : List (Fin (n + 1))) (hw : IsSuperperm (n + 1) w) :
    (n + 1) * L_n ≤ n * w.length := by
  calc
    (n + 1) * L_n = ∑ _x : Fin (n + 1), L_n := by simp [Finset.sum_const]
    _ ≤ ∑ x : Fin (n + 1), (dropSym x w).length :=
          Finset.sum_le_sum (fun x _ => hLn _ (one_sym_deletion_superperm n hn x w hw))
    _ = n * w.length := conservation_I_length w


end Superperm.Common
