import AlmanacDefs
import LowerBounds.SBridge
import Superperm.Asymptotic.SandwichedCapacity
import Superperm.SmallN.N9DualCert
import Superperm.SmallN.N9MacroSound

/-!
# `n = 9` Symbolic `IsModelChain 9` → `N9DualCert` Macro-Walk Bridge (`S(9) ≥ 408,470`)

Pure-kernel Lean 4.35.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`,
axioms `⊆ {propext, Classical.choice, Quot.sound}`) bridging `Almanac.IsSuperpermutation 9`
and `SandwichedCapacity.SandwichedHStatement 9 1 54 9` to ANY dual-certified,
collision-sound `n = 9` macro-walk automaton (`SoundN9DFA`).

## Headline Theorem

- **`lower_nine_408470_of_sound_n9_dfa (A : SoundN9DFA) : Almanac.LowerBoundAt 9 408470`**
  (plug-and-play unlock for both `N9-B` and `N9-D`!).
-/

namespace Superperm.SmallN.N9ModelBridge

open Hunter SuperpermLowerBounds SuperpermutationBounds
open Superperm.Asymptotic.SandwichedCapacity
open Superperm.SmallN.N9DualCert
open Superperm.SmallN.N9MacroSound

/-! ## Section 1: Self-Contained `IsModelChain k` Index-Permutation Algebra -/

def tau2L (k : ℕ) (w : List ℕ) : List ℕ :=
  let r := w.rotate (k - 1)
  r.drop 2 ++ [r.getD 1 0, r.getD 0 0]

def w3Succ (j : Fin 6) (y : List ℕ) : List ℕ :=
  let a := y.getD 0 0
  let b := y.getD 1 0
  let c := y.getD 2 0
  let rest := y.drop 3
  match j.val with
  | 0 => rest ++ [c, b, a]
  | 1 => rest ++ [a, c, b]
  | 2 => rest ++ [b, a, c]
  | 3 => rest ++ [c, a, b]
  | 4 => rest ++ [a, b, c]
  | _ => rest ++ [b, c, a]

def w3L (k : ℕ) (j : Fin 6) (u : List ℕ) : List ℕ :=
  w3Succ j (u.rotate (k - 1))

def applyP (π w : List ℕ) : List ℕ :=
  π.map (fun i => w.getD i 0)

def compP (σ π : List ℕ) : List ℕ :=
  σ.map (fun i => π.getD i 0)

def pNext (k sz : ℕ) (j : Fin 6) (π : List ℕ) : List ℕ :=
  w3L k j ((tau2L k)^[sz - 1] π)

private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_map_of_lt {α β : Type} (l : List α) (f : α → β) (d1 : α) (d2 : β)
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  rw [getD_eq_getElem' _ _ (by simpa using hi),
      getD_eq_getElem' _ _ hi,
      List.getElem_map]

theorem applyP_compP (σ π w : List ℕ) (hσ : ∀ i ∈ σ, i < π.length) :
    applyP (compP σ π) w = applyP σ (applyP π w) := by
  unfold applyP compP
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact (getD_map_of_lt π (fun j => w.getD j 0) 0 0 (hσ i hi)).symm

theorem applyP_range_eq {k : ℕ} {w : List ℕ} (hlen : w.length = k) :
    applyP (List.range k) w = w := by
  apply List.ext_getElem
  · simp [applyP, hlen]
  · intro i _ h2
    simp only [applyP, List.getElem_map, List.getElem_range]
    exact getD_eq_getElem' w 0 h2

theorem applyP_rotate (π w : List ℕ) (r : ℕ) :
    applyP (π.rotate r) w = (applyP π w).rotate r := by
  unfold applyP
  exact List.map_rotate _ π r

theorem isRotated_applyP {π₁ π₂ w : List ℕ} (h : π₁ ~r π₂) :
    applyP π₁ w ~r applyP π₂ w := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [← applyP_rotate, hr]⟩

theorem tau2L_length {k : ℕ} (hk : 2 ≤ k) {π : List ℕ} (h : π.length = k) :
    (tau2L k π).length = k := by
  unfold tau2L
  simp [List.length_drop, List.length_rotate, h]
  omega

theorem tau2L_iter_length {k : ℕ} (hk : 2 ≤ k) {π : List ℕ} (h : π.length = k) (i : ℕ) :
    ((tau2L k)^[i] π).length = k := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact tau2L_length hk ih

theorem w3L_length {k : ℕ} (hk : 3 ≤ k) (j : Fin 6) {π : List ℕ} (h : π.length = k) :
    (w3L k j π).length = k := by
  unfold w3L w3Succ
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [List.length_drop, List.length_rotate, h]
    omega
  | _ + 6 => omega

theorem pNext_length {k sz : ℕ} (hk : 3 ≤ k) (j : Fin 6) {π : List ℕ} (h : π.length = k) :
    (pNext k sz j π).length = k :=
  w3L_length hk j (tau2L_iter_length (by omega) h (sz - 1))

theorem applyP_tau2L {k : ℕ} (π w : List ℕ) (hlen : π.length = k) (hk : 2 ≤ k) :
    applyP (tau2L k π) w = tau2L k (applyP π w) := by
  have hrot : (applyP π w).rotate (k - 1) = applyP (π.rotate (k - 1)) w :=
    (applyP_rotate π w (k - 1)).symm
  have hrlen : (π.rotate (k - 1)).length = k := by rw [List.length_rotate, hlen]
  unfold tau2L
  rw [hrot]
  unfold applyP
  simp only [List.map_append, List.map_drop, List.map_cons, List.map_nil]
  rw [getD_map_of_lt (π.rotate (k - 1)) (fun i => w.getD i 0) 0 0 (by omega),
      getD_map_of_lt (π.rotate (k - 1)) (fun i => w.getD i 0) 0 0 (by omega)]

theorem applyP_tau2L_iter {k : ℕ} (π w : List ℕ) (hlen : π.length = k) (hk : 2 ≤ k) (i : ℕ) :
    applyP ((tau2L k)^[i] π) w = (tau2L k)^[i] (applyP π w) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        applyP_tau2L _ w (tau2L_iter_length hk hlen i) hk, ih]

theorem applyP_w3L {k : ℕ} (j : Fin 6) (π w : List ℕ) (hlen : π.length = k) (hk : 3 ≤ k) :
    applyP (w3L k j π) w = w3L k j (applyP π w) := by
  have hrot : (applyP π w).rotate (k - 1) = applyP (π.rotate (k - 1)) w :=
    (applyP_rotate π w (k - 1)).symm
  have hrlen : (π.rotate (k - 1)).length = k := by rw [List.length_rotate, hlen]
  have h0 := getD_map_of_lt (π.rotate (k - 1)) (fun i => w.getD i 0) 0 0 (by omega : 0 < _)
  have h1 := getD_map_of_lt (π.rotate (k - 1)) (fun i => w.getD i 0) 0 0 (by omega : 1 < _)
  have h2 := getD_map_of_lt (π.rotate (k - 1)) (fun i => w.getD i 0) 0 0 (by omega : 2 < _)
  unfold w3L w3Succ
  rw [hrot]
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    unfold applyP
    simp only [List.map_append, List.map_drop, List.map_cons, List.map_nil]
    rw [h0, h1, h2]
  | _ + 6 => omega

theorem applyP_pNext {k sz : ℕ} (j : Fin 6) (π w : List ℕ) (hlen : π.length = k) (hk : 3 ≤ k) :
    applyP (pNext k sz j π) w = pNext k sz j (applyP π w) := by
  unfold pNext
  rw [applyP_w3L j _ w (tau2L_iter_length (by omega) hlen (sz - 1)) hk,
      applyP_tau2L_iter π w hlen (by omega) (sz - 1)]

private theorem perm_cancel_left {α : Type} : ∀ {l a b : List α}, (l ++ a).Perm (l ++ b) → a.Perm b
  | [], _, _, h => by simpa using h
  | _ :: l, _, _, h => perm_cancel_left (l := l) (by simpa using h.cons_inv)

theorem slink_two_eq_tau2L {k : ℕ} (hk : 2 ≤ k) {u v : Vtx k}
    (hs : SLink k 2 u v) (hnr : ¬ ((u : List ℕ) ~r (v : List ℕ))) :
    (v : List ℕ) = tau2L k (u : List ℕ) := by
  have hu := u.2
  have hv := v.2
  set y : List ℕ := (u : List ℕ).rotate (k - 1) with hy_def
  have hylen : y.length = k := by rw [hy_def, List.length_rotate, hu.length]
  have hy_perm : y.Perm (u : List ℕ) := List.rotate_perm _ _
  have hy_nd : y.Nodup := hy_perm.nodup_iff.mpr hu.1
  have hy_eq : y = [y.getD 0 0, y.getD 1 0] ++ y.drop 2 := by
    have : y.take 2 = [y.getD 0 0, y.getD 1 0] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 _
        match i with
        | 0 =>
          have h0 : 0 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem' y 0 h0).symm
        | 1 =>
          have h1' : 1 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem' y 0 h1').symm
    rw [← this, List.take_append_drop]
  have hv_split : (v : List ℕ) = y.drop 2 ++ (v : List ℕ).drop (k - 2) := by
    have ht : (v : List ℕ).take (k - 2) = y.drop 2 := hs.symm
    rw [← ht, List.take_append_drop]
  have htail_len : ((v : List ℕ).drop (k - 2)).length = 2 := by
    rw [List.length_drop, hv.length]; omega
  obtain ⟨x, z, hxz⟩ : ∃ x z, (v : List ℕ).drop (k - 2) = [x, z] := by
    match h : (v : List ℕ).drop (k - 2) with
    | [x, z] => exact ⟨x, z, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [h] at htail_len
  have hperm_vu : (v : List ℕ).Perm y := by
    have h1 : (v : List ℕ).Perm (u : List ℕ) :=
      (List.perm_ext_iff_of_nodup hv.1 hu.1).mpr fun a => by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hv.2, hu.2]
    exact h1.trans hy_perm.symm
  have hperm_tail : [x, z].Perm [y.getD 0 0, y.getD 1 0] := by
    rw [hv_split, hxz] at hperm_vu
    conv_rhs at hperm_vu => rw [hy_eq]
    have := hperm_vu.trans (List.perm_append_comm (l₁ := [y.getD 0 0, y.getD 1 0]) (l₂ := y.drop 2))
    exact perm_cancel_left (l := y.drop 2) this
  have hcases : [x, z] = [y.getD 0 0, y.getD 1 0] ∨ [x, z] = [y.getD 1 0, y.getD 0 0] := by
    have hx : x ∈ [y.getD 0 0, y.getD 1 0] := hperm_tail.subset (by simp)
    have hz : z ∈ [y.getD 0 0, y.getD 1 0] := hperm_tail.subset (by simp)
    have hnd_t : [x, z].Nodup := hperm_tail.nodup_iff.mpr (by
      rw [hy_eq] at hy_nd; exact (List.nodup_append.mp hy_nd).1)
    have hne : x ≠ z := by simpa using hnd_t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hne
    · left; rfl
    · right; rfl
    · exact absurd rfl hne
  rcases hcases with hsame | hswap
  · exfalso; apply hnr
    have hv_eq : (v : List ℕ) = y.drop 2 ++ [y.getD 0 0, y.getD 1 0] := by
      rw [hv_split, hxz, hsame]
    have hrot_yv : y ~r (v : List ℕ) := by
      refine ⟨2, ?_⟩
      rw [hv_eq]
      conv_lhs => rw [hy_eq]
      exact List.rotate_append_length_eq [y.getD 0 0, y.getD 1 0] (y.drop 2)
    have hrot_uy : (u : List ℕ) ~r y := ⟨k - 1, rfl⟩
    exact List.IsRotated.trans hrot_uy hrot_yv
  · unfold tau2L
    rw [← hy_def, hv_split, hxz, hswap]

theorem slink_three_cases {k : ℕ} (hk : 3 ≤ k) {u v : Vtx k} (hs : SLink k 3 u v) :
    ∃ j : Fin 6, (v : List ℕ) = w3L k j (u : List ℕ) := by
  have hu := u.2
  have hv := v.2
  set y : List ℕ := (u : List ℕ).rotate (k - 1) with hy_def
  have hylen : y.length = k := by rw [hy_def, List.length_rotate, hu.length]
  have hy_perm : y.Perm (u : List ℕ) := List.rotate_perm _ _
  have hy_nd : y.Nodup := hy_perm.nodup_iff.mpr hu.1
  set a := y.getD 0 0
  set b := y.getD 1 0
  set c := y.getD 2 0
  have hy_eq : y = [a, b, c] ++ y.drop 3 := by
    have : y.take 3 = [a, b, c] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 _
        match i with
        | 0 =>
          have h0 : 0 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem' y 0 h0).symm
        | 1 =>
          have h1' : 1 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem' y 0 h1').symm
        | 2 =>
          have h2' : 2 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem' y 0 h2').symm
    rw [← this, List.take_append_drop]
  have hv_split : (v : List ℕ) = y.drop 3 ++ (v : List ℕ).drop (k - 3) := by
    have ht : (v : List ℕ).take (k - 3) = y.drop 3 := hs.symm
    rw [← ht, List.take_append_drop]
  have htail_len : ((v : List ℕ).drop (k - 3)).length = 3 := by
    rw [List.length_drop, hv.length]; omega
  obtain ⟨x, z, w, htail⟩ : ∃ x z w, (v : List ℕ).drop (k - 3) = [x, z, w] := by
    match h : (v : List ℕ).drop (k - 3) with
    | [x, z, w] => exact ⟨x, z, w, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [h] at htail_len
  have hperm_vu : (v : List ℕ).Perm y := by
    have h1 : (v : List ℕ).Perm (u : List ℕ) :=
      (List.perm_ext_iff_of_nodup hv.1 hu.1).mpr fun q => by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hv.2, hu.2]
    exact h1.trans hy_perm.symm
  have hperm_t : [x, z, w].Perm [a, b, c] := by
    rw [hv_split, htail] at hperm_vu
    conv_rhs at hperm_vu => rw [hy_eq]
    have := hperm_vu.trans (List.perm_append_comm (l₁ := [a, b, c]) (l₂ := y.drop 3))
    exact perm_cancel_left (l := y.drop 3) this
  have hnd_t : [x, z, w].Nodup := hperm_t.nodup_iff.mpr (by
    rw [hy_eq] at hy_nd; exact (List.nodup_append.mp hy_nd).1)
  have hxz : x ≠ z := fun h => (List.nodup_cons.mp hnd_t).1 (by simp [h])
  have hxw : x ≠ w := fun h => (List.nodup_cons.mp hnd_t).1 (by simp [h])
  have hzw : z ≠ w := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd_t).2).1 (by simp [h])
  have hx : x = a ∨ x = b ∨ x = c := by simpa using hperm_t.subset (by simp : x ∈ [x, z, w])
  have hz : z = a ∨ z = b ∨ z = c := by simpa using hperm_t.subset (by simp : z ∈ [x, z, w])
  have hw : w = a ∨ w = b ∨ w = c := by simpa using hperm_t.subset (by simp : w ∈ [x, z, w])
  have finish : ∀ j : Fin 6, w3Succ j y = y.drop 3 ++ [x, z, w] →
      ∃ j' : Fin 6, (v : List ℕ) = w3L k j' (u : List ℕ) := fun j hj =>
    ⟨j, by rw [hv_split, htail]; unfold w3L; rw [← hy_def, hj]⟩
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxz
    | exact absurd rfl hxw
    | exact absurd rfl hzw
    | exact finish ⟨0, by omega⟩ rfl
    | exact finish ⟨1, by omega⟩ rfl
    | exact finish ⟨2, by omega⟩ rfl
    | exact finish ⟨3, by omega⟩ rfl
    | exact finish ⟨4, by omega⟩ rfl
    | exact finish ⟨5, by omega⟩ rfl

theorem mc_piece_getElem {k : ℕ} (hk : 2 ≤ k) {P : List (Vtx k)}
    (hd : List.IsChain (SLink k 2) P)
    (hnd : List.Pairwise (fun u v : Vtx k => ¬ ((u : List ℕ) ~r (v : List ℕ))) P)
    (hP : P ≠ []) (i : ℕ) (hi : i < P.length) :
    ((P[i]'hi : Vtx k) : List ℕ) = (tau2L k)^[i] ((P.head hP : Vtx k) : List ℕ) := by
  induction i with
  | zero => simp [List.head_eq_getElem]
  | succ i ih =>
    have hi0 : i < P.length := by omega
    have hlink := List.isChain_iff_getElem.mp hd i (by omega)
    have hnr := List.pairwise_iff_getElem.mp hnd i (i + 1) hi0 hi (by omega)
    rw [Function.iterate_succ_apply', ← ih hi0]
    exact slink_two_eq_tau2L hk hlink hnr

theorem mc_head_isModel {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L) :
    ∀ {i : ℕ} (hi : i < L.length) {j : ℕ} (hj : j < (L[i]'hi).length),
      (((L[i]'hi)[j]'hj : Vtx k) : List ℕ) =
        (tau2L k)^[j] (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) := by
  intro i hi j hj
  have hmem : L[i]'hi ∈ L := List.getElem_mem hi
  have hpw := (List.pairwise_flatten.mp hL.classes).1 _ hmem
  exact mc_piece_getElem (by omega) (hL.doors _ hmem) hpw (hL.pieces_ne _ hmem) j hj

theorem mc_step_head {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i : ℕ} (hi : i + 1 < L.length) :
    ∃ s : Fin 6,
      (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) =
        pNext k (L[i]'(by omega)).length s
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx k) : List ℕ) := by
  have hi0 : i < L.length := by omega
  have hPne := hL.pieces_ne _ (List.getElem_mem hi0)
  have hQne := hL.pieces_ne _ (List.getElem_mem hi)
  have hseam := List.isChain_iff_getElem.mp hL.seams i hi hPne hQne
  obtain ⟨s, hs⟩ := slink_three_cases hk hseam
  refine ⟨s, ?_⟩
  have hlast : (((L[i]'hi0).getLast hPne : Vtx k) : List ℕ) =
      (tau2L k)^[(L[i]'hi0).length - 1] (((L[i]'hi0).head hPne : Vtx k) : List ℕ) := by
    rw [List.getLast_eq_getElem]
    exact mc_head_isModel hk hL hi0 (by have := List.length_pos_iff.mpr hPne; omega)
  rw [hs, hlast]
  rfl

theorem mc_distinct_not_rot {k : ℕ} {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length)
    (hj₁ : j₁ < (L[i₁]'hi₁).length) (hj₂ : j₂ < (L[i₂]'hi₂).length)
    (hlt : i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) :
    ¬ ((((L[i₁]'hi₁)[j₁]'hj₁ : Vtx k) : List ℕ) ~r (((L[i₂]'hi₂)[j₂]'hj₂ : Vtx k) : List ℕ)) := by
  have hpf := List.pairwise_flatten.mp hL.classes
  rcases hlt with h | ⟨rfl, hj⟩
  · have hrel := List.pairwise_iff_getElem.mp hpf.2 i₁ i₂ hi₁ hi₂ h
    exact hrel _ (List.getElem_mem hj₁) _ (List.getElem_mem hj₂)
  · have hpw := hpf.1 _ (List.getElem_mem hi₁)
    exact List.pairwise_iff_getElem.mp hpw j₁ j₂ hj₁ hj₂ hj

theorem mc_step_applyP {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i : ℕ} (hi : i + 1 < L.length) {w π : List ℕ} (hπ : π.length = k)
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx k) : List ℕ) = applyP π w) :
    ∃ s : Fin 6,
      (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) =
        applyP (pNext k (L[i]'(by omega)).length s π) w := by
  obtain ⟨s, hs⟩ := mc_step_head hk hL hi
  exact ⟨s, by rw [hs, hhead, applyP_pNext s π w hπ hk]⟩

theorem mc_block_applyP {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i j : ℕ} (hi : i < L.length) (hj : j < (L[i]'hi).length) {w π : List ℕ} (hπ : π.length = k)
    (hhead : (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) = applyP π w) :
    (((L[i]'hi)[j]'hj : Vtx k) : List ℕ) = applyP ((tau2L k)^[j] π) w := by
  rw [mc_head_isModel hk hL hi hj, hhead, ← applyP_tau2L_iter π w hπ (by omega)]

/-! ## Section 2: Exact `k = 9` Forced-`SIG3`, Forbidden Words & `rowTmpl9` Bridge -/

def id9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]

theorem id9_len : id9.length = 9 := rfl
theorem id9_eq_range : id9 = List.range 9 := rfl

def tau2_9 : List ℕ → List ℕ
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8] => [a1, a2, a3, a4, a5, a6, a7, a0, a8]
  | l => tau2L 9 l

theorem tau2_9_eq_tau2L (π : List ℕ) (h : π.length = 9) : tau2_9 π = tau2L 9 π := by
  match π with
  | [_, _, _, _, _, _, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h

def w3_9 (j : Fin 6) : List ℕ → List ℕ
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8] =>
    match j.val with
    | 0 => [a2, a3, a4, a5, a6, a7, a1, a0, a8]
    | 1 => [a2, a3, a4, a5, a6, a7, a8, a1, a0]
    | 2 => [a2, a3, a4, a5, a6, a7, a0, a8, a1]
    | 3 => [a2, a3, a4, a5, a6, a7, a1, a8, a0]
    | 4 => [a2, a3, a4, a5, a6, a7, a8, a0, a1]
    | _ => [a2, a3, a4, a5, a6, a7, a0, a1, a8]
  | l => w3L 9 j l

theorem w3_9_eq_w3L (j : Fin 6) (π : List ℕ) (h : π.length = 9) : w3_9 j π = w3L 9 j π := by
  match π with
  | [_, _, _, _, _, _, _, _, _] =>
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h

def iterTau2_9 : ℕ → List ℕ → List ℕ
  | 0, π => π
  | n + 1, π => iterTau2_9 n (tau2_9 π)

theorem iterTau2_9_eq (n : ℕ) (π : List ℕ) (h : π.length = 9) :
    iterTau2_9 n π = (tau2L 9)^[n] π := by
  induction n generalizing π with
  | zero => rfl
  | succ n ih =>
    simp only [iterTau2_9, Function.iterate_succ_apply]
    rw [tau2_9_eq_tau2L π h]
    exact ih (tau2L 9 π) (tau2L_length (by omega) h)

def pnext9 (sz : ℕ) (j : Fin 6) (π : List ℕ) : List ℕ :=
  w3_9 j (iterTau2_9 (sz - 1) π)

theorem pnext9_eq (sz : ℕ) (j : Fin 6) (π : List ℕ) (h : π.length = 9) :
    pnext9 sz j π = pNext 9 sz j π := by
  unfold pnext9 pNext
  rw [iterTau2_9_eq (sz - 1) π h]
  exact w3_9_eq_w3L j _ (tau2L_iter_length (by omega) h (sz - 1))

private theorem pnext9_len (sz : ℕ) (j : Fin 6) {π : List ℕ} (h : π.length = 9) :
    (pnext9 sz j π).length = 9 := by
  rw [pnext9_eq sz j π h]; exact pNext_length (by omega) j h

theorem pnext9_applyP (sz : ℕ) (j : Fin 6) {π w : List ℕ} (hπ : π.length = 9) :
    applyP (pnext9 sz j id9) (applyP π w) = applyP (pnext9 sz j π) w := by
  rw [pnext9_eq sz j id9 id9_len, pnext9_eq sz j π hπ,
      applyP_pNext j id9 (applyP π w) id9_len (by omega),
      applyP_pNext j π w hπ (by omega)]
  have hid : applyP id9 (applyP π w) = applyP π w := by
    rw [id9_eq_range, applyP_range_eq (by simp [applyP, hπ])]
  rw [hid]

def isRot9 (a b : List ℕ) : Bool :=
  match a with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] =>
    b == [x0, x1, x2, x3, x4, x5, x6, x7, x8] ||
    b == [x1, x2, x3, x4, x5, x6, x7, x8, x0] ||
    b == [x2, x3, x4, x5, x6, x7, x8, x0, x1] ||
    b == [x3, x4, x5, x6, x7, x8, x0, x1, x2] ||
    b == [x4, x5, x6, x7, x8, x0, x1, x2, x3] ||
    b == [x5, x6, x7, x8, x0, x1, x2, x3, x4] ||
    b == [x6, x7, x8, x0, x1, x2, x3, x4, x5] ||
    b == [x7, x8, x0, x1, x2, x3, x4, x5, x6] ||
    b == [x8, x0, x1, x2, x3, x4, x5, x6, x7]
  | _ => false

theorem isRotated_of_isRot9 {a b : List ℕ} (h : isRot9 a b = true) : a ~r b := by
  match a with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] =>
    unfold isRot9 at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [isRot9] at h

def pieceBlocks9 (π : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => π :: pieceBlocks9 (tau2_9 π) n

def clashPair9 (π1 : List ℕ) (sz1 : ℕ) (π2 : List ℕ) (sz2 : ℕ) : Bool :=
  (pieceBlocks9 π1 sz1).any fun a => (pieceBlocks9 π2 sz2).any fun b => isRot9 a b

theorem mem_pieceBlocks9 {π : List ℕ} (hπ : π.length = 9) {sz : ℕ} {x : List ℕ}
    (hx : x ∈ pieceBlocks9 π sz) :
    ∃ b < sz, x = (tau2L 9)^[b] π := by
  induction sz generalizing π with
  | zero => simp [pieceBlocks9] at hx
  | succ sz ih =>
    simp only [pieceBlocks9, List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact ⟨0, by omega, rfl⟩
    · have hlen1 : (tau2_9 π).length = 9 := by
        rw [tau2_9_eq_tau2L π hπ]; exact tau2L_length (by omega) hπ
      obtain ⟨b, hb, rfl⟩ := ih hlen1 htail
      refine ⟨b + 1, by omega, ?_⟩
      rw [tau2_9_eq_tau2L π hπ, Function.iterate_succ_apply]

theorem no_clashPair9 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length) (hlt : i₁ < i₂)
    {w π₁ π₂ : List ℕ} (hπ₁ : π₁.length = 9) (hπ₂ : π₂.length = 9)
    (h1 : (((L[i₁]'hi₁).head (hL.pieces_ne _ (List.getElem_mem hi₁)) : Vtx 9) : List ℕ) = applyP π₁ w)
    (h2 : (((L[i₂]'hi₂).head (hL.pieces_ne _ (List.getElem_mem hi₂)) : Vtx 9) : List ℕ) = applyP π₂ w)
    (hc : clashPair9 π₁ (L[i₁]'hi₁).length π₂ (L[i₂]'hi₂).length = true) : False := by
  unfold clashPair9 at hc
  rw [List.any_eq_true] at hc
  obtain ⟨a, ha, hb'⟩ := hc
  rw [List.any_eq_true] at hb'
  obtain ⟨b, hb, hrot⟩ := hb'
  obtain ⟨j₁, hj₁, rfl⟩ := mem_pieceBlocks9 hπ₁ ha
  obtain ⟨j₂, hj₂, rfl⟩ := mem_pieceBlocks9 hπ₂ hb
  apply mc_distinct_not_rot hL hi₁ hi₂ hj₁ hj₂ (Or.inl hlt)
  rw [mc_block_applyP (by omega) hL hi₁ hj₁ hπ₁ h1,
      mc_block_applyP (by omega) hL hi₂ hj₂ hπ₂ h2]
  exact isRotated_applyP (isRotated_of_isRot9 hrot)

private theorem head_eq_applyP_id9 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i < L.length) :
    (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP id9 (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) := by
  rw [id9_eq_range, applyP_range_eq ((L[i]'hi).head _).2.length]

private theorem step_pnext9 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 1 < L.length) {w π : List ℕ} (hπ : π.length = 9)
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) = applyP π w) :
    ∃ j : Fin 6,
      (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
        applyP (pnext9 (L[i]'(by omega)).length j π) w := by
  obtain ⟨j, hj⟩ := mc_step_applyP (by omega) hL hi hπ hhead
  exact ⟨j, by rwa [pnext9_eq _ j π hπ]⟩

private abbrev f0 : Fin 6 := ⟨0, by omega⟩

private def forced2_ok (sz1 sz2 : ℕ) : Bool :=
  (List.finRange 6).all fun j => j == f0 || clashPair9 id9 sz1 (pnext9 sz1 j id9) sz2

private theorem forced2_sound {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 1 < L.length) {sz1 sz2 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1) (h1 : (L[i + 1]'hi).length = sz2)
    (hok : forced2_ok sz1 sz2 = true) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (pnext9 sz1 f0 id9)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) := by
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  obtain ⟨j, hj⟩ := step_pnext9 hL hi id9_len hw0
  rw [h0] at hj
  by_cases hj0 : j = f0
  · rw [hj0] at hj; exact hj
  · exfalso
    unfold forced2_ok at hok
    have hc := List.all_eq_true.mp hok j (List.mem_finRange j)
    have hf : (j == f0) = false := beq_eq_false_iff_ne.mpr hj0
    rw [hf, Bool.false_or] at hc
    exact no_clashPair9 hL (by omega) hi (by omega) id9_len (pnext9_len sz1 j id9_len) hw0 hj (by rwa [h0, h1])

private def forced3_ok (sz1 sz2 sz3 : ℕ) : Bool :=
  (List.finRange 6).all fun j1 =>
    (List.finRange 6).all fun j2 =>
      let p1 := pnext9 sz1 j1 id9
      let p2 := pnext9 sz2 j2 p1
      (j1 == f0 && j2 == f0) ||
        clashPair9 id9 sz1 p1 sz2 ||
        clashPair9 id9 sz1 p2 sz3 ||
        clashPair9 p1 sz2 p2 sz3

private theorem forced3_sound {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length) {sz1 sz2 sz3 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1)
    (h1 : (L[i + 1]'(by omega)).length = sz2)
    (h2 : (L[i + 2]'hi).length = sz3)
    (hok : forced3_ok sz1 sz2 sz3 = true) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
        applyP (pnext9 sz1 f0 id9)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
        applyP (pnext9 sz2 f0 (pnext9 sz1 f0 id9))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) := by
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext9 hL (i := i) (by omega) id9_len hw0
  rw [h0] at hj1
  have hp1_len := pnext9_len sz1 j1 id9_len
  obtain ⟨j2, hj2⟩ := step_pnext9 hL (i := i + 1) hi hp1_len hj1
  rw [h1] at hj2
  have hp2_len := pnext9_len sz2 j2 hp1_len
  by_cases h00 : j1 = f0 ∧ j2 = f0
  · rcases h00 with ⟨hj10, hj20⟩
    rw [hj10] at hj1
    rw [hj10, hj20] at hj2
    exact ⟨hj1, hj2⟩
  · exfalso
    unfold forced3_ok at hok
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hok j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
    have hf : (j1 == f0 && j2 == f0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h10 : j1 = f0
      · right; intro he; exact h00 ⟨h10, he⟩
      · left; exact h10
    simp only [hf, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with (c01 | c02) | c12
    · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id9_len hp1_len hw0 hj1 (by rwa [h0, h1])
    · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 2) (by omega) hi (by omega) id9_len hp2_len hw0 hj2 (by rwa [h0, h2])
    · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 2) (by omega) hi (by omega) hp1_len hp2_len hj1 hj2 (by rwa [h1, h2])

theorem slink3_0_0 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : (L[i]'(by omega)).length = 8) (h1 : (L[i + 1]'hi).length = 8) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (pnext9 8 f0 id9)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) :=
  forced2_sound hL hi h0 h1 (by decide)

theorem slink3_0_1 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : (L[i]'(by omega)).length = 8) (h1 : (L[i + 1]'hi).length = 7) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (pnext9 8 f0 id9)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) :=
  forced2_sound hL hi h0 h1 (by decide)

theorem slink3_1_0 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : (L[i]'(by omega)).length = 7) (h1 : (L[i + 1]'hi).length = 8) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (pnext9 7 f0 id9)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) :=
  forced2_sound hL hi h0 h1 (by decide)

theorem slink3_2_0_0 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 6)
    (h1 : (L[i + 1]'(by omega)).length = 8)
    (h2 : (L[i + 2]'hi).length = 8) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
        applyP (pnext9 6 f0 id9)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
        applyP (pnext9 8 f0 (pnext9 6 f0 id9))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) :=
  forced3_sound hL hi h0 h1 h2 (by decide)

theorem slink3_0_0_2 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 8)
    (h1 : (L[i + 1]'(by omega)).length = 8)
    (h2 : (L[i + 2]'hi).length = 6) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
        applyP (pnext9 8 f0 id9)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
        applyP (pnext9 8 f0 (pnext9 8 f0 id9))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) :=
  forced3_sound hL hi h0 h1 h2 (by decide)

private theorem chk_no_0_1_0 :
    clashPair9 id9 8 (pnext9 7 f0 (pnext9 8 f0 id9)) 8 = true := by decide

theorem no_0_1_0 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 8)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'hi).length = 8) : False := by
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  have hw1 := slink3_0_1 hL (i := i) (by omega) h0 h1
  have hw2 := slink3_1_0 hL (i := i + 1) hi h1 h2
  rw [hw1, pnext9_applyP 7 f0 (pnext9_len 8 f0 id9_len)] at hw2
  exact no_clashPair9 hL (i₁ := i) (i₂ := i + 2) (by omega) hi (by omega) id9_len
    (pnext9_len 7 f0 (pnext9_len 8 f0 id9_len)) hw0 hw2 (by rw [h0, h2]; exact chk_no_0_1_0)

private def forbid3_ok (sz1 sz2 sz3 : ℕ) : Bool :=
  (List.finRange 6).all fun j1 =>
    (List.finRange 6).all fun j2 =>
      let p1 := pnext9 sz1 j1 id9
      let p2 := pnext9 sz2 j2 p1
      clashPair9 id9 sz1 p1 sz2 ||
      clashPair9 id9 sz1 p2 sz3 ||
      clashPair9 p1 sz2 p2 sz3

private theorem forbid3_sound {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length) {sz1 sz2 sz3 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1)
    (h1 : (L[i + 1]'(by omega)).length = sz2)
    (h2 : (L[i + 2]'hi).length = sz3)
    (hok : forbid3_ok sz1 sz2 sz3 = true) : False := by
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext9 hL (i := i) (by omega) id9_len hw0
  rw [h0] at hj1
  have hp1_len := pnext9_len sz1 j1 id9_len
  obtain ⟨j2, hj2⟩ := step_pnext9 hL (i := i + 1) hi hp1_len hj1
  rw [h1] at hj2
  have hp2_len := pnext9_len sz2 j2 hp1_len
  unfold forbid3_ok at hok
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hok j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
  simp only [Bool.or_eq_true] at hc
  rcases hc with (c01 | c02) | c12
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id9_len hp1_len hw0 hj1 (by rwa [h0, h1])
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 2) (by omega) hi (by omega) id9_len hp2_len hw0 hj2 (by rwa [h0, h2])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 2) (by omega) hi (by omega) hp1_len hp2_len hj1 hj2 (by rwa [h1, h2])

theorem no_1_1_0 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'hi).length = 8) : False :=
  forbid3_sound hL hi h0 h1 h2 (by decide)

theorem no_0_1_1 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 8)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'hi).length = 7) : False :=
  forbid3_sound hL hi h0 h1 h2 (by decide)

private theorem chk_no_0_0_1_2 :
    (List.finRange 6).all (fun j =>
      let p1 := pnext9 8 f0 id9
      let p2 := pnext9 8 f0 p1
      let p3 := pnext9 7 j p2
      clashPair9 id9 8 p3 6 || clashPair9 p1 8 p3 6 || clashPair9 p2 7 p3 6) = true := by decide

private theorem chk_no_0_0_2_1_0_0 :
    (List.finRange 6).all (fun j =>
      let p1 := pnext9 8 f0 id9
      let p2 := pnext9 8 f0 p1
      let p3 := pnext9 6 j p2
      let p4 := pnext9 7 f0 p3
      let p5 := pnext9 8 f0 p4
      clashPair9 id9 8 p3 7 || clashPair9 p1 8 p3 7 || clashPair9 p2 6 p3 7 ||
      clashPair9 id9 8 p4 8 || clashPair9 p1 8 p4 8 || clashPair9 p2 6 p4 8 ||
      clashPair9 id9 8 p5 8 || clashPair9 p1 8 p5 8 || clashPair9 p2 6 p5 8 ||
      clashPair9 p3 7 p5 8) = true := by decide

theorem no_0_0_1_2 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 3 < L.length)
    (h0 : (L[i]'(by omega)).length = 8)
    (h1 : (L[i + 1]'(by omega)).length = 8)
    (h2 : (L[i + 2]'(by omega)).length = 7)
    (h3 : (L[i + 3]'hi).length = 6) : False := by
  have p1_eq := pnext9_len 8 f0 id9_len
  have p2_eq := pnext9_len 8 f0 p1_eq
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  have hw1 := slink3_0_0 hL (i := i) (by omega) h0 h1
  have hw2 := slink3_0_1 hL (i := i + 1) (by omega) h1 h2
  rw [hw1, pnext9_applyP 8 f0 p1_eq] at hw2
  obtain ⟨j, hj⟩ := step_pnext9 hL (i := i + 2) hi p2_eq hw2
  rw [h2] at hj
  have hc := List.all_eq_true.mp chk_no_0_0_1_2 j (List.mem_finRange j)
  have hp3_len := pnext9_len 7 j p2_eq
  simp only [Bool.or_eq_true] at hc
  rcases hc with (c03 | c13) | c23
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 3) (by omega) hi (by omega) id9_len hp3_len hw0 hj (by rwa [h0, h3])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 3) (by omega) hi (by omega) p1_eq hp3_len hw1 hj (by rwa [h1, h3])
  · exact no_clashPair9 hL (i₁ := i + 2) (i₂ := i + 3) (by omega) hi (by omega) p2_eq hp3_len hw2 hj (by rwa [h2, h3])

theorem no_0_0_2_1_0_0 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 5 < L.length)
    (h0 : (L[i]'(by omega)).length = 8)
    (h1 : (L[i + 1]'(by omega)).length = 8)
    (h2 : (L[i + 2]'(by omega)).length = 6)
    (h3 : (L[i + 3]'(by omega)).length = 7)
    (h4 : (L[i + 4]'(by omega)).length = 8)
    (h5 : (L[i + 5]'hi).length = 8) : False := by
  have p1_eq := pnext9_len 8 f0 id9_len
  have p2_eq := pnext9_len 8 f0 p1_eq
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  obtain ⟨hw1, hw2⟩ := slink3_0_0_2 hL (i := i) (by omega) h0 h1 h2
  obtain ⟨j, hj⟩ := step_pnext9 hL (i := i + 2) (by omega) p2_eq hw2
  rw [h2] at hj
  have hp3_len := pnext9_len 6 j p2_eq
  have hw4 := slink3_1_0 hL (i := i + 3) (by omega) h3 h4
  rw [hj, pnext9_applyP 7 f0 hp3_len] at hw4
  have hp4_len := pnext9_len 7 f0 hp3_len
  have hw5 := slink3_0_0 hL (i := i + 4) hi h4 h5
  rw [hw4, pnext9_applyP 8 f0 hp4_len] at hw5
  have hp5_len := pnext9_len 8 f0 hp4_len
  have hc := List.all_eq_true.mp chk_no_0_0_2_1_0_0 j (List.mem_finRange j)
  simp only [Bool.or_eq_true] at hc
  rcases hc with ((((((((c03 | c13) | c23) | c04) | c14) | c24) | c05) | c15) | c25) | c35
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 3) (by omega) (by omega) (by omega) id9_len hp3_len hw0 hj (by rwa [h0, h3])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 3) (by omega) (by omega) (by omega) p1_eq hp3_len hw1 hj (by rwa [h1, h3])
  · exact no_clashPair9 hL (i₁ := i + 2) (i₂ := i + 3) (by omega) (by omega) (by omega) p2_eq hp3_len hw2 hj (by rwa [h2, h3])
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 4) (by omega) (by omega) (by omega) id9_len hp4_len hw0 hw4 (by rwa [h0, h4])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 4) (by omega) (by omega) (by omega) p1_eq hp4_len hw1 hw4 (by rwa [h1, h4])
  · exact no_clashPair9 hL (i₁ := i + 2) (i₂ := i + 4) (by omega) (by omega) (by omega) p2_eq hp4_len hw2 hw4 (by rwa [h2, h4])
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 5) (by omega) hi (by omega) id9_len hp5_len hw0 hw5 (by rwa [h0, h5])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 5) (by omega) hi (by omega) p1_eq hp5_len hw1 hw5 (by rwa [h1, h5])
  · exact no_clashPair9 hL (i₁ := i + 2) (i₂ := i + 5) (by omega) hi (by omega) p2_eq hp5_len hw2 hw5 (by rwa [h2, h5])
  · exact no_clashPair9 hL (i₁ := i + 3) (i₂ := i + 5) (by omega) hi (by omega) hp3_len hp5_len hj hw5 (by rwa [h3, h5])

def stepZeros9 : ℕ → List ℕ → List ℕ
  | 0, π => π
  | n + 1, π => stepZeros9 n (pnext9 8 f0 π)

theorem stepZeros9_length (n : ℕ) {π : List ℕ} (hπ : π.length = 9) :
    (stepZeros9 n π).length = 9 := by
  induction n generalizing π with
  | zero => exact hπ
  | succ n ih => exact ih (pnext9_len 8 f0 hπ)

theorem mc_run_zeros9 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i m : ℕ} (hi : i + m < L.length) {w π : List ℕ} (hπ : π.length = 9)
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) = applyP π w)
    (hz : ∀ t (ht : t ≤ m), (L[i + t]'(by omega)).length = 8) :
    (((L[i + m]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (stepZeros9 m π) w := by
  induction m generalizing i π with
  | zero => simpa [stepZeros9] using hhead
  | succ m ih =>
    have h0 := hz 0 (by omega)
    have h1 := hz 1 (by omega)
    have hnext := slink3_0_0 hL (i := i) (by omega) (by simpa using h0) h1
    rw [hhead, pnext9_applyP 8 f0 hπ] at hnext
    have hstep := ih (i := i + 1) (by omega) (pnext9_len 8 f0 hπ) hnext
      (fun t ht => by
        have := hz (t + 1) (by omega)
        have heq : i + 1 + t = i + (t + 1) := by omega
        simpa [heq] using this)
    have heq : i + 1 + m = i + (m + 1) := by omega
    simpa [stepZeros9, heq] using hstep

private def forbid_d_06_d2 (sz1 sz2 : ℕ) : Bool :=
  (List.finRange 6).all fun j1 =>
    let p_z0 := pnext9 sz1 j1 id9
    let p_z5 := stepZeros9 5 p_z0
    (List.finRange 6).all fun j2 =>
      let p_end := pnext9 8 j2 p_z5
      clashPair9 id9 sz1 p_z0 8 ||
      clashPair9 id9 sz1 p_z5 8 ||
      clashPair9 id9 sz1 p_end sz2 ||
      clashPair9 p_z0 8 p_z5 8 ||
      clashPair9 p_z0 8 p_end sz2 ||
      clashPair9 p_z5 8 p_end sz2

private theorem forbid_d_06_d2_sound {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 7 < L.length) {sz1 sz2 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1)
    (hz : ∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ 6), (L[i + t]'(by omega)).length = 8)
    (h7 : (L[i + 7]'hi).length = sz2)
    (hok : forbid_d_06_d2 sz1 sz2 = true) : False := by
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext9 hL (i := i) (by omega) id9_len hw0
  rw [h0] at hj1
  have hpz0_len := pnext9_len sz1 j1 id9_len
  have hpz5_eq := mc_run_zeros9 hL (i := i + 1) (m := 5) (by omega) hpz0_len hj1
    (fun t ht => by
      have := hz (t + 1) (by omega) (by omega)
      have heq : i + 1 + t = i + (t + 1) := by omega
      simpa [heq] using this)
  have hpz5_len := stepZeros9_length 5 hpz0_len
  obtain ⟨j2, hj2⟩ := step_pnext9 hL (i := i + 6) (by omega) hpz5_len hpz5_eq
  rw [hz 6 (by omega) (by omega)] at hj2
  have hpend_len := pnext9_len 8 j2 hpz5_len
  unfold forbid_d_06_d2 at hok
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hok j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
  simp only [Bool.or_eq_true] at hc
  rcases hc with ((((c01 | c06) | c07) | c16) | c17) | c67
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id9_len hpz0_len hw0 hj1
      (by rwa [h0, hz 1 (by omega) (by omega)])
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 6) (by omega) (by omega) (by omega) id9_len hpz5_len hw0 hpz5_eq
      (by rwa [h0, hz 6 (by omega) (by omega)])
  · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 7) (by omega) hi (by omega) id9_len hpend_len hw0 hj2
      (by rwa [h0, h7])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 6) (by omega) (by omega) (by omega) hpz0_len hpz5_len hj1 hpz5_eq
      (by rwa [hz 1 (by omega) (by omega), hz 6 (by omega) (by omega)])
  · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 7) (by omega) hi (by omega) hpz0_len hpend_len hj1 hj2
      (by rwa [hz 1 (by omega) (by omega), h7])
  · exact no_clashPair9 hL (i₁ := i + 6) (i₂ := i + 7) (by omega) hi (by omega) hpz5_len hpend_len hpz5_eq hj2
      (by rwa [hz 6 (by omega) (by omega), h7])

private theorem chk_d7_8 : forbid_d_06_d2 7 8 = true := by decide
private theorem chk_d7_7 : forbid_d_06_d2 7 7 = true := by decide
private theorem chk_d7_6 : forbid_d_06_d2 7 6 = true := by decide
private theorem chk_d7_5 : forbid_d_06_d2 7 5 = true := by decide
private theorem chk_d6_8 : forbid_d_06_d2 6 8 = true := by decide
private theorem chk_d6_7 : forbid_d_06_d2 6 7 = true := by decide
private theorem chk_d6_6 : forbid_d_06_d2 6 6 = true := by decide
private theorem chk_d6_5 : forbid_d_06_d2 6 5 = true := by decide
private theorem chk_d5_8 : forbid_d_06_d2 5 8 = true := by decide
private theorem chk_d5_7 : forbid_d_06_d2 5 7 = true := by decide
private theorem chk_d5_6 : forbid_d_06_d2 5 6 = true := by decide
private theorem chk_d5_5 : forbid_d_06_d2 5 5 = true := by decide
private theorem chk_d4_8 : forbid_d_06_d2 4 8 = true := by decide
private theorem chk_d4_7 : forbid_d_06_d2 4 7 = true := by decide
private theorem chk_d4_6 : forbid_d_06_d2 4 6 = true := by decide
private theorem chk_d4_5 : forbid_d_06_d2 4 5 = true := by decide

theorem no_d_06_d2 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 7 < L.length) {d d2 : ℕ}
    (hd : 1 ≤ d ∧ d ≤ 4) (hd2 : d2 ≤ 3)
    (h0 : (L[i]'(by omega)).length = 8 - d)
    (hz : ∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ 6), (L[i + t]'(by omega)).length = 8)
    (h7 : (L[i + 7]'hi).length = 8 - d2) : False := by
  apply forbid_d_06_d2_sound hL hi h0 hz h7
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : d2 = 0 ∨ d2 = 1 ∨ d2 = 2 ∨ d2 = 3) with rfl | rfl | rfl | rfl
  · exact chk_d7_8
  · exact chk_d7_7
  · exact chk_d7_6
  · exact chk_d7_5
  · exact chk_d6_8
  · exact chk_d6_7
  · exact chk_d6_6
  · exact chk_d6_5
  · exact chk_d5_8
  · exact chk_d5_7
  · exact chk_d5_6
  · exact chk_d5_5
  · exact chk_d4_8
  · exact chk_d4_7
  · exact chk_d4_6
  · exact chk_d4_5

/-- Forced `SIG3` on seam `0 → 3` in `[2, 0^5, 3, 0^3]` (`[6, 8, 8, 8, 8, 8, 5, 8, 8, 8]`)! -/
private theorem chk_forced_2_05_3_03 :
    let p1 := pnext9 6 f0 id9
    let p5 := stepZeros9 4 p1
    (List.finRange 6).all (fun j1 =>
      let p6 := pnext9 8 j1 p5
      (List.finRange 6).all (fun j2 =>
        let p7 := pnext9 5 j2 p6
        let p9 := stepZeros9 2 p7
        (j1 == f0) ||
        clashPair9 id9 6 p6 5 || clashPair9 p1 8 p6 5 || clashPair9 p5 8 p6 5 ||
        clashPair9 id9 6 p7 8 || clashPair9 p1 8 p7 8 || clashPair9 p5 8 p7 8 ||
        clashPair9 id9 6 p9 8 || clashPair9 p1 8 p9 8 || clashPair9 p5 8 p9 8 ||
        clashPair9 p6 5 p9 8)) = true := by decide

theorem slink3_2_05_3_03 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 9 < L.length)
    (h0 : (L[i]'(by omega)).length = 6)
    (hz1 : ∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ 5), (L[i + t]'(by omega)).length = 8)
    (h6 : (L[i + 6]'(by omega)).length = 5)
    (hz2 : ∀ t (ht1 : 7 ≤ t) (ht2 : t ≤ 9), (L[i + t]'(by omega)).length = 8) :
    (((L[i + 6]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
      applyP (pnext9 8 f0 id9)
        (((L[i + 5]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
  have hw0 := head_eq_applyP_id9 hL (i := i) (by omega)
  have hw1 := (slink3_2_0_0 hL (i := i) (by omega) h0 (hz1 1 (by omega) (by omega)) (hz1 2 (by omega) (by omega))).1
  have hp1_len := pnext9_len 6 f0 id9_len
  have hw5 := mc_run_zeros9 hL (i := i + 1) (m := 4) (by omega) hp1_len hw1
    (fun t ht => by
      have := hz1 (t + 1) (by omega) (by omega)
      have heq : i + 1 + t = i + (t + 1) := by omega
      simpa [heq] using this)
  have hp5_len := stepZeros9_length 4 hp1_len
  obtain ⟨j1, hj1⟩ := step_pnext9 hL (i := i + 5) (by omega) hp5_len hw5
  rw [hz1 5 (by omega) (by omega)] at hj1
  have hp6_len := pnext9_len 8 j1 hp5_len
  obtain ⟨j2, hj2⟩ := step_pnext9 hL (i := i + 6) (by omega) hp6_len hj1
  rw [h6] at hj2
  have hp7_len := pnext9_len 5 j2 hp6_len
  have hw9 := mc_run_zeros9 hL (i := i + 7) (m := 2) hi hp7_len hj2
    (fun t ht => by
      have := hz2 (t + 7) (by omega) (by omega)
      have heq : i + 7 + t = i + (t + 7) := by omega
      simpa [heq] using this)
  have hp9_len := stepZeros9_length 2 hp7_len
  by_cases hj10 : j1 = f0
  · rw [hj10] at hj1
    rw [hj1, ← pnext9_applyP 8 f0 hp5_len, ← hw5]
  · exfalso
    have hc := List.all_eq_true.mp (List.all_eq_true.mp chk_forced_2_05_3_03 j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
    have hf : (j1 == f0) = false := beq_eq_false_iff_ne.mpr hj10
    simp only [hf, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with (((((((((c06 | c16) | c56) | c07) | c17) | c57) | c09) | c19) | c59) | c69)
    · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 6) (by omega) (by omega) (by omega) id9_len hp6_len hw0 hj1 (by rwa [h0, h6])
    · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 6) (by omega) (by omega) (by omega) hp1_len hp6_len hw1 hj1 (by rwa [hz1 1 (by omega) (by omega), h6])
    · exact no_clashPair9 hL (i₁ := i + 5) (i₂ := i + 6) (by omega) (by omega) (by omega) hp5_len hp6_len hw5 hj1 (by rwa [hz1 5 (by omega) (by omega), h6])
    · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 7) (by omega) (by omega) (by omega) id9_len hp7_len hw0 hj2 (by rwa [h0, hz2 7 (by omega) (by omega)])
    · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 7) (by omega) (by omega) (by omega) hp1_len hp7_len hw1 hj2 (by rwa [hz1 1 (by omega) (by omega), hz2 7 (by omega) (by omega)])
    · exact no_clashPair9 hL (i₁ := i + 5) (i₂ := i + 7) (by omega) (by omega) (by omega) hp5_len hp7_len hw5 hj2 (by rwa [hz1 5 (by omega) (by omega), hz2 7 (by omega) (by omega)])
    · exact no_clashPair9 hL (i₁ := i) (i₂ := i + 9) (by omega) hi (by omega) id9_len hp9_len hw0 hw9 (by rwa [h0, hz2 9 (by omega) (by omega)])
    · exact no_clashPair9 hL (i₁ := i + 1) (i₂ := i + 9) (by omega) hi (by omega) hp1_len hp9_len hw1 hw9 (by rwa [hz1 1 (by omega) (by omega), hz2 9 (by omega) (by omega)])
    · exact no_clashPair9 hL (i₁ := i + 5) (i₂ := i + 9) (by omega) hi (by omega) hp5_len hp9_len hw5 hw9 (by rwa [hz1 5 (by omega) (by omega), hz2 9 (by omega) (by omega)])
    · exact no_clashPair9 hL (i₁ := i + 6) (i₂ := i + 9) (by omega) hi (by omega) hp6_len hp9_len hj1 hw9 (by rwa [h6, hz2 9 (by omega) (by omega)])

/-! ### Exact `rowTmpl9` / `g9` / `h9` / `gh9` / `gh29` / `gh39` Bridge -/

theorem rowTmpl9_length (j : Fin 6) : (rowTmpl9.getD j.val []).length = 9 := by
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => omega

theorem rowTmpl9_step_0 : pnext9 6 f0 (rowTmpl9.getD 0 []) = rowTmpl9.getD 1 [] := rfl
theorem rowTmpl9_step_1 : pnext9 8 f0 (rowTmpl9.getD 1 []) = rowTmpl9.getD 2 [] := rfl
theorem rowTmpl9_step_2 : pnext9 8 f0 (rowTmpl9.getD 2 []) = rowTmpl9.getD 3 [] := rfl
theorem rowTmpl9_step_3 : pnext9 8 f0 (rowTmpl9.getD 3 []) = rowTmpl9.getD 4 [] := rfl
theorem rowTmpl9_step_4 : pnext9 8 f0 (rowTmpl9.getD 4 []) = rowTmpl9.getD 5 [] := rfl
theorem rowTmpl9_step_5_g9 : pnext9 8 f0 (rowTmpl9.getD 5 []) = compose9 g9 (rowTmpl9.getD 0 []) := rfl
theorem rowTmpl9_step_4_gh9 : pnext9 8 f0 (rowTmpl9.getD 4 []) = compose9 gh9 (rowTmpl9.getD 0 []) := rfl
theorem rowTmpl9_step_3_gh29 : pnext9 8 f0 (rowTmpl9.getD 3 []) = compose9 gh29 (rowTmpl9.getD 0 []) := rfl
theorem rowTmpl9_step_2_gh39 : pnext9 8 f0 (rowTmpl9.getD 2 []) = compose9 gh39 (rowTmpl9.getD 0 []) := rfl

theorem compose9_assoc (a b c : List ℕ) (hc : ∀ x ∈ c, x < b.length) :
    compose9 (compose9 a b) c = compose9 a (compose9 b c) := by
  unfold compose9
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact getD_map_of_lt b (fun i => a.getD i 0) 0 0 (hc x hx)

theorem compose9_length (a b : List ℕ) : (compose9 a b).length = b.length := by
  simp [compose9]

private theorem id9_getD (x : ℕ) (hx : x < 9) : id9.getD x 0 = x := by
  rw [id9_eq_range, getD_eq_getElem' _ _ (by simp; omega)]
  simp

theorem compose9_id9_left (p : List ℕ) (hp : ∀ x ∈ p, x < 9) :
    compose9 id9 p = p := by
  unfold compose9
  apply List.ext_getElem
  · simp
  · intro i _ h2
    simp only [List.getElem_map]
    exact id9_getD p[i] (hp p[i] (List.getElem_mem h2))

theorem isPerm9_length {p : List ℕ} (hp : isPerm9 p = true) : p.length = 9 := by
  unfold isPerm9 at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1

theorem isPerm9_mem_lt {p : List ℕ} (hp : isPerm9 p = true) {x : ℕ} (hx : x ∈ p) : x < 9 := by
  unfold isPerm9 at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_range] at hp
  have hsub : (List.range 9).toFinset ⊆ p.toFinset := fun y hy =>
    List.mem_toFinset.mpr (hp.2 y (List.mem_range.mp (List.mem_toFinset.mp hy)))
  have hcard_r : (List.range 9).toFinset.card = 9 := by
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hcard_p_le : p.toFinset.card ≤ 9 := by
    calc p.toFinset.card ≤ p.length := List.toFinset_card_le p
      _ = 9 := hp.1
  have hcard_p_ge : 9 ≤ p.toFinset.card := hcard_r ▸ Finset.card_le_card hsub
  have heq : (List.range 9).toFinset = p.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact List.mem_range.mp (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hx))

theorem isPerm9_compose9 {a b : List ℕ} (ha : isPerm9 a = true) (hb : isPerm9 b = true) :
    isPerm9 (compose9 a b) = true := by
  have hbl := isPerm9_length hb
  unfold isPerm9 at ha hb ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_range] at ha hb ⊢
  refine ⟨by rw [compose9_length, hbl], ?_⟩
  intro y hy
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp (ha.2 y hy)
  exact List.mem_map.mpr ⟨k, hb.2 k (by omega), by rw [getD_eq_getElem' a 0 hk, hka]⟩

def powG9 : ℕ → List ℕ
  | 0 => id9
  | n + 1 => compose9 (powG9 n) g9

theorem g9_pow_15 : powG9 15 = id9 := rfl

private theorem powG9_isPerm (k : ℕ) : isPerm9 (powG9 k) = true := by
  induction k with
  | zero => decide
  | succ k ih => exact isPerm9_compose9 ih (by decide)

private theorem powG9_comm (k : ℕ) : compose9 g9 (powG9 k) = powG9 (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change compose9 g9 (compose9 (powG9 k) g9) = compose9 (compose9 (powG9 k) g9) g9
    rw [← compose9_assoc g9 (powG9 k) g9
      (fun x hx => by rw [isPerm9_length (powG9_isPerm k)]; exact isPerm9_mem_lt (by decide) hx), ih]
    rfl

def rowEquiv (r1 r2 : ℕ × List ℕ) : Prop :=
  r1.1 = r2.1 ∧ r1.2 ~r r2.2

def rawRow9 (nu : List ℕ) (j : ℕ) : ℕ × List ℕ :=
  let nb := compose9 nu (rowTmpl9.getD j [])
  (nb.getD 8 0, nb.take 8)

theorem cellRows9_length (nu : List ℕ) (j : ℕ) (hj : j < 6) :
    (compose9 nu (rowTmpl9.getD j [])).length = 9 := by
  rw [compose9_length]
  exact rowTmpl9_length ⟨j, hj⟩

def cellRows9 (nu : List ℕ) (count : ℕ) : List (ℕ × List ℕ) :=
  (List.range count).map (fun j => rawRow9 nu j)

def tokenRowsAux (nu : List ℕ) : ℕ → ℕ → List (ℕ × List ℕ) × List ℕ
  | 0, _ => ([], nu)
  | 1, endC =>
    let rs := cellRows9 nu (6 - endC)
    let m := if endC = 1 then gh9 else if endC = 2 then gh29 else gh39
    (rs, compose9 nu m)
  | n + 2, endC =>
    let rs := cellRows9 nu 6
    let (rest, nnu) := tokenRowsAux (compose9 nu g9) (n + 1) endC
    (rs ++ rest, nnu)

def tokenRows (nu : List ℕ) (ell endC : ℕ) : List (ℕ × List ℕ) × List ℕ :=
  tokenRowsAux nu ell endC

def RowsFree (used newRows : List (ℕ × List ℕ)) : Prop :=
  newRows.Pairwise (fun a b => ¬ rowEquiv a b) ∧
  ∀ a ∈ used, ∀ b ∈ newRows, ¬ rowEquiv a b

private theorem list_rotate_mod (l : List ℕ) (r : ℕ) : l.rotate r = l.rotate (r % l.length) := by
  conv_lhs => rw [← Nat.div_add_mod r l.length]
  have hlen : ∀ q, l.rotate (l.length * q) = l := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]
  rw [← List.rotate_rotate, hlen]

theorem tau2_9_iter_take8_last (π : List ℕ) (hπ : π.length = 9) (b : ℕ) :
    ((tau2L 9)^[b] π).getD 8 0 = π.getD 8 0 ∧
    ((tau2L 9)^[b] π).take 8 = (π.take 8).rotate b := by
  induction b generalizing π with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    have hstep : tau2L 9 π = (π.take 8).rotate 1 ++ [π.getD 8 0] := by
      rw [← tau2_9_eq_tau2L π hπ]
      match π with
      | [_, _, _, _, _, _, _, _, _] => rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
      | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hπ
    have hlen1 : (tau2L 9 π).length = 9 := tau2L_length (by omega) hπ
    have hlast1 : (tau2L 9 π).getD 8 0 = π.getD 8 0 := by
      rw [hstep]
      have htlen : ((π.take 8).rotate 1).length = 8 := by simp [hπ]
      rw [getD_eq_getElem' _ _ (by simp [htlen]), List.getElem_append_right (by omega)]
      simp [htlen]
    have ht1 : (tau2L 9 π).take 8 = (π.take 8).rotate 1 := by
      rw [hstep]
      have htlen : ((π.take 8).rotate 1).length = 8 := by simp [hπ]
      simp [List.take_append_of_le_length (by omega : 8 ≤ ((π.take 8).rotate 1).length), htlen]
    obtain ⟨ih1, ih2⟩ := ih (tau2L 9 π) hlen1
    refine ⟨ih1.trans hlast1, ?_⟩
    rw [ih2, ht1, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]

/-- **Exact pigeonhole collision theorem** (`6 + 5 = 11 > 8`, covers both `(6, 6)` and `(6, 5)`!). -/
theorem block_eq_of_rowEquiv {nu1 nu2 w : List ℕ} {j1 j2 sz1 sz2 : ℕ}
    (h1len : (compose9 nu1 (rowTmpl9.getD j1 [])).length = 9)
    (h2len : (compose9 nu2 (rowTmpl9.getD j2 [])).length = 9)
    (hsz1 : 6 ≤ sz1) (hsz2 : 5 ≤ sz2)
    (heq : rowEquiv (rawRow9 nu1 j1) (rawRow9 nu2 j2)) :
    ∃ b1 < sz1, ∃ b2 < sz2,
      applyP ((tau2L 9)^[b1] (compose9 nu1 (rowTmpl9.getD j1 []))) w =
      applyP ((tau2L 9)^[b2] (compose9 nu2 (rowTmpl9.getD j2 []))) w := by
  obtain ⟨hlast, r, hr⟩ := heq
  set p1 := compose9 nu1 (rowTmpl9.getD j1 [])
  set p2 := compose9 nu2 (rowTmpl9.getD j2 [])
  have h1t : (p1.take 8).length = 8 := by simp [h1len]
  have h2t : (p2.take 8).length = 8 := by simp [h2len]
  have hlast' : p1.getD 8 0 = p2.getD 8 0 := hlast
  have hr' : (p1.take 8).rotate (r % 8) = p2.take 8 := by
    have h0 : (p1.take 8).rotate r = p2.take 8 := hr
    rw [← h0, list_rotate_mod (p1.take 8) r, h1t]
  set d := r % 8 with hd_def
  obtain ⟨b1, hb1, b2, hb2, hmod⟩ : ∃ b1 < 6, ∃ b2 < 5, b1 % 8 = (d + b2) % 8 := by
    by_cases h5 : d ≤ 5
    · exact ⟨d, by omega, 0, by omega, by omega⟩
    · by_cases h6 : d = 6
      · exact ⟨0, by omega, 2, by omega, by omega⟩
      · exact ⟨0, by omega, 1, by omega, by omega⟩
  refine ⟨b1, by omega, b2, by omega, ?_⟩
  congr 1
  obtain ⟨hl1, ht1⟩ := tau2_9_iter_take8_last p1 h1len b1
  obtain ⟨hl2, ht2⟩ := tau2_9_iter_take8_last p2 h2len b2
  have hlen_a : ((tau2L 9)^[b1] p1).length = 9 := tau2L_iter_length (by omega) h1len b1
  have hlen_b : ((tau2L 9)^[b2] p2).length = 9 := tau2L_iter_length (by omega) h2len b2
  have htake_eq : ((tau2L 9)^[b1] p1).take 8 = ((tau2L 9)^[b2] p2).take 8 := by
    rw [ht1, ht2, ← hr', List.rotate_rotate,
        list_rotate_mod (p1.take 8) b1, list_rotate_mod (p1.take 8) (d + b2), h1t, hmod]
  apply List.ext_getElem
  · omega
  · intro i h1 h2
    by_cases hi8 : i < 8
    · have := congrArg (fun l => l.getD i 0) htake_eq
      rw [getD_eq_getElem' _ _ (by simp [hlen_a]; omega),
          getD_eq_getElem' _ _ (by simp [hlen_b]; omega),
          List.getElem_take, List.getElem_take] at this
      exact this
    · have hi : i = 8 := by omega
      subst hi
      have h8 := hl1.trans (hlast'.trans hl2.symm)
      rw [getD_eq_getElem' _ _ h1, getD_eq_getElem' _ _ h2] at h8
      exact h8

def RealizedBy {L : List (List (Vtx 9))} (hL : IsModelChain 9 L) (idx : ℕ) (w : List ℕ)
    (r : ℕ × List ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length) (nu : List ℕ) (j : ℕ),
    i < idx ∧ j < 6 ∧ 6 ≤ (L[i]'hi).length ∧
    r = rawRow9 nu j ∧
    (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (compose9 nu (rowTmpl9.getD j [])) w

theorem not_rowEquiv_of_realized_lt {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i1 i2 : ℕ} (hi1 : i1 < L.length) (hi2 : i2 < L.length) (hlt : i1 < i2)
    {w nu1 nu2 : List ℕ} {j1 j2 : ℕ} (hj1 : j1 < 6) (hj2 : j2 < 6)
    (hsz1 : 6 ≤ (L[i1]'hi1).length) (hsz2 : 5 ≤ (L[i2]'hi2).length)
    (h1 : (((L[i1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 9) : List ℕ) =
      applyP (compose9 nu1 (rowTmpl9.getD j1 [])) w)
    (h2 : (((L[i2]'hi2).head (hL.pieces_ne _ (List.getElem_mem hi2)) : Vtx 9) : List ℕ) =
      applyP (compose9 nu2 (rowTmpl9.getD j2 [])) w) :
    ¬ rowEquiv (rawRow9 nu1 j1) (rawRow9 nu2 j2) := by
  intro heq
  have hl1 := cellRows9_length nu1 j1 hj1
  have hl2 := cellRows9_length nu2 j2 hj2
  obtain ⟨b1, hb1, b2, hb2, hbeq⟩ := block_eq_of_rowEquiv (w := w) hl1 hl2 hsz1 hsz2 heq
  apply mc_distinct_not_rot hL hi1 hi2 hb1 hb2 (Or.inl hlt)
  rw [mc_block_applyP (by omega) hL hi1 hb1 hl1 h1,
      mc_block_applyP (by omega) hL hi2 hb2 hl2 h2, hbeq]

private theorem rowTmpl9_lt : ∀ j : Fin 6, ∀ x ∈ rowTmpl9.getD j.val [], x < 9 := by
  intro j; rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 => exact fun x hx => by decide +revert
  | 1 => exact fun x hx => by decide +revert
  | 2 => exact fun x hx => by decide +revert
  | 3 => exact fun x hx => by decide +revert
  | 4 => exact fun x hx => by decide +revert
  | 5 => exact fun x hx => by decide +revert
  | _ + 6 => omega

private theorem rowTmpl9_step_nu {nu : List ℕ}
    {sz : ℕ} {rt1 rt2 : List ℕ}
    (hrt1 : rt1.length = 9)
    (hstep : pnext9 sz f0 rt1 = rt2) :
    pnext9 sz f0 (compose9 nu rt1) = compose9 nu rt2 := by
  rw [← hstep, pnext9_eq sz f0 _ (by rw [compose9_length, hrt1]), pnext9_eq sz f0 _ hrt1]
  have heq : compose9 nu rt1 = applyP rt1 nu := rfl
  rw [heq, ← applyP_pNext f0 rt1 nu hrt1 (by omega)]
  rfl

private theorem step_row_nu {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {i : ℕ} (hi : i + 1 < L.length) {w nu : List ℕ}
    {j : Fin 6} {rt2 : List ℕ}
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
      applyP (compose9 nu (rowTmpl9.getD j.val [])) w)
    (hraw : (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (pnext9 (L[i]'(by omega)).length f0 id9)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ))
    (hstep : pnext9 (L[i]'(by omega)).length f0 (rowTmpl9.getD j.val []) = rt2) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 9) : List ℕ) =
      applyP (compose9 nu rt2) w := by
  rw [hraw, hhead, pnext9_applyP _ f0 (cellRows9_length nu j.val j.isLt),
      rowTmpl9_step_nu (rowTmpl9_length j) hstep]

private theorem compose9_g_rt0 (nu m : List ℕ) (hm : isPerm9 m = true) :
    compose9 nu (compose9 m (rowTmpl9.getD 0 [])) =
      compose9 (compose9 nu m) (rowTmpl9.getD 0 []) := by
  have hml := isPerm9_length hm
  exact (compose9_assoc nu m (rowTmpl9.getD 0 [])
    (fun x hx => by rw [hml]; exact rowTmpl9_lt f0 x hx)).symm

theorem realize_cell {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {idx count : ℕ} (hc3 : 3 ≤ count) (hc6 : count ≤ 6)
    (hidx : idx + count ≤ L.length) {w nu : List ℕ}
    (hhead : (((L[idx]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
      applyP (compose9 nu (rowTmpl9.getD 0 [])) w)
    (h0 : (L[idx]'(by omega)).length = 6)
    (hz : ∀ j (_hj1 : 1 ≤ j) (hj2 : j < count), (L[idx + j]'(by omega)).length = 8) :
    ∀ j (hj : j < count),
      (((L[idx + j]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
        applyP (compose9 nu (rowTmpl9.getD j [])) w := by
  have h1 : (((L[idx + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
      applyP (compose9 nu (rowTmpl9.getD 1 [])) w := by
    have hs := (slink3_2_0_0 hL (i := idx) (by omega) h0 (hz 1 (by omega) (by omega)) (hz 2 (by omega) (by omega))).1
    exact step_row_nu hL (i := idx) (by omega) (j := f0) hhead (by rwa [h0]) (by rw [h0]; exact rowTmpl9_step_0)
  have h2 : (((L[idx + 2]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
      applyP (compose9 nu (rowTmpl9.getD 2 [])) w := by
    have hs := slink3_0_0 hL (i := idx + 1) (by omega) (hz 1 (by omega) (by omega)) (hz 2 (by omega) (by omega))
    exact step_row_nu hL (i := idx + 1) (by omega) (j := ⟨1, by omega⟩) h1
      (by rw [hz 1 (by omega) (by omega)]; exact hs) (by rw [hz 1 (by omega) (by omega)]; exact rowTmpl9_step_1)
  have h3_of : ∀ (hj : 3 < count),
      (((L[idx + 3]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
        applyP (compose9 nu (rowTmpl9.getD 3 [])) w := by
    intro hj
    have hs := slink3_0_0 hL (i := idx + 2) (by omega) (hz 2 (by omega) (by omega)) (hz 3 (by omega) hj)
    exact step_row_nu hL (i := idx + 2) (by omega) (j := ⟨2, by omega⟩) h2
      (by rw [hz 2 (by omega) (by omega)]; exact hs) (by rw [hz 2 (by omega) (by omega)]; exact rowTmpl9_step_2)
  have h4_of : ∀ (hj : 4 < count),
      (((L[idx + 4]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 9) : List ℕ) =
        applyP (compose9 nu (rowTmpl9.getD 4 [])) w := by
    intro hj
    have hs := slink3_0_0 hL (i := idx + 3) (by omega) (hz 3 (by omega) (by omega)) (hz 4 (by omega) hj)
    exact step_row_nu hL (i := idx + 3) (by omega) (j := ⟨3, by omega⟩) (h3_of (by omega))
      (by rw [hz 3 (by omega) (by omega)]; exact hs) (by rw [hz 3 (by omega) (by omega)]; exact rowTmpl9_step_3)
  intro j hj
  match j with
  | 0 => simpa using hhead
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3_of hj
  | 4 => exact h4_of hj
  | 5 =>
    have hs := slink3_0_0 hL (i := idx + 4) (by omega) (hz 4 (by omega) (by omega)) (hz 5 (by omega) hj)
    exact step_row_nu hL (i := idx + 4) (by omega) (j := ⟨4, by omega⟩) (h4_of (by omega))
      (by rw [hz 4 (by omega) (by omega)]; exact hs) (by rw [hz 4 (by omega) (by omega)]; exact rowTmpl9_step_4)
  | _ + 6 => omega

def r0Inv9 : List ℕ := [8, 7, 6, 0, 1, 2, 3, 4, 5]

theorem compose9_r0_r0Inv9 : compose9 (rowTmpl9.getD 0 []) r0Inv9 = id9 := rfl

theorem applyP_r0_inv_eq {w0 : List ℕ} (hlen : w0.length = 9) :
    applyP (compose9 id9 (rowTmpl9.getD 0 [])) (applyP r0Inv9 w0) = w0 := by
  rw [compose9_id9_left _ (rowTmpl9_lt f0),
      ← applyP_compP _ _ _ (fun x hx => by change x ∈ rowTmpl9.getD 0 [] at hx; rw [show r0Inv9.length = 9 by rfl]; exact rowTmpl9_lt f0 x hx)]
  change applyP (compose9 (rowTmpl9.getD 0 []) r0Inv9) w0 = w0
  rw [compose9_r0_r0Inv9, id9_eq_range, applyP_range_eq hlen]

/-! ## Section 3: `SoundN9DFA` & Complete Sandwiched-Block Macro-Walk Proof (`bn = 54`) -/

def score9 (M : List ℕ) : ℤ :=
  53 * (M.sum : ℤ) - 18 * (M.length : ℤ)

theorem score9_append (A B : List ℕ) : score9 (A ++ B) = score9 A + score9 B := by
  unfold score9
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  ring

theorem sandwichedBound_9_1_54_9_iff (M : List ℕ) :
    SandwichedBound 9 1 54 9 M ↔ -180 ≤ score9 M := by
  rw [sandwichedBound_iff_int (by omega : 3 ≤ 9)]
  unfold score9
  omega

theorem conditionsC_9_1_54_9 : ConditionsC 9 1 54 9 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem boundC_9_1_54_9_eq : boundC 9 1 54 9 = 408470 := by
  unfold boundC hpv piC
  decide

def codeValidAt (nV : ℕ) (d : ℕ → ℕ) (du a c : ℕ) : Prop :=
  if c = 0xffff then True
  else if c = 0xfffe then symEll a ≤ du + 10
  else if c = 0xfffd then symEll a ≤ du + 19
  else c < nV ∧ d c + symEll a ≤ du + 9 * (if a < 15 then 1 else 2)

/-- Plug-and-play interface for ANY dual-certified, collision-sound `n = 9` macro-walk automaton
(`N9-B` AC-DFA with explicit slot witnesses OR `N9-D` homomorphism DAG on `N9CertData0..15`). -/
structure SoundN9DFA where
  numStates : ℕ
  d : ℕ → ℕ
  rootH : ℕ
  hrootH_lt : rootH < numStates
  hrootH_d : d rootH = 17
  hMax : ∀ u, u < numStates → d u ≤ 17
  trans : ℕ → ℕ → ℕ
  hDual : ∀ u a, u < numStates → a < 30 →
    codeValidAt numStates d (d u) a (trans u a)
  inv : ℕ → List ℕ → List (ℕ × List ℕ) → Prop
  hInv_rootH : ∀ nu, isPerm9 nu = true → inv rootH nu []
  /-- Collision soundness for `pos`/`neg` transitions (`endC = 1, 2`). -/
  hStep : ∀ u nu used ell (isNeg : Bool),
    u < numStates →
    isPerm9 nu = true →
    inv u nu used →
    1 ≤ ell → ell ≤ 15 →
    let endC := if isNeg then 2 else 1
    let a := if isNeg then 14 + ell else ell - 1
    let c := trans u a
    let (newRows, nnu) := tokenRows nu ell endC
    RowsFree used newRows →
    c ≠ 0xffff ∧ c ≠ 0xfffe ∧ c ≠ 0xfffd ∧ c < numStates ∧
      ∃ used', (∀ r ∈ used', r ∈ used ++ newRows) ∧ inv c nnu used'
  /-- Collision soundness for `3`-cell (`endC = 3`): if `(ell, 3)` (3 rows of last cell)
      is collision-free, `pos ell` cannot be `0xffff` (forbidden) or `0xfffd` (`trunc4`). -/
  hStep3 : ∀ u nu used ell,
    u < numStates →
    isPerm9 nu = true →
    inv u nu used →
    1 ≤ ell → ell ≤ 15 →
    RowsFree used (tokenRows nu ell 3).1 →
    trans u (ell - 1) ≠ 0xffff ∧ trans u (ell - 1) ≠ 0xfffd
  /-- Soundness for `[2, 0^5]^t ++ [3, 0^5]` (`t ∈ {9..13}`): if extending `(nu, used)` by
      `t` full `0`-cells plus row `0` of cell `t` is collision-free, then `t ≤ d u + 8`
      (giving `sc + score9 (tokenDefs t 0 ++ [3, 0^5]) ≥ 2*d u - 34 + 51 - 2*t ≥ +1 ≥ 0`!). -/
  hStepQ3 : ∀ u nu used t,
    u < numStates →
    isPerm9 nu = true →
    inv u nu used →
    9 ≤ t → t ≤ 13 →
    RowsFree used ((tokenRows nu t 0).1 ++ [rawRow9 (compose9 nu (powG9 t)) 0]) →
    t ≤ d u + 8

def tokenDefs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, endC => 2 :: List.replicate (5 - endC) 0
  | n + 2, endC => 2 :: List.replicate 5 0 ++ tokenDefs (n + 1) endC

theorem tokenDefs_length (ell endC : ℕ) (hell : 1 ≤ ell) (hend : endC ≤ 5) :
    (tokenDefs ell endC).length = 6 * ell - endC := by
  induction ell with
  | zero => omega
  | succ ell ih =>
    cases ell with
    | zero => simp [tokenDefs]; omega
    | succ ell =>
      change ((2 :: List.replicate 5 0) ++ tokenDefs (ell + 1) endC).length = _
      rw [List.length_append, ih (by omega)]
      simp; omega

theorem tokenDefs_zero_len (t : ℕ) : (tokenDefs t 0).length = 6 * t := by
  cases t with
  | zero => simp [tokenDefs]
  | succ m => exact tokenDefs_length (m + 1) 0 (by omega) (by omega)

theorem tokenDefs_add (a b : ℕ) : tokenDefs (a + b) 0 = tokenDefs a 0 ++ tokenDefs b 0 := by
  induction a with
  | zero => simp [tokenDefs]
  | succ a ih =>
    cases a with
    | zero =>
      cases b with
      | zero => simp [tokenDefs]
      | succ b =>
        rw [show 0 + 1 + (b + 1) = b + 2 by omega]
        simp [tokenDefs]
    | succ a =>
      rw [show a + 1 + 1 + b = (a + 1 + b) + 1 by omega]
      rw [show tokenDefs (a + 1 + b + 1) 0 = (2 :: List.replicate 5 0) ++ tokenDefs (a + 1 + b) 0 by
            cases h : a + 1 + b with
            | zero => omega
            | succ k => rfl]
      rw [ih, ← List.append_assoc]
      rfl

theorem tokenDefs_0_eq_1_append_0 (t : ℕ) (ht : 1 ≤ t) :
    tokenDefs t 0 = tokenDefs t 1 ++ [0] := by
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [tokenDefs]
    | succ m =>
      change (2 :: List.replicate 5 0) ++ tokenDefs (m + 1) 0 =
        ((2 :: List.replicate 5 0) ++ tokenDefs (m + 1) 1) ++ [0]
      rw [ih (by omega), List.append_assoc]


theorem tokenDefs_append_2_rep (m r : ℕ) (hr : r ≤ 5) :
    tokenDefs m 0 ++ (2 :: List.replicate r 0) = tokenDefs (m + 1) (5 - r) := by
  induction m with
  | zero => simp [tokenDefs, show 5 - (5 - r) = r by omega]
  | succ m' ihm =>
    cases m' with
    | zero =>
      simp [tokenDefs, show 5 - (5 - r) = r by omega]
    | succ m'' =>
      change ((2 :: List.replicate 5 0) ++ tokenDefs (m'' + 1) 0) ++ (2 :: List.replicate r 0) =
        (2 :: List.replicate 5 0) ++ tokenDefs (m'' + 1 + 1) (5 - r)
      rw [List.append_assoc, ihm]

theorem score9_tokenDefs (ell endC : ℕ) (hell : 1 ≤ ell) (hend : endC ≤ 5) :
    score9 (tokenDefs ell endC) = 2 * (9 * (endC : ℤ) - (ell : ℤ)) := by
  induction ell with
  | zero => omega
  | succ ell ih =>
    cases ell with
    | zero =>
      simp only [tokenDefs, score9, List.sum_cons, List.sum_replicate, smul_eq_mul,
        mul_zero, List.length_cons, List.length_replicate, Nat.add_zero]
      push_cast [Nat.cast_sub hend]
      ring
    | succ ell =>
      change score9 ((2 :: List.replicate 5 0) ++ tokenDefs (ell + 1) endC) = _
      rw [score9_append, ih (by omega)]
      simp only [score9, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_zero,
        List.length_cons, List.length_replicate, Nat.add_zero]
      push_cast
      ring

theorem score9_step_ge (A : SoundN9DFA) {u ell : ℕ} {isNeg : Bool}
    (hu : u < A.numStates) (hell1 : 1 ≤ ell) (hell15 : ell ≤ 15)
    (hne1 : A.trans u (if isNeg then 14 + ell else ell - 1) ≠ 0xffff)
    (hne2 : A.trans u (if isNeg then 14 + ell else ell - 1) ≠ 0xfffe)
    (hne3 : A.trans u (if isNeg then 14 + ell else ell - 1) ≠ 0xfffd) :
    let endC := if isNeg then 2 else 1
    let c := A.trans u (if isNeg then 14 + ell else ell - 1)
    c < A.numStates ∧
      2 * (A.d c : ℤ) - 2 * (A.d u : ℤ) ≤ score9 (tokenDefs ell endC) := by
  dsimp only
  have hsc := score9_tokenDefs ell (if isNeg then 2 else 1) hell1 (by cases isNeg <;> simp)
  rw [hsc]
  cases isNeg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hne1 hne2 hne3 ⊢
    have hdual := A.hDual u (ell - 1) hu (by omega)
    unfold codeValidAt at hdual
    simp only [hne1, hne2, hne3, ↓reduceIte] at hdual
    have hlt : ell - 1 < 15 := by omega
    simp only [symEll, hlt, ↓reduceIte] at hdual
    exact ⟨hdual.1, by omega⟩
  | true =>
    simp only [↓reduceIte] at hne1 hne2 hne3 ⊢
    have hdual := A.hDual u (14 + ell) hu (by omega)
    unfold codeValidAt at hdual
    simp only [hne1, hne2, hne3, ↓reduceIte] at hdual
    have hge : ¬ (14 + ell < 15) := by omega
    simp only [symEll, hge, ↓reduceIte] at hdual
    exact ⟨hdual.1, by omega⟩

theorem ell_le_d_add_10_of_hStep3 (A : SoundN9DFA) {u ell : ℕ}
    (hu : u < A.numStates) (hell1 : 1 ≤ ell) (hell15 : ell ≤ 15)
    (hne1 : A.trans u (ell - 1) ≠ 0xffff)
    (hne3 : A.trans u (ell - 1) ≠ 0xfffd) :
    ell ≤ A.d u + 10 := by
  have hdual := A.hDual u (ell - 1) hu (by omega)
  unfold codeValidAt at hdual
  have hlt : ell - 1 < 15 := by omega
  simp only [hne1, hne3, symEll, hlt, ↓reduceIte] at hdual
  by_cases h2 : A.trans u (ell - 1) = 0xfffe
  · simp only [h2, ↓reduceIte] at hdual; omega
  · simp only [h2, ↓reduceIte] at hdual; omega

theorem realize_token {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {idx ell endC : ℕ} (hell : 1 ≤ ell) (hend3 : endC ≤ 3)
    (hidx : idx + (tokenDefs ell endC).length ≤ L.length)
    {w nu : List ℕ} (hnu : isPerm9 nu = true)
    (hhead : (((L[idx]'(by have := tokenDefs_length ell endC hell (by omega); omega)).head
      (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
        applyP (compose9 nu (rowTmpl9.getD 0 [])) w)
    (hdefs : ∀ t (ht : t < (tokenDefs ell endC).length),
      8 - (L[idx + t]'(by omega)).length = (tokenDefs ell endC)[t]'ht)
    {used : List (ℕ × List ℕ)}
    (hused : ∀ r ∈ used, RealizedBy hL idx w r) :
    let (newRows, nnu) := tokenRows nu ell endC
    isPerm9 nnu = true ∧
    RowsFree used newRows ∧
    (∀ r ∈ used ++ newRows, RealizedBy hL (idx + (tokenDefs ell endC).length) w r) ∧
    (endC = 0 → ∀ (hnext : idx + (tokenDefs ell endC).length < L.length),
      (L[idx + (tokenDefs ell endC).length]'hnext).length = 6 →
      (((L[idx + (tokenDefs ell endC).length]'hnext).head
        (hL.pieces_ne _ (List.getElem_mem hnext)) : Vtx 9) : List ℕ) =
          applyP (compose9 (compose9 nu (powG9 ell)) (rowTmpl9.getD 0 [])) w) ∧
    (1 ≤ endC → ∀ (hnext : idx + (tokenDefs ell endC).length < L.length),
      (L[idx + (tokenDefs ell endC).length]'hnext).length = 6 →
      (((L[idx + (tokenDefs ell endC).length]'hnext).head
        (hL.pieces_ne _ (List.getElem_mem hnext)) : Vtx 9) : List ℕ) =
          applyP (compose9 nnu (rowTmpl9.getD 0 [])) w) := by
  induction ell generalizing idx nu used with
  | zero => omega
  | succ ell ih =>
    cases ell with
    | zero =>
      have htlen : (tokenDefs (0 + 1) endC).length = 6 - endC := by
        simp [tokenDefs]; omega
      have h0len : (L[idx]'(by omega)).length = 6 := by
        have h := hdefs 0 (by omega)
        simp only [Nat.add_zero] at h
        have hle := hL.size_le _ (List.getElem_mem (by omega : idx < L.length))
        have hval : (tokenDefs (0 + 1) endC)[0]'(by omega) = 2 := by simp [tokenDefs]
        rw [hval] at h; omega
      have hz : ∀ j (hj1 : 1 ≤ j) (hj2 : j < 6 - endC), (L[idx + j]'(by omega)).length = 8 := by
        intro j hj1 hj2
        have h := hdefs j (by omega)
        have hle := hL.size_le _ (List.getElem_mem (by omega : idx + j < L.length))
        have hval : (tokenDefs (0 + 1) endC)[j]'(by omega) = 0 := by
          simp only [tokenDefs]
          cases j with
          | zero => omega
          | succ j' => simp [List.getElem_replicate]
        rw [hval] at h; omega
      have hcells := realize_cell hL (by omega : 3 ≤ 6 - endC) (by omega) (by omega) hhead h0len hz
      have hm_perm : isPerm9 (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39) = true := by
        rcases (by omega : endC = 0 ∨ endC = 1 ∨ endC = 2 ∨ endC = 3) with rfl | rfl | rfl | rfl <;> decide
      have hnnu_perm := isPerm9_compose9 hnu hm_perm
      have hsz_ge6 : ∀ j (hj : j < 6 - endC), 6 ≤ (L[idx + j]'(by omega)).length := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp [h0len]
        · have := hz j (by omega) hj; omega
      have hpw : (cellRows9 nu (6 - endC)).Pairwise (fun a b => ¬ rowEquiv a b) := by
        unfold cellRows9
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro a b ha hb hlt
        simp only [List.getElem_range]
        have ha' : a < 6 - endC := by simpa using ha
        have hb' : b < 6 - endC := by simpa using hb
        exact not_rowEquiv_of_realized_lt hL (i1 := idx + a) (i2 := idx + b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (hsz_ge6 a ha') (by have := hsz_ge6 b hb'; omega)
          (hcells a ha') (hcells b hb')
      have hdisj : ∀ a ∈ used, ∀ b ∈ cellRows9 nu (6 - endC), ¬ rowEquiv a b := by
        intro a ha b hb
        obtain ⟨i1, hi1, nu1, j1, hlt1, hj1, hsz1, rfl, h1⟩ := hused a ha
        unfold cellRows9 at hb
        obtain ⟨j2, hj2, rfl⟩ := List.mem_map.mp hb
        have hj2' : j2 < 6 - endC := List.mem_range.mp hj2
        exact not_rowEquiv_of_realized_lt hL hi1 (by omega) (by omega) hj1 (by omega)
          hsz1 (by have := hsz_ge6 j2 hj2'; omega) h1 (hcells j2 hj2')
      have hall_real : ∀ r ∈ used ++ cellRows9 nu (6 - endC),
          RealizedBy hL (idx + (tokenDefs 1 endC).length) w r := by
        intro r hr
        rw [List.mem_append] at hr
        rcases hr with hr1 | hr2
        · obtain ⟨i1, hi1, nu1, j1, hlt1, hj1, hsz1, rfl, h1⟩ := hused r hr1
          exact ⟨i1, hi1, nu1, j1, by omega, hj1, hsz1, rfl, h1⟩
        · unfold cellRows9 at hr2
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr2
          have hj' : j < 6 - endC := List.mem_range.mp hj
          exact ⟨idx + j, by omega, nu, j, by rw [show (tokenDefs 1 endC).length = 6 - endC by simp [tokenDefs]; omega]; omega, by omega, hsz_ge6 j hj', rfl, hcells j hj'⟩
      have hnext_step : ∀ (m : List ℕ) (hm : isPerm9 m = true),
          pnext9 8 f0 (rowTmpl9.getD (5 - endC) []) = compose9 m (rowTmpl9.getD 0 []) →
          ∀ (hnext : idx + (tokenDefs (0 + 1) endC).length < L.length),
          (L[idx + (tokenDefs (0 + 1) endC).length]'hnext).length = 6 →
          (((L[idx + (tokenDefs (0 + 1) endC).length]'hnext).head
            (hL.pieces_ne _ (List.getElem_mem hnext)) : Vtx 9) : List ℕ) =
              applyP (compose9 (compose9 nu m) (rowTmpl9.getD 0 [])) w := by
        intro m hm hstep_g hnext h6
        have hdef_idx : idx + (tokenDefs (0 + 1) endC).length = idx + (6 - endC) := by omega
        have heq_pos : idx + (tokenDefs (0 + 1) endC).length = idx + (5 - endC) + 1 := by omega
        have hz1 : (L[idx + (4 - endC)]'(by omega)).length = 8 := hz (4 - endC) (by omega) (by omega)
        have hz2 : (L[idx + (5 - endC)]'(by omega)).length = 8 := hz (5 - endC) (by omega) (by omega)
        have hpair := slink3_0_0_2 hL (i := idx + (4 - endC)) (by omega) hz1
          (by simpa [show idx + (4 - endC) + 1 = idx + (5 - endC) by omega] using hz2)
          (by simpa [show idx + (4 - endC) + 2 = idx + (tokenDefs (0 + 1) endC).length by omega] using h6)
        have hseam2 : (((L[idx + (5 - endC) + 1]'(by omega)).head
            (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
            applyP (pnext9 8 f0 id9)
              (((L[idx + (5 - endC)]'(by omega)).head
                (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
          have h1 : idx + (4 - endC) + 1 = idx + (5 - endC) := by omega
          have h2 : idx + (4 - endC) + 2 = idx + (5 - endC) + 1 := by omega
          have hp2 := hpair.2
          have hp1 := hpair.1
          rw [← pnext9_applyP 8 f0 (pnext9_len 8 f0 id9_len)] at hp2
          have heq1 : (((L[idx + (4 - endC) + 1]'(by omega)).head
              (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
              (((L[idx + (5 - endC)]'(by omega)).head
                (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
            congr 1; simp [h1]
          have heq2 : (((L[idx + (4 - endC) + 2]'(by omega)).head
              (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
              (((L[idx + (5 - endC) + 1]'(by omega)).head
                (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
            congr 1; simp [h2]
          rw [← heq2, hp2, ← hp1, heq1]
        have hres := step_row_nu hL (i := idx + (5 - endC)) (by omega)
          (j := ⟨5 - endC, by omega⟩) (rt2 := compose9 m (rowTmpl9.getD 0 []))
          (hcells (5 - endC) (by omega))
          (by rw [hz2]; exact hseam2) (by rw [hz2]; exact hstep_g)
        rw [compose9_g_rt0 nu m hm] at hres
        simpa [heq_pos] using hres
      refine ⟨hnnu_perm, ⟨hpw, hdisj⟩, hall_real, ?_, ?_⟩
      · intro he0 hnext h6
        subst he0
        have hp1 : powG9 1 = g9 := by
          change compose9 id9 g9 = g9
          exact compose9_id9_left g9 (fun x hx => isPerm9_mem_lt (by decide) hx)
        rw [hp1]
        exact hnext_step g9 (by decide) rowTmpl9_step_5_g9 hnext h6
      · intro he1 hnext h6
        have hstep_g : pnext9 8 f0 (rowTmpl9.getD (5 - endC) []) =
            compose9 (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39) (rowTmpl9.getD 0 []) := by
          rcases (by omega : endC = 1 ∨ endC = 2 ∨ endC = 3) with rfl | rfl | rfl
          · exact rowTmpl9_step_4_gh9
          · exact rowTmpl9_step_3_gh29
          · exact rowTmpl9_step_2_gh39
        exact hnext_step _ hm_perm hstep_g hnext h6
    | succ ell' =>
      have htot_eq : (tokenDefs (ell' + 1 + 1) endC).length = 6 + (tokenDefs (ell' + 1) endC).length := by
        change ((2 :: List.replicate 5 0) ++ tokenDefs (ell' + 1) endC).length = _
        simp only [List.length_append, List.length_cons, List.length_replicate]
      have hdef_get : ∀ t (ht : t < (tokenDefs (ell' + 1 + 1) endC).length),
          (tokenDefs (ell' + 1 + 1) endC)[t]'ht =
            ((2 :: List.replicate 5 0) ++ tokenDefs (ell' + 1) endC)[t]'(by
              simp only [List.length_append, List.length_cons, List.length_replicate]
              omega) := by
        intro t ht; rfl
      have h0len : (L[idx]'(by omega)).length = 6 := by
        have h := hdefs 0 (by omega)
        simp only [Nat.add_zero] at h
        have hle := hL.size_le _ (List.getElem_mem (by omega : idx < L.length))
        have hval : (tokenDefs (ell' + 1 + 1) endC)[0]'(by omega) = 2 := by
          rw [hdef_get]; simp
        rw [hval] at h; omega
      have hz : ∀ j (hj1 : 1 ≤ j) (hj2 : j < 6), (L[idx + j]'(by omega)).length = 8 := by
        intro j hj1 hj2
        have h := hdefs j (by omega)
        have hle := hL.size_le _ (List.getElem_mem (by omega : idx + j < L.length))
        have hval : (tokenDefs (ell' + 1 + 1) endC)[j]'(by omega) = 0 := by
          rw [hdef_get, List.getElem_append_left (by simp; omega)]
          cases j with
          | zero => omega
          | succ j' => simp only [List.getElem_cons_succ, List.getElem_replicate]
        rw [hval] at h; omega
      have hcells := realize_cell hL (by omega : 3 ≤ 6) (by omega) (by omega) hhead h0len hz
      have ht_pos : 0 < (tokenDefs (ell' + 1) endC).length := by
        rw [tokenDefs_length (ell' + 1) endC (by omega) (by omega)]; omega
      have hnext6_len : (L[idx + 6]'(by omega)).length = 6 := by
        have h := hdefs 6 (by omega)
        have hle := hL.size_le _ (List.getElem_mem (by omega : idx + 6 < L.length))
        have hval : (tokenDefs (ell' + 1 + 1) endC)[6]'(by omega) = 2 := by
          rw [hdef_get, List.getElem_append_right (by simp)]
          simp only [List.length_cons, List.length_replicate, Nat.sub_self]
          cases ell' <;> simp [tokenDefs]
        rw [hval] at h; omega
      have hnext6_head : (((L[idx + 6]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
          applyP (compose9 (compose9 nu g9) (rowTmpl9.getD 0 [])) w := by
        have hpair := slink3_0_0_2 hL (i := idx + 4) (by omega) (hz 4 (by omega) (by omega))
          (hz 5 (by omega) (by omega)) hnext6_len
        have hseam2 : (((L[idx + 6]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
            applyP (pnext9 8 f0 id9)
              (((L[idx + 5]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
          have hp2 := hpair.2
          rw [← pnext9_applyP 8 f0 (pnext9_len 8 f0 id9_len)] at hp2
          rw [hp2, ← hpair.1]
        have hres := step_row_nu hL (i := idx + 5) (by omega) (j := ⟨5, by omega⟩)
          (rt2 := compose9 g9 (rowTmpl9.getD 0 []))
          (hcells 5 (by omega)) (by rw [hz 5 (by omega) (by omega)]; exact hseam2)
          (by rw [hz 5 (by omega) (by omega)]; exact rowTmpl9_step_5_g9)
        rwa [compose9_g_rt0 nu g9 (by decide)] at hres
      have hsz_ge6 : ∀ j (hj : j < 6), 6 ≤ (L[idx + j]'(by omega)).length := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp [h0len]
        · have := hz j (by omega) hj; omega
      have hpw0 : (cellRows9 nu 6).Pairwise (fun a b => ¬ rowEquiv a b) := by
        unfold cellRows9
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro a b ha hb hlt
        simp only [List.getElem_range]
        have ha' : a < 6 := by simpa using ha
        have hb' : b < 6 := by simpa using hb
        exact not_rowEquiv_of_realized_lt hL (i1 := idx + a) (i2 := idx + b)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (hsz_ge6 a ha') (by have := hsz_ge6 b hb'; omega)
          (hcells a ha') (hcells b hb')
      have hdisj0 : ∀ a ∈ used, ∀ b ∈ cellRows9 nu 6, ¬ rowEquiv a b := by
        intro a ha b hb
        obtain ⟨i1, hi1, nu1, j1, hlt1, hj1, hsz1, rfl, h1⟩ := hused a ha
        unfold cellRows9 at hb
        obtain ⟨j2, hj2, rfl⟩ := List.mem_map.mp hb
        have hj2' : j2 < 6 := List.mem_range.mp hj2
        exact not_rowEquiv_of_realized_lt hL hi1 (by omega) (by omega) hj1 hj2'
          hsz1 (by have := hsz_ge6 j2 hj2'; omega) h1 (hcells j2 hj2')
      have hall0 : ∀ r ∈ used ++ cellRows9 nu 6, RealizedBy hL (idx + 6) w r := by
        intro r hr
        rw [List.mem_append] at hr
        rcases hr with hr1 | hr2
        · obtain ⟨i1, hi1, nu1, j1, hlt1, hj1, hsz1, rfl, h1⟩ := hused r hr1
          exact ⟨i1, hi1, nu1, j1, by omega, hj1, hsz1, rfl, h1⟩
        · unfold cellRows9 at hr2
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr2
          have hj' : j < 6 := List.mem_range.mp hj
          exact ⟨idx + j, by omega, nu, j, by omega, hj', hsz_ge6 j hj', rfl, hcells j hj'⟩
      have hdefs_tail : ∀ t (ht : t < (tokenDefs (ell' + 1) endC).length),
          8 - (L[idx + 6 + t]'(by omega)).length = (tokenDefs (ell' + 1) endC)[t]'ht := by
        intro t ht
        have h := hdefs (6 + t) (by omega)
        have hval : (tokenDefs (ell' + 1 + 1) endC)[6 + t]'(by omega) = (tokenDefs (ell' + 1) endC)[t]'ht := by
          rw [hdef_get, List.getElem_append_right (by simp)]; simp
        rw [hval] at h
        simpa [Nat.add_assoc] using h
      obtain ⟨hperm_t, ⟨hpw_t, hdisj_t⟩, hall_t, hnext0_t, hnext1_t⟩ :=
        ih (idx := idx + 6) (nu := compose9 nu g9) (used := used ++ cellRows9 nu 6)
          (by omega) (by omega) (isPerm9_compose9 hnu (by decide)) hnext6_head hdefs_tail hall0
      change isPerm9 (tokenRowsAux (compose9 nu g9) (ell' + 1) endC).2 = true ∧
        RowsFree used (cellRows9 nu 6 ++ (tokenRowsAux (compose9 nu g9) (ell' + 1) endC).1) ∧
        (∀ r ∈ used ++ (cellRows9 nu 6 ++ (tokenRowsAux (compose9 nu g9) (ell' + 1) endC).1),
          RealizedBy hL (idx + (tokenDefs (ell' + 2) endC).length) w r) ∧ _ ∧ _
      refine ⟨hperm_t, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · exact List.pairwise_append.mpr ⟨hpw0, hpw_t, fun a ha b hb =>
          hdisj_t a (List.mem_append_right used ha) b hb⟩
      · intro a ha b hb
        rw [List.mem_append] at hb
        rcases hb with hb1 | hb2
        · exact hdisj0 a ha b hb1
        · exact hdisj_t a (List.mem_append_left _ ha) b hb2
      · intro r hr
        have := hall_t r (by simpa [List.append_assoc] using hr)
        rwa [show idx + 6 + (tokenDefs (ell' + 1) endC).length =
            idx + (tokenDefs (ell' + 1 + 1) endC).length by omega] at this
      · intro he0 hnext h6
        have hidx_eq : idx + 6 + (tokenDefs (ell' + 1) endC).length =
            idx + (tokenDefs (ell' + 1 + 1) endC).length := by omega
        have hres := hnext0_t he0 (by omega) (by simpa [hidx_eq] using h6)
        rw [compose9_assoc nu g9 (powG9 (ell' + 1))
          (fun x hx => by rw [isPerm9_length (by decide : isPerm9 g9 = true)]; exact isPerm9_mem_lt (powG9_isPerm (ell' + 1)) hx),
          powG9_comm (ell' + 1)] at hres
        simpa [hidx_eq] using hres
      · intro he1 hnext h6
        have hidx_eq : idx + 6 + (tokenDefs (ell' + 1) endC).length =
            idx + (tokenDefs (ell' + 1 + 1) endC).length := by omega
        simpa [hidx_eq] using hnext1_t he1 (by omega) (by simpa [hidx_eq] using h6)

private theorem run_powG9 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    (k i : ℕ) (nu : List ℕ) (hnu : isPerm9 nu = true) (hi : i + 6 * k < L.length)
    (hd : ∀ t (ht : t < 6 * k), 8 - (L[i + t]'(by omega)).length = (tokenDefs k 0)[t]'(by rw [tokenDefs_zero_len]; exact ht))
    (hlast : (L[i + 6 * k]'(by omega)).length = 6 ∨ (L[i + 6 * k]'(by omega)).length = 5)
    (hlast_seam : ∀ (_h5 : (L[i + 6 * k]'(by omega)).length = 5), 1 ≤ k →
      (((L[i + 6 * k]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
        applyP (pnext9 8 f0 id9)
          (((L[i + 6 * k - 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ))
    (w : List ℕ)
    (hh : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
      applyP (compose9 nu (rowTmpl9.getD 0 [])) w) :
    (((L[i + 6 * k]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
      applyP (compose9 (compose9 nu (powG9 k)) (rowTmpl9.getD 0 [])) w := by
  induction k generalizing i nu with
  | zero =>
    have hcomp : compose9 nu id9 = nu := by
      apply List.ext_getElem
      · rw [compose9_length, id9_len]; exact (isPerm9_length hnu).symm
      · intro j hj1 hj2
        simp only [compose9, List.getElem_map]
        have hj_lt : j < id9.length := by rw [id9_len, ← isPerm9_length hnu]; exact hj2
        have : id9[j]'hj_lt = j := by
          simp only [id9]
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
          | _ + 9 => simp [id9_len] at hj_lt
        rw [this, getD_eq_getElem' nu 0 hj2]
    simpa [powG9, hcomp] using hh
  | succ k ih =>
    have h0len : (L[i]'(by omega)).length = 6 := by
      have h := hd 0 (by omega)
      simp only [Nat.add_zero] at h
      have hle := hL.size_le _ (List.getElem_mem (by omega : i < L.length))
      have hval : (tokenDefs (k + 1) 0)[0]'(by rw [tokenDefs_zero_len]; omega) = 2 := by
        cases k <;> simp [tokenDefs]
      rw [hval] at h; omega
    have hz : ∀ j (hj1 : 1 ≤ j) (hj2 : j < 6), (L[i + j]'(by omega)).length = 8 := by
      intro j hj1 hj2
      have h := hd j (by omega)
      have hle := hL.size_le _ (List.getElem_mem (by omega : i + j < L.length))
      have hval : (tokenDefs (k + 1) 0)[j]'(by rw [tokenDefs_zero_len]; omega) = 0 := by
        cases k with
        | zero =>
          simp only [tokenDefs]
          cases j with | zero => omega | succ j' => simp only [List.getElem_cons_succ, List.getElem_replicate]
        | succ k' =>
          have hdef_g : (tokenDefs (k' + 1 + 1) 0)[j]'(by rw [tokenDefs_zero_len]; omega) =
              ((2 :: List.replicate 5 0) ++ tokenDefs (k' + 1) 0)[j]'(by simp [tokenDefs_zero_len]; omega) := rfl
          rw [hdef_g, List.getElem_append_left (by simp; omega)]
          cases j with | zero => omega | succ j' => simp only [List.getElem_cons_succ, List.getElem_replicate]
      rw [hval] at h; omega
    have hcells := realize_cell hL (by omega : 3 ≤ 6) (by omega) (by omega) hh h0len hz
    have h6head : (((L[i + 6]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
        applyP (compose9 (compose9 nu g9) (rowTmpl9.getD 0 [])) w := by
      have hseam2 : (((L[i + 6]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
          applyP (pnext9 8 f0 id9)
            (((L[i + 5]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
        cases k with
        | zero =>
          rcases hlast with h6 | h5
          · have hpair := slink3_0_0_2 hL (i := i + 4) (by omega) (hz 4 (by omega) (by omega))
              (hz 5 (by omega) (by omega)) (by simpa using h6)
            rw [hpair.2, hpair.1, pnext9_applyP 8 f0 (pnext9_len 8 f0 id9_len)]
          · simpa using hlast_seam (by simpa using h5) (by omega)
        | succ k' =>
          have h6len : (L[i + 6]'(by omega)).length = 6 := by
            have h := hd 6 (by omega)
            have hle := hL.size_le _ (List.getElem_mem (by omega : i + 6 < L.length))
            have hval : (tokenDefs (k' + 1 + 1) 0)[6]'(by rw [tokenDefs_zero_len]; omega) = 2 := by
              have hdef_g : (tokenDefs (k' + 1 + 1) 0)[6]'(by rw [tokenDefs_zero_len]; omega) =
                  ((2 :: List.replicate 5 0) ++ tokenDefs (k' + 1) 0)[6]'(by simp [tokenDefs_zero_len]) := rfl
              rw [hdef_g, List.getElem_append_right (by simp)]
              simp only [List.length_cons, List.length_replicate, Nat.sub_self]
              cases k' <;> simp [tokenDefs]
            rw [hval] at h; omega
          have hpair := slink3_0_0_2 hL (i := i + 4) (by omega) (hz 4 (by omega) (by omega))
            (hz 5 (by omega) (by omega)) h6len
          rw [hpair.2, hpair.1, pnext9_applyP 8 f0 (pnext9_len 8 f0 id9_len)]
      have hres := step_row_nu hL (i := i + 5) (by omega) (j := ⟨5, by omega⟩)
        (rt2 := compose9 g9 (rowTmpl9.getD 0 []))
        (hcells 5 (by omega)) (by rw [hz 5 (by omega) (by omega)]; exact hseam2)
        (by rw [hz 5 (by omega) (by omega)]; exact rowTmpl9_step_5_g9)
      rwa [compose9_g_rt0 nu g9 (by decide)] at hres
    have hd_tail : ∀ t (ht : t < 6 * k), 8 - (L[i + 6 + t]'(by omega)).length = (tokenDefs k 0)[t]'(by rw [tokenDefs_zero_len]; exact ht) := by
      intro t ht
      cases k with
      | zero => omega
      | succ k' =>
        have h := hd (6 + t) (by omega)
        have hval : (tokenDefs (k' + 1 + 1) 0)[6 + t]'(by rw [tokenDefs_zero_len]; omega) =
            (tokenDefs (k' + 1) 0)[t]'(by rw [tokenDefs_zero_len]; exact ht) := by
          have hdef_g : (tokenDefs (k' + 1 + 1) 0)[6 + t]'(by rw [tokenDefs_zero_len]; omega) =
              ((2 :: List.replicate 5 0) ++ tokenDefs (k' + 1) 0)[6 + t]'(by simp [tokenDefs_zero_len]; omega) := rfl
          rw [hdef_g, List.getElem_append_right (by simp)]; simp
        rw [hval] at h; simpa [Nat.add_assoc] using h
    have hres := ih (i + 6) (compose9 nu g9) (isPerm9_compose9 hnu (by decide))
      (by omega) hd_tail (by simpa [Nat.add_assoc, show 6 + 6 * k = 6 * (k + 1) by omega] using hlast)
      (fun h5 _ => by
        have := hlast_seam (by simpa [Nat.add_assoc, show 6 + 6 * k = 6 * (k + 1) by omega] using h5) (by omega)
        simpa [Nat.add_assoc, show 6 + 6 * k = 6 * (k + 1) by omega] using this)
      h6head
    rw [compose9_assoc nu g9 (powG9 k)
      (fun x hx => by rw [isPerm9_length (by decide : isPerm9 g9 = true)]; exact isPerm9_mem_lt (powG9_isPerm k) hx),
      powG9_comm k] at hres
    simpa [show i + 6 + 6 * k = i + 6 * (k + 1) by omega] using hres

theorem no_15_zero_cells_plus_2 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {idx : ℕ} (hidx : idx + 90 < L.length)
    (hdefs : ∀ t (ht : t < 90), 8 - (L[idx + t]'(by omega)).length = (tokenDefs 15 0)[t]'(by rw [tokenDefs_zero_len]; exact ht))
    (h90 : (L[idx + 90]'hidx).length = 6) : False := by
  set w0 := (((L[idx]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ)
  set bw := applyP r0Inv9 w0
  have hhead0 : w0 = applyP (compose9 id9 (rowTmpl9.getD 0 [])) bw :=
    (applyP_r0_inv_eq ((L[idx]'(by omega)).head _).2.length).symm
  have hhead90 := run_powG9 hL 15 idx id9 (by decide) hidx hdefs (Or.inl h90)
    (fun h5 _ => by rw [h90] at h5; omega) bw hhead0
  rw [g9_pow_15] at hhead90
  have hid_eq : compose9 id9 id9 = id9 := rfl
  rw [hid_eq] at hhead90
  have hne0 : L[idx]'(by omega) ≠ [] := hL.pieces_ne _ (List.getElem_mem (by omega))
  have hne90 : L[idx + 90]'hidx ≠ [] := hL.pieces_ne _ (List.getElem_mem hidx)
  apply mc_distinct_not_rot hL (i₁ := idx) (i₂ := idx + 90) (j₁ := 0) (j₂ := 0)
    (by omega) hidx (List.length_pos_iff.mpr hne0) (List.length_pos_iff.mpr hne90) (Or.inl (by omega))
  have heq0 : ((L[idx]'(by omega))[0]'(List.length_pos_iff.mpr hne0) : Vtx 9) = (L[idx]'(by omega)).head hne0 :=
    (List.head_eq_getElem_zero hne0).symm
  have heq90 : ((L[idx + 90]'hidx)[0]'(List.length_pos_iff.mpr hne90) : Vtx 9) = (L[idx + 90]'hidx).head hne90 :=
    (List.head_eq_getElem_zero hne90).symm
  rw [heq0, heq90, show (((L[idx]'(by omega)).head hne0 : Vtx 9) : List ℕ) = w0 from rfl, hhead0]
  have h90' : (((L[idx + 90]'hidx).head hne90 : Vtx 9) : List ℕ) = applyP (compose9 id9 (rowTmpl9.getD 0 [])) bw := hhead90
  rw [h90']

private theorem chk_forced_0_3_03 :
    let p0 := compose9 id9 (rowTmpl9.getD 0 [])
    let p84 := compose9 (powG9 14) p0
    (List.finRange 6).all (fun j =>
      let p1j := pnext9 5 j p84
      clashPair9 p0 6 p1j 8 || clashPair9 p84 5 p1j 8) = true := by decide

private theorem tokenDefs_zero_getElem (k t : ℕ) (ht : t < 6 * k) :
    (tokenDefs k 0)[t]'(by rw [tokenDefs_zero_len]; exact ht) = if t % 6 = 0 then 2 else 0 := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases t with
      | zero => rfl
      | succ t => cases t with
        | zero => rfl
        | succ t => cases t with
          | zero => rfl
          | succ t => cases t with
            | zero => rfl
            | succ t => cases t with
              | zero => rfl
              | succ t => cases t with
                | zero => rfl
                | succ t => omega
    | succ k' =>
      have hdef_g : (tokenDefs (k' + 1 + 1) 0)[t]'(by rw [tokenDefs_zero_len]; exact ht) =
          ((2 :: List.replicate 5 0) ++ tokenDefs (k' + 1) 0)[t]'(by simp [tokenDefs_zero_len]; omega) := rfl
      by_cases hlt6 : t < 6
      · rw [hdef_g, List.getElem_append_left (by simp; omega)]
        cases t with
        | zero => rfl
        | succ t => cases t with
          | zero => rfl
          | succ t => cases t with
            | zero => rfl
            | succ t => cases t with
              | zero => rfl
              | succ t => cases t with
                | zero => rfl
                | succ t => cases t with
                  | zero => rfl
                  | succ t => omega
      · rw [hdef_g, List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_replicate]
        rw [ih (t - 6) (by omega)]
        have hmod : (t - 6) % 6 = t % 6 := by omega
        rw [hmod]

theorem no_14_zero_cells_3_03 {L : List (List (Vtx 9))} (hL : IsModelChain 9 L)
    {idx : ℕ} (hidx : idx + 87 < L.length)
    (hdefs : ∀ t (ht : t < 84), 8 - (L[idx + t]'(by omega)).length = (tokenDefs 14 0)[t]'(by rw [tokenDefs_zero_len]; exact ht))
    (h84 : (L[idx + 84]'(by omega)).length = 5)
    (h85 : (L[idx + 85]'(by omega)).length = 8)
    (h86 : (L[idx + 86]'(by omega)).length = 8)
    (h87 : (L[idx + 87]'hidx).length = 8) : False := by
  set w0 := (((L[idx]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ)
  set bw := applyP r0Inv9 w0
  have hhead0 : w0 = applyP (compose9 id9 (rowTmpl9.getD 0 [])) bw :=
    (applyP_r0_inv_eq ((L[idx]'(by omega)).head _).2.length).symm
  have htd14_get : ∀ t (ht : t < 84), (tokenDefs 14 0)[t]'(by rw [tokenDefs_zero_len]; exact ht) =
      if t % 6 = 0 then 2 else 0 :=
    fun t ht => tokenDefs_zero_getElem 14 t ht
  have hlen_at_14 : ∀ t (ht : t < 84), (L[idx + t]'(by omega)).length = if t % 6 = 0 then 6 else 8 := by
    intro t ht
    have h := hdefs t ht
    have hle := hL.size_le _ (List.getElem_mem (by omega : idx + t < L.length))
    rw [htd14_get t ht] at h
    by_cases hmod : t % 6 = 0 <;> simp [hmod] at h ⊢ <;> omega
  have h0len : (L[idx]'(by omega)).length = 6 := by
    have := hlen_at_14 0 (by omega); simpa using this
  have hseam84 := slink3_2_05_3_03 hL (i := idx + 78) (by omega)
    (by have := hlen_at_14 78 (by omega); simpa using this)
    (fun s hs1 hs2 => by
      have := hlen_at_14 (78 + s) (by omega)
      have hmod : (78 + s) % 6 ≠ 0 := by omega
      simp [hmod] at this; simpa [Nat.add_assoc] using this)
    (by simpa [Nat.add_assoc] using h84)
    (fun s hs1 hs2 => by
      rcases (by omega : s = 7 ∨ s = 8 ∨ s = 9) with rfl | rfl | rfl
      · simpa [Nat.add_assoc] using h85
      · simpa [Nat.add_assoc] using h86
      · simpa [Nat.add_assoc] using h87)
  have hhead84 := run_powG9 hL 14 idx id9 (by decide) (by omega) hdefs (Or.inr h84)
    (fun _ _ => by simpa [Nat.add_assoc] using hseam84) bw hhead0
  have hid_eq : compose9 id9 (powG9 14) = powG9 14 :=
    compose9_id9_left (powG9 14) (fun x hx => isPerm9_mem_lt (powG9_isPerm 14) hx)
  rw [hid_eq] at hhead84
  have hp84_len := cellRows9_length (powG9 14) 0 (by omega)
  obtain ⟨j, hj⟩ := step_pnext9 hL (i := idx + 84) (by omega) hp84_len hhead84
  rw [h84] at hj
  have hpj_len := pnext9_len 5 j hp84_len
  have hc := List.all_eq_true.mp chk_forced_0_3_03 j (List.mem_finRange j)
  simp only [Bool.or_eq_true] at hc
  rcases hc with c0 | c84
  · exact no_clashPair9 hL (i₁ := idx) (i₂ := idx + 85) (by omega) (by omega) (by omega)
      (cellRows9_length id9 0 (by omega)) hpj_len hhead0 hj (by rwa [h0len, h85])
  · exact no_clashPair9 hL (i₁ := idx + 84) (i₂ := idx + 85) (by omega) (by omega) (by omega)
      hp84_len hpj_len hhead84 hj (by rwa [h84, h85])

def countZeros : List ℕ → ℕ
  | 0 :: rest => countZeros rest + 1
  | _ => 0

theorem countZeros_split (l : List ℕ) :
    l = List.replicate (countZeros l) 0 ++ l.drop (countZeros l) ∧
    (∀ h : l.drop (countZeros l) ≠ [], (l.drop (countZeros l)).head h ≠ 0) := by
  induction l with
  | nil => simp [countZeros]
  | cons a rest ih =>
    cases a with
    | zero =>
      simp only [countZeros, List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact ⟨by congr 1; exact ih.1, ih.2⟩
    | succ a =>
      simp [countZeros]

def countZeroCells : List ℕ → ℕ
  | 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest => countZeroCells rest + 1
  | _ => 0

theorem countZeroCells_split (l : List ℕ) :
    ∃ tail,
      l = tokenDefs (countZeroCells l) 0 ++ tail ∧
      (¬ ∃ rest, tail = 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest) := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases hpre : ∃ rest, l = 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest
    · obtain ⟨rest, rfl⟩ := hpre
      obtain ⟨tail, ht, hnot⟩ := ih rest.length (by simp at h; omega) rest rfl
      refine ⟨tail, ?_, hnot⟩
      change 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest =
        tokenDefs (countZeroCells rest + 1) 0 ++ tail
      cases hc : countZeroCells rest with
      | zero =>
        rw [hc] at ht
        simpa [tokenDefs] using ht
      | succ m =>
        rw [hc] at ht
        change 2 :: 0 :: 0 :: 0 :: 0 :: 0 :: rest =
          ((2 :: List.replicate 5 0) ++ tokenDefs (m + 1) 0) ++ tail
        rw [List.append_assoc, ← ht]
        simp
    · refine ⟨l, ?_, hpre⟩
      have h0 : countZeroCells l = 0 := by
        unfold countZeroCells
        split
        · exact absurd ⟨_, rfl⟩ hpre
        · rfl
      rw [h0]; rfl

private theorem take_advance {M seg tail : List ℕ} {idx : ℕ}
    (hsp : M = M.take idx ++ seg ++ tail) (hidx : idx ≤ M.length) :
    M = M.take (idx + seg.length) ++ tail := by
  have hlen : (M.take idx ++ seg).length = idx + seg.length := by
    rw [List.length_append, List.length_take]; omega
  have htk : M.take (idx + seg.length) = M.take idx ++ seg := by
    conv_lhs => rw [hsp, ← hlen]
    exact List.take_left
  rw [htk]; exact hsp

private theorem getElem_zero_of_replicate (r t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ r) (tail : List ℕ) (d : ℕ) :
    (d :: List.replicate r 0 ++ tail)[t]'(by simp; omega) = 0 := by
  rw [List.getElem_append_left (by simp; omega)]
  cases t with
  | zero => omega
  | succ m => simp [List.getElem_replicate]

private theorem getElem_zero_of_replicate2 (r t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ r + 1) (tail : List ℕ) (d1 d2 : ℕ) :
    (d1 :: d2 :: List.replicate r 0 ++ tail)[t]'(by simp; omega) = 0 := by
  rw [List.getElem_append_left (by simp; omega)]
  cases t with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' => simp [List.getElem_replicate]


private theorem score9_nil : score9 [] = 0 := rfl

private theorem score9_singleton (x : ℕ) : score9 [x] = 53 * (x : ℤ) - 18 := by
  simp [score9]

private theorem score9_d_rep (d r : ℕ) :
    score9 (d :: List.replicate r 0) = 53 * (d : ℤ) - 18 * ((r : ℤ) + 1) := by
  simp [score9, List.sum_replicate]

private theorem score9_1_d2_rep (d2 r : ℕ) :
    score9 (1 :: d2 :: List.replicate r 0) = 53 * (1 + (d2 : ℤ)) - 18 * ((r : ℤ) + 2) := by
  simp [score9, List.sum_replicate]; ring

private theorem score9_tokenDefs_zero (m : ℕ) : score9 (tokenDefs m 0) = -2 * (m : ℤ) := by
  cases m with
  | zero => simp [tokenDefs, score9]
  | succ m => rw [score9_tokenDefs (m + 1) 0 (by omega) (by omega)]; push_cast; ring

private theorem tokenDefs_split_last_endC (t endC : ℕ) :
    tokenDefs (t + 1) endC = tokenDefs t 0 ++ (2 :: List.replicate (5 - endC) 0) := by
  induction t with
  | zero => simp [tokenDefs]
  | succ m ihm =>
    change (2 :: List.replicate 5 0) ++ tokenDefs (m + 1) endC =
      tokenDefs (m + 1) 0 ++ (2 :: List.replicate (5 - endC) 0)
    rw [ihm, ← List.append_assoc]
    cases m <;> rfl

private theorem tokenDefs_zero_head_len {m : ℕ} (hm : 1 ≤ m) :
    (tokenDefs m 0)[0]'(by rw [tokenDefs_zero_len]; omega) = 2 := by
  rw [tokenDefs_zero_getElem m 0 (by omega)]; rfl

private theorem tokenDefs_head_eq_two {m endC : ℕ} (hm : 1 ≤ m) (hend : endC ≤ 5) :
    (tokenDefs m endC)[0]'(by rw [tokenDefs_length m endC hm hend]; omega) = 2 := by
  cases m with
  | zero => omega
  | succ m' =>
    have hsp := tokenDefs_split_last_endC m' endC
    have hl0 := tokenDefs_zero_len m'
    rw [show (tokenDefs (m' + 1) endC)[0]'(by rw [tokenDefs_length (m' + 1) endC (by omega) hend]; omega) =
          (tokenDefs m' 0 ++ (2 :: List.replicate (5 - endC) 0))[0]'(by rw [List.length_append, hl0]; simp) by congr 1]
    cases m' with
    | zero => simp [tokenDefs]
    | succ m'' =>
      rw [List.getElem_append_left (by rw [hl0]; omega)]
      exact tokenDefs_zero_head_len (by omega)

private theorem tokenDefs_getElem_of_endC {t endC s : ℕ} (hend : endC ≤ 5)
    (hs1 : 6 * t + 1 ≤ s) (hs2 : s < 6 * (t + 1) - endC) :
    (tokenDefs (t + 1) endC)[s]'(by rw [tokenDefs_length (t + 1) endC (by omega) hend]; omega) = 0 := by
  have hsp := tokenDefs_split_last_endC t endC
  have hl0 : (tokenDefs t 0).length = 6 * t := tokenDefs_zero_len t
  have hlr : s < (tokenDefs t 0 ++ (2 :: List.replicate (5 - endC) 0)).length := by
    rw [List.length_append, hl0, List.length_cons, List.length_replicate]; omega
  rw [show (tokenDefs (t + 1) endC)[s]'(by rw [tokenDefs_length (t + 1) endC (by omega) hend]; omega) =
        (tokenDefs t 0 ++ (2 :: List.replicate (5 - endC) 0))[s]'hlr by congr 1]
  have hidx_eq : s - (tokenDefs t 0).length = s - 6 * t := by rw [hl0]
  rw [List.getElem_append_right (by omega)]
  have : (2 :: List.replicate (5 - endC) 0)[s - (tokenDefs t 0).length]'(by simp; omega) =
      (2 :: List.replicate (5 - endC) 0)[s - 6 * t]'(by simp; omega) := by congr 1
  have h0 : ∀ n j (hj : 1 ≤ j) (h : j < (2 :: List.replicate n 0).length),
      (2 :: List.replicate n 0)[j]'h = 0 := by
    intro n j hj h
    cases j with
    | zero => omega
    | succ j' => simp [List.getElem_replicate]
  exact this.trans (h0 (5 - endC) (s - 6 * t) (by omega) (by simp; omega))

private theorem countZeros_drop_len (l : List ℕ) : (l.drop (countZeros l)).length ≤ l.length := by
  simp [List.length_drop]

private structure WalkCtx (A : SoundN9DFA) where
  L : List (List (Vtx 9))
  hL : IsModelChain 9 L
  R : List ℕ
  W : List ℕ
  R' : List ℕ
  M : List ℕ
  hM_def : M = R ++ W ++ R'
  hdef : modelDeficits 9 L = M
  hR1 : 1 ≤ R.length
  hR6 : R.length ≤ 6
  hR'1 : 1 ≤ R'.length
  hR'6 : R'.length ≤ 6
  hzR : ∀ x ∈ R, x = 0
  hzR' : ∀ x ∈ R', x = 0
  hrunR : ∀ pre y Z post, modelDeficits 9 L = pre ++ y :: Z ++ post →
    (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 6
  hU : ChainC.UnitRule M

namespace WalkCtx

variable {A : SoundN9DFA} (C : WalkCtx A)

private theorem score_R : -108 ≤ score9 C.R := by
  have hs : C.R.sum = 0 := ChainC.sum_eq_zero_of_zeros C.R C.hzR
  have := C.hR6
  unfold score9; rw [hs]; omega

private theorem len_eq : C.M.length = C.L.length := by
  rw [← C.hdef]; simp [modelDeficits]

private theorem get_def {i : ℕ} (hi : i < C.L.length) :
    8 - (C.L[i]'hi).length = C.M[i]'(by rw [C.len_eq]; exact hi) := by
  have h1 := congrArg (fun l => l.getD i 0) C.hdef
  simp only [modelDeficits] at h1
  rw [getD_eq_getElem' _ _ (by simp; exact hi),
      getD_eq_getElem' _ _ (by rw [C.len_eq]; exact hi)] at h1
  simpa [modelDeficits] using h1

private theorem idx_lt {idx : ℕ} {rem : List ℕ} (hsp : C.M = C.M.take idx ++ rem) (hne : rem ≠ []) :
    idx < C.M.length := by
  have h1 := congrArg List.length hsp
  have hpos := List.length_pos_iff.mpr hne
  rw [List.length_append, List.length_take] at h1
  omega

private theorem get_rem {idx : ℕ} {rem : List ℕ} (hsp : C.M = C.M.take idx ++ rem)
    (t : ℕ) (ht : t < rem.length) :
    ∃ hi : idx + t < C.L.length, 8 - (C.L[idx + t]'hi).length = rem[t]'ht := by
  have hne : rem ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hle := C.idx_lt hsp hne
  have htl : (C.M.take idx).length = idx := by rw [List.length_take]; omega
  have hlt_M : idx + t < C.M.length := by
    have h1 := congrArg List.length hsp
    rw [List.length_append, htl] at h1; omega
  have hlt_L : idx + t < C.L.length := by rw [← C.len_eq]; exact hlt_M
  refine ⟨hlt_L, ?_⟩
  rw [C.get_def hlt_L]
  have hval := congrArg (fun l => l.getD (idx + t) 0) hsp
  rw [getD_eq_getElem' _ _ hlt_M,
      getD_eq_getElem' _ _ (by rw [List.length_append, htl]; omega),
      List.getElem_append_right (by rw [htl]; omega)] at hval
  simpa [htl] using hval

private theorem len_at {idx : ℕ} {rem : List ℕ} (hsp : C.M = C.M.take idx ++ rem)
    (t : ℕ) (ht : t < rem.length) :
    ∃ hi : idx + t < C.L.length, (C.L[idx + t]'hi).length = 8 - rem[t]'ht := by
  obtain ⟨hi, he⟩ := C.get_rem hsp t ht
  have hle := C.hL.size_le _ (List.getElem_mem hi)
  exact ⟨hi, by omega⟩

private theorem len_eq_at {idx : ℕ} {rem : List ℕ} (hsp : C.M = C.M.take idx ++ rem)
    (t : ℕ) (ht : t < rem.length) (v : ℕ) (hv : rem[t]'ht = v) :
    ∃ hi : idx + t < C.L.length, (C.L[idx + t]'hi).length = 8 - v := by
  obtain ⟨hi, he⟩ := C.len_at hsp t ht
  exact ⟨hi, by rw [hv] at he; exact he⟩

private theorem take_step {idx : ℕ} {seg tail : List ℕ}
    (hsp : C.M = C.M.take idx ++ seg ++ tail) (hidx : idx ≤ C.M.length) :
    C.M = C.M.take (idx + seg.length) ++ tail :=
  take_advance hsp hidx

private theorem zero_run_le6 {idx y r : ℕ} {tail : List ℕ} (hy : 0 < y)
    (hsp : C.M = C.M.take idx ++ y :: List.replicate r 0 ++ tail) : r ≤ 6 := by
  have := C.hrunR (C.M.take idx) y (List.replicate r 0) tail (C.hdef.trans hsp)
    (fun z hz => (List.mem_replicate.mp hz).2) hy
  simpa using this

private theorem not_singleton_pos {idx d : ℕ} (hsp : C.M = C.M.take idx ++ [d]) (hd : 0 < d) :
    False := by
  have hR'ne : C.R' ≠ [] := List.ne_nil_of_length_pos (by have := C.hR'1; omega)
  have hlast : C.M.getLast? = some 0 := by
    rw [C.hM_def, List.getLast?_append_of_ne_nil _ hR'ne, List.getLast?_eq_some_getLast hR'ne]
    exact congrArg some (C.hzR' _ (List.getLast_mem hR'ne))
  rw [hsp, List.getLast?_append_of_ne_nil _ (by simp : ([d] : List ℕ) ≠ [])] at hlast
  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
  omega

private theorem unit_ge2 {idx d2 : ℕ} {rest2 : List ℕ}
    (hsp : C.M = C.M.take idx ++ 1 :: d2 :: rest2)
    (h1i : 1 ≤ idx)
    (hm1 : ∃ hi : idx - 1 < C.L.length, (C.L[idx - 1]'hi).length = 8) :
    2 ≤ d2 := by
  obtain ⟨hi1, h8⟩ := hm1
  have hltM : idx - 1 < C.M.length := by rw [C.len_eq]; exact hi1
  have hm0 : C.M[idx - 1]'hltM = 0 := by
    have := C.get_def hi1; rw [h8] at this; omega
  have htk : C.M.take idx = C.M.take (idx - 1) ++ [0] := by
    rw [show idx = (idx - 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hltM]
    simp [hm0]
  exact C.hU (C.M.take (idx - 1)) rest2 d2 (hsp.trans (by rw [htk]; simp [List.append_assoc]))

private theorem kill_d_06_d2 {idx d d2 : ℕ} {tail : List ℕ}
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hd2 : d2 ≤ 3)
    (hsp : C.M = C.M.take idx ++ d :: List.replicate 6 0 ++ d2 :: tail) : False := by
  have hsp' : C.M = C.M.take idx ++ (d :: List.replicate 6 0 ++ d2 :: tail) := by
    simpa [List.append_assoc] using hsp
  obtain ⟨_, h0⟩ := C.len_eq_at hsp' 0 (by simp) d (by simp)
  obtain ⟨hi7, h7⟩ := C.len_eq_at hsp' 7 (by simp) d2
    (by rw [List.getElem_append_right (by simp)]; simp)
  exact no_d_06_d2 C.hL (i := idx) (by omega) ⟨hd1, hd4⟩ hd2 h0
    (fun s hs1 hs2 => by
      obtain ⟨_, hs⟩ := C.len_eq_at hsp' s (by simp; omega) 0
        (getElem_zero_of_replicate 6 s hs1 hs2 (d2 :: tail) d)
      exact hs)
    h7

private theorem kill_0_0_1_2 {idx : ℕ} {rest : List ℕ}
    (hsp : C.M = C.M.take idx ++ 1 :: 2 :: rest)
    (h2p : 2 ≤ idx ∧ ∃ h2 : idx - 2 < C.L.length, ∃ h1 : idx - 1 < C.L.length,
      (C.L[idx - 2]'h2).length = 8 ∧ (C.L[idx - 1]'h1).length = 8) : False := by
  obtain ⟨h2i, _, _, hm2, hm1⟩ := h2p
  obtain ⟨_, h0⟩ := C.len_eq_at hsp 0 (by simp) 1 rfl
  obtain ⟨hi1, h1⟩ := C.len_eq_at hsp 1 (by simp) 2 rfl
  exact no_0_0_1_2 C.hL (i := idx - 2) (by omega) hm2
    (by simpa [show idx - 2 + 1 = idx - 1 by omega] using hm1)
    (by simpa [show idx - 2 + 2 = idx by omega] using h0)
    (by simpa [show idx - 2 + 3 = idx + 1 by omega] using h1)

private theorem kill_0_0_2_1_00 {idx r : ℕ} {tail : List ℕ}
    (hr2 : 2 ≤ r)
    (hsp : C.M = C.M.take idx ++ 2 :: 1 :: List.replicate r 0 ++ tail)
    (h2p : 2 ≤ idx ∧ ∃ h2 : idx - 2 < C.L.length, ∃ h1 : idx - 1 < C.L.length,
      (C.L[idx - 2]'h2).length = 8 ∧ (C.L[idx - 1]'h1).length = 8) : False := by
  obtain ⟨h2i, _, _, hm2, hm1⟩ := h2p
  have hsp' : C.M = C.M.take idx ++ (2 :: 1 :: List.replicate r 0 ++ tail) := by
    simpa [List.append_assoc] using hsp
  obtain ⟨_, h0⟩ := C.len_eq_at hsp' 0 (by simp) 2 (by simp)
  obtain ⟨_, h1⟩ := C.len_eq_at hsp' 1 (by simp) 1 (by simp)
  obtain ⟨_, h2⟩ := C.len_eq_at hsp' 2 (by simp; omega) 0
    (getElem_zero_of_replicate2 r 2 (by omega) (by omega) tail 2 1)
  obtain ⟨hi3, h3⟩ := C.len_eq_at hsp' 3 (by simp; omega) 0
    (getElem_zero_of_replicate2 r 3 (by omega) (by omega) tail 2 1)
  exact no_0_0_2_1_0_0 C.hL (i := idx - 2) (by omega) hm2
    (by simpa [show idx - 2 + 1 = idx - 1 by omega] using hm1)
    (by simpa [show idx - 2 + 2 = idx by omega] using h0)
    (by simpa [show idx - 2 + 3 = idx + 1 by omega] using h1)
    (by simpa [show idx - 2 + 4 = idx + 2 by omega] using h2)
    (by simpa [show idx - 2 + 5 = idx + 3 by omega] using h3)

private theorem kill_14_3_05 {idx m : ℕ} {tail : List ℕ}
    (hm14 : 14 ≤ m)
    (hsp : C.M = C.M.take idx ++ tokenDefs m 0 ++ 3 :: List.replicate 5 0 ++ tail) : False := by
  have hidxM : idx ≤ C.M.length := Nat.le_of_lt (C.idx_lt (by simpa [List.append_assoc] using hsp) (by simp))
  have hsplit : tokenDefs m 0 = tokenDefs (m - 14) 0 ++ tokenDefs 14 0 := by
    rw [← tokenDefs_add, show m - 14 + 14 = m by omega]
  have hsp14 := C.take_step (idx := idx) (seg := tokenDefs (m - 14) 0)
    (tail := tokenDefs 14 0 ++ 3 :: List.replicate 5 0 ++ tail)
    (hsp.trans (by rw [hsplit]; simp [List.append_assoc])) hidxM
  set j0 := idx + (tokenDefs (m - 14) 0).length
  have hl14 : (tokenDefs 14 0).length = 84 := tokenDefs_zero_len 14
  have hdefs : ∀ s (hs : s < 84),
      8 - (C.L[j0 + s]'(by
        have := C.idx_lt hsp14 (by simp)
        have hlen1 := congrArg List.length hsp14
        rw [List.length_append, List.length_take] at hlen1
        have := C.len_eq; simp [hl14] at hlen1; omega)).length =
        (tokenDefs 14 0)[s]'(by rw [hl14]; exact hs) := by
    intro s hs
    obtain ⟨_, hs'⟩ := C.get_rem hsp14 s (by simp [hl14]; omega)
    rw [List.getElem_append_left (by simp [hl14]; omega),
        List.getElem_append_left (by rw [hl14]; exact hs)] at hs'
    exact hs'
  obtain ⟨_, h84⟩ := C.len_eq_at hsp14 84 (by simp [hl14]) 3
    (by rw [List.getElem_append_left (by simp [hl14]), List.getElem_append_right (by rw [hl14])]; simp [hl14])
  obtain ⟨_, h85⟩ := C.len_eq_at hsp14 85 (by simp [hl14]; omega) 0
    (by rw [List.getElem_append_left (by simp [hl14]), List.getElem_append_right (by rw [hl14]; omega)]; simp [hl14])
  obtain ⟨_, h86⟩ := C.len_eq_at hsp14 86 (by simp [hl14]; omega) 0
    (by rw [List.getElem_append_left (by simp [hl14]), List.getElem_append_right (by rw [hl14]; omega)]; simp [hl14])
  obtain ⟨hi87, h87⟩ := C.len_eq_at hsp14 87 (by simp [hl14]; omega) 0
    (by rw [List.getElem_append_left (by simp [hl14]), List.getElem_append_right (by rw [hl14]; omega)]; simp [hl14])
  exact no_14_zero_cells_3_03 C.hL hi87 hdefs h84 h85 h86 h87

private theorem kill_15_2 {idx : ℕ} {rf : List ℕ}
    (hsp : C.M = C.M.take idx ++ tokenDefs 15 0 ++ 2 :: rf) : False := by
  have hl15 : (tokenDefs 15 0).length = 90 := tokenDefs_zero_len 15
  have hsp' : C.M = C.M.take idx ++ (tokenDefs 15 0 ++ 2 :: rf) := by
    simpa [List.append_assoc] using hsp
  obtain ⟨hi90, h90⟩ := C.len_eq_at hsp' 90 (by simp [hl15]) 2
    (by rw [List.getElem_append_right (by omega)]; simp [hl15])
  exact no_15_zero_cells_plus_2 C.hL hi90
    (fun s hs => by
      obtain ⟨_, hs'⟩ := C.get_rem hsp' s (by simp [hl15]; omega)
      rw [List.getElem_append_left (by rw [hl15]; exact hs)] at hs'
      exact hs')
    h90

/-- Clean `pm`-mode invariant for `parse`. -/
private def ModeOk (idx u : ℕ) (sc : ℤ) (pm : ℕ) (rem : List ℕ) : Prop :=
  match pm with
  | 0 => score9 C.R = -18 ∧ sc = 0 ∧ idx = 1
  | 1 => 8 ≤ sc ∧ u = A.rootH ∧ ((1 ≤ idx ∧ ∃ h : idx - 1 < C.L.length, (C.L[idx - 1]'h).length = 8) ∨ 81 ≤ sc)
  | 2 => 2 ≤ idx ∧ ∃ h2 : idx - 2 < C.L.length, ∃ h1 : idx - 1 < C.L.length,
      (C.L[idx - 2]'h2).length = 8 ∧ (C.L[idx - 1]'h1).length = 8
  | 3 => 8 ≤ sc ∧ u = A.rootH ∧ ∀ rest, rem ≠ 1 :: rest
  | 4 => 61 ≤ sc ∧ u = A.rootH ∧ 1 ≤ idx ∧ ∃ h : idx - 1 < C.L.length, (C.L[idx - 1]'h).length = 7
  | _ => False

private theorem prev2_of_rep {idx d r : ℕ} {tail : List ℕ} (hr2 : 2 ≤ r)
    (hspZ : C.M = C.M.take idx ++ d :: List.replicate r 0 ++ tail) :
    2 ≤ idx + (1 + r) ∧
      ∃ h2 : idx + (1 + r) - 2 < C.L.length, ∃ h1 : idx + (1 + r) - 1 < C.L.length,
        (C.L[idx + (1 + r) - 2]'h2).length = 8 ∧ (C.L[idx + (1 + r) - 1]'h1).length = 8 := by
  have hsp' : C.M = C.M.take idx ++ (d :: List.replicate r 0 ++ tail) := by
    simpa [List.append_assoc] using hspZ
  obtain ⟨h2, he2⟩ := C.len_eq_at hsp' (r - 1) (by simp; omega) 0
    (getElem_zero_of_replicate r (r - 1) (by omega) (by omega) tail d)
  obtain ⟨h1, he1⟩ := C.len_eq_at hsp' r (by simp) 0
    (getElem_zero_of_replicate r r (by omega) (by omega) tail d)
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simpa [show idx + (1 + r) - 2 = idx + (r - 1) by omega] using he2
  · simpa [show idx + (1 + r) - 1 = idx + r by omega] using he1

private theorem prev2_of_rep2 {idx d1 d2 r : ℕ} {tail : List ℕ} (hr2 : 2 ≤ r)
    (hspZ : C.M = C.M.take idx ++ d1 :: d2 :: List.replicate r 0 ++ tail) :
    2 ≤ idx + (2 + r) ∧
      ∃ h2 : idx + (2 + r) - 2 < C.L.length, ∃ h1 : idx + (2 + r) - 1 < C.L.length,
        (C.L[idx + (2 + r) - 2]'h2).length = 8 ∧ (C.L[idx + (2 + r) - 1]'h1).length = 8 := by
  have hsp' : C.M = C.M.take idx ++ (d1 :: d2 :: List.replicate r 0 ++ tail) := by
    simpa [List.append_assoc] using hspZ
  obtain ⟨h2, he2⟩ := C.len_eq_at hsp' r (by simp; omega) 0
    (getElem_zero_of_replicate2 r r (by omega) (by omega) tail d1 d2)
  obtain ⟨h1, he1⟩ := C.len_eq_at hsp' (r + 1) (by simp) 0
    (getElem_zero_of_replicate2 r (r + 1) (by omega) (by omega) tail d1 d2)
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simpa [show idx + (2 + r) - 2 = idx + r by omega] using he2
  · simpa [show idx + (2 + r) - 1 = idx + (r + 1) by omega] using he1

private theorem prev1_of_rep {idx d r : ℕ} {tail : List ℕ} (hr1 : 1 ≤ r)
    (hspZ : C.M = C.M.take idx ++ d :: List.replicate r 0 ++ tail) :
    1 ≤ idx + (1 + r) ∧ ∃ h : idx + (1 + r) - 1 < C.L.length,
      (C.L[idx + (1 + r) - 1]'h).length = 8 := by
  have hsp' : C.M = C.M.take idx ++ (d :: List.replicate r 0 ++ tail) := by
    simpa [List.append_assoc] using hspZ
  obtain ⟨h1, he1⟩ := C.len_eq_at hsp' r (by simp) 0
    (getElem_zero_of_replicate r r hr1 (Nat.le_refl r) tail d)
  exact ⟨by omega, by omega, by simpa [show idx + (1 + r) - 1 = idx + r by omega] using he1⟩

private theorem prev2_of_tok {idx t endC : ℕ} {tail : List ℕ}
    (hend : endC ≤ 3) (hsp : C.M = C.M.take idx ++ tokenDefs (t + 1) endC ++ tail) :
    let len := (tokenDefs (t + 1) endC).length
    2 ≤ idx + len ∧ ∃ h2 : idx + len - 2 < C.L.length, ∃ h1 : idx + len - 1 < C.L.length,
      (C.L[idx + len - 2]'h2).length = 8 ∧ (C.L[idx + len - 1]'h1).length = 8 := by
  have hl : (tokenDefs (t + 1) endC).length = 6 * (t + 1) - endC :=
    tokenDefs_length (t + 1) endC (by omega) (by omega)
  have hsp' : C.M = C.M.take idx ++ (tokenDefs (t + 1) endC ++ tail) := by
    simpa [List.append_assoc] using hsp
  have h2_at : 6 * t + 1 ≤ 6 * (t + 1) - endC - 2 := by omega
  have h1_at : 6 * t + 1 ≤ 6 * (t + 1) - endC - 1 := by omega
  obtain ⟨hi2, he2⟩ := C.len_eq_at hsp' (6 * (t + 1) - endC - 2) (by simp; omega) 0
    (by rw [List.getElem_append_left (by omega)]
        exact tokenDefs_getElem_of_endC (by omega) h2_at (by omega))
  obtain ⟨hi1, he1⟩ := C.len_eq_at hsp' (6 * (t + 1) - endC - 1) (by simp; omega) 0
    (by rw [List.getElem_append_left (by omega)]
        exact tokenDefs_getElem_of_endC (by omega) h1_at (by omega))
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simpa [show idx + (tokenDefs (t + 1) endC).length - 2 = idx + (6 * (t + 1) - endC - 2) by omega] using he2
  · simpa [show idx + (tokenDefs (t + 1) endC).length - 1 = idx + (6 * (t + 1) - endC - 1) by omega] using he1

private theorem prev2_of_tok0 {idx m : ℕ} {tail : List ℕ}
    (hm : 1 ≤ m) (hsp : C.M = C.M.take idx ++ tokenDefs m 0 ++ tail) :
    2 ≤ idx + 6 * m ∧ ∃ h2 : idx + 6 * m - 2 < C.L.length, ∃ h1 : idx + 6 * m - 1 < C.L.length,
      (C.L[idx + 6 * m - 2]'h2).length = 8 ∧ (C.L[idx + 6 * m - 1]'h1).length = 8 := by
  have hl : (tokenDefs m 0).length = 6 * m := tokenDefs_zero_len m
  have hsp' : C.M = C.M.take idx ++ (tokenDefs m 0 ++ tail) := by
    simpa [List.append_assoc] using hsp
  have hmod2 : (6 * m - 2) % 6 ≠ 0 := by omega
  have hmod1 : (6 * m - 1) % 6 ≠ 0 := by omega
  obtain ⟨hi2, he2⟩ := C.len_eq_at hsp' (6 * m - 2) (by simp [hl]; omega) 0
    (by rw [List.getElem_append_left (by rw [hl]; omega), tokenDefs_zero_getElem m _ (by omega)]; simp [hmod2])
  obtain ⟨hi1, he1⟩ := C.len_eq_at hsp' (6 * m - 1) (by simp [hl]; omega) 0
    (by rw [List.getElem_append_left (by rw [hl]; omega), tokenDefs_zero_getElem m _ (by omega)]; simp [hmod1])
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simpa [show idx + 6 * m - 2 = idx + (6 * m - 2) by omega] using he2
  · simpa [show idx + 6 * m - 1 = idx + (6 * m - 1) by omega] using he1

private theorem hStep_du_ge {u : ℕ} {nu : List ℕ} {used : List (ℕ × List ℕ)}
    {idx m : ℕ} {bw : List ℕ} {tail : List ℕ}
    (hu : u < A.numStates) (hnu : isPerm9 nu = true) (hinv : A.inv u nu used)
    (hused : ∀ r ∈ used, RealizedBy C.hL idx bw r)
    (hhead_2 : ∀ (h0 : idx < C.L.length), (C.L[idx]'h0).length = 6 →
      (((C.L[idx]'h0).head (C.hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 9) : List ℕ) =
        applyP (compose9 nu (rowTmpl9.getD 0 [])) bw)
    (hm1 : 1 ≤ m) (hm15 : m ≤ 15)
    (hsp : C.M = C.M.take idx ++ tokenDefs m 0 ++ tail) :
    m ≤ A.d u + 9 := by
  have hl0 : (tokenDefs m 0).length = 6 * m := tokenDefs_zero_len m
  have hl1 : (tokenDefs m 1).length = 6 * m - 1 := tokenDefs_length m 1 hm1 (by omega)
  have hsp' : C.M = C.M.take idx ++ (tokenDefs m 0 ++ tail) := by
    simpa [List.append_assoc] using hsp
  have h0eq := tokenDefs_0_eq_1_append_0 m hm1
  have hne' : tokenDefs m 0 ++ tail ≠ [] := by simp [List.ne_nil_of_length_pos (by omega : 0 < (tokenDefs m 0).length)]
  have hidx_lt := C.idx_lt hsp' hne'
  have hM_len_ge : idx + 6 * m ≤ C.L.length := by
    have h1 := congrArg List.length hsp'
    rw [List.length_append, List.length_take] at h1
    have := C.len_eq; simp [hl0] at h1; omega
  have hdefs1 : ∀ s (hs : s < (tokenDefs m 1).length),
      8 - (C.L[idx + s]'(by omega)).length = (tokenDefs m 1)[s]'hs := by
    intro s hs
    obtain ⟨_, hs'⟩ := C.get_rem hsp' s (by simp [hl0]; omega)
    rw [List.getElem_append_left (by omega)] at hs'
    have hv : (tokenDefs m 0)[s]'(by omega) = (tokenDefs m 1)[s]'hs := by
      rw [show (tokenDefs m 0)[s]'(by omega) = (tokenDefs m 1 ++ [0])[s]'(by rw [List.length_append]; omega) by congr 1]
      exact List.getElem_append_left hs
    exact hs'.trans hv
  obtain ⟨_, h0_len⟩ := C.len_eq_at hsp' 0 (by simp [hl0]; omega) 2
    (by rw [List.getElem_append_left (by omega)]; exact tokenDefs_zero_head_len hm1)
  obtain ⟨_, hrf, _, _, _⟩ := realize_token C.hL (idx := idx) (ell := m) (endC := 1)
    hm1 (by omega) (by omega) hnu (hhead_2 _ h0_len) hdefs1 hused
  obtain ⟨hn1, hn2, hn3, _, _⟩ := A.hStep u nu used m false hu hnu hinv hm1 hm15 hrf
  have hge := (score9_step_ge A (u := u) (ell := m) (isNeg := false) hu hm1 hm15 hn1 hn2 hn3).2
  simp only [Bool.false_eq_true, ↓reduceIte] at hge
  rw [score9_tokenDefs m 1 hm1 (by omega)] at hge
  omega

private theorem hStepQ3_le8 {u : ℕ} {nu : List ℕ} {used : List (ℕ × List ℕ)}
    {idx m : ℕ} {bw : List ℕ} {tail : List ℕ}
    (hu : u < A.numStates) (hnu : isPerm9 nu = true) (hinv : A.inv u nu used)
    (hused : ∀ r ∈ used, RealizedBy C.hL idx bw r)
    (hhead_2 : ∀ (h0 : idx < C.L.length), (C.L[idx]'h0).length = 6 →
      (((C.L[idx]'h0).head (C.hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 9) : List ℕ) =
        applyP (compose9 nu (rowTmpl9.getD 0 [])) bw)
    (hm9 : 9 ≤ m) (hm13 : m ≤ 13)
    (hsp : C.M = C.M.take idx ++ tokenDefs m 0 ++ 3 :: List.replicate 5 0 ++ tail) :
    m ≤ A.d u + 8 := by
  have hl : (tokenDefs m 0).length = 6 * m := tokenDefs_zero_len m
  have hsp' : C.M = C.M.take idx ++ (tokenDefs m 0 ++ 3 :: List.replicate 5 0 ++ tail) := by
    simpa [List.append_assoc] using hsp
  have hidx_lt := C.idx_lt hsp' (by simp)
  have hM_ge : idx + 6 * m + 6 ≤ C.L.length := by
    have h1 := congrArg List.length hsp'
    rw [List.length_append, List.length_take] at h1
    have := C.len_eq; simp [hl] at h1; omega
  have hdefs_m : ∀ s (hs : s < (tokenDefs m 0).length),
      8 - (C.L[idx + s]'(by omega)).length = (tokenDefs m 0)[s]'hs := by
    intro s hs
    obtain ⟨_, hs'⟩ := C.get_rem hsp' s (by simp [hl]; omega)
    rw [List.getElem_append_left (by simp [hl]; omega),
        List.getElem_append_left hs] at hs'
    exact hs'
  obtain ⟨_, h0_len⟩ := C.len_eq_at hsp' 0 (by simp [hl]) 2
    (by rw [List.getElem_append_left (by simp [hl]),
            List.getElem_append_left (by rw [hl]; omega)]
        exact tokenDefs_zero_head_len (by omega))
  obtain ⟨_, ⟨hpw_m, hdisj_m⟩, hall_m, _, _⟩ := realize_token C.hL (idx := idx) (ell := m) (endC := 0)
    (by omega) (by omega) (by omega) hnu (hhead_2 _ h0_len) hdefs_m hused
  have hlen_at_idx : ∀ s (hs : s < (tokenDefs m 0 ++ 3 :: List.replicate 5 0).length),
      (C.L[idx + s]'(by simp [hl] at hs; omega)).length = 8 - (tokenDefs m 0 ++ 3 :: List.replicate 5 0)[s]'hs := by
    intro s hs
    obtain ⟨_, he⟩ := C.len_at hsp' s (by simp [hl] at hs ⊢; omega)
    rwa [List.getElem_append_left hs] at he
  have hseam_m : (((C.L[idx + 6 * m]'(by omega)).head (C.hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) =
      applyP (pnext9 8 f0 id9)
        (((C.L[idx + 6 * m - 1]'(by omega)).head (C.hL.pieces_ne _ (List.getElem_mem _)) : Vtx 9) : List ℕ) := by
    have hbase := slink3_2_05_3_03 C.hL (i := idx + 6 * (m - 1)) (by omega)
      (by have := hlen_at_idx (6 * (m - 1)) (by simp [hl]; omega)
          rw [List.getElem_append_left (by omega), tokenDefs_zero_getElem m _ (by omega)] at this
          simpa [show (6 * (m - 1)) % 6 = 0 by omega, Nat.add_assoc] using this)
      (fun s hs1 hs2 => by
          have := hlen_at_idx (6 * (m - 1) + s) (by simp [hl]; omega)
          rw [List.getElem_append_left (by omega), tokenDefs_zero_getElem m _ (by omega)] at this
          have hm0 : (6 * (m - 1) + s) % 6 ≠ 0 := by omega
          simp only [hm0, ↓reduceIte, Nat.sub_zero] at this
          simpa [Nat.add_assoc] using this)
      (by have := hlen_at_idx (6 * m) (by simp [hl])
          rw [List.getElem_append_right (by omega)] at this
          simpa [hl, show idx + 6 * (m - 1) + 6 = idx + 6 * m by omega] using this)
      (fun s hs1 hs2 => by
          have := hlen_at_idx (6 * (m - 1) + s) (by simp [hl]; omega)
          rw [List.getElem_append_right (by omega)] at this
          simp only [hl, show 6 * (m - 1) + s - 6 * m = s - 6 by omega] at this
          have h0 : ∀ j (hj : 1 ≤ j) (h : j < (3 :: List.replicate 5 0).length),
              (3 :: List.replicate 5 0)[j]'h = 0 := by
            intro j hj h
            cases j with
            | zero => omega
            | succ j' =>
              have : j' < 5 := by simp at h; omega
              rcases (by omega : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 ∨ j' = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
          rw [h0 (s - 6) (by omega) (by simp; omega)] at this
          simpa [Nat.add_assoc] using this)
    simpa [show idx + 6 * (m - 1) + 6 = idx + 6 * m by omega,
           show idx + 6 * (m - 1) + 5 = idx + 6 * m - 1 by omega] using hbase
  have h5_len : (C.L[idx + 6 * m]'(by omega)).length = 5 := by
    have := hlen_at_idx (6 * m) (by simp [hl])
    rw [List.getElem_append_right (by omega)] at this
    simpa [hl] using this
  have hhead_m := run_powG9 C.hL m idx nu hnu (by omega) (fun s hs => hdefs_m s (by rw [hl]; exact hs)) (Or.inr h5_len)
    (fun _ _ => hseam_m) bw (hhead_2 _ h0_len)
  have hrf_q3 : RowsFree used ((tokenRows nu m 0).1 ++ [rawRow9 (compose9 nu (powG9 m)) 0]) := by
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw_m, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      obtain ⟨i1, hi1, nu1, j1, hlt1, hj1, hsz1, rfl, h1⟩ := hall_m a (List.mem_append_right used ha)
      exact not_rowEquiv_of_realized_lt C.hL hi1 (by omega) (by rw [hl] at hlt1; exact hlt1)
        hj1 (by omega) hsz1 (by omega) h1 hhead_m
    · intro a ha b hb
      rw [List.mem_append] at hb
      rcases hb with hb1 | hb2
      · exact hdisj_m a ha b hb1
      · simp only [List.mem_singleton] at hb2; subst hb2
        obtain ⟨i1, hi1, nu1, j1, hlt1, hj1, hsz1, rfl, h1⟩ := hused a ha
        exact not_rowEquiv_of_realized_lt C.hL hi1 (by omega) (by omega)
          hj1 (by omega) hsz1 (by omega) h1 hhead_m
  exact A.hStepQ3 u nu used m hu hnu hinv hm9 hm13 hrf_q3

private theorem parse_main :
    ∀ (n idx u : ℕ) (nu : List ℕ) (used : List (ℕ × List ℕ))
      (sc : ℤ) (pm : ℕ) (bw rem : List ℕ),
      rem.length = n →
      C.M = C.M.take idx ++ rem →
      (∀ hne : rem ≠ [], 0 < rem.head hne) →
      (hne : rem ≠ []) →
      u < A.numStates →
      isPerm9 nu = true →
      A.inv u nu used →
      (∀ r ∈ used, RealizedBy C.hL idx bw r) →
      (∀ (h0 : idx < C.L.length), (C.L[idx]'h0).length = 6 →
        (((C.L[idx]'h0).head (C.hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 9) : List ℕ) =
          applyP (compose9 nu (rowTmpl9.getD 0 [])) bw) →
      2 * (A.d u : ℤ) - 34 ≤ sc →
      C.ModeOk idx u sc pm rem →
      -180 ≤ score9 C.R + sc + score9 rem := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro idx u nu used sc pm bw rem hlen hsp hpos hne hu hnu hinv hused hhead_2 hsc hmode
    have hscore_R := C.score_R
    have hsc_neg34 : -34 ≤ sc := by omega
    have hidxM : idx ≤ C.M.length := Nat.le_of_lt (C.idx_lt hsp hne)
    have do_reset : ∀ (idx' : ℕ) (tail : List ℕ) (sc' : ℤ) (pm' : ℕ),
        tail.length < n → C.M = C.M.take idx' ++ tail →
        (∀ h : tail ≠ [], 0 < tail.head h) → (hte : tail ≠ []) →
        0 ≤ sc' → C.ModeOk idx' A.rootH sc' pm' tail →
        -180 ≤ score9 C.R + sc' + score9 tail := by
      intro idx' tail sc' pm' hlt hsp' hpos' hte hsc' hm'
      obtain ⟨hi0, _⟩ := C.get_rem hsp' 0 (List.length_pos_iff.mpr hte)
      set w0' := (((C.L[idx']'hi0).head (C.hL.pieces_ne _ (List.getElem_mem hi0)) : Vtx 9) : List ℕ)
      exact ih tail.length hlt idx' A.rootH id9 [] sc' pm' (applyP r0Inv9 w0') tail rfl hsp'
        hpos' hte A.hrootH_lt (by decide) (A.hInv_rootH id9 (by decide))
        (fun _ h => by simp at h)
        (fun _ _ => (applyP_r0_inv_eq ((C.L[idx']'hi0).head _).2.length).symm)
        (by rw [A.hrootH_d]; omega) hm'
    have finish_ge3 : ∀ (idx' d : ℕ) (rest : List ℕ) (scm : ℤ),
        3 ≤ d → C.M = C.M.take idx' ++ d :: rest → rest.length < n → -34 ≤ scm →
        -180 ≤ score9 C.R + scm + score9 (d :: rest) := by
      intro idx' d rest scm hd hsp' hlt hscm
      have hidx'M := Nat.le_of_lt (C.idx_lt hsp' (by simp))
      obtain ⟨hspZ, hhZ⟩ := countZeros_split rest
      set r := countZeros rest
      set tail := rest.drop r
      have hsp_Z : C.M = C.M.take idx' ++ d :: List.replicate r 0 ++ tail :=
        hsp'.trans (by rw [hspZ]; simp [List.append_assoc])
      have hr6 := C.zero_run_le6 (by omega) hsp_Z
      have hsc_seg := score9_d_rep d r
      rw [show d :: rest = (d :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
      by_cases hte : tail = []
      · rw [hte, score9_nil]; omega
      · have htp : 0 < tail.head hte := by have := hhZ hte; omega
        have hsp_t : C.M = C.M.take (idx' + (1 + r)) ++ tail := by
          simpa [List.length_cons, List.length_replicate, show r + 1 = 1 + r by omega] using C.take_step hsp_Z hidx'M
        by_cases hok : r ≤ 5 ∨ 5 ≤ d
        · by_cases hr2 : 2 ≤ r
          · have hres := do_reset (idx' + (1 + r)) tail (scm + score9 (d :: List.replicate r 0)) 2
              (by have : tail.length = rest.length - r := List.length_drop; omega) hsp_t (fun _ => htp) hte (by omega) (C.prev2_of_rep hr2 hsp_Z)
            linarith
          · have hres := do_reset (idx' + (1 + r)) tail (scm + score9 (d :: List.replicate r 0)) 1
              (by have : tail.length = rest.length - r := List.length_drop; omega) hsp_t (fun _ => htp) hte (by omega)
              ⟨by omega, rfl, Or.inr (by omega)⟩
            linarith
        · have hr_eq : r = 6 := by omega
          have hd_le4 : d ≤ 4 := by omega
          rw [hr_eq] at hsp_Z hsp_t hsc_seg
          obtain ⟨d2, tail2, hteq⟩ := List.exists_cons_of_ne_nil hte
          have hd2_pos : 0 < d2 := by simpa [hteq] using htp
          by_cases hd2_4 : 4 ≤ d2
          · have hsp_d2 : C.M = C.M.take (idx' + 7) ++ d2 :: tail2 := by rw [hteq] at hsp_t; exact hsp_t
            obtain ⟨hspZ2, hhZ2⟩ := countZeros_split tail2
            set r2 := countZeros tail2
            set tail3 := tail2.drop r2
            have hsp_Z2 : C.M = C.M.take (idx' + 7) ++ d2 :: List.replicate r2 0 ++ tail3 :=
              hsp_d2.trans (by rw [hspZ2]; simp [List.append_assoc])
            have hr2_6 := C.zero_run_le6 (by omega) hsp_Z2
            have hsc_d2 := score9_d_rep d2 r2
            rw [hteq, show d2 :: tail2 = (d2 :: List.replicate r2 0) ++ tail3 by rw [hspZ2]; simp, score9_append]
            by_cases hte3 : tail3 = []
            · rw [hte3, score9_nil, hr_eq]; omega
            · have htp3 : 0 < tail3.head hte3 := by have := hhZ2 hte3; omega
              have hsp_t3 : C.M = C.M.take (idx' + 7 + (1 + r2)) ++ tail3 := by
                have h1 := C.take_step hsp_Z2 (Nat.le_of_lt (C.idx_lt hsp_d2 (by simp)))
                simpa [List.length_cons, List.length_replicate, show r2 + 1 = 1 + r2 by omega] using h1
              have ht3_lt : tail3.length < n := by
                have h1 : tail.length = rest.length - r := List.length_drop
                have h2 : tail3.length = tail2.length - r2 := List.length_drop
                have h3 : tail.length = tail2.length + 1 := by rw [hteq]; simp
                omega
              by_cases hr2_2 : 2 ≤ r2
              · have hres := do_reset (idx' + 7 + (1 + r2)) tail3
                  (scm + score9 (d :: List.replicate 6 0) + score9 (d2 :: List.replicate r2 0)) 2
                  ht3_lt hsp_t3 (fun _ => htp3) hte3 (by omega) (C.prev2_of_rep hr2_2 hsp_Z2)
                rw [hr_eq]; linarith
              · have hres := do_reset (idx' + 7 + (1 + r2)) tail3
                  (scm + score9 (d :: List.replicate 6 0) + score9 (d2 :: List.replicate r2 0)) 1
                  ht3_lt hsp_t3 (fun _ => htp3) hte3 (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
                rw [hr_eq]; linarith
          · exfalso; exact C.kill_d_06_d2 (d := d) (d2 := d2) (by omega) hd_le4 (by omega) (by rw [hteq] at hsp_Z; exact hsp_Z)
    have finish_1_unit : ∀ (idx' d2 : ℕ) (rest2 : List ℕ) (scm : ℤ),
        2 ≤ d2 → C.M = C.M.take idx' ++ 1 :: d2 :: rest2 → rest2.length + 1 < n → -34 ≤ scm →
        (8 ≤ scm ∨ 3 ≤ d2) →
        -180 ≤ score9 C.R + scm + score9 (1 :: d2 :: rest2) := by
      intro idx' d2 rest2 scm hd2 hsp' hlt hscm hok
      have hidx'M := Nat.le_of_lt (C.idx_lt hsp' (by simp))
      obtain ⟨hspZ, hhZ⟩ := countZeros_split rest2
      set r := countZeros rest2
      set tail := rest2.drop r
      have hsp_Z : C.M = C.M.take idx' ++ 1 :: d2 :: List.replicate r 0 ++ tail :=
        hsp'.trans (by rw [hspZ]; simp [List.append_assoc])
      have hr6 : r ≤ 6 := by
        have h1 := C.take_step (idx := idx') (seg := [1]) (tail := d2 :: List.replicate r 0 ++ tail)
          (by simpa [List.append_assoc] using hsp_Z) hidx'M
        exact C.zero_run_le6 (y := d2) (by omega) (by simpa [List.append_assoc] using h1)
      have hsc_seg := score9_1_d2_rep d2 r
      rw [show 1 :: d2 :: rest2 = (1 :: d2 :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
      by_cases hte : tail = []
      · rw [hte, score9_nil]; omega
      · have htp : 0 < tail.head hte := by have := hhZ hte; omega
        have hsp_t : C.M = C.M.take (idx' + (2 + r)) ++ tail := by
          simpa [List.length_cons, List.length_replicate, show r + 1 + 1 = 2 + r by omega] using C.take_step hsp_Z hidx'M
        have ht_lt : tail.length < n := by have : tail.length = rest2.length - r := List.length_drop; omega
        by_cases hbad : d2 = 2 ∧ r = 6 ∧ scm < 8
        · rcases hbad with ⟨hd2_2, hr_6, _⟩
          rw [hd2_2, hr_6] at hsp_Z hsc_seg; rw [hr_6] at hsp_t
          obtain ⟨d3, tail3, hteq⟩ := List.exists_cons_of_ne_nil hte
          have hd3_pos : 0 < d3 := by simpa [hteq] using htp
          by_cases hd3_4 : 4 ≤ d3
          · have hres := finish_ge3 (idx' + 8) d3 tail3 (scm + score9 (1 :: 2 :: List.replicate 6 0))
              (by omega) (by rw [hteq] at hsp_t; exact hsp_t)
              (by have hlen_d := congrArg List.length hteq; simp at hlen_d; omega) (by omega)
            rw [hteq, hd2_2, hr_6]; linarith
          · exfalso
            have h1 := C.take_step (idx := idx') (seg := [1]) (tail := 2 :: List.replicate 6 0 ++ d3 :: tail3)
              (by rw [hteq] at hsp_Z; simpa [List.append_assoc] using hsp_Z) hidx'M
            exact C.kill_d_06_d2 (by omega) (by omega) (by omega) (by simpa [List.append_assoc] using h1)
        · by_cases hr2 : 2 ≤ r
          · have hres := do_reset (idx' + (2 + r)) tail (scm + score9 (1 :: d2 :: List.replicate r 0)) 2
              ht_lt hsp_t (fun _ => htp) hte (by omega) (C.prev2_of_rep2 hr2 hsp_Z)
            linarith
          · have hres := do_reset (idx' + (2 + r)) tail (scm + score9 (1 :: d2 :: List.replicate r 0)) 1
              ht_lt hsp_t (fun _ => htp) hte (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
            linarith
    have finish_after0_ge3 : ∀ (m d' : ℕ) (r' : List ℕ),
        m ≤ 15 → 3 ≤ d' →
        C.M = C.M.take idx ++ tokenDefs m 0 ++ d' :: r' →
        (tokenDefs m 0).length + (d' :: r').length = n →
        -52 ≤ sc + score9 (tokenDefs m 0) →
        -180 ≤ score9 C.R + sc + (score9 (tokenDefs m 0) + score9 (d' :: r')) := by
      intro m d' r' hm15 hd'3 hspm hlenm hscm
      have hml : (tokenDefs m 0).length = 6 * m := tokenDefs_zero_len m
      have hsp_d' := C.take_step hspm hidxM
      rw [hml] at hsp_d'
      obtain ⟨hspZ, hhZ⟩ := countZeros_split r'
      set r := countZeros r'
      set tail := r'.drop r
      have hsp_Z : C.M = C.M.take (idx + 6 * m) ++ d' :: List.replicate r 0 ++ tail :=
        hsp_d'.trans (by rw [hspZ]; simp [List.append_assoc])
      have hr6 := C.zero_run_le6 (by omega) hsp_Z
      have hsc_seg := score9_d_rep d' r
      rw [show d' :: r' = (d' :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
      by_cases hte : tail = []
      · rw [hte, score9_nil]; omega
      · have htp : 0 < tail.head hte := by have := hhZ hte; omega
        have hsp_t : C.M = C.M.take (idx + 6 * m + (1 + r)) ++ tail := by
          have h1 := C.take_step hsp_Z (Nat.le_of_lt (C.idx_lt hsp_d' (by simp)))
          simpa [List.length_cons, List.length_replicate, show r + 1 = 1 + r by omega] using h1
        have ht_lt : tail.length < n := by have : tail.length = r'.length - r := List.length_drop; simp [hml] at hlenm; omega
        by_cases h35 : d' = 3 ∧ r = 5
        · rcases h35 with ⟨hd3, hr5⟩
          rw [hd3, hr5] at hsp_Z hsc_seg; rw [hr5] at hsp_t
          by_cases hm14 : 14 ≤ m
          · exfalso; exact C.kill_14_3_05 (idx := idx) (tail := tail) hm14 (hspm.trans (by
              rw [hspZ, hr5, hd3]; simp only [← List.cons_append, ← List.append_assoc]))
          · have hsc_pos : 0 ≤ sc + score9 (tokenDefs m 0) + score9 (3 :: List.replicate 5 0) := by
              rw [score9_tokenDefs_zero] at hscm ⊢
              by_cases hm8 : m ≤ 8
              · omega
              · have := C.hStepQ3_le8 (idx := idx) (m := m) (tail := tail) hu hnu hinv hused hhead_2 (by omega) (by omega)
                  (hspm.trans (by rw [hspZ, hr5, hd3]; simp only [← List.cons_append, ← List.append_assoc]))
                omega
            have hres := do_reset (idx + 6 * m + 6) tail
              (sc + score9 (tokenDefs m 0) + score9 (3 :: List.replicate 5 0)) 2
              ht_lt hsp_t (fun _ => htp) hte hsc_pos (C.prev2_of_rep (by omega) hsp_Z)
            rw [hd3, hr5]; linarith
        · by_cases h36 : d' = 3 ∧ r = 6
          · rcases h36 with ⟨hd3, hr6_eq⟩
            rw [hd3, hr6_eq] at hsp_Z hsc_seg; rw [hr6_eq] at hsp_t
            obtain ⟨d2, tail2, hteq⟩ := List.exists_cons_of_ne_nil hte
            have hd2_pos : 0 < d2 := by simpa [hteq] using htp
            by_cases hd2_4 : 4 ≤ d2
            · have hres := finish_ge3 (idx + 6 * m + 7) d2 tail2
                (sc + score9 (tokenDefs m 0) + score9 (3 :: List.replicate 6 0))
                (by omega) (by rw [hteq] at hsp_t; exact hsp_t)
                (by have hlen_d := congrArg List.length hteq; simp at hlen_d; omega)
                (by omega)
              rw [hteq, hd3, hr6_eq]; linarith
            · exfalso
              exact C.kill_d_06_d2 (d := 3) (d2 := d2) (by omega) (by omega) (by omega)
                (by rw [hteq] at hsp_Z; exact hsp_Z)
          · by_cases hr2 : 2 ≤ r
            · have hres := do_reset (idx + 6 * m + (1 + r)) tail
                (sc + score9 (tokenDefs m 0) + score9 (d' :: List.replicate r 0)) 2
                ht_lt hsp_t (fun _ => htp) hte (by omega) (C.prev2_of_rep hr2 hsp_Z)
              linarith
            · by_cases hr1 : r = 1
              · have hres := do_reset (idx + 6 * m + (1 + r)) tail
                  (sc + score9 (tokenDefs m 0) + score9 (d' :: List.replicate r 0)) 1
                  ht_lt hsp_t (fun _ => htp) hte (by omega) ⟨by omega, rfl, Or.inl (C.prev1_of_rep (by omega) hsp_Z)⟩
                linarith
              · have hr0 : r = 0 := by omega
                have hres := do_reset (idx + 6 * m + (1 + r)) tail
                  (sc + score9 (tokenDefs m 0) + score9 (d' :: List.replicate r 0)) 1
                  ht_lt hsp_t (fun _ => htp) hte (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
                linarith
    obtain ⟨d, rest, hrem_eq⟩ := List.exists_cons_of_ne_nil hne
    have hd_pos : 0 < d := by simpa [hrem_eq] using hpos hne
    subst hrem_eq
    by_cases hd3 : 3 ≤ d
    · exact finish_ge3 idx d rest sc hd3 hsp (by simp at hlen; omega) hsc_neg34
    · by_cases hd1 : d = 1
      · subst hd1
        have hpm_le : pm ≤ 4 := by
          match pm, hmode with
          | 0, _ => omega
          | 1, _ => omega
          | 2, _ => omega
          | 3, _ => omega
          | 4, _ => omega
          | _ + 5, hm => exact False.elim hm
        rcases (by omega : pm = 0 ∨ pm = 1 ∨ pm = 2 ∨ pm = 3 ∨ pm = 4) with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨hR18, hsc0, hidx1⟩ := hmode
          have hRlen1 : C.R.length = 1 := by
            have hs := ChainC.sum_eq_zero_of_zeros C.R C.hzR
            unfold score9 at hR18; rw [hs] at hR18; omega
          have h0R : ∃ hi : idx - 1 < C.L.length, (C.L[idx - 1]'hi).length = 8 := by
            have hi0 : 0 < C.L.length := by rw [← C.len_eq, C.hM_def]; simp; omega
            refine ⟨by omega, ?_⟩
            have h1 := C.get_def hi0
            have hle := C.hL.size_le _ (List.getElem_mem hi0)
            have hv : C.M[0]'(by rw [C.len_eq]; exact hi0) = 0 := by
              have heq : C.M[0]'(by rw [C.len_eq]; exact hi0) =
                  (C.R ++ C.W ++ C.R')[0]'(by rw [← C.hM_def, C.len_eq]; exact hi0) := by
                simp only [C.hM_def]
              rw [heq, List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
              exact C.hzR _ (List.getElem_mem _)
            rw [hv] at h1; simpa [hidx1] using (by omega : (C.L[0]'hi0).length = 8)
          cases rest with
          | nil => exact False.elim (C.not_singleton_pos hsp (by omega))
          | cons d2 rest2 =>
            have hd2 := C.unit_ge2 hsp (by omega) h0R
            obtain ⟨hspZ, hhZ⟩ := countZeros_split rest2
            set r := countZeros rest2
            set tail := rest2.drop r
            have hsp_Z : C.M = C.M.take idx ++ 1 :: d2 :: List.replicate r 0 ++ tail :=
              hsp.trans (by rw [hspZ]; simp [List.append_assoc])
            have hr6 : r ≤ 6 := by
              have h1 := C.take_step (idx := idx) (seg := [1]) (tail := d2 :: List.replicate r 0 ++ tail)
                (by simpa [List.append_assoc] using hsp_Z) hidxM
              exact C.zero_run_le6 (y := d2) (by omega) (by simpa [List.append_assoc] using h1)
            have hsc_seg := score9_1_d2_rep d2 r
            rw [show 1 :: d2 :: rest2 = (1 :: d2 :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
            by_cases hte : tail = []
            · rw [hte, score9_nil]; omega
            · have htp : 0 < tail.head hte := by have := hhZ hte; omega
              have hsp_t : C.M = C.M.take (idx + (2 + r)) ++ tail := by
                simpa [List.length_cons, List.length_replicate, show r + 1 + 1 = 2 + r by omega] using C.take_step hsp_Z hidxM
              have ht_lt : tail.length < n := by have : tail.length = rest2.length - r := List.length_drop; simp at hlen; omega
              by_cases hok : r ≤ 5 ∨ 3 ≤ d2
              · by_cases hr2 : 2 ≤ r
                · have hres := do_reset (idx + (2 + r)) tail (score9 (1 :: d2 :: List.replicate r 0)) 2
                    ht_lt hsp_t (fun _ => htp) hte (by omega) (C.prev2_of_rep2 hr2 hsp_Z)
                  linarith
                · have hres := do_reset (idx + (2 + r)) tail (score9 (1 :: d2 :: List.replicate r 0)) 1
                    ht_lt hsp_t (fun _ => htp) hte (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
                  linarith
              · have hd2_2 : d2 = 2 := by omega
                have hr_6 : r = 6 := by omega
                rw [hd2_2, hr_6] at hsp_Z hsc_seg; rw [hr_6] at hsp_t
                obtain ⟨d3, tail3, hteq⟩ := List.exists_cons_of_ne_nil hte
                have hd3_pos : 0 < d3 := by simpa [hteq] using htp
                by_cases hd3_4 : 4 ≤ d3
                · have hres := finish_ge3 (idx + 8) d3 tail3 (sc + score9 (1 :: 2 :: List.replicate 6 0))
                    (by omega) (by rw [hteq] at hsp_t; exact hsp_t)
                    (by have hlen_d := congrArg List.length hteq; simp at hlen_d; omega) (by omega)
                  rw [hteq, hd2_2, hr_6]; linarith
                · exfalso
                  have h1 := C.take_step (idx := idx) (seg := [1]) (tail := 2 :: List.replicate 6 0 ++ d3 :: tail3)
                    (by rw [hteq] at hsp_Z; simpa [List.append_assoc] using hsp_Z) hidxM
                  exact C.kill_d_06_d2 (d := 2) (d2 := d3) (by omega) (by omega) (by omega) (by simpa [List.append_assoc] using h1)
        · obtain ⟨hsc8, _, h1c⟩ := hmode
          rcases h1c with ⟨h1i, hm1⟩ | hsc81
          · cases rest with
            | nil => exact False.elim (C.not_singleton_pos hsp (by omega))
            | cons d2 rest2 =>
              exact finish_1_unit idx d2 rest2 sc (C.unit_ge2 hsp h1i hm1) hsp (by simp at hlen; omega) (by omega) (Or.inl hsc8)
          · obtain ⟨hspZ, hhZ⟩ := countZeros_split rest
            set r := countZeros rest
            set tail := rest.drop r
            have hsp_Z : C.M = C.M.take idx ++ 1 :: List.replicate r 0 ++ tail :=
              hsp.trans (by rw [hspZ]; simp [List.append_assoc])
            have hr6 := C.zero_run_le6 (by omega) hsp_Z
            have hsc_seg := score9_d_rep 1 r
            rw [show 1 :: rest = (1 :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
            by_cases hte : tail = []
            · rw [hte, score9_nil]; omega
            · have htp : 0 < tail.head hte := by have := hhZ hte; omega
              have hsp_t : C.M = C.M.take (idx + (1 + r)) ++ tail := by
                simpa [List.length_cons, List.length_replicate, show r + 1 = 1 + r by omega] using C.take_step hsp_Z hidxM
              have ht_lt : tail.length < n := by have : tail.length = rest.length - r := List.length_drop; simp at hlen; omega
              by_cases hr2 : 2 ≤ r
              · have hres := do_reset (idx + (1 + r)) tail (sc + score9 (1 :: List.replicate r 0)) 2
                  ht_lt hsp_t (fun _ => htp) hte (by omega) (C.prev2_of_rep hr2 hsp_Z)
                linarith
              · have hres := do_reset (idx + (1 + r)) tail (sc + score9 (1 :: List.replicate r 0)) 1
                  ht_lt hsp_t (fun _ => htp) hte (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
                linarith
        · cases rest with
          | nil => exact False.elim (C.not_singleton_pos hsp (by omega))
          | cons d2 rest2 =>
            obtain ⟨h2i, hhi2, hhi1, hm2, hm1⟩ := hmode
            have hd2 := C.unit_ge2 hsp (by omega) ⟨hhi1, hm1⟩
            have hd2_ge3 : 3 ≤ d2 := by
              by_contra hlt3
              have hd2_2 : d2 = 2 := by omega
              subst hd2_2; exact C.kill_0_0_1_2 hsp ⟨h2i, hhi2, hhi1, hm2, hm1⟩
            exact finish_1_unit idx d2 rest2 sc hd2 hsp (by simp at hlen; omega) hsc_neg34 (Or.inr hd2_ge3)
        · exact False.elim (hmode.2.2 rest rfl)
        · obtain ⟨hsc61, _, h1i, hhi1, hm7⟩ := hmode
          cases rest with
          | nil => exact False.elim (C.not_singleton_pos hsp (by omega))
          | cons d2 rest2 =>
            by_cases hd2_0 : d2 = 0
            · subst hd2_0; exfalso
              obtain ⟨_, h0'⟩ := C.len_eq_at hsp 0 (by simp) 1 rfl
              obtain ⟨hi1', h1'⟩ := C.len_eq_at hsp 1 (by simp) 0 rfl
              exact no_1_1_0 C.hL (i := idx - 1) (by omega) hm7
                (by simpa [show idx - 1 + 1 = idx by omega] using h0')
                (by simpa [show idx - 1 + 2 = idx + 1 by omega] using h1')
            · have hsp_r : C.M = C.M.take (idx + 1) ++ d2 :: rest2 := by
                simpa using C.take_step (idx := idx) (seg := [1]) (tail := d2 :: rest2) (by simpa using hsp) hidxM
              have hsc_1 : score9 (1 :: d2 :: rest2) = 35 + score9 (d2 :: rest2) := by
                change score9 ([1] ++ d2 :: rest2) = _; rw [score9_append]; simp [score9]
              rw [hsc_1]
              by_cases hd2_1 : d2 = 1
              · obtain ⟨hi0, h0'⟩ := C.len_eq_at hsp 0 (by simp) 1 rfl
                have hres := do_reset (idx + 1) (d2 :: rest2) (sc + 35) 4
                  (by simp at hlen ⊢; omega) hsp_r (fun _ => by simp; omega) (by simp) (by omega)
                  ⟨by omega, rfl, by omega, by omega, by simpa using h0'⟩
                linarith
              · have hres := do_reset (idx + 1) (d2 :: rest2) (sc + 35) 3
                  (by simp at hlen ⊢; omega) hsp_r (fun _ => by simp; omega) (by simp) (by omega)
                  ⟨by omega, rfl, fun rr hrr => by simp at hrr; omega⟩
                linarith
      · have hd2 : d = 2 := by omega
        subst hd2
        obtain ⟨after0, hafter0, hnot0⟩ := countZeroCells_split (2 :: rest)
        set t := countZeroCells (2 :: rest)
        have hsp_a0 : C.M = C.M.take idx ++ tokenDefs t 0 ++ after0 :=
          hsp.trans (by rw [hafter0]; simp [List.append_assoc])
        have ht_le15 : t ≤ 15 := by
          by_contra hgt15
          have h15_eq : tokenDefs t 0 = tokenDefs 15 0 ++ tokenDefs (t - 15) 0 := by
            rw [← tokenDefs_add, show 15 + (t - 15) = t by omega]
          have hhead2 : ∃ rf, tokenDefs (t - 15) 0 ++ after0 = 2 :: rf := by
            cases hm : t - 15 with
            | zero => omega
            | succ k => cases k <;> exact ⟨_, rfl⟩
          obtain ⟨rf, hrf⟩ := hhead2
          exact C.kill_15_2 (hsp_a0.trans (by
            rw [h15_eq]
            rw [show C.M.take idx ++ (tokenDefs 15 0 ++ tokenDefs (t - 15) 0) ++ after0 =
                C.M.take idx ++ tokenDefs 15 0 ++ (tokenDefs (t - 15) 0 ++ after0) by simp [List.append_assoc], hrf]))
        have hnot_15_2 : ∀ rf, t = 15 → after0 = 2 :: rf → False := by
          intro rf ht15 hrf
          rw [ht15, hrf] at hsp_a0; exact C.kill_15_2 hsp_a0
        rw [hafter0, score9_append]
        have htl_a0 : (tokenDefs t 0).length + after0.length = n := by
          have := congrArg List.length hafter0; rw [List.length_append] at this; omega
        have ht_len : (tokenDefs t 0).length = 6 * t := tokenDefs_zero_len t
        cases ha : after0 with
        | nil => rw [score9_nil, score9_tokenDefs_zero]; omega
        | cons d' r' =>
          rw [ha] at hsp_a0 htl_a0
          by_cases hd'0 : d' = 0
          · subst hd'0
            have ht1 : 1 ≤ t := by
              by_contra ht0; have : t = 0 := by omega
              rw [this, ha] at hafter0; simp [tokenDefs] at hafter0
            obtain ⟨hspZ, hhZ⟩ := countZeros_split r'
            set r2 := countZeros r'
            set tail' := r'.drop r2
            have hr2_0 : r2 = 0 := by
              have hsplit_t : tokenDefs t 0 = tokenDefs (t - 1) 0 ++ (2 :: List.replicate 5 0) := by
                rw [show t = (t - 1) + 1 by omega, tokenDefs_add]; simp [tokenDefs]
              have htk := C.take_step (idx := idx) (seg := tokenDefs (t - 1) 0)
                (tail := 2 :: List.replicate 5 0 ++ 0 :: r')
                (hsp_a0.trans (by rw [hsplit_t]; simp [List.append_assoc])) hidxM
              rw [tokenDefs_zero_len] at htk
              have hrep : List.replicate 5 0 ++ (0 :: List.replicate r2 0) = List.replicate (6 + r2) 0 := by
                rw [show 6 + r2 = 5 + (r2 + 1) by omega, List.replicate_add]; congr 1
              have hsp_Z6 : C.M = C.M.take (idx + 6 * (t - 1)) ++ 2 :: List.replicate (6 + r2) 0 ++ tail' :=
                htk.trans (by rw [hspZ, ← hrep]; simp [List.append_assoc])
              have := C.zero_run_le6 (by omega) hsp_Z6; omega
            have hr'_eq : r' = tail' := by rw [hspZ, hr2_0]; simp
            have hsc_t0 := C.hStep_du_ge hu hnu hinv hused hhead_2 ht1 ht_le15 hsp_a0
            have hsc_t_ge : -52 ≤ sc + score9 (tokenDefs t 0) := by rw [score9_tokenDefs_zero]; omega
            rw [show 0 :: r' = [0] ++ tail' by rw [hr'_eq]; rfl, score9_append, score9_singleton]
            by_cases hte : tail' = []
            · rw [hte, score9_nil]; rw [score9_tokenDefs_zero]; omega
            · obtain ⟨d2, tail2, hteq⟩ := List.exists_cons_of_ne_nil hte
              have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero (by have := hhZ hte; simpa [hteq] using this)
              by_cases hd2_4 : 4 ≤ d2
              · have hsp_d2 : C.M = C.M.take (idx + 6 * t + 1) ++ d2 :: tail2 := by
                  have h1 := C.take_step (idx := idx) (seg := tokenDefs t 0 ++ [0]) (tail := tail')
                    (hsp_a0.trans (by rw [hr'_eq]; simp [List.append_assoc])) hidxM
                  rw [hteq] at h1; simpa [ht_len, Nat.add_assoc] using h1
                obtain ⟨hspZ3, hhZ3⟩ := countZeros_split tail2
                set r3 := countZeros tail2
                set tail3 := tail2.drop r3
                have hsp_Z3 : C.M = C.M.take (idx + 6 * t + 1) ++ d2 :: List.replicate r3 0 ++ tail3 :=
                  hsp_d2.trans (by rw [hspZ3]; simp [List.append_assoc])
                have hr3_6 := C.zero_run_le6 (by omega) hsp_Z3
                have hsc_d2 := score9_d_rep d2 r3
                rw [hteq, show d2 :: tail2 = (d2 :: List.replicate r3 0) ++ tail3 by rw [hspZ3]; simp, score9_append]
                by_cases hte3 : tail3 = []
                · rw [hte3, score9_nil]; rw [score9_tokenDefs_zero]; omega
                · have htp3 : 0 < tail3.head hte3 := by have := hhZ3 hte3; omega
                  have hsp_t3 : C.M = C.M.take (idx + 6 * t + 1 + (1 + r3)) ++ tail3 := by
                    have h1 := C.take_step hsp_Z3 (Nat.le_of_lt (C.idx_lt hsp_d2 (by simp)))
                    simpa [List.length_cons, List.length_replicate, show r3 + 1 = 1 + r3 by omega] using h1
                  have ht3_lt : tail3.length < n := by
                    have : tail3.length = tail2.length - r3 := List.length_drop
                    have hlt_a : tail'.length = tail2.length + 1 := by rw [hteq]; simp
                    rw [hr'_eq] at htl_a0; simp [ht_len] at htl_a0; omega
                  by_cases hr3_2 : 2 ≤ r3
                  · have hres := do_reset (idx + 6 * t + 1 + (1 + r3)) tail3
                      (sc + score9 (tokenDefs t 0) + (53 * (0 : ℤ) - 18) + score9 (d2 :: List.replicate r3 0)) 2
                      ht3_lt hsp_t3 (fun _ => htp3) hte3 (by omega) (C.prev2_of_rep hr3_2 hsp_Z3)
                    linarith
                  · have hres := do_reset (idx + 6 * t + 1 + (1 + r3)) tail3
                      (sc + score9 (tokenDefs t 0) + (53 * (0 : ℤ) - 18) + score9 (d2 :: List.replicate r3 0)) 1
                      ht3_lt hsp_t3 (fun _ => htp3) hte3 (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
                    linarith
              · exfalso
                have hsplit_t : tokenDefs t 0 = tokenDefs (t - 1) 0 ++ (2 :: List.replicate 5 0) := by
                  rw [show t = (t - 1) + 1 by omega, tokenDefs_add]; simp [tokenDefs]
                have htk := C.take_step (idx := idx) (seg := tokenDefs (t - 1) 0)
                  (tail := 2 :: List.replicate 5 0 ++ 0 :: d2 :: tail2)
                  (hsp_a0.trans (by rw [hsplit_t, hr'_eq, hteq]; simp [List.append_assoc])) hidxM
                rw [tokenDefs_zero_len] at htk
                have hrep : List.replicate 5 0 ++ [0] = List.replicate 6 0 := by
                  rw [show (6 : ℕ) = 5 + 1 by rfl, List.replicate_add]; rfl
                exact C.kill_d_06_d2 (idx := idx + 6 * (t - 1)) (d := 2) (d2 := d2) (tail := tail2) (by omega) (by omega) (by omega)
                  (htk.trans (by
                    rw [show (0 :: d2 :: tail2) = [0] ++ (d2 :: tail2) from rfl,
                        show 2 :: List.replicate 5 0 ++ ([0] ++ d2 :: tail2) =
                            2 :: (List.replicate 5 0 ++ [0]) ++ d2 :: tail2 by simp,
                        hrep]
                    simp only [← List.append_assoc]))
          · by_cases hd'1 : d' = 1
            · subst hd'1
              have ht1 : 1 ≤ t := by
                by_contra ht0; have : t = 0 := by omega
                rw [this, ha] at hafter0; simp [tokenDefs] at hafter0
              have hsp_1 : C.M = C.M.take (idx + 6 * t) ++ 1 :: r' := by
                have h1 := C.take_step hsp_a0 hidxM; rwa [ht_len] at h1
              cases r' with
              | nil => exact False.elim (C.not_singleton_pos hsp_1 (by omega))
              | cons d2 r2 =>
                have hprev2 := C.prev2_of_tok0 ht1 hsp_a0
                have hd2_ge2 := C.unit_ge2 hsp_1 (by omega) ⟨hprev2.2.2.choose, hprev2.2.2.choose_spec.2⟩
                have hd2_ge3 : 3 ≤ d2 := by
                  by_contra hlt3; have hd2_2 : d2 = 2 := by omega
                  subst hd2_2; exact C.kill_0_0_1_2 hsp_1 hprev2
                have hsc_t0 := C.hStep_du_ge hu hnu hinv hused hhead_2 ht1 ht_le15 hsp_a0
                have hsc_t_ge : -52 ≤ sc + score9 (tokenDefs t 0) := by rw [score9_tokenDefs_zero]; omega
                obtain ⟨hspZ, hhZ⟩ := countZeros_split r2
                set r := countZeros r2
                set tail := r2.drop r
                have hsp_Z : C.M = C.M.take (idx + 6 * t) ++ 1 :: d2 :: List.replicate r 0 ++ tail :=
                  hsp_1.trans (by rw [hspZ]; simp [List.append_assoc])
                have hr6 : r ≤ 6 := by
                  have h1 := C.take_step (idx := idx + 6 * t) (seg := [1]) (tail := d2 :: List.replicate r 0 ++ tail)
                    (by simpa [List.append_assoc] using hsp_Z) (Nat.le_of_lt (C.idx_lt hsp_1 (by simp)))
                  exact C.zero_run_le6 (y := d2) (by omega) (by simpa [List.append_assoc] using h1)
                have hsc_seg := score9_1_d2_rep d2 r
                rw [show 1 :: d2 :: r2 = (1 :: d2 :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
                by_cases hte : tail = []
                · rw [hte, score9_nil]; rw [score9_tokenDefs_zero]; omega
                · have htp : 0 < tail.head hte := by have := hhZ hte; omega
                  have hsp_t : C.M = C.M.take (idx + 6 * t + (2 + r)) ++ tail := by
                    have h1 := C.take_step hsp_Z (Nat.le_of_lt (C.idx_lt hsp_1 (by simp)))
                    simpa [List.length_cons, List.length_replicate, show r + 1 + 1 = 2 + r by omega] using h1
                  have ht_lt : tail.length < n := by
                    have : tail.length = r2.length - r := List.length_drop; simp [ht_len] at htl_a0; omega
                  by_cases hr2 : 2 ≤ r
                  · have hres := do_reset (idx + 6 * t + (2 + r)) tail
                      (sc + score9 (tokenDefs t 0) + score9 (1 :: d2 :: List.replicate r 0)) 2
                      ht_lt hsp_t (fun _ => htp) hte (by omega) (C.prev2_of_rep2 hr2 hsp_Z)
                    linarith
                  · have hres := do_reset (idx + 6 * t + (2 + r)) tail
                      (sc + score9 (tokenDefs t 0) + score9 (1 :: d2 :: List.replicate r 0)) 1
                      ht_lt hsp_t (fun _ => htp) hte (by omega) ⟨by omega, rfl, Or.inr (by omega)⟩
                    linarith
            · by_cases hd'3 : 3 ≤ d'
              · have ht1 : 1 ≤ t := by
                  by_contra ht0; have : t = 0 := by omega
                  rw [this, ha] at hafter0; simp [tokenDefs] at hafter0; omega
                have hsc_t0 := C.hStep_du_ge hu hnu hinv hused hhead_2 ht1 ht_le15 hsp_a0
                have hsc_t_ge : -52 ≤ sc + score9 (tokenDefs t 0) := by rw [score9_tokenDefs_zero]; omega
                exact finish_after0_ge3 t d' r' ht_le15 hd'3 hsp_a0 htl_a0 hsc_t_ge
              · have hd'2 : d' = 2 := by omega
                subst hd'2
                have ht14 : t ≤ 14 := by
                  by_contra hgt14; have : t = 15 := by omega
                  exact hnot_15_2 r' this ha
                obtain ⟨hspZ, hhZ⟩ := countZeros_split r'
                set r := countZeros r'
                set tail := r'.drop r
                have hr4 : r ≤ 4 := by
                  by_contra hgt4
                  have hr5 : 5 ≤ r := by omega
                  have hrep : List.replicate r 0 = 0 :: 0 :: 0 :: 0 :: 0 :: List.replicate (r - 5) 0 := by
                    rw [show r = 5 + (r - 5) by omega, List.replicate_add]; simp [List.replicate_succ]
                  exact hnot0 ⟨List.replicate (r - 5) 0 ++ tail, by rw [ha, hspZ, hrep]; simp⟩
                have hjoin : tokenDefs t 0 ++ (2 :: List.replicate r 0) = tokenDefs (t + 1) (5 - r) :=
                  tokenDefs_append_2_rep t r (by omega)
                have hsp_tk : C.M = C.M.take idx ++ tokenDefs (t + 1) (5 - r) ++ tail :=
                  hsp_a0.trans (by rw [← hjoin, hspZ]; simp [List.append_assoc])
                have htl_tk : (tokenDefs (t + 1) (5 - r)).length + tail.length = n := by
                  have h1 := tokenDefs_length (t + 1) (5 - r) (by omega) (by omega)
                  have h2 := congrArg List.length hspZ
                  rw [List.length_append, List.length_replicate] at h2
                  simp [ht_len] at htl_a0; omega
                have hsc_eq : score9 (tokenDefs t 0) + score9 (2 :: r') =
                    score9 (tokenDefs (t + 1) (5 - r)) + score9 tail := by
                  rw [← hjoin, score9_append,
                      show 2 :: r' = (2 :: List.replicate r 0) ++ tail by rw [hspZ]; simp, score9_append]
                  ring
                rw [hsc_eq]
                by_cases hte : tail = []
                · rw [hte, score9_nil, score9_tokenDefs (t + 1) (5 - r) (by omega) (by omega)]; omega
                · have htp : 0 < tail.head hte := by have := hhZ hte; omega
                  have htk_len := tokenDefs_length (t + 1) (5 - r) (by omega) (by omega)
                  have hsp_e := C.take_step hsp_tk hidxM
                  have ht_lt : tail.length < n := by omega
                  by_cases hr34 : 3 ≤ r
                  · let endC := 5 - r
                    have hprev2 := C.prev2_of_tok (by omega : endC ≤ 3) hsp_tk
                    obtain ⟨d1, r1, hteq⟩ := List.exists_cons_of_ne_nil hte
                    have hd1_pos : 0 < d1 := by simpa [hteq] using htp
                    have hsc_tk : score9 (tokenDefs (t + 1) endC) = 2 * (9 * (endC : ℤ) - ((t : ℤ) + 1)) := by
                      simpa [Nat.cast_add] using score9_tokenDefs (t + 1) endC (by omega) (by omega)
                    have hsp_tk' : C.M = C.M.take idx ++ (tokenDefs (t + 1) endC ++ tail) := by
                      simpa [List.append_assoc] using hsp_tk
                    have hidx_end_le : idx + (tokenDefs (t + 1) endC).length ≤ C.L.length := by
                      have h1 := congrArg List.length hsp_tk'
                      rw [List.length_append, List.length_take, List.length_append] at h1
                      have := C.len_eq; have := C.idx_lt hsp_tk' (by simp [hte]); omega
                    have htk_len' : (tokenDefs (t + 1) endC).length = 6 * (t + 1) - endC :=
                      tokenDefs_length (t + 1) endC (by omega) (by omega)
                    obtain ⟨_, h0_len⟩ := C.len_eq_at hsp_tk' 0 (by simp; rw [htk_len']; omega) 2
                      (by rw [List.getElem_append_left (by rw [htk_len']; omega)]
                          exact tokenDefs_head_eq_two (by omega) (by omega))
                    have hdefs_tk : ∀ s (hs : s < (tokenDefs (t + 1) endC).length),
                        8 - (C.L[idx + s]'(by omega)).length = (tokenDefs (t + 1) endC)[s]'hs := by
                      intro s hs
                      obtain ⟨_, hs'⟩ := C.get_rem hsp_tk' s (by simp; omega)
                      rwa [List.getElem_append_left hs] at hs'
                    obtain ⟨hnnu_p, hrf, hall_r, _, hnext1⟩ := realize_token C.hL
                      (idx := idx) (ell := t + 1) (endC := endC)
                      (by omega) (by omega) hidx_end_le hnu (hhead_2 _ h0_len) hdefs_tk hused
                    let negB : Bool := decide (r = 3)
                    have hend_eq : endC = (if negB then 2 else 1) := by
                      by_cases hr3 : r = 3 <;> simp [negB, endC, hr3] <;> omega
                    have hrf' : RowsFree used (tokenRows nu (t + 1) (if negB then 2 else 1)).1 := by rwa [← hend_eq]
                    obtain ⟨hn1, hn2, hn3, hclt, used', husub, hinv'⟩ :=
                      A.hStep u nu used (t + 1) negB hu hnu hinv (by omega) (by omega) hrf'
                    have hstep_sc := (score9_step_ge A (u := u) (ell := t + 1) (isNeg := negB)
                      hu (by omega) (by omega) hn1 hn2 hn3).2
                    have hsc_after_ge : -34 ≤ sc + score9 (tokenDefs (t + 1) endC) := by
                      have : (0 : ℤ) ≤ (A.d (A.trans u (if negB then 14 + (t + 1) else t)) : ℤ) := by omega
                      rw [hend_eq]; linarith
                    by_cases hd1_3 : 3 ≤ d1
                    · have hres := finish_ge3 (idx + (tokenDefs (t + 1) endC).length) d1 r1
                        (sc + score9 (tokenDefs (t + 1) endC)) hd1_3 (by rw [hteq] at hsp_e; exact hsp_e)
                        (by simp [hteq] at ht_lt; omega) hsc_after_ge
                      rw [hteq]; linarith
                    · by_cases hd1_1 : d1 = 1
                      · subst hd1_1
                        cases r1 with
                        | nil => exact False.elim (C.not_singleton_pos (by rw [hteq] at hsp_e; exact hsp_e) (by omega))
                        | cons d2 r2 =>
                          have hd2_ge2 := C.unit_ge2 (by rw [hteq] at hsp_e; exact hsp_e) (by omega)
                            ⟨hprev2.2.2.choose, hprev2.2.2.choose_spec.2⟩
                          have hd2_ge3 : 3 ≤ d2 := by
                            by_contra hlt3; have hd2_2 : d2 = 2 := by omega
                            subst hd2_2; exact C.kill_0_0_1_2 (by rw [hteq] at hsp_e; exact hsp_e) hprev2
                          have hres := finish_1_unit (idx + (tokenDefs (t + 1) endC).length) d2 r2
                            (sc + score9 (tokenDefs (t + 1) endC)) hd2_ge2 (by rw [hteq] at hsp_e; exact hsp_e)
                            (by simp [hteq] at ht_lt; omega) hsc_after_ge (Or.inr hd2_ge3)
                          rw [hteq]; linarith
                      · have hsp_e' : C.M = C.M.take (idx + (tokenDefs (t + 1) (if negB then 2 else 1)).length) ++ tail := by rwa [← hend_eq]
                        have hprev2' : C.ModeOk (idx + (tokenDefs (t + 1) (if negB then 2 else 1)).length)
                            (A.trans u (if negB then 14 + (t + 1) else t))
                            (sc + score9 (tokenDefs (t + 1) (if negB then 2 else 1))) 2 tail := by
                          rw [← hend_eq]; exact hprev2
                        have hres := ih tail.length ht_lt (idx + (tokenDefs (t + 1) (if negB then 2 else 1)).length)
                          (A.trans u (if negB then 14 + (t + 1) else t))
                          (tokenRows nu (t + 1) (if negB then 2 else 1)).2 used'
                          (sc + score9 (tokenDefs (t + 1) (if negB then 2 else 1))) 2 bw tail rfl
                          hsp_e' (fun _ => htp) hte hclt (by rwa [← hend_eq]) hinv'
                          (fun r0 hr0 => by rw [hend_eq] at hall_r; exact hall_r r0 (husub r0 hr0))
                          (by rw [hend_eq] at hnext1; exact hnext1 (by cases negB <;> simp))
                          (by simp only [Nat.add_sub_cancel] at hstep_sc; linarith) hprev2'
                        change -180 ≤ score9 C.R + sc + (score9 (tokenDefs (t + 1) endC) + score9 tail)
                        rw [hend_eq]; linarith
                  · by_cases hr2 : r = 2
                    · rw [hr2] at hsp_tk htl_tk hsp_e htk_len ⊢
                      have hsc3 : score9 (tokenDefs (t + 1) 3) = 2 * (27 - ((t : ℤ) + 1)) := by
                        simpa [Nat.cast_add] using score9_tokenDefs (t + 1) 3 (by omega) (by omega)
                      have hsc_pos : 0 ≤ sc + score9 (tokenDefs (t + 1) 3) := by
                        by_cases ht10 : t + 1 ≤ 10
                        · omega
                        · have hsp_tk' : C.M = C.M.take idx ++ (tokenDefs (t + 1) 3 ++ tail) := by
                            simpa [List.append_assoc] using hsp_tk
                          have hidx_end_le : idx + (tokenDefs (t + 1) 3).length ≤ C.L.length := by
                            have h1 := congrArg List.length hsp_tk'
                            rw [List.length_append, List.length_take, List.length_append] at h1
                            have := C.len_eq; have := C.idx_lt hsp_tk' (by simp [hte]); omega
                          obtain ⟨_, h0_len⟩ := C.len_eq_at hsp_tk' 0 (by simp; rw [htk_len]; omega) 2
                            (by rw [List.getElem_append_left (by rw [htk_len]; omega)]
                                exact tokenDefs_head_eq_two (by omega) (by omega))
                          have hdefs_tk : ∀ s (hs : s < (tokenDefs (t + 1) 3).length),
                              8 - (C.L[idx + s]'(by omega)).length = (tokenDefs (t + 1) 3)[s]'hs := by
                            intro s hs
                            obtain ⟨_, hs'⟩ := C.get_rem hsp_tk' s (by simp; omega)
                            rwa [List.getElem_append_left hs] at hs'
                          obtain ⟨_, hrf, _, _, _⟩ := realize_token C.hL
                            (idx := idx) (ell := t + 1) (endC := 3)
                            (by omega) (by omega) hidx_end_le hnu (hhead_2 _ h0_len) hdefs_tk hused
                          obtain ⟨hn1, hn3⟩ := A.hStep3 u nu used (t + 1) hu hnu hinv (by omega) (by omega) hrf
                          have hle10 := ell_le_d_add_10_of_hStep3 A hu (by omega) (by omega) hn1 hn3
                          omega
                      have hres := do_reset (idx + (tokenDefs (t + 1) 3).length) tail
                        (sc + score9 (tokenDefs (t + 1) 3)) 2 ht_lt hsp_e (fun _ => htp) hte hsc_pos
                        (C.prev2_of_tok (by omega) hsp_tk)
                      linarith
                    · by_cases hr1 : r = 1
                      · rw [hr1] at hsp_tk htl_tk hsp_e htk_len ⊢
                        have hsc4 : score9 (tokenDefs (t + 1) 4) = 2 * (36 - ((t : ℤ) + 1)) := by
                          simpa [Nat.cast_add] using score9_tokenDefs (t + 1) 4 (by omega) (by omega)
                        have hsp_tk' : C.M = C.M.take idx ++ (tokenDefs (t + 1) 4 ++ tail) := by
                          simpa [List.append_assoc] using hsp_tk
                        obtain ⟨hi_end, he_end⟩ := C.len_eq_at hsp_tk' (6 * (t + 1) - 5) (by simp; rw [htk_len]; omega) 0
                          (by rw [List.getElem_append_left (by rw [htk_len]; omega)]
                              exact tokenDefs_getElem_of_endC (by omega) (by omega) (by omega))
                        have hres := do_reset (idx + (tokenDefs (t + 1) 4).length) tail
                          (sc + score9 (tokenDefs (t + 1) 4)) 1 ht_lt hsp_e (fun _ => htp) hte (by omega)
                          ⟨by omega, rfl, Or.inl ⟨by rw [htk_len]; omega, by rw [htk_len]; omega, by simpa [show idx + (tokenDefs (t + 1) 4).length - 1 = idx + (6 * (t + 1) - 5) by rw [htk_len]; omega] using he_end⟩⟩
                        linarith
                      · have hr0 : r = 0 := by omega
                        rw [hr0] at hsp_tk htl_tk hsp_e htk_len ⊢
                        have hsc5 : score9 (tokenDefs (t + 1) 5) = 2 * (45 - ((t : ℤ) + 1)) := by
                          simpa [Nat.cast_add] using score9_tokenDefs (t + 1) 5 (by omega) (by omega)
                        obtain ⟨dn, tn, hteq⟩ := List.exists_cons_of_ne_nil hte
                        have hdn_pos : 0 < dn := by simpa [hteq] using htp
                        by_cases hdn1 : dn = 1
                        · subst hdn1
                          obtain ⟨hspZ1, hhZ1⟩ := countZeros_split tn
                          set r1 := countZeros tn
                          set tail1 := tn.drop r1
                          have hsp_1Z : C.M = C.M.take (idx + (tokenDefs (t + 1) 5).length) ++ 1 :: List.replicate r1 0 ++ tail1 := by
                            rw [hteq] at hsp_e
                            exact hsp_e.trans (by rw [hspZ1]; simp [List.append_assoc])
                          have hr1_6 := C.zero_run_le6 (by omega) hsp_1Z
                          have hsc_1Z := score9_d_rep 1 r1
                          rw [hteq, show 1 :: tn = (1 :: List.replicate r1 0) ++ tail1 by rw [hspZ1]; simp, score9_append]
                          by_cases hte1 : tail1 = []
                          · rw [hte1, score9_nil, hsc5, hsc_1Z]; omega
                          · have htp1 : 0 < tail1.head hte1 := by have := hhZ1 hte1; omega
                            have hsp_t1 : C.M = C.M.take (idx + (tokenDefs (t + 1) 5).length + (1 + r1)) ++ tail1 := by
                              have h1 := C.take_step hsp_1Z (Nat.le_of_lt (C.idx_lt hsp_e hte))
                              simpa [List.length_cons, List.length_replicate, show r1 + 1 = 1 + r1 by omega] using h1
                            have ht1_lt : tail1.length < n := by
                              have : tail1.length = tn.length - r1 := List.length_drop
                              have hlen_d := congrArg List.length hteq; simp at hlen_d; omega
                            by_cases hr1_2 : 2 ≤ r1
                            · by_cases hkill : 1 ≤ t ∨ pm = 2
                              · exfalso
                                have hprev2 : 2 ≤ idx + 6 * t ∧
                                    ∃ h2 : idx + 6 * t - 2 < C.L.length, ∃ h1 : idx + 6 * t - 1 < C.L.length,
                                      (C.L[idx + 6 * t - 2]'h2).length = 8 ∧ (C.L[idx + 6 * t - 1]'h1).length = 8 := by
                                  by_cases ht1 : 1 ≤ t
                                  · exact C.prev2_of_tok0 ht1 hsp_a0
                                  · have hpm2 : pm = 2 := hkill.resolve_left ht1
                                    have ht0 : t = 0 := by omega
                                    rw [hpm2] at hmode
                                    rw [ht0]
                                    simpa [ModeOk] using hmode
                                have hsp_21 : C.M = C.M.take (idx + 6 * t) ++ 2 :: 1 :: List.replicate r1 0 ++ tail1 := by
                                  have htk_sp : C.M = C.M.take (idx + 6 * t) ++ [2] ++ 1 :: List.replicate r1 0 ++ tail1 := by
                                    have h1 := C.take_step hsp_a0 hidxM
                                    rw [ht_len] at h1
                                    rw [hspZ, hr0, show List.replicate 0 0 = [] from rfl, hteq] at h1
                                    exact h1.trans (by rw [hspZ1]; simp [List.append_assoc])
                                  simpa [List.append_assoc] using htk_sp
                                exact C.kill_0_0_2_1_00 hr1_2 hsp_21 hprev2
                              · have ht0 : t = 0 := by omega
                                have hsc_ok : 8 ≤ sc + score9 (tokenDefs (t + 1) 5) + score9 (1 :: List.replicate r1 0) := by
                                  rw [ht0] at hsc5 ⊢
                                  have hpm_le : pm ≤ 4 := by
                                    match pm, hmode with
                                    | 0, _ => omega
                                    | 1, _ => omega
                                    | 2, _ => omega
                                    | 3, _ => omega
                                    | 4, _ => omega
                                    | _ + 5, hm => exact False.elim hm
                                  rcases (by omega : pm = 0 ∨ pm = 1 ∨ pm = 3 ∨ pm = 4) with rfl | rfl | rfl | rfl
                                  · obtain ⟨_, hsc0, _⟩ := hmode; omega
                                  · obtain ⟨hsc8, _, _⟩ := hmode; omega
                                  · obtain ⟨hsc8, _, _⟩ := hmode; omega
                                  · obtain ⟨hsc61, _, _⟩ := hmode; omega
                                have hres := do_reset (idx + (tokenDefs (t + 1) 5).length + (1 + r1)) tail1
                                  (sc + score9 (tokenDefs (t + 1) 5) + score9 (1 :: List.replicate r1 0)) 2
                                  ht1_lt hsp_t1 (fun _ => htp1) hte1 (by omega) (C.prev2_of_rep hr1_2 hsp_1Z)
                                linarith
                            · by_cases hr1_1 : r1 = 1
                              · have hres := do_reset (idx + (tokenDefs (t + 1) 5).length + (1 + r1)) tail1
                                  (sc + score9 (tokenDefs (t + 1) 5) + score9 (1 :: List.replicate r1 0)) 1
                                  ht1_lt hsp_t1 (fun _ => htp1) hte1 (by omega)
                                  ⟨by omega, rfl, Or.inl (C.prev1_of_rep (by omega) hsp_1Z)⟩
                                linarith
                              · have hr1_0 : r1 = 0 := by omega
                                rw [hr1_0] at hsp_1Z hsp_t1 hsc_1Z
                                have hsp_1Z' : C.M = C.M.take (idx + (tokenDefs (t + 1) 5).length) ++ (1 :: tail1) := by
                                  simpa using hsp_1Z
                                obtain ⟨hi7, he7⟩ := C.len_eq_at hsp_1Z' 0 (by simp) 1 rfl
                                have hres := do_reset (idx + (tokenDefs (t + 1) 5).length + 1) tail1
                                  (sc + score9 (tokenDefs (t + 1) 5) + score9 (1 :: List.replicate 0 0)) 4
                                  ht1_lt (by simpa using hsp_t1) (fun _ => htp1) hte1 (by omega)
                                  ⟨by omega, rfl, by omega, by omega, by simpa using he7⟩
                                rw [hr1_0]; linarith
                        · have hres := do_reset (idx + (tokenDefs (t + 1) 5).length) tail
                            (sc + score9 (tokenDefs (t + 1) 5)) 3
                            ht_lt hsp_e (fun _ => htp) hte (by omega)
                            ⟨by omega, rfl, fun rr hrr => by rw [hteq] at hrr; simp at hrr; omega⟩
                          linarith

end WalkCtx

/-- **Core Sandwich Theorem** (`SandwichedHStatement 9 1 54 9`):
Every `IsModelChain 9` sandwiched block `M = R ++ W ++ R'` (`1 ≤ |R|, |R'| ≤ 6`,
`run_right_le`, `UnitRule`, `IsWindow W`) satisfies `-180 ≤ score9 M` given ANY `SoundN9DFA`! -/
theorem sandwiched_score_bound_of_sound_n9_dfa (A : SoundN9DFA)
    (L : List (List (Vtx 9))) (hL : IsModelChain 9 L)
    (R W R' : List ℕ)
    (hdef : modelDeficits 9 L = R ++ W ++ R')
    (hR1 : 1 ≤ R.length) (hR6 : R.length ≤ 6)
    (hR'1 : 1 ≤ R'.length) (hR'6 : R'.length ≤ 6)
    (hzR : ∀ x ∈ R, x = 0) (hzR' : ∀ x ∈ R', x = 0)
    (hrunR : ∀ pre y Z post, modelDeficits 9 L = pre ++ y :: Z ++ post →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 6)
    (hU : ChainC.UnitRule (R ++ W ++ R'))
    (hW : ChainC.IsWindow W) :
    -180 ≤ score9 (R ++ W ++ R') := by
  let C : WalkCtx A := ⟨L, hL, R, W, R', R ++ W ++ R', rfl, hdef, hR1, hR6, hR'1, hR'6, hzR, hzR', hrunR, hU⟩
  obtain ⟨w0, Wrest, hW0, hw0_pos⟩ := hW.first_partial
  have htkR : C.M.take R.length = R := by
    change (R ++ W ++ R').take R.length = R
    rw [show R ++ W ++ R' = R ++ (W ++ R') by simp [List.append_assoc]]
    exact List.take_left
  have hsp0 : C.M = C.M.take R.length ++ (W ++ R') := by
    rw [htkR]; change R ++ W ++ R' = R ++ (W ++ R'); simp [List.append_assoc]
  have hWne : W ++ R' ≠ [] := by rw [hW0]; simp
  obtain ⟨hiW0, _⟩ := C.get_rem hsp0 0 (List.length_pos_iff.mpr hWne)
  set w0_head := (((L[R.length]'hiW0).head (hL.pieces_ne _ (List.getElem_mem hiW0)) : Vtx 9) : List ℕ)
  have hmode0 : C.ModeOk R.length A.rootH 0 (if R.length = 1 then 0 else 2) (W ++ R') := by
    by_cases h1 : R.length = 1
    · simp only [h1, ↓reduceIte, WalkCtx.ModeOk]
      have hs := ChainC.sum_eq_zero_of_zeros R hzR
      exact ⟨by unfold score9; rw [hs, h1]; omega, trivial, trivial⟩
    · simp only [h1, ↓reduceIte, WalkCtx.ModeOk]
      have hR2 : 2 ≤ R.length := by omega
      have hlenM := C.len_eq
      have h2lt : R.length - 2 < L.length := by
        change R.length - 2 < C.L.length; rw [← hlenM]; change R.length - 2 < (R ++ W ++ R').length; simp; omega
      have h1lt : R.length - 1 < L.length := by
        change R.length - 1 < C.L.length; rw [← hlenM]; change R.length - 1 < (R ++ W ++ R').length; simp; omega
      refine ⟨hR2, h2lt, h1lt, ?_, ?_⟩
      · have hdef2 := C.get_def h2lt
        have hle : (C.L[R.length - 2]'h2lt).length ≤ 8 := hL.size_le _ (List.getElem_mem h2lt)
        have hv : C.M[R.length - 2]'(by rw [hlenM]; exact h2lt) = 0 := by
          change (R ++ W ++ R')[R.length - 2]'_ = 0
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
          exact hzR _ (List.getElem_mem _)
        rw [hv] at hdef2; omega
      · have hdef1 := C.get_def h1lt
        have hle : (C.L[R.length - 1]'h1lt).length ≤ 8 := hL.size_le _ (List.getElem_mem h1lt)
        have hv : C.M[R.length - 1]'(by rw [hlenM]; exact h1lt) = 0 := by
          change (R ++ W ++ R')[R.length - 1]'_ = 0
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
          exact hzR _ (List.getElem_mem _)
        rw [hv] at hdef1; omega
  have hres := C.parse_main (W ++ R').length R.length A.rootH id9 [] 0
    (if R.length = 1 then 0 else 2) (applyP r0Inv9 w0_head) (W ++ R') rfl hsp0
    (fun _ => by simp [hW0, hw0_pos]) hWne A.hrootH_lt (by decide) (A.hInv_rootH id9 (by decide))
    (fun _ h => by simp at h)
    (fun _ _ => (applyP_r0_inv_eq ((L[R.length]'hiW0).head _).2.length).symm)
    (by rw [A.hrootH_d]; omega) hmode0
  have hsc : score9 (R ++ W ++ R') = score9 R + score9 (W ++ R') := by
    rw [show R ++ W ++ R' = R ++ (W ++ R') by simp [List.append_assoc], score9_append]
  change -180 ≤ score9 R + 0 + score9 (W ++ R') at hres
  rw [hsc]; linarith

/-! ## Section 4: Plug-and-Play Headline Theorem (`Almanac.LowerBoundAt 9 408470`) -/

theorem sandwichedHStatement_9_1_54_9_of_sound_n9_dfa (A : SoundN9DFA) :
    SandwichedHStatement 9 1 54 9 := by
  apply sandwichedHStatement_of_bounded (by omega : 5 ≤ 9)
  intro p hp chain R W R' hM hR1 hR6 hR'1 hR'6 hzR hzR' hW
  rw [sandwichedBound_9_1_54_9_iff]
  have hmc := chain_isModelChain (by omega : 4 ≤ 9) hp chain
  have hdef := chain_modelDeficits chain
  have hU : ChainC.UnitRule (R ++ W ++ R') :=
    unitRule_infix (L1 := []) (L2 := []) (by simpa [hM] using chain_unitRule (by omega) hp chain)
  have hrunR : ∀ pre y Z post, modelDeficits 9 (chain.pieces.map pieceEntries) = pre ++ y :: Z ++ post →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 6 := by
    intro pre y Z post hsp hZ hy
    rw [hdef] at hsp
    exact chain_run_left_le (by omega : 5 ≤ 9) hp chain pre y Z post hsp hZ hy
  exact sandwiched_score_bound_of_sound_n9_dfa A _ hmc R W R' (by rwa [hdef])
    hR1 (by omega) hR'1 (by omega) hzR hzR' hrunR hU hW

/-- **Plug-and-play `n = 9` headline theorem**: ANY dual-certified, collision-sound
`n = 9` macro-walk automaton (`SoundN9DFA`) proves `Almanac.LowerBoundAt 9 408470`! -/
theorem lower_nine_408470_of_sound_n9_dfa (A : SoundN9DFA) :
    Almanac.LowerBoundAt 9 408470 := by
  intro w hw
  rw [← boundC_9_1_54_9_eq]
  exact almanac_length_ge_boundC_sandwiched (by omega : 5 ≤ 9) conditionsC_9_1_54_9
    (sandwichedHStatement_9_1_54_9_of_sound_n9_dfa A) w hw

end Superperm.SmallN.N9ModelBridge
