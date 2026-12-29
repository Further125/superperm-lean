import LowerBounds.SModelDef
import LowerBounds.ChainCapacityC
import Superperm.SmallN.N8Line2HomCore

/-!
# `n = 8` Symbolic `IsModelChain 8` → Line 2 Sandwiched Bridge (`21 * len ≤ 47 * sum + 321`)

Pure-kernel Lean 4.35.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`,
axioms `⊆ {propext, Classical.choice, Quot.sound}`) bridging `SuperpermLowerBounds.IsModelChain 8`
and the exact Line 2 sandwiched predicate `N8SandwichedLine2Opt` (`21 * M.length ≤ 47 * M.sum + 321`)
to ANY dual-certified, collision-sound `n = 8` automaton (`SoundN8Line2DFA`).

## Contents
1. Self-contained `IsModelChain k` index-permutation algebra (`tau2L`, `w3L`, `pNext`, `applyP`)
   and exact `IsModelChain 8` sublist slicing (`isModelChain_slice`).
2. Complete `k = 8` forced-`SIG3` lemmas (`slink3_0_0_8`, `slink3_0_1_8`, `slink3_1_0_8`,
   `slink3_2_0_0_8`, `slink3_0_0_2_8`) and forbidden-word lemmas (`no_0_1_0_8`, `no_1_1_0_8`,
   `no_0_1_1_8`, `no_0_0_1_2_8`, `no_0_0_2_1_0_0_8`, `no_d_05_d2_8`).
3. Complete `k = 8` (`s = 7`) Jung macro-walk bridge (`rowTmpl8`, `g8`, `gh8`, `gh28`, `gh38`,
   `r0Inv8`, `block_eq_of_rowEquiv8` via `5 + 4 = 9 > 7`, `realize_cell8`, `realize_token8`,
   `no_10_zero_cells_plus_2`, `score8_tokenDefs8`).
4. Exact Line 2 sandwiched predicate `N8SandwichedLine2Opt` (defined locally without importing
   `N8TheoremDBridge`), general plug-and-play `SoundN8Line2DFA`, and headline theorem:
   - **`n8_line2_opt_of_sound_dfa (A : SoundN8Line2DFA) : N8SandwichedLine2Opt`**.
-/

namespace Superperm.SmallN.N8ModelBridge

open Hunter SuperpermLowerBounds
open Superperm.SmallN.N8Line2HomCore

/-! ## Section 1: Self-Contained `IsModelChain k` Index-Permutation Algebra & Slicing -/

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

theorem getD_eq_getElem_bridge {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_map_of_lt {α β : Type} (l : List α) (f : α → β) (d1 : α) (d2 : β)
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  rw [getD_eq_getElem_bridge _ _ (by simpa using hi),
      getD_eq_getElem_bridge _ _ hi,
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
    exact getD_eq_getElem_bridge w 0 h2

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

theorem perm_cancel_left {α : Type} : ∀ {l a b : List α}, (l ++ a).Perm (l ++ b) → a.Perm b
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
          simp only [List.getElem_take]; exact (getD_eq_getElem_bridge y 0 h0).symm
        | 1 =>
          have h1' : 1 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem_bridge y 0 h1').symm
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
          simp only [List.getElem_take]; exact (getD_eq_getElem_bridge y 0 h0).symm
        | 1 =>
          have h1' : 1 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem_bridge y 0 h1').symm
        | 2 =>
          have h2' : 2 < y.length := by rw [hylen]; omega
          simp only [List.getElem_take]; exact (getD_eq_getElem_bridge y 0 h2').symm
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

/-- Slicing an `IsModelChain k` to a contiguous subslice `(L.drop a).take b` preserves `IsModelChain k`. -/
theorem isModelChain_slice {k : ℕ} {L : List (List (Vtx k))} (hL : IsModelChain k L) (a b : ℕ) :
    IsModelChain k ((L.drop a).take b) := by
  have hsub : ((L.drop a).take b).Sublist L :=
    (List.take_sublist b (L.drop a)).trans (List.drop_sublist a L)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P hP; exact hL.pieces_ne P (hsub.subset hP)
  · intro P hP; exact hL.size_le P (hsub.subset hP)
  · intro P hP; exact hL.doors P (hsub.subset hP)
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 : i + 1 < (L.drop a).length := by
      have := List.length_take (i := b) (l := L.drop a); omega
    have h2 : a + i + 1 < L.length := by
      have := List.length_drop (i := a) (l := L); omega
    have hs := List.isChain_iff_getElem.mp hL.seams (a + i) h2
    simpa [List.getElem_take, List.getElem_drop, Nat.add_assoc] using hs
  · exact hL.classes.sublist (hsub.flatten)

theorem modelDeficits_slice {k : ℕ} (L : List (List (Vtx k))) {pre M post : List ℕ}
    (hsub : modelDeficits k L = pre ++ M ++ post) :
    modelDeficits k ((L.drop pre.length).take M.length) = M := by
  unfold modelDeficits at hsub ⊢
  rw [List.map_take, List.map_drop, hsub, List.append_assoc, List.drop_left, List.take_left]

/-! ## Section 2: Exact `k = 8` Forced-`SIG3`, Forbidden Words & `rowTmpl8` Bridge -/

theorem id8_len : id8.length = 8 := rfl
theorem id8_eq_range : id8 = List.range 8 := rfl

def tau2_8 : List ℕ → List ℕ
  | [a0, a1, a2, a3, a4, a5, a6, a7] => [a1, a2, a3, a4, a5, a6, a0, a7]
  | l => tau2L 8 l

theorem tau2_8_eq_tau2L (π : List ℕ) (h : π.length = 8) : tau2_8 π = tau2L 8 π := by
  match π with
  | [_, _, _, _, _, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h

def w3_8 (j : Fin 6) : List ℕ → List ℕ
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    match j.val with
    | 0 => [a2, a3, a4, a5, a6, a1, a0, a7]
    | 1 => [a2, a3, a4, a5, a6, a7, a1, a0]
    | 2 => [a2, a3, a4, a5, a6, a0, a7, a1]
    | 3 => [a2, a3, a4, a5, a6, a1, a7, a0]
    | 4 => [a2, a3, a4, a5, a6, a7, a0, a1]
    | _ => [a2, a3, a4, a5, a6, a0, a1, a7]
  | l => w3L 8 j l

theorem w3_8_eq_w3L (j : Fin 6) (π : List ℕ) (h : π.length = 8) : w3_8 j π = w3L 8 j π := by
  match π with
  | [_, _, _, _, _, _, _, _] =>
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h

def iterTau2_8 : ℕ → List ℕ → List ℕ
  | 0, π => π
  | n + 1, π => iterTau2_8 n (tau2_8 π)

theorem iterTau2_8_eq (n : ℕ) (π : List ℕ) (h : π.length = 8) :
    iterTau2_8 n π = (tau2L 8)^[n] π := by
  induction n generalizing π with
  | zero => rfl
  | succ n ih =>
    simp only [iterTau2_8, Function.iterate_succ_apply]
    rw [tau2_8_eq_tau2L π h]
    exact ih (tau2L 8 π) (tau2L_length (by omega) h)

def pnext8 (sz : ℕ) (j : Fin 6) (π : List ℕ) : List ℕ :=
  w3_8 j (iterTau2_8 (sz - 1) π)

theorem pnext8_eq (sz : ℕ) (j : Fin 6) (π : List ℕ) (h : π.length = 8) :
    pnext8 sz j π = pNext 8 sz j π := by
  unfold pnext8 pNext
  rw [iterTau2_8_eq (sz - 1) π h]
  exact w3_8_eq_w3L j _ (tau2L_iter_length (by omega) h (sz - 1))

theorem pnext8_len (sz : ℕ) (j : Fin 6) {π : List ℕ} (h : π.length = 8) :
    (pnext8 sz j π).length = 8 := by
  rw [pnext8_eq sz j π h]; exact pNext_length (by omega) j h

theorem pnext8_applyP (sz : ℕ) (j : Fin 6) {π w : List ℕ} (hπ : π.length = 8) :
    applyP (pnext8 sz j id8) (applyP π w) = applyP (pnext8 sz j π) w := by
  rw [pnext8_eq sz j id8 id8_len, pnext8_eq sz j π hπ,
      applyP_pNext j id8 (applyP π w) id8_len (by omega),
      applyP_pNext j π w hπ (by omega)]
  have hid : applyP id8 (applyP π w) = applyP π w := by
    rw [id8_eq_range, applyP_range_eq (by simp [applyP, hπ])]
  rw [hid]

def isRot8 (a b : List ℕ) : Bool :=
  match a with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    b == [x0, x1, x2, x3, x4, x5, x6, x7] ||
    b == [x1, x2, x3, x4, x5, x6, x7, x0] ||
    b == [x2, x3, x4, x5, x6, x7, x0, x1] ||
    b == [x3, x4, x5, x6, x7, x0, x1, x2] ||
    b == [x4, x5, x6, x7, x0, x1, x2, x3] ||
    b == [x5, x6, x7, x0, x1, x2, x3, x4] ||
    b == [x6, x7, x0, x1, x2, x3, x4, x5] ||
    b == [x7, x0, x1, x2, x3, x4, x5, x6]
  | _ => false

theorem isRotated_of_isRot8 {a b : List ℕ} (h : isRot8 a b = true) : a ~r b := by
  match a with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    unfold isRot8 at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [isRot8] at h

def pieceBlocks8 (π : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => π :: pieceBlocks8 (tau2_8 π) n

def clashPair8 (π1 : List ℕ) (sz1 : ℕ) (π2 : List ℕ) (sz2 : ℕ) : Bool :=
  (pieceBlocks8 π1 sz1).any fun a => (pieceBlocks8 π2 sz2).any fun b => isRot8 a b

theorem mem_pieceBlocks8 {π : List ℕ} (hπ : π.length = 8) {sz : ℕ} {x : List ℕ}
    (hx : x ∈ pieceBlocks8 π sz) :
    ∃ b < sz, x = (tau2L 8)^[b] π := by
  induction sz generalizing π with
  | zero => simp [pieceBlocks8] at hx
  | succ sz ih =>
    simp only [pieceBlocks8, List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact ⟨0, by omega, rfl⟩
    · have hlen1 : (tau2_8 π).length = 8 := by
        rw [tau2_8_eq_tau2L π hπ]; exact tau2L_length (by omega) hπ
      obtain ⟨b, hb, rfl⟩ := ih hlen1 htail
      refine ⟨b + 1, by omega, ?_⟩
      rw [tau2_8_eq_tau2L π hπ, Function.iterate_succ_apply]

theorem no_clashPair8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length) (hlt : i₁ < i₂)
    {w π₁ π₂ : List ℕ} (hπ₁ : π₁.length = 8) (hπ₂ : π₂.length = 8)
    (h1 : (((L[i₁]'hi₁).head (hL.pieces_ne _ (List.getElem_mem hi₁)) : Vtx 8) : List ℕ) = applyP π₁ w)
    (h2 : (((L[i₂]'hi₂).head (hL.pieces_ne _ (List.getElem_mem hi₂)) : Vtx 8) : List ℕ) = applyP π₂ w)
    (hc : clashPair8 π₁ (L[i₁]'hi₁).length π₂ (L[i₂]'hi₂).length = true) : False := by
  unfold clashPair8 at hc
  rw [List.any_eq_true] at hc
  obtain ⟨a, ha, hb'⟩ := hc
  rw [List.any_eq_true] at hb'
  obtain ⟨b, hb, hrot⟩ := hb'
  obtain ⟨j₁, hj₁, rfl⟩ := mem_pieceBlocks8 hπ₁ ha
  obtain ⟨j₂, hj₂, rfl⟩ := mem_pieceBlocks8 hπ₂ hb
  apply mc_distinct_not_rot hL hi₁ hi₂ hj₁ hj₂ (Or.inl hlt)
  rw [mc_block_applyP (by omega) hL hi₁ hj₁ hπ₁ h1,
      mc_block_applyP (by omega) hL hi₂ hj₂ hπ₂ h2]
  exact isRotated_applyP (isRotated_of_isRot8 hrot)

theorem head_eq_applyP_id8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i < L.length) :
    (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP id8 (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) := by
  rw [id8_eq_range, applyP_range_eq ((L[i]'hi).head _).2.length]

theorem step_pnext8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 1 < L.length) {w π : List ℕ} (hπ : π.length = 8)
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) = applyP π w) :
    ∃ j : Fin 6,
      (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
        applyP (pnext8 (L[i]'(by omega)).length j π) w := by
  obtain ⟨j, hj⟩ := mc_step_applyP (by omega) hL hi hπ hhead
  exact ⟨j, by rwa [pnext8_eq _ j π hπ]⟩

abbrev f0 : Fin 6 := ⟨0, by omega⟩

def forced2_8_ok (sz1 sz2 : ℕ) : Bool :=
  (List.finRange 6).all fun j => j == f0 || clashPair8 id8 sz1 (pnext8 sz1 j id8) sz2

theorem forced2_8_sound {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 1 < L.length) {sz1 sz2 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1) (h1 : (L[i + 1]'hi).length = sz2)
    (hok : forced2_8_ok sz1 sz2 = true) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (pnext8 sz1 f0 id8)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) := by
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨j, hj⟩ := step_pnext8 hL hi id8_len hw0
  rw [h0] at hj
  by_cases hj0 : j = f0
  · rw [hj0] at hj; exact hj
  · exfalso
    unfold forced2_8_ok at hok
    have hc := List.all_eq_true.mp hok j (List.mem_finRange j)
    have hf : (j == f0) = false := beq_eq_false_iff_ne.mpr hj0
    rw [hf, Bool.false_or] at hc
    exact no_clashPair8 hL (by omega) hi (by omega) id8_len (pnext8_len sz1 j id8_len) hw0 hj (by rwa [h0, h1])

def forced3_8_ok (sz1 sz2 sz3 : ℕ) : Bool :=
  (List.finRange 6).all fun j1 =>
    (List.finRange 6).all fun j2 =>
      let p1 := pnext8 sz1 j1 id8
      let p2 := pnext8 sz2 j2 p1
      (j1 == f0 && j2 == f0) ||
        clashPair8 id8 sz1 p1 sz2 ||
        clashPair8 id8 sz1 p2 sz3 ||
        clashPair8 p1 sz2 p2 sz3

theorem forced3_8_sound {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length) {sz1 sz2 sz3 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1)
    (h1 : (L[i + 1]'(by omega)).length = sz2)
    (h2 : (L[i + 2]'hi).length = sz3)
    (hok : forced3_8_ok sz1 sz2 sz3 = true) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
        applyP (pnext8 sz1 f0 id8)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
        applyP (pnext8 sz2 f0 (pnext8 sz1 f0 id8))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) := by
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext8 hL (i := i) (by omega) id8_len hw0
  rw [h0] at hj1
  have hp1_len := pnext8_len sz1 j1 id8_len
  obtain ⟨j2, hj2⟩ := step_pnext8 hL (i := i + 1) hi hp1_len hj1
  rw [h1] at hj2
  have hp2_len := pnext8_len sz2 j2 hp1_len
  by_cases h00 : j1 = f0 ∧ j2 = f0
  · rcases h00 with ⟨hj10, hj20⟩
    rw [hj10] at hj1
    rw [hj10, hj20] at hj2
    exact ⟨hj1, hj2⟩
  · exfalso
    unfold forced3_8_ok at hok
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hok j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
    have hf : (j1 == f0 && j2 == f0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h10 : j1 = f0
      · right; intro he; exact h00 ⟨h10, he⟩
      · left; exact h10
    simp only [hf, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with (c01 | c02) | c12
    · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id8_len hp1_len hw0 hj1 (by rwa [h0, h1])
    · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 2) (by omega) hi (by omega) id8_len hp2_len hw0 hj2 (by rwa [h0, h2])
    · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 2) (by omega) hi (by omega) hp1_len hp2_len hj1 hj2 (by rwa [h1, h2])

theorem slink3_0_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : (L[i]'(by omega)).length = 7) (h1 : (L[i + 1]'hi).length = 7) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (pnext8 7 f0 id8)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) :=
  forced2_8_sound hL hi h0 h1 (by decide)

theorem slink3_0_1_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : (L[i]'(by omega)).length = 7) (h1 : (L[i + 1]'hi).length = 6) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (pnext8 7 f0 id8)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) :=
  forced2_8_sound hL hi h0 h1 (by decide)

theorem slink3_1_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : (L[i]'(by omega)).length = 6) (h1 : (L[i + 1]'hi).length = 7) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (pnext8 6 f0 id8)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) :=
  forced2_8_sound hL hi h0 h1 (by decide)

theorem slink3_2_0_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 5)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'hi).length = 7) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
        applyP (pnext8 5 f0 id8)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
        applyP (pnext8 7 f0 (pnext8 5 f0 id8))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) :=
  forced3_8_sound hL hi h0 h1 h2 (by decide)

theorem slink3_0_0_2_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'hi).length = 5) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
        applyP (pnext8 7 f0 id8)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
        applyP (pnext8 7 f0 (pnext8 7 f0 id8))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) :=
  forced3_8_sound hL hi h0 h1 h2 (by decide)

def forbid3_8_ok (sz1 sz2 sz3 : ℕ) : Bool :=
  (List.finRange 6).all fun j1 =>
    (List.finRange 6).all fun j2 =>
      let p1 := pnext8 sz1 j1 id8
      let p2 := pnext8 sz2 j2 p1
      clashPair8 id8 sz1 p1 sz2 ||
      clashPair8 id8 sz1 p2 sz3 ||
      clashPair8 p1 sz2 p2 sz3

theorem forbid3_8_sound {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length) {sz1 sz2 sz3 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1)
    (h1 : (L[i + 1]'(by omega)).length = sz2)
    (h2 : (L[i + 2]'hi).length = sz3)
    (hok : forbid3_8_ok sz1 sz2 sz3 = true) : False := by
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext8 hL (i := i) (by omega) id8_len hw0
  rw [h0] at hj1
  have hp1_len := pnext8_len sz1 j1 id8_len
  obtain ⟨j2, hj2⟩ := step_pnext8 hL (i := i + 1) hi hp1_len hj1
  rw [h1] at hj2
  have hp2_len := pnext8_len sz2 j2 hp1_len
  unfold forbid3_8_ok at hok
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hok j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
  simp only [Bool.or_eq_true] at hc
  rcases hc with (c01 | c02) | c12
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id8_len hp1_len hw0 hj1 (by rwa [h0, h1])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 2) (by omega) hi (by omega) id8_len hp2_len hw0 hj2 (by rwa [h0, h2])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 2) (by omega) hi (by omega) hp1_len hp2_len hj1 hj2 (by rwa [h1, h2])

theorem no_0_1_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 6)
    (h2 : (L[i + 2]'hi).length = 7) : False :=
  forbid3_8_sound hL hi h0 h1 h2 (by decide)

theorem no_1_1_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 6)
    (h1 : (L[i + 1]'(by omega)).length = 6)
    (h2 : (L[i + 2]'hi).length = 7) : False :=
  forbid3_8_sound hL hi h0 h1 h2 (by decide)

theorem no_0_1_1_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 6)
    (h2 : (L[i + 2]'hi).length = 6) : False :=
  forbid3_8_sound hL hi h0 h1 h2 (by decide)

theorem chk_no_0_0_1_2_8 :
    (List.finRange 6).all (fun j =>
      let p1 := pnext8 7 f0 id8
      let p2 := pnext8 7 f0 p1
      let p3 := pnext8 6 j p2
      clashPair8 id8 7 p3 5 || clashPair8 p1 7 p3 5 || clashPair8 p2 6 p3 5) = true := by decide

theorem no_0_0_1_2_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 3 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'(by omega)).length = 6)
    (h3 : (L[i + 3]'hi).length = 5) : False := by
  have p1_eq := pnext8_len 7 f0 id8_len
  have p2_eq := pnext8_len 7 f0 p1_eq
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  have hw1 := slink3_0_0_8 hL (i := i) (by omega) h0 h1
  have hw2 := slink3_0_1_8 hL (i := i + 1) (by omega) h1 h2
  rw [hw1, pnext8_applyP 7 f0 p1_eq] at hw2
  obtain ⟨j, hj⟩ := step_pnext8 hL (i := i + 2) hi p2_eq hw2
  rw [h2] at hj
  have hc := List.all_eq_true.mp chk_no_0_0_1_2_8 j (List.mem_finRange j)
  have hp3_len := pnext8_len 6 j p2_eq
  simp only [Bool.or_eq_true] at hc
  rcases hc with (c03 | c13) | c23
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 3) (by omega) hi (by omega) id8_len hp3_len hw0 hj (by rwa [h0, h3])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 3) (by omega) hi (by omega) p1_eq hp3_len hw1 hj (by rwa [h1, h3])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 3) (by omega) hi (by omega) p2_eq hp3_len hw2 hj (by rwa [h2, h3])

theorem chk_no_0_0_2_1_0_0_8 :
    (List.finRange 6).all (fun j =>
      let p1 := pnext8 7 f0 id8
      let p2 := pnext8 7 f0 p1
      let p3 := pnext8 5 j p2
      let p4 := pnext8 6 f0 p3
      let p5 := pnext8 7 f0 p4
      clashPair8 id8 7 p3 6 || clashPair8 p1 7 p3 6 || clashPair8 p2 5 p3 6 ||
      clashPair8 id8 7 p4 7 || clashPair8 p1 7 p4 7 || clashPair8 p2 5 p4 7 ||
      clashPair8 id8 7 p5 7 || clashPair8 p1 7 p5 7 || clashPair8 p2 5 p5 7 ||
      clashPair8 p3 6 p5 7) = true := by decide

theorem no_0_0_2_1_0_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 5 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'(by omega)).length = 5)
    (h3 : (L[i + 3]'(by omega)).length = 6)
    (h4 : (L[i + 4]'(by omega)).length = 7)
    (h5 : (L[i + 5]'hi).length = 7) : False := by
  have p1_eq := pnext8_len 7 f0 id8_len
  have p2_eq := pnext8_len 7 f0 p1_eq
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨hw1, hw2⟩ := slink3_0_0_2_8 hL (i := i) (by omega) h0 h1 h2
  obtain ⟨j, hj⟩ := step_pnext8 hL (i := i + 2) (by omega) p2_eq hw2
  rw [h2] at hj
  have hp3_len := pnext8_len 5 j p2_eq
  have hw4 := slink3_1_0_8 hL (i := i + 3) (by omega) h3 h4
  rw [hj, pnext8_applyP 6 f0 hp3_len] at hw4
  have hp4_len := pnext8_len 6 f0 hp3_len
  have hw5 := slink3_0_0_8 hL (i := i + 4) hi h4 h5
  rw [hw4, pnext8_applyP 7 f0 hp4_len] at hw5
  have hp5_len := pnext8_len 7 f0 hp4_len
  have hc := List.all_eq_true.mp chk_no_0_0_2_1_0_0_8 j (List.mem_finRange j)
  simp only [Bool.or_eq_true] at hc
  rcases hc with ((((((((c03 | c13) | c23) | c04) | c14) | c24) | c05) | c15) | c25) | c35
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 3) (by omega) (by omega) (by omega) id8_len hp3_len hw0 hj (by rwa [h0, h3])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 3) (by omega) (by omega) (by omega) p1_eq hp3_len hw1 hj (by rwa [h1, h3])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 3) (by omega) (by omega) (by omega) p2_eq hp3_len hw2 hj (by rwa [h2, h3])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 4) (by omega) (by omega) (by omega) id8_len hp4_len hw0 hw4 (by rwa [h0, h4])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 4) (by omega) (by omega) (by omega) p1_eq hp4_len hw1 hw4 (by rwa [h1, h4])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 4) (by omega) (by omega) (by omega) p2_eq hp4_len hw2 hw4 (by rwa [h2, h4])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 5) (by omega) hi (by omega) id8_len hp5_len hw0 hw5 (by rwa [h0, h5])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 5) (by omega) hi (by omega) p1_eq hp5_len hw1 hw5 (by rwa [h1, h5])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 5) (by omega) hi (by omega) p2_eq hp5_len hw2 hw5 (by rwa [h2, h5])
  · exact no_clashPair8 hL (i₁ := i + 3) (i₂ := i + 5) (by omega) hi (by omega) hp3_len hp5_len hj hw5 (by rwa [h3, h5])

def stepZeros8 : ℕ → List ℕ → List ℕ
  | 0, π => π
  | n + 1, π => stepZeros8 n (pnext8 7 f0 π)

theorem stepZeros8_length (n : ℕ) {π : List ℕ} (hπ : π.length = 8) :
    (stepZeros8 n π).length = 8 := by
  induction n generalizing π with
  | zero => exact hπ
  | succ n ih => exact ih (pnext8_len 7 f0 hπ)

theorem mc_run_zeros8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i m : ℕ} (hi : i + m < L.length) {w π : List ℕ} (hπ : π.length = 8)
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) = applyP π w)
    (hz : ∀ t (ht : t ≤ m), (L[i + t]'(by omega)).length = 7) :
    (((L[i + m]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (stepZeros8 m π) w := by
  induction m generalizing i π with
  | zero => simpa [stepZeros8] using hhead
  | succ m ih =>
    have h0 := hz 0 (by omega)
    have h1 := hz 1 (by omega)
    have hnext := slink3_0_0_8 hL (i := i) (by omega) (by simpa using h0) h1
    rw [hhead, pnext8_applyP 7 f0 hπ] at hnext
    have hstep := ih (i := i + 1) (by omega) (pnext8_len 7 f0 hπ) hnext
      (fun t ht => by
        have := hz (t + 1) (by omega)
        have heq : i + 1 + t = i + (t + 1) := by omega
        simpa [heq] using this)
    have heq : i + 1 + m = i + (m + 1) := by omega
    simpa [stepZeros8, heq] using hstep

def forbid_d_05_d2_8 (sz1 sz2 : ℕ) : Bool :=
  (List.finRange 6).all fun j1 =>
    let p_z0 := pnext8 sz1 j1 id8
    let p_z4 := stepZeros8 4 p_z0
    (List.finRange 6).all fun j2 =>
      let p_end := pnext8 7 j2 p_z4
      clashPair8 id8 sz1 p_z0 7 ||
      clashPair8 id8 sz1 p_z4 7 ||
      clashPair8 id8 sz1 p_end sz2 ||
      clashPair8 p_z0 7 p_z4 7 ||
      clashPair8 p_z0 7 p_end sz2 ||
      clashPair8 p_z4 7 p_end sz2

theorem forbid_d_05_d2_8_sound {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 6 < L.length) {sz1 sz2 : ℕ}
    (h0 : (L[i]'(by omega)).length = sz1)
    (hz : ∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ 5), (L[i + t]'(by omega)).length = 7)
    (h6 : (L[i + 6]'hi).length = sz2)
    (hok : forbid_d_05_d2_8 sz1 sz2 = true) : False := by
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext8 hL (i := i) (by omega) id8_len hw0
  rw [h0] at hj1
  have hpz0_len := pnext8_len sz1 j1 id8_len
  have hpz4_eq := mc_run_zeros8 hL (i := i + 1) (m := 4) (by omega) hpz0_len hj1
    (fun t ht => by
      have := hz (t + 1) (by omega) (by omega)
      have heq : i + 1 + t = i + (t + 1) := by omega
      simpa [heq] using this)
  have hpz4_len := stepZeros8_length 4 hpz0_len
  obtain ⟨j2, hj2⟩ := step_pnext8 hL (i := i + 5) (by omega) hpz4_len hpz4_eq
  rw [hz 5 (by omega) (by omega)] at hj2
  have hpend_len := pnext8_len 7 j2 hpz4_len
  unfold forbid_d_05_d2_8 at hok
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hok j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
  simp only [Bool.or_eq_true] at hc
  rcases hc with ((((c01 | c05) | c06) | c15) | c16) | c56
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id8_len hpz0_len hw0 hj1
      (by rwa [h0, hz 1 (by omega) (by omega)])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 5) (by omega) (by omega) (by omega) id8_len hpz4_len hw0 hpz4_eq
      (by rwa [h0, hz 5 (by omega) (by omega)])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 6) (by omega) hi (by omega) id8_len hpend_len hw0 hj2
      (by rwa [h0, h6])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 5) (by omega) (by omega) (by omega) hpz0_len hpz4_len hj1 hpz4_eq
      (by rwa [hz 1 (by omega) (by omega), hz 5 (by omega) (by omega)])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 6) (by omega) hi (by omega) hpz0_len hpend_len hj1 hj2
      (by rwa [hz 1 (by omega) (by omega), h6])
  · exact no_clashPair8 hL (i₁ := i + 5) (i₂ := i + 6) (by omega) hi (by omega) hpz4_len hpend_len hpz4_eq hj2
      (by rwa [hz 5 (by omega) (by omega), h6])

theorem chk8_d6_7 : forbid_d_05_d2_8 6 7 = true := by decide
theorem chk8_d6_6 : forbid_d_05_d2_8 6 6 = true := by decide
theorem chk8_d6_5 : forbid_d_05_d2_8 6 5 = true := by decide
theorem chk8_d6_4 : forbid_d_05_d2_8 6 4 = true := by decide
theorem chk8_d5_7 : forbid_d_05_d2_8 5 7 = true := by decide
theorem chk8_d5_6 : forbid_d_05_d2_8 5 6 = true := by decide
theorem chk8_d5_5 : forbid_d_05_d2_8 5 5 = true := by decide
theorem chk8_d5_4 : forbid_d_05_d2_8 5 4 = true := by decide
theorem chk8_d4_7 : forbid_d_05_d2_8 4 7 = true := by decide
theorem chk8_d4_6 : forbid_d_05_d2_8 4 6 = true := by decide
theorem chk8_d4_5 : forbid_d_05_d2_8 4 5 = true := by decide
theorem chk8_d4_4 : forbid_d_05_d2_8 4 4 = true := by decide
theorem chk8_d3_7 : forbid_d_05_d2_8 3 7 = true := by decide
theorem chk8_d3_6 : forbid_d_05_d2_8 3 6 = true := by decide
theorem chk8_d3_5 : forbid_d_05_d2_8 3 5 = true := by decide

/-- Forbidden `d, 0^5, d2` at `k = 8` for `1 ≤ d ≤ 3, d2 ≤ 3` and `(d = 4, d2 ≤ 2)`. -/
theorem no_d_05_d2_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 6 < L.length) {d d2 : ℕ}
    (hd : (1 ≤ d ∧ d ≤ 3 ∧ d2 ≤ 3) ∨ (d = 4 ∧ d2 ≤ 2))
    (h0 : (L[i]'(by omega)).length = 7 - d)
    (hz : ∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ 5), (L[i + t]'(by omega)).length = 7)
    (h6 : (L[i + 6]'hi).length = 7 - d2) : False := by
  apply forbid_d_05_d2_8_sound hL hi h0 hz h6
  rcases hd with ⟨hd1, hd3, hd2⟩ | ⟨rfl, hd2⟩
  · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl <;>
    rcases (by omega : d2 = 0 ∨ d2 = 1 ∨ d2 = 2 ∨ d2 = 3) with rfl | rfl | rfl | rfl
    · exact chk8_d6_7
    · exact chk8_d6_6
    · exact chk8_d6_5
    · exact chk8_d6_4
    · exact chk8_d5_7
    · exact chk8_d5_6
    · exact chk8_d5_5
    · exact chk8_d5_4
    · exact chk8_d4_7
    · exact chk8_d4_6
    · exact chk8_d4_5
    · exact chk8_d4_4
  · rcases (by omega : d2 = 0 ∨ d2 = 1 ∨ d2 = 2) with rfl | rfl | rfl
    · exact chk8_d3_7
    · exact chk8_d3_6
    · exact chk8_d3_5

/-! ## Section 3: Exact `rowTmpl8` / `g8` / `gh8` / `gh28` / `gh38` Macro-Walk Bridge -/

theorem rowTmpl8_length (j : Fin 5) : (rowTmpl8.getD j.val []).length = 8 := by
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => omega

theorem rowTmpl8_step_0 : pnext8 5 f0 (rowTmpl8.getD 0 []) = rowTmpl8.getD 1 [] := rfl
theorem rowTmpl8_step_1 : pnext8 7 f0 (rowTmpl8.getD 1 []) = rowTmpl8.getD 2 [] := rfl
theorem rowTmpl8_step_2 : pnext8 7 f0 (rowTmpl8.getD 2 []) = rowTmpl8.getD 3 [] := rfl
theorem rowTmpl8_step_3 : pnext8 7 f0 (rowTmpl8.getD 3 []) = rowTmpl8.getD 4 [] := rfl
theorem rowTmpl8_step_4_g8 : pnext8 7 f0 (rowTmpl8.getD 4 []) = compose8 g8 (rowTmpl8.getD 0 []) := rfl
theorem rowTmpl8_step_3_gh8 : pnext8 7 f0 (rowTmpl8.getD 3 []) = compose8 gh8 (rowTmpl8.getD 0 []) := rfl
theorem rowTmpl8_step_2_gh28 : pnext8 7 f0 (rowTmpl8.getD 2 []) = compose8 gh28 (rowTmpl8.getD 0 []) := rfl
theorem rowTmpl8_step_1_gh38 : pnext8 7 f0 (rowTmpl8.getD 1 []) = compose8 gh38 (rowTmpl8.getD 0 []) := rfl

def r0Inv8 : List ℕ := [7, 6, 5, 0, 1, 2, 3, 4]

theorem compose8_r0_r0Inv8 : compose8 (rowTmpl8.getD 0 []) r0Inv8 = id8 := rfl

theorem compose8_length (a b : List ℕ) : (compose8 a b).length = b.length := by
  simp [compose8]

theorem id8_getD (x : ℕ) (hx : x < 8) : id8.getD x 0 = x := by
  rw [id8_eq_range, getD_eq_getElem_bridge _ _ (by simp; omega)]
  simp

theorem compose8_id8_left (p : List ℕ) (hp : ∀ x ∈ p, x < 8) :
    compose8 id8 p = p := by
  unfold compose8
  apply List.ext_getElem
  · simp
  · intro i _ h2
    simp only [List.getElem_map]
    exact id8_getD p[i] (hp p[i] (List.getElem_mem h2))

theorem gPow8_isPerm (k : ℕ) : isPerm8 (gPow8 k) = true := by
  induction k with
  | zero => decide
  | succ k ih => exact compose8_isPerm8 ih generators8_are_perms.2.1

theorem gPow8_comm (k : ℕ) : compose8 g8 (gPow8 k) = gPow8 (k + 1) := by
  induction k with
  | zero =>
    change compose8 g8 id8 = compose8 id8 g8
    decide
  | succ k ih =>
    change compose8 g8 (compose8 (gPow8 k) g8) = compose8 (compose8 (gPow8 k) g8) g8
    rw [← compose8_assoc (fun x hx => by
      rw [isPerm8_length (gPow8_isPerm k)]
      exact isPerm8_mem_lt generators8_are_perms.2.1 hx), ih]
    rfl

def rowEquiv8 (r1 r2 : ℕ × List ℕ) : Prop :=
  r1.1 = r2.1 ∧ r1.2 ~r r2.2

def rawRow8 (nu : List ℕ) (j : ℕ) : ℕ × List ℕ :=
  let nb := compose8 nu (rowTmpl8.getD j [])
  (nb.getD 7 0, nb.take 7)

theorem cellRows8_length (nu : List ℕ) (j : ℕ) (hj : j < 5) :
    (compose8 nu (rowTmpl8.getD j [])).length = 8 := by
  rw [compose8_length]
  exact rowTmpl8_length ⟨j, hj⟩

def cellRows8 (nu : List ℕ) (count : ℕ) : List (ℕ × List ℕ) :=
  (List.range count).map (fun j => rawRow8 nu j)

def tokenRows8Aux (nu : List ℕ) : ℕ → ℕ → List (ℕ × List ℕ) × List ℕ
  | 0, _ => ([], nu)
  | 1, endC =>
    let rs := cellRows8 nu (5 - endC)
    let m := if endC = 1 then gh8 else if endC = 2 then gh28 else gh38
    (rs, compose8 nu m)
  | n + 2, endC =>
    let rs := cellRows8 nu 5
    let (rest, nnu) := tokenRows8Aux (compose8 nu g8) (n + 1) endC
    (rs ++ rest, nnu)

def tokenRows8 (nu : List ℕ) (ell endC : ℕ) : List (ℕ × List ℕ) × List ℕ :=
  tokenRows8Aux nu ell endC

def RowsFree8 (used newRows : List (ℕ × List ℕ)) : Prop :=
  newRows.Pairwise (fun a b => ¬ rowEquiv8 a b) ∧
  ∀ a ∈ used, ∀ b ∈ newRows, ¬ rowEquiv8 a b

theorem list_rotate_mod (l : List ℕ) (r : ℕ) : l.rotate r = l.rotate (r % l.length) := by
  conv_lhs => rw [← Nat.div_add_mod r l.length]
  have hlen : ∀ q, l.rotate (l.length * q) = l := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]
  rw [← List.rotate_rotate, hlen]

theorem tau2_8_iter_take7_last (π : List ℕ) (hπ : π.length = 8) (b : ℕ) :
    ((tau2L 8)^[b] π).getD 7 0 = π.getD 7 0 ∧
    ((tau2L 8)^[b] π).take 7 = (π.take 7).rotate b := by
  induction b generalizing π with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    have hstep : tau2L 8 π = (π.take 7).rotate 1 ++ [π.getD 7 0] := by
      rw [← tau2_8_eq_tau2L π hπ]
      match π with
      | [_, _, _, _, _, _, _, _] => rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
      | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hπ
    have hlen1 : (tau2L 8 π).length = 8 := tau2L_length (by omega) hπ
    have hlast1 : (tau2L 8 π).getD 7 0 = π.getD 7 0 := by
      rw [hstep]
      have htlen : ((π.take 7).rotate 1).length = 7 := by simp [hπ]
      rw [getD_eq_getElem_bridge _ _ (by simp [htlen]), List.getElem_append_right (by omega)]
      simp [htlen]
    have ht1 : (tau2L 8 π).take 7 = (π.take 7).rotate 1 := by
      rw [hstep]
      have htlen : ((π.take 7).rotate 1).length = 7 := by simp [hπ]
      simp [List.take_append_of_le_length (by omega : 7 ≤ ((π.take 7).rotate 1).length), htlen]
    obtain ⟨ih1, ih2⟩ := ih (tau2L 8 π) hlen1
    refine ⟨ih1.trans hlast1, ?_⟩
    rw [ih2, ht1, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]

/-- **Exact `n = 8` pigeonhole collision theorem** (`5 + 4 = 9 > 7`, covers both `(5, 5)` and `(5, 4)`!). -/
theorem block_eq_of_rowEquiv8 {nu1 nu2 w : List ℕ} {j1 j2 sz1 sz2 : ℕ}
    (h1len : (compose8 nu1 (rowTmpl8.getD j1 [])).length = 8)
    (h2len : (compose8 nu2 (rowTmpl8.getD j2 [])).length = 8)
    (hsz1 : 5 ≤ sz1) (hsz2 : 4 ≤ sz2)
    (heq : rowEquiv8 (rawRow8 nu1 j1) (rawRow8 nu2 j2)) :
    ∃ b1 < sz1, ∃ b2 < sz2,
      applyP ((tau2L 8)^[b1] (compose8 nu1 (rowTmpl8.getD j1 []))) w =
      applyP ((tau2L 8)^[b2] (compose8 nu2 (rowTmpl8.getD j2 []))) w := by
  obtain ⟨hlast, r, hr⟩ := heq
  set p1 := compose8 nu1 (rowTmpl8.getD j1 [])
  set p2 := compose8 nu2 (rowTmpl8.getD j2 [])
  have h1t : (p1.take 7).length = 7 := by simp [h1len]
  have h2t : (p2.take 7).length = 7 := by simp [h2len]
  have hlast' : p1.getD 7 0 = p2.getD 7 0 := hlast
  have hr' : (p1.take 7).rotate (r % 7) = p2.take 7 := by
    have h0 : (p1.take 7).rotate r = p2.take 7 := hr
    rw [← h0, list_rotate_mod (p1.take 7) r, h1t]
  set d := r % 7 with hd_def
  obtain ⟨b1, hb1, b2, hb2, hmod⟩ : ∃ b1 < 5, ∃ b2 < 4, b1 % 7 = (d + b2) % 7 := by
    by_cases h4 : d ≤ 4
    · exact ⟨d, by omega, 0, by omega, by omega⟩
    · by_cases h5 : d = 5
      · exact ⟨0, by omega, 2, by omega, by omega⟩
      · exact ⟨0, by omega, 1, by omega, by omega⟩
  refine ⟨b1, by omega, b2, by omega, ?_⟩
  congr 1
  obtain ⟨hl1, ht1⟩ := tau2_8_iter_take7_last p1 h1len b1
  obtain ⟨hl2, ht2⟩ := tau2_8_iter_take7_last p2 h2len b2
  have hlen_a : ((tau2L 8)^[b1] p1).length = 8 := tau2L_iter_length (by omega) h1len b1
  have hlen_b : ((tau2L 8)^[b2] p2).length = 8 := tau2L_iter_length (by omega) h2len b2
  have htake_eq : ((tau2L 8)^[b1] p1).take 7 = ((tau2L 8)^[b2] p2).take 7 := by
    rw [ht1, ht2, ← hr', List.rotate_rotate,
        list_rotate_mod (p1.take 7) b1, list_rotate_mod (p1.take 7) (d + b2), h1t, hmod]
  apply List.ext_getElem
  · omega
  · intro i h1 h2
    by_cases hi7 : i < 7
    · have := congrArg (fun l => l.getD i 0) htake_eq
      rw [getD_eq_getElem_bridge _ _ (by simp [hlen_a]; omega),
          getD_eq_getElem_bridge _ _ (by simp [hlen_b]; omega),
          List.getElem_take, List.getElem_take] at this
      exact this
    · have hi : i = 7 := by omega
      subst hi
      have h7 := hl1.trans (hlast'.trans hl2.symm)
      rw [getD_eq_getElem_bridge _ _ h1, getD_eq_getElem_bridge _ _ h2] at h7
      exact h7

def RealizedBy8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L) (idx : ℕ) (w : List ℕ)
    (r : ℕ × List ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length) (nu : List ℕ) (j : ℕ),
    i < idx ∧ j < 5 ∧ 5 ≤ (L[i]'hi).length ∧
    r = rawRow8 nu j ∧
    (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (compose8 nu (rowTmpl8.getD j [])) w

theorem not_rowEquiv8_of_realized_lt {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i1 i2 : ℕ} (hi1 : i1 < L.length) (hi2 : i2 < L.length) (hlt : i1 < i2)
    {w nu1 nu2 : List ℕ} {j1 j2 : ℕ} (hj1 : j1 < 5) (hj2 : j2 < 5)
    (hsz1 : 5 ≤ (L[i1]'hi1).length) (hsz2 : 4 ≤ (L[i2]'hi2).length)
    (h1 : (((L[i1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 8) : List ℕ) =
      applyP (compose8 nu1 (rowTmpl8.getD j1 [])) w)
    (h2 : (((L[i2]'hi2).head (hL.pieces_ne _ (List.getElem_mem hi2)) : Vtx 8) : List ℕ) =
      applyP (compose8 nu2 (rowTmpl8.getD j2 [])) w) :
    ¬ rowEquiv8 (rawRow8 nu1 j1) (rawRow8 nu2 j2) := by
  intro heq
  have hl1 := cellRows8_length nu1 j1 hj1
  have hl2 := cellRows8_length nu2 j2 hj2
  obtain ⟨b1, hb1, b2, hb2, hbeq⟩ := block_eq_of_rowEquiv8 (w := w) hl1 hl2 hsz1 hsz2 heq
  apply mc_distinct_not_rot hL hi1 hi2 hb1 hb2 (Or.inl hlt)
  rw [mc_block_applyP (by omega) hL hi1 hb1 hl1 h1,
      mc_block_applyP (by omega) hL hi2 hb2 hl2 h2, hbeq]

theorem rowTmpl8_lt : ∀ j : Fin 5, ∀ x ∈ rowTmpl8.getD j.val [], x < 8 := by
  intro j
  exact fun x hx => isPerm8_mem_lt (rowTmpl8_elem_perm j.val j.isLt) hx

theorem rowTmpl8_step_nu {nu : List ℕ} {sz : ℕ} {rt1 rt2 : List ℕ}
    (hrt1 : rt1.length = 8) (hstep : pnext8 sz f0 rt1 = rt2) :
    pnext8 sz f0 (compose8 nu rt1) = compose8 nu rt2 := by
  rw [← hstep, pnext8_eq sz f0 _ (by rw [compose8_length, hrt1]), pnext8_eq sz f0 _ hrt1]
  have heq : compose8 nu rt1 = applyP rt1 nu := rfl
  rw [heq, ← applyP_pNext f0 rt1 nu hrt1 (by omega)]
  rfl

theorem step_row_nu8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 1 < L.length) {w nu : List ℕ}
    {j : Fin 5} {rt2 : List ℕ}
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
      applyP (compose8 nu (rowTmpl8.getD j.val [])) w)
    (hraw : (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (pnext8 (L[i]'(by omega)).length f0 id8)
        (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ))
    (hstep : pnext8 (L[i]'(by omega)).length f0 (rowTmpl8.getD j.val []) = rt2) :
    (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
      applyP (compose8 nu rt2) w := by
  rw [hraw, hhead, pnext8_applyP _ f0 (cellRows8_length nu j.val j.isLt),
      rowTmpl8_step_nu (rowTmpl8_length j) hstep]

theorem compose8_g_rt0 (nu m : List ℕ) (hm : isPerm8 m = true) :
    compose8 nu (compose8 m (rowTmpl8.getD 0 [])) =
      compose8 (compose8 nu m) (rowTmpl8.getD 0 []) := by
  have hml := isPerm8_length hm
  exact (compose8_assoc (fun x hx => by rw [hml]; exact rowTmpl8_lt ⟨0, by omega⟩ x hx)).symm

theorem realize_cell8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {idx count : ℕ} (hc3 : 3 ≤ count) (hc5 : count ≤ 5)
    (hidx : idx + count ≤ L.length) {w nu : List ℕ}
    (hhead : (((L[idx]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
      applyP (compose8 nu (rowTmpl8.getD 0 [])) w)
    (h0 : (L[idx]'(by omega)).length = 5)
    (hz : ∀ j (_hj1 : 1 ≤ j) (hj2 : j < count), (L[idx + j]'(by omega)).length = 7) :
    ∀ j (hj : j < count),
      (((L[idx + j]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
        applyP (compose8 nu (rowTmpl8.getD j [])) w := by
  have h1 : (((L[idx + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
      applyP (compose8 nu (rowTmpl8.getD 1 [])) w := by
    have hs := (slink3_2_0_0_8 hL (i := idx) (by omega) h0 (hz 1 (by omega) (by omega)) (hz 2 (by omega) (by omega))).1
    exact step_row_nu8 hL (i := idx) (by omega) (j := ⟨0, by omega⟩) hhead (by rwa [h0]) (by rw [h0]; exact rowTmpl8_step_0)
  have h2 : (((L[idx + 2]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
      applyP (compose8 nu (rowTmpl8.getD 2 [])) w := by
    have hs := slink3_0_0_8 hL (i := idx + 1) (by omega) (hz 1 (by omega) (by omega)) (hz 2 (by omega) (by omega))
    exact step_row_nu8 hL (i := idx + 1) (by omega) (j := ⟨1, by omega⟩) h1
      (by rw [hz 1 (by omega) (by omega)]; exact hs) (by rw [hz 1 (by omega) (by omega)]; exact rowTmpl8_step_1)
  have h3_of : ∀ (hj : 3 < count),
      (((L[idx + 3]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
        applyP (compose8 nu (rowTmpl8.getD 3 [])) w := by
    intro hj
    have hs := slink3_0_0_8 hL (i := idx + 2) (by omega) (hz 2 (by omega) (by omega)) (hz 3 (by omega) hj)
    exact step_row_nu8 hL (i := idx + 2) (by omega) (j := ⟨2, by omega⟩) h2
      (by rw [hz 2 (by omega) (by omega)]; exact hs) (by rw [hz 2 (by omega) (by omega)]; exact rowTmpl8_step_2)
  intro j hj
  match j with
  | 0 => simpa using hhead
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3_of hj
  | 4 =>
    have hs := slink3_0_0_8 hL (i := idx + 3) (by omega) (hz 3 (by omega) (by omega)) (hz 4 (by omega) hj)
    exact step_row_nu8 hL (i := idx + 3) (by omega) (j := ⟨3, by omega⟩) (h3_of (by omega))
      (by rw [hz 3 (by omega) (by omega)]; exact hs) (by rw [hz 3 (by omega) (by omega)]; exact rowTmpl8_step_3)
  | _ + 5 => omega

theorem applyP_r0_inv_eq_8 {w0 : List ℕ} (hlen : w0.length = 8) :
    applyP (compose8 id8 (rowTmpl8.getD 0 [])) (applyP r0Inv8 w0) = w0 := by
  rw [compose8_id8_left _ (rowTmpl8_lt ⟨0, by omega⟩),
      ← applyP_compP _ _ _ (fun x hx => by
        change x ∈ rowTmpl8.getD 0 [] at hx
        rw [show r0Inv8.length = 8 by rfl]
        exact rowTmpl8_lt ⟨0, by omega⟩ x hx)]
  change applyP (compose8 (rowTmpl8.getD 0 []) r0Inv8) w0 = w0
  rw [compose8_r0_r0Inv8, id8_eq_range, applyP_range_eq hlen]

/-- Line 2 score for `n = 8`: `47 * M.sum - 21 * M.length`. -/
def score8_21_47 (M : List ℕ) : ℤ :=
  47 * (M.sum : ℤ) - 21 * (M.length : ℤ)

theorem score8_append (A B : List ℕ) : score8_21_47 (A ++ B) = score8_21_47 A + score8_21_47 B := by
  unfold score8_21_47
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  ring

def tokenDefs8 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, endC => 2 :: List.replicate (4 - endC) 0
  | n + 2, endC => 2 :: List.replicate 4 0 ++ tokenDefs8 (n + 1) endC

theorem tokenDefs8_length (ell endC : ℕ) (hell : 1 ≤ ell) (hend : endC ≤ 4) :
    (tokenDefs8 ell endC).length = 5 * ell - endC := by
  induction ell with
  | zero => omega
  | succ ell ih =>
    cases ell with
    | zero => simp [tokenDefs8]; omega
    | succ ell =>
      change ((2 :: List.replicate 4 0) ++ tokenDefs8 (ell + 1) endC).length = _
      rw [List.length_append, ih (by omega)]
      simp; omega

theorem score8_tokenDefs8 (ell endC : ℕ) (hell : 1 ≤ ell) (hend : endC ≤ 4) :
    score8_21_47 (tokenDefs8 ell endC) = 21 * (endC : ℤ) - 11 * (ell : ℤ) := by
  induction ell with
  | zero => omega
  | succ ell ih =>
    cases ell with
    | zero =>
      simp only [tokenDefs8, score8_21_47, List.sum_cons, List.sum_replicate, smul_eq_mul,
        mul_zero, List.length_cons, List.length_replicate, Nat.add_zero]
      push_cast [Nat.cast_sub hend]
      ring
    | succ ell =>
      change score8_21_47 ((2 :: List.replicate 4 0) ++ tokenDefs8 (ell + 1) endC) = _
      rw [score8_append, ih (by omega)]
      simp only [score8_21_47, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_zero,
        List.length_cons, List.length_replicate, Nat.add_zero]
      push_cast
      ring

/-! ## Section 4: Exact `N8SandwichedLine2Opt`, `SoundN8Line2DFA`, & Headline Bridge Theorem -/

/-- Exact Line 2 sandwiched predicate for `n = 8` (`S(8) ≥ 46,134`), matching
`N8TheoremDBridge.N8SandwichedLine2Opt` without importing `N8TheoremDBridge`. -/
def N8SandwichedLine2Opt : Prop :=
  ∀ (L : List (List (Hunter.Vtx 8))) (R W R' : List ℕ),
    SuperpermLowerBounds.IsModelChain 8 L →
    (∃ pre post, SuperpermLowerBounds.modelDeficits 8 L = pre ++ (R ++ W ++ R') ++ post) →
    1 ≤ R.length → R.length ≤ 5 →
    1 ≤ R'.length → R'.length ≤ 5 →
    (∀ z ∈ R, z = 0) → (∀ z ∈ R', z = 0) →
    SuperpermLowerBounds.ChainC.UnitRule (R ++ W ++ R') →
    (∀ pre' y Z post', SuperpermLowerBounds.modelDeficits 8 L = pre' ++ y :: Z ++ post' →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5) →
    SuperpermLowerBounds.ChainC.IsWindow W →
    21 * (R ++ W ++ R').length ≤ 47 * (R ++ W ++ R').sum + 321

/-- Collision-freeness of `newBlks` against previously used symbolic block permutations `used`. -/
def BlocksFree8 (used newBlks : List (List ℕ)) : Prop :=
  ∀ a ∈ used, ∀ b ∈ newBlks, ¬ (a ~r b)

/-- General plug-and-play dual-certified, collision-sound `n = 8` Line 2 automaton (`SoundN8Line2DFA`).
Supports arbitrary `d ∈ {0..6}` and seam `j ∈ Fin 6` transitions (including compressed quotient DFAs,
suffix-trie CEGAR automata, macro-expanded DAGs, and `R21-D01` certificates), without requiring
unsound resets on `d ≥ 3` or `trunc3`/`trunc4` (which cannot reset when `pot > 36`). -/
structure SoundN8Line2DFA where
  numStates : ℕ
  pot : ℕ → ℕ
  start : ℕ
  hstart_lt : start < numStates
  hstart_pot : 21 ≤ pot start
  hMax : ∀ u, u < numStates → pot u ≤ 321
  /-- Transition on placing a piece of deficit `d ∈ {0..6}` after seam `j : Fin 6`
      (`none` = collision-forbidden or rule-forbidden). -/
  trans : ℕ → Fin 7 → Fin 6 → Option ℕ
  /-- Dual inequality on every enabled transition: `pot u + 21 ≤ pot v + 47 * d`. -/
  hDual : ∀ u (d : Fin 7) (j : Fin 6) v,
    u < numStates → trans u d j = some v →
    v < numStates ∧ pot u + 21 ≤ pot v + 47 * d.val
  /-- Soundness invariant connecting automaton state `u` to the symbolic chain state
      `(π, lastSz, zrun, needGe2, used)`. -/
  inv : ℕ → List ℕ → ℕ → ℕ → Bool → List (List ℕ) → Prop
  hInv_start : inv start id8 7 1 false (pieceBlocks8 id8 7)
  /-- Collision/rule soundness: any valid next piece `(d, j)` obeying `zrun ≤ 5`, `UnitRule`,
      and `BlocksFree8 used (pieceBlocks8 π' (7 - d))` must be enabled and preserve `inv`
      on some subset `used' ⊆ used ++ newBlks`. -/
  hStep : ∀ u π lastSz zrun needGe2 used (d : Fin 7) (j : Fin 6),
    u < numStates →
    inv u π lastSz zrun needGe2 used →
    (d.val = 0 → zrun < 5) →
    (needGe2 = true → 2 ≤ d.val) →
    let π' := pnext8 lastSz j π
    let newBlks := pieceBlocks8 π' (7 - d.val)
    BlocksFree8 used newBlks →
    ∃ v, trans u d j = some v ∧
      ∃ used', (∀ b ∈ used', b ∈ used ++ newBlks) ∧
        inv v π' (7 - d.val) (if d.val = 0 then zrun + 1 else 0)
          (decide (0 < zrun ∧ d.val = 1)) used'

/-- Realization predicate for symbolic blocks in `L'` up to piece index `idx`. -/
def BlockRealizedBy (L : List (List (Vtx 8))) (idx : ℕ) (w0 : List ℕ)
    (b : List ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < (L[i]'hi).length),
    i < idx ∧ (((L[i]'hi)[j]'hj : Vtx 8) : List ℕ) = applyP b w0

theorem blockRealizedBy_mono {L : List (List (Vtx 8))}
    {idx idx' : ℕ} {w0 b : List ℕ} (hle : idx ≤ idx') (h : BlockRealizedBy L idx w0 b) :
    BlockRealizedBy L idx' w0 b := by
  obtain ⟨i, hi, j, hj, hlt, heq⟩ := h
  exact ⟨i, hi, j, hj, Nat.lt_of_lt_of_le hlt hle, heq⟩

theorem take_succ_eq_append (M : List ℕ) {i : ℕ} (hi : i < M.length) :
    M.take (i + 1) = M.take i ++ [M[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

theorem take_succ_sum (M : List ℕ) {i : ℕ} (hi : i < M.length) :
    (M.take (i + 1)).sum = (M.take i).sum + M[i]'hi := by
  rw [take_succ_eq_append M hi, List.sum_append, List.sum_singleton]

/-- **Core Line 2 Bridge Theorem**: ANY `SoundN8Line2DFA` proves `N8SandwichedLine2Opt`! -/
theorem n8_line2_opt_of_sound_dfa (A : SoundN8Line2DFA) : N8SandwichedLine2Opt := by
  intro L R W R' hL hsub hR1 hR5 hR'1 hR'5 hzR hzR' hU hrunR hW
  set M := R ++ W ++ R' with hM_def
  obtain ⟨pre, post, hsub_eq⟩ := hsub
  set L' := (L.drop pre.length).take M.length
  have hL' : IsModelChain 8 L' := isModelChain_slice hL pre.length M.length
  have hdef' : modelDeficits 8 L' = M := modelDeficits_slice L hsub_eq
  have hlen_eq : L'.length = M.length := by
    have := congrArg List.length hdef'
    simpa [modelDeficits] using this
  have hrunR' : ∀ pre' y Z post', M = pre' ++ y :: Z ++ post' →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5 := by
    intro pre' y Z post' hsp hZ hy
    apply hrunR (pre ++ pre') y Z (post' ++ post)
    · rw [hsub_eq, hsp]; simp [List.append_assoc]
    · exact hZ
    · exact hy
  have hM_pos : 0 < M.length := by
    rw [hM_def]; simp only [List.length_append]; omega
  have hL'_pos : 0 < L'.length := by omega
  have hdef_at : ∀ i (hi : i < L'.length), 7 - (L'[i]'hi).length = M[i]'(by omega) := by
    intro i hi
    have h1 := congrArg (fun l => l.getD i 0) hdef'
    simp only [modelDeficits] at h1
    rw [getD_eq_getElem_bridge _ _ (by simp; exact hi),
        getD_eq_getElem_bridge _ _ (by omega)] at h1
    simpa using h1
  have hM_le6 : ∀ i (hi : i < M.length), M[i]'hi ≤ 6 := by
    intro i hi
    have hiL : i < L'.length := by omega
    have hne := hL'.pieces_ne _ (List.getElem_mem hiL)
    have hpos := List.length_pos_iff.mpr hne
    have hle := hL'.size_le _ (List.getElem_mem hiL)
    have hd := hdef_at i hiL
    omega
  have hM0 : M[0]'hM_pos = 0 := by
    have heq : M[0]'hM_pos = (R ++ W ++ R')[0]'(by rw [← hM_def]; exact hM_pos) := by simp [hM_def]
    rw [heq, List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
    exact hzR _ (List.getElem_mem _)
  have hL0_len : (L'[0]'hL'_pos).length = 7 := by
    have hd := hdef_at 0 hL'_pos
    have hle := hL'.size_le _ (List.getElem_mem hL'_pos)
    rw [hM0] at hd; omega
  set w0 : List ℕ := (((L'[0]'hL'_pos).head (hL'.pieces_ne _ (List.getElem_mem hL'_pos)) : Vtx 8) : List ℕ)
  have hw0_head : (((L'[0]'hL'_pos).head (hL'.pieces_ne _ (List.getElem_mem hL'_pos)) : Vtx 8) : List ℕ) =
      applyP id8 w0 := by
    rw [id8_eq_range, applyP_range_eq ((L'[0]'hL'_pos).head _).2.length]
  obtain ⟨w_first, Wrest, hW_eq, hw_first_pos⟩ := hW.first_partial
  -- Inductive step invariant over prefixes `M.take (k + 1)` (`k < M.length`)
  have hInvLoop : ∀ k (hk : k < M.length),
      ∃ (u : ℕ) (π : List ℕ) (zrun : ℕ) (needGe2 : Bool) (used : List (List ℕ)),
        u < A.numStates ∧
        π.length = 8 ∧
        (((L'[k]'(by omega)).head (hL'.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) = applyP π w0 ∧
        A.inv u π (L'[k]'(by omega)).length zrun needGe2 used ∧
        (∀ b ∈ used, BlockRealizedBy L' (k + 1) w0 b) ∧
        (∃ pref, M.take (k + 1) = pref ++ List.replicate zrun 0 ∧
          (pref = [] ∨ ∃ pref' y, pref = pref' ++ [y] ∧ 0 < y)) ∧
        (needGe2 = true → ∃ pref, M.take (k + 1) = pref ++ [0, 1]) ∧
        21 * (k + 1) ≤ A.pot u + 47 * (M.take (k + 1)).sum := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨A.start, id8, 1, false, pieceBlocks8 id8 7, A.hstart_lt, id8_len, hw0_head, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hL0_len] using A.hInv_start
      · intro b hb
        obtain ⟨j, hj, rfl⟩ := mem_pieceBlocks8 id8_len hb
        refine ⟨0, hL'_pos, j, by omega, by omega, ?_⟩
        exact mc_block_applyP (by omega) hL' hL'_pos (by omega) id8_len hw0_head
      · refine ⟨[], ?_, Or.inl rfl⟩
        rw [take_succ_eq_append M hM_pos]
        simp [hM0]
      · intro h; cases h
      · rw [take_succ_sum M hM_pos]
        simp [hM0]
        exact A.hstart_pot
    | succ k ih =>
      intro hk
      have hk0 : k < M.length := by omega
      obtain ⟨u, π, zrun, needGe2, used, hu, hπ_len, hhead_k, hinv_k, hreal_k, hzrun_k, hneed_k, hbound_k⟩ := ih hk0
      have hk_L : k + 1 < L'.length := by omega
      obtain ⟨j, hj_head⟩ := step_pnext8 hL' hk_L hπ_len hhead_k
      set dVal := M[k + 1]'hk
      have hd_le6 : dVal ≤ 6 := hM_le6 (k + 1) hk
      let dFin : Fin 7 := ⟨dVal, by omega⟩
      have hsz_next : (L'[k + 1]'hk_L).length = 7 - dFin.val := by
        have hd : 7 - (L'[k + 1]'hk_L).length = dFin.val := hdef_at (k + 1) hk_L
        have hle := hL'.size_le _ (List.getElem_mem hk_L)
        omega
      have hz_lt5 : dFin.val = 0 → zrun < 5 := by
        intro hd0
        obtain ⟨pref, htk, hpref⟩ := hzrun_k
        have htk1 : M.take (k + 2) = pref ++ List.replicate (zrun + 1) 0 := by
          rw [take_succ_eq_append M hk, htk, List.append_assoc]
          congr 1
          change List.replicate zrun 0 ++ [dVal] = List.replicate (zrun + 1) 0
          rw [show dVal = 0 from hd0, List.replicate_succ']
        rcases hpref with rfl | ⟨pref', y, rfl, hy⟩
        · simp only [List.nil_append] at htk1
          have hlen_z : zrun + 1 = k + 2 := by
            have := congrArg List.length htk1
            rw [List.length_take, List.length_replicate] at this
            omega
          have hlt_R : k + 1 < R.length := by
            by_contra hge
            have hR_lt : R.length < k + 2 := by omega
            have hM_len_eq : M.length = R.length + (Wrest.length + 1) + R'.length := by
              rw [hM_def, hW_eq]; simp; omega
            have hM_at_R : M[R.length]'(by omega) = w_first := by
              have h1 : M = R ++ (w_first :: Wrest ++ R') := by
                rw [hM_def, hW_eq]; simp [List.append_assoc]
              have hlt : R.length < (R ++ (w_first :: Wrest ++ R')).length := by rw [← h1]; omega
              have h2 : M[R.length]'(by omega) = (R ++ (w_first :: Wrest ++ R'))[R.length]'hlt := by
                simp only [h1]
              rw [h2, List.getElem_append_right (Nat.le_refl _)]
              simp
            have h0_at_R : M[R.length]'(by omega) = 0 := by
              have h1 : (M.take (k + 2))[R.length]'(by rw [List.length_take]; omega) = M[R.length]'(by omega) :=
                List.getElem_take
              rw [← h1]
              have h2 : (M.take (k + 2))[R.length]'(by rw [List.length_take]; omega) =
                  (List.replicate (zrun + 1) 0)[R.length]'(by rw [List.length_replicate]; omega) := by
                simp only [htk1]
              rw [h2, List.getElem_replicate]
            omega
          omega
        · have hM_sp : M = pref' ++ y :: List.replicate (zrun + 1) 0 ++ M.drop (k + 2) := by
            have := (List.take_append_drop (k + 2) M).symm
            rw [htk1] at this
            simpa [List.append_assoc] using this
          have hle5 := hrunR' pref' y (List.replicate (zrun + 1) 0) (M.drop (k + 2)) hM_sp
            (fun z hz => (List.mem_replicate.mp hz).2) hy
          simp only [List.length_replicate] at hle5
          omega
      have hge2 : needGe2 = true → 2 ≤ dFin.val := by
        intro hn
        obtain ⟨pref, htk⟩ := hneed_k hn
        have hM_sp : M = pref ++ 0 :: 1 :: dVal :: M.drop (k + 2) := by
          have htd := (List.take_append_drop (k + 2) M).symm
          rw [take_succ_eq_append M hk, htk] at htd
          simp only [List.append_assoc, List.cons_append, List.nil_append] at htd
          exact htd
        exact hU pref (M.drop (k + 2)) dVal hM_sp
      set π' := pnext8 (L'[k]'(by omega)).length j π
      have hπ'_len : π'.length = 8 := pnext8_len _ j hπ_len
      have hbf : BlocksFree8 used (pieceBlocks8 π' (7 - dFin.val)) := by
        intro a ha b hb hrot
        obtain ⟨i1, hi1, j1, hj1, hlt1, ha_eq⟩ := hreal_k a ha
        obtain ⟨j2, hj2, rfl⟩ := mem_pieceBlocks8 hπ'_len hb
        have hj2' : j2 < (L'[k + 1]'hk_L).length := by omega
        have hb_eq : (((L'[k + 1]'hk_L)[j2]'hj2' : Vtx 8) : List ℕ) = applyP ((tau2L 8)^[j2] π') w0 :=
          mc_block_applyP (by omega) hL' hk_L hj2' hπ'_len hj_head
        apply mc_distinct_not_rot hL' hi1 hk_L hj1 hj2' (Or.inl hlt1)
        rw [ha_eq, hb_eq]
        exact isRotated_applyP hrot
      obtain ⟨v, hv_tr, used', hused'_sub, hinv_v⟩ :=
        A.hStep u π (L'[k]'(by omega)).length zrun needGe2 used dFin j hu hinv_k hz_lt5 hge2 hbf
      obtain ⟨hv_lt, hv_dual⟩ := A.hDual u dFin j v hu hv_tr
      refine ⟨v, π', if dFin.val = 0 then zrun + 1 else 0, decide (0 < zrun ∧ dFin.val = 1), used',
        hv_lt, hπ'_len, hj_head, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hsz_next] using hinv_v
      · intro b hb
        have hm := hused'_sub b hb
        rw [List.mem_append] at hm
        rcases hm with hm1 | hm2
        · exact blockRealizedBy_mono (by omega) (hreal_k b hm1)
        · obtain ⟨j2, hj2, rfl⟩ := mem_pieceBlocks8 hπ'_len hm2
          have hj2' : j2 < (L'[k + 1]'hk_L).length := by omega
          exact ⟨k + 1, hk_L, j2, hj2', by omega,
            mc_block_applyP (by omega) hL' hk_L hj2' hπ'_len hj_head⟩
      · by_cases hd0 : dFin.val = 0
        · simp only [hd0, ↓reduceIte]
          obtain ⟨pref, htk, hpref⟩ := hzrun_k
          refine ⟨pref, ?_, hpref⟩
          rw [take_succ_eq_append M hk, htk, List.append_assoc]
          congr 1
          change List.replicate zrun 0 ++ [dVal] = List.replicate (zrun + 1) 0
          rw [show dVal = 0 from hd0, List.replicate_succ']
        · simp only [hd0, ↓reduceIte]
          have hd_pos : 0 < dVal := Nat.pos_of_ne_zero hd0
          refine ⟨M.take (k + 2), by simp, Or.inr ⟨M.take (k + 1), dVal, take_succ_eq_append M hk, hd_pos⟩⟩
      · intro hdec
        have ⟨hzpos, hd1⟩ := of_decide_eq_true hdec
        obtain ⟨pref, htk, _⟩ := hzrun_k
        refine ⟨pref ++ List.replicate (zrun - 1) 0, ?_⟩
        rw [take_succ_eq_append M hk, htk]
        have hrep : List.replicate zrun 0 = List.replicate (zrun - 1) 0 ++ [0] := by
          conv_lhs => rw [show zrun = (zrun - 1) + 1 by omega, List.replicate_succ']
        rw [hrep, show M[k + 1]'hk = 1 from hd1]
        simp [List.append_assoc]
      · rw [take_succ_sum M hk]
        change 21 * (k + 1 + 1) ≤ A.pot v + 47 * ((M.take (k + 1)).sum + dFin.val)
        omega
  obtain ⟨u, _, _, _, _, hu, _, _, _, _, _, _, hbound⟩ := hInvLoop (M.length - 1) (by omega)
  have hlen1 : M.length - 1 + 1 = M.length := by omega
  rw [hlen1, List.take_length] at hbound
  have hmax := A.hMax u hu
  omega

/-- Exact-signature wrapper matching `N8TheoremDBridge.N8SandwichedLine2Opt`. -/
theorem n8_line2_opt_sound_of_dfa (A : SoundN8Line2DFA)
    (L : List (List (Hunter.Vtx 8))) (R W R' : List ℕ)
    (hL : SuperpermLowerBounds.IsModelChain 8 L)
    (hsub : ∃ pre post, SuperpermLowerBounds.modelDeficits 8 L = pre ++ (R ++ W ++ R') ++ post)
    (hR1 : 1 ≤ R.length) (hR5 : R.length ≤ 5)
    (hR'1 : 1 ≤ R'.length) (hR'5 : R'.length ≤ 5)
    (hzR : ∀ z ∈ R, z = 0) (hzR' : ∀ z ∈ R', z = 0)
    (hU : SuperpermLowerBounds.ChainC.UnitRule (R ++ W ++ R'))
    (hrunR : ∀ pre' y Z post', SuperpermLowerBounds.modelDeficits 8 L = pre' ++ y :: Z ++ post' →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5)
    (hW : SuperpermLowerBounds.ChainC.IsWindow W) :
    21 * (R ++ W ++ R').length ≤ 47 * (R ++ W ++ R').sum + 321 :=
  n8_line2_opt_of_sound_dfa A L R W R' hL hsub hR1 hR5 hR'1 hR'5 hzR hzR' hU hrunR hW

end Superperm.SmallN.N8ModelBridge
