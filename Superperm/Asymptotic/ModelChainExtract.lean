import Superperm.Asymptotic.ModelChainMacro
import Superperm.Asymptotic.Branch1Potential
import LowerBounds.SModel

/-!
# Macro-Cell Extraction and Exact All-`m` Base Collisions on `IsSymChain`

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

Bridges `SModelDef.IsModelChain (3 * m + 1) L` (and `S.IsWChain`) to:
1. `IsSymChain (s + 1) L`: zero-indexed (`{0..s}`) word chains with bijection relabelling
   (`IsSymChain.map_bij`, `IsSymChain.align_head`).
2. `cell_extract_0`, `cell_extract_1`, `cell_extract_e`:
   exact macro-cell step theorems (for ALL `m ≥ 4`, `s = 3 * m`, `k = s + 1`):
   - A `0`-cell `[2, 0^{s-3}]` followed by a piece `Q` with `Q.length > 2` maps start word
     `t0Word s` via `gPerm s` identically to `Q.head`.
   - A `1`-cell `[2, 0^{s-4}]` followed by a piece `Q` with `Q.length > 3` maps start word
     `t0Word s` via `gPerm s ∘ hPerm s` identically to `Q.head`.
   - An `e`-cell `[2, 0^{s-3-e}]` (`e ≤ s - 5`) followed by `Q` with `Q.length > e + 2` maps
     `t0Word s` via `gPerm s ∘ hPow s e` identically to `Q.head`.
3. **Exact all-`m` (`m ≥ 4`) forbidden macro-cell sequences**:
   - `forbid_zero_2m`: no `0^{2m}` followed by any piece `Q` with `Q.length > 2`.
   - `forbid_1_zero_2m`: no `1, 0^{2m-1}` followed by any piece `Q` with `Q.length > 2`.
   - `forbid_2bb2`: no `0, 1, 0^{2m-2}, 1, 0^{2m-2}, 1, 0` followed by any piece `Q` with `Q.length > 2`.
-/

namespace Superperm.Asymptotic.ModelChainExtract

open SuperpermLowerBounds SuperpermLowerBounds.S Superperm.Asymptotic.ModelChainMacro

/-! ## 1. Zero-Indexed Symbol Chains (`{0..k-1}`) -/

def Perm0 (k : ℕ) (w : List ℕ) : Prop :=
  w.Nodup ∧ w.length = k ∧ ∀ a, a ∈ w ↔ a < k

theorem Perm0.map_succ {k : ℕ} {w : List ℕ} (h : Perm0 k w) : PermW k (w.map (· + 1)) := by
  refine ⟨List.Nodup.map (fun _ _ e => by omega) h.1, by simp [h.2.1], fun a => ?_⟩
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; have := (h.2.2 x).mp hx; omega
  · intro ⟨h1, h2⟩; exact ⟨a - 1, (h.2.2 (a - 1)).mpr (by omega), by omega⟩

theorem PermW.map_pred {k : ℕ} {w : List ℕ} (h : PermW k w) : Perm0 k (w.map (· - 1)) := by
  refine ⟨?_, by simp [h.2.1], fun a => ?_⟩
  · apply List.Nodup.map_on _ h.1
    intro x hx y hy hxy
    have hx' := (h.2.2 x).mp hx
    have hy' := (h.2.2 y).mp hy
    omega
  · simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; have := (h.2.2 x).mp hx; omega
    · intro ha; exact ⟨a + 1, (h.2.2 (a + 1)).mpr (by omega), by omega⟩

theorem Perm0.rotate {k : ℕ} {w : List ℕ} (h : Perm0 k w) (n : ℕ) : Perm0 k (w.rotate n) :=
  ⟨List.nodup_rotate.mpr h.1, by rw [List.length_rotate]; exact h.2.1,
    fun a => by rw [List.mem_rotate]; exact h.2.2 a⟩

theorem t0Word_perm0 {s : ℕ} (hs : 3 ≤ s) : Perm0 (s + 1) (t0Word s) := by
  unfold t0Word
  refine ⟨?_, by simp; omega, fun a => ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_range', by decide, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_range'_1] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    omega
  · simp only [List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem isRotated_map_iff {α β : Type} {f : α → β} (hf : Function.Injective f)
    {u v : List α} : u.map f ~r v.map f ↔ u ~r v := by
  constructor
  · rintro ⟨n, hn⟩
    rw [← List.map_rotate] at hn
    exact ⟨n, List.map_injective_iff.mpr hf hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← List.map_rotate, hn]⟩

theorem isRotated_map_on_iff {f : ℕ → ℕ} {S : ℕ → Prop} {u v : List ℕ}
    (hu : ∀ x ∈ u, S x) (hv : ∀ x ∈ v, S x)
    (hinj : ∀ x y, S x → S y → f x = f y → x = y) :
    u.map f ~r v.map f ↔ u ~r v := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← List.map_rotate] at hn
    have hlen : (u.rotate n).length = v.length := by
      have := congrArg List.length hn; simpa using this
    apply List.ext_getElem hlen
    intro i h1 h2
    have hi := congrArg (fun l => l[i]?) hn
    simp only [List.getElem?_eq_getElem (by simpa using h1 : i < ((u.rotate n).map f).length),
      List.getElem?_eq_getElem (by simpa using h2 : i < (v.map f).length),
      List.getElem_map, Option.some.injEq] at hi
    exact hinj _ _ (hu _ (List.mem_rotate.mp (List.getElem_mem h1))) (hv _ (List.getElem_mem h2)) hi
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← List.map_rotate, hn]⟩

structure IsSymChain (k : ℕ) (L : List (List (List ℕ))) : Prop where
  words : ∀ P ∈ L, ∀ w ∈ P, Perm0 k w
  pieces_ne : ∀ P ∈ L, P ≠ []
  size_le : ∀ P ∈ L, P.length ≤ k - 1
  doors : ∀ P ∈ L, List.IsChain (WLink k 2) P
  seams : List.IsChain (SeamRel k) L
  classes : List.Pairwise (fun u v => ¬ u ~r v) L.flatten

theorem isSymChain_of_isWChain {k : ℕ} {L : List (List (List ℕ))} (h : IsWChain k L) :
    IsSymChain k (L.map (List.map (List.map (· - 1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP w hw
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    exact PermW.map_pred (h.words P0 hP0 w0 hw0)
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    simpa using h.pieces_ne P0 hP0
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    simpa using h.size_le P0 hP0
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    rw [List.isChain_map]
    exact (h.doors P0 hP0).imp (fun _ _ hab => hab.map _)
  · rw [List.isChain_map]
    refine h.seams.imp fun P Q hPQ hP hQ => ?_
    have hP0 : P ≠ [] := by simpa using hP
    have hQ0 : Q ≠ [] := by simpa using hQ
    rw [List.getLast_map, List.head_map]
    exact (hPQ hP0 hQ0).map _
  · rw [← List.map_flatten, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ h.classes
    intro a b ha hb hab hrot
    have haP := mem_flatten_perm h ha
    have hbP := mem_flatten_perm h hb
    apply hab
    exact (isRotated_map_on_iff
      (fun x hx => (haP.2.2 x).mp hx) (fun x hx => (hbP.2.2 x).mp hx)
      (fun x y hx hy hxy => by omega)).mp hrot

theorem isSymChain_to_isWChain {k : ℕ} {L : List (List (List ℕ))} (h : IsSymChain k L) :
    IsWChain k (L.map (List.map (List.map (· + 1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP w hw
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    exact (h.words P0 hP0 w0 hw0).map_succ
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    simpa using h.pieces_ne P0 hP0
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    simpa using h.size_le P0 hP0
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    rw [List.isChain_map]
    exact (h.doors P0 hP0).imp (fun _ _ hab => hab.map _)
  · rw [List.isChain_map]
    refine h.seams.imp fun P Q hPQ hP hQ => ?_
    have hP0 : P ≠ [] := by simpa using hP
    have hQ0 : Q ≠ [] := by simpa using hQ
    rw [List.getLast_map, List.head_map]
    exact (hPQ hP0 hQ0).map _
  · rw [← List.map_flatten, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ h.classes
    intro a b _ _ hab hrot
    exact hab ((isRotated_map_iff (fun _ _ e => by omega)).mp hrot)

theorem IsSymChain.infix {k : ℕ} {L L' : List (List (List ℕ))} (h : IsSymChain k L)
    (hi : L' <:+: L) : IsSymChain k L' :=
  ⟨fun P hP => h.words P (hi.subset hP), fun P hP => h.pieces_ne P (hi.subset hP),
    fun P hP => h.size_le P (hi.subset hP), fun P hP => h.doors P (hi.subset hP),
    h.seams.infix hi, h.classes.sublist (List.Sublist.flatten hi.sublist)⟩

theorem IsSymChain.map_bij {k : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ x < k, f x < k ∧ g (f x) = x)
    (hg : ∀ y < k, g y < k ∧ f (g y) = y)
    {L : List (List (List ℕ))} (h : IsSymChain k L) :
    IsSymChain k (L.map (List.map (List.map f))) := by
  have hperm : ∀ w, Perm0 k w → Perm0 k (w.map f) := by
    intro w hw
    refine ⟨?_, by simp [hw.2.1], fun b => ?_⟩
    · apply List.Nodup.map_on _ hw.1
      intro x hx y hy hxy
      have hx' := (hf x ((hw.2.2 x).mp hx)).2
      have hy' := (hf y ((hw.2.2 y).mp hy)).2
      rw [← hx', hxy, hy']
    · simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (hf a ((hw.2.2 a).mp ha)).1
      · intro hb; exact ⟨g b, (hw.2.2 (g b)).mpr (hg b hb).1, (hg b hb).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP w hw
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    exact hperm w0 (h.words P0 hP0 w0 hw0)
  · intro P hP; obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP; simpa using h.pieces_ne P0 hP0
  · intro P hP; obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP; simpa using h.size_le P0 hP0
  · intro P hP; obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    rw [List.isChain_map]; exact (h.doors P0 hP0).imp (fun _ _ hab => hab.map _)
  · rw [List.isChain_map]
    refine h.seams.imp fun P Q hPQ hP hQ => ?_
    have hP0 : P ≠ [] := by simpa using hP
    have hQ0 : Q ≠ [] := by simpa using hQ
    rw [List.getLast_map, List.head_map]; exact (hPQ hP0 hQ0).map _
  · rw [← List.map_flatten, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ h.classes
    intro a b ha hb hab hrot
    obtain ⟨Pa, hPa, haP⟩ := List.mem_flatten.mp ha
    obtain ⟨Pb, hPb, hbP⟩ := List.mem_flatten.mp hb
    have hwa := h.words Pa hPa a haP
    have hwb := h.words Pb hPb b hbP
    apply hab
    exact (isRotated_map_on_iff
      (fun x hx => (hwa.2.2 x).mp hx) (fun x hx => (hwb.2.2 x).mp hx)
      (fun x y hx hy hxy => by rw [← (hf x hx).2, hxy, (hf y hy).2])).mp hrot

/-- Relabel any `IsSymChain k` so that a specified permutation word `v` becomes `t`. -/
theorem IsSymChain.align_word {k : ℕ} {v t : List ℕ} (hv : Perm0 k v) (ht : Perm0 k t)
    {L : List (List (List ℕ))} (h : IsSymChain k L) :
    ∃ f : ℕ → ℕ, v.map f = t ∧ IsSymChain k (L.map (List.map (List.map f))) := by
  let f : ℕ → ℕ := fun x => t.getD (v.idxOf x) 0
  let g : ℕ → ℕ := fun y => v.getD (t.idxOf y) 0
  have hf : ∀ x < k, f x < k ∧ g (f x) = x := by
    intro x hx
    have hxv : x ∈ v := (hv.2.2 x).mpr hx
    have hlt : v.idxOf x < v.length := List.idxOf_lt_length_of_mem hxv
    have hltt : v.idxOf x < t.length := by rw [ht.2.1, ← hv.2.1]; exact hlt
    have hfx : f x = t[v.idxOf x] := by
      simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltt]
    refine ⟨(ht.2.2 _).mp (by rw [hfx]; exact List.getElem_mem hltt), ?_⟩
    rw [hfx]
    have hidx : t.idxOf t[v.idxOf x] = v.idxOf x := ht.1.idxOf_getElem _ hltt
    simp [g, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  have hg : ∀ y < k, g y < k ∧ f (g y) = y := by
    intro y hy
    have hyt : y ∈ t := (ht.2.2 y).mpr hy
    have hlt : t.idxOf y < t.length := List.idxOf_lt_length_of_mem hyt
    have hltv : t.idxOf y < v.length := by rw [hv.2.1, ← ht.2.1]; exact hlt
    have hgy : g y = v[t.idxOf y] := by
      simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltv]
    refine ⟨(hv.2.2 _).mp (by rw [hgy]; exact List.getElem_mem hltv), ?_⟩
    rw [hgy]
    have hidx : v.idxOf v[t.idxOf y] = t.idxOf y := hv.1.idxOf_getElem _ hltv
    simp [f, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  refine ⟨f, ?_, h.map_bij hf hg⟩
  apply List.ext_getElem
  · rw [List.length_map, hv.2.1, ht.2.1]
  · intro i h1 h2
    have hiv : i < v.length := by simpa using h1
    simp only [List.getElem_map, f, hv.1.idxOf_getElem i hiv,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-! ## 2. Exact `DoorEq` & Seam Rigidity on `IsSymChain` -/

theorem doorW_map_succ {w : List ℕ} (hw : 2 ≤ w.length) :
    doorW (w.map (· + 1)) = (doorW w).map (· + 1) := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    cases t with
    | nil => simp at hw
    | cons b r =>
      change (r.map (· + 1)) ++ [b + 1, a + 1] = (r ++ [b, a]).map (· + 1)
      simp

theorem isChain_doorEq_of_sym {k : ℕ} (hk : 3 ≤ k) {P : List (List ℕ)}
    (hperm : ∀ u ∈ P, Perm0 k u) (hlink : List.IsChain (WLink k 2) P)
    (hpw : List.Pairwise (fun a b => ¬ a ~r b) P) :
    List.IsChain (DoorEq k) P := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v rest =>
      have ⟨huv, ht⟩ := List.isChain_cons_cons.mp hlink
      have ⟨hpu, hpt⟩ := List.pairwise_cons.mp hpw
      have hu := hperm u List.mem_cons_self
      have hv := hperm v (by simp)
      have hdoor_s : DoorEq k (u.map (· + 1)) (v.map (· + 1)) :=
        door_of_link hk hu.map_succ hv.map_succ (huv.map _)
          (fun hrot => hpu v List.mem_cons_self
            ((isRotated_map_iff (fun _ _ e => by omega)).mp hrot))
      have hd : DoorEq k u v := by
        unfold DoorEq at hdoor_s ⊢
        rw [← List.map_rotate, doorW_map_succ (by rw [List.length_rotate, hu.2.1]; omega)] at hdoor_s
        exact List.map_injective_iff.mpr (fun _ _ e => by omega) hdoor_s
      exact List.isChain_cons_cons.mpr ⟨hd,
        ih (fun w hw => hperm w (List.mem_cons_of_mem _ hw)) ht hpt⟩

theorem map_door_succ {k : ℕ} (hk : 2 ≤ k) {P : List (List ℕ)} (hp : ∀ u ∈ P, Perm0 k u)
    (hd : List.IsChain (DoorEq k) P) :
    List.IsChain (DoorEq k) (P.map (List.map (· + 1))) := by
  induction P with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y rest =>
      have ⟨hxy, ht⟩ := List.isChain_cons_cons.mp hd
      have hx := hp x List.mem_cons_self
      simp only [List.map_cons]
      refine List.isChain_cons_cons.mpr ⟨?_, ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) ht⟩
      unfold DoorEq at hxy ⊢
      rw [← List.map_rotate, doorW_map_succ (by rw [List.length_rotate, hx.2.1]; omega), hxy]

theorem full_run_next_bound_0 {k : ℕ} (hk : 5 ≤ k)
    {P0 Pr Q : List (List ℕ)} {U : List ℕ} {a c r : ℕ}
    (hU : U.length = k - 2) (hr1 : 1 ≤ r) (hr2 : r ≤ k - 2)
    (hP0ne : P0 ≠ []) (hP0head : P0.head hP0ne = U ++ [a, c])
    (hP0door : List.IsChain (DoorEq k) P0) (hP0len : P0.length = k - 1)
    (hPrne : Pr ≠ []) (hPrhead : Pr.head hPrne = U.rotate (r - 1) ++ [a, c])
    (hPrdoor : List.IsChain (DoorEq k) Pr) (hPrlen : Pr.length = k - 1)
    (hQne : Q ≠ []) (hQdoor : List.IsChain (DoorEq k) Q)
    (hpermP0 : ∀ u ∈ P0, Perm0 k u)
    (hpermPr : ∀ u ∈ Pr, Perm0 k u) (hpermQ : ∀ u ∈ Q, Perm0 k u)
    (hlink : WLink k 3 (Pr.getLast hPrne) (Q.head hQne))
    (hdisj0 : ∀ u ∈ P0, ∀ v ∈ Q, ¬ u ~r v)
    (hdisjr : ∀ u ∈ Pr, ∀ v ∈ Q, ¬ u ~r v) :
    Q.head hQne = U.rotate r ++ [a, c] ∨ Q.length ≤ k - 2 - r := by
  have hres := full_run_next_bound hk
    (P0 := P0.map (List.map (· + 1))) (Pr := Pr.map (List.map (· + 1)))
    (Q := Q.map (List.map (· + 1))) (U := U.map (· + 1)) (a := a + 1) (c := c + 1) (r := r)
    (by simp [hU]) hr1 hr2
    (by simpa using hP0ne) (by rw [List.head_map, hP0head]; simp)
    (map_door_succ (by omega) hpermP0 hP0door) (by simpa using hP0len)
    (by simpa using hPrne) (by rw [List.head_map, hPrhead]; simp [List.map_append, List.map_rotate])
    (map_door_succ (by omega) hpermPr hPrdoor) (by simpa using hPrlen)
    (by simpa using hQne) (map_door_succ (by omega) hpermQ hQdoor)
    (fun w hw => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact (hpermPr u hu).map_succ)
    (fun w hw => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact (hpermQ u hu).map_succ)
    (by rw [List.getLast_map, List.head_map]; exact hlink.map _)
    (fun u hu v hv => by
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
      obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
      exact fun hr => hdisj0 u0 hu0 v0 hv0 ((isRotated_map_iff (fun _ _ e => by omega)).mp hr))
    (fun u hu v hv => by
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
      obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
      exact fun hr => hdisjr u0 hu0 v0 hv0 ((isRotated_map_iff (fun _ _ e => by omega)).mp hr))
  rcases hres with h | hle
  · left
    rw [List.head_map] at h
    have h' : (Q.head hQne).map (· + 1) = (U.rotate r ++ [a, c]).map (· + 1) := by
      simpa [List.map_append, List.map_rotate] using h
    exact List.map_injective_iff.mpr (fun _ _ e => by omega) h'
  · right; simpa using hle

theorem cbaW_map_succ {w : List ℕ} (hw : 3 ≤ w.length) :
    cbaW (w.map (· + 1)) = (cbaW w).map (· + 1) := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    cases t with
    | nil => simp at hw
    | cons b r =>
      cases r with
      | nil => simp at hw
      | cons c s =>
        change (s.map (· + 1)) ++ [c + 1, b + 1, a + 1] = (s ++ [c, b, a]).map (· + 1)
        simp

theorem d2_to_full_run_is_cba_0 {k : ℕ} (hk : 5 ≤ k)
    {P F1 F2 : List (List ℕ)} {U : List ℕ} {a c : ℕ}
    (hU : U.length = k - 2)
    (hPne : P ≠ []) (hPhead : P.head hPne = U ++ [a, c])
    (hPdoor : List.IsChain (DoorEq k) P) (hPlen : P.length = k - 3)
    (hF1ne : F1 ≠ []) (hF1door : List.IsChain (DoorEq k) F1) (hF1len : F1.length = k - 1)
    (hF2ne : F2 ≠ []) (hF2door : List.IsChain (DoorEq k) F2) (hF2len : F2.length = k - 1)
    (hpermP : ∀ u ∈ P, Perm0 k u) (hpermF1 : ∀ u ∈ F1, Perm0 k u) (hpermF2 : ∀ u ∈ F2, Perm0 k u)
    (hlink1 : WLink k 3 (P.getLast hPne) (F1.head hF1ne))
    (hlink2 : WLink k 3 (F1.getLast hF1ne) (F2.head hF2ne))
    (hdisjP1 : ∀ u ∈ P, ∀ v ∈ F1, ¬ u ~r v)
    (hdisjP2 : ∀ u ∈ P, ∀ v ∈ F2, ¬ u ~r v)
    (hdisj12 : ∀ u ∈ F1, ∀ v ∈ F2, ¬ u ~r v) :
    F1.head hF1ne = cbaW ((P.getLast hPne).rotate (k - 1)) := by
  have hres := d2_to_full_run_is_cba hk
    (P := P.map (List.map (· + 1))) (F1 := F1.map (List.map (· + 1)))
    (F2 := F2.map (List.map (· + 1))) (U := U.map (· + 1)) (a := a + 1) (c := c + 1)
    (by simp [hU]) (by simpa using hPne) (by rw [List.head_map, hPhead]; simp)
    (map_door_succ (by omega) hpermP hPdoor) (by simpa using hPlen)
    (by simpa using hF1ne) (map_door_succ (by omega) hpermF1 hF1door) (by simpa using hF1len)
    (by simpa using hF2ne) (map_door_succ (by omega) hpermF2 hF2door) (by simpa using hF2len)
    (fun w hw => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact (hpermP u hu).map_succ)
    (fun w hw => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact (hpermF1 u hu).map_succ)
    (fun w hw => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact (hpermF2 u hu).map_succ)
    (by rw [List.getLast_map, List.head_map]; exact hlink1.map _)
    (by rw [List.getLast_map, List.head_map]; exact hlink2.map _)
    (fun u hu v hv => by
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
      exact fun hr => hdisjP1 u0 hu0 v0 hv0 ((isRotated_map_iff (fun _ _ e => by omega)).mp hr))
    (fun u hu v hv => by
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
      exact fun hr => hdisjP2 u0 hu0 v0 hv0 ((isRotated_map_iff (fun _ _ e => by omega)).mp hr))
    (fun u hu v hv => by
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
      exact fun hr => hdisj12 u0 hu0 v0 hv0 ((isRotated_map_iff (fun _ _ e => by omega)).mp hr))
  rw [List.head_map, List.getLast_map, ← List.map_rotate,
    cbaW_map_succ (by rw [List.length_rotate, (hpermP _ (List.getLast_mem hPne)).2.1]; omega)] at hres
  exact List.map_injective_iff.mpr (fun _ _ e => by omega) hres

/-! ## 3. Exact Macro-Cell Extraction (`0`-cell, `1`-cell, `e`-cell) -/

theorem t0Word_split {s : ℕ} (_hs : 9 ≤ s) :
    t0Word s = (List.range' 3 (s - 2) ++ [2]) ++ [1, 0] := by
  unfold t0Word; simp [List.append_assoc]

theorem cbaW_t0_exit {s : ℕ} (hs : 9 ≤ s) {P : List (List ℕ)}
    (hPne : P ≠ []) (hPhead : P.head hPne = t0Word s)
    (hPdoor : List.IsChain (DoorEq (s + 1)) P) (hPlen : P.length = s - 2) :
    cbaW ((P.getLast hPne).rotate s) = rowStart s 1 := by
  let U := List.range' 3 (s - 2) ++ [2]
  have hUlen : U.length = s - 1 := by simp [U]; omega
  have hB : (U ++ [1]).length = s := by simp [hUlen]; omega
  have hhead' : P.head hPne = (U ++ [1]) ++ [0] := by
    rw [hPhead, t0Word_split hs]; simp [U, List.append_assoc]
  have hlast := getLast_of_door_chain (by omega : 2 ≤ s + 1) hB hPne hhead' hPdoor
  rw [hPlen, show s - 2 - 1 = s - 3 by omega] at hlast
  have hUr : List.range' 3 (s - 2) = List.range' 3 (s - 3) ++ [s] := by
    have hstep : ∀ a n, List.range' a (n + 1) = List.range' a n ++ [a + n] := by
      intro a n; induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ, ih (a + 1), List.range'_succ]
        simp [Nat.add_assoc, Nat.add_comm 1 n]
    have h := hstep 3 (s - 3)
    rw [show s - 3 + 1 = s - 2 by omega, show 3 + (s - 3) = s by omega] at h
    exact h
  have hU_eq : U ++ [1] = List.range' 3 (s - 3) ++ [s, 2, 1] := by
    simp [U, hUr, List.append_assoc]
  have hrot : (U ++ [1]).rotate (s - 3) = [s, 2, 1] ++ List.range' 3 (s - 3) := by
    rw [hU_eq]
    exact rotate_append_len (List.range' 3 (s - 3)) [s, 2, 1] (by simp)
  rw [hrot] at hlast
  have hex : (P.getLast hPne).rotate s = 0 :: s :: 2 :: 1 :: List.range' 3 (s - 3) := by
    rw [hlast]
    have := exit_append (k := s + 1) (B := [s, 2, 1] ++ List.range' 3 (s - 3)) (c := 0) (by simp; omega)
    simpa [List.append_assoc] using this
  rw [hex, cbaW_cons3]
  unfold rowStart t1Pref
  simp [List.append_assoc]

/-- **Exact macro-cell extraction**: given a deficit-`2` piece `P0` starting at `t0Word s`,
followed by `r` (`2 ≤ r ≤ s - 3`) full pieces `F`, followed by a piece `Q` with `Q.length > s - 1 - r`:
1. Every full piece `F[j]` (`0 ≤ j < r`) starts at `rowStart s (j + 1)`.
2. `Q.head = (t1Pref s).rotate r ++ [s, 0]`. -/
theorem cell_extract_core {s r : ℕ} (hs : 9 ≤ s) (hr2 : 2 ≤ r) (hr_le : r ≤ s - 3)
    {P0 : List (List ℕ)} {F : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (P0 :: F ++ Q :: rest))
    (hP0head : ∃ hne, P0.head hne = t0Word s)
    (hP0len : P0.length = s - 2)
    (hFlen : F.length = r)
    (hFfull : ∀ G ∈ F, G.length = s)
    (hQbig : s - 1 - r < Q.length) :
    (∀ j (hj : j < r), ∃ hne : F[j]'(by omega) ≠ [], (F[j]'(by omega)).head hne = rowStart s (j + 1)) ∧
    ∃ hQne, Q.head hQne = (t1Pref s).rotate r ++ [s, 0] := by
  have hk5 : 5 ≤ s + 1 := by omega
  have hP0ne : P0 ≠ [] := hP0head.1
  have hP0h : P0.head hP0ne = t0Word s := hP0head.2
  have hP0perm : ∀ u ∈ P0, Perm0 (s + 1) u := hchain.words P0 (by simp)
  have hP0door : List.IsChain (DoorEq (s + 1)) P0 :=
    isChain_doorEq_of_sym (by omega) hP0perm (hchain.doors P0 (by simp))
      ((List.pairwise_append.mp (by simpa [List.flatten_cons] using hchain.classes)).1)
  -- Helper: pairwise disjointness of any two distinct pieces in `P0 :: F ++ Q :: rest`
  have hdisj_idx : ∀ (L : List (List (List ℕ))), IsSymChain (s + 1) L →
      ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      ∀ u ∈ L[i], ∀ v ∈ L[j], ¬ u ~r v := by
    intro L hL
    induction L with
    | nil => intro i _ hi; simp at hi
    | cons A t ih =>
      intro i j hi hj hij u hu v hv
      have hpw := List.pairwise_append.mp (by rw [← List.flatten_cons]; exact hL.classes)
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < t.length := by simpa using hj
          have hv' : v ∈ t.flatten := List.mem_flatten.mpr ⟨t[j'], List.getElem_mem hj', hv⟩
          exact hpw.2.2 u hu v hv'
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih (hL.infix ⟨[A], [], by simp⟩) i' j'
            (by simpa using hi) (by simpa using hj) (by omega) u hu v hv
  let Lfull := P0 :: F ++ Q :: rest
  have hLlen : Lfull.length = 1 + r + 1 + rest.length := by
    simp [Lfull, hFlen]; omega
  have hLlen' : (P0 :: F ++ Q :: rest).length = 1 + r + 1 + rest.length := hLlen
  have hFQlen : (F ++ Q :: rest).length = r + 1 + rest.length := by simp [hFlen]; omega
  have hF_len_eq : ∀ j (hj : j < r), (F[j]'(by omega)).length = s :=
    fun j hj => hFfull _ (List.getElem_mem (by omega))
  have hLfull_0 : Lfull[0]'(by omega) = P0 := rfl
  have hLfull_F : ∀ j (hj : j < r), Lfull[j + 1]'(by omega) = F[j]'(by omega) :=
    fun j hj => by
      show (F ++ Q :: rest)[j]'(by omega) = F[j]'(by omega)
      exact List.getElem_append_left (by omega)
  have hLfull_Q : Lfull[r + 1]'(by omega) = Q := by
    show (F ++ Q :: rest)[r]'(by omega) = Q
    exact (List.getElem_append_right (by omega : F.length ≤ r)).trans (by simp [hFlen])
  have hget_door : ∀ i (hi : i < Lfull.length), List.IsChain (DoorEq (s + 1)) Lfull[i] := by
    intro i hi
    have hsub : List.Sublist Lfull[i] Lfull.flatten := List.sublist_flatten_of_mem (List.getElem_mem hi)
    exact isChain_doorEq_of_sym (by omega) (hchain.words _ (List.getElem_mem hi))
      (hchain.doors _ (List.getElem_mem hi)) (hchain.classes.sublist hsub)
  have hdoor_F : ∀ j (hj : j < r), List.IsChain (DoorEq (s + 1)) (F[j]'(by omega)) :=
    fun j hj => by rw [← hLfull_F j hj]; exact hget_door (j + 1) (by omega)
  have hdoor_Q : List.IsChain (DoorEq (s + 1)) Q := by
    rw [← hLfull_Q]; exact hget_door (r + 1) (by omega)
  have hdisj : ∀ i j (hi : i < Lfull.length) (hj : j < Lfull.length), i < j →
      ∀ u ∈ Lfull[i], ∀ v ∈ Lfull[j], ¬ u ~r v := hdisj_idx Lfull hchain
  -- Extract `F[0].head = rowStart s 1` via `d2_to_full_run_is_cba_0`
  have hF0_head : ∃ hne : F[0]'(by omega) ≠ [], (F[0]'(by omega)).head hne = rowStart s 1 := by
    have hF0ne : F[0]'(by omega) ≠ [] := hchain.pieces_ne _ (by simp [List.getElem_mem])
    have hF1ne : F[1]'(by omega) ≠ [] := hchain.pieces_ne _ (by simp [List.getElem_mem])
    have hF0p := hchain.words (F[0]'(by omega)) (by simp [List.getElem_mem])
    have hF1p := hchain.words (F[1]'(by omega)) (by simp [List.getElem_mem])
    have h1 : WLink (s + 1) 3 (P0.getLast hP0ne) ((F[0]'(by omega)).head hF0ne) := by
      have hs0 : SeamRel (s + 1) (Lfull[0]'(by omega)) (Lfull[1]'(by omega)) :=
        List.isChain_iff_getElem.mp hchain.seams 0 (by omega)
      rw [hLfull_0, hLfull_F 0 (by omega)] at hs0
      exact hs0 hP0ne hF0ne
    have h2 : WLink (s + 1) 3 ((F[0]'(by omega)).getLast hF0ne) ((F[1]'(by omega)).head hF1ne) := by
      have hs1 : SeamRel (s + 1) (Lfull[1]'(by omega)) (Lfull[2]'(by omega)) :=
        List.isChain_iff_getElem.mp hchain.seams 1 (by omega)
      rw [hLfull_F 0 (by omega), hLfull_F 1 (by omega)] at hs1
      exact hs1 hF0ne hF1ne
    have hUlen : (List.range' 3 (s - 2) ++ [2]).length = s + 1 - 2 := by simp; omega
    have hP0s : P0.head hP0ne = (List.range' 3 (s - 2) ++ [2]) ++ [1, 0] := by
      rw [hP0h, t0Word_split hs]
    have hcba := d2_to_full_run_is_cba_0 hk5 hUlen hP0ne hP0s hP0door
      (by omega) hF0ne (hdoor_F 0 (by omega)) (by have := hF_len_eq 0 (by omega); omega)
      hF1ne (hdoor_F 1 (by omega)) (by have := hF_len_eq 1 (by omega); omega)
      hP0perm hF0p hF1p h1 h2
      (fun u hu v hv => hdisj 0 1 (by omega) (by omega) (by omega) u (by rwa [hLfull_0]) v (by rwa [hLfull_F 0 (by omega)]))
      (fun u hu v hv => hdisj 0 2 (by omega) (by omega) (by omega) u (by rwa [hLfull_0]) v (by rwa [hLfull_F 1 (by omega)]))
      (fun u hu v hv => hdisj 1 2 (by omega) (by omega) (by omega) u (by rwa [hLfull_F 0 (by omega)]) v (by rwa [hLfull_F 1 (by omega)]))
    exact ⟨hF0ne, hcba.trans (cbaW_t0_exit hs hP0ne hP0h hP0door hP0len)⟩
  -- Inductively prove `F[j].head = rowStart s (j + 1)` for all `j < r`!
  have hF_heads : ∀ j (hj : j < r), ∃ hne : F[j]'(by omega) ≠ [], (F[j]'(by omega)).head hne = rowStart s (j + 1) := by
    intro j
    induction j with
    | zero => intro _; exact hF0_head
    | succ j ih =>
      intro hj
      obtain ⟨hFjne, hFjh⟩ := ih (by omega)
      have hFj1ne : F[j + 1]'(by omega) ≠ [] := hchain.pieces_ne _ (by simp [List.getElem_mem])
      have hF0ne : F[0]'(by omega) ≠ [] := hF0_head.1
      have hsj : SeamRel (s + 1) (Lfull[j + 1]'(by omega)) (Lfull[j + 2]'(by omega)) :=
        List.isChain_iff_getElem.mp hchain.seams (j + 1) (by omega)
      rw [hLfull_F j (by omega), hLfull_F (j + 1) (by omega)] at hsj
      have hres := full_run_next_bound_0 hk5
        (U := t1Pref s) (a := s) (c := 0) (r := j + 1)
        (by rw [t1Pref_length (by omega)]; omega) (by omega) (by omega)
        hF0ne (by simpa [rowStart] using hF0_head.2)
        (hdoor_F 0 (by omega)) (by have := hF_len_eq 0 (by omega); omega)
        hFjne (by simpa [rowStart] using hFjh)
        (hdoor_F j (by omega)) (by have := hF_len_eq j (by omega); omega)
        hFj1ne (hdoor_F (j + 1) (by omega))
        (hchain.words _ (by simp [List.getElem_mem]))
        (hchain.words _ (by simp [List.getElem_mem]))
        (hchain.words _ (by simp [List.getElem_mem]))
        (hsj hFjne hFj1ne)
        (fun u hu v hv => hdisj 1 (j + 2) (by omega) (by omega) (by omega) u (by rwa [hLfull_F 0 (by omega)]) v (by rwa [hLfull_F (j + 1) (by omega)]))
        (fun u hu v hv => hdisj (j + 1) (j + 2) (by omega) (by omega) (by omega) u (by rwa [hLfull_F j (by omega)]) v (by rwa [hLfull_F (j + 1) (by omega)]))
      rcases hres with h | hle
      · exact ⟨hFj1ne, by simpa [rowStart] using h⟩
      · exfalso; have := hF_len_eq (j + 1) (by omega); omega
  refine ⟨hF_heads, ?_⟩
  -- Finally, force `Q.head = (t1Pref s).rotate r ++ [s, 0]`!
  have hQne : Q ≠ [] := hchain.pieces_ne Q (by simp [Lfull])
  obtain ⟨hFlne, hFlh⟩ := hF_heads (r - 1) (by omega)
  have hsr : SeamRel (s + 1) (Lfull[r]'(by omega)) (Lfull[r + 1]'(by omega)) := by
    have h := List.isChain_iff_getElem.mp hchain.seams r (by omega)
    exact h
  have hLfull_Fl : Lfull[r]'(by omega) = F[r - 1]'(by omega) := by
    simpa [show r - 1 + 1 = r by omega] using hLfull_F (r - 1) (by omega)
  rw [hLfull_Fl, hLfull_Q] at hsr
  have hres := full_run_next_bound_0 hk5
    (U := t1Pref s) (a := s) (c := 0) (r := r)
    (by rw [t1Pref_length (by omega)]; omega) (by omega) (by omega)
    hF0_head.1 (by simpa [rowStart] using hF0_head.2)
    (hdoor_F 0 (by omega)) (by have := hF_len_eq 0 (by omega); omega)
    hFlne (by rw [rowStart, if_neg (by omega)] at hFlh; simpa [show r - 1 + 1 = r by omega] using hFlh)
    (hdoor_F (r - 1) (by omega)) (by have := hF_len_eq (r - 1) (by omega); omega)
    hQne hdoor_Q
    (hchain.words _ (by simp [List.getElem_mem]))
    (hchain.words _ (by simp [List.getElem_mem]))
    (hchain.words _ (by simp [Lfull]))
    (hsr hFlne hQne)
    (fun u hu v hv => hdisj 1 (r + 1) (by omega) (by omega) (by omega) u (by rwa [hLfull_F 0 (by omega)]) v (by rwa [hLfull_Q]))
    (fun u hu v hv => hdisj r (r + 1) (by omega) (by omega) (by omega) u (by rwa [hLfull_Fl]) v (by rwa [hLfull_Q]))
  rcases hres with h | hle
  · exact ⟨hQne, h⟩
  · exfalso; omega

/-- **0-cell extraction** (`[2, 0^{s-3}]`): maps `t0Word s` via `gPerm s` identically to `Q.head`. -/
theorem cell_extract_0 {s : ℕ} (hs : 9 ≤ s)
    {P0 : List (List ℕ)} {F : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (P0 :: F ++ Q :: rest))
    (hP0head : ∃ hne, P0.head hne = t0Word s)
    (hP0len : P0.length = s - 2)
    (hFlen : F.length = s - 3)
    (hFfull : ∀ G ∈ F, G.length = s)
    (hQbig : 2 < Q.length) :
    ∃ hQne, Q.head hQne = (t0Word s).map (gPerm s) := by
  obtain ⟨_, hQne, hQh⟩ := cell_extract_core hs (r := s - 3) (by omega) le_rfl
    hchain hP0head hP0len hFlen hFfull (by omega)
  exact ⟨hQne, hQh.trans (t0Word_map_gPerm hs).symm⟩

/-- **1-cell extraction** (`[2, 0^{s-4}]`): maps `t0Word s` via `gPerm s ∘ hPerm s` identically to `Q.head`. -/
theorem cell_extract_1 {s : ℕ} (hs : 9 ≤ s)
    {P0 : List (List ℕ)} {F : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (P0 :: F ++ Q :: rest))
    (hP0head : ∃ hne, P0.head hne = t0Word s)
    (hP0len : P0.length = s - 2)
    (hFlen : F.length = s - 4)
    (hFfull : ∀ G ∈ F, G.length = s)
    (hQbig : 3 < Q.length) :
    ∃ hQne, Q.head hQne = (t0Word s).map (ghPerm s) := by
  obtain ⟨_, hQne, hQh⟩ := cell_extract_core hs (r := s - 4) (by omega) (by omega)
    hchain hP0head hP0len hFlen hFfull (by omega)
  have ht := t0Word_map_g_hPow (s := s) (e := 1) hs (by omega)
  rw [show s - 3 - 1 = s - 4 by omega] at ht
  exact ⟨hQne, hQh.trans ht.symm⟩

/-- **Exact forced deficit after `[2, 0^{s-2}]`**: for ALL `s ≥ 9`, if a piece of deficit `2`
is followed by `s - 2` full pieces and then a piece `Q`, then **`Q.length ≤ 2`** (`d_Q ≥ s - 2`)! -/
theorem after_2_zero_sm2_len_le2 {s : ℕ} (hs : 9 ≤ s)
    {P0 : List (List ℕ)} {F : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (P0 :: F ++ Q :: rest))
    (hP0len : P0.length = s - 2)
    (hFlen : F.length = s - 2)
    (hFfull : ∀ G ∈ F, G.length = s) :
    Q.length ≤ 2 := by
  by_contra hgt
  push Not at hgt
  -- Relabel `P0.head ↦ t0Word s`
  have hP0ne : P0 ≠ [] := hchain.pieces_ne P0 (by simp)
  have hv0 : Perm0 (s + 1) (P0.head hP0ne) := hchain.words P0 (by simp) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let P0' := P0.map (List.map f)
  let F' := F.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hrel' : IsSymChain (s + 1) (P0' :: F' ++ Q' :: rest') := by
    simpa [P0', F', Q', rest', List.map_append] using hrel
  have hP0'ne : P0' ≠ [] := by simpa [P0'] using hP0ne
  have hP0'h : P0'.head hP0'ne = t0Word s := by simp [P0', List.head_map, hvf]
  -- Split `F' = Finit ++ [Flast]` where `Finit.length = s - 3`!
  have hF'ne : F' ≠ [] := by
    intro h; have := congrArg List.length h; simp [F', hFlen] at this; omega
  let Finit := F'.dropLast
  let Flast := F'.getLast hF'ne
  have hFsplit : F' = Finit ++ [Flast] := (List.dropLast_append_getLast hF'ne).symm
  have hFinit_len : Finit.length = s - 3 := by
    simp [Finit, F', List.length_dropLast, hFlen]; omega
  have hFlast_len : Flast.length = s := by
    have hm : Flast ∈ F' := List.getLast_mem hF'ne
    obtain ⟨G, hG, hGf⟩ := List.mem_map.mp hm; rw [← hGf]; simpa using hFfull G hG
  have hFinit_full : ∀ G ∈ Finit, G.length = s := by
    intro G hG
    have hm : G ∈ F' := List.mem_of_mem_dropLast hG
    obtain ⟨G0, hG0, hGf⟩ := List.mem_map.mp hm; rw [← hGf]; simpa using hFfull G0 hG0
  have hchain_ext : IsSymChain (s + 1) (P0' :: Finit ++ Flast :: Q' :: rest') := by
    simpa [hFsplit, List.append_assoc] using hrel'
  -- Apply `cell_extract_core` with `r = s - 3` to get `Flast.head = (t1Pref s).rotate (s - 3) ++ [s, 0]`!
  obtain ⟨hF_heads, hFlne, hFlh⟩ := cell_extract_core hs (r := s - 3) (by omega) le_rfl
    hchain_ext ⟨hP0'ne, hP0'h⟩ (by simp [P0', hP0len]) hFinit_len hFinit_full (by omega)
  have hF0ne : Finit[0]'(by omega) ≠ [] := (hF_heads 0 (by omega)).1
  have hF0h : (Finit[0]'(by omega)).head hF0ne = t1Pref s ++ [s, 0] := by
    simpa [rowStart] using (hF_heads 0 (by omega)).2
  have hget_door : ∀ P ∈ (P0' :: Finit ++ Flast :: Q' :: rest'), List.IsChain (DoorEq (s + 1)) P := by
    intro P hP
    exact isChain_doorEq_of_sym (by omega) (hchain_ext.words P hP) (hchain_ext.doors P hP)
      (hchain_ext.classes.sublist (List.sublist_flatten_of_mem hP))
  have hdisj_idx : ∀ i j (hi : i < (P0' :: Finit ++ Flast :: Q' :: rest').length)
      (hj : j < (P0' :: Finit ++ Flast :: Q' :: rest').length), i < j →
      ∀ u ∈ (P0' :: Finit ++ Flast :: Q' :: rest')[i],
      ∀ v ∈ (P0' :: Finit ++ Flast :: Q' :: rest')[j], ¬ u ~r v := by
    suffices go : ∀ (L : List (List (List ℕ))), IsSymChain (s + 1) L →
        ∀ a b (ha : a < L.length) (hb : b < L.length), a < b →
        ∀ x ∈ L[a], ∀ y ∈ L[b], ¬ x ~r y from go _ hchain_ext
    intro L hL
    induction L with
    | nil => intro a _ ha; simp at ha
    | cons A t ih =>
      intro a b ha hb hab x hx y hy
      have hpw := List.pairwise_append.mp (by rw [← List.flatten_cons]; exact hL.classes)
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          exact hpw.2.2 x hx y (List.mem_flatten.mpr ⟨t[b']'(by simp only [List.length_cons] at hb; omega), List.getElem_mem _, hy⟩)
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          exact ih (hL.infix ⟨[A], [], by simp⟩) a' b'
            (by simpa using ha) (by simpa using hb) (by omega) x hx y hy
  have hLlen : (P0' :: Finit ++ Flast :: Q' :: rest').length = s + rest'.length := by
    simp [hFinit_len]; omega
  have hQ'ne : Q' ≠ [] := hchain_ext.pieces_ne Q' (by simp)
  have hFQlen' : (Finit ++ Flast :: Q' :: rest').length = s - 1 + rest'.length := by
    simp [hFinit_len]; omega
  have hFlast_idx : (P0' :: Finit ++ Flast :: Q' :: rest')[s - 2]'(by omega) = Flast := by
    rw [List.getElem_append_right (by simp [hFinit_len]; omega : (P0' :: Finit).length ≤ s - 2)]
    simp [hFinit_len, show s - 2 - (s - 3 + 1) = 0 by omega]
  have hQ'_idx : (P0' :: Finit ++ Flast :: Q' :: rest')[s - 1]'(by omega) = Q' := by
    rw [List.getElem_append_right (by simp [hFinit_len]; omega : (P0' :: Finit).length ≤ s - 1)]
    simp [hFinit_len, show s - 1 - (s - 3 + 1) = 1 by omega]
  have hF0_idx : (P0' :: Finit ++ Flast :: Q' :: rest')[1]'(by omega) = Finit[0]'(by omega) := by
    show (Finit ++ Flast :: Q' :: rest')[0]'(by omega) = Finit[0]'(by omega)
    exact List.getElem_append_left (by omega : 0 < Finit.length)
  have hres := full_run_next_bound_0 (by omega : 5 ≤ s + 1)
    (U := t1Pref s) (a := s) (c := 0) (r := s - 2)
    (by rw [t1Pref_length (by omega)]; omega) (by omega) (by omega)
    hF0ne hF0h (hget_door _ (by simp [List.getElem_mem]))
    (by have := hFinit_full _ (List.getElem_mem (by omega : 0 < Finit.length)); omega)
    hFlne (by simpa [show s - 2 - 1 = s - 3 by omega] using hFlh)
    (hget_door Flast (by simp)) (by omega)
    hQ'ne (hget_door Q' (by simp))
    (hchain_ext.words _ (by simp [List.getElem_mem]))
    (hchain_ext.words Flast (by simp))
    (hchain_ext.words Q' (by simp))
    (by
      have hs : SeamRel (s + 1) ((P0' :: Finit ++ Flast :: Q' :: rest')[s - 2]'(by omega))
          ((P0' :: Finit ++ Flast :: Q' :: rest')[s - 1]'(by omega)) := by
        have h := List.isChain_iff_getElem.mp hchain_ext.seams (s - 2) (by omega)
        simpa [show s - 2 + 1 = s - 1 by omega] using h
      rw [hFlast_idx, hQ'_idx] at hs
      exact hs hFlne hQ'ne)
    (fun u hu v hv => hdisj_idx 1 (s - 1) (by omega) (by omega) (by omega) u
      (by rwa [hF0_idx]) v (by rwa [hQ'_idx]))
    (fun u hu v hv => hdisj_idx (s - 2) (s - 1) (by omega) (by omega) (by omega) u
      (by rwa [hFlast_idx]) v (by rwa [hQ'_idx]))
  rcases hres with hQ'h | hle
  · -- `Q'.head = (t1Pref s).rotate (s - 2) ++ [s, 0]`, so `Q'[2] = t0Word s = P0'[0]`!
    have hB : ((t1Pref s).rotate (s - 2) ++ [s]).length = s := by
      rw [List.length_append, List.length_rotate, t1Pref_length (by omega)]; simp; omega
    have hQ'blk2 := getElem_of_door_chain (by omega : 2 ≤ s + 1) Q'
      ((t1Pref s).rotate (s - 2) ++ [s]) 0 hB
      (head?_of_head hQ'ne (by simpa [List.append_assoc] using hQ'h))
      (hget_door Q' (by simp)) 2 (by simp [Q']; omega)
    have ht1_rot : (t1Pref s).rotate (s - 2) = 2 :: 1 :: List.range' 3 (s - 3) := by
      unfold t1Pref
      have hlen : (1 :: List.range' 3 (s - 3)).length = s - 2 := by simp; omega
      have h := rotate_append_len (1 :: List.range' 3 (s - 3)) [2] hlen.symm
      simpa [List.append_assoc] using h
    have hblk2_eq : ((t1Pref s).rotate (s - 2) ++ [s]).rotate 2 ++ [0] = t0Word s := by
      rw [ht1_rot]
      have h := rotate_append_len [2, 1] (List.range' 3 (s - 3) ++ [s]) rfl
      have hr : List.range' 3 (s - 3) ++ [s] = List.range' 3 (s - 2) := by
        have hstep : ∀ a n, List.range' a (n + 1) = List.range' a n ++ [a + n] := by
          intro a n; induction n generalizing a with
          | zero => simp
          | succ n ih =>
            rw [List.range'_succ, ih (a + 1), List.range'_succ]
            simp [Nat.add_assoc, Nat.add_comm 1 n]
        have h3 := hstep 3 (s - 3)
        rw [show s - 3 + 1 = s - 2 by omega, show 3 + (s - 3) = s by omega] at h3
        exact h3.symm
      have he1 : (2 :: 1 :: List.range' 3 (s - 3)) ++ [s] =
          [2, 1] ++ (List.range' 3 (s - 3) ++ [s]) := by simp
      have hrot2 : ([2, 1] ++ (List.range' 3 (s - 3) ++ [s])).rotate 2 =
          (List.range' 3 (s - 3) ++ [s]) ++ [2, 1] := by
        exact rotate_append_len [2, 1] (List.range' 3 (s - 3) ++ [s]) rfl
      rw [he1, hrot2, hr]
      unfold t0Word; simp [List.append_assoc]
    rw [hblk2_eq] at hQ'blk2
    have := hdisj_idx 0 (s - 1) (by omega) (by omega) (by omega) (t0Word s)
      (by
        change t0Word s ∈ P0'
        rw [← hP0'h]; exact List.head_mem hP0'ne)
      (t0Word s)
      (by
        have hmem := List.getElem_mem (l := Q') (n := 2) (by simp [Q']; omega)
        rw [hQ'blk2] at hmem
        rwa [hQ'_idx])
    exact this (List.IsRotated.refl _)
  · simp [Q'] at hle; omega

/-! ## 4. Bijection-Covariant Cell Extraction & Exact All-`m` Base Collisions -/

def zeroCellDef (s : ℕ) : List ℕ := 2 :: List.replicate (s - 3) 0
def oneCellDef (s : ℕ) : List ℕ := 2 :: List.replicate (s - 4) 0

/-- Given a chain whose first piece starts at `w` (`Perm0 (s+1) w`), relabel `w ↦ t0Word s`,
extract a `0`-cell, and transport the resulting head back through `f⁻¹`. -/
theorem cell_extract_0_relab {s : ℕ} (hs : 9 ≤ s) {ν νi : ℕ → ℕ}
    (hν : ∀ x < s + 1, ν x < s + 1 ∧ νi (ν x) = x)
    (hνi : ∀ y < s + 1, νi y < s + 1 ∧ ν (νi y) = y)
    {P0 : List (List ℕ)} {F : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (P0 :: F ++ Q :: rest))
    (hP0head : ∃ hne, P0.head hne = (t0Word s).map ν)
    (hP0len : P0.length = s - 2)
    (hFlen : F.length = s - 3)
    (hFfull : ∀ G ∈ F, G.length = s)
    (hQbig : 2 < Q.length) :
    ∃ hQne, Q.head hQne = (t0Word s).map (fun x => ν (gPerm s x)) := by
  have hrel : IsSymChain (s + 1) ((P0 :: F ++ Q :: rest).map (List.map (List.map νi))) :=
    hchain.map_bij hνi hν
  have hP0' : ∃ hne, (P0.map (List.map νi)).head hne = t0Word s := by
    obtain ⟨hne, hh⟩ := hP0head
    refine ⟨by simpa using hne, ?_⟩
    rw [List.head_map, hh, List.map_map]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx => (hν x (((t0Word_perm0 (by omega)).2.2 x).mp hx)).2
  obtain ⟨hQne', hQh'⟩ := cell_extract_0 hs
    (P0 := P0.map (List.map νi)) (F := F.map (List.map (List.map νi)))
    (Q := Q.map (List.map νi)) (rest := rest.map (List.map (List.map νi)))
    (by simpa [List.map_append] using hrel) hP0' (by simpa using hP0len) (by simpa using hFlen)
    (fun G hG => by obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG; simpa using hFfull G0 hG0)
    (by simpa using hQbig)
  have hQne : Q ≠ [] := by simpa using hQne'
  refine ⟨hQne, ?_⟩
  have hback := congrArg (List.map ν) hQh'
  rw [List.head_map, List.map_map, List.map_map] at hback
  have hQp := hchain.words Q (by simp) _ (List.head_mem hQne)
  have hL : (Q.head hQne).map (ν ∘ νi) = Q.head hQne := by
    conv_rhs => rw [← List.map_id (Q.head hQne)]
    exact List.map_congr_left fun x hx => (hνi x ((hQp.2.2 x).mp hx)).2
  rw [hL] at hback
  exact hback

/-- Same bijection-covariant extraction for a `1`-cell `[2, 0^{s-4}]`. -/
theorem cell_extract_1_relab {s : ℕ} (hs : 9 ≤ s) {ν νi : ℕ → ℕ}
    (hν : ∀ x < s + 1, ν x < s + 1 ∧ νi (ν x) = x)
    (hνi : ∀ y < s + 1, νi y < s + 1 ∧ ν (νi y) = y)
    {P0 : List (List ℕ)} {F : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (s + 1) (P0 :: F ++ Q :: rest))
    (hP0head : ∃ hne, P0.head hne = (t0Word s).map ν)
    (hP0len : P0.length = s - 2)
    (hFlen : F.length = s - 4)
    (hFfull : ∀ G ∈ F, G.length = s)
    (hQbig : 3 < Q.length) :
    ∃ hQne, Q.head hQne = (t0Word s).map (fun x => ν (ghPerm s x)) := by
  have hrel : IsSymChain (s + 1) ((P0 :: F ++ Q :: rest).map (List.map (List.map νi))) :=
    hchain.map_bij hνi hν
  have hP0' : ∃ hne, (P0.map (List.map νi)).head hne = t0Word s := by
    obtain ⟨hne, hh⟩ := hP0head
    refine ⟨by simpa using hne, ?_⟩
    rw [List.head_map, hh, List.map_map]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx => (hν x (((t0Word_perm0 (by omega)).2.2 x).mp hx)).2
  obtain ⟨hQne', hQh'⟩ := cell_extract_1 hs
    (P0 := P0.map (List.map νi)) (F := F.map (List.map (List.map νi)))
    (Q := Q.map (List.map νi)) (rest := rest.map (List.map (List.map νi)))
    (by simpa [List.map_append] using hrel) hP0' (by simpa using hP0len) (by simpa using hFlen)
    (fun G hG => by obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG; simpa using hFfull G0 hG0)
    (by simpa using hQbig)
  have hQne : Q ≠ [] := by simpa using hQne'
  refine ⟨hQne, ?_⟩
  have hback := congrArg (List.map ν) hQh'
  rw [List.head_map, List.map_map, List.map_map] at hback
  have hQp := hchain.words Q (by simp) _ (List.head_mem hQne)
  have hL : (Q.head hQne).map (ν ∘ νi) = Q.head hQne := by
    conv_rhs => rw [← List.map_id (Q.head hQne)]
    exact List.map_congr_left fun x hx => (hνi x ((hQp.2.2 x).mp hx)).2
  rw [hL] at hback
  exact hback

/-- Bijection proof helper for `gPerm s` / `gInv s`. -/
theorem gPerm_bij {s : ℕ} (hs : 9 ≤ s) :
    (∀ x < s + 1, gPerm s x < s + 1 ∧ gInv s (gPerm s x) = x) ∧
    (∀ y < s + 1, gInv s y < s + 1 ∧ gPerm s (gInv s y) = y) :=
  ⟨fun x hx => ⟨by have := gPerm_le (s := s) (x := x) (by omega); omega, gInv_gPerm hs (by omega)⟩,
   fun y hy => ⟨by have := gInv_le (s := s) (x := y) (by omega) (by omega); omega, gPerm_gInv hs (by omega)⟩⟩

/-- Inverse of `hPerm s` on `{0..s}`. -/
def hInv (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else if x = s then 2
  else if x < s then x + 1 else x

theorem hPerm_bij {s : ℕ} (hs : 9 ≤ s) :
    (∀ x < s + 1, hPerm s x < s + 1 ∧ hInv s (hPerm s x) = x) ∧
    (∀ y < s + 1, hInv s y < s + 1 ∧ hPerm s (hInv s y) = y) := by
  constructor
  · intro x hx
    have he := hPerm_eval (s := s) (x := x) (by omega)
    refine ⟨?_, ?_⟩
    · by_cases h0 : x = 0; · rw [he.1 h0]; omega
      by_cases h1 : x = 1; · rw [he.2.1 h1]; omega
      by_cases h2 : x = 2; · rw [he.2.2.1 h2]; omega
      rw [he.2.2.2 (by omega)]; omega
    · by_cases h0 : x = 0; · rw [he.1 h0]; subst h0; simp [hInv]
      by_cases h1 : x = 1; · rw [he.2.1 h1]; subst h1; simp [hInv]
      by_cases h2 : x = 2; · rw [he.2.2.1 h2]; subst h2; unfold hInv; split_ifs <;> omega
      rw [he.2.2.2 (by omega)]; unfold hInv; split_ifs <;> omega
  · intro y hy
    have hiy : hInv s y ≤ s := by unfold hInv; split_ifs <;> omega
    refine ⟨by omega, ?_⟩
    have he := hPerm_eval (s := s) (x := hInv s y) hiy
    by_cases h0 : y = 0; · subst h0; simp [hInv, hPerm]
    by_cases h1 : y = 1; · subst h1; simp [hInv, hPerm]
    by_cases hss : y = s; · subst hss; simp [hInv, hPerm, show y ≠ 0 by omega, show y ≠ 1 by omega]
    have hval : hInv s y = y + 1 := by unfold hInv; split_ifs <;> omega
    rw [hval] at he ⊢
    rw [he.2.2.2 (by omega)]; omega

theorem ghPerm_bij {s : ℕ} (hs : 9 ≤ s) :
    (∀ x < s + 1, ghPerm s x < s + 1 ∧ hInv s (gInv s (ghPerm s x)) = x) ∧
    (∀ y < s + 1, hInv s (gInv s y) < s + 1 ∧ ghPerm s (hInv s (gInv s y)) = y) := by
  have hg := gPerm_bij hs
  have hh := hPerm_bij hs
  constructor
  · intro x hx
    have hhx := hh.1 x hx
    have hgx := hg.1 (hPerm s x) hhx.1
    exact ⟨hgx.1, by change hInv s (gInv s (gPerm s (hPerm s x))) = x; rw [hgx.2, hhx.2]⟩
  · intro y hy
    have hgy := hg.2 y hy
    have hhy := hh.2 (gInv s y) hgy.1
    exact ⟨hhy.1, by change gPerm s (hPerm s (hInv s (gInv s y))) = y; rw [hhy.2, hgy.2]⟩

theorem comp_bij {k : ℕ} {f1 g1 f2 g2 : ℕ → ℕ}
    (h1 : (∀ x < k, f1 x < k ∧ g1 (f1 x) = x) ∧ (∀ y < k, g1 y < k ∧ f1 (g1 y) = y))
    (h2 : (∀ x < k, f2 x < k ∧ g2 (f2 x) = x) ∧ (∀ y < k, g2 y < k ∧ f2 (g2 y) = y)) :
    (∀ x < k, f1 (f2 x) < k ∧ g2 (g1 (f1 (f2 x))) = x) ∧
    (∀ y < k, g2 (g1 y) < k ∧ f1 (f2 (g2 (g1 y))) = y) :=
  ⟨fun x hx => ⟨(h1.1 _ (h2.1 x hx).1).1, by rw [(h1.1 _ (h2.1 x hx).1).2, (h2.1 x hx).2]⟩,
   fun y hy => ⟨(h2.2 _ (h1.2 y hy).1).1, by rw [(h2.2 _ (h1.2 y hy).1).2, (h1.2 y hy).2]⟩⟩

theorem id_bij (k : ℕ) :
    (∀ x < k, id x < k ∧ id (id x) = x) ∧ (∀ y < k, id y < k ∧ id (id y) = y) :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩

theorem gPow_bij {s : ℕ} (hs : 9 ≤ s) (r : ℕ) :
    ∃ gi : ℕ → ℕ,
      (∀ x < s + 1, gPow s r x < s + 1 ∧ gi (gPow s r x) = x) ∧
      (∀ y < s + 1, gi y < s + 1 ∧ gPow s r (gi y) = y) := by
  induction r with
  | zero => exact ⟨id, id_bij (s + 1)⟩
  | succ r ih =>
    obtain ⟨gi, hgi⟩ := ih
    exact ⟨fun y => gi (gInv s y), by
      have hc := comp_bij (gPerm_bij hs) hgi
      simpa only [gPow, iterPerm] using hc⟩

theorem fBPerm_bij {m : ℕ} (hm : 4 ≤ m) :
    ∃ fi : ℕ → ℕ,
      (∀ x < 3 * m + 1, fBPerm (3 * m) x < 3 * m + 1 ∧ fi (fBPerm (3 * m) x) = x) ∧
      (∀ y < 3 * m + 1, fi y < 3 * m + 1 ∧ fBPerm (3 * m) (fi y) = y) := by
  obtain ⟨gi, hgi⟩ := gPow_bij (s := 3 * m) (by omega) (2 * (3 * m / 3) - 2)
  exact ⟨fun y => hInv (3 * m) (gInv (3 * m) (gi y)),
    comp_bij (f1 := gPow (3 * m) (2 * (3 * m / 3) - 2)) (g1 := gi)
      (f2 := ghPerm (3 * m)) (g2 := fun y => hInv (3 * m) (gInv (3 * m) y))
      hgi (ghPerm_bij (by omega : 9 ≤ 3 * m))⟩

/-- Macro-cell type: `z0 = [2, 0^{s-3}]`, `z1 = [2, 0^{s-4}]`. -/
inductive CellSpec : Type
  | z0
  | z1
deriving DecidableEq, Repr

def cellDef (s : ℕ) : CellSpec → List ℕ
  | .z0 => zeroCellDef s
  | .z1 => oneCellDef s

def cellPerm (s : ℕ) : CellSpec → ℕ → ℕ
  | .z0 => gPerm s
  | .z1 => ghPerm s

def cellInv (s : ℕ) : CellSpec → ℕ → ℕ
  | .z0 => gInv s
  | .z1 => fun y => hInv s (gInv s y)

def cellSeqPerm (s : ℕ) : List CellSpec → ℕ → ℕ
  | [], x => x
  | c :: cs, x => cellPerm s c (cellSeqPerm s cs x)

def cellSeqInv (s : ℕ) : List CellSpec → ℕ → ℕ
  | [], x => x
  | c :: cs, x => cellSeqInv s cs (cellInv s c x)

theorem cellSpec_bij {s : ℕ} (hs : 9 ≤ s) (c : CellSpec) :
    (∀ x < s + 1, cellPerm s c x < s + 1 ∧ cellInv s c (cellPerm s c x) = x) ∧
    (∀ y < s + 1, cellInv s c y < s + 1 ∧ cellPerm s c (cellInv s c y) = y) := by
  cases c with
  | z0 => exact gPerm_bij hs
  | z1 => exact ghPerm_bij hs

theorem cellSeq_bij {s : ℕ} (hs : 9 ≤ s) (cs : List CellSpec) :
    (∀ x < s + 1, cellSeqPerm s cs x < s + 1 ∧ cellSeqInv s cs (cellSeqPerm s cs x) = x) ∧
    (∀ y < s + 1, cellSeqInv s cs y < s + 1 ∧ cellSeqPerm s cs (cellSeqInv s cs y) = y) := by
  induction cs with
  | nil => exact id_bij (s + 1)
  | cons c cs ih => simpa only [cellSeqPerm, cellSeqInv] using comp_bij (cellSpec_bij hs c) ih

theorem cellSeqPerm_append (s : ℕ) (a b : List CellSpec) (x : ℕ) :
    cellSeqPerm s (a ++ b) x = cellSeqPerm s a (cellSeqPerm s b x) := by
  induction a with
  | nil => rfl
  | cons c a ih => show cellPerm s c (cellSeqPerm s (a ++ b) x) = _; rw [ih]; rfl

theorem cellSeqPerm_rep_z0 (s r x : ℕ) :
    cellSeqPerm s (List.replicate r .z0) x = gPow s r x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show gPerm s (cellSeqPerm s (List.replicate r .z0) x) = gPerm s (gPow s r x)
    rw [ih]

theorem cell_def_of_map_eq {s r : ℕ} {L : List (List (List ℕ))} {R : List ℕ}
    (hsz : ∀ P ∈ L, P.length ≤ s)
    (hmap : L.map (fun P => s - P.length) = 2 :: List.replicate r 0 ++ R) :
    ∃ (P0 : List (List ℕ)) (F : List (List (List ℕ))) (rest : List (List (List ℕ))),
      L = P0 :: F ++ rest ∧ P0.length = s - 2 ∧ F.length = r ∧
      (∀ G ∈ F, G.length = s) ∧ rest.map (fun P => s - P.length) = R := by
  cases L with
  | nil => simp at hmap
  | cons P0 tail =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmap
    obtain ⟨hP0d, htail⟩ := hmap
    obtain ⟨F, rest, rfl, hFmap, hrest⟩ := List.map_eq_append_iff.mp htail
    refine ⟨P0, F, rest, rfl, ?_, ?_, ?_, hrest⟩
    · have hle := hsz P0 List.mem_cons_self; omega
    · have := congrArg List.length hFmap; simpa using this
    · intro G hG
      have h0 : s - G.length ∈ List.replicate r 0 := by
        rw [← hFmap]; exact List.mem_map.mpr ⟨G, hG, rfl⟩
      have h1 := (List.mem_replicate.mp h0).2
      have hle := hsz G (by simp [hG])
      omega

/-- **Exact macro-cell sequence extraction**:
walks ANY list `cs : List CellSpec` (`0`-cells and `1`-cells) inside an `IsSymChain (s + 1)`
starting at `(t0Word s).map ν`, proving `Q.head = (t0Word s).map (fun x => ν (cellSeqPerm s cs x))`! -/
theorem cell_seq_extract {s : ℕ} (hs : 9 ≤ s) :
    ∀ (cs : List CellSpec) {ν νi : ℕ → ℕ},
      (∀ x < s + 1, ν x < s + 1 ∧ νi (ν x) = x) →
      (∀ y < s + 1, νi y < s + 1 ∧ ν (νi y) = y) →
      ∀ {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))},
        IsSymChain (s + 1) (L ++ Q :: rest) →
        L.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten →
        3 < Q.length →
        (∀ hne : L ≠ [], ∃ hp : L.head hne ≠ [], (L.head hne).head hp = (t0Word s).map ν) →
        L ≠ [] →
        ∃ hQne : Q ≠ [], Q.head hQne = (t0Word s).map (fun x => ν (cellSeqPerm s cs x))
  | [], _, _, _, _, [], _, _, _, _, _, _, hLne => absurd rfl hLne
  | [], _, _, _, _, _ :: _, _, _, _, hmap, _, _, _ => by simp at hmap
  | c :: cs, ν, νi, hν, hνi, L, Q, rest, hchain, hmap, hQbig, hstart, _ => by
    have hLsz : ∀ P ∈ L, P.length ≤ s := fun P hP => hchain.size_le P (by simp [hP])
    have hcell_len : ∃ r, cellDef s c = 2 :: List.replicate r 0 ∧ (r = s - 3 ∨ r = s - 4) := by
      cases c with
      | z0 => exact ⟨s - 3, rfl, Or.inl rfl⟩
      | z1 => exact ⟨s - 4, rfl, Or.inr rfl⟩
    obtain ⟨r, hcd, hr_cases⟩ := hcell_len
    simp only [List.map_cons, List.flatten_cons, hcd, List.cons_append] at hmap
    obtain ⟨P0, F, Lrest, rfl, hP0len, hFlen, hFfull, hrest_map⟩ := cell_def_of_map_eq hLsz hmap
    have hLne : P0 :: F ++ Lrest ≠ [] := by simp
    obtain ⟨hP0ne, hP0h⟩ := hstart hLne
    have hsplit : (P0 :: F ++ Lrest) ++ Q :: rest = P0 :: F ++ (Lrest ++ Q :: rest) := by
      simp [List.append_assoc]
    have hchain' : IsSymChain (s + 1) (P0 :: F ++ (Lrest ++ Q :: rest)) := by rwa [← hsplit]
    -- Determine the next piece `Q1` immediately after `P0 :: F`!
    cases Lrest with
    | nil =>
      -- `cs` must be `[]`!
      have hcs_nil : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c' cs' =>
          simp only [List.map_nil] at hrest_map
          cases c' <;> simp [cellDef, zeroCellDef, oneCellDef] at hrest_map
      subst hcs_nil
      cases c with
      | z0 =>
        have hr0 : r = s - 3 := by
          have := congrArg List.length hcd; simp [cellDef, zeroCellDef] at this; omega
        rw [hr0] at hFlen
        exact cell_extract_0_relab hs hν hνi (by simpa using hchain') ⟨hP0ne, hP0h⟩
          hP0len hFlen hFfull (by omega)
      | z1 =>
        have hr1 : r = s - 4 := by
          have := congrArg List.length hcd; simp [cellDef, oneCellDef] at this; omega
        rw [hr1] at hFlen
        exact cell_extract_1_relab hs hν hνi (by simpa using hchain') ⟨hP0ne, hP0h⟩
          hP0len hFlen hFfull (by omega)
    | cons Q1 Ltail =>
      have hQ1big : 3 < Q1.length := by
        have hcs_ne : cs ≠ [] := by
          intro hc; subst hc; simp at hrest_map
        obtain ⟨c', cs', rfl⟩ := List.exists_cons_of_ne_nil hcs_ne
        have hq1d : s - Q1.length = 2 := by
          cases c' <;> simp [cellDef, zeroCellDef, oneCellDef] at hrest_map <;> exact hrest_map.1
        have hle := hLsz Q1 (by simp)
        omega
      have ⟨hQ1ne, hQ1h⟩ : ∃ hne : Q1 ≠ [],
          Q1.head hne = (t0Word s).map (fun x => ν (cellPerm s c x)) := by
        cases c with
        | z0 =>
          have hr0 : r = s - 3 := by
            have := congrArg List.length hcd; simp [cellDef, zeroCellDef] at this; omega
          rw [hr0] at hFlen
          exact cell_extract_0_relab hs hν hνi (rest := Ltail ++ Q :: rest)
            (by simpa [List.append_assoc] using hchain') ⟨hP0ne, hP0h⟩ hP0len hFlen hFfull (by omega)
        | z1 =>
          have hr1 : r = s - 4 := by
            have := congrArg List.length hcd; simp [cellDef, oneCellDef] at this; omega
          rw [hr1] at hFlen
          exact cell_extract_1_relab hs hν hνi (rest := Ltail ++ Q :: rest)
            (by simpa [List.append_assoc] using hchain') ⟨hP0ne, hP0h⟩ hP0len hFlen hFfull (by omega)
      have hsub : IsSymChain (s + 1) ((Q1 :: Ltail) ++ Q :: rest) :=
        hchain'.infix ⟨P0 :: F, [], by simp⟩
      have hbij := comp_bij ⟨hν, hνi⟩ (cellSpec_bij hs c)
      exact cell_seq_extract hs cs hbij.1 hbij.2 hsub hrest_map hQbig (fun _ => ⟨hQ1ne, hQ1h⟩) (by simp)

/-- **Base Collision Rule 1 (`forbid_zero_2m`)**: for ALL `m ≥ 4` (`s = 3m`), an `IsSymChain (s+1)`
cannot contain `2m` consecutive `0`-cells followed by a piece `Q` with `Q.length > 2`. -/
theorem forbid_zero_2m {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 1) (L ++ Q :: rest))
    (hmap : L.map (fun P => 3 * m - P.length) = (List.replicate (2 * m) (zeroCellDef (3 * m))).flatten)
    (hQbig : 3 < Q.length) : False := by
  let s := 3 * m
  have hs : 9 ≤ s := by omega
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    have := congrArg List.length hmap
    rw [show 2 * m = (2 * m - 1) + 1 by omega, List.replicate_succ, List.flatten_cons] at this
    simp [zeroCellDef] at this
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = ((List.replicate (2 * m) .z0).map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map, List.map_replicate]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Q' :: rest') := by simpa [L', Q', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = (t0Word s).map id := by
    intro hne
    have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩
    simp only [hLhd, List.head_map, hvf, List.map_id]
  have hL'ne : L' ≠ [] := by simpa [L'] using hLne
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract hs (List.replicate (2 * m) .z0)
    (id_bij (s + 1)).1 (id_bij (s + 1)).2 hrel' hmap' (by simpa [Q'] using hQbig) hstart hL'ne
  have hQeq : Q'.head hQ'ne = t0Word s := by
    rw [hQ'h]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx => by
      rw [cellSeqPerm_rep_z0]
      exact gPow_2m_id (by omega) (by have := ((t0Word_perm0 (by omega)).2.2 x).mp hx; omega)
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

/-- **Base Collision Rule 3 (`forbid_2bb2`)**: for ALL `m ≥ 4` (`s = 3m`, `b = 2m - 1`),
no `IsSymChain (s+1)` contains `0, 1, 0^{b-1}, 1, 0^{b-1}, 1, 0` followed by `Q` with `Q.length > 3`. -/
theorem forbid_2bb2 {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 1) (L ++ Q :: rest))
    (hmap : L.map (fun P => 3 * m - P.length) =
      (([CellSpec.z0, CellSpec.z1] ++ List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
        List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1, CellSpec.z0]).map (cellDef (3 * m))).flatten)
    (hQbig : 3 < Q.length) : False := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  let cs : List CellSpec :=
    [.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++
      List.replicate (2 * m - 2) .z0 ++ [.z1, .z0]
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    have := congrArg List.length hmap; simp [cs, cellDef, zeroCellDef, oneCellDef] at this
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
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract (by omega : 9 ≤ s) cs
    (id_bij (s + 1)).1 (id_bij (s + 1)).2 hrel' hmap' (by simpa [Q'] using hQbig) hstart (by simpa [L'] using hLne)
  have hperm_eq : ∀ x, cellSeqPerm s cs x = gPerm s (ghPerm s (fBPerm s (fBPerm s (gPerm s x)))) := by
    intro x
    show cellSeqPerm s ([.z0, .z1] ++ List.replicate (2 * m - 2) .z0 ++ [.z1] ++
      List.replicate (2 * m - 2) .z0 ++ [.z1, .z0]) x = _
    simp only [cellSeqPerm_append, cellSeqPerm, cellPerm, cellSeqPerm_rep_z0, fBPerm,
      show 2 * (s / 3) - 2 = 2 * m - 2 by omega]
  have hQeq : Q'.head hQ'ne = (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 6) ++ [0] := by
    rw [hQ'h]
    have : (fun x => cellSeqPerm s cs x) = fun x => gPerm s (ghPerm s (fBPerm s (fBPerm s (gPerm s x)))) :=
      funext hperm_eq
    simpa [this] using perm_2bb2_rot_t0 hm
  -- Extract first piece `P0'` (starts at `t0Word s`, length `s - 2`) and check its block `s - 6`!
  have hL'sz : ∀ P ∈ L', P.length ≤ s := fun P hP => hrel'.size_le P (by simp [hP])
  have hmap_head : L'.map (fun P => s - P.length) =
      2 :: List.replicate (s - 3) 0 ++ ((([CellSpec.z1] ++ List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1] ++
        List.replicate (2 * m - 2) CellSpec.z0 ++ [CellSpec.z1, CellSpec.z0]).map (cellDef s)).flatten) := by
    simpa [cs, cellDef, zeroCellDef, List.append_assoc] using hmap'
  obtain ⟨P0', F', Ltail', hL'eq, hP0'len, _, _, _⟩ := cell_def_of_map_eq hL'sz hmap_head
  have hP0'ne : P0' ≠ [] := hrel'.pieces_ne P0' (by simp [hL'eq])
  have hP0'h : P0'.head hP0'ne = t0Word s := by
    have hL'ne : L' ≠ [] := by simp [hL'eq]
    obtain ⟨hp, hh⟩ := hstart hL'ne
    simpa [hL'eq] using hh
  have hP0'door : List.IsChain (DoorEq (s + 1)) P0' := by
    have hsub : List.Sublist P0' (L' ++ Q' :: rest').flatten :=
      List.sublist_flatten_of_mem (by simp [hL'eq])
    exact isChain_doorEq_of_sym (by omega) (hrel'.words P0' (by simp [hL'eq]))
      (hrel'.doors P0' (by simp [hL'eq])) (hrel'.classes.sublist hsub)
  have hB : (List.range' 3 (s - 2) ++ [2, 1]).length = s := by simp; omega
  have hhead' : P0'.head hP0'ne = (List.range' 3 (s - 2) ++ [2, 1]) ++ [0] := by
    rw [hP0'h]; unfold t0Word; simp [List.append_assoc]
  have hblk := getElem_of_door_chain (by omega : 2 ≤ s + 1) P0'
    (List.range' 3 (s - 2) ++ [2, 1]) 0 hB (head?_of_head hP0'ne hhead') hP0'door
    (s - 6) (by omega)
  have hP0mem : (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 6) ++ [0] ∈ L'.flatten := by
    rw [← hblk]
    exact List.mem_flatten.mpr ⟨P0', by simp [hL'eq], List.getElem_mem (by omega)⟩
  have hQmem : (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 6) ++ [0] ∈ (Q' :: rest').flatten := by
    rw [← hQeq]
    exact List.mem_flatten.mpr ⟨Q', List.mem_cons_self, List.head_mem hQ'ne⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v) (L'.flatten ++ (Q' :: rest').flatten) by
    rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hP0mem _ hQmem (List.IsRotated.refl _)

/-- **Base Collision Rule 2 (`forbid_1_zero_2m`)**: for ALL `m ≥ 4` (`s = 3m`),
no `IsSymChain (s+1)` contains `1, 0^{2m-1}` followed by a full cell (`[2, 0, 0, ...]` with `F1.length ≥ 3`). -/
theorem forbid_1_zero_2m {m : ℕ} (hm : 4 ≤ m)
    {L : List (List (List ℕ))} {Q F1 F2 : List (List ℕ)} {rest : List (List (List ℕ))}
    (hchain : IsSymChain (3 * m + 1) (L ++ Q :: F1 :: F2 :: rest))
    (hmap : L.map (fun P => 3 * m - P.length) =
      ((.z1 :: List.replicate (2 * m - 1) .z0).map (cellDef (3 * m))).flatten)
    (hQlen : Q.length = 3 * m - 2)
    (hF1len : F1.length = 3 * m)
    (hF2len : F2.length = 3 * m) : False := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  let cs : List CellSpec := .z1 :: List.replicate (2 * m - 1) .z0
  have hLne : L ≠ [] := by
    intro h; subst h; simp only [List.map_nil] at hmap
    have := congrArg List.length hmap; simp [cs, cellDef, oneCellDef] at this
  have hP0ne : L.head hLne ≠ [] := hchain.pieces_ne _ (by simp [List.head_mem])
  have hv0 : Perm0 (s + 1) ((L.head hLne).head hP0ne) :=
    hchain.words _ (by simp [List.head_mem]) _ (List.head_mem hP0ne)
  obtain ⟨f, hvf, hrel⟩ := hchain.align_word hv0 (t0Word_perm0 (by omega))
  let L' := L.map (List.map (List.map f))
  let Q' := Q.map (List.map f)
  let F1' := F1.map (List.map f)
  let F2' := F2.map (List.map f)
  let rest' := rest.map (List.map (List.map f))
  have hmap' : L'.map (fun P => s - P.length) = (cs.map (cellDef s)).flatten := by
    simp only [L', List.map_map, Function.comp_def, List.length_map]; exact hmap
  have hrel' : IsSymChain (s + 1) (L' ++ Q' :: F1' :: F2' :: rest') := by
    simpa [L', Q', F1', F2', rest', List.map_append] using hrel
  have hstart : ∀ hne : L' ≠ [], ∃ hp : L'.head hne ≠ [], (L'.head hne).head hp = (t0Word s).map id := by
    intro hne
    have hLhd : L'.head hne = (L.head hLne).map (List.map f) := List.head_map hne
    refine ⟨by rw [hLhd]; simpa using hP0ne, ?_⟩
    simp only [hLhd, List.head_map, hvf, List.map_id]
  obtain ⟨hQ'ne, hQ'h⟩ := cell_seq_extract (by omega : 9 ≤ s) cs
    (id_bij (s + 1)).1 (id_bij (s + 1)).2 hrel' hmap'
    (by simp [Q', hQlen]; omega) hstart (by simpa [L'] using hLne)
  -- `Q'.head = (t0Word s).map ν` where `ν = ghPerm s ∘ gPow s (2m - 1)`!
  let ν : ℕ → ℕ := fun x => gPerm s (hPerm s (gPow s (2 * m - 1) x))
  have hν_eq : (fun x => cellSeqPerm s cs x) = ν := by
    funext x; show ghPerm s (cellSeqPerm s (List.replicate (2 * m - 1) .z0) x) = _
    rw [cellSeqPerm_rep_z0]; rfl
  have hνbij := cellSeq_bij (by omega : 9 ≤ s) cs
  let νi := cellSeqInv s cs
  have hνbij' : (∀ x < s + 1, ν x < s + 1 ∧ νi (ν x) = x) ∧
      (∀ y < s + 1, νi y < s + 1 ∧ ν (νi y) = y) := by
    simpa [hν_eq, νi] using hνbij
  -- Relabel `Q' :: F1' :: F2' :: rest'` by `νi`, extract `F1'[0].head = rowStart s 1`, then `F1'[2]`!
  have hQsub : IsSymChain (s + 1) (Q' :: [F1', F2'] ++ rest') :=
    hrel'.infix ⟨L', [], by simp [List.append_assoc]⟩
  have hQrel : IsSymChain (s + 1) ((Q' :: [F1', F2'] ++ rest').map (List.map (List.map νi))) :=
    hQsub.map_bij hνbij'.2 hνbij'.1
  let Qr := Q'.map (List.map νi)
  let F1r := F1'.map (List.map νi)
  let F2r := F2'.map (List.map νi)
  have hQrne : Qr ≠ [] := by simpa [Qr] using hQ'ne
  have hQrh : Qr.head hQrne = t0Word s := by
    rw [List.head_map, hQ'h, List.map_map]
    conv_rhs => rw [← List.map_id (t0Word s)]
    exact List.map_congr_left fun x hx => by
      have := (hνbij'.1 x (((t0Word_perm0 (by omega)).2.2 x).mp hx)).2
      simpa [hν_eq] using this
  have hF1rne : F1r ≠ [] := hQrel.pieces_ne F1r (by simp [F1r])
  have hF2rne : F2r ≠ [] := hQrel.pieces_ne F2r (by simp [F2r])
  have hQrd : List.IsChain (DoorEq (s + 1)) Qr :=
    isChain_doorEq_of_sym (by omega) (hQrel.words Qr (by simp [Qr]))
      (hQrel.doors Qr (by simp [Qr])) (hQrel.classes.sublist (List.sublist_flatten_of_mem (by simp [Qr])))
  have hF1rd : List.IsChain (DoorEq (s + 1)) F1r :=
    isChain_doorEq_of_sym (by omega) (hQrel.words F1r (by simp [F1r]))
      (hQrel.doors F1r (by simp [F1r])) (hQrel.classes.sublist (List.sublist_flatten_of_mem (by simp [F1r])))
  have hF2rd : List.IsChain (DoorEq (s + 1)) F2r :=
    isChain_doorEq_of_sym (by omega) (hQrel.words F2r (by simp [F2r]))
      (hQrel.doors F2r (by simp [F2r])) (hQrel.classes.sublist (List.sublist_flatten_of_mem (by simp [F2r])))
  have hdisj_3 : ∀ i j (hi : i < 3) (hj : j < 3), i < j →
      ∀ u ∈ ([Qr, F1r, F2r][i]'(by omega)), ∀ v ∈ ([Qr, F1r, F2r][j]'(by omega)), ¬ u ~r v := by
    intro i j hi hj hij u hu v hv
    have hcl : List.Pairwise (fun a b => ¬ a ~r b) (Qr ++ (F1r ++ F2r)) := by
      have hsub := hQrel.infix (L' := [Qr, F1r, F2r]) ⟨[], rest'.map (List.map (List.map νi)), by simp [Qr, F1r, F2r]⟩
      simpa [List.flatten_cons, List.append_assoc] using hsub.classes
    have hpw := List.pairwise_append.mp hcl
    interval_cases i <;> interval_cases j <;> try omega
    · exact hpw.2.2 u hu v (List.mem_append_left _ hv)
    · exact hpw.2.2 u hu v (List.mem_append_right _ hv)
    · exact (List.pairwise_append.mp hpw.2.1).2.2 u hu v hv
  have hseam1 : WLink (s + 1) 3 (Qr.getLast hQrne) (F1r.head hF1rne) :=
    (List.isChain_cons_cons.mp hQrel.seams).1 hQrne hF1rne
  have hseam2 : WLink (s + 1) 3 (F1r.getLast hF1rne) (F2r.head hF2rne) :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hQrel.seams).2).1 hF1rne hF2rne
  have hUlen : (List.range' 3 (s - 2) ++ [2]).length = s + 1 - 2 := by simp; omega
  have hQrs : Qr.head hQrne = (List.range' 3 (s - 2) ++ [2]) ++ [1, 0] := by
    rw [hQrh, t0Word_split (by omega)]
  have hcba := d2_to_full_run_is_cba_0 (by omega : 5 ≤ s + 1) hUlen hQrne hQrs hQrd
    (by simp [Qr, Q', hQlen, s]) hF1rne hF1rd (by simp [F1r, F1', hF1len, s])
    hF2rne hF2rd (by simp [F2r, F2', hF2len, s])
    (hQrel.words Qr (by simp [Qr])) (hQrel.words F1r (by simp [F1r])) (hQrel.words F2r (by simp [F2r]))
    hseam1 hseam2 (hdisj_3 0 1 (by omega) (by omega) (by omega))
    (hdisj_3 0 2 (by omega) (by omega) (by omega))
    (hdisj_3 1 2 (by omega) (by omega) (by omega))
  have hF1rh : F1r.head hF1rne = ((t1Pref s).rotate (1 - 1) ++ [s]) ++ [0] := by
    rw [hcba, Nat.add_sub_cancel, cbaW_t0_exit (by omega) hQrne hQrh hQrd (by simp [Qr, Q', hQlen, s])]
    simp [rowStart]
  have hB1 : ((t1Pref s).rotate (1 - 1) ++ [s]).length = s := by
    rw [List.length_append, List.length_rotate, t1Pref_length (by omega)]; simp; omega
  have hF1r_blk2 : F1r[2]'(by simp [F1r, F1', hF1len]; omega) =
      ((t1Pref s).rotate (1 - 1) ++ [s]).rotate 2 ++ [0] :=
    getElem_of_door_chain (by omega : 2 ≤ s + 1) F1r ((t1Pref s).rotate (1 - 1) ++ [s]) 0 hB1
      (head?_of_head hF1rne hF1rh) hF1rd 2 (by simp [F1r, F1', hF1len]; omega)
  -- Map `F1r[2]` back via `ν` -> equals `t0Word s` by `perm_e_zero_2m_block2_eq_t0`!
  have hF1'_blk2 : F1'[2]'(by simp [F1', hF1len]; omega) = t0Word s := by
    have hmap2 := congrArg (List.map ν) hF1r_blk2
    have hL : (F1r[2]'(by simp [F1r, F1', hF1len]; omega)).map ν =
        F1'[2]'(by simp [F1', hF1len]; omega) := by
      simp only [F1r, List.getElem_map, List.map_map]
      conv_rhs => rw [← List.map_id (F1'[2]'(by simp [F1', hF1len]; omega))]
      exact List.map_congr_left fun x hx =>
        (hνbij'.2 x (((hrel'.words F1' (by simp) _ (List.getElem_mem _)).2.2 x).mp hx)).2
    rw [hL] at hmap2
    exact hmap2.trans (by
      have ht := perm_e_zero_2m_block2_eq_t0 (m := m) (e := 1) hm le_rfl (by omega)
      simpa [ν, hPow, iterPerm] using ht)
  -- Collides with `P0'[0] = t0Word s` inside `L'`!
  have hL'ne : L' ≠ [] := by simpa [L'] using hLne
  obtain ⟨hP0'ne, hP0'h⟩ := hstart hL'ne
  have hP0mem : t0Word s ∈ L'.flatten := by
    rw [← show (L'.head hL'ne).head hP0'ne = t0Word s by simpa using hP0'h]
    exact List.mem_flatten.mpr ⟨L'.head hL'ne, List.head_mem hL'ne, List.head_mem hP0'ne⟩
  have hF1mem : t0Word s ∈ (Q' :: F1' :: F2' :: rest').flatten := by
    rw [← hF1'_blk2]
    exact List.mem_flatten.mpr ⟨F1', by simp, List.getElem_mem _⟩
  have hpw := List.pairwise_append.mp (show List.Pairwise (fun u v => ¬ u ~r v) (L'.flatten ++ (Q' :: F1' :: F2' :: rest').flatten) by
    rw [← List.flatten_append]; exact hrel'.classes)
  exact hpw.2.2 _ hP0mem _ hF1mem (List.IsRotated.refl _)

end Superperm.Asymptotic.ModelChainExtract