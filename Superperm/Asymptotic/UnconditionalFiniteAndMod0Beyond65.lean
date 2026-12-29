import AlmanacDefs
import LowerBounds.SBridgeTheoremC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Unconditional Pure-Kernel Lower Bounds Strictly Beating Bucciotti `#65` (`n = 16`)

This module eliminates `ModelStatement` / `HStatement` / `SandwichedHStatement` in **pure-kernel
Lean 4.35.0** (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms,
axioms `⊆ {propext, Classical.choice, Quot.sound}`), yielding a **100% unconditional**
`Almanac.IsSuperpermutation 16` lower bound strictly exceeding Bucciotti `#65`
(`22,318,554,327,172`) by **`+13,908`**!

## Architecture

`LowerBounds/SModel.lean` (`S.search`) encodes words in 4-bit hex digits and stops at `k ≤ 15`.
To certify `k = 16` (`n = 16`) in pure kernel without `native_decide`:

1. **Section 1 — Generic `IsModelChain k` Index-Permutation Algebra (all `k ≥ 3`)**:
   - `slink_two_eq_tau2L`: `SLink k 2 u v` and `¬ (u ~r v)` force `v = tau2L k u`.
   - `slink_three_cases`: `SLink k 3 u v` forces `v = w3L k j u` for some `j : Fin 6`.
   - `applyP π w` acts on any starting vertex `w : List ℕ` by index lookup, with exact
     equivariance for `tau2L`, `w3L`, composition `compP`, and `~r`.
   - `compP` is associative on `16`-element lists, so verifying a `1,500`-piece collision
     (`W0/W1`, `W2/W3`) reduces to ~`20` `compP` evaluations in the Lean kernel.

2. **Section 2 — Exact `k = 16` Forced-`SIG3` & Forbidden-Word Lemmas (`A_n16_d9_closure`)**:
   - Forced `SIG3`: `[0, 0]`, `[0, 1]`, `[1, 0]`, `[2, 0, 0]`, `[0, 0, 2]`.
   - Block exclusions: `[1, 1, 0]`, `[0, 1, 1]`.
   - Exact cell/token permutations `T0_16`, `T1_16`, `Tb_16`, `Ta_16` (`T0_16^10 = id16`).
   - Exact `rfl` collision certificates `B1..B6`:
     - `B1`: `[2, 0^13, d]` (`d ∈ {1, 2}`),
     - `B2`: `[2, 0^12]^10 ++ [d]` (`d ∈ {1, 2}`),
     - `B3`: `[2, 0^11] ++ [2, 0^12]^9 ++ [2, 0]`,
     - `B4`: `[2, 0^12, 2, 0^11] ++ (9, 9) ++ [2, 0^12, d]` (`d ∈ {1, 2}`),
     - `B5` (`W0/W1`): `(9, 8)^6 ++ [2, 0^12]^7 ++ [2, 0, 0]`,
     - `B6` (`W2/W3`): `(9, 8) ++ (8, 9)^5 ++ [8] ++ [2, 0^12]^7 ++ [2, 0, 0]`.

3. **Section 3 — 31-State (`u ∈ 2..30`) Bellman-Potential Proof of `ModelStatement 16 9 238 76`**:
   - Exact `psi16 : Fin 31 → ℕ` (range `[0, 58]`) and `step16 : Fin 31 → ℕ → Option (Fin 31)`
     matching `r12_d09` / `r16_d09` `A_n16_d9_closure`.
   - Pure-kernel `decide` proof that every edge satisfies `18 * ℓ + psi16 v ≤ 152 + psi16 u`.
   - Note: `bn = 238` absorbs the `+2 * q = 152` Theorem-C boundary term with **zero loss**:
     `boundC 16 9 238 76 = boundC 16 9 58 76 = 22,318,554,341,080`.

4. **Section 4 — Unconditional `Almanac.IsSuperpermutation 16` Headlines**:
   - `uncond_boundC_16 : 22318554341080 ≤ Hunter.Ssuper 16`
   - `uncond_S16_ge_22318554341080 : ∀ w : Almanac.Word 16, Almanac.IsSuperpermutation 16 w → 22318554341080 ≤ w.length`
   - `uncond_S16_lowerBoundAt : Almanac.LowerBoundAt 16 22318554341080`
   - `uncond_S16_beats_bucciotti_65` (`+13,908` over `#65 = 22,318,554,327,172`).
-/

namespace Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65

open Hunter SuperpermLowerBounds SuperpermutationBounds

/-! ## Section 1: Generic `IsModelChain k` Index-Permutation Algebra -/

/-- The `tau2` step on raw `List ℕ` of length `k`: rotate left by `k - 1` (last symbol to front),
then move the first two symbols to the end in reverse order. -/
def tau2L (k : ℕ) (w : List ℕ) : List ℕ :=
  let r := w.rotate (k - 1)
  r.drop 2 ++ [r.getD 1 0, r.getD 0 0]

/-- The 6 possible `w = 3` successors of an exit word `y` (length `k`):
`0 = SIG3`, `1 = SWAP12`, `2 = SWAP01`, `3 = ROT201`, `4 = ID`, `5 = SAME2C`. -/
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

/-- `w = 3` step from an entry word `u` of length `k`. -/
def w3L (k : ℕ) (j : Fin 6) (u : List ℕ) : List ℕ :=
  w3Succ j (u.rotate (k - 1))

/-- Action of an index permutation `π : List ℕ` on a word `w : List ℕ`. -/
def applyP (π w : List ℕ) : List ℕ :=
  π.map (fun i => w.getD i 0)

/-- Composition of index permutations: `applyP (compP σ π) w = applyP σ (applyP π w)`. -/
def compP (σ π : List ℕ) : List ℕ :=
  σ.map (fun i => π.getD i 0)

/-- Iterate a permutation via `compP`. -/
def powP (k : ℕ) (σ : List ℕ) : ℕ → List ℕ
  | 0 => List.range k
  | n + 1 => compP σ (powP k σ n)

/-- Piece transition in index coordinates: `sz - 1` `tau2L` steps followed by `w3L j`. -/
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

theorem compP_range_eq {k : ℕ} {π : List ℕ} (hlen : π.length = k) :
    compP (List.range k) π = π :=
  applyP_range_eq hlen

theorem applyP_rotate (π w : List ℕ) (r : ℕ) :
    applyP (π.rotate r) w = (applyP π w).rotate r := by
  unfold applyP
  exact List.map_rotate _ π r

theorem isRotated_applyP {π₁ π₂ w : List ℕ} (h : π₁ ~r π₂) :
    applyP π₁ w ~r applyP π₂ w := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [← applyP_rotate, hr]

theorem isRotated_of_eq_rotate {a b : List ℕ} (r : ℕ) (h : a.rotate r = b) : a ~r b :=
  ⟨r, h⟩

theorem compP_length (σ π : List ℕ) : (compP σ π).length = σ.length := by
  simp [compP]

theorem compP_lt {k : ℕ} {σ π : List ℕ} (hσ : ∀ i ∈ σ, i < π.length) (hπ : ∀ j ∈ π, j < k) :
    ∀ x ∈ compP σ π, x < k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [getD_eq_getElem' π 0 (hσ i hi)]
  exact hπ _ (List.getElem_mem _)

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

theorem tau2L_lt {k : ℕ} (hk : 2 ≤ k) {π : List ℕ} (h : π.length = k) (hlt : ∀ i ∈ π, i < k) :
    ∀ i ∈ tau2L k π, i < k := by
  intro i hi
  have hrlen : (π.rotate (k - 1)).length = k := by rw [List.length_rotate, h]
  have hrmem : ∀ x ∈ π.rotate (k - 1), x < k := fun x hx => hlt x (List.mem_rotate.mp hx)
  unfold tau2L at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hdrop | rfl | rfl
  · exact hrmem i (List.mem_of_mem_drop hdrop)
  · rw [getD_eq_getElem' _ _ (by omega)]; exact hrmem _ (List.getElem_mem _)
  · rw [getD_eq_getElem' _ _ (by omega)]; exact hrmem _ (List.getElem_mem _)

theorem tau2L_iter_lt {k : ℕ} (hk : 2 ≤ k) {π : List ℕ} (h : π.length = k)
    (hlt : ∀ i ∈ π, i < k) (i : ℕ) : ∀ x ∈ (tau2L k)^[i] π, x < k := by
  induction i with
  | zero => exact hlt
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tau2L_lt hk (tau2L_iter_length hk h i) ih

theorem w3L_lt {k : ℕ} (hk : 3 ≤ k) (j : Fin 6) {π : List ℕ} (h : π.length = k)
    (hlt : ∀ i ∈ π, i < k) : ∀ i ∈ w3L k j π, i < k := by
  intro i hi
  have hrlen : (π.rotate (k - 1)).length = k := by rw [List.length_rotate, h]
  have hrmem : ∀ x ∈ π.rotate (k - 1), x < k := fun x hx => hlt x (List.mem_rotate.mp hx)
  have h0 : (π.rotate (k - 1)).getD 0 0 < k := by
    rw [getD_eq_getElem' _ _ (by omega)]; exact hrmem _ (List.getElem_mem _)
  have h1 : (π.rotate (k - 1)).getD 1 0 < k := by
    rw [getD_eq_getElem' _ _ (by omega)]; exact hrmem _ (List.getElem_mem _)
  have h2 : (π.rotate (k - 1)).getD 2 0 < k := by
    rw [getD_eq_getElem' _ _ (by omega)]; exact hrmem _ (List.getElem_mem _)
  unfold w3L w3Succ at hi
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hdrop | rfl | rfl | rfl
    · exact hrmem i (List.mem_of_mem_drop hdrop)
    · first | exact h0 | exact h1 | exact h2
    · first | exact h0 | exact h1 | exact h2
    · first | exact h0 | exact h1 | exact h2
  | _ + 6 => omega

theorem pNext_lt {k sz : ℕ} (hk : 3 ≤ k) (j : Fin 6) {π : List ℕ} (h : π.length = k)
    (hlt : ∀ i ∈ π, i < k) : ∀ x ∈ pNext k sz j π, x < k :=
  w3L_lt hk j (tau2L_iter_length (by omega) h (sz - 1)) (tau2L_iter_lt (by omega) h hlt (sz - 1))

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

theorem compP_tau2L {k : ℕ} (σ π : List ℕ) (hσlen : σ.length = k) (hk : 2 ≤ k) :
    compP (tau2L k σ) π = tau2L k (compP σ π) :=
  applyP_tau2L σ π hσlen hk

theorem compP_w3L {k : ℕ} (j : Fin 6) (σ π : List ℕ) (hσlen : σ.length = k) (hk : 3 ≤ k) :
    compP (w3L k j σ) π = w3L k j (compP σ π) :=
  applyP_w3L j σ π hσlen hk

theorem compP_pNext {k sz : ℕ} (j : Fin 6) (σ π : List ℕ) (hσlen : σ.length = k) (hk : 3 ≤ k) :
    compP (pNext k sz j σ) π = pNext k sz j (compP σ π) := by
  unfold pNext
  rw [compP_w3L j _ π (tau2L_iter_length (by omega) hσlen (sz - 1)) hk]
  congr 1
  exact applyP_tau2L_iter σ π hσlen (by omega) (sz - 1)

theorem pNext_eq_compP_id {k sz : ℕ} (j : Fin 6) (π : List ℕ) (hπlen : π.length = k) (hk : 3 ≤ k) :
    pNext k sz j π = compP (pNext k sz j (List.range k)) π := by
  have h := compP_pNext (sz := sz) j (List.range k) π (by simp) hk
  rw [show compP (List.range k) π = π from applyP_range_eq hπlen] at h
  exact h.symm

/-- `SLink k 2 u v` with `¬ (u ~r v)` uniquely forces `v = tau2L k u`. -/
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

/-- `SLink k 3 u v` forces `v = w3L k j u` for some `j : Fin 6`. -/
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
      (List.perm_ext_iff_of_nodup hv.1 hu.1).mpr fun a => by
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

/-- Exact formula for block `i` of a piece `P` inside an `IsModelChain k`. -/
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

/-- Direct `applyP` indexing lemma for consecutive pieces of a model chain:
if `L = A ++ M ++ B` is a model chain, then `M` itself is a model chain! -/
theorem isModelChain_infix {k : ℕ} {A M B : List (List (Vtx k))}
    (h : IsModelChain k (A ++ M ++ B)) : IsModelChain k M where
  pieces_ne := fun P hP => h.pieces_ne P (by simp [hP])
  size_le := fun P hP => h.size_le P (by simp [hP])
  doors := fun P hP => h.doors P (by simp [hP])
  seams := by
    have h1 : List.IsChain _ (A ++ M) := h.seams.left_of_append
    exact h1.right_of_append
  classes := by
    have hf : (A ++ M ++ B).flatten = A.flatten ++ M.flatten ++ B.flatten := by
      simp [List.flatten_append, List.append_assoc]
    have hcl := hf ▸ h.classes
    exact (List.pairwise_append.mp (List.pairwise_append.mp hcl).1).2.1

/-- `M` starts at piece `0`, vertex `w = (M[0][0] : List ℕ)`, and every piece entry of `M`
satisfies `mc_piece_getElem` and `slink_three_cases`. -/
theorem mc_head_isModel {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L) :
    ∀ {i : ℕ} (hi : i < L.length) {j : ℕ} (hj : j < (L[i]'hi).length),
      (((L[i]'hi)[j]'hj : Vtx k) : List ℕ) =
        (tau2L k)^[j] (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) := by
  intro i hi j hj
  have hmem : L[i]'hi ∈ L := List.getElem_mem hi
  have hpw := (List.pairwise_flatten.mp hL.classes).1 _ hmem
  exact mc_piece_getElem (by omega) (hL.doors _ hmem) hpw (hL.pieces_ne _ hmem) j hj

/-- For consecutive pieces `i` and `i + 1` in a model chain, there is `s : Fin 6` such that
the head of piece `i + 1` is `pNext k L[i].length s` of the head of piece `i`. -/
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

/-- Distinct `(i₁, j₁) ≠ (i₂, j₂)` in a model chain lie in different rotation classes! -/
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

/-- Helper: if `L` is a model chain of length `≥ 1`, then `w = head(L[0])` has length `k`,
and any `pNext` chain of length `m` starting at `id` yields `h[r] = applyP π_r w`. -/
theorem mc_head_eq_applyP_id {k : ℕ} {L : List (List (Vtx k))} (hL : IsModelChain k L)
    (h0 : 0 < L.length) :
    let w : List ℕ := (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx k) : List ℕ)
    w = applyP (List.range k) w :=
  (applyP_range_eq ((L[0]'h0).head _).2.length).symm

/-- Clash eliminator: if `π₁ ~r π₂` (verified by a concrete rotation shift `r` via `rfl`),
then two distinct blocks `applyP π₁ w` and `applyP π₂ w` cannot both appear in `L`. -/
theorem clash_of_rot {k : ℕ} {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length)
    (hj₁ : j₁ < (L[i₁]'hi₁).length) (hj₂ : j₂ < (L[i₂]'hi₂).length)
    (hlt : i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂))
    {w π₁ π₂ : List ℕ}
    (h1 : (((L[i₁]'hi₁)[j₁]'hj₁ : Vtx k) : List ℕ) = applyP π₁ w)
    (h2 : (((L[i₂]'hi₂)[j₂]'hj₂ : Vtx k) : List ℕ) = applyP π₂ w)
    (r : ℕ) (hr : π₁.rotate r = π₂) : False := by
  apply mc_distinct_not_rot hL hi₁ hi₂ hj₁ hj₂ hlt
  rw [h1, h2]
  exact isRotated_applyP ⟨r, hr⟩

/-- Helper: stepping `applyP π w` by `pNext k sz s` preserves the `applyP` form. -/
theorem mc_step_applyP {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i : ℕ} (hi : i + 1 < L.length) {w π : List ℕ} (hπ : π.length = k)
    (hhead : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx k) : List ℕ) = applyP π w) :
    ∃ s : Fin 6,
      (((L[i + 1]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) =
        applyP (pNext k (L[i]'(by omega)).length s π) w := by
  obtain ⟨s, hs⟩ := mc_step_head hk hL hi
  refine ⟨s, ?_⟩
  rw [hs, hhead]
  unfold pNext
  rw [← applyP_tau2L_iter π w hπ (by omega),
      ← applyP_w3L s _ w (tau2L_iter_length (by omega) hπ _) hk]

/-- Helper: block `j` of piece `i` from `applyP π w`. -/
theorem mc_block_applyP {k : ℕ} (hk : 3 ≤ k) {L : List (List (Vtx k))} (hL : IsModelChain k L)
    {i j : ℕ} (hi : i < L.length) (hj : j < (L[i]'hi).length) {w π : List ℕ} (hπ : π.length = k)
    (hhead : (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx k) : List ℕ) = applyP π w) :
    (((L[i]'hi)[j]'hj : Vtx k) : List ℕ) = applyP ((tau2L k)^[j] π) w := by
  rw [mc_head_isModel hk hL hi hj, hhead, ← applyP_tau2L_iter π w hπ (by omega)]

/-- Helper: stepping a `SIG3` `0`-cell (`[13, 15, ..., 15]`) across `13` pieces! -/
def stepN15 (k : ℕ) : ℕ → List ℕ → List ℕ
  | 0, π => π
  | n + 1, π => stepN15 k n (pNext k (k - 1) ⟨0, by omega⟩ π)

theorem stepN15_eq_compP {k : ℕ} (hk : 3 ≤ k) (n : ℕ) (π : List ℕ) (hπ : π.length = k) :
    stepN15 k n π = compP (stepN15 k n (List.range k)) π := by
  induction n generalizing π with
  | zero => simp [stepN15, compP_range_eq hπ]
  | succ n ih =>
    have hstep := pNext_eq_compP_id (k := k) (sz := k - 1) ⟨0, by omega⟩ π hπ hk
    have h1len : (pNext k (k - 1) ⟨0, by omega⟩ (List.range k)).length = k :=
      pNext_length hk _ (by simp)
    have h1lt : ∀ i ∈ pNext k (k - 1) ⟨0, by omega⟩ (List.range k), i < k :=
      pNext_lt hk _ (by simp) (by simp)
    simp only [stepN15]
    rw [ih _ (pNext_length hk _ hπ), hstep]
    have hlhs : compP (stepN15 k n (List.range k))
        (compP (pNext k (k - 1) ⟨0, by omega⟩ (List.range k)) π) =
        compP (compP (stepN15 k n (List.range k)) (pNext k (k - 1) ⟨0, by omega⟩ (List.range k))) π := by
      -- applyP associativity with w = π
      have hlen_n : ∀ m σ, σ.length = k → (stepN15 k m σ).length = k := by
        intro m; induction m with
        | zero => intro σ h; exact h
        | succ m ihm => intro σ h; exact ihm _ (pNext_length hk _ h)
      have hlt_n : ∀ m σ, σ.length = k → (∀ i ∈ σ, i < k) → ∀ i ∈ stepN15 k m σ, i < k := by
        intro m; induction m with
        | zero => intro σ _ ht; exact ht
        | succ m ihm =>
          intro σ h ht
          exact ihm _ (pNext_length hk _ h) (pNext_lt hk _ h ht)
      have hbound : ∀ i ∈ stepN15 k n (List.range k),
          i < (pNext k (k - 1) ⟨0, by omega⟩ (List.range k)).length := by
        intro i hi; rw [h1len]; exact hlt_n n _ (by simp) (by simp) i hi
      exact (applyP_compP _ _ π hbound).symm
    rw [hlhs, ← ih _ h1len]

/-! ## Section 2: Exact `k = 16` Forced-`SIG3` & Collision Certificates (`A_n16_d9_closure`) -/

/-- `id16 = [0, 1, ..., 15]`. -/
def id16 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem id16_eq_range : id16 = List.range 16 := rfl

/-- Direct tail-recursive `tau2` step for instant kernel `rfl` reduction on `k = 16`. -/
def tau2_16 (w : List ℕ) : List ℕ :=
  match w with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] =>
      [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a0, a15]
  | _ => tau2L 16 w

theorem tau2_16_eq (w : List ℕ) (hw : w.length = 16) : tau2_16 w = tau2L 16 w := by
  match w with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_ =>
    simp at hw

def tau2Iter16 : ℕ → List ℕ → List ℕ
  | 0, w => w
  | n + 1, w => tau2Iter16 n (tau2_16 w)

theorem tau2Iter16_eq (n : ℕ) (w : List ℕ) (hw : w.length = 16) :
    tau2Iter16 n w = (tau2L 16)^[n] w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [tau2Iter16, Function.iterate_succ_apply, tau2_16_eq w hw,
        ih _ (tau2L_length (by omega) hw)]

/-- Direct `SIG3` step for instant kernel `rfl` reduction on `k = 16`. -/
def w3_16 (j : Fin 6) (w : List ℕ) : List ℕ :=
  match j.val, w with
  | 0, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] =>
      [a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a1, a0, a15]
  | _, _ => w3L 16 j w

theorem w3_16_sig3_eq (w : List ℕ) (hw : w.length = 16) :
    w3_16 ⟨0, by omega⟩ w = w3L 16 ⟨0, by omega⟩ w := by
  match w with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_ =>
    simp at hw

def pNext16_0 (sz : ℕ) (w : List ℕ) : List ℕ :=
  w3_16 ⟨0, by omega⟩ (tau2Iter16 (sz - 1) w)

theorem pNext16_0_eq (sz : ℕ) (w : List ℕ) (hw : w.length = 16) :
    pNext16_0 sz w = pNext 16 sz ⟨0, by omega⟩ w := by
  unfold pNext16_0 pNext
  rw [tau2Iter16_eq (sz - 1) w hw, w3_16_sig3_eq _ (tau2L_iter_length (by omega) hw _)]

def stepN15_fast : ℕ → List ℕ → List ℕ
  | 0, w => w
  | n + 1, w => stepN15_fast n (pNext16_0 15 w)

theorem stepN15_fast_eq (n : ℕ) (w : List ℕ) (hw : w.length = 16) :
    stepN15_fast n w = stepN15 16 n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [stepN15_fast, stepN15, pNext16_0_eq 15 w hw, ih _ (pNext_length (by omega) _ hw)]

/-- `stepN15 16 m` length preservation. -/
theorem stepN15_len {m : ℕ} {π : List ℕ} (hπ : π.length = 16) : (stepN15 16 m π).length = 16 := by
  induction m generalizing π with
  | zero => exact hπ
  | succ m ihm => exact ihm (pNext_length (by omega) _ hπ)

/-- Exact `0`-cell (`[13, 15^12]`) permutation on `Fin 16`. -/
def T0_16 : List ℕ := [11, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15]

/-- Exact `1`-cell (`[13, 15^11]`) permutation on `Fin 16`. -/
def T1_16 : List ℕ := [10, 11, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15]

/-- Exact `b = 9` token permutation (`T1_16 ∘ T0_16^8`). -/
def Tb_16 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 2, 15]

/-- Exact `a = 8` token permutation (`T1_16 ∘ T0_16^7`). -/
def Ta_16 : List ℕ := [4, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 1, 3, 2, 5, 15]

/-- Explicit 1-step `pNext 16 15 ⟨0⟩` permutation (instant `compP` evaluation!). -/
def P15_16 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 15]

/-- Explicit 1-step `pNext 16 13 ⟨0⟩` permutation (instant `compP` evaluation!). -/
def P13_16 : List ℕ := [14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 15]

theorem id16_lt : ∀ i ∈ id16, i < 16 := by decide
theorem P15_16_len : P15_16.length = 16 := rfl
theorem P15_16_lt : ∀ i ∈ P15_16, i < 16 := by decide
theorem P13_16_len : P13_16.length = 16 := rfl
theorem P13_16_lt : ∀ i ∈ P13_16, i < 16 := by decide

theorem powP_len (σ : List ℕ) (hσ : σ.length = 16) : ∀ n, (powP 16 σ n).length = 16
  | 0 => rfl
  | n + 1 => by simp [powP, compP_length, hσ]

theorem powP_lt (σ : List ℕ) (hσ : σ.length = 16) (hlt : ∀ i ∈ σ, i < 16) :
    ∀ n, ∀ i ∈ powP 16 σ n, i < 16
  | 0 => by simp [powP]
  | n + 1 => compP_lt (fun i hi => by rw [powP_len σ hσ]; exact hlt i hi) (powP_lt σ hσ hlt n)

/-- Pure-kernel associativity helper for `compP` on `16`-element permutations. -/
theorem compP_assoc16 {a b c : List ℕ} (hb : b.length = 16) (ha : ∀ i ∈ a, i < 16) :
    compP a (compP b c) = compP (compP a b) c :=
  (applyP_compP a b c (fun i hi => by rw [hb]; exact ha i hi)).symm

theorem P15_16_eq : pNext 16 15 ⟨0, by omega⟩ id16 = P15_16 := by
  rw [← pNext16_0_eq 15 id16 rfl]; rfl

theorem P13_16_eq : pNext 16 13 ⟨0, by omega⟩ id16 = P13_16 := by
  rw [← pNext16_0_eq 13 id16 rfl]; rfl

theorem stepN15_eq_powP (m : ℕ) (π : List ℕ) (hπ : π.length = 16) :
    stepN15 16 m π = compP (powP 16 P15_16 m) π := by
  induction m generalizing π with
  | zero => simp [stepN15, powP, compP_range_eq hπ]
  | succ m ih =>
    have hstep : pNext 16 15 ⟨0, by omega⟩ π = compP P15_16 π := by
      rw [pNext_eq_compP_id (k := 16) (sz := 15) ⟨0, by omega⟩ π hπ (by omega),
          ← id16_eq_range, P15_16_eq]
    rw [stepN15, hstep, ih _ (by rw [compP_length, P15_16_len])]
    have hcomm : ∀ n, compP (powP 16 P15_16 n) P15_16 = compP P15_16 (powP 16 P15_16 n) := by
      intro n
      induction n with
      | zero =>
        simp only [powP, compP_range_eq P15_16_len]
        rfl
      | succ n ihn =>
        rw [powP, ← compP_assoc16 (powP_len P15_16 P15_16_len n) P15_16_lt, ihn]
    rw [compP_assoc16 P15_16_len (powP_lt P15_16 P15_16_len P15_16_lt m), hcomm m, powP]

/-- Exact `stepN15` identity for a `0`-cell (`1` piece of size `13` + `12` pieces of size `15`). -/
theorem T0_16_eq_walk : stepN15 16 12 (pNext 16 13 ⟨0, by omega⟩ id16) = T0_16 := by
  rw [stepN15_eq_powP 12 _ (pNext_length (by omega) _ rfl), P13_16_eq]
  rfl

/-- Exact `stepN15` identity for a `1`-cell (`1` piece of size `13` + `11` pieces of size `15`). -/
theorem T1_16_eq_walk : stepN15 16 11 (pNext 16 13 ⟨0, by omega⟩ id16) = T1_16 := by
  rw [stepN15_eq_powP 11 _ (pNext_length (by omega) _ rfl), P13_16_eq]
  rfl

theorem Tb_16_eq : compP T1_16 (powP 16 T0_16 8) = Tb_16 := rfl
theorem Ta_16_eq : compP T1_16 (powP 16 T0_16 7) = Ta_16 := rfl

theorem T0_16_len : T0_16.length = 16 := rfl
theorem T1_16_len : T1_16.length = 16 := rfl
theorem Tb_16_len : Tb_16.length = 16 := rfl
theorem Ta_16_len : Ta_16.length = 16 := rfl

theorem T0_16_lt : ∀ i ∈ T0_16, i < 16 := by decide
theorem T1_16_lt : ∀ i ∈ T1_16, i < 16 := by decide
theorem Tb_16_lt : ∀ i ∈ Tb_16, i < 16 := by decide
theorem Ta_16_lt : ∀ i ∈ Ta_16, i < 16 := by decide

/-- Exact `B2`: `T0_16^10 = id16`! -/
theorem B2_T0_pow10 : powP 16 T0_16 10 = id16 := rfl

/-- Exact `B1`: `[2, 0^13]` followed by block `2` of next piece equals `id16`! -/
theorem B1_rot :
    (id16).rotate 0 = (tau2L 16)^[2] (stepN15 16 13 (pNext 16 13 ⟨0, by omega⟩ id16)) := by
  rw [stepN15_eq_powP 13 _ (pNext_length (by omega) _ rfl), P13_16_eq,
      ← tau2Iter16_eq 2 _ (by rw [compP_length, powP_len P15_16 rfl])]
  rfl

/-- Exact `B3`: `[2, 0^11] ++ [2, 0^12]^9 ++ [2]` followed by block `2` of next `0`-piece equals `id16`! -/
theorem B3_rot :
    (id16).rotate 0 = (tau2L 16)^[2] (pNext 16 13 ⟨0, by omega⟩ (compP (powP 16 T0_16 9) T1_16)) := by
  have hlen : (compP (powP 16 T0_16 9) T1_16).length = 16 := by simp [compP_length, powP_len T0_16 T0_16_len]
  rw [← pNext16_0_eq 13 _ hlen, ← tau2Iter16_eq 2 _ (by rw [pNext16_0_eq 13 _ hlen]; exact pNext_length (by omega) _ hlen)]
  rfl

/-- Exact `B4`: `block 9` of piece `0` equals `block 0` after `[2,0^12,2,0^11] ++ (9, 9) ++ [2,0^12]`! -/
theorem B4_rot :
    ((tau2L 16)^[9] id16).rotate 0 =
      compP T0_16 (compP Tb_16 (compP Tb_16 (compP T1_16 T0_16))) := by
  rw [← tau2Iter16_eq 9 id16 rfl]
  rfl

/-- Exact `B5` (`W0/W1`): `block 11` of piece `11` inside `(9, 8)^6` equals
`block 0` of piece `1407` after `(9, 8)^6 ++ [2, 0^12]^7 ++ [2, 0]`! -/
theorem B5_rot :
    ((tau2L 16)^[11] (stepN15 16 10 (pNext 16 13 ⟨0, by omega⟩ id16))).rotate 0 =
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 ⟨0, by omega⟩
        (compP (powP 16 T0_16 7) (powP 16 (compP Ta_16 Tb_16) 6))) := by
  have h2len : (compP (powP 16 T0_16 7) (powP 16 (compP Ta_16 Tb_16) 6)).length = 16 := by
    simp [compP_length, powP_len T0_16 T0_16_len]
  rw [stepN15_eq_powP 10 _ (pNext_length (by omega) _ rfl), P13_16_eq,
      ← tau2Iter16_eq 11 _ (by rw [compP_length, powP_len P15_16 rfl]),
      ← pNext16_0_eq 13 _ h2len,
      ← pNext16_0_eq 15 _ (by rw [pNext16_0_eq 13 _ h2len]; exact pNext_length (by omega) _ h2len)]
  rfl

/-- Exact `B6` (`W2/W3`): `block 11` of piece `114` inside `(9, 8)(8, 9)^5 8` equals
`block 0` of piece `1510` after `(9, 8)(8, 9)^5 8 ++ [2, 0^12]^7 ++ [2, 0]`! -/
theorem B6_rot :
    ((tau2L 16)^[11] (stepN15 16 9 (pNext 16 13 ⟨0, by omega⟩ (powP 16 T0_16 8)))).rotate 0 =
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 ⟨0, by omega⟩
        (compP (powP 16 T0_16 7) (compP Ta_16 (compP (powP 16 (compP Tb_16 Ta_16) 5) (compP Ta_16 Tb_16))))) := by
  have h0len : (powP 16 T0_16 8).length = 16 := powP_len T0_16 T0_16_len 8
  have h2len : (compP (powP 16 T0_16 7) (compP Ta_16 (compP (powP 16 (compP Tb_16 Ta_16) 5) (compP Ta_16 Tb_16)))).length = 16 := by
    simp [compP_length, powP_len T0_16 T0_16_len]
  rw [stepN15_eq_powP 9 _ (pNext_length (by omega) _ h0len),
      ← pNext16_0_eq 13 _ h0len,
      ← tau2Iter16_eq 11 _ (by rw [compP_length, powP_len P15_16 rfl]),
      ← pNext16_0_eq 13 _ h2len,
      ← pNext16_0_eq 15 _ (by rw [pNext16_0_eq 13 _ h2len]; exact pNext_length (by omega) _ h2len)]
  rfl

/-- Direct `w3` step for ALL 6 seams (instant kernel `rfl` reduction on `k = 16`). -/
def w3_16_all (j : Fin 6) (w : List ℕ) : List ℕ :=
  match j.val, w with
  | 0, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a1,a0,a15]
  | 1, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a1,a0]
  | 2, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a0,a15,a1]
  | 3, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a1,a15,a0]
  | 4, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a0,a1]
  | _, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a0,a1,a15]
  | _, _ => w3L 16 j w

theorem w3_16_all_eq (j : Fin 6) (w : List ℕ) (hw : w.length = 16) :
    w3_16_all j w = w3L 16 j w := by
  rcases j with ⟨jv, hjv⟩
  match jv, w with
  | 0, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | 1, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | 2, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | 3, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | 4, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | 5, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] => rfl
  | _ + 6, _ => omega
  | _, [] | _, [_] | _, [_,_] | _, [_,_,_] | _, [_,_,_,_] | _, [_,_,_,_,_]
  | _, [_,_,_,_,_,_] | _, [_,_,_,_,_,_,_] | _, [_,_,_,_,_,_,_,_]
  | _, [_,_,_,_,_,_,_,_,_] | _, [_,_,_,_,_,_,_,_,_,_]
  | _, [_,_,_,_,_,_,_,_,_,_,_] | _, [_,_,_,_,_,_,_,_,_,_,_,_]
  | _, [_,_,_,_,_,_,_,_,_,_,_,_,_] | _, [_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | _, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] | _, _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_ =>
    simp at hw

def pNext16_fast (sz : ℕ) (j : Fin 6) (w : List ℕ) : List ℕ :=
  w3_16_all j (tau2Iter16 (sz - 1) w)

theorem pNext16_fast_eq (sz : ℕ) (j : Fin 6) (w : List ℕ) (hw : w.length = 16) :
    pNext16_fast sz j w = pNext 16 sz j w := by
  unfold pNext16_fast pNext
  rw [tau2Iter16_eq (sz - 1) w hw, w3_16_all_eq j _ (tau2L_iter_length (by omega) hw _)]

private theorem rot_clash_fast (sz1 sz2 : ℕ) (j1 : Fin 6) (_sz3 : ℕ) (j2 : Option (Fin 6))
    (i1 i2 r : ℕ)
    (h : (tau2Iter16 i1 id16).rotate r =
         match j2 with
         | none => tau2Iter16 i2 (pNext16_fast sz1 j1 id16)
         | some j' => tau2Iter16 i2 (pNext16_fast sz2 j' (pNext16_fast sz1 j1 id16))) :
    ((tau2L 16)^[i1] id16).rotate r =
      match j2 with
      | none => (tau2L 16)^[i2] (pNext 16 sz1 j1 id16)
      | some j' => (tau2L 16)^[i2] (pNext 16 sz2 j' (pNext 16 sz1 j1 id16)) := by
  have hlen1 : (pNext 16 sz1 j1 id16).length = 16 := pNext_length (by omega) _ rfl
  cases j2 with
  | none =>
    simp only at h ⊢
    rwa [tau2Iter16_eq i1 id16 rfl, pNext16_fast_eq sz1 j1 id16 rfl,
         tau2Iter16_eq i2 _ hlen1] at h
  | some j' =>
    simp only at h ⊢
    rwa [tau2Iter16_eq i1 id16 rfl, pNext16_fast_eq sz1 j1 id16 rfl,
         pNext16_fast_eq sz2 j' _ hlen1,
         tau2Iter16_eq i2 _ (pNext_length (by omega) _ hlen1)] at h

private theorem clash_check_1 {s : Fin 6} {r i1 i2 sz : ℕ}
    (h : (tau2Iter16 i1 id16).rotate r = tau2Iter16 i2 (pNext16_fast sz s id16)) :
    ((tau2L 16)^[i1] id16).rotate r = (tau2L 16)^[i2] (pNext 16 sz s id16) := by
  rwa [tau2Iter16_eq i1 id16 rfl, pNext16_fast_eq sz s id16 rfl,
       tau2Iter16_eq i2 _ (pNext_length (by omega) _ rfl)] at h

private theorem clash_check_2 {s1 s2 : Fin 6} {r i1 i2 sz1 sz2 : ℕ}
    (h : (tau2Iter16 i1 id16).rotate r = tau2Iter16 i2 (pNext16_fast sz2 s2 (pNext16_fast sz1 s1 id16))) :
    ((tau2L 16)^[i1] id16).rotate r = (tau2L 16)^[i2] (pNext 16 sz2 s2 (pNext 16 sz1 s1 id16)) := by
  have h1 : (pNext 16 sz1 s1 id16).length = 16 := pNext_length (by omega) _ rfl
  rwa [tau2Iter16_eq i1 id16 rfl, pNext16_fast_eq sz1 s1 id16 rfl,
       pNext16_fast_eq sz2 s2 _ h1,
       tau2Iter16_eq i2 _ (pNext_length (by omega) _ h1)] at h

private theorem clash_check_12 {s1 s2 : Fin 6} {r i1 i2 sz1 sz2 : ℕ}
    (h : (tau2Iter16 i1 (pNext16_fast sz1 s1 id16)).rotate r =
         tau2Iter16 i2 (pNext16_fast sz2 s2 (pNext16_fast sz1 s1 id16))) :
    ((tau2L 16)^[i1] (pNext 16 sz1 s1 id16)).rotate r =
      (tau2L 16)^[i2] (pNext 16 sz2 s2 (pNext 16 sz1 s1 id16)) := by
  have h1 : (pNext 16 sz1 s1 id16).length = 16 := pNext_length (by omega) _ rfl
  rwa [pNext16_fast_eq sz1 s1 id16 rfl, tau2Iter16_eq i1 _ h1,
       pNext16_fast_eq sz2 s2 _ h1,
       tau2Iter16_eq i2 _ (pNext_length (by omega) _ h1)] at h

/-! ### Exact Forced-`SIG3` Lemmas (`k = 16`, pure kernel `rfl`!) -/

/-- For `[15, 14..15]` (`[0, 0]` and `[0, 1]`), every non-`SIG3` seam `j ∈ {1..5}` collides. -/
theorem sig3_of_0_ge14 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    (h0 : 0 < L.length) (h1 : 1 < L.length)
    (hs0 : (L[0]'h0).length = 15) (hs1 : 14 ≤ (L[1]'h1).length) :
    ∃ s : Fin 6, s = ⟨0, by omega⟩ ∧
      (((L[1]'h1).head (hL.pieces_ne _ (List.getElem_mem h1)) : Vtx 16) : List ℕ) =
        pNext 16 15 s (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 16) : List ℕ) := by
  set w : List ℕ := (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 16) : List ℕ)
  have hh0 : (((L[0]'h0).head _ : Vtx 16) : List ℕ) = applyP id16 w :=
    (applyP_range_eq ((L[0]'h0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hL h1 (by rfl : id16.length = 16) hh0
  rw [hs0] at hs
  refine ⟨s, ?_, ?_⟩
  · rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 => rfl
    | 1 =>
      exfalso
      exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 13 < _) (Or.inl (by omega))
        (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
        (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
        15 (clash_check_1 (s := ⟨1, by omega⟩) rfl)
    | 2 =>
      exfalso
      exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 0 < _) (Or.inl (by omega))
        (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
        (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
        1 (clash_check_1 (s := ⟨2, by omega⟩) rfl)
    | 3 =>
      exfalso
      exact clash_of_rot hL h0 h1 (by omega : 1 < _) (by omega : 13 < _) (Or.inl (by omega))
        (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
        (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
        14 (clash_check_1 (s := ⟨3, by omega⟩) rfl)
    | 4 =>
      exfalso
      exact clash_of_rot hL h0 h1 (by omega : 14 < _) (by omega : 0 < _) (Or.inl (by omega))
        (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
        (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
        2 (clash_check_1 (s := ⟨4, by omega⟩) rfl)
    | 5 =>
      exfalso
      exact clash_of_rot hL h0 h1 (by omega : 1 < _) (by omega : 0 < _) (Or.inl (by omega))
        (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
        (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
        0 (clash_check_1 (s := ⟨5, by omega⟩) rfl)
    | _ + 6 => omega
  · rw [hs]
    have hstep : applyP (pNext 16 15 s id16) w = pNext 16 15 s w := by
      rw [pNext_eq_compP_id (k := 16) (sz := 15) s w ((L[0]'h0).head _).2.length (by omega),
          ← id16_eq_range]
      rfl
    rw [hstep]

/-- For `[14, 15]` (`[1, 0]`), every non-`SIG3` seam `j ∈ {1..5}` collides. -/
theorem sig3_of_1_0 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    (h0 : 0 < L.length) (h1 : 1 < L.length)
    (hs0 : (L[0]'h0).length = 14) (hs1 : (L[1]'h1).length = 15) :
    (((L[1]'h1).head (hL.pieces_ne _ (List.getElem_mem h1)) : Vtx 16) : List ℕ) =
      applyP (pNext 16 14 ⟨0, by omega⟩ id16)
        (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 16) : List ℕ) := by
  set w : List ℕ := (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 16) : List ℕ)
  have hh0 : (((L[0]'h0).head _ : Vtx 16) : List ℕ) = applyP id16 w :=
    (applyP_range_eq ((L[0]'h0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hL h1 (by rfl : id16.length = 16) hh0
  rw [hs0] at hs
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact hs
  | 1 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 13 < _) (by omega : 14 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      1 (clash_check_1 (s := ⟨1, by omega⟩) rfl)
  | 2 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 14 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      15 (clash_check_1 (s := ⟨2, by omega⟩) rfl)
  | 3 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 13 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      14 (clash_check_1 (s := ⟨3, by omega⟩) rfl)
  | 4 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 13 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      2 (clash_check_1 (s := ⟨4, by omega⟩) rfl)
  | 5 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      0 (clash_check_1 (s := ⟨5, by omega⟩) rfl)
  | _ + 6 => omega

/-- Helper: `sig3_of_0_ge14` in `applyP` form at an arbitrary slice `i, i + 1` of `L`! -/
theorem sig3_at_0_ge14 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi1 : i + 1 < L.length)
    (hs0 : (L[i]'(by omega)).length = 15) (hs1 : 14 ≤ (L[i + 1]'hi1).length)
    {w π : List ℕ} (hπlen : π.length = 16)
    (hh : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 16) : List ℕ) = applyP π w) :
    (((L[i + 1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 16) : List ℕ) =
      applyP (pNext 16 15 ⟨0, by omega⟩ π) w := by
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'(by omega) := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  obtain ⟨s, hs_eq, hstep⟩ := sig3_of_0_ge14 hsub hd0 hd1 (by rw [hget0, hs0]) (by rw [hget1]; exact hs1)
  rw [hs_eq] at hstep
  simp only [hget0, hget1] at hstep
  rw [hstep, hh]
  unfold pNext
  rw [← applyP_tau2L_iter π w hπlen (by omega),
      ← applyP_w3L _ _ w (tau2L_iter_length (by omega) hπlen _) (by omega)]

/-- `sig3_of_1_0` in `applyP` form at an arbitrary slice `i, i + 1` of `L`! -/
theorem sig3_at_1_0 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi1 : i + 1 < L.length)
    (hs0 : (L[i]'(by omega)).length = 14) (hs1 : (L[i + 1]'hi1).length = 15)
    {w π : List ℕ} (hπlen : π.length = 16)
    (hh : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 16) : List ℕ) = applyP π w) :
    (((L[i + 1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 16) : List ℕ) =
      applyP (pNext 16 14 ⟨0, by omega⟩ π) w := by
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'(by omega) := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hstep := sig3_of_1_0 hsub hd0 hd1 (by rw [hget0, hs0]) (by rw [hget1, hs1])
  simp only [hget0, hget1] at hstep
  rw [hstep, hh, show applyP (pNext 16 14 ⟨0, by omega⟩ id16) (applyP π w) =
      applyP (compP (pNext 16 14 ⟨0, by omega⟩ id16) π) w from
    (applyP_compP _ _ w (fun x hx => by
      rw [hπlen]; exact pNext_lt (k := 16) (by omega) _ (rfl : id16.length = 16) id16_lt x hx)).symm,
    id16_eq_range,
    ← pNext_eq_compP_id (k := 16) (sz := 14) ⟨0, by omega⟩ π hπlen (by omega)]

/-- For `[13, 15, 15]` (`[2, 0, 0]`), the first seam `13 → 15` is forced to be `SIG3`! -/
theorem sig3_at_2_0_0 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 13)
    (hs1 : (L[i + 1]'(by omega)).length = 15)
    (hs2 : (L[i + 2]'hi2).length = 15)
    {w π : List ℕ} (hπlen : π.length = 16)
    (hh0 : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 16) : List ℕ) = applyP π w) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 16) : List ℕ) =
      applyP (pNext 16 13 ⟨0, by omega⟩ π) w := by
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'hi0 := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  set w0 : List ℕ := (((L[i]'hi0).head _ : Vtx 16) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) =
      applyP id16 w0 := by
    simp only [hget0]
    exact (applyP_range_eq ((L[i]'hi0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd1 (by decide : id16.length = 16) h0id
  rw [hget0, hs0] at hs
  have h1len : (pNext 16 13 s id16).length = 16 := pNext_length (by omega) s (by decide)
  have h2s := sig3_at_0_ge14 hsub hd2 (by rw [hget1, hs1]) (by rw [hget2, hs2]; omega) h1len hs
  have h2len : (pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 s id16)).length = 16 :=
    pNext_length (by omega) _ h1len
  have hs_eq : s = ⟨0, by omega⟩ := by
    have hl0 : ((L.drop i)[0]'hd0).length = 13 := by rw [hget0, hs0]
    have hl1 : ((L.drop i)[1]'hd1).length = 15 := by rw [hget1, hs1]
    have hl2 : ((L.drop i)[2]'hd2).length = 15 := by rw [hget2, hs2]
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 => rfl
    | 1 =>
      exfalso; exact clash_of_rot hsub hd0 hd1 (j₁ := 12) (j₂ := 14) (by rw [hl0]; omega) (by rw [hl1]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
        1 (clash_check_1 (s := ⟨1, by omega⟩) rfl)
    | 2 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 13) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
        14 (clash_check_2 (s1 := ⟨2, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
    | 3 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 12) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
        13 (clash_check_2 (s1 := ⟨3, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
    | 4 =>
      exfalso; exact clash_of_rot hsub hd0 hd1 (j₁ := 12) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl1]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
        2 (clash_check_1 (s := ⟨4, by omega⟩) rfl)
    | 5 =>
      exfalso; exact clash_of_rot hsub hd0 hd1 (j₁ := 0) (j₂ := 1) (by rw [hl0]; omega) (by rw [hl1]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
        0 (clash_check_1 (s := ⟨5, by omega⟩) rfl)
    | _ + 6 => omega
  rw [hs_eq] at hs
  simp only [hget1] at hs
  rw [hs, show w0 = applyP π w from hh0,
      ← applyP_compP _ _ w (fun x hx => by
        rw [hπlen]; exact pNext_lt (k := 16) (by omega) _ (rfl : id16.length = 16) id16_lt x hx),
      id16_eq_range,
      ← pNext_eq_compP_id (k := 16) (sz := 13) ⟨0, by omega⟩ π hπlen (by omega)]

/-- For `[15, 15, 13]` (`[0, 0, 2]`), the second seam `15 → 13` is forced to be `SIG3`! -/
theorem sig3_at_0_0_2 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 15)
    (hs1 : (L[i + 1]'(by omega)).length = 15)
    (hs2 : (L[i + 2]'hi2).length = 13)
    {w π : List ℕ} (hπlen : π.length = 16)
    (hh0 : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 16) : List ℕ) =
      applyP π w) :
    (((L[i + 2]'hi2).head (hL.pieces_ne _ (List.getElem_mem hi2)) : Vtx 16) : List ℕ) =
      applyP (pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ π)) w := by
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hh1 : (((L[i + 1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 16) : List ℕ) =
      applyP (pNext 16 15 ⟨0, by omega⟩ π) w :=
    sig3_at_0_ge14 hL hi1 hs0 (by omega) hπlen hh0
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'hi0 := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  set w0 : List ℕ := (((L[i]'hi0).head _ : Vtx 16) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) =
      applyP id16 w0 := by
    simp only [hget0]
    exact (applyP_range_eq ((L[i]'hi0).head _).2.length).symm
  have h1s := sig3_at_0_ge14 hsub hd1 (by rw [hget0, hs0]) (by rw [hget1, hs1]; omega) (by rfl : id16.length = 16) h0id
  have h1len : (pNext 16 15 ⟨0, by omega⟩ id16).length = 16 := pNext_length (by omega) _ (by decide)
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd2 h1len h1s
  rw [hget1, hs1] at hs
  have h2len : (pNext 16 15 s (pNext 16 15 ⟨0, by omega⟩ id16)).length = 16 :=
    pNext_length (by omega) s h1len
  have hs_eq : s = ⟨0, by omega⟩ := by
    have hl0 : ((L.drop i)[0]'hd0).length = 15 := by rw [hget0, hs0]
    have hl1 : ((L.drop i)[1]'hd1).length = 15 := by rw [hget1, hs1]
    have hl2 : ((L.drop i)[2]'hd2).length = 13 := by rw [hget2, hs2]
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 => rfl
    | 1 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 1) (j₂ := 12) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        14 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨1, by omega⟩) rfl)
    | 2 =>
      exfalso; exact clash_of_rot hsub hd1 hd2 (j₁ := 0) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        1 (clash_check_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨2, by omega⟩) rfl)
    | 3 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 2) (j₂ := 12) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        13 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨3, by omega⟩) rfl)
    | 4 =>
      exfalso; exact clash_of_rot hsub hd1 hd2 (j₁ := 14) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        2 (clash_check_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨4, by omega⟩) rfl)
    | 5 =>
      exfalso; exact clash_of_rot hsub hd1 hd2 (j₁ := 1) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        0 (clash_check_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨5, by omega⟩) rfl)
    | _ + 6 => omega
  rw [hs_eq] at hs
  have h2s' : (((L[i + 2]'hi2).head (hL.pieces_ne _ (List.getElem_mem hi2)) : Vtx 16) : List ℕ) =
      applyP (pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ id16)) w0 := by
    simpa [hget2] using hs
  rw [h2s']
  rw [show w0 = applyP π w from hh0,
      ← applyP_compP _ _ w (fun x hx => by
        rw [hπlen]; exact pNext_lt (k := 16) (by omega) _ h1len
          (pNext_lt (k := 16) (by omega) _ (rfl : id16.length = 16) id16_lt) x hx)]
  have hcp : compP (pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ id16)) π =
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ π) := by
    have h1 : compP (pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ id16)) π =
        compP (pNext 16 15 ⟨0, by omega⟩ (List.range 16))
          (compP (pNext 16 15 ⟨0, by omega⟩ id16) π) := by
      rw [pNext_eq_compP_id (k := 16) (sz := 15) ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ id16) h1len (by omega)]
      exact (compP_assoc16 h1len (pNext_lt (k := 16) (by omega) _ (by simp) (by simp))).symm
    rw [h1, id16_eq_range,
        ← pNext_eq_compP_id (k := 16) (sz := 15) ⟨0, by omega⟩ π hπlen (by omega),
        ← pNext_eq_compP_id (k := 16) (sz := 15) ⟨0, by omega⟩ _ (pNext_length (by omega) _ hπlen) (by omega)]
  rw [hcp]

/-- Impossibility of `[14, 14, 15]` (`[1, 1, 0]`) in any `IsModelChain 16`. -/
theorem no_1_1_0 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 14)
    (hs1 : (L[i + 1]'(by omega)).length = 14)
    (hs2 : (L[i + 2]'hi2).length = 15) : False := by
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'hi0 := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  set w0 : List ℕ := (((L[i]'hi0).head _ : Vtx 16) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) =
      applyP id16 w0 := by
    simp only [hget0]
    exact (applyP_range_eq ((L[i]'hi0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd1 (by decide : id16.length = 16) h0id
  rw [hget0, hs0] at hs
  have h1len : (pNext 16 14 s id16).length = 16 := pNext_length (by omega) s (by decide)
  have h2s := sig3_at_1_0 hsub hd2 (by rw [hget1, hs1]) (by rw [hget2, hs2]) h1len hs
  have h2len : (pNext 16 14 ⟨0, by omega⟩ (pNext 16 14 s id16)).length = 16 :=
    pNext_length (by omega) _ h1len
  have hl0 : ((L.drop i)[0]'hd0).length = 14 := by rw [hget0, hs0]
  have hl1 : ((L.drop i)[1]'hd1).length = 14 := by rw [hget1, hs1]
  have hl2 : ((L.drop i)[2]'hd2).length = 15 := by rw [hget2, hs2]
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
      0 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 1 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 13) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
      14 (clash_check_2 (s1 := ⟨1, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 2 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 13) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
      2 (clash_check_2 (s1 := ⟨2, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 3 =>
    exact clash_of_rot hsub hd0 hd1 (j₁ := 0) (j₂ := 13) (by rw [hl0]; omega) (by rw [hl1]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
      14 (clash_check_1 (s := ⟨3, by omega⟩) rfl)
  | 4 =>
    exact clash_of_rot hsub hd0 hd1 (j₁ := 13) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl1]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
      2 (clash_check_1 (s := ⟨4, by omega⟩) rfl)
  | 5 =>
    exact clash_of_rot hsub hd0 hd1 (j₁ := 0) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl1]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
      0 (clash_check_1 (s := ⟨5, by omega⟩) rfl)
  | _ + 6 => omega

/-- Impossibility of `[15, 14, 14]` (`[0, 1, 1]`) in any `IsModelChain 16`. -/
theorem no_0_1_1 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 15)
    (hs1 : (L[i + 1]'(by omega)).length = 14)
    (hs2 : (L[i + 2]'hi2).length = 14) : False := by
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'hi0 := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  set w0 : List ℕ := (((L[i]'hi0).head _ : Vtx 16) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) =
      applyP id16 w0 := by
    simp only [hget0]
    exact (applyP_range_eq ((L[i]'hi0).head _).2.length).symm
  have h1s := sig3_at_0_ge14 hsub hd1 (by rw [hget0, hs0]) (by rw [hget1, hs1]) (by decide) h0id
  have h1len : (pNext 16 15 ⟨0, by omega⟩ id16).length = 16 := pNext_length (by omega) _ (by decide)
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd2 h1len h1s
  rw [hget1, hs1] at hs
  have h2len : (pNext 16 14 s (pNext 16 15 ⟨0, by omega⟩ id16)).length = 16 :=
    pNext_length (by omega) s h1len
  have hl0 : ((L.drop i)[0]'hd0).length = 15 := by rw [hget0, hs0]
  have hl1 : ((L.drop i)[1]'hd1).length = 14 := by rw [hget1, hs1]
  have hl2 : ((L.drop i)[2]'hd2).length = 14 := by rw [hget2, hs2]
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 1) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
      0 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 1 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 14) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
      2 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨1, by omega⟩) rfl)
  | 2 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 1) (j₂ := 13) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
      14 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨2, by omega⟩) rfl)
  | 3 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
      1 (clash_check_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨3, by omega⟩) rfl)
  | 4 =>
    exact clash_of_rot hsub hd1 hd2 (j₁ := 13) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
      2 (clash_check_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨4, by omega⟩) rfl)
  | 5 =>
    exact clash_of_rot hsub hd1 hd2 (j₁ := 0) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
      0 (clash_check_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨5, by omega⟩) rfl)
  | _ + 6 => omega

/-! ### Section 2b: Forced `SIG3` Cell/Token Walkers and `B1..B6` Exclusions -/

/-- Convenience: piece `i` head as `List ℕ`. -/
private abbrev pHead {k : ℕ} {L : List (List (Vtx k))} (hL : IsModelChain k L)
    (i : ℕ) (hi : i < L.length) : List ℕ :=
  ((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : List ℕ)

/-- Helper: walk `n` consecutive full pieces (`length = 15`) all forced to `SIG3`. -/
theorem sig3_walk_zeros {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} : ∀ (n : ℕ) (hin : i + n < L.length),
      (∀ (t : ℕ) (_ : t < n), (L[i + t]'(by omega)).length = 15) →
      14 ≤ (L[i + n]'hin).length →
      ∀ {w π : List ℕ}, π.length = 16 →
        pHead hL i (by omega) = applyP π w →
        pHead hL (i + n) hin = applyP (stepN15 16 n π) w := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ hh; simpa [stepN15] using hh
  | succ n ih =>
    intro hin hz hlast w π hπ hh
    have hn_sz : (L[i + n]'(by omega)).length = 15 := hz n (by omega)
    have hprev := ih (by omega) (fun t ht => hz t (by omega)) (by rw [hn_sz]; omega) hπ hh
    have hnext := sig3_at_0_ge14 hL (i := i + n) (by omega) hn_sz (by simpa [Nat.add_assoc] using hlast)
      (stepN15_len hπ) hprev
    have hstep_comm : ∀ m σ, σ.length = 16 →
        pNext 16 15 ⟨0, by omega⟩ (stepN15 16 m σ) = stepN15 16 (m + 1) σ := by
      intro m
      induction m with
      | zero => intro σ _; rfl
      | succ m ihm =>
        intro σ hσ
        exact ihm (pNext 16 15 ⟨0, by omega⟩ σ) (pNext_length (by omega) _ hσ)
    rw [hstep_comm n π hπ] at hnext
    simpa [Nat.add_assoc] using hnext

/-- `stepN15 16 12 (pNext 16 13 ⟨0⟩ π) = compP T0_16 π`. -/
theorem step_0cell_eq_compP {π : List ℕ} (hπ : π.length = 16) :
    stepN15 16 12 (pNext 16 13 ⟨0, by omega⟩ π) = compP T0_16 π := by
  rw [stepN15_eq_compP (by omega) 12 _ (pNext_length (by omega) _ hπ),
      pNext_eq_compP_id (k := 16) (sz := 13) ⟨0, by omega⟩ π hπ (by omega)]
  have h1len : (pNext 16 13 ⟨0, by omega⟩ (List.range 16)).length = 16 :=
    pNext_length (by omega) _ (by simp)
  have hlt : ∀ i ∈ stepN15 16 12 (List.range 16), i < 16 := by
    have : ∀ m σ, σ.length = 16 → (∀ x ∈ σ, x < 16) → ∀ x ∈ stepN15 16 m σ, x < 16 := by
      intro m; induction m with
      | zero => intro _ _ ht; exact ht
      | succ m ihm => intro σ hl ht; exact ihm _ (pNext_length (by omega) _ hl) (pNext_lt (by omega) _ hl ht)
    exact this 12 (List.range 16) (by simp) (by simp)
  rw [compP_assoc16 h1len hlt, ← stepN15_eq_compP (by omega) 12 _ h1len, ← id16_eq_range, T0_16_eq_walk]

/-- `stepN15 16 11 (pNext 16 13 ⟨0⟩ π) = compP T1_16 π`. -/
theorem step_1cell_eq_compP {π : List ℕ} (hπ : π.length = 16) :
    stepN15 16 11 (pNext 16 13 ⟨0, by omega⟩ π) = compP T1_16 π := by
  rw [stepN15_eq_compP (by omega) 11 _ (pNext_length (by omega) _ hπ),
      pNext_eq_compP_id (k := 16) (sz := 13) ⟨0, by omega⟩ π hπ (by omega)]
  have h1len : (pNext 16 13 ⟨0, by omega⟩ (List.range 16)).length = 16 :=
    pNext_length (by omega) _ (by simp)
  have hlt : ∀ i ∈ stepN15 16 11 (List.range 16), i < 16 := by
    have : ∀ m σ, σ.length = 16 → (∀ x ∈ σ, x < 16) → ∀ x ∈ stepN15 16 m σ, x < 16 := by
      intro m; induction m with
      | zero => intro _ _ ht; exact ht
      | succ m ihm => intro σ hl ht; exact ihm _ (pNext_length (by omega) _ hl) (pNext_lt (by omega) _ hl ht)
    exact this 11 (List.range 16) (by simp) (by simp)
  rw [compP_assoc16 h1len hlt, ← stepN15_eq_compP (by omega) 11 _ h1len, ← id16_eq_range, T1_16_eq_walk]

/-- Predicate: the slice `[i, i + z + 1)` of `L` is `[13, 15^z]` (`deficit = [2, 0^z]`). -/
def IsCellSlice {L : List (List (Vtx 16))} (i z : ℕ) : Prop :=
  ∃ h : i + z < L.length,
    (L[i]'(by omega)).length = 13 ∧
    ∀ t (ht : t < z), (L[i + 1 + t]'(by omega)).length = 15

/-- Walk across `[13, 15^12]` (a `0`-cell) followed by a piece of length `≥ 13`:
forces `SIG3` on all `13` seams and transforms `π ↦ compP T0_16 π`! -/
theorem walk_0cell {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hin : i + 13 < L.length)
    (hsz0 : (L[i]'(by omega)).length = 13)
    (hz : ∀ (t : ℕ) (ht : t < 12), (L[i + 1 + t]'(by omega)).length = 15)
    (hnext : (L[i + 13]'hin).length = 13)
    {w π : List ℕ} (hπ : π.length = 16)
    (hh : pHead hL i (by omega) = applyP π w) :
    pHead hL (i + 13) hin = applyP (compP T0_16 π) w := by
  have h1 := sig3_at_2_0_0 hL (i := i) (by omega) hsz0 (hz 0 (by omega)) (hz 1 (by omega)) hπ hh
  have h1len : (pNext 16 13 ⟨0, by omega⟩ π).length = 16 := pNext_length (by omega) _ hπ
  have h12 := sig3_walk_zeros hL (i := i + 1) 11 (by omega)
    (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
    (by have := hz 11 (by omega); omega) h1len h1
  have h11 : pHead hL (i + 11) (by omega) =
      applyP (stepN15 16 10 (pNext 16 13 ⟨0, by omega⟩ π)) w := by
    have := sig3_walk_zeros hL (i := i + 1) 10 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
      (by have := hz 10 (by omega); omega) h1len h1
    simpa [Nat.add_assoc] using this
  have hlast := sig3_at_0_0_2 hL (i := i + 11) (by omega)
    (by simpa [Nat.add_assoc] using hz 10 (by omega))
    (by simpa [Nat.add_assoc] using hz 11 (by omega))
    (by simpa [Nat.add_assoc] using hnext)
    (stepN15_len h1len) h11
  have hcomm : ∀ m σ, σ.length = 16 →
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ (stepN15 16 m σ)) =
        stepN15 16 (m + 2) σ := by
    intro m; induction m with
    | zero => intro σ _; rfl
    | succ m ihm => intro σ hσ; exact ihm _ (pNext_length (by omega) _ hσ)
  rw [hcomm 10 _ h1len, step_0cell_eq_compP hπ] at hlast
  simpa [Nat.add_assoc] using hlast

/-- Walk across `[13, 15^11]` (a `1`-cell) followed by a piece of length `13`:
forces `SIG3` on all `12` seams and transforms `π ↦ compP T1_16 π`! -/
theorem walk_1cell {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hin : i + 12 < L.length)
    (hsz0 : (L[i]'(by omega)).length = 13)
    (hz : ∀ (t : ℕ) (ht : t < 11), (L[i + 1 + t]'(by omega)).length = 15)
    (hnext : (L[i + 12]'hin).length = 13)
    {w π : List ℕ} (hπ : π.length = 16)
    (hh : pHead hL i (by omega) = applyP π w) :
    pHead hL (i + 12) hin = applyP (compP T1_16 π) w := by
  have h1 := sig3_at_2_0_0 hL (i := i) (by omega) hsz0 (hz 0 (by omega)) (hz 1 (by omega)) hπ hh
  have h1len : (pNext 16 13 ⟨0, by omega⟩ π).length = 16 := pNext_length (by omega) _ hπ
  have h10 : pHead hL (i + 10) (by omega) =
      applyP (stepN15 16 9 (pNext 16 13 ⟨0, by omega⟩ π)) w := by
    have := sig3_walk_zeros hL (i := i + 1) 9 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
      (by have := hz 9 (by omega); omega) h1len h1
    simpa [Nat.add_assoc] using this
  have hlast := sig3_at_0_0_2 hL (i := i + 10) (by omega)
    (by simpa [Nat.add_assoc] using hz 9 (by omega))
    (by simpa [Nat.add_assoc] using hz 10 (by omega))
    (by simpa [Nat.add_assoc] using hnext)
    (stepN15_len h1len) h10
  have hcomm : ∀ m σ, σ.length = 16 →
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ (stepN15 16 m σ)) =
        stepN15 16 (m + 2) σ := by
    intro m; induction m with
    | zero => intro σ _; rfl
    | succ m ihm => intro σ hσ; exact ihm _ (pNext_length (by omega) _ hσ)
  rw [hcomm 9 _ h1len, step_1cell_eq_compP hπ] at hlast
  simpa [Nat.add_assoc] using hlast

/-- Walk across `m` consecutive `0`-cells (`[13, 15^12]^m`), followed by a piece of length `13`:
transforms `π ↦ compP (powP 16 T0_16 m) π`. -/
def IsZeroCells (L : List (List (Vtx 16))) (i m : ℕ) : Prop :=
  ∀ (t : ℕ) (_ : t < m),
    ∃ (_ : i + 13 * t + 12 < L.length),
      (L[i + 13 * t]'(by omega)).length = 13 ∧
      ∀ (s : ℕ) (_ : s < 12), (L[i + 13 * t + 1 + s]'(by omega)).length = 15

theorem walk_zeroCells {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} : ∀ (m : ℕ) (hin : i + 13 * m < L.length),
      IsZeroCells L i m →
      (L[i + 13 * m]'hin).length = 13 →
      ∀ {w π : List ℕ}, π.length = 16 →
        pHead hL i (by omega) = applyP π w →
        pHead hL (i + 13 * m) hin = applyP (compP (powP 16 T0_16 m) π) w := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ w π hπ hh
    simpa [powP, compP_range_eq hπ] using hh
  | succ m ih =>
    intro hin hzc hnext w π hπ hh
    have hcm := hzc m (by omega)
    have hprev := ih (by omega) (fun t ht => hzc t (by omega)) hcm.2.1 hπ hh
    have hlen_p : (compP (powP 16 T0_16 m) π).length = 16 := by
      rw [compP_length, powP_len T0_16 T0_16_len]
    have hstep := walk_0cell hL (i := i + 13 * m) (by omega) hcm.2.1
      (fun s hs => by simpa [Nat.add_assoc] using hcm.2.2 s hs)
      (by simpa [Nat.mul_succ, Nat.add_assoc] using hnext) hlen_p hprev
    rw [compP_assoc16 (powP_len T0_16 T0_16_len m) T0_16_lt] at hstep
    simpa [powP, Nat.mul_succ, Nat.add_assoc] using hstep

/-- Predicate: piece `i` starts token `ℓ ≥ 1`, ending right before piece `i + tokLen ℓ`
(length `13 * ℓ - 1` pieces: `(ℓ - 1)` `0`-cells + `1` `1`-cell). -/
def tokLen (ell : ℕ) : ℕ := 13 * ell - 1

def IsTokAt (L : List (List (Vtx 16))) (i ell : ℕ) : Prop :=
  ∃ (_ : 1 ≤ ell) (h : i + tokLen ell < L.length),
    IsZeroCells L i (ell - 1) ∧
    (L[i + 13 * (ell - 1)]'(by unfold tokLen at h; omega)).length = 13 ∧
    ∀ (s : ℕ) (_ : s < 11), (L[i + 13 * (ell - 1) + 1 + s]'(by unfold tokLen at h; omega)).length = 15

def tokP16 (ell : ℕ) : List ℕ := compP T1_16 (powP 16 T0_16 (ell - 1))

theorem tokP16_len (ell : ℕ) : (tokP16 ell).length = 16 := by
  simp [tokP16, compP_length, T1_16_len]

theorem tokP16_lt (ell : ℕ) : ∀ x ∈ tokP16 ell, x < 16 :=
  compP_lt (fun i hi => by rw [powP_len T0_16 T0_16_len]; exact T1_16_lt i hi)
    (powP_lt T0_16 T0_16_len T0_16_lt (ell - 1))

theorem walk_tok {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i ell : ℕ} (ht : IsTokAt L i ell)
    (hnext : (L[i + tokLen ell]'(ht.2.1)).length = 13)
    {w π : List ℕ} (hπ : π.length = 16)
    (hh : pHead hL i (by have := ht.2.1; omega) = applyP π w) :
    pHead hL (i + tokLen ell) ht.2.1 = applyP (compP (tokP16 ell) π) w := by
  have hz := walk_zeroCells hL (ell - 1) (by have := ht.2.1; unfold tokLen at *; omega)
    ht.2.2.1 ht.2.2.2.1 hπ hh
  have hlen_z : (compP (powP 16 T0_16 (ell - 1)) π).length = 16 := by
    rw [compP_length, powP_len T0_16 T0_16_len]
  have hell1 : 1 ≤ ell := ht.1
  have htok_lt : i + tokLen ell < L.length := ht.2.1
  have h1 := walk_1cell hL (i := i + 13 * (ell - 1))
    (by unfold tokLen at htok_lt; omega)
    ht.2.2.2.1
    (fun s hs => by simpa [Nat.add_assoc] using ht.2.2.2.2 s hs)
    (by simpa [tokLen, show i + 13 * (ell - 1) + 12 = i + (13 * ell - 1) by omega] using hnext)
    hlen_z hz
  rw [compP_assoc16 (powP_len T0_16 T0_16_len _) T1_16_lt] at h1
  simpa [tokP16, tokLen, show i + 13 * (ell - 1) + 12 = i + (13 * ell - 1) by omega] using h1

/-- Total piece count of a list of tokens. -/
def toksLen : List ℕ → ℕ
  | [] => 0
  | ℓ :: rest => tokLen ℓ + toksLen rest

/-- Combined permutation of a list of tokens (right-to-left composition). -/
def toksPerm : List ℕ → List ℕ
  | [] => id16
  | ℓ :: rest => compP (toksPerm rest) (tokP16 ℓ)

theorem toksPerm_len : ∀ ts, (toksPerm ts).length = 16
  | [] => by decide
  | _ :: rest => by simp [toksPerm, compP_length, toksPerm_len rest]

theorem toksPerm_lt : ∀ ts, ∀ x ∈ toksPerm ts, x < 16
  | [] => by decide
  | ℓ :: rest => compP_lt
      (fun i hi => by rw [tokP16_len]; exact toksPerm_lt rest i hi) (tokP16_lt ℓ)

/-- Predicate: starting at piece `i`, `L` realizes the exact token sequence `ts`. -/
def IsToksAt (L : List (List (Vtx 16))) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, ℓ :: rest => IsTokAt L i ℓ ∧ IsToksAt L (i + tokLen ℓ) rest

theorem isTokAt_head_len {L : List (List (Vtx 16))} {i ell : ℕ} (ht : IsTokAt L i ell) :
    (L[i]'(by have := ht.2.1; unfold tokLen at this; have := ht.1; omega)).length = 13 := by
  by_cases h1 : ell = 1
  · subst h1; simpa using ht.2.2.2.1
  · have := ht.2.2.1 0 (by have := ht.1; omega)
    simpa using this.2.1

theorem walk_toks {L : List (List (Vtx 16))} (hL : IsModelChain 16 L) :
    ∀ (ts : List ℕ) (i : ℕ) (hin : i + toksLen ts < L.length),
      IsToksAt L i ts →
      (L[i + toksLen ts]'hin).length = 13 →
      ∀ {w π : List ℕ}, π.length = 16 →
        pHead hL i (by omega) = applyP π w →
        pHead hL (i + toksLen ts) hin = applyP (compP (toksPerm ts) π) w := by
  intro ts
  induction ts with
  | nil =>
    intro i _ _ _ w π hπ hh
    simpa [toksLen, toksPerm, id16_eq_range, compP_range_eq hπ] using hh
  | cons ℓ rest ih =>
    intro i hin hts hnext w π hπ hh
    have hmid_sz : (L[i + tokLen ℓ]'(hts.1.2.1)).length = 13 := by
      cases rest with
      | nil => simpa [toksLen] using hnext
      | cons ℓ' rs' => exact isTokAt_head_len hts.2.1
    have h1 := walk_tok hL hts.1 hmid_sz hπ hh
    have h2 := ih (i + tokLen ℓ) (by simpa [toksLen, Nat.add_assoc] using hin) hts.2
      (by simpa [toksLen, Nat.add_assoc] using hnext)
      (by rw [compP_length, tokP16_len]) h1
    rw [compP_assoc16 (tokP16_len ℓ) (toksPerm_lt rest)] at h2
    simpa [toksLen, toksPerm, Nat.add_assoc] using h2

/-! ### Direct Collision Exclusions `B1..B6` in `IsModelChain 16` -/

/-- `B1` for `13 ≤ sz ≤ 14` (`d ∈ {1, 2}`): `[2, 0^13, d]` cannot occur in `IsModelChain 16`. -/
theorem no_B1_clean {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi14 : i + 14 < L.length)
    (hs0 : (L[i]'(by omega)).length = 13)
    (hz : ∀ (t : ℕ) (_ : t < 13), (L[i + 1 + t]'(by omega)).length = 15)
    (hlast : (L[i + 14]'hi14).length = 13 ∨ (L[i + 14]'hi14).length = 14) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h1 := sig3_at_2_0_0 hL (i := i) (by omega) hs0 (hz 0 (by omega)) (hz 1 (by omega)) (by decide) hh
  have h1len : (pNext 16 13 ⟨0, by omega⟩ id16).length = 16 := pNext_length (by omega) _ (by decide)
  have h12 : pHead hL (i + 12) (by omega) =
      applyP (stepN15 16 11 (pNext 16 13 ⟨0, by omega⟩ id16)) w := by
    have := sig3_walk_zeros hL (i := i + 1) 11 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
      (by have := hz 11 (by omega); omega) h1len h1
    simpa [Nat.add_assoc] using this
  have h14 : pHead hL (i + 14) hi14 =
      applyP (stepN15 16 13 (pNext 16 13 ⟨0, by omega⟩ id16)) w := by
    rcases hlast with h13 | h14'
    · have hl := sig3_at_0_0_2 hL (i := i + 12) (by omega)
        (by simpa [Nat.add_assoc] using hz 11 (by omega))
        (by simpa [Nat.add_assoc] using hz 12 (by omega))
        (by simpa [Nat.add_assoc] using h13)
        (stepN15_len h1len) h12
      have hcomm : ∀ m σ, σ.length = 16 →
          pNext 16 15 ⟨0, by omega⟩ (pNext 16 15 ⟨0, by omega⟩ (stepN15 16 m σ)) =
            stepN15 16 (m + 2) σ := by
        intro m; induction m with
        | zero => intro σ _; rfl
        | succ m ihm => intro σ hσ; exact ihm _ (pNext_length (by omega) _ hσ)
      rw [hcomm 11 _ h1len] at hl
      simpa [Nat.add_assoc] using hl
    · have hl := sig3_walk_zeros hL (i := i + 1) 13 (by omega)
        (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
        (by simpa [Nat.add_assoc] using (show 14 ≤ (L[i + 14]'hi14).length by omega))
        h1len h1
      simpa [Nat.add_assoc] using hl
  exact clash_of_rot hL (by omega : i < L.length) hi14 (by omega : 0 < _) (by omega : 2 < _)
    (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by omega) (by decide) hh)
    (mc_block_applyP (by omega) hL hi14 (by omega) (stepN15_len h1len) h14)
    0 B1_rot

/-- `B2`: `10` consecutive `0`-cells followed by a piece of length `13` (`d = 2`) collide! -/
theorem no_B2_d2 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i + 130 < L.length)
    (hzc : IsZeroCells L i 10)
    (hnext : (L[i + 130]'hi).length = 13) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h130 := walk_zeroCells hL 10 (by omega) hzc (by simpa using hnext) (by decide) hh
  rw [B2_T0_pow10, show compP id16 id16 = id16 by decide] at h130
  have h0len : (L[i]'(by omega)).length = 13 := by simpa using (hzc 0 (by omega)).2.1
  exact clash_of_rot hL (by omega : i < L.length) (by omega : i + 130 < L.length)
    (j₁ := 0) (j₂ := 0)
    (by rw [h0len]; omega) (by rw [hnext]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) (by decide) hh)
    (mc_block_applyP (by omega) hL (by omega) (by rw [hnext]; omega) (by decide) h130)
    0 (by decide)

/-- `B2` for `d = 1` (`length = 14`): `10` consecutive `0`-cells followed by `length = 14`! -/
theorem no_B2_d1 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i + 130 < L.length)
    (hzc : IsZeroCells L i 10)
    (hnext : (L[i + 130]'hi).length = 14) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have hc9 := hzc 9 (by omega)
  have h9 := walk_zeroCells hL 9 (by omega) (fun t ht => hzc t (by omega)) hc9.2.1 (by decide) hh
  have h9_eq : compP (powP 16 T0_16 9) id16 = powP 16 T0_16 9 := rfl
  rw [h9_eq] at h9
  have h9len : (powP 16 T0_16 9).length = 16 := powP_len T0_16 T0_16_len 9
  have hs1 := sig3_at_2_0_0 hL (i := i + 117) (by omega) hc9.2.1
    (hc9.2.2 0 (by omega)) (hc9.2.2 1 (by omega)) h9len h9
  have h130 := sig3_walk_zeros hL (i := i + 118) 12 (by omega)
    (fun t ht => by simpa [Nat.add_assoc] using hc9.2.2 t ht)
    (by simpa [Nat.add_assoc] using (show 14 ≤ (L[i + 130]'hi).length by omega))
    (pNext_length (by omega) _ h9len) hs1
  have h_eq : stepN15 16 12 (pNext 16 13 ⟨0, by omega⟩ (powP 16 T0_16 9)) = id16 := by
    rw [step_0cell_eq_compP h9len, ← show powP 16 T0_16 10 = compP T0_16 (powP 16 T0_16 9) from rfl,
        B2_T0_pow10]
  rw [h_eq] at h130
  have h0len : (L[i]'(by omega)).length = 13 := by simpa using (hzc 0 (by omega)).2.1
  exact clash_of_rot hL (by omega : i < L.length) hi
    (j₁ := 0) (j₂ := 0)
    (by rw [h0len]; omega) (by rw [hnext]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) (by decide) hh)
    (mc_block_applyP (by omega) hL hi (by rw [hnext]; omega) (by decide) h130)
    0 (by decide)

/-- Clean `B3`: `[2, 0^11] ++ [2, 0^12]^9 ++ [2, 0, 0]` collides! -/
theorem no_B3_clean {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i + 131 < L.length)
    (h1c : IsTokAt L i 1)
    (hzc : IsZeroCells L (i + 12) 9)
    (hd : (L[i + 129]'(by omega)).length = 13)
    (hz0 : (L[i + 130]'(by omega)).length = 15)
    (hz1 : (L[i + 131]'hi).length = 15) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h12 := walk_tok hL h1c (by simpa [tokLen] using (hzc 0 (by omega)).2.1) (by decide) hh
  have h129 := walk_zeroCells hL 9 (by omega) hzc (by simpa [Nat.add_assoc] using hd)
    (by rw [compP_length, tokP16_len]) h12
  have h130 := sig3_at_2_0_0 hL (i := i + 129) (by omega) hd hz0 hz1
    (π := compP (powP 16 T0_16 9) (compP (tokP16 1) id16))
    (by rw [compP_length, powP_len T0_16 T0_16_len 9])
    (by simpa [Nat.add_assoc] using h129)
  have hperm_eq : pNext 16 13 ⟨0, by omega⟩ (compP (powP 16 T0_16 9) (compP (tokP16 1) id16)) =
      pNext 16 13 ⟨0, by omega⟩ (compP (powP 16 T0_16 9) T1_16) := by
    congr 2
  rw [hperm_eq] at h130
  have h0len : (L[i]'(by omega)).length = 13 := by simpa using h1c.2.2.2.1
  exact clash_of_rot hL (by omega : i < L.length) (by omega : i + 130 < L.length)
    (j₁ := 0) (j₂ := 2)
    (by rw [h0len]; omega) (by rw [hz0]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) (by decide) hh)
    (mc_block_applyP (by omega) hL (by omega) (by rw [hz0]; omega)
      (pNext_length (by omega) _ (by rw [compP_length, powP_len T0_16 T0_16_len])) h130)
    0 B3_rot

/-- `B4`: `[2, 0^12, 2, 0^11] ++ (9, 9) ++ [2, 0^12] ++ [d]` (`d ∈ {1, 2}`) collides! -/
theorem no_B4 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i + 270 < L.length)
    (ht2 : IsToksAt L i [2, 9, 9])
    (hzc : IsZeroCells L (i + 257) 1)
    (hnext : (L[i + 270]'hi).length = 13 ∨ (L[i + 270]'hi).length = 14) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have hlen_299 : toksLen [2, 9, 9] = 257 := by decide
  have h257 : pHead hL (i + 257) (by omega) =
      applyP (compP (toksPerm [2, 9, 9]) id16) w := by
    have := walk_toks hL [2, 9, 9] i (by rw [hlen_299]; omega) ht2
      (by simpa [hlen_299] using (hzc 0 (by omega)).2.1) (by decide) hh
    simpa [hlen_299] using this
  have h270 : pHead hL (i + 270) hi =
      applyP (compP T0_16 (compP (toksPerm [2, 9, 9]) id16)) w := by
    rcases hnext with h13 | h14
    · have hz := walk_zeroCells hL 1 (by omega) hzc (by simpa [Nat.add_assoc] using h13)
        (by rw [compP_length, toksPerm_len]) h257
      rw [compP_assoc16 (toksPerm_len [2, 9, 9]) (powP_lt T0_16 T0_16_len T0_16_lt 1)] at hz
      have hpow1 : compP (powP 16 T0_16 1) (toksPerm [2, 9, 9]) = compP T0_16 (toksPerm [2, 9, 9]) := rfl
      rw [hpow1, ← compP_assoc16 (toksPerm_len [2, 9, 9]) T0_16_lt] at hz
      simpa [Nat.add_assoc] using hz
    · have hc0 := hzc 0 (by omega)
      have h1s := sig3_at_2_0_0 hL (i := i + 257) (by omega) hc0.2.1
        (hc0.2.2 0 (by omega)) (hc0.2.2 1 (by omega))
        (by rw [compP_length, toksPerm_len]) h257
      have h12 := sig3_walk_zeros hL (i := i + 258) 12 (by omega)
        (fun t ht => by simpa [Nat.add_assoc] using hc0.2.2 t ht)
        (by simpa [Nat.add_assoc] using (show 14 ≤ (L[i + 270]'hi).length by omega))
        (pNext_length (by omega) _ (by rw [compP_length, toksPerm_len])) h1s
      rw [step_0cell_eq_compP (by rw [compP_length, toksPerm_len])] at h12
      simpa [Nat.add_assoc] using h12
  have hperm_eq : compP T0_16 (compP (toksPerm [2, 9, 9]) id16) =
      compP T0_16 (compP Tb_16 (compP Tb_16 (compP T1_16 T0_16))) := rfl
  rw [hperm_eq] at h270
  have h0len : (L[i]'(by omega)).length = 13 := by simpa using (ht2.1.2.2.1 0 (by omega)).2.1
  exact clash_of_rot hL (by omega : i < L.length) hi
    (j₁ := 9) (j₂ := 0)
    (by rw [h0len]; omega) (by rcases hnext with h | h <;> rw [h] <;> omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) (by decide) hh)
    (mc_block_applyP (by omega) hL hi (by rcases hnext with h | h <;> rw [h] <;> omega)
      (by simp [compP_length, T0_16_len]) h270)
    0 B4_rot

/-- `B5` (`W0/W1`): `(9, 8)^6 ++ [2, 0^12]^7 ++ [2, 0, 0]` collides! -/
theorem no_B5 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i + 1407 < L.length)
    (ht : IsToksAt L i [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8])
    (hzc : IsZeroCells L (i + 1314) 7)
    (hd : (L[i + 1405]'(by omega)).length = 13)
    (hz0 : (L[i + 1406]'(by omega)).length = 15)
    (hz1 : (L[i + 1407]'hi).length = 15) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have hlen_t : toksLen [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] = 1314 := by decide
  have h1314 : pHead hL (i + 1314) (by omega) =
      applyP (compP (toksPerm [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]) id16) w := by
    have := walk_toks hL [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] i (by rw [hlen_t]; omega) ht
      (by simpa [hlen_t] using (hzc 0 (by omega)).2.1) (by decide) hh
    simpa [hlen_t] using this
  have h1405 := walk_zeroCells hL 7 (by omega) hzc (by simpa [Nat.add_assoc] using hd)
    (by rw [compP_length, toksPerm_len]) h1314
  have h1406 := sig3_at_2_0_0 hL (i := i + 1405) (by omega) hd hz0 hz1
    (π := compP (powP 16 T0_16 7) (compP (toksPerm [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]) id16))
    (by rw [compP_length, powP_len T0_16 T0_16_len 7])
    (by simpa [Nat.add_assoc] using h1405)
  have h1407 := sig3_at_0_ge14 hL (i := i + 1406) hi hz0 (by rw [hz1]; omega)
    (pNext_length (by omega) _ (by rw [compP_length, powP_len T0_16 T0_16_len 7])) h1406
  have hc0 := ht.1.2.2.1 0 (by omega)
  have h1 := sig3_at_2_0_0 hL (i := i) (by omega) hc0.2.1
    (hc0.2.2 0 (by omega)) (hc0.2.2 1 (by omega)) (by decide) hh
  have h11_len : (L[i + 11]'(by omega)).length = 15 := by simpa using hc0.2.2 10 (by omega)
  have h11 : pHead hL (i + 11) (by omega) =
      applyP (stepN15 16 10 (pNext 16 13 ⟨0, by omega⟩ id16)) w := by
    have := sig3_walk_zeros hL (i := i + 1) 10 (by omega)
      (fun t ht' => by simpa [Nat.add_assoc] using hc0.2.2 t (by omega))
      (by simpa [Nat.add_assoc] using (show 14 ≤ (L[i + 11]'(by omega)).length by omega))
      (pNext_length (by omega) _ (by decide)) h1
    simpa [Nat.add_assoc] using this
  have hperm_eq : pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 ⟨0, by omega⟩
      (compP (powP 16 T0_16 7) (compP (toksPerm [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]) id16))) =
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 ⟨0, by omega⟩
        (compP (powP 16 T0_16 7) (powP 16 (compP Ta_16 Tb_16) 6))) := by
    congr 2
  rw [hperm_eq] at h1407
  exact clash_of_rot hL (by omega : i + 11 < L.length) hi
    (j₁ := 11) (j₂ := 0)
    (by rw [h11_len]; omega) (by rw [hz1]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h11_len]; omega)
      (stepN15_len (pNext_length (by omega) _ (by decide))) h11)
    (mc_block_applyP (by omega) hL hi (by rw [hz1]; omega)
      (pNext_length (by omega) _ (pNext_length (by omega) _ (by simp [compP_length, powP_len T0_16 T0_16_len]))) h1407)
    0 B5_rot

/-- `B6` (`W2/W3`): `(9, 8) ++ (8, 9)^5 ++ [8] ++ [2, 0^12]^7 ++ [2, 0, 0]` collides! -/
theorem no_B6 {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i + 1510 < L.length)
    (ht : IsToksAt L i [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8])
    (hzc : IsZeroCells L (i + 1417) 7)
    (hd : (L[i + 1508]'(by omega)).length = 13)
    (hz0 : (L[i + 1509]'(by omega)).length = 15)
    (hz1 : (L[i + 1510]'hi).length = 15) : False := by
  set w : List ℕ := pHead hL i (by omega)
  have hh : pHead hL i (by omega) = applyP id16 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have hlen_t : toksLen [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] = 1417 := by decide
  have h1417 : pHead hL (i + 1417) (by omega) =
      applyP (compP (toksPerm [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]) id16) w := by
    have := walk_toks hL [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] i (by rw [hlen_t]; omega) ht
      (by simpa [hlen_t] using (hzc 0 (by omega)).2.1) (by decide) hh
    simpa [hlen_t] using this
  have h1508 := walk_zeroCells hL 7 (by omega) hzc (by simpa [Nat.add_assoc] using hd)
    (by rw [compP_length, toksPerm_len]) h1417
  have h1509 := sig3_at_2_0_0 hL (i := i + 1508) (by omega) hd hz0 hz1
    (π := compP (powP 16 T0_16 7) (compP (toksPerm [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]) id16))
    (by rw [compP_length, powP_len T0_16 T0_16_len 7])
    (by simpa [Nat.add_assoc] using h1508)
  have h1510 := sig3_at_0_ge14 hL (i := i + 1509) hi hz0 (by rw [hz1]; omega)
    (pNext_length (by omega) _ (by rw [compP_length, powP_len T0_16 T0_16_len 7])) h1509
  have h104 := walk_zeroCells hL 8 (by omega) ht.1.2.2.1 ht.1.2.2.2.1 (by decide) hh
  have h104_eq : compP (powP 16 T0_16 8) id16 = powP 16 T0_16 8 := rfl
  rw [h104_eq] at h104
  have h1s := sig3_at_2_0_0 hL (i := i + 104) (by omega) ht.1.2.2.2.1
    (ht.1.2.2.2.2 0 (by omega)) (ht.1.2.2.2.2 1 (by omega))
    (powP_len T0_16 T0_16_len 8) h104
  have h114_len : (L[i + 114]'(by omega)).length = 15 := by simpa using ht.1.2.2.2.2 9 (by omega)
  have h114 : pHead hL (i + 114) (by omega) =
      applyP (stepN15 16 9 (pNext 16 13 ⟨0, by omega⟩ (powP 16 T0_16 8))) w := by
    have := sig3_walk_zeros hL (i := i + 105) 9 (by omega)
      (fun t ht' => by simpa [Nat.add_assoc] using ht.1.2.2.2.2 t (by omega))
      (by simpa [Nat.add_assoc] using (show 14 ≤ (L[i + 114]'(by omega)).length by omega))
      (pNext_length (by omega) _ (powP_len T0_16 T0_16_len 8)) h1s
    simpa [Nat.add_assoc] using this
  have hperm_eq : pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 ⟨0, by omega⟩
      (compP (powP 16 T0_16 7) (compP (toksPerm [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]) id16))) =
      pNext 16 15 ⟨0, by omega⟩ (pNext 16 13 ⟨0, by omega⟩
        (compP (powP 16 T0_16 7) (compP Ta_16 (compP (powP 16 (compP Tb_16 Ta_16) 5) (compP Ta_16 Tb_16))))) := by
    congr 2
  rw [hperm_eq] at h1510
  exact clash_of_rot hL (by omega : i + 114 < L.length) hi
    (j₁ := 11) (j₂ := 0)
    (by rw [h114_len]; omega) (by rw [hz1]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h114_len]; omega)
      (stepN15_len (pNext_length (by omega) _ (powP_len T0_16 T0_16_len 8))) h114)
    (mc_block_applyP (by omega) hL hi (by rw [hz1]; omega)
      (pNext_length (by omega) _ (pNext_length (by omega) _ (by simp [compP_length, powP_len T0_16 T0_16_len]))) h1510)
    0 B6_rot

/-! ## Section 3: The 31-State (`u ∈ 2..30`) Automaton & Bellman Proof of `ModelStatement 16 9 238 76` -/

/-- Exact integer potential `ψ_d(u) ∈ [0, 58]` from `r12_d09` / `r16_d09` `A_n16_d9_closure`. -/
def psi16 (u : Fin 31) : ℕ :=
  match u.val with
  | 0  => 0  | 1  => 58 | 2  => 58 | 3  => 58 | 4  => 36 | 5  => 48
  | 6  => 30 | 7  => 20 | 8  => 28 | 9  => 0  | 10 => 28 | 11 => 18
  | 12 => 18 | 13 => 26 | 14 => 26 | 15 => 16 | 16 => 16 | 17 => 24
  | 18 => 24 | 19 => 14 | 20 => 14 | 21 => 22 | 22 => 22 | 23 => 12
  | 24 => 12 | 25 => 20 | 26 => 20 | 27 => 10 | 28 => 10 | 29 => 18
  | _  => 18

/-- Exact transition function of `A_n16_d9_closure` on `u ∈ 2..30` and token `ℓ ∈ 1..10`. -/
def step16 (u : Fin 31) (ell : ℕ) : Option (Fin 31) :=
  if ell == 0 then none
  else if ell == 1 then some ⟨3, by omega⟩
  else if u.val == 9 then none
  else if ell ≤ 7 then some ⟨4, by omega⟩
  else if ell == 8 then
    match u.val with
    | 2 | 3 | 4 | 6 | 10 => some ⟨4, by omega⟩
    | 13 | 14 | 17 | 18 | 21 | 22 | 25 | 26 => some ⟨10, by omega⟩
    | 5 | 7 => some ⟨8, by omega⟩
    | 8 => some ⟨10, by omega⟩
    | 11 => some ⟨13, by omega⟩
    | 12 => some ⟨14, by omega⟩
    | 15 => some ⟨17, by omega⟩
    | 16 => some ⟨18, by omega⟩
    | 19 => some ⟨21, by omega⟩
    | 20 => some ⟨22, by omega⟩
    | 23 => some ⟨25, by omega⟩
    | 24 => some ⟨26, by omega⟩
    | 27 => some ⟨29, by omega⟩
    | 28 => some ⟨30, by omega⟩
    | _ => none
  else if ell == 9 then
    match u.val with
    | 2 | 3 => some ⟨5, by omega⟩
    | 4 | 5 | 6 => some ⟨7, by omega⟩
    | 7 | 11 | 12 | 15 | 16 | 19 | 20 | 23 | 24 | 27 | 28 => some ⟨9, by omega⟩
    | 8 => some ⟨11, by omega⟩
    | 10 => some ⟨12, by omega⟩
    | 13 => some ⟨15, by omega⟩
    | 14 => some ⟨16, by omega⟩
    | 17 => some ⟨19, by omega⟩
    | 18 => some ⟨20, by omega⟩
    | 21 => some ⟨23, by omega⟩
    | 22 => some ⟨24, by omega⟩
    | 25 => some ⟨27, by omega⟩
    | 26 => some ⟨28, by omega⟩
    | _ => none
  else if ell == 10 then
    if u.val == 2 then some ⟨6, by omega⟩ else none
  else none

/-- Exact suffix pattern guaranteed at every state `u ∈ 2..30`. -/
def sufPat16 (u : Fin 31) : List ℕ :=
  match u.val with
  | 5  => [9]
  | 7  => [9]
  | 8  => [9, 8]
  | 9  => [9, 9]
  | 10 => [9, 8, 8]
  | 11 => [9, 8, 9]
  | 12 => [9, 8, 8, 9]
  | 13 => [9, 8, 9, 8]
  | 14 => [9, 8, 8, 9, 8]
  | 15 => [9, 8, 9, 8, 9]
  | 16 => [9, 8, 8, 9, 8, 9]
  | 17 => [9, 8, 9, 8, 9, 8]
  | 18 => [9, 8, 8, 9, 8, 9, 8]
  | 19 => [9, 8, 9, 8, 9, 8, 9]
  | 20 => [9, 8, 8, 9, 8, 9, 8, 9]
  | 21 => [9, 8, 9, 8, 9, 8, 9, 8]
  | 22 => [9, 8, 8, 9, 8, 9, 8, 9, 8]
  | 23 => [9, 8, 9, 8, 9, 8, 9, 8, 9]
  | 24 => [9, 8, 8, 9, 8, 9, 8, 9, 8, 9]
  | 25 => [9, 8, 9, 8, 9, 8, 9, 8, 9, 8]
  | 26 => [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8]
  | 27 => [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9]
  | 28 => [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9]
  | 29 => [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]
  | 30 => [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8]
  | _  => []

/-- Minimum `last-token` class guaranteed at state `u`: `0` (`none`), `1` (`last ≥ 1`), `2` (`last ≥ 2`). -/
def ltReq16 (u : Fin 31) : ℕ :=
  match u.val with
  | 0 | 1 | 2 => 0
  | 3 => 1
  | _ => 2

/-- Does state `u` guarantee a `≥ 2` token right before the final `9` (so `9` leads to `u = 9`)? -/
def hasPrevGe2_16 (u : Fin 31) : Bool :=
  match u.val with
  | 7 | 11 | 12 | 15 | 16 | 19 | 20 | 23 | 24 | 27 | 28 => true
  | _ => false

theorem psi16_le_58 : ∀ u : Fin 31, psi16 u ≤ 58 := by decide

/-- Boolean suffix check for instant `decide` verification. -/
def isSuffixB (a b : List ℕ) : Bool :=
  decide (a.length ≤ b.length) && (b.drop (b.length - a.length) == a)

theorem isSuffixB_spec {a b : List ℕ} (h : isSuffixB a b = true) : a <:+ b := by
  simp only [isSuffixB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨b.take (b.length - a.length), ?_⟩
  conv_rhs => rw [← List.take_append_drop (b.length - a.length) b]
  rw [h.2]

/-- Pure-kernel `decide` verification of the Bellman inequality on ALL `29 × 10` transitions! -/
theorem step16_bellman_b :
    ∀ u : Fin 31, ∀ ell : Fin 11,
      !(decide (2 ≤ u.val) && decide (1 ≤ ell.val)) ||
        match step16 u ell.val with
        | none => true
        | some v => decide (18 * ell.val + psi16 v ≤ 152 + psi16 u) = true := by decide

theorem step16_bellman (u : Fin 31) (hu : 2 ≤ u.val) (ell : Fin 11) (hell : 1 ≤ ell.val) :
    match step16 u ell.val with
    | none => True
    | some v => 18 * ell.val + psi16 v ≤ 152 + psi16 u := by
  have h := step16_bellman_b u ell
  simp only [hu, hell, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
  cases hs : step16 u ell.val with
  | none => trivial
  | some v =>
    rw [hs] at h
    exact of_decide_eq_true h

/-- Pure-kernel `decide` verification of `step16` suffix preservation! -/
theorem step16_suf_ok_b :
    ∀ u : Fin 31, ∀ ell : Fin 11,
      (!(decide (2 ≤ u.val) && decide (1 ≤ ell.val)) ||
        match step16 u ell.val with
        | none => true
        | some v =>
            (decide (2 ≤ v.val) &&
            isSuffixB (sufPat16 v) (sufPat16 u ++ [ell.val]) &&
            decide (ltReq16 v = 0 ∨ (ltReq16 v = 1 ∧ 1 ≤ ell.val) ∨ (ltReq16 v = 2 ∧ 2 ≤ ell.val)) &&
            decide (hasPrevGe2_16 v = true → ell.val = 9 ∧ ltReq16 u = 2) &&
            decide (v.val = 9 → ell.val = 9 ∧ hasPrevGe2_16 u = true))) = true := by decide

theorem step16_suf_ok (u : Fin 31) (hu : 2 ≤ u.val) (ell : Fin 11) (hell : 1 ≤ ell.val) :
    match step16 u ell.val with
    | none => True
    | some v =>
        2 ≤ v.val ∧
        (sufPat16 v) <:+ (sufPat16 u ++ [ell.val]) ∧
        (ltReq16 v = 0 ∨ (ltReq16 v = 1 ∧ 1 ≤ ell.val) ∨ (ltReq16 v = 2 ∧ 2 ≤ ell.val)) ∧
        (hasPrevGe2_16 v = true → ell.val = 9 ∧ ltReq16 u = 2) ∧
        (v.val = 9 → ell.val = 9 ∧ hasPrevGe2_16 u = true) := by
  have h := step16_suf_ok_b u ell
  simp only [hu, hell, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
  cases hs : step16 u ell.val with
  | none => trivial
  | some v =>
    rw [hs] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1.1.1, isSuffixB_spec h.1.1.1.2, ?_, h.1.2, h.2⟩
    rcases h.1.1.2 with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h1.1, hell⟩)
    · exact Or.inr (Or.inr h2)

/-- `decide` proof of exact characterization of missing edges (`step16 u ell = none`). -/
theorem step16_none_iff :
    ∀ u : Fin 31, 2 ≤ u.val → ∀ ell : Fin 11, 1 ≤ ell.val →
      step16 u ell.val = none →
        (ell.val = 10 ∧ 3 ≤ u.val) ∨
        (u.val = 9 ∧ 2 ≤ ell.val) ∨
        ((u.val = 29 ∨ u.val = 30) ∧ 8 ≤ ell.val) := by decide

/-- Token history invariant for `u ∈ 2..30`. -/
def stateHistInv (u : Fin 31) (hist : List ℕ) : Prop :=
  2 ≤ u.val ∧
  (sufPat16 u) <:+ hist ∧
  (ltReq16 u = 1 → ∃ pre ℓ, 1 ≤ ℓ ∧ hist = pre ++ [ℓ]) ∧
  (ltReq16 u = 2 → ∃ pre ℓ, 2 ≤ ℓ ∧ hist = pre ++ [ℓ]) ∧
  (hasPrevGe2_16 u = true → ∃ pre x, 2 ≤ x ∧ hist = pre ++ [x, 9]) ∧
  (u.val = 9 → ∃ pre x, 2 ≤ x ∧ hist = pre ++ [x, 9, 9])

theorem stateHistInv_init : stateHistInv ⟨2, by omega⟩ [] := by
  refine ⟨by decide, by simp [sufPat16], by simp [ltReq16], by simp [ltReq16],
    by simp [hasPrevGe2_16], fun h => by simp at h⟩

theorem stateHistInv_step {u v : Fin 31} {hist : List ℕ} {ell : ℕ}
    (hinv : stateHistInv u hist) (hell : 1 ≤ ell) (hell10 : ell ≤ 10)
    (hstep : step16 u ell = some v) :
    stateHistInv v (hist ++ [ell]) := by
  have hok := step16_suf_ok u hinv.1 ⟨ell, by omega⟩ hell
  simp only [hstep] at hok
  obtain ⟨hv2, hsuf, hlt, hp2, h9⟩ := hok
  refine ⟨hv2, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p1, hp1⟩ := hsuf
    obtain ⟨p2, hp2'⟩ := hinv.2.1
    exact ⟨p2 ++ p1, by rw [List.append_assoc, hp1, ← List.append_assoc, hp2']⟩
  · intro hlt1
    exact ⟨hist, ell, hell, rfl⟩
  · intro hlt2
    rcases hlt with h0 | ⟨h1, _⟩ | ⟨_, hge2⟩ <;> try omega
    exact ⟨hist, ell, hge2, rfl⟩
  · intro hp
    obtain ⟨rfl, hlu⟩ := hp2 hp
    obtain ⟨pre, x, hx, rfl⟩ := hinv.2.2.2.1 hlu
    exact ⟨pre, x, hx, by simp [List.append_assoc]⟩
  · intro hv9
    obtain ⟨rfl, hp_u⟩ := h9 hv9
    obtain ⟨pre, x, hx, rfl⟩ := hinv.2.2.2.2.1 hp_u
    exact ⟨pre, x, hx, by simp [List.append_assoc]⟩

/-- Helper: `IsToksAt` is preserved under `append`. -/
theorem isToksAt_append {L : List (List (Vtx 16))} {i : ℕ} :
    ∀ {xs ys : List ℕ}, IsToksAt L i xs → IsToksAt L (i + toksLen xs) ys →
      IsToksAt L i (xs ++ ys) := by
  intro xs
  induction xs generalizing i with
  | nil => intro ys _ hy; simpa [toksLen] using hy
  | cons x xs ih =>
    intro ys hx hy
    refine ⟨hx.1, ih hx.2 ?_⟩
    simpa [toksLen, Nat.add_assoc] using hy

theorem isToksAt_right {L : List (List (Vtx 16))} {i : ℕ} :
    ∀ {xs ys : List ℕ}, IsToksAt L i (xs ++ ys) → IsToksAt L (i + toksLen xs) ys := by
  intro xs
  induction xs generalizing i with
  | nil => intro ys h; simpa [toksLen] using h
  | cons x xs ih =>
    intro ys h
    have := ih h.2
    simpa [toksLen, Nat.add_assoc] using this

theorem toksLen_append : ∀ xs ys : List ℕ, toksLen (xs ++ ys) = toksLen xs + toksLen ys
  | [], ys => by simp [toksLen]
  | x :: xs, ys => by simp [toksLen, toksLen_append xs ys, Nat.add_assoc]

/-- Helper: given `IsTokAt L i x` with `x ≥ 2`, extract the trailing `[2, 0^12, 2, 0^11]`
as `IsTokAt L (i + tokLen x - 25) 2`! -/
theorem isTokAt_tail_2 {L : List (List (Vtx 16))} {i x : ℕ} (hx : 2 ≤ x) (ht : IsTokAt L i x) :
    IsTokAt L (i + tokLen x - 25) 2 := by
  have heq : i + tokLen x - 25 = i + 13 * (x - 2) := by unfold tokLen; omega
  rw [heq]
  have hz_last := ht.2.2.1 (x - 2) (by omega)
  refine ⟨by omega, by unfold tokLen; have := ht.2.1; unfold tokLen at this; omega, ?_, ?_, ?_⟩
  · intro t ht'
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using hz_last
  · simpa [show i + 13 * (x - 2) + 13 * 1 = i + 13 * (x - 1) by omega] using ht.2.2.2.1
  · intro s hs
    simpa [show i + 13 * (x - 2) + 13 * 1 + 1 + s = i + 13 * (x - 1) + 1 + s by omega] using
      ht.2.2.2.2 s hs

/-- Helper: given `IsTokAt L i ell` (`ell ≥ 1`), extract the trailing `1`-cell `[2, 0^11]`
as `IsTokAt L (i + tokLen ell - 12) 1`! -/
theorem isTokAt_tail_1 {L : List (List (Vtx 16))} {i ell : ℕ} (ht : IsTokAt L i ell) :
    IsTokAt L (i + tokLen ell - 12) 1 := by
  have heq : i + tokLen ell - 12 = i + 13 * (ell - 1) := by unfold tokLen; have := ht.1; omega
  rw [heq]
  have h1 : ell ≥ 1 := ht.1
  have hlen : i + 13 * (ell - 1) + tokLen 1 < L.length := by
    have := ht.2.1; unfold tokLen at this ⊢; omega
  refine ⟨by omega, hlen, fun t ht' => by omega, ?_, ?_⟩
  · simpa using ht.2.2.2.1
  · intro s hs; simpa using ht.2.2.2.2 s hs

/-- Score of a deficit list for `(k=16, q=76, cn=9)` over `ℤ`:
`score16 ds = 152 * ds.length - 979 * ds.sum`. -/
def score16 (ds : List ℕ) : ℤ := 152 * (ds.length : ℤ) - 979 * (ds.sum : ℤ)

theorem score16_append (a b : List ℕ) : score16 (a ++ b) = score16 a + score16 b := by
  unfold score16; simp only [List.length_append, List.sum_append]; push_cast; ring

theorem score16_zeros (n : ℕ) : score16 (List.replicate n 0) = 152 * (n : ℤ) := by
  unfold score16; simp

theorem score16_0cell : score16 (2 :: List.replicate 12 0) = 18 := by
  unfold score16; simp

theorem score16_1cell : score16 (2 :: List.replicate 11 0) = -134 := by
  unfold score16; simp

theorem score16_tok (ell : ℕ) (hell : 1 ≤ ell) :
    (18 * (ell : ℤ) - 152) = ((ell - 1 : ℕ) : ℤ) * 18 + (-134) := by
  push_cast [Nat.cast_sub hell]; ring

/-- Exact equivalence between `WindowBound 16 9 238 76 ds` and `score16 ds + 1824 ≤ 238`. -/
theorem windowBound16_iff (ds : List ℕ) :
    ChainC.WindowBound 16 9 238 76 ds ↔ score16 ds + 1824 ≤ 238 := by
  unfold ChainC.WindowBound score16
  constructor
  · intro h
    have hZ : ((76 * (2 * ds.length + 2 * (16 - 4)) + 9 * ds.sum : ℕ) : ℤ) ≤
        ((76 * ((16 - 3) * ds.sum) + 238 : ℕ) : ℤ) := by exact_mod_cast h
    have h1 : (16 - 4 : ℕ) = 12 := rfl
    have h2 : (16 - 3 : ℕ) = 13 := rfl
    rw [h1, h2] at hZ
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
    linarith
  · intro h
    have hZ : ((76 * (2 * ds.length + 2 * (16 - 4)) + 9 * ds.sum : ℕ) : ℤ) ≤
        ((76 * ((16 - 3) * ds.sum) + 238 : ℕ) : ℤ) := by
      have h1 : (16 - 4 : ℕ) = 12 := rfl
      have h2 : (16 - 3 : ℕ) = 13 := rfl
      rw [h1, h2]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast hZ

/-- Helper: every element of `l.takeWhile p` satisfies `p`. -/
private theorem mem_takeWhile_pred {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (ha : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.takeWhile_cons] at ha
    cases hpx : p x with
    | false => simp [hpx] at ha
    | true =>
      simp only [hpx] at ha
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact hpx
      · exact ih hrest

/-- Extract a maximal non-zero prefix block `B` and the following `0`-run `Z` from any
list starting with a positive entry. -/
private theorem split_nonzero_zero : ∀ (ds : List ℕ),
    (∃ x t, ds = x :: t ∧ 0 < x) →
    ∃ B Z rest : List ℕ,
      ds = B ++ Z ++ rest ∧ B ≠ [] ∧ (∀ x ∈ B, 0 < x) ∧ (∀ z ∈ Z, z = 0) ∧
      (Z = [] → rest = []) ∧
      (rest = [] ∨ ∃ y t, rest = y :: t ∧ 0 < y)
  | [], ⟨_, _, h, _⟩ => by cases h
  | x :: t, ⟨_, _, heq, hx⟩ => by
    have hx' : 0 < x := by
      have := congrArg List.head? heq; simp at this; subst this; exact hx
    let B := (x :: t).takeWhile (fun a => decide (0 < a))
    let rest1 := (x :: t).dropWhile (fun a => decide (0 < a))
    let Z := rest1.takeWhile (fun a => decide (a = 0))
    let rest2 := rest1.dropWhile (fun a => decide (a = 0))
    have hrest1_eq : rest1 = Z ++ rest2 := (List.takeWhile_append_dropWhile (l := rest1)).symm
    have hrest1_head : ∀ hne : rest1 ≠ [], rest1.head hne = 0 := by
      intro hne
      have hh := List.head_dropWhile_not (p := fun a => decide (0 < a)) (l := x :: t) hne
      simp at hh; omega
    refine ⟨B, Z, rest2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [B, Z, rest2, rest1, List.append_assoc, List.takeWhile_append_dropWhile]
    · simp [B, hx']
    · intro a ha; simpa using mem_takeWhile_pred ha
    · intro z hz; simpa using mem_takeWhile_pred hz
    · intro hZe
      cases h1 : rest1 with
      | nil =>
        have : Z ++ rest2 = [] := by rw [← hrest1_eq, h1]
        exact (List.append_eq_nil_iff.mp this).2
      | cons a l' =>
        have ha0 : a = 0 := by
          have := hrest1_head (by rw [h1]; exact List.cons_ne_nil _ _)
          simpa [h1] using this
        have hZne : Z ≠ [] := by
          change rest1.takeWhile (fun a => decide (a = 0)) ≠ []
          rw [h1, List.takeWhile_cons]; simp [ha0]
        exact absurd hZe hZne
    · cases h : rest2 with
      | nil => left; rfl
      | cons y t' =>
        right; refine ⟨y, t', rfl, ?_⟩
        have hne : rest1.dropWhile (fun a => decide (a = 0)) ≠ [] := by
          change rest2 ≠ []; rw [h]; exact List.cons_ne_nil _ _
        have hhead := List.head_dropWhile_not (p := fun a => decide (a = 0)) (l := rest1) hne
        have hy_eq : (rest1.dropWhile (fun a => decide (a = 0))).head hne = y := by
          have : rest1.dropWhile (fun a => decide (a = 0)) = y :: t' := h
          simp [this]
        rw [hy_eq] at hhead
        simp at hhead; omega

/-- Helper: if `ds = B ++ Z ++ rest` is a window with `B, Z ≠ []` (`Z` all zeros) and
`rest = y :: rt` (`0 < y`), then `rest` is also a window. -/
private theorem isWindow_rest_of_split {ds B Z rest : List ℕ} {y : ℕ} {rt : List ℕ}
    (hw : ChainC.IsWindow ds) (hds : ds = B ++ Z ++ rest)
    (hZ0 : ∀ z ∈ Z, z = 0) (hZne : Z ≠ []) (hr : rest = y :: rt) (hy : 0 < y) :
    ChainC.IsWindow rest := by
  refine ⟨⟨y, rt, hr, hy⟩, ?_, ?_⟩
  · obtain ⟨w, last, hl, hlp⟩ := hw.last_partial
    obtain ⟨ri, rl, hrl⟩ := ChainC.nil_or_concat rest |>.resolve_left
      (by rw [hr]; exact List.cons_ne_nil _ _)
    refine ⟨ri, rl, hrl, ?_⟩
    rw [hds, hrl] at hl
    have hl' : (B ++ Z ++ ri) ++ [rl] = w ++ [last] := by simpa [List.append_assoc] using hl
    have := ChainC.last_eq_of_concat_eq hl'
    omega
  · intro pre blk post hsp hblk_ne hblk_pos hpre hpost
    apply hw.excess (B ++ Z ++ pre) blk post (by rw [hds, hsp]; simp [List.append_assoc])
      hblk_ne hblk_pos
    · rcases hpre with rfl | ⟨p', hp'⟩
      · right
        obtain ⟨z0, Zt, hZeq⟩ := ChainC.nil_or_concat Z |>.resolve_left hZne
        refine ⟨B ++ z0, by rw [hZeq]; simp [List.append_assoc, hZ0 Zt (by rw [hZeq]; simp)]⟩
      · right; refine ⟨B ++ Z ++ p', by rw [hp']; simp [List.append_assoc]⟩
    · exact hpost

/-- Helper: if `∀ a ∈ B, 0 < a`, then `B.length ≤ B.sum`. -/
private theorem len_le_sum_pos {B : List ℕ} (hB : ∀ a ∈ B, 0 < a) : B.length ≤ B.sum :=
  ChainC.length_le_sum_of_pos B hB

/-- Helper: if `∀ a ∈ B, 0 < a`, then `score16 B ≤ -827 * B.sum`. -/
private theorem score16_block_le {B : List ℕ} (hB : ∀ a ∈ B, 0 < a) :
    score16 B ≤ -827 * (B.sum : ℤ) := by
  have hlen : (B.length : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast len_le_sum_pos hB
  unfold score16; linarith

/-- Helper: `B` with `B ≠ []`, `∀ a ∈ B, 0 < a`, `B.sum = 2` is either `[2]` or `[1, 1]`. -/
private theorem block_sum_eq_two {B : List ℕ} (hB : ∀ a ∈ B, 0 < a) (hs : B.sum = 2) :
    B = [2] ∨ B = [1, 1] := by
  match B with
  | [] => simp at hs
  | [a] => left; simp at hs; rw [hs]
  | [a, b] =>
    have ha := hB a (by simp)
    have hb := hB b (by simp)
    simp at hs; right
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    rw [ha1, hb1]
  | a :: b :: c :: t =>
    have ha := hB a (by simp)
    have hb := hB b (by simp)
    have hc := hB c (by simp)
    simp at hs; omega

/-- Piece length from deficit inside `IsModelChain 16`: `sz = 15 - d`. -/
theorem mc16_piece_len {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    {i : ℕ} (hi : i < L.length) :
    (L[i]'hi).length = 15 - (modelDeficits 16 L)[i]'(by simp [modelDeficits, hi]) := by
  have hle := hL.size_le _ (List.getElem_mem hi)
  simp only [modelDeficits, List.getElem_map]
  omega

/-- Main Pure-Kernel Theorem: `WindowBound 16 9 238 76` for every `IsModelChain 16` satisfying
the standard right-run bound `Z.length ≤ 13` (discharged by `chain_run_right_le`). -/
theorem windowBound_16_9_238_76_of_run
    {L : List (List (Vtx 16))} (hL : IsModelChain 16 L)
    (hrun : ∀ (pre Z : List ℕ) (y : ℕ) (post : List ℕ),
      modelDeficits 16 L = pre ++ Z ++ y :: post →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 13)
    (hwin : ChainC.IsWindow (modelDeficits 16 L)) :
    ChainC.WindowBound 16 9 238 76 (modelDeficits 16 L) := by
  rw [windowBound16_iff]
  suffices hmain :
      ∀ (rem : ℕ) (idx base : ℕ) (u : Fin 31) (hist : List ℕ) (t : ℕ) (sc : ℤ),
        (L.length - idx ≤ rem) →
        idx < L.length →
        stateHistInv u hist →
        sc + (psi16 u : ℤ) ≤ 58 →
        base + toksLen hist + 13 * t = idx →
        IsToksAt L base hist →
        IsZeroCells L (base + toksLen hist) t →
        t ≤ 9 →
        ChainC.IsWindow ((modelDeficits 16 L).drop idx) →
        sc + 18 * (t : ℤ) + score16 ((modelDeficits 16 L).drop idx) + 1824 ≤ 238 by
    have hpos : 0 < L.length := by
      obtain ⟨x, rest, hx, _⟩ := hwin.first_partial
      have : (modelDeficits 16 L).length = L.length := by simp [modelDeficits]
      rw [hx] at this; simp at this; omega
    have h0 := hmain L.length 0 0 ⟨2, by omega⟩ [] 0 0 (by omega) hpos
      stateHistInv_init (by simp [psi16]) (by simp [toksLen]) trivial
      (fun s hs => by omega) (by omega) (by simpa using hwin)
    simpa using h0
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ _ hle hlt; omega
  | succ rem ih =>
    intro idx base u hist t sc hrem hlt hinv hsc hpos htoks hzc ht9 hw
    set ds := (modelDeficits 16 L).drop idx with hds_def
    have hds_first : ∃ x rest, ds = x :: rest ∧ 0 < x := hw.first_partial
    obtain ⟨B, Z, rest, hds_eq, hBne, hBpos, hZ0, hZ_eq_nil, hrest⟩ := split_nonzero_zero ds hds_first
    have hBsum_ge2 : 2 ≤ B.sum := by
      obtain ⟨x, hxB, hx2⟩ := hw.excess [] B (Z ++ rest) (by simpa using hds_eq) hBne hBpos
        (Or.inl rfl) (by
          cases hZ : Z with
          | nil => left; simp [hZ_eq_nil hZ]
          | cons z zs =>
            right; refine ⟨zs ++ rest, ?_⟩
            have hz0 := hZ0 z (by rw [hZ]; exact List.mem_cons_self)
            simp [hz0])
      exact le_trans hx2 (List.single_le_sum (fun _ _ => Nat.zero_le _) x hxB)
    have hscore_split : score16 ds = score16 B + score16 Z + score16 rest := by
      rw [hds_eq, score16_append, score16_append]
    have hsc_le58 : sc ≤ 58 := by have := Int.natCast_nonneg (psi16 u); linarith
    have hlen_d : (modelDeficits 16 L).length = L.length := by simp [modelDeficits]
    have hds_get : ∀ m (hm : m < ds.length),
        idx + m < L.length ∧
        (L[idx + m]'(by rw [hds_def, List.length_drop, hlen_d] at hm; omega)).length = 15 - ds[m]'hm := by
      intro m hm
      have hidx_m : idx + m < L.length := by
        rw [hds_def, List.length_drop, hlen_d] at hm; omega
      refine ⟨hidx_m, ?_⟩
      have hget := mc16_piece_len hL hidx_m
      have heq : ds[m]'hm = (modelDeficits 16 L)[idx + m]'(by omega) := by simp [hds_def]
      rw [heq]; exact hget
    -- Helper: prove `Z_any.length ≤ 13` for any zero run followed by `y_any > 0` inside `ds`!
    have hrun_ds : ∀ (pre Z_any : List ℕ) (y_any : ℕ) (post : List ℕ),
        ds = pre ++ Z_any ++ y_any :: post →
        (∀ z ∈ Z_any, z = 0) → 0 < y_any → Z_any.length ≤ 13 := by
      intro pre Z_any y_any post hsp hZa hy
      have htd : modelDeficits 16 L = (modelDeficits 16 L).take idx ++ ds :=
        (List.take_append_drop idx _).symm
      have heq_sp : modelDeficits 16 L =
          ((modelDeficits 16 L).take idx ++ pre) ++ Z_any ++ y_any :: post := by
        conv_lhs => rw [htd, hsp]
        simp only [List.append_assoc]
      exact hrun _ _ _ _ heq_sp hZa hy
    -- Helper: pair-reset closure when `rest = y :: rt` with `3 ≤ y` and `sc + 18*t + extra ≤ 58 + 350`!
    have hpair_reset : ∀ (extra : ℤ) (next_idx : ℕ),
        next_idx = idx + B.length + Z.length →
        (modelDeficits 16 L).drop next_idx = rest →
        ChainC.IsWindow rest →
        (∃ y rt, rest = y :: rt ∧ 3 ≤ y) →
        sc + 18 * (t : ℤ) + score16 B + score16 Z ≤ 408 →
        sc + 18 * (t : ℤ) + score16 ds + 1824 ≤ 238 := by
      intro _ next_idx hni hre hrw ⟨y, rt, hr_c, hy3⟩ hpre_le
      obtain ⟨B2, Z2, rest2, hr_eq, hB2ne, hB2pos, hZ20, hZ2_nil_imp, hrest2⟩ :=
        split_nonzero_zero rest ⟨y, rt, hr_c, by omega⟩
      have hB2sum : 3 ≤ B2.sum := by
        have hy_mem : y ∈ B2 := by
          cases hB2 : B2 with
          | nil => exact absurd hB2 hB2ne
          | cons b bt =>
            have := congrArg List.head? hr_eq
            simp [hr_c, hB2] at this; rw [this]; simp
        exact le_trans hy3 (List.single_le_sum (fun _ _ => Nat.zero_le _) y hy_mem)
      have hsb2 := score16_block_le hB2pos
      have hB2Z : (3 : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2sum
      rcases hrest2 with hr2_nil | ⟨y2, rt2, hr2_cons, hy2_pos⟩
      · have hZ2_nil : Z2 = [] := by
          by_contra hne2
          obtain ⟨z0, Z2t, hZ2eq⟩ := ChainC.nil_or_concat Z2 |>.resolve_left hne2
          obtain ⟨_, last, hrl, hlp⟩ := hrw.last_partial
          rw [hr_eq, hr2_nil, List.append_nil, hZ2eq, ← List.append_assoc] at hrl
          have := ChainC.last_eq_of_concat_eq hrl
          have := hZ20 Z2t (by rw [hZ2eq]; simp); omega
        rw [hscore_split, hr_eq, hZ2_nil, hr2_nil]
        simp only [List.append_nil]
        linarith
      · have hZ2ne : Z2 ≠ [] := fun h => by
          have := hZ2_nil_imp h; rw [hr2_cons] at this; cases this
        have hZ2_13 : Z2.length ≤ 13 :=
          hrun_ds (B ++ Z ++ B2) Z2 y2 rt2
            (by rw [hds_eq, hr_eq, hr2_cons]; simp [List.append_assoc]) hZ20 hy2_pos
        have hZ2_le : (Z2.length : ℤ) ≤ 13 := by exact_mod_cast hZ2_13
        have hsc_Z2 : score16 Z2 = 152 * (Z2.length : ℤ) := by
          unfold score16; rw [ChainC.sum_eq_zero_of_zeros Z2 hZ20]; simp
        set next2 := next_idx + B2.length + Z2.length
        have hrest2_eq : (modelDeficits 16 L).drop next2 = rest2 := by
          have := congrArg (List.drop (B2.length + Z2.length)) hr_eq
          rw [← hre, List.drop_drop] at this
          simpa [next2, List.append_assoc, Nat.add_assoc] using this
        have hnext2_lt : next2 < L.length := by
          have : 0 < rest2.length := by rw [hr2_cons]; simp
          rw [← hrest2_eq, List.length_drop, hlen_d] at this; omega
        have hBpos_len : 0 < B.length := List.length_pos_iff.mpr hBne
        have hih := ih next2 next2 ⟨2, by omega⟩ [] 0
          (sc + 18 * (t : ℤ) + score16 B + score16 Z + score16 B2 + score16 Z2)
          (by omega) hnext2_lt stateHistInv_init
          (by simp [psi16]; linarith)
          (by simp [toksLen]) trivial (fun s hs => by omega) (by omega)
          (by rw [hrest2_eq]; exact isWindow_rest_of_split hrw hr_eq hZ20 hZ2ne hr2_cons hy2_pos)
        rw [hrest2_eq] at hih
        rw [hscore_split, hr_eq, score16_append, score16_append]
        linarith
    -- Case 1: `rest = []` (final block of the window!). Since `IsWindow` ends with a partial piece, `Z = []`!
    have ht_le9 : (t : ℤ) ≤ 9 := by exact_mod_cast ht9
    rcases hrest with hr_nil | ⟨y, rt, hr_cons, hy_pos⟩
    · have hZ_nil : Z = [] := by
        by_contra hZne
        obtain ⟨z0, Zt, hz_eq⟩ := ChainC.nil_or_concat Z |>.resolve_left hZne
        obtain ⟨_, last, hlast_eq, hlast_pos⟩ := hw.last_partial
        rw [hds_eq, hr_nil, List.append_nil, hz_eq, ← List.append_assoc] at hlast_eq
        have := ChainC.last_eq_of_concat_eq hlast_eq
        have := hZ0 Zt (by rw [hz_eq]; simp); omega
      rw [hscore_split, hZ_nil, hr_nil]
      have hs0 : score16 [] = 0 := rfl
      rw [hs0, add_zero, add_zero]
      by_cases hB3 : 3 ≤ B.sum
      · have hsb := score16_block_le hBpos
        have : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hB3
        linarith
      · have hB2 : B.sum = 2 := by omega
        rcases block_sum_eq_two hBpos hB2 with hB_eq | hB_eq
        · rw [hB_eq]; simp [score16]; linarith
        · have ht0 : t = 0 := by
            by_contra htpos
            have hct := hzc (t - 1) (by omega)
            have h0_sz : (L[idx - 1]'(by omega)).length = 15 := by
              have := hct.2.2 11 (by omega)
              simpa [show base + toksLen hist + 13 * (t - 1) + 1 + 11 = idx - 1 by omega] using this
            have hBlen : 1 < ds.length := by rw [hds_eq, hB_eq]; simp
            have hs1 : (L[idx]'(by omega)).length = 14 := by
              have h := (hds_get 0 (by omega)).2
              have : ds[0]'(by omega) = 1 := by simp [hds_eq, hB_eq]
              rw [this] at h; simpa using h
            have hs2 : (L[idx + 1]'(by have := (hds_get 1 hBlen).1; omega)).length = 14 := by
              have h := (hds_get 1 hBlen).2
              have : ds[1]'hBlen = 1 := by simp [hds_eq, hB_eq]
              rw [this] at h; simpa using h
            have hidx1_lt : idx + 1 < L.length := (hds_get 1 hBlen).1
            exact no_0_1_1 hL (i := idx - 1) (by omega) h0_sz
              (by simpa [show idx - 1 + 1 = idx by omega] using hs1)
              (by simpa [show idx - 1 + 2 = idx + 1 by omega] using hs2)
          rw [hB_eq, ht0]; simp [score16]; linarith
    · -- Case 2: `rest = y :: rt` with `y > 0`!
      have hZ_ne : Z ≠ [] := fun h => by
        have := hZ_eq_nil h; rw [hr_cons] at this; cases this
      set next_idx := idx + B.length + Z.length with hnext_def
      have hrest_eq : (modelDeficits 16 L).drop next_idx = rest := by
        have := congrArg (List.drop (B.length + Z.length)) hds_eq
        rw [hds_def, List.drop_drop] at this
        simpa [hnext_def, List.append_assoc, Nat.add_assoc] using this
      have hnext_lt : next_idx < L.length := by
        have hpos_r : 0 < rest.length := by rw [hr_cons]; simp
        have : rest.length = L.length - next_idx := by
          rw [← hrest_eq, List.length_drop, hlen_d]
        omega
      have hrest_win : ChainC.IsWindow rest :=
        isWindow_rest_of_split hw hds_eq hZ0 hZ_ne hr_cons hy_pos
      have hsc_Z : score16 Z = 152 * (Z.length : ℤ) := by
        unfold score16; rw [ChainC.sum_eq_zero_of_zeros Z hZ0]; simp
      have hZ13 : Z.length ≤ 13 :=
        hrun_ds B Z y rt (by rw [hds_eq, hr_cons]) hZ0 hy_pos
      by_cases hB3 : 3 ≤ B.sum
      · have hsb := score16_block_le hBpos
        have hZ_le : (Z.length : ℤ) ≤ 13 := by exact_mod_cast hZ13
        have hB3Z : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hB3
        have hBpos_len : 0 < B.length := List.length_pos_iff.mpr hBne
        have hih := ih next_idx next_idx ⟨2, by omega⟩ [] 0 (sc + 18 * (t : ℤ) + score16 B + score16 Z)
          (by omega) hnext_lt stateHistInv_init
          (by simp [psi16]; linarith)
          (by simp [toksLen]) trivial (fun s hs => by omega) (by omega)
          (by rwa [hrest_eq])
        rw [hrest_eq] at hih
        rw [hscore_split]; linarith
      · have hB2 : B.sum = 2 := by omega
        rcases block_sum_eq_two hBpos hB2 with hB_eq | hB_eq
        · have hB_sz : (L[idx]'hlt).length = 13 := by
            have h := (hds_get 0 (by rw [hds_eq, hB_eq]; simp)).2
            have : ds[0]'(by rw [hds_eq, hB_eq]; simp) = 2 := by simp [hds_eq, hB_eq]
            rw [this] at h; simpa using h
          have hz_len : ∀ (s : ℕ) (hs : s < Z.length),
              (L[idx + 1 + s]'(by have hm : 1 + s < ds.length := by rw [hds_eq, hB_eq]; simp; omega
                                  exact (hds_get (1 + s) hm).1 |> fun h => by simpa [Nat.add_assoc] using h)).length = 15 := by
            intro s hs
            have hm : 1 + s < ds.length := by rw [hds_eq, hB_eq]; simp; omega
            have h := (hds_get (1 + s) hm).2
            have hz0 : ds[1 + s]'hm = 0 := by
              have : ds[1 + s]'hm = Z[s]'hs := by
                have h1 : ds = 2 :: (Z ++ rest) := by rw [hds_eq, hB_eq]; simp
                have hidx_eq : ds[1 + s]'hm = (2 :: (Z ++ rest))[s + 1]'(by rw [← h1]; omega) := by
                  simp only [h1, show 1 + s = s + 1 by omega]
                rw [hidx_eq, List.getElem_cons_succ]
                exact List.getElem_append_left hs
              rw [this]; exact hZ0 _ (List.getElem_mem hs)
            rw [hz0] at h; simpa [Nat.add_assoc] using h
          by_cases hZ10 : Z.length ≤ 10
          · have hZ_le : (Z.length : ℤ) ≤ 10 := by exact_mod_cast hZ10
            have hih := ih next_idx next_idx ⟨2, by omega⟩ [] 0 (sc + 18 * (t : ℤ) + score16 B + score16 Z)
              (by rw [hnext_def, hB_eq]; simp; omega) hnext_lt stateHistInv_init
              (by rw [hB_eq, hsc_Z]; simp [psi16, score16]; linarith)
              (by simp [toksLen]) trivial (fun s hs => by omega) (by omega)
              (by rwa [hrest_eq])
            rw [hrest_eq] at hih
            rw [hscore_split]; linarith
          · by_cases hZ13_eq : Z.length = 13
            · by_cases hy12 : y = 1 ∨ y = 2
              · exfalso
                have hm : 14 < ds.length := by rw [hds_eq, hB_eq, hr_cons]; simp [hZ13_eq]; omega
                have hlen_y : (L[idx + 14]'(hds_get 14 hm).1).length = 15 - y := by
                  have h := (hds_get 14 hm).2
                  have : ds[14]'hm = y := by
                    have h1 : ds = 2 :: (Z ++ y :: rt) := by rw [hds_eq, hB_eq, hr_cons]; simp
                    have hidx14 : ds[14]'hm = (2 :: (Z ++ y :: rt))[14]'(by rw [← h1]; exact hm) := by
                      simp only [h1]
                    rw [hidx14]
                    change (Z ++ y :: rt)[13]'(by simp [hZ13_eq]) = y
                    rw [List.getElem_append_right (by omega : Z.length ≤ 13)]
                    simp [hZ13_eq]
                  rw [this] at h; exact h
                have hlen_y_lt : idx + 14 < L.length := (hds_get 14 hm).1
                exact no_B1_clean hL (i := idx) hlen_y_lt hB_sz
                  (fun s hs => hz_len s (by omega))
                  (by rcases hy12 with rfl | rfl
                      · right; exact hlen_y
                      · left; exact hlen_y)
              · exact hpair_reset 0 next_idx rfl hrest_eq hrest_win ⟨y, rt, hr_cons, by omega⟩
                  (by rw [hB_eq, hsc_Z, hZ13_eq]; simp [score16]; linarith)
            · by_cases hZ12 : Z.length = 12
              · have hzc' : IsZeroCells L (base + toksLen hist) (t + 1) := by
                  intro s hs
                  by_cases hst : s < t
                  · exact hzc s hst
                  · have hseq : s = t := by omega
                    subst hseq
                    refine ⟨by omega, by simpa [hpos] using hB_sz, fun r hr => ?_⟩
                    simpa [hpos, Nat.add_assoc] using hz_len r (by omega)
                by_cases ht_lt9 : t < 9
                · have hih := ih next_idx base u hist (t + 1) sc
                    (by omega) hnext_lt hinv hsc
                    (by rw [hnext_def, hB_eq, hZ12]; simp; omega)
                    htoks hzc' (by omega) (by rwa [hrest_eq])
                  rw [hrest_eq] at hih
                  rw [hscore_split, hB_eq, hsc_Z, hZ12]
                  have hscB : score16 [2] = -1806 := by unfold score16; simp
                  rw [hscB]
                  have ht_cast : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by exact Nat.cast_succ t
                  rw [ht_cast] at hih
                  norm_num at hih ⊢
                  linarith
                · have ht_eq9 : t = 9 := by omega
                  subst ht_eq9
                  by_cases hy12 : y = 1 ∨ y = 2
                  · exfalso
                    have hm : 13 < ds.length := by rw [hds_eq, hB_eq, hr_cons]; simp [hZ12]; omega
                    have h13_lt : idx + 13 < L.length := (hds_get 13 hm).1
                    have hlen_y : (L[base + toksLen hist + 130]'(by omega)).length = 15 - y := by
                      have h := (hds_get 13 hm).2
                      have : ds[13]'hm = y := by
                        have h1 : ds = 2 :: (Z ++ y :: rt) := by rw [hds_eq, hB_eq, hr_cons]; simp
                        have hidx13 : ds[13]'hm = (2 :: (Z ++ y :: rt))[13]'(by rw [← h1]; exact hm) := by
                          simp only [h1]
                        rw [hidx13]
                        change (Z ++ y :: rt)[12]'(by simp [hZ12]) = y
                        rw [List.getElem_append_right (by omega : Z.length ≤ 12)]
                        simp [hZ12]
                      rw [this] at h
                      simpa [show base + toksLen hist + 130 = idx + 13 by omega] using h
                    rcases hy12 with rfl | rfl
                    · exact no_B2_d1 hL (i := base + toksLen hist) (by omega) hzc' (by simpa using hlen_y)
                    · exact no_B2_d2 hL (i := base + toksLen hist) (by omega) hzc' (by simpa using hlen_y)
                  · exact hpair_reset 0 next_idx rfl hrest_eq hrest_win ⟨y, rt, hr_cons, by omega⟩
                      (by rw [hB_eq, hsc_Z, hZ12]; simp [score16]; linarith)
              · have hZ11 : Z.length = 11 := by omega
                set ell := t + 1 with hell_def
                have hell1 : 1 ≤ ell := by omega
                have hell10 : ell ≤ 10 := by omega
                have htok_new : IsTokAt L (base + toksLen hist) ell := by
                  refine ⟨hell1, ?_, ?_, ?_, ?_⟩
                  · unfold tokLen; rw [hnext_def, hB_eq, hZ11] at hnext_lt; simp at hnext_lt; omega
                  · simpa [hell_def] using hzc
                  · simpa [hell_def, hpos] using hB_sz
                  · intro s hs; simpa [hell_def, hpos, Nat.add_assoc] using hz_len s (by omega)
                have htoks_new : IsToksAt L base (hist ++ [ell]) :=
                  isToksAt_append htoks ⟨htok_new, trivial⟩
                have hnext_pos : base + toksLen (hist ++ [ell]) + 13 * 0 = next_idx := by
                  rw [toksLen_append]; simp [toksLen, tokLen, hnext_def, hB_eq, hZ11, hell_def]; omega
                have hdelta_tok : 18 * (t : ℤ) + score16 B + score16 Z = 18 * (ell : ℤ) - 152 := by
                  rw [hB_eq, hsc_Z, hZ11, hell_def]
                  simp only [score16, List.length_singleton, List.sum_singleton]; push_cast; ring
                cases hst : step16 u ell with
                | some v =>
                  have hbell := step16_bellman u hinv.1 ⟨ell, by omega⟩ hell1
                  simp only [hst] at hbell
                  have hbellZ : 18 * (ell : ℤ) + (psi16 v : ℤ) ≤ 152 + (psi16 u : ℤ) := by
                    exact_mod_cast hbell
                  have hih := ih next_idx base v (hist ++ [ell]) 0 (sc + (18 * (ell : ℤ) - 152))
                    (by omega) hnext_lt
                    (stateHistInv_step hinv hell1 hell10 hst)
                    (by linarith) hnext_pos htoks_new (fun s hs => by omega) (by omega)
                    (by rwa [hrest_eq])
                  rw [hrest_eq] at hih
                  rw [hscore_split]; linarith
                | none =>
                  have hnone := step16_none_iff u hinv.1 ⟨ell, by omega⟩ hell1 hst
                  rcases hnone with ⟨hell_eq10, hu3⟩ | ⟨hu9, hell2⟩ | ⟨hu2930, hell8⟩
                  · exfalso
                    have hu_lt1 : ltReq16 u = 1 ∨ ltReq16 u = 2 := by
                      rcases u with ⟨uv, huv⟩; simp only at hu3; unfold ltReq16
                      match uv with
                      | 0 | 1 | 2 => exact absurd hu3 (by omega)
                      | 3 => left; rfl
                      | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
                      | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => right; rfl
                      | _ + 31 => omega
                    obtain ⟨pre, lp, hlp, hhist_eq⟩ : ∃ pre lp, 1 ≤ lp ∧ hist = pre ++ [lp] := by
                      rcases hu_lt1 with h1 | h2
                      · exact hinv.2.2.1 h1
                      · obtain ⟨p, l, hl, he⟩ := hinv.2.2.2.1 h2
                        exact ⟨p, l, by omega, he⟩
                    have ht_lp := (isToksAt_right (by rwa [← hhist_eq] : IsToksAt L base (pre ++ [lp]))).1
                    have h1c := isTokAt_tail_1 ht_lp
                    have hi_1c : base + toksLen pre + tokLen lp - 12 + 12 = base + toksLen hist := by
                      have hlp_len : 12 ≤ tokLen lp := by unfold tokLen; omega
                      rw [hhist_eq, toksLen_append]; simp [toksLen]; omega
                    have ht_eq9 : t = 9 := by simp only at hell_eq10; omega
                    have hzc9 : IsZeroCells L (base + toksLen pre + tokLen lp - 12 + 12) 9 := by
                      rw [hi_1c]; exact fun s hs => hzc s (by omega)
                    have h129_eq : base + toksLen pre + tokLen lp - 12 + 129 = idx := by omega
                    exact no_B3_clean hL (i := base + toksLen pre + tokLen lp - 12) (by omega)
                      h1c hzc9
                      (by simpa [h129_eq] using hB_sz)
                      (by simpa [show base + toksLen pre + tokLen lp - 12 + 130 = idx + 1 by omega] using hz_len 0 (by omega))
                      (by simpa [show base + toksLen pre + tokLen lp - 12 + 131 = idx + 2 by omega] using hz_len 1 (by omega))
                  · obtain ⟨pre, x, hx2, hhist_eq⟩ := hinv.2.2.2.2.2 hu9
                    have hsub_x99 := isToksAt_right (by rwa [← hhist_eq] : IsToksAt L base (pre ++ [x, 9, 9]))
                    have ht2 := isTokAt_tail_2 hx2 hsub_x99.1
                    have hi_t2 : base + toksLen pre + tokLen x - 25 + 257 = base + toksLen hist := by
                      have htx : 25 ≤ tokLen x := by unfold tokLen; omega
                      have : toksLen [x, 9, 9] = tokLen x + 232 := by simp [toksLen, tokLen]
                      rw [hhist_eq, toksLen_append, this]; omega
                    exfalso
                    have hzc1 : IsZeroCells L (base + toksLen pre + tokLen x - 25 + 257) 1 := by
                      rw [hi_t2]; exact fun s hs => hzc s (by simp only at hell2; omega)
                    have h270_len : (L[base + toksLen pre + tokLen x - 25 + 270]'(by simp only at hell2; omega)).length = 13 := by
                      by_cases ht1 : t = 1
                      · simpa [show base + toksLen pre + tokLen x - 25 + 270 = idx by omega] using hB_sz
                      · have hc1 := (hzc 1 (by simp only at hell2; omega)).2.1
                        simpa [show base + toksLen pre + tokLen x - 25 + 270 = base + toksLen hist + 13 * 1 by omega] using hc1
                    exact no_B4 hL (i := base + toksLen pre + tokLen x - 25) (by simp only at hell2; omega)
                      ⟨ht2, by simpa [show base + toksLen pre + tokLen x - 25 + tokLen 2 = base + toksLen pre + tokLen x by unfold tokLen; omega] using hsub_x99.2⟩
                      hzc1 (Or.inl h270_len)
                  · exfalso
                    rcases hu2930 with hu29 | hu30
                    · obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                      have hsub := isToksAt_right (by rwa [hhist_eq] : IsToksAt L base (pre ++ sufPat16 u))
                      have hpat : sufPat16 u = [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] := by
                        rcases u with ⟨uv, _⟩; simp at hu29; subst hu29; rfl
                      rw [hpat] at hsub
                      have hlen_p : toksLen [9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] = 1314 := by decide
                      have hi_e : base + toksLen pre + 1314 = base + toksLen hist := by
                        rw [← hhist_eq, toksLen_append, hpat, hlen_p, Nat.add_assoc]
                      have ht_ge7 : 7 ≤ t := by simp only at hell8; omega
                      have hzc7 : IsZeroCells L (base + toksLen pre + 1314) 7 := by
                        rw [hi_e]; exact fun s hs => hzc s (by omega)
                      have h1405_eq : base + toksLen pre + 1405 = base + toksLen hist + 13 * 7 := by omega
                      by_cases ht7 : t = 7
                      · exact no_B5 hL (i := base + toksLen pre) (by omega) hsub hzc7
                          (by simpa [show base + toksLen pre + 1405 = idx by omega] using hB_sz)
                          (by simpa [show base + toksLen pre + 1406 = idx + 1 by omega] using hz_len 0 (by omega))
                          (by simpa [show base + toksLen pre + 1407 = idx + 2 by omega] using hz_len 1 (by omega))
                      · have hc7 := hzc 7 (by omega)
                        exact no_B5 hL (i := base + toksLen pre) (by omega) hsub hzc7
                          (by simpa [h1405_eq] using hc7.2.1)
                          (by simpa [show base + toksLen pre + 1406 = base + toksLen hist + 13 * 7 + 1 + 0 by omega] using hc7.2.2 0 (by omega))
                          (by simpa [show base + toksLen pre + 1407 = base + toksLen hist + 13 * 7 + 1 + 1 by omega] using hc7.2.2 1 (by omega))
                    · obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                      have hsub := isToksAt_right (by rwa [hhist_eq] : IsToksAt L base (pre ++ sufPat16 u))
                      have hpat : sufPat16 u = [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] := by
                        rcases u with ⟨uv, _⟩; simp at hu30; subst hu30; rfl
                      rw [hpat] at hsub
                      have hlen_p : toksLen [9, 8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8] = 1417 := by decide
                      have hi_e : base + toksLen pre + 1417 = base + toksLen hist := by
                        rw [← hhist_eq, toksLen_append, hpat, hlen_p, Nat.add_assoc]
                      have ht_ge7 : 7 ≤ t := by simp only at hell8; omega
                      have hzc7 : IsZeroCells L (base + toksLen pre + 1417) 7 := by
                        rw [hi_e]; exact fun s hs => hzc s (by omega)
                      have h1508_eq : base + toksLen pre + 1508 = base + toksLen hist + 13 * 7 := by omega
                      by_cases ht7 : t = 7
                      · exact no_B6 hL (i := base + toksLen pre) (by omega) hsub hzc7
                          (by simpa [show base + toksLen pre + 1508 = idx by omega] using hB_sz)
                          (by simpa [show base + toksLen pre + 1509 = idx + 1 by omega] using hz_len 0 (by omega))
                          (by simpa [show base + toksLen pre + 1510 = idx + 2 by omega] using hz_len 1 (by omega))
                      · have hc7 := hzc 7 (by omega)
                        exact no_B6 hL (i := base + toksLen pre) (by omega) hsub hzc7
                          (by simpa [h1508_eq] using hc7.2.1)
                          (by simpa [show base + toksLen pre + 1509 = base + toksLen hist + 13 * 7 + 1 + 0 by omega] using hc7.2.2 0 (by omega))
                          (by simpa [show base + toksLen pre + 1510 = base + toksLen hist + 13 * 7 + 1 + 1 by omega] using hc7.2.2 1 (by omega))
        · exfalso
          have h0_len : (L[idx]'hlt).length = 14 := by
            have h := (hds_get 0 (by rw [hds_eq, hB_eq]; simp)).2
            have : ds[0]'(by rw [hds_eq, hB_eq]; simp) = 1 := by simp [hds_eq, hB_eq]
            rw [this] at h; simpa using h
          have hm1 : 1 < ds.length := by rw [hds_eq, hB_eq]; simp
          have h1_len : (L[idx + 1]'(hds_get 1 hm1).1).length = 14 := by
            have h := (hds_get 1 hm1).2
            have : ds[1]'hm1 = 1 := by simp [hds_eq, hB_eq]
            rw [this] at h; simpa using h
          have hZpos : 0 < Z.length := List.length_pos_iff.mpr hZ_ne
          have hm2 : 2 < ds.length := by rw [hds_eq, hB_eq]; simp; omega
          have h2_len : (L[idx + 2]'(hds_get 2 hm2).1).length = 15 := by
            have h := (hds_get 2 hm2).2
            have : ds[2]'hm2 = 0 := by
              have : ds[2]'hm2 = Z[0]'hZpos := by
                have h1 : ds = 1 :: 1 :: (Z ++ rest) := by rw [hds_eq, hB_eq]; simp
                simp [h1, List.getElem_append_left hZpos]
              rw [this]; exact hZ0 _ (List.getElem_mem hZpos)
            rw [this] at h; simpa using h
          have hidx2_lt : idx + 2 < L.length := (hds_get 2 hm2).1
          exact no_1_1_0 hL (i := idx) hidx2_lt h0_len h1_len h2_len

/-- Unconditional pure-kernel proof of `HStatement 16 9 238 76`! -/
theorem hStatement_16_9_238_76 : HStatement 16 9 238 76 := by
  intro p hp chain hw
  have hmc := chain_isModelChain (by omega : 4 ≤ 16) hp chain
  have hdef := chain_modelDeficits chain
  rw [← hdef] at hw ⊢
  apply windowBound_16_9_238_76_of_run hmc _ hw
  intro pre Z y post hsp hZ0 hy
  rw [hdef] at hsp
  exact chain_run_right_le (by omega : 5 ≤ 16) hp chain pre Z y post hsp hZ0 hy

/-! ## Section 4: Unconditional `Almanac.IsSuperpermutation 16` Headlines (Beating `#65`!) -/

/-- Pure-kernel verification of `ConditionsC 16 9 238 76`. -/
theorem conditionsC_16_9_238_76 : ConditionsC 16 9 238 76 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Pure-kernel verification of `boundC 16 9 238 76 = 22318554341080`
(identical to `r16_d09`'s `boundC 16 9 58 76 = 22318554341080` — zero loss!). -/
theorem boundC_16_9_238_76_eq : boundC 16 9 238 76 = 22318554341080 := by
  unfold boundC hpv piC
  norm_num [Nat.factorial]

/-- Unconditional `Hunter.Ssuper 16 ≥ 22,318,554,341,080` (zero hypotheses!). -/
theorem uncond_boundC_16 : 22318554341080 ≤ Hunter.Ssuper 16 := by
  rw [← boundC_16_9_238_76_eq]
  exact superperm_boundC (by omega) conditionsC_16_9_238_76 hStatement_16_9_238_76

/-- Unconditional `Covers` form at `n = 16`. -/
theorem uncond_covers_16 :
    ∀ w : List (Fin 16), Covers w → 22318554341080 ≤ w.length :=
  (SuperpermBridge.hunter_le_ssuper_iff (by norm_num)).mp uncond_boundC_16

/-- Unconditional canonical `Almanac.IsSuperpermutation 16` lower bound! -/
theorem uncond_S16_ge_22318554341080 :
    ∀ w : Almanac.Word 16, Almanac.IsSuperpermutation 16 w → 22318554341080 ≤ w.length := by
  intro w hw
  exact uncond_covers_16 w (fun p hlen hnd => by
    obtain ⟨u, v, huv⟩ := hw p hnd hlen
    exact ⟨u, v, huv.symm⟩)

/-- Unconditional `Almanac.LowerBoundAt 16 22318554341080`! -/
theorem uncond_S16_lowerBoundAt : Almanac.LowerBoundAt 16 22318554341080 :=
  uncond_S16_ge_22318554341080

/-- Unconditional strict dominance over Bucciotti `#65` (`22,318,554,327,172`, margin `+13,908`),
Jung `#55` (`22,318,554,323,969`, margin `+17,111`), and Halfar `#9` (`22,318,545,949,195`)! -/
theorem uncond_S16_beats_bucciotti_65 :
    Almanac.LowerBoundAt 16 22318554341080 ∧
    (22318554341080 : ℕ) > 22318554327172 ∧
    (22318554341080 : ℕ) - 22318554327172 = 13908 ∧
    (22318554341080 : ℕ) > 22318554323969 ∧
    (22318554341080 : ℕ) > 22318545949195 :=
  ⟨uncond_S16_lowerBoundAt, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65

#print axioms Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65.hStatement_16_9_238_76
#print axioms Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65.uncond_boundC_16
#print axioms Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65.uncond_S16_ge_22318554341080
#print axioms Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65.uncond_S16_lowerBoundAt
#print axioms Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65.uncond_S16_beats_bucciotti_65


