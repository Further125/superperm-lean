import LowerBounds.SModelDef
import LowerBounds.SWord
import LowerBounds.SSound
import LowerBounds.SBridge
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Macro-Cell Structure of `SModelDef.IsModelChain` on `n = 3m + 1`

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms)
formalization of:
1. **Exact piece-word formulas** (`getElem_of_door_chain`, `getLast_of_door_chain`, `exit_append`).
2. **Exact seam rigidity for ALL `k ≥ 5`** (no `k ≤ 15` limit!):
   - `full_run_next_bound`: after `r` (`1 ≤ r ≤ k - 2`) full pieces connected by `cba`,
     `abc, bac, bca` collide immediately, `acb` and `cab` force `Q.length ≤ k - 2 - r`,
     and `cba` is the unique seam allowing a full piece.
   - `full_run_km1_false`: `k - 1` full pieces connected by `cba` collide immediately.
   - `d2_to_full_run_is_cba`: after a piece of deficit `2` (`k - 3` blocks), if `2` full pieces
     follow, the seam out of the deficit-`2` piece is uniquely `cba`.
3. **Exact Jung `(g, h)` macro-cell correspondence on `s = 3m` (`k = 3m + 1`, `m ≥ 4`)**:
   - Pure `Nat → Nat` permutations `gPerm s`, `gInv s`, `hPerm s`, `ghPerm s`, `gPow s r`,
     `hPow s e`, `fBPerm s`, with `O(1)` evaluators (`gPerm_eval`, `gInv_eval`, `hPerm_eval`,
     `ghPerm_eval`, `fBPerm_eval`).
   - `gPow_2m_id`, `gPow_2m_sub1_eq_gInv`.
   - `t0Word_map_gPerm`, `t0Word_map_g_hPow`.
4. **Exact all-`m` (`m ≥ 4`) base collision identities**:
   - `perm_2bb2_rot_t0`: `g ∘ gh ∘ f_b ∘ f_b ∘ g` maps `t0Word s` to `rot_{s-6}(t0[:s]) ++ [0]`.
   - `perm_e_zero_2m_block2_eq_t0`: `g ∘ h^e ∘ g^{2m-1}` maps block `2` of `rowStart s e` to `t0Word s`.
-/

namespace Superperm.Asymptotic.ModelChainMacro

open SuperpermLowerBounds SuperpermLowerBounds.S

/-! ## 1. Rotation, Door, and Piece-Word Helpers -/

def cbaW (x : List ℕ) : List ℕ :=
  x.drop 3 ++ [x.getD 2 0, x.getD 1 0, x.getD 0 0]

theorem cbaW_cons3 (a b c : ℕ) (Y : List ℕ) : cbaW (a :: b :: c :: Y) = Y ++ [c, b, a] := rfl

theorem isRotated_append_comm (P Q : List ℕ) : (P ++ Q) ~r (Q ++ P) :=
  ⟨P.length, List.rotate_append_length_eq P Q⟩

theorem rotate_append_len (P Q : List ℕ) {n : ℕ} (h : n = P.length) :
    (P ++ Q).rotate n = Q ++ P := by
  subst h; exact List.rotate_append_length_eq P Q

theorem rotate_add_len (w : List ℕ) (a b : ℕ) (h : a + b = w.length) :
    (w.rotate a).rotate b = w := by
  rw [List.rotate_rotate, h, List.rotate_length]

theorem doorW_exit_append {k : ℕ} {B : List ℕ} {c : ℕ} (hB : B.length = k - 1) (hk : 2 ≤ k) :
    doorW ((B ++ [c]).rotate (k - 1)) = B.rotate 1 ++ [c] := by
  rw [rotate_append_len B [c] hB.symm]
  cases B with
  | nil => simp at hB; omega
  | cons b₀ t =>
    change doorW (c :: b₀ :: t) = (b₀ :: t).rotate 1 ++ [c]
    rw [doorW_cons, List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
    rfl

theorem exit_append {k : ℕ} {B : List ℕ} {c : ℕ} (hB : B.length = k - 1) :
    (B ++ [c]).rotate (k - 1) = c :: B := by
  rw [rotate_append_len B [c] hB.symm]; rfl

theorem head?_of_head {α : Type} {l : List α} (hne : l ≠ []) {x : α} (h : l.head hne = x) :
    l.head? = some x := by
  cases l with | nil => contradiction | cons _ _ => simpa using h

theorem getElem_of_door_chain {k : ℕ} (hk : 2 ≤ k) :
    ∀ (P : List (List ℕ)) (B : List ℕ) (c : ℕ),
      B.length = k - 1 →
      P.head? = some (B ++ [c]) →
      List.IsChain (DoorEq k) P →
      ∀ (l : ℕ) (hl : l < P.length), P[l] = B.rotate l ++ [c]
  | [], _, _, _, hhead, _, _, _ => by simp at hhead
  | [_], B, c, _, hhead, _, l, hl => by
    simp only [List.length_singleton] at hl
    have hl0 : l = 0 := by omega
    subst hl0
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp [hhead]
  | _ :: v :: rest, B, c, hB, hhead, hchain, l, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have ⟨hd, htail⟩ := List.isChain_cons_cons.mp hchain
    have hv : v = B.rotate 1 ++ [c] := by
      unfold DoorEq at hd; rw [hd, doorW_exit_append hB hk]
    cases l with
    | zero => simp
    | succ l' =>
      have hl' : l' < (v :: rest).length := by simpa using hl
      have ih := getElem_of_door_chain hk (v :: rest) (B.rotate 1) c
        (by rw [List.length_rotate, hB]) (by simp [hv]) htail l' hl'
      simpa [List.rotate_rotate, Nat.add_comm] using ih

theorem getLast_of_door_chain {k : ℕ} (hk : 2 ≤ k) {P : List (List ℕ)} {B : List ℕ} {c : ℕ}
    (hB : B.length = k - 1) (hne : P ≠ []) (hhead : P.head hne = B ++ [c])
    (hchain : List.IsChain (DoorEq k) P) :
    P.getLast hne = B.rotate (P.length - 1) ++ [c] := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  rw [List.getLast_eq_getElem hne]
  exact getElem_of_door_chain hk P B c hB (head?_of_head hne hhead) hchain (P.length - 1) (by omega)

theorem head_split_last2 {k : ℕ} (hk : 3 ≤ k) {w : List ℕ} (hw : w.length = k) :
    ∃ U a c, w = U ++ [a, c] ∧ U.length = k - 2 := by
  have hne : w ≠ [] := by intro h; simp [h] at hw; omega
  let B := w.dropLast
  let c := w.getLast hne
  have hBlen : B.length = k - 1 := by simp [B, hw]
  have hBne : B ≠ [] := by intro h; have := congrArg List.length h; simp [hBlen] at this; omega
  refine ⟨B.dropLast, B.getLast hBne, c, ?_, by rw [List.length_dropLast, hBlen]; omega⟩
  have h1 : w = B ++ [c] := (List.dropLast_append_getLast hne).symm
  have h2 : B = B.dropLast ++ [B.getLast hBne] := (List.dropLast_append_getLast hBne).symm
  calc w = B ++ [c] := h1
    _ = (B.dropLast ++ [B.getLast hBne]) ++ [c] := by congr 1
    _ = B.dropLast ++ [B.getLast hBne, c] := by simp [List.append_assoc]

theorem isChain_doorEq_of_wlink {k : ℕ} (hk : 3 ≤ k) {P : List (List ℕ)}
    (hperm : ∀ w ∈ P, PermW k w)
    (hlinks : List.IsChain (WLink k 2) P)
    (hpw : List.Pairwise (fun a b => ¬ a ~r b) P) :
    List.IsChain (DoorEq k) P := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v rest =>
      have ⟨huv, ht⟩ := List.isChain_cons_cons.mp hlinks
      have ⟨hpu, hpt⟩ := List.pairwise_cons.mp hpw
      have hd : DoorEq k u v :=
        door_of_link hk (hperm u List.mem_cons_self) (hperm v (by simp)) huv (hpu v List.mem_cons_self)
      exact List.isChain_cons_cons.mpr ⟨hd,
        ih (fun w hw => hperm w (List.mem_cons_of_mem _ hw)) ht hpt⟩

theorem rotate_cons_one (x : ℕ) (t : List ℕ) : (x :: t).rotate 1 = t ++ [x] := by
  rw [List.rotate_cons_succ, List.rotate_zero]

theorem rotate_pred_of_append {L : List ℕ} {x : ℕ} {n : ℕ} (h : n + 1 = (L ++ [x]).length) :
    (L ++ [x]).rotate n = x :: L := by
  have hlen : n = L.length := by simp at h; omega
  rw [hlen]; exact List.rotate_append_length_eq L [x]

theorem rotate_pred_of_cons {L : List ℕ} {x : ℕ} {n : ℕ} (h : n + 1 = (x :: L).length) :
    (L ++ [x]).rotate n = x :: L := by
  have hlen : n = L.length := by simp at h; omega
  rw [hlen]; exact List.rotate_append_length_eq L [x]

/-! ## 2. Exact Seam Rigidity Theorems (All `k ≥ 5`) -/

theorem seam_six_cases {k : ℕ} (hk : 3 ≤ k) {x v : List ℕ} (hx : PermW k x) (hv : PermW k v)
    (h : x.drop 3 = v.take (k - 3)) :
    ∃ a b c Y, x = a :: b :: c :: Y ∧ Y.length = k - 3 ∧
      (v = Y ++ [a, b, c] ∨ v = Y ++ [a, c, b] ∨ v = Y ++ [b, a, c] ∨
       v = Y ++ [b, c, a] ∨ v = Y ++ [c, a, b] ∨ v = Y ++ [c, b, a]) := by
  obtain ⟨a, b, c, Y, t0, t1, t2, hxe, hYl, hve, h0, h1, h2, h01, h02, h12⟩ :=
    seam_cases hk hx hv h
  refine ⟨a, b, c, Y, hxe, hYl, ?_⟩
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl <;> simp_all

theorem full_piece_exit {k : ℕ} (hk : 3 ≤ k)
    {P : List (List ℕ)} {U : List ℕ} {a c : ℕ}
    (hU : U.length = k - 2) (hne : P ≠ []) (hhead : P.head hne = U ++ [a, c])
    (hdoor : List.IsChain (DoorEq k) P) (hlen : P.length = k - 1) :
    P.getLast hne = a :: U ++ [c] ∧ (P.getLast hne).rotate (k - 1) = c :: a :: U := by
  have hB : (U ++ [a]).length = k - 1 := by simp [hU]; omega
  have hhead' : P.head hne = (U ++ [a]) ++ [c] := by simpa [List.append_assoc] using hhead
  have hlast : P.getLast hne = a :: U ++ [c] := by
    have h := getLast_of_door_chain (by omega) hB hne hhead' hdoor
    rw [hlen, show k - 1 - 1 = k - 2 by omega] at h
    rw [rotate_pred_of_append (by rw [hB]; omega)] at h
    exact h
  have hex : (P.getLast hne).rotate (k - 1) = c :: a :: U := by
    rw [hlast]
    have h1 := exit_append (k := k) (B := a :: U) (c := c) (by simp [hU]; omega)
    simpa [List.append_assoc] using h1
  exact ⟨hlast, hex⟩

theorem full_piece_cba_eq {U : List ℕ} {a c : ℕ} (hU : 0 < U.length) :
    cbaW (c :: a :: U) = U.rotate 1 ++ [a, c] := by
  cases U with
  | nil => simp at hU
  | cons u T => rw [cbaW_cons3, rotate_cons_one]; simp [List.append_assoc]

theorem full_run_next_bound {k : ℕ} (hk : 5 ≤ k)
    {P0 Pr Q : List (List ℕ)} {U : List ℕ} {a c r : ℕ}
    (hU : U.length = k - 2) (hr1 : 1 ≤ r) (hr2 : r ≤ k - 2)
    (hP0ne : P0 ≠ []) (hP0head : P0.head hP0ne = U ++ [a, c])
    (hP0door : List.IsChain (DoorEq k) P0) (hP0len : P0.length = k - 1)
    (hPrne : Pr ≠ []) (hPrhead : Pr.head hPrne = U.rotate (r - 1) ++ [a, c])
    (hPrdoor : List.IsChain (DoorEq k) Pr) (hPrlen : Pr.length = k - 1)
    (hQne : Q ≠ []) (hQdoor : List.IsChain (DoorEq k) Q)
    (hpermPr : ∀ u ∈ Pr, PermW k u) (hpermQ : ∀ u ∈ Q, PermW k u)
    (hlink : WLink k 3 (Pr.getLast hPrne) (Q.head hQne))
    (hdisj0 : ∀ u ∈ P0, ∀ v ∈ Q, ¬ u ~r v)
    (hdisjr : ∀ u ∈ Pr, ∀ v ∈ Q, ¬ u ~r v) :
    Q.head hQne = U.rotate r ++ [a, c] ∨ Q.length ≤ k - 2 - r := by
  have hUrlen : (U.rotate (r - 1)).length = k - 2 := by rw [List.length_rotate, hU]
  obtain ⟨hPrlast, hPrex⟩ := full_piece_exit (by omega) hUrlen hPrne hPrhead hPrdoor hPrlen
  have hxp : PermW k ((Pr.getLast hPrne).rotate (k - 1)) :=
    (hpermPr _ (List.getLast_mem hPrne)).rotate _
  have hqp : PermW k (Q.head hQne) := hpermQ _ (List.head_mem hQne)
  obtain ⟨x0, x1, x2, Y', hxe, hYl, h6⟩ :=
    seam_six_cases (by omega : 3 ≤ k) hxp hqp hlink
  rw [hPrex] at hxe
  obtain ⟨z, Y, hUr_eq⟩ : ∃ z Y, U.rotate (r - 1) = z :: Y := by
    cases h : U.rotate (r - 1) with
    | nil => simp [h] at hUrlen; omega
    | cons z Y => exact ⟨z, Y, rfl⟩
  rw [hUr_eq] at hxe
  obtain ⟨hx0, hxe⟩ := List.cons.inj hxe
  obtain ⟨hx1, hxe⟩ := List.cons.inj hxe
  obtain ⟨hx2, hYeq'⟩ := List.cons.inj hxe
  subst hx0 hx1 hx2 hYeq'
  have hP0B : (U ++ [a]).length = k - 1 := by simp [hU]; omega
  have hP0get := fun l hl =>
    getElem_of_door_chain (by omega) P0 (U ++ [a]) c hP0B
      (head?_of_head hP0ne (by simpa [List.append_assoc] using hP0head)) hP0door l hl
  have hPrB : (U.rotate (r - 1) ++ [a]).length = k - 1 := by simp [hUrlen]; omega
  have hPrget := fun l hl =>
    getElem_of_door_chain (by omega) Pr (U.rotate (r - 1) ++ [a]) c hPrB
      (head?_of_head hPrne (by simpa [List.append_assoc] using hPrhead)) hPrdoor l hl
  have hYd : U.drop (r - 1) = z :: U.drop r := by
    have hdrop_ne : U.drop (r - 1) ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
    have hrot_eq : U.rotate (r - 1) = U.drop (r - 1) ++ U.take (r - 1) :=
      List.rotate_eq_drop_append_take (by omega)
    rw [hUr_eq] at hrot_eq
    cases hd : U.drop (r - 1) with
    | nil => exact absurd hd hdrop_ne
    | cons d0 ds =>
      rw [hd] at hrot_eq
      have hd0 : d0 = z := (List.cons.inj hrot_eq).1.symm
      have hds : ds = U.drop r := by
        have := congrArg (List.drop 1) hd
        simpa [List.drop_drop, show r - 1 + 1 = r by omega] using this.symm
      rw [hd0, hds]
  have hYeq : Y = U.drop r ++ U.take (r - 1) := by
    have hrot_eq : U.rotate (r - 1) = U.drop (r - 1) ++ U.take (r - 1) :=
      List.rotate_eq_drop_append_take (by omega)
    rw [hUr_eq, hYd] at hrot_eq
    exact (List.cons.inj hrot_eq).2
  rcases h6 with hw | hw | hw | hw | hw | hw
  · -- `abc`: clashes with `Pr.getLast`
    exfalso
    apply hdisjr (Pr.getLast hPrne) (List.getLast_mem hPrne) (Q.head hQne) (List.head_mem hQne)
    rw [hPrlast, hUr_eq, hw]
    exact ⟨2, by simp [List.rotate_cons_succ]⟩
  · -- `acb = Y ++ [c, z, a]`: block `k - 2 - r` clashes with `P0[r - 1]`
    right
    by_contra hgt
    have hidx : k - 2 - r < Q.length := by omega
    have hQB : (Y ++ [c, z]).length = k - 1 := by simp [hYl]; omega
    have hQget := getElem_of_door_chain (by omega) Q (Y ++ [c, z]) a hQB
      (head?_of_head hQne (by simpa [List.append_assoc] using hw)) hQdoor (k - 2 - r) hidx
    have hZlen : (U.drop r).length = k - 2 - r := by rw [List.length_drop]; omega
    have hXt : (U.take (r - 1)).length = r - 1 := by rw [List.length_take]; omega
    have hQrot : (Y ++ [c, z]).rotate (k - 2 - r) = U.take (r - 1) ++ [c, z] ++ U.drop r := by
      rw [hYeq, ← hZlen]
      simpa [List.append_assoc] using
        List.rotate_append_length_eq (U.drop r) (U.take (r - 1) ++ [c, z])
    have hP0rot : P0[r - 1]'(by omega) = (z :: U.drop r ++ [a]) ++ (U.take (r - 1) ++ [c]) := by
      have hp := hP0get (r - 1) (by omega)
      have hUsp : U ++ [a] = U.take (r - 1) ++ (z :: U.drop r ++ [a]) := by
        calc U ++ [a] = (U.take (r - 1) ++ U.drop (r - 1)) ++ [a] := by
                rw [List.take_append_drop]
          _ = U.take (r - 1) ++ (z :: U.drop r ++ [a]) := by rw [hYd]; simp [List.append_assoc]
      rw [hp, hUsp, rotate_append_len (U.take (r - 1)) (z :: U.drop r ++ [a]) hXt.symm]
      simp
    apply hdisj0 (P0[r - 1]'(by omega)) (List.getElem_mem _) (Q[k - 2 - r]'hidx) (List.getElem_mem hidx)
    rw [hP0rot, hQget, hQrot]
    simpa [List.append_assoc] using isRotated_append_comm (z :: U.drop r ++ [a]) (U.take (r - 1) ++ [c])
  · -- `bac`: clashes with `Pr[0]`
    exfalso
    apply hdisjr (Pr[0]'(by omega)) (List.getElem_mem _) (Q.head hQne) (List.head_mem hQne)
    have h1 := hPrget 0 (by omega)
    rw [List.rotate_zero, hUr_eq] at h1
    rw [h1, hw]
    exact ⟨1, by simp [List.rotate_cons_succ]⟩
  · -- `bca`: clashes with `Pr[1]`
    exfalso
    apply hdisjr (Pr[1]'(by omega)) (List.getElem_mem _) (Q.head hQne) (List.head_mem hQne)
    have h1 := hPrget 1 (by omega)
    rw [hUr_eq] at h1
    rw [h1, hw, show (z :: Y ++ [a]).rotate 1 ++ [c] = Y ++ [a, z, c] by
      rw [show z :: Y ++ [a] = z :: (Y ++ [a]) from rfl, rotate_cons_one]; simp [List.append_assoc]]
  · -- `cab = Y ++ [z, c, a]`: block `k - 2 - r` clashes with `P0[r]`
    right
    by_contra hgt
    have hidx : k - 2 - r < Q.length := by omega
    have hQB : (Y ++ [z, c]).length = k - 1 := by simp [hYl]; omega
    have hQget := getElem_of_door_chain (by omega) Q (Y ++ [z, c]) a hQB
      (head?_of_head hQne (by simpa [List.append_assoc] using hw)) hQdoor (k - 2 - r) hidx
    have htake_eq : U.take r = U.take (r - 1) ++ [z] := by
      have h1 : U.take (r - 1) ++ U.drop (r - 1) = U := List.take_append_drop _ _
      have h2 := congrArg (List.take r) h1
      rw [hYd] at h2
      have htl : (U.take (r - 1)).length = r - 1 := by rw [List.length_take]; omega
      have h3 : (U.take (r - 1) ++ z :: U.drop r).take r = U.take (r - 1) ++ [z] := by
        rw [List.take_append, htl, show r - (r - 1) = 1 by omega,
          List.take_of_length_le (by omega : (U.take (r - 1)).length ≤ r)]
        simp
      exact h2.symm.trans h3
    have hZlen : (U.drop r).length = k - 2 - r := by rw [List.length_drop]; omega
    have hXlen : (U.take r).length = r := by rw [List.length_take]; omega
    have hQrot : (Y ++ [z, c]).rotate (k - 2 - r) = U.take r ++ [c] ++ U.drop r := by
      rw [hYeq, htake_eq, ← hZlen]
      simpa [List.append_assoc] using
        List.rotate_append_length_eq (U.drop r) (U.take (r - 1) ++ [z, c])
    have hP0rot : P0[r]'(by omega) = (U.drop r ++ [a]) ++ (U.take r ++ [c]) := by
      have hp := hP0get r (by omega)
      have hUsp : U ++ [a] = U.take r ++ (U.drop r ++ [a]) := by
        rw [← List.append_assoc, List.take_append_drop]
      rw [hp, hUsp, rotate_append_len (U.take r) (U.drop r ++ [a]) hXlen.symm]
      simp
    apply hdisj0 (P0[r]'(by omega)) (List.getElem_mem _) (Q[k - 2 - r]'hidx) (List.getElem_mem hidx)
    rw [hP0rot, hQget, hQrot]
    simpa [List.append_assoc] using isRotated_append_comm (U.drop r ++ [a]) (U.take r ++ [c])
  · -- `cba`: equals `U.rotate r ++ [a, c]`
    left
    have hrot_eq : U.rotate r = Y ++ [z] := by
      calc U.rotate r
          = (U.rotate (r - 1)).rotate 1 := by
              rw [List.rotate_rotate, show r - 1 + 1 = r by omega]
        _ = (z :: Y).rotate 1 := by rw [hUr_eq]
        _ = Y ++ [z] := rotate_cons_one z Y
    rw [hw, hrot_eq]; simp [List.append_assoc]

theorem full_run_km1_false {k : ℕ} {U : List ℕ} {a c : ℕ} (hU : U.length = k - 2) :
    U.rotate (k - 2) ++ [a, c] = U ++ [a, c] := by
  rw [← hU, List.rotate_length]

theorem d2_to_full_run_is_cba {k : ℕ} (hk : 5 ≤ k)
    {P F1 F2 : List (List ℕ)} {U : List ℕ} {a c : ℕ}
    (hU : U.length = k - 2)
    (hPne : P ≠ []) (hPhead : P.head hPne = U ++ [a, c])
    (hPdoor : List.IsChain (DoorEq k) P) (hPlen : P.length = k - 3)
    (hF1ne : F1 ≠ []) (hF1door : List.IsChain (DoorEq k) F1) (hF1len : F1.length = k - 1)
    (hF2ne : F2 ≠ []) (hF2door : List.IsChain (DoorEq k) F2) (hF2len : F2.length = k - 1)
    (hpermP : ∀ u ∈ P, PermW k u) (hpermF1 : ∀ u ∈ F1, PermW k u) (hpermF2 : ∀ u ∈ F2, PermW k u)
    (hlink1 : WLink k 3 (P.getLast hPne) (F1.head hF1ne))
    (hlink2 : WLink k 3 (F1.getLast hF1ne) (F2.head hF2ne))
    (hdisjP1 : ∀ u ∈ P, ∀ v ∈ F1, ¬ u ~r v)
    (hdisjP2 : ∀ u ∈ P, ∀ v ∈ F2, ¬ u ~r v)
    (hdisj12 : ∀ u ∈ F1, ∀ v ∈ F2, ¬ u ~r v) :
    F1.head hF1ne = cbaW ((P.getLast hPne).rotate (k - 1)) := by
  have hPB : (U ++ [a]).length = k - 1 := by simp [hU]; omega
  have hPhead' : P.head hPne = (U ++ [a]) ++ [c] := by simpa [List.append_assoc] using hPhead
  have hP0 : P[0]'(by omega) = U ++ [a, c] := by
    have := getElem_of_door_chain (by omega) P (U ++ [a]) c hPB (head?_of_head hPne hPhead') hPdoor 0 (by omega)
    simpa [List.append_assoc] using this
  have hPlast : P.getLast hPne = (U ++ [a]).rotate (k - 4) ++ [c] := by
    have h := getLast_of_door_chain (by omega) hPB hPne hPhead' hPdoor
    rwa [hPlen, show k - 3 - 1 = k - 4 by omega] at h
  have hY_split : ∃ Y x0 x1, U = Y ++ [x0, x1] ∧ Y.length = k - 4 := by
    have hUne : U ≠ [] := by intro h; have := congrArg List.length h; simp [hU] at this; omega
    let U' := U.dropLast
    let x1 := U.getLast hUne
    have hU1 : U = U' ++ [x1] := (List.dropLast_append_getLast hUne).symm
    have hU'len : U'.length = k - 3 := by rw [List.length_dropLast, hU]; omega
    have hU'ne : U' ≠ [] := by intro h; have := congrArg List.length h; simp [hU'len] at this; omega
    refine ⟨U'.dropLast, U'.getLast hU'ne, x1, ?_, by rw [List.length_dropLast, hU'len]; omega⟩
    calc U = U' ++ [x1] := hU1
      _ = (U'.dropLast ++ [U'.getLast hU'ne]) ++ [x1] := by
          congr 1; exact (List.dropLast_append_getLast hU'ne).symm
      _ = U'.dropLast ++ [U'.getLast hU'ne, x1] := by simp [List.append_assoc]
  obtain ⟨Y, x0, x1, rfl, hYl⟩ := hY_split
  have hPlast_eq : P.getLast hPne = x0 :: x1 :: a :: Y ++ [c] := by
    rw [hPlast, ← hYl]; simp [List.append_assoc]
  have hPex : (P.getLast hPne).rotate (k - 1) = c :: x0 :: x1 :: a :: Y := by
    rw [hPlast_eq]
    have h1 := exit_append (k := k) (B := x0 :: x1 :: a :: Y) (c := c) (by simp [hYl]; omega)
    simpa [List.append_assoc] using h1
  have hxp : PermW k ((P.getLast hPne).rotate (k - 1)) :=
    (hpermP _ (List.getLast_mem hPne)).rotate _
  obtain ⟨a0, b0, c0, W, hxe, _, h6⟩ :=
    seam_six_cases (by omega : 3 ≤ k) hxp (hpermF1 _ (List.head_mem hF1ne)) hlink1
  rw [hPex] at hxe
  obtain ⟨ha0, hxe⟩ := List.cons.inj hxe
  obtain ⟨hb0, hxe⟩ := List.cons.inj hxe
  obtain ⟨hc0, hWeq⟩ := List.cons.inj hxe
  subst ha0 hb0 hc0 hWeq
  have hF2_of_F1 : ∀ t0 t1 t2, F1.head hF1ne = (a :: Y ++ [t0]) ++ [t1, t2] →
      F2.head hF2ne = (a :: Y ++ [t0]).rotate 1 ++ [t1, t2] := by
    intro t0 t1 t2 hF1h
    have hU1len : (a :: Y ++ [t0]).length = k - 2 := by simp [hYl]; omega
    have hres := full_run_next_bound hk hU1len (r := 1) le_rfl (by omega)
      hF1ne hF1h hF1door hF1len hF1ne (by simpa using hF1h) hF1door hF1len
      hF2ne hF2door hpermF1 hpermF2 hlink2 hdisj12 hdisj12
    rcases hres with h | hle
    · exact h
    · omega
  rcases h6 with hf | hf | hf | hf | hf | hf
  · exfalso
    apply hdisjP1 (P.getLast hPne) (List.getLast_mem hPne) (F1.head hF1ne) (List.head_mem hF1ne)
    rw [hPlast_eq, hf]; exact ⟨2, by simp [List.rotate_cons_succ]⟩
  · -- `acb`
    exfalso
    apply hdisjP1 (P.getLast hPne) (List.getLast_mem hPne) (F1[k - 2]'(by omega)) (List.getElem_mem _)
    have hB1 : (a :: Y ++ [c, x1]).length = k - 1 := by simp [hYl]; omega
    have hF1g := getElem_of_door_chain (by omega) F1 (a :: Y ++ [c, x1]) x0 hB1
      (head?_of_head hF1ne (by simpa [List.append_assoc] using hf)) hF1door (k - 2) (by omega)
    rw [show (a :: Y ++ [c, x1]) = (a :: Y ++ [c]) ++ [x1] by simp [List.append_assoc],
      rotate_pred_of_append (by simp [hYl]; omega)] at hF1g
    rw [hF1g, hPlast_eq]
    have hcm := isRotated_append_comm [x0] (x1 :: a :: Y ++ [c])
    exact (by simpa [List.append_assoc] using hcm)
  · -- `bac`
    exfalso
    have hF2h : F2.head hF2ne = Y ++ [x0, a, c, x1] := by
      have h := hF2_of_F1 x0 c x1 (by simpa [List.append_assoc] using hf)
      rw [show a :: Y ++ [x0] = a :: (Y ++ [x0]) from rfl, rotate_cons_one] at h
      simpa [List.append_assoc] using h
    have hB2 : (Y ++ [x0, a, c]).length = k - 1 := by simp [hYl]; omega
    have hF2g := getElem_of_door_chain (by omega) F2 (Y ++ [x0, a, c]) x1 hB2
      (head?_of_head hF2ne (by simpa [List.append_assoc] using hF2h)) hF2door (k - 3) (by omega)
    have hrot : (Y ++ [x0, a, c]).rotate (k - 3) = [a, c] ++ Y ++ [x0] := by
      have hlen : (Y ++ [x0]).length = k - 3 := by simp [hYl]; omega
      rw [show Y ++ [x0, a, c] = (Y ++ [x0]) ++ [a, c] by simp [List.append_assoc],
        ← hlen, List.rotate_append_length_eq]
      simp
    rw [hrot] at hF2g
    apply hdisjP2 (P[0]'(by omega)) (List.getElem_mem _) (F2[k - 3]'(by omega)) (List.getElem_mem _)
    rw [hP0, hF2g]
    have hcm := isRotated_append_comm (Y ++ [x0, x1]) [a, c]
    have hL : Y ++ [x0, x1] ++ [a, c] = (Y ++ [x0, x1]) ++ [a, c] := rfl
    have hR : [a, c] ++ Y ++ [x0] ++ [x1] = [a, c] ++ (Y ++ [x0, x1]) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hL, hR]; exact hcm
  · -- `bca`
    exfalso
    apply hdisjP1 (P[0]'(by omega)) (List.getElem_mem _) (F1[1]'(by omega)) (List.getElem_mem _)
    have hB1 : (a :: Y ++ [x0, x1]).length = k - 1 := by simp [hYl]; omega
    have hF1g := getElem_of_door_chain (by omega) F1 (a :: Y ++ [x0, x1]) c hB1
      (head?_of_head hF1ne (by simpa [List.append_assoc] using hf)) hF1door 1 (by omega)
    rw [hP0, hF1g, show a :: Y ++ [x0, x1] = a :: (Y ++ [x0, x1]) from rfl, rotate_cons_one]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact List.IsRotated.refl _
  · -- `cab`
    exfalso
    have hF2h : F2.head hF2ne = Y ++ [x1, a, c, x0] := by
      have h := hF2_of_F1 x1 c x0 (by simpa [List.append_assoc] using hf)
      rw [show a :: Y ++ [x1] = a :: (Y ++ [x1]) from rfl, rotate_cons_one] at h
      simpa [List.append_assoc] using h
    have hB2 : (Y ++ [x1, a, c]).length = k - 1 := by simp [hYl]; omega
    have hF2g := getElem_of_door_chain (by omega) F2 (Y ++ [x1, a, c]) x0 hB2
      (head?_of_head hF2ne (by simpa [List.append_assoc] using hF2h)) hF2door (k - 4) (by omega)
    have hrot : (Y ++ [x1, a, c]).rotate (k - 4) = [x1, a, c] ++ Y := by
      rw [← hYl]; exact List.rotate_append_length_eq Y [x1, a, c]
    rw [hrot] at hF2g
    apply hdisjP2 (P[0]'(by omega)) (List.getElem_mem _) (F2[k - 4]'(by omega)) (List.getElem_mem _)
    rw [hP0, hF2g]
    simpa [List.append_assoc] using isRotated_append_comm (Y ++ [x0]) [x1, a, c]
  · rw [hPex, cbaW_cons3]; exact hf

/-! ## 3. Jung `(g, h)` Macro-Cell Generators & Fast `O(1)` Evaluators -/

def gPerm (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then s else if x = 2 then s - 2
  else if x = 3 then s - 1 else if x = 4 then 2 else if x = 5 then 1
  else if x ≤ s then x - 3 else x

def gInv (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 5 else if x = 2 then 4
  else if x = s - 2 then 2 else if x = s - 1 then 3 else if x = s then 1
  else if x < s then x + 3 else x

def hPerm (s x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then s
  else if x ≤ s then x - 1 else x

def ghPerm (s x : ℕ) : ℕ := gPerm s (hPerm s x)

def iterPerm (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => f (iterPerm f n x)

def gPow (s r x : ℕ) : ℕ := iterPerm (gPerm s) r x
def hPow (s e x : ℕ) : ℕ := iterPerm (hPerm s) e x
def fBPerm (s x : ℕ) : ℕ := gPow s (2 * (s / 3) - 2) (ghPerm s x)

def t0Word (s : ℕ) : List ℕ := List.range' 3 (s - 2) ++ [2, 1, 0]
def t1Pref (s : ℕ) : List ℕ := 1 :: List.range' 3 (s - 3) ++ [2]
def rowStart (s j : ℕ) : List ℕ :=
  if j = 0 then t0Word s else (t1Pref s).rotate (j - 1) ++ [s, 0]

theorem t1Pref_length {s : ℕ} (hs : 3 ≤ s) : (t1Pref s).length = s - 1 := by
  unfold t1Pref; simp; omega

theorem t0Word_length {s : ℕ} (hs : 2 ≤ s) : (t0Word s).length = s + 1 := by
  unfold t0Word; simp; omega

theorem gPerm_le {s x : ℕ} (hx : x ≤ s) : gPerm s x ≤ s := by
  unfold gPerm; split_ifs <;> omega

theorem gInv_le {s x : ℕ} (hs : 5 ≤ s) (hx : x ≤ s) : gInv s x ≤ s := by
  unfold gInv; split_ifs <;> omega

theorem hPerm_le {s x : ℕ} (hx : x ≤ s) : hPerm s x ≤ s := by
  unfold hPerm; split_ifs <;> omega

theorem ghPerm_le {s x : ℕ} (hx : x ≤ s) : ghPerm s x ≤ s :=
  gPerm_le (hPerm_le hx)

theorem gPow_le {s r x : ℕ} (hx : x ≤ s) : gPow s r x ≤ s := by
  induction r with
  | zero => exact hx
  | succ r ih => exact gPerm_le ih

theorem gPerm_eval {s x : ℕ} (hx : x ≤ s) :
    (x = 0 → gPerm s x = 0) ∧ (x = 1 → gPerm s x = s) ∧ (x = 2 → gPerm s x = s - 2) ∧
    (x = 3 → gPerm s x = s - 1) ∧ (x = 4 → gPerm s x = 2) ∧ (x = 5 → gPerm s x = 1) ∧
    (6 ≤ x → gPerm s x = x - 3) := by
  unfold gPerm
  refine ⟨fun h => by simp [h], fun h => by simp [h], fun h => by simp [h],
    fun h => by simp [h], fun h => by simp [h], fun h => by simp [h],
    fun h => by split_ifs <;> omega⟩

theorem gInv_eval {s x : ℕ} (hs : 9 ≤ s) (hx : x ≤ s) :
    (x = 0 → gInv s x = 0) ∧ (x = 1 → gInv s x = 5) ∧ (x = 2 → gInv s x = 4) ∧
    (x = s - 2 → gInv s x = 2) ∧ (x = s - 1 → gInv s x = 3) ∧ (x = s → gInv s x = 1) ∧
    (3 ≤ x ∧ x ≤ s - 3 → gInv s x = x + 3) := by
  unfold gInv
  refine ⟨fun h => by simp [h], fun h => by simp [h], fun h => by simp [h],
    fun h => by split_ifs <;> omega, fun h => by split_ifs <;> omega,
    fun h => by split_ifs <;> omega, fun h => by split_ifs <;> omega⟩

theorem hPerm_eval {s x : ℕ} (hx : x ≤ s) :
    (x = 0 → hPerm s x = 0) ∧ (x = 1 → hPerm s x = 1) ∧ (x = 2 → hPerm s x = s) ∧
    (3 ≤ x → hPerm s x = x - 1) := by
  unfold hPerm
  refine ⟨fun h => by simp [h], fun h => by simp [h], fun h => by simp [h],
    fun h => by split_ifs <;> omega⟩

theorem gPerm_gInv {s x : ℕ} (hs : 9 ≤ s) (hx : x ≤ s) : gPerm s (gInv s x) = x := by
  have hi := gInv_eval hs hx
  have gp := fun y hy => gPerm_eval (s := s) (x := y) hy
  by_cases h0 : x = 0; · rw [hi.1 h0, (gp 0 (by omega)).1 rfl, h0]
  by_cases h1 : x = 1; · rw [hi.2.1 h1, (gp 5 (by omega)).2.2.2.2.2.1 rfl, h1]
  by_cases h2 : x = 2; · rw [hi.2.2.1 h2, (gp 4 (by omega)).2.2.2.2.1 rfl, h2]
  by_cases hm2 : x = s - 2; · rw [hi.2.2.2.1 hm2, (gp 2 (by omega)).2.2.1 rfl, hm2]
  by_cases hm1 : x = s - 1; · rw [hi.2.2.2.2.1 hm1, (gp 3 (by omega)).2.2.2.1 rfl, hm1]
  by_cases hss : x = s; · rw [hi.2.2.2.2.2.1 hss, (gp 1 (by omega)).2.1 rfl, hss]
  rw [hi.2.2.2.2.2.2 ⟨by omega, by omega⟩, (gp (x + 3) (by omega)).2.2.2.2.2.2 (by omega)]; omega

theorem gInv_gPerm {s x : ℕ} (hs : 9 ≤ s) (hx : x ≤ s) : gInv s (gPerm s x) = x := by
  have gp := gPerm_eval hx
  have hi := fun y hy => gInv_eval (s := s) (x := y) hs hy
  by_cases h0 : x = 0; · rw [gp.1 h0, (hi 0 (by omega)).1 rfl, h0]
  by_cases h1 : x = 1; · rw [gp.2.1 h1, (hi s (by omega)).2.2.2.2.2.1 rfl, h1]
  by_cases h2 : x = 2; · rw [gp.2.2.1 h2, (hi (s - 2) (by omega)).2.2.2.1 rfl, h2]
  by_cases h3 : x = 3; · rw [gp.2.2.2.1 h3, (hi (s - 1) (by omega)).2.2.2.2.1 rfl, h3]
  by_cases h4 : x = 4; · rw [gp.2.2.2.2.1 h4, (hi 2 (by omega)).2.2.1 rfl, h4]
  by_cases h5 : x = 5; · rw [gp.2.2.2.2.2.1 h5, (hi 1 (by omega)).2.1 rfl, h5]
  rw [gp.2.2.2.2.2.2 (by omega), (hi (x - 3) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩]; omega

/-- Closed-form step for `g^k(y)` (`0 ≤ k ≤ m`, `s = 3m ≥ 9`). -/
private def gStepForm (s k y : ℕ) : ℕ :=
  if y = 0 then 0
  else if y = 1 then if k = 0 then 1 else s + 3 - 3 * k
  else if y = 2 then if k = 0 then 2 else s + 1 - 3 * k
  else if 3 * k < y then y - 3 * k
  else
    let q := (y - 3) / 3
    if y % 3 = 0 then s + 2 - 3 * (k - q)
    else if y % 3 = 1 then if k - q = 1 then 2 else s + 4 - 3 * (k - q)
    else if k - q = 1 then 1 else s + 3 - 3 * (k - q)

private theorem gStepForm_le {m k y : ℕ} (hm : 3 ≤ m) (hk : k ≤ m) (hy : y ≤ 3 * m) :
    gStepForm (3 * m) k y ≤ 3 * m := by
  unfold gStepForm; dsimp only
  split_ifs <;> omega

private theorem range'_add (a m n : ℕ) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [List.range']
    rw [ih (a + 1), List.cons_append]
    have ha : a + 1 + m = a + (m + 1) := by omega
    rw [ha]

/-- The `2m`-cycle orbit of `gPerm (3*m)` starting at `1`. -/
private def gCyc1 (m i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i ≤ m then 3 * (m + 1 - i)
  else 3 * (2 * m + 1 - i) - 1

/-- The `m`-cycle orbit of `gPerm (3*m)` starting at `2`. -/
private def gCyc2 (m i : ℕ) : ℕ :=
  if i = 0 then 2 else 3 * (m + 1 - i) - 2

private theorem gCyc1_le {m i : ℕ} (hi : i < 2 * m) : gCyc1 m i ≤ 3 * m := by
  unfold gCyc1; split_ifs <;> omega

private theorem gCyc2_le {m i : ℕ} (hi : i < m) : gCyc2 m i ≤ 3 * m := by
  unfold gCyc2; split_ifs <;> omega

private theorem gPerm_gCyc1 {m i : ℕ} (hm : 3 ≤ m) (hi : i < 2 * m) :
    gPerm (3 * m) (gCyc1 m i) = gCyc1 m ((i + 1) % (2 * m)) := by
  have gp := fun z hz => gPerm_eval (s := 3 * m) (x := z) hz
  have hcur := gCyc1_le hi
  unfold gCyc1
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
      show (1 : ℕ) ≠ 0 by omega, show 1 ≤ m by omega]
    rw [(gp 1 (by omega)).2.1 rfl]; omega
  by_cases hm_eq : i = m
  · subst hm_eq; simp only [h0, le_refl, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : i + 1 < 2 * i),
      show i + 1 ≠ 0 by omega, show ¬(i + 1 ≤ i) by omega]
    rw [show 3 * (i + 1 - i) = 3 by omega, (gp 3 (by omega)).2.2.2.1 rfl]; omega
  by_cases hlt_m : i < m
  · simp only [h0, show i ≤ m by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : i + 1 < 2 * m),
      show i + 1 ≠ 0 by omega, show i + 1 ≤ m by omega]
    rw [(gp (3 * (m + 1 - i)) (by omega)).2.2.2.2.2.2 (by omega)]; omega
  by_cases hlast : i = 2 * m - 1
  · subst hlast
    have hm0 : (2 * m - 1 + 1) % (2 * m) = 0 := by
      rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
    simp only [h0, show ¬(2 * m - 1 ≤ m) by omega, hm0, ↓reduceIte]
    rw [show 3 * (2 * m + 1 - (2 * m - 1)) - 1 = 5 by omega, (gp 5 (by omega)).2.2.2.2.2.1 rfl]
  · simp only [h0, show ¬(i ≤ m) by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : i + 1 < 2 * m),
      show i + 1 ≠ 0 by omega, show ¬(i + 1 ≤ m) by omega]
    rw [(gp (3 * (2 * m + 1 - i) - 1) (by omega)).2.2.2.2.2.2 (by omega)]; omega

private theorem gPerm_gCyc2 {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) :
    gPerm (3 * m) (gCyc2 m i) = gCyc2 m ((i + 1) % m) := by
  have gp := fun z hz => gPerm_eval (s := 3 * m) (x := z) hz
  unfold gCyc2
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      show (1 : ℕ) ≠ 0 by omega]
    rw [(gp 2 (by omega)).2.2.1 rfl]; omega
  by_cases hlast : i = m - 1
  · subst hlast
    have hm0 : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [h0, hm0, ↓reduceIte]
    rw [show 3 * (m + 1 - (m - 1)) - 2 = 4 by omega, (gp 4 (by omega)).2.2.2.2.1 rfl]
  · simp only [h0, ↓reduceIte, Nat.mod_eq_of_lt (by omega : i + 1 < m),
      show i + 1 ≠ 0 by omega]
    rw [(gp (3 * (m + 1 - i) - 2) (by omega)).2.2.2.2.2.2 (by omega)]; omega

private theorem iter_gCyc1 {m : ℕ} (hm : 3 ≤ m) (k i : ℕ) (hi : i < 2 * m) :
    iterPerm (gPerm (3 * m)) k (gCyc1 m i) = gCyc1 m ((i + k) % (2 * m)) := by
  induction k with
  | zero => simp [iterPerm, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [iterPerm, ih, gPerm_gCyc1 hm (Nat.mod_lt _ (by omega))]
    congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem iter_gCyc2 {m : ℕ} (hm : 3 ≤ m) (k i : ℕ) (hi : i < m) :
    iterPerm (gPerm (3 * m)) k (gCyc2 m i) = gCyc2 m ((i + k) % m) := by
  induction k with
  | zero => simp [iterPerm, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [iterPerm, ih, gPerm_gCyc2 hm (Nat.mod_lt _ (by omega))]
    congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- **Exact order theorem**: `g^{2m} = id` on `{0..3m}` for ALL `m ≥ 3`! -/
theorem gPow_2m_id {m x : ℕ} (hm : 3 ≤ m) (hx : x ≤ 3 * m) :
    gPow (3 * m) (2 * m) x = x := by
  show iterPerm (gPerm (3 * m)) (2 * m) x = x
  by_cases h0 : x = 0
  · subst h0
    have hf : ∀ k, iterPerm (gPerm (3 * m)) k 0 = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => simp [iterPerm, ih, gPerm]
    exact hf (2 * m)
  by_cases h1 : x = 1
  · subst h1
    have h := iter_gCyc1 hm (2 * m) 0 (by omega)
    simpa [gCyc1] using h
  by_cases h2 : x = 2
  · subst h2
    have h := iter_gCyc2 hm (2 * m) 0 (by omega)
    simpa [gCyc2, Nat.mod_self] using h
  by_cases hr0 : x % 3 = 0
  · let i := m + 1 - x / 3
    have hi : i < 2 * m := by omega
    have hxi : gCyc1 m i = x := by unfold gCyc1; split_ifs <;> omega
    have h := iter_gCyc1 hm (2 * m) i hi
    rw [hxi, show i + 2 * m = i + 2 * m from rfl, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h
    exact h.trans hxi
  by_cases hr1 : x % 3 = 1
  · let i := m + 1 - (x + 2) / 3
    have hi : i < m := by omega
    have hxi : gCyc2 m i = x := by unfold gCyc2; split_ifs <;> omega
    have h := iter_gCyc2 hm (2 * m) i hi
    rw [hxi, show i + 2 * m = i + m * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi] at h
    exact h.trans hxi
  · let i := 2 * m + 1 - (x + 1) / 3
    have hi : i < 2 * m := by omega
    have hxi : gCyc1 m i = x := by unfold gCyc1; split_ifs <;> omega
    have h := iter_gCyc1 hm (2 * m) i hi
    rw [hxi, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h
    exact h.trans hxi

theorem gPow_2m_sub1_eq_gInv {m x : ℕ} (hm : 3 ≤ m) (hx : x ≤ 3 * m) :
    gPow (3 * m) (2 * m - 1) x = gInv (3 * m) x := by
  have h2m : gPerm (3 * m) (gPow (3 * m) (2 * m - 1) x) = x := by
    have h := gPow_2m_id hm hx
    unfold gPow at h ⊢; rwa [show 2 * m = (2 * m - 1) + 1 by omega, iterPerm] at h
  rw [← gInv_gPerm (by omega : 9 ≤ 3 * m) (gPow_le hx), h2m]

theorem ghPerm_eval {s x : ℕ} (hs : 9 ≤ s) (hx : x ≤ s) :
    (x = 0 → ghPerm s x = 0) ∧ (x = 1 → ghPerm s x = s) ∧ (x = 2 → ghPerm s x = s - 3) ∧
    (x = 3 → ghPerm s x = s - 2) ∧ (x = 4 → ghPerm s x = s - 1) ∧ (x = 5 → ghPerm s x = 2) ∧
    (x = 6 → ghPerm s x = 1) ∧ (7 ≤ x → ghPerm s x = x - 4) := by
  have hh := hPerm_eval hx
  have gp := fun y hy => gPerm_eval (s := s) (x := y) hy
  unfold ghPerm
  refine ⟨fun h => by subst h; rw [(hPerm_eval (by omega)).1 rfl, (gp 0 (by omega)).1 rfl],
    fun h => by subst h; rw [(hPerm_eval (by omega)).2.1 rfl, (gp 1 (by omega)).2.1 rfl],
    fun h => by subst h; rw [(hPerm_eval (by omega)).2.2.1 rfl, (gp s (by omega)).2.2.2.2.2.2 (by omega)],
    fun h => by subst h; rw [(hPerm_eval (by omega)).2.2.2 (by omega), show 3 - 1 = 2 by rfl, (gp 2 (by omega)).2.2.1 rfl],
    fun h => by subst h; rw [(hPerm_eval (by omega)).2.2.2 (by omega), show 4 - 1 = 3 by rfl, (gp 3 (by omega)).2.2.2.1 rfl],
    fun h => by subst h; rw [(hPerm_eval (by omega)).2.2.2 (by omega), show 5 - 1 = 4 by rfl, (gp 4 (by omega)).2.2.2.2.1 rfl],
    fun h => by subst h; rw [(hPerm_eval (by omega)).2.2.2 (by omega), show 6 - 1 = 5 by rfl, (gp 5 (by omega)).2.2.2.2.2.1 rfl],
    fun h => by rw [(hPerm_eval hx).2.2.2 (by omega), (gp (x - 1) (by omega)).2.2.2.2.2.2 (by omega)]; omega⟩

theorem fBPerm_eq_gInv2_gh {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    fBPerm (3 * m) x = gInv (3 * m) (gInv (3 * m) (ghPerm (3 * m) x)) := by
  let s := 3 * m
  have hgh : ghPerm s x ≤ s := ghPerm_le hx
  have hstep : gPow s (2 * m - 1) (ghPerm s x) = gPerm s (gPow s (2 * m - 2) (ghPerm s x)) := by
    unfold gPow; rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, iterPerm]
  show gPow s (2 * (s / 3) - 2) (ghPerm s x) = _
  rw [show s / 3 = m by omega, ← gInv_gPerm (by omega : 9 ≤ s) (gPow_le hgh), ← hstep,
    gPow_2m_sub1_eq_gInv (by omega) hgh]

theorem fBPerm_eval {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    fBPerm (3 * m) x =
      if x = 0 then 0 else if x = 1 then 5 else if x = 2 then 1 else if x = 3 then 4
      else if x = 4 then 6 else if x = 5 then 7 else if x = 6 then 8
      else if x ≤ 3 * m - 3 then x + 2 else if x = 3 * m - 2 then 3 * m
      else if x = 3 * m - 1 then 2 else 3 := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  rw [fBPerm_eq_gInv2_gh hm hx]
  have hge := ghPerm_eval (by omega : 9 ≤ s) hx
  have hgi := fun z hz => gInv_eval (s := s) (x := z) (by omega) hz
  by_cases h0 : x = 0
  · rw [hge.1 h0, (hgi 0 (by omega)).1 rfl, (hgi 0 (by omega)).1 rfl]; simp [h0]
  by_cases h1 : x = 1
  · rw [hge.2.1 h1, (hgi s (by omega)).2.2.2.2.2.1 rfl, (hgi 1 (by omega)).2.1 rfl]; simp [h1]
  by_cases h2 : x = 2
  · rw [hge.2.2.1 h2, (hgi (s - 3) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩,
      show s - 3 + 3 = s by omega, (hgi s (by omega)).2.2.2.2.2.1 rfl]; simp [h2]
  by_cases h3 : x = 3
  · rw [hge.2.2.2.1 h3, (hgi (s - 2) (by omega)).2.2.2.1 rfl, (hgi 2 (by omega)).2.2.1 rfl]; simp [h3]
  by_cases h4 : x = 4
  · rw [hge.2.2.2.2.1 h4, (hgi (s - 1) (by omega)).2.2.2.2.1 rfl,
      (hgi 3 (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩]; simp [h4]
  by_cases h5 : x = 5
  · rw [hge.2.2.2.2.2.1 h5, (hgi 2 (by omega)).2.2.1 rfl,
      (hgi 4 (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩]; simp [h5]
  by_cases h6 : x = 6
  · rw [hge.2.2.2.2.2.2.1 h6, (hgi 1 (by omega)).2.1 rfl,
      (hgi 5 (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩]; simp [h6]
  rw [hge.2.2.2.2.2.2.2 (by omega)]
  by_cases hm3 : x ≤ s - 3
  · rw [(hgi (x - 4) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩,
      show x - 4 + 3 = x - 1 by omega,
      (hgi (x - 1) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩]
    change x - 1 + 3 = if x = 0 then _ else _
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left hm3]
    omega
  by_cases hm2 : x = s - 2
  · rw [hm2, show s - 2 - 4 = s - 6 by omega,
      (hgi (s - 6) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩,
      show s - 6 + 3 = s - 3 by omega,
      (hgi (s - 3) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩]
    rw [ite_eq_right (by omega : s - 2 ≠ 0), ite_eq_right (by omega : s - 2 ≠ 1),
      ite_eq_right (by omega : s - 2 ≠ 2), ite_eq_right (by omega : s - 2 ≠ 3),
      ite_eq_right (by omega : s - 2 ≠ 4), ite_eq_right (by omega : s - 2 ≠ 5),
      ite_eq_right (by omega : s - 2 ≠ 6), ite_eq_right (by omega : ¬(s - 2 ≤ s - 3)),
      ite_eq_left rfl]
    omega
  by_cases hm1 : x = s - 1
  · rw [hm1, show s - 1 - 4 = s - 5 by omega,
      (hgi (s - 5) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩,
      show s - 5 + 3 = s - 2 by omega,
      (hgi (s - 2) (by omega)).2.2.2.1 rfl]
    rw [ite_eq_right (by omega : s - 1 ≠ 0), ite_eq_right (by omega : s - 1 ≠ 1),
      ite_eq_right (by omega : s - 1 ≠ 2), ite_eq_right (by omega : s - 1 ≠ 3),
      ite_eq_right (by omega : s - 1 ≠ 4), ite_eq_right (by omega : s - 1 ≠ 5),
      ite_eq_right (by omega : s - 1 ≠ 6), ite_eq_right (by omega : ¬(s - 1 ≤ s - 3)),
      ite_eq_right (by omega : s - 1 ≠ s - 2), ite_eq_left rfl]
  have hxs : x = s := by omega
  rw [hxs, (hgi (s - 4) (by omega)).2.2.2.2.2.2 ⟨by omega, by omega⟩,
    show s - 4 + 3 = s - 1 by omega, (hgi (s - 1) (by omega)).2.2.2.2.1 rfl]
  rw [ite_eq_right (by omega : s ≠ 0), ite_eq_right (by omega : s ≠ 1),
    ite_eq_right (by omega : s ≠ 2), ite_eq_right (by omega : s ≠ 3),
    ite_eq_right (by omega : s ≠ 4), ite_eq_right (by omega : s ≠ 5),
    ite_eq_right (by omega : s ≠ 6), ite_eq_right (by omega : ¬(s ≤ s - 3)),
    ite_eq_right (by omega : s ≠ s - 2), ite_eq_right (by omega : s ≠ s - 1)]

/-! ## 4. Exact All-`m` (`m ≥ 4`) Macro-Cell & Base Collision Identities -/

theorem t0Word_map_gPerm {s : ℕ} (hs : 9 ≤ s) :
    (t0Word s).map (gPerm s) = (t1Pref s).rotate (s - 3) ++ [s, 0] := by
  have gp := fun y hy => gPerm_eval (s := s) (x := y) hy
  have hL : (t0Word s).map (gPerm s) =
      [s - 1, 2, 1] ++ List.range' 3 (s - 5) ++ [s - 2, s, 0] := by
    unfold t0Word
    have hr : List.range' 3 (s - 2) = [3, 4, 5] ++ List.range' 6 (s - 5) := by
      have : s - 2 = 3 + (s - 5) := by omega
      rw [this, range'_add]; rfl
    rw [hr]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hmap : (List.range' 6 (s - 5)).map (gPerm s) = List.range' 3 (s - 5) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < s - 5 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        rw [(gp (6 + i) (by omega)).2.2.2.2.2.2 (by omega)]; omega
    rw [(gp 3 (by omega)).2.2.2.1 rfl, (gp 4 (by omega)).2.2.2.2.1 rfl,
      (gp 5 (by omega)).2.2.2.2.2.1 rfl, (gp 2 (by omega)).2.2.1 rfl,
      (gp 1 (by omega)).2.1 rfl, (gp 0 (by omega)).1 rfl, hmap]
  have hR : (t1Pref s).rotate (s - 3) = [s - 1, 2, 1] ++ List.range' 3 (s - 5) ++ [s - 2] := by
    unfold t1Pref
    have hr : List.range' 3 (s - 3) = List.range' 3 (s - 5) ++ [s - 2, s - 1] := by
      have : s - 3 = (s - 5) + 2 := by omega
      rw [this, range'_add, show 3 + (s - 5) = s - 2 by omega]
      change List.range' 3 (s - 5) ++ [s - 2, s - 2 + 1] = _
      rw [show s - 2 + 1 = s - 1 by omega]
    rw [hr]
    have hlen : ((1 :: List.range' 3 (s - 5)) ++ [s - 2]).length = s - 3 := by simp; omega
    have heq : (1 :: (List.range' 3 (s - 5) ++ [s - 2, s - 1])) ++ [2] =
        ((1 :: List.range' 3 (s - 5)) ++ [s - 2]) ++ [s - 1, 2] := by simp [List.append_assoc]
    rw [heq, ← hlen, List.rotate_append_length_eq]; simp
  rw [hL, hR]; simp [List.append_assoc]

theorem t0Word_map_hPerm_cyc {s : ℕ} (hs : 9 ≤ s) (r : ℕ) :
    ((List.range' 3 (s - 2) ++ [2]).rotate r).map (hPerm s) =
      (List.range' 3 (s - 2) ++ [2]).rotate (r + (s - 2)) := by
  have hh := fun y hy => hPerm_eval (s := s) (x := y) hy
  rw [List.map_rotate]
  have hbase : (List.range' 3 (s - 2) ++ [2]).map (hPerm s) =
      (List.range' 3 (s - 2) ++ [2]).rotate (s - 2) := by
    have hL : (List.range' 3 (s - 2) ++ [2]).map (hPerm s) = 2 :: List.range' 3 (s - 3) ++ [s] := by
      have hr : List.range' 3 (s - 2) = 3 :: List.range' 4 (s - 3) := by
        have : s - 2 = 1 + (s - 3) := by omega
        rw [this, range'_add]; simp
      rw [hr]
      have hmap : (List.range' 4 (s - 3)).map (hPerm s) = List.range' 3 (s - 3) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          have hi : i < s - 3 := by simpa using hi1
          simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
          rw [(hh (4 + i) (by omega)).2.2.2 (by omega)]; omega
      simp [(hh 3 (by omega)).2.2.2 (by omega), (hh 2 (by omega)).2.2.1 rfl, hmap]
    have hR : (List.range' 3 (s - 2) ++ [2]).rotate (s - 2) = 2 :: List.range' 3 (s - 2) := by
      have hlen : (List.range' 3 (s - 2)).length = s - 2 := by simp
      rw [rotate_append_len (List.range' 3 (s - 2)) [2] hlen.symm]; rfl
    rw [hL, hR]
    have hr : List.range' 3 (s - 2) = List.range' 3 (s - 3) ++ [s] := by
      have : s - 2 = (s - 3) + 1 := by omega
      rw [this, range'_add]; simp [show 3 + (s - 3) = s by omega]
    rw [hr]; simp
  rw [hbase, List.rotate_rotate, Nat.add_comm]

theorem t0Word_map_g_hPow {s e : ℕ} (hs : 9 ≤ s) (he : e ≤ s - 3) :
    (t0Word s).map (fun x => gPerm s (hPow s e x)) =
      (t1Pref s).rotate (s - 3 - e) ++ [s, 0] := by
  have h1 : ∀ k, (List.range' 3 (s - 2) ++ [2]).map (hPow s k) =
      (List.range' 3 (s - 2) ++ [2]).rotate (k * (s - 2)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_mul, List.rotate_zero]
      exact List.map_id _
    | succ k ih =>
      have hcomp : (List.range' 3 (s - 2) ++ [2]).map (hPow s (k + 1)) =
          ((List.range' 3 (s - 2) ++ [2]).map (hPow s k)).map (hPerm s) := by
        rw [List.map_map]; rfl
      rw [hcomp, ih, t0Word_map_hPerm_cyc hs]; congr 1; ring
  have hfix0 : ∀ k, hPow s k 0 = 0 := by
    intro k; induction k with | zero => rfl | succ k ih => show hPerm s (hPow s k 0) = 0; rw [ih]; rfl
  have hfix1 : ∀ k, hPow s k 1 = 1 := by
    intro k; induction k with | zero => rfl | succ k ih => show hPerm s (hPow s k 1) = 1; rw [ih]; rfl
  have h2 : (t0Word s).map (hPow s e) =
      (List.range' 3 (s - 2) ++ [2]).rotate (e * (s - 2)) ++ [1, 0] := by
    unfold t0Word
    rw [show List.range' 3 (s - 2) ++ [2, 1, 0] = (List.range' 3 (s - 2) ++ [2]) ++ [1, 0] by simp,
      List.map_append, h1 e]
    simp [hfix0, hfix1]
  have hmap_base : (List.range' 3 (s - 2) ++ [2]).map (gPerm s) = (t1Pref s).rotate (s - 3) := by
    have ht := t0Word_map_gPerm hs
    unfold t0Word at ht
    rw [show List.range' 3 (s - 2) ++ [2, 1, 0] = (List.range' 3 (s - 2) ++ [2]) ++ [1, 0] by simp,
      List.map_append] at ht
    have hg1 := (gPerm_eval (s := s) (x := 1) (by omega)).2.1 rfl
    have hg0 := (gPerm_eval (s := s) (x := 0) (by omega)).1 rfl
    exact List.append_cancel_right (by simpa [hg1, hg0] using ht)
  have hg1 := (gPerm_eval (s := s) (x := 1) (by omega)).2.1 rfl
  have hg0 := (gPerm_eval (s := s) (x := 0) (by omega)).1 rfl
  have hmod : (s - 3 + e * (s - 2)) % (s - 1) = s - 3 - e := by
    have hstep : e * (s - 2) + e = e * (s - 1) := by
      calc e * (s - 2) + e = e * ((s - 2) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = e * (s - 1) := by rw [show (s - 2) + 1 = s - 1 by omega]
    have hsum : (s - 3 - e) + e * (s - 1) = s - 3 + e * (s - 2) := by omega
    rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hL : (t0Word s).map (fun x => gPerm s (hPow s e x)) =
      ((t0Word s).map (hPow s e)).map (gPerm s) := by rw [List.map_map]; rfl
  rw [hL, h2, List.map_append, List.map_rotate, hmap_base, List.rotate_rotate]
  have hrot_mod : (t1Pref s).rotate (s - 3 + e * (s - 2)) = (t1Pref s).rotate (s - 3 - e) := by
    rw [← List.rotate_mod, t1Pref_length (by omega), hmod]
  rw [hrot_mod]; simp [hg1, hg0]

/-- **Exact Base Rule 3 (`perm_2bb2_rot_t0`)**:
For ALL `m ≥ 4` (`s = 3m`, `b = 2m - 1`), `g ∘ gh ∘ f_b ∘ f_b ∘ g` maps `t0Word s` to
`rot_{s-6}(t0[:s]) ++ [0]`. -/
theorem perm_2bb2_rot_t0 {m : ℕ} (hm : 4 ≤ m) :
    let s := 3 * m
    let p := fun x => gPerm s (ghPerm s (fBPerm s (fBPerm s (gPerm s x))))
    (t0Word s).map p = (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 6) ++ [0] := by
  intro s p
  have hs : 12 ≤ s := by omega
  have hfb : ∀ y, y ≤ s → fBPerm s y =
      if y = 0 then 0 else if y = 1 then 5 else if y = 2 then 1 else if y = 3 then 4
      else if y = 4 then 6 else if y = 5 then 7 else if y = 6 then 8
      else if y ≤ s - 3 then y + 2 else if y = s - 2 then s
      else if y = s - 1 then 2 else 3 := fun y hy => fBPerm_eval hm hy
  have hfb_le : ∀ y, y ≤ s → fBPerm s y ≤ s := fun y hy => by
    rw [hfb y hy]; split_ifs <;> omega
  have hgh_eval : ∀ z, z ≤ s → gPerm s (ghPerm s z) =
      if z = 0 then 0 else if z = 1 then s - 3 else if z = 2 then s - 6
      else if z = 3 then s - 5 else if z = 4 then s - 4 else if z = 5 then s - 2
      else if z = 6 then s else if z = 7 then s - 1 else if z = 8 then 2
      else if z = 9 then 1 else z - 7 := by
    intro z hz
    have hge := ghPerm_eval (by omega : 9 ≤ s) hz
    have gp := fun w hw => gPerm_eval (s := s) (x := w) hw
    by_cases z0 : z = 0; · rw [hge.1 z0, (gp 0 (by omega)).1 rfl]; simp [z0]
    by_cases z1 : z = 1; · rw [hge.2.1 z1, (gp s (by omega)).2.2.2.2.2.2 (by omega)]; simp [z1]
    by_cases z2 : z = 2; · rw [hge.2.2.1 z2, (gp (s - 3) (by omega)).2.2.2.2.2.2 (by omega)]; simp [z2]; omega
    by_cases z3 : z = 3; · rw [hge.2.2.2.1 z3, (gp (s - 2) (by omega)).2.2.2.2.2.2 (by omega)]; simp [z3]; omega
    by_cases z4 : z = 4; · rw [hge.2.2.2.2.1 z4, (gp (s - 1) (by omega)).2.2.2.2.2.2 (by omega)]; simp [z4]; omega
    by_cases z5 : z = 5; · rw [hge.2.2.2.2.2.1 z5, (gp 2 (by omega)).2.2.1 rfl]; simp [z5]
    by_cases z6 : z = 6; · rw [hge.2.2.2.2.2.2.1 z6, (gp 1 (by omega)).2.1 rfl]; simp [z6]
    rw [hge.2.2.2.2.2.2.2 (by omega)]
    by_cases z7 : z = 7; · rw [z7, (gp 3 (by omega)).2.2.2.1 rfl]; simp
    by_cases z8 : z = 8; · rw [z8, (gp 4 (by omega)).2.2.2.2.1 rfl]; simp
    by_cases z9 : z = 9; · rw [z9, (gp 5 (by omega)).2.2.2.2.2.1 rfl]; simp
    rw [(gp (z - 4) (by omega)).2.2.2.2.2.2 (by omega)]
    simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, ↓reduceIte]; omega
  have hff_eval : ∀ u, u ≤ s → fBPerm s (fBPerm s u) =
      if u = 0 then 0 else if u = 1 then 7 else if u = 2 then 5 else if u = 3 then 6
      else if u = 4 then 8 else if u = 5 then 9 else if u = 6 then 10
      else if u ≤ s - 5 then u + 4
      else if u = s - 4 then s else if u = s - 3 then 2 else if u = s - 2 then 3
      else if u = s - 1 then 1 else 4 := by
    intro u hu
    rw [hfb _ (hfb_le u hu), hfb u hu]
    by_cases u0 : u = 0; · subst u0; simp
    by_cases u1 : u = 1; · subst u1; simp
    by_cases u2 : u = 2; · subst u2; simp
    by_cases u3 : u = 3; · subst u3; simp
    by_cases u4 : u = 4; · subst u4; simp
    by_cases u5 : u = 5; · subst u5; norm_num; omega
    by_cases u6 : u = 6; · subst u6; norm_num; omega
    simp only [u0, u1, u2, u3, u4, u5, u6, ↓reduceIte]
    by_cases um5 : u ≤ s - 5
    · rw [ite_eq_left (by omega : u ≤ s - 3), ite_eq_left um5,
        ite_eq_right (by omega : u + 2 ≠ 0), ite_eq_right (by omega : u + 2 ≠ 1),
        ite_eq_right (by omega : u + 2 ≠ 2), ite_eq_right (by omega : u + 2 ≠ 3),
        ite_eq_right (by omega : u + 2 ≠ 4), ite_eq_right (by omega : u + 2 ≠ 5),
        ite_eq_right (by omega : u + 2 ≠ 6), ite_eq_left (by omega : u + 2 ≤ s - 3)]
    by_cases um4 : u = s - 4
    · subst um4
      rw [ite_eq_left (by omega : s - 4 ≤ s - 3), ite_eq_right (by omega : ¬(s - 4 ≤ s - 5)),
        ite_eq_left rfl, ite_eq_right (by omega : s - 4 + 2 ≠ 0),
        ite_eq_right (by omega : s - 4 + 2 ≠ 1), ite_eq_right (by omega : s - 4 + 2 ≠ 2),
        ite_eq_right (by omega : s - 4 + 2 ≠ 3), ite_eq_right (by omega : s - 4 + 2 ≠ 4),
        ite_eq_right (by omega : s - 4 + 2 ≠ 5), ite_eq_right (by omega : s - 4 + 2 ≠ 6),
        ite_eq_right (by omega : ¬(s - 4 + 2 ≤ s - 3)),
        ite_eq_left (by omega : s - 4 + 2 = s - 2)]
    by_cases um3 : u = s - 3
    · subst um3
      rw [ite_eq_left (le_refl (s - 3)), ite_eq_right (by omega : ¬(s - 3 ≤ s - 5)),
        ite_eq_right (by omega : s - 3 ≠ s - 4), ite_eq_left rfl,
        ite_eq_right (by omega : s - 3 + 2 ≠ 0), ite_eq_right (by omega : s - 3 + 2 ≠ 1),
        ite_eq_right (by omega : s - 3 + 2 ≠ 2), ite_eq_right (by omega : s - 3 + 2 ≠ 3),
        ite_eq_right (by omega : s - 3 + 2 ≠ 4), ite_eq_right (by omega : s - 3 + 2 ≠ 5),
        ite_eq_right (by omega : s - 3 + 2 ≠ 6), ite_eq_right (by omega : ¬(s - 3 + 2 ≤ s - 3)),
        ite_eq_right (by omega : s - 3 + 2 ≠ s - 2),
        ite_eq_left (by omega : s - 3 + 2 = s - 1)]
    by_cases um2 : u = s - 2
    · subst um2
      rw [ite_eq_right (by omega : ¬(s - 2 ≤ s - 3)), ite_eq_right (by omega : ¬(s - 2 ≤ s - 5)),
        ite_eq_right (by omega : s - 2 ≠ s - 4), ite_eq_right (by omega : s - 2 ≠ s - 3),
        ite_eq_left rfl, ite_eq_right (by omega : s ≠ 0), ite_eq_right (by omega : s ≠ 1),
        ite_eq_right (by omega : s ≠ 2), ite_eq_right (by omega : s ≠ 3),
        ite_eq_right (by omega : s ≠ 4), ite_eq_right (by omega : s ≠ 5),
        ite_eq_right (by omega : s ≠ 6), ite_eq_right (by omega : ¬(s ≤ s - 3)),
        ite_eq_right (by omega : s ≠ s - 2), ite_eq_right (by omega : s ≠ s - 1), ite_eq_left rfl]
    by_cases um1 : u = s - 1
    · subst um1
      rw [ite_eq_right (by omega : ¬(s - 1 ≤ s - 3)), ite_eq_right (by omega : s - 1 ≠ s - 2),
        ite_eq_right (by omega : ¬(s - 1 ≤ s - 5)), ite_eq_right (by omega : s - 1 ≠ s - 4),
        ite_eq_right (by omega : s - 1 ≠ s - 3), ite_eq_right (by omega : s - 1 ≠ s - 2),
        ite_eq_left rfl, ite_eq_left rfl]
      rw [ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
        ite_eq_left rfl]
    have hus : u = s := by omega
    subst hus
    rw [ite_eq_right (by omega : ¬(s ≤ s - 3)), ite_eq_right (by omega : s ≠ s - 2),
      ite_eq_right (by omega : s ≠ s - 1), ite_eq_right (by omega : ¬(s ≤ s - 5)),
      ite_eq_right (by omega : s ≠ s - 4), ite_eq_right (by omega : s ≠ s - 3),
      ite_eq_right (by omega : s ≠ s - 2), ite_eq_right (by omega : s ≠ s - 1)]
    rw [ite_eq_right (by omega : (3 : ℕ) ≠ 0), ite_eq_right (by omega : (3 : ℕ) ≠ 1),
      ite_eq_right (by omega : (3 : ℕ) ≠ 2), ite_eq_left rfl]
  have hp_eq : ∀ x, x ≤ s → p x =
      if x = 0 then 0 else if x = 1 then s - 4 else if x = 2 then s - 5
      else if x ≤ 6 then x + s - 6 else if x = 7 then 2 else if x = 8 then 1 else x - 6 := by
    intro x hx
    change gPerm s (ghPerm s (fBPerm s (fBPerm s (gPerm s x)))) = _
    have hg_le : gPerm s x ≤ s := gPerm_le hx
    rw [hgh_eval _ (hfb_le _ (hfb_le _ hg_le)), hff_eval _ hg_le]
    have hg := gPerm_eval hx
    by_cases x0 : x = 0; · subst x0; rw [(gPerm_eval (s := s) (by omega)).1 rfl]; simp
    by_cases x1 : x = 1
    · subst x1; rw [(gPerm_eval (s := s) (by omega)).2.1 rfl]
      rw [ite_eq_right (by omega : s ≠ 0), ite_eq_right (by omega : s ≠ 1),
        ite_eq_right (by omega : s ≠ 2), ite_eq_right (by omega : s ≠ 3),
        ite_eq_right (by omega : s ≠ 4), ite_eq_right (by omega : s ≠ 5),
        ite_eq_right (by omega : s ≠ 6), ite_eq_right (by omega : ¬(s ≤ s - 5)),
        ite_eq_right (by omega : s ≠ s - 4), ite_eq_right (by omega : s ≠ s - 3),
        ite_eq_right (by omega : s ≠ s - 2), ite_eq_right (by omega : s ≠ s - 1)]
      norm_num
    by_cases x2 : x = 2
    · subst x2; rw [(gPerm_eval (s := s) (by omega)).2.2.1 rfl]
      rw [ite_eq_right (by omega : s - 2 ≠ 0), ite_eq_right (by omega : s - 2 ≠ 1),
        ite_eq_right (by omega : s - 2 ≠ 2), ite_eq_right (by omega : s - 2 ≠ 3),
        ite_eq_right (by omega : s - 2 ≠ 4), ite_eq_right (by omega : s - 2 ≠ 5),
        ite_eq_right (by omega : s - 2 ≠ 6), ite_eq_right (by omega : ¬(s - 2 ≤ s - 5)),
        ite_eq_right (by omega : s - 2 ≠ s - 4), ite_eq_right (by omega : s - 2 ≠ s - 3),
        ite_eq_left rfl]
      norm_num
    by_cases x3 : x = 3
    · subst x3; rw [(gPerm_eval (s := s) (by omega)).2.2.2.1 rfl]
      rw [ite_eq_right (by omega : s - 1 ≠ 0), ite_eq_right (by omega : s - 1 ≠ 1),
        ite_eq_right (by omega : s - 1 ≠ 2), ite_eq_right (by omega : s - 1 ≠ 3),
        ite_eq_right (by omega : s - 1 ≠ 4), ite_eq_right (by omega : s - 1 ≠ 5),
        ite_eq_right (by omega : s - 1 ≠ 6), ite_eq_right (by omega : ¬(s - 1 ≤ s - 5)),
        ite_eq_right (by omega : s - 1 ≠ s - 4), ite_eq_right (by omega : s - 1 ≠ s - 3),
        ite_eq_right (by omega : s - 1 ≠ s - 2), ite_eq_left rfl]
      norm_num; omega
    by_cases x4 : x = 4
    · subst x4; rw [(gPerm_eval (s := s) (by omega)).2.2.2.2.1 rfl]
      norm_num; omega
    by_cases x5 : x = 5
    · subst x5; rw [(gPerm_eval (s := s) (by omega)).2.2.2.2.2.1 rfl]
      norm_num; omega
    rw [(gPerm_eval (s := s) hx).2.2.2.2.2.2 (by omega)]
    rw [ite_eq_right x0, ite_eq_right x1, ite_eq_right x2]
    by_cases x6 : x = 6
    · subst x6; norm_num
    by_cases x7 : x = 7
    · subst x7; norm_num
    by_cases x8 : x = 8
    · subst x8; norm_num
    rw [ite_eq_right (by omega : ¬(x ≤ 6)), ite_eq_right x7, ite_eq_right x8]
    rw [ite_eq_right (by omega : x - 3 ≠ 0), ite_eq_right (by omega : x - 3 ≠ 1),
      ite_eq_right (by omega : x - 3 ≠ 2), ite_eq_right (by omega : x - 3 ≠ 3),
      ite_eq_right (by omega : x - 3 ≠ 4), ite_eq_right (by omega : x - 3 ≠ 5)]
    by_cases x9 : x = 9
    · subst x9; norm_num
    rw [ite_eq_right (by omega : x - 3 ≠ 6)]
    by_cases hle : x ≤ s - 2
    · rw [ite_eq_left (by omega : x - 3 ≤ s - 5)]
      rw [ite_eq_right (by omega : x - 3 + 4 ≠ 0), ite_eq_right (by omega : x - 3 + 4 ≠ 1),
        ite_eq_right (by omega : x - 3 + 4 ≠ 2), ite_eq_right (by omega : x - 3 + 4 ≠ 3),
        ite_eq_right (by omega : x - 3 + 4 ≠ 4), ite_eq_right (by omega : x - 3 + 4 ≠ 5),
        ite_eq_right (by omega : x - 3 + 4 ≠ 6), ite_eq_right (by omega : x - 3 + 4 ≠ 7),
        ite_eq_right (by omega : x - 3 + 4 ≠ 8), ite_eq_right (by omega : x - 3 + 4 ≠ 9)]
      omega
    by_cases xm1 : x = s - 1
    · subst xm1
      rw [ite_eq_right (by omega : ¬(s - 1 - 3 ≤ s - 5)), ite_eq_left (by omega : s - 1 - 3 = s - 4)]
      rw [ite_eq_right (by omega : s ≠ 0), ite_eq_right (by omega : s ≠ 1),
        ite_eq_right (by omega : s ≠ 2), ite_eq_right (by omega : s ≠ 3),
        ite_eq_right (by omega : s ≠ 4), ite_eq_right (by omega : s ≠ 5),
        ite_eq_right (by omega : s ≠ 6), ite_eq_right (by omega : s ≠ 7),
        ite_eq_right (by omega : s ≠ 8), ite_eq_right (by omega : s ≠ 9)]
      omega
    have hxs : x = s := by omega
    subst hxs
    rw [ite_eq_right (by omega : ¬(s - 3 ≤ s - 5)), ite_eq_right (by omega : s - 3 ≠ s - 4),
      ite_eq_left rfl]
    norm_num
  have hLHS : (t0Word s).map p =
      [s - 3, s - 2, s - 1, s, 2, 1] ++ List.range' 3 (s - 6) ++ [0] := by
    unfold t0Word
    have hr : List.range' 3 (s - 2) = [3, 4, 5, 6, 7, 8] ++ List.range' 9 (s - 8) := by
      have : s - 2 = 6 + (s - 8) := by omega
      rw [this, range'_add]; rfl
    rw [hr]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hmap : (List.range' 9 (s - 8)).map p = List.range' 3 (s - 8) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < s - 8 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        rw [hp_eq (9 + i) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]; omega
    have htail : List.range' 3 (s - 8) ++ [s - 5, s - 4] = List.range' 3 (s - 6) := by
      have : s - 6 = (s - 8) + 2 := by omega
      rw [this, range'_add, show 3 + (s - 8) = s - 5 by omega]
      change _ = List.range' 3 (s - 8) ++ [s - 5, s - 5 + 1]
      rw [show s - 5 + 1 = s - 4 by omega]
    have h3 : p 3 = s - 3 := by rw [hp_eq 3 (by omega)]; norm_num; omega
    have h4 : p 4 = s - 2 := by rw [hp_eq 4 (by omega)]; norm_num; omega
    have h5 : p 5 = s - 1 := by rw [hp_eq 5 (by omega)]; norm_num; omega
    have h6 : p 6 = s := by rw [hp_eq 6 (by omega)]; norm_num
    have h7 : p 7 = 2 := by rw [hp_eq 7 (by omega)]; norm_num
    have h8 : p 8 = 1 := by rw [hp_eq 8 (by omega)]; norm_num
    have h2 : p 2 = s - 5 := by rw [hp_eq 2 (by omega)]; norm_num
    have h1 : p 1 = s - 4 := by rw [hp_eq 1 (by omega)]; norm_num
    have h0 : p 0 = 0 := by rw [hp_eq 0 (by omega)]; norm_num
    rw [h3, h4, h5, h6, h7, h8, h2, h1, h0, hmap, ← htail]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hRHS : (List.range' 3 (s - 2) ++ [2, 1]).rotate (s - 6) =
      [s - 3, s - 2, s - 1, s, 2, 1] ++ List.range' 3 (s - 6) := by
    have hr : List.range' 3 (s - 2) = List.range' 3 (s - 6) ++ [s - 3, s - 2, s - 1, s] := by
      have e4 : ∀ a, List.range' a 4 = [a, a + 1, a + 2, a + 3] := fun a => rfl
      conv_lhs => rw [show s - 2 = (s - 6) + 4 by omega, range'_add, e4]
      rw [show 3 + (s - 6) = s - 3 by omega, show s - 3 + 1 = s - 2 by omega,
        show s - 3 + 2 = s - 1 by omega, show s - 3 + 3 = s by omega]
    rw [hr, show (List.range' 3 (s - 6) ++ [s - 3, s - 2, s - 1, s]) ++ [2, 1] =
        List.range' 3 (s - 6) ++ [s - 3, s - 2, s - 1, s, 2, 1] by simp [List.append_assoc]]
    have hlen : (List.range' 3 (s - 6)).length = s - 6 := by simp
    rw [rotate_append_len (List.range' 3 (s - 6)) [s - 3, s - 2, s - 1, s, 2, 1] hlen.symm]
  rw [hLHS, hRHS]

/-- **Exact Base Rule 2 (`perm_e_zero_2m_block2_eq_t0`)**:
For ALL `m ≥ 4` (`s = 3m`) and ALL `1 ≤ e ≤ s - 3`, `g ∘ h^e ∘ g^{2m-1}` maps block `2` of
`rowStart s e` identically to `t0Word s`. -/
theorem perm_e_zero_2m_block2_eq_t0 {m e : ℕ} (hm : 4 ≤ m) (he1 : 1 ≤ e) (he2 : e ≤ 3 * m - 3) :
    let s := 3 * m
    let p := fun x => gPerm s (hPow s e (gPow s (2 * m - 1) x))
    (((t1Pref s).rotate (e - 1) ++ [s]).rotate 2 ++ [0]).map p = t0Word s := by
  intro s p
  have hs : 12 ≤ s := by omega
  have hh_pow : ∀ k, k ≤ s - 1 → ∀ y, y ≤ s →
      hPow s k y =
        if y = 0 then 0 else if y = 1 then 1
        else if 2 + k ≤ y then y - k else y + (s - 1 - k) := by
    intro k hk
    have hval_eval : ∀ w, w ≤ s →
        (w = 0 → hPerm s w = 0) ∧ (w = 1 → hPerm s w = 1) ∧ (w = 2 → hPerm s w = s) ∧
        (3 ≤ w → hPerm s w = w - 1) := fun w hw => hPerm_eval hw
    induction k with
    | zero => intro y _; simp [hPow, iterPerm]; split_ifs <;> omega
    | succ k ih =>
      intro y hy
      show hPerm s (hPow s k y) = _
      rw [ih (by omega) y hy]
      by_cases hy0 : y = 0; · subst hy0; simp [hPerm]
      by_cases hy1 : y = 1; · subst hy1; simp [hPerm]
      simp only [hy0, hy1, ↓reduceIte]
      by_cases hge : 2 + k ≤ y
      · rw [ite_eq_left hge]
        by_cases heq2 : y - k = 2
        · rw [heq2, (hval_eval 2 (by omega)).2.2.1 rfl, ite_eq_right (by omega)]; omega
        · rw [(hval_eval (y - k) (by omega)).2.2.2 (by omega), ite_eq_left (by omega)]; omega
      · rw [ite_eq_right hge, (hval_eval (y + (s - 1 - k)) (by omega)).2.2.2 (by omega),
          ite_eq_right (by omega)]; omega
  have hpe : ∀ x, x ≤ s → p x =
      if x = 0 then 0 else if x = s then s
      else if x = 1 then if e = 1 then 2 else s - e + 1
      else if x = 2 then s - e
      else if x = e + 2 then 1 else if x = e + 1 then 2
      else if e + 3 ≤ x then x - e else x + s - e - 1 := by
    intro x hx
    show gPerm s (hPow s e (gPow s (2 * m - 1) x)) = _
    rw [gPow_2m_sub1_eq_gInv (by omega) hx]
    have hgi := gInv_eval (by omega : 9 ≤ s) hx
    have gp := fun w hw => gPerm_eval (s := s) (x := w) hw
    have hg_le : gInv s x ≤ s := gInv_le (by omega) hx
    rw [hh_pow e (by omega) _ hg_le]
    have eval_one : ∀ y, y ≤ s →
        gPerm s (if y = 0 then 0 else if y = 1 then 1
          else if 2 + e ≤ y then y - e else y + (s - 1 - e)) =
        if y = 0 then 0 else if y = 1 then s
        else if y = e + 2 then s - 2 else if y = e + 3 then s - 1
        else if y = e + 4 then 2 else if y = e + 5 then 1
        else if e + 6 ≤ y then y - e - 3
        else if y + (s - 1 - e) = 2 then s - 2
        else if y + (s - 1 - e) = 3 then s - 1
        else if y + (s - 1 - e) = 4 then 2
        else if y + (s - 1 - e) = 5 then 1
        else y + s - e - 4 := by
      intro y hy
      by_cases y0 : y = 0; · subst y0; simp [gPerm]
      by_cases y1 : y = 1; · subst y1; simp [gPerm]
      by_cases hge : 2 + e ≤ y
      · rw [ite_eq_right y0, ite_eq_right y1, ite_eq_left hge]
        by_cases c2 : y = e + 2
        · rw [ite_eq_left c2, ite_eq_right y0, ite_eq_right y1, show y - e = 2 by omega, (gp 2 (by omega)).2.2.1 rfl]
        by_cases c3 : y = e + 3
        · rw [ite_eq_right c2, ite_eq_left c3, ite_eq_right y0, ite_eq_right y1, show y - e = 3 by omega, (gp 3 (by omega)).2.2.2.1 rfl]
        by_cases c4 : y = e + 4
        · rw [ite_eq_right c2, ite_eq_right c3, ite_eq_left c4, ite_eq_right y0, ite_eq_right y1, show y - e = 4 by omega, (gp 4 (by omega)).2.2.2.2.1 rfl]
        by_cases c5 : y = e + 5
        · rw [ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5, ite_eq_right y0, ite_eq_right y1,
            show y - e = 5 by omega, (gp 5 (by omega)).2.2.2.2.2.1 rfl]
        rw [ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
          ite_eq_right y0, ite_eq_right y1,
          ite_eq_left (by omega : e + 6 ≤ y), (gp (y - e) (by omega)).2.2.2.2.2.2 (by omega)]
      · rw [ite_eq_right y0, ite_eq_right y1, ite_eq_right hge]
        rw [ite_eq_right (by omega : y ≠ e + 2), ite_eq_right (by omega : y ≠ e + 3),
          ite_eq_right (by omega : y ≠ e + 4), ite_eq_right (by omega : y ≠ e + 5),
          ite_eq_right (by omega : ¬(e + 6 ≤ y))]
        by_cases c2 : y + (s - 1 - e) = 2
        · rw [ite_eq_left c2, ite_eq_right y0, ite_eq_right y1, c2, (gp 2 (by omega)).2.2.1 rfl]
        by_cases c3 : y + (s - 1 - e) = 3
        · rw [ite_eq_right c2, ite_eq_left c3, ite_eq_right y0, ite_eq_right y1, c3, (gp 3 (by omega)).2.2.2.1 rfl]
        by_cases c4 : y + (s - 1 - e) = 4
        · rw [ite_eq_right c2, ite_eq_right c3, ite_eq_left c4, ite_eq_right y0, ite_eq_right y1, c4, (gp 4 (by omega)).2.2.2.2.1 rfl]
        by_cases c5 : y + (s - 1 - e) = 5
        · rw [ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5, ite_eq_right y0, ite_eq_right y1,
            c5, (gp 5 (by omega)).2.2.2.2.2.1 rfl]
        rw [ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
          ite_eq_right y0, ite_eq_right y1,
          (gp (y + (s - 1 - e)) (by omega)).2.2.2.2.2.2 (by omega)]
        omega
    rw [eval_one _ hg_le]
    by_cases x0 : x = 0; · subst x0; rw [(gInv_eval (by omega : 9 ≤ s) (by omega)).1 rfl]; norm_num
    by_cases x1 : x = 1
    · subst x1; rw [(gInv_eval (by omega : 9 ≤ s) (by omega)).2.1 rfl]
      rw [ite_eq_right (by omega : (5 : ℕ) ≠ 0), ite_eq_right (by omega : (5 : ℕ) ≠ 1),
        ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_right (by omega : (1 : ℕ) ≠ s),
        ite_eq_left rfl]
      by_cases he1' : e = 1; · subst he1'; norm_num
      by_cases he2' : e = 2; · subst he2'; norm_num; omega
      by_cases he3' : e = 3; · subst he3'; norm_num; omega
      rw [ite_eq_right (by omega : (5 : ℕ) ≠ e + 2), ite_eq_right (by omega : (5 : ℕ) ≠ e + 3),
        ite_eq_right (by omega : (5 : ℕ) ≠ e + 4), ite_eq_right (by omega : (5 : ℕ) ≠ e + 5),
        ite_eq_right (by omega : ¬(e + 6 ≤ 5)),
        ite_eq_right (by omega : 5 + (s - 1 - e) ≠ 2), ite_eq_right (by omega : 5 + (s - 1 - e) ≠ 3),
        ite_eq_right (by omega : 5 + (s - 1 - e) ≠ 4), ite_eq_right (by omega : 5 + (s - 1 - e) ≠ 5),
        ite_eq_right he1']
      omega
    by_cases x2 : x = 2
    · subst x2; rw [(gInv_eval (by omega : 9 ≤ s) (by omega)).2.2.1 rfl]
      rw [ite_eq_right (by omega : (4 : ℕ) ≠ 0), ite_eq_right (by omega : (4 : ℕ) ≠ 1),
        ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ s),
        ite_eq_right (by omega : (2 : ℕ) ≠ 1), ite_eq_left rfl]
      by_cases he1' : e = 1; · subst he1'; norm_num
      by_cases he2' : e = 2; · subst he2'; norm_num
      rw [ite_eq_right (by omega : (4 : ℕ) ≠ e + 2), ite_eq_right (by omega : (4 : ℕ) ≠ e + 3),
        ite_eq_right (by omega : (4 : ℕ) ≠ e + 4), ite_eq_right (by omega : (4 : ℕ) ≠ e + 5),
        ite_eq_right (by omega : ¬(e + 6 ≤ 4)),
        ite_eq_right (by omega : 4 + (s - 1 - e) ≠ 2), ite_eq_right (by omega : 4 + (s - 1 - e) ≠ 3),
        ite_eq_right (by omega : 4 + (s - 1 - e) ≠ 4), ite_eq_right (by omega : 4 + (s - 1 - e) ≠ 5)]
      omega
    by_cases xm2 : x = s - 2
    · subst xm2; rw [(gInv_eval (by omega : 9 ≤ s) (by omega)).2.2.2.1 rfl]
      rw [ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
        ite_eq_right (by omega : s - 2 ≠ 0), ite_eq_right (by omega : s - 2 ≠ s),
        ite_eq_right (by omega : s - 2 ≠ 1), ite_eq_right (by omega : s - 2 ≠ 2),
        ite_eq_right (by omega : (2 : ℕ) ≠ e + 2), ite_eq_right (by omega : (2 : ℕ) ≠ e + 3),
        ite_eq_right (by omega : (2 : ℕ) ≠ e + 4), ite_eq_right (by omega : (2 : ℕ) ≠ e + 5),
        ite_eq_right (by omega : ¬(e + 6 ≤ 2))]
      by_cases ce1 : e = s - 3
      · subst ce1
        simp only [show 2 + (s - 1 - (s - 3)) = 4 by omega, ↓reduceIte,
          show s - 2 = s - 3 + 1 by omega]
        rw [ite_eq_right (by omega : s - 3 + 1 ≠ s - 3 + 2)]; norm_num
      by_cases ce2 : e = s - 4
      · subst ce2
        simp only [show 2 + (s - 1 - (s - 4)) = 5 by omega, ↓reduceIte,
          show s - 2 = s - 4 + 2 by omega]
        norm_num
      by_cases ce3 : e = s - 5
      · subst ce3
        simp only [show ¬(2 + (s - 1 - (s - 5)) = 2) by omega,
          show ¬(2 + (s - 1 - (s - 5)) = 3) by omega,
          show ¬(2 + (s - 1 - (s - 5)) = 4) by omega,
          show ¬(2 + (s - 1 - (s - 5)) = 5) by omega, ↓reduceIte,
          show ¬(s - 2 = s - 5 + 2) by omega,
          show ¬(s - 2 = s - 5 + 1) by omega,
          show s - 5 + 3 ≤ s - 2 by omega]
        omega
      simp only [show ¬(2 + (s - 1 - e) = 2) by omega,
        show ¬(2 + (s - 1 - e) = 3) by omega,
        show ¬(2 + (s - 1 - e) = 4) by omega,
        show ¬(2 + (s - 1 - e) = 5) by omega, ↓reduceIte,
        show ¬(s - 2 = e + 2) by omega,
        show ¬(s - 2 = e + 1) by omega,
        show e + 3 ≤ s - 2 by omega]
      omega
    by_cases xm1 : x = s - 1
    · subst xm1; rw [(gInv_eval (by omega : 9 ≤ s) (by omega)).2.2.2.2.1 rfl]
      rw [ite_eq_right (by omega : (3 : ℕ) ≠ 0), ite_eq_right (by omega : (3 : ℕ) ≠ 1),
        ite_eq_right (by omega : s - 1 ≠ 0), ite_eq_right (by omega : s - 1 ≠ s),
        ite_eq_right (by omega : s - 1 ≠ 1), ite_eq_right (by omega : s - 1 ≠ 2)]
      by_cases ce1 : e = 1
      · subst ce1
        simp only [show (3 : ℕ) = 1 + 2 by omega, ↓reduceIte,
          show ¬(s - 1 = 1 + 2) by omega,
          show ¬(s - 1 = 1 + 1) by omega,
          show 1 + 3 ≤ s - 1 by omega]
        omega
      rw [ite_eq_right (by omega : (3 : ℕ) ≠ e + 2), ite_eq_right (by omega : (3 : ℕ) ≠ e + 3),
        ite_eq_right (by omega : (3 : ℕ) ≠ e + 4), ite_eq_right (by omega : (3 : ℕ) ≠ e + 5),
        ite_eq_right (by omega : ¬(e + 6 ≤ 3))]
      by_cases ce2 : e = s - 3
      · subst ce2
        simp only [show s - 1 = s - 3 + 2 by omega, ↓reduceIte]
        rw [show 3 + (s - 3 + 2 - (s - 3)) = 5 by omega]; norm_num
      by_cases ce3 : e = s - 4
      · subst ce3
        simp only [show ¬(3 + (s - 1 - (s - 4)) = 2) by omega,
          show ¬(3 + (s - 1 - (s - 4)) = 3) by omega,
          show ¬(3 + (s - 1 - (s - 4)) = 4) by omega,
          show ¬(3 + (s - 1 - (s - 4)) = 5) by omega, ↓reduceIte,
          show ¬(s - 1 = s - 4 + 2) by omega,
          show ¬(s - 1 = s - 4 + 1) by omega,
          show s - 4 + 3 ≤ s - 1 by omega]
        omega
      simp only [show ¬(3 + (s - 1 - e) = 2) by omega,
        show ¬(3 + (s - 1 - e) = 3) by omega,
        show ¬(3 + (s - 1 - e) = 4) by omega,
        show ¬(3 + (s - 1 - e) = 5) by omega, ↓reduceIte,
        show ¬(s - 1 = e + 2) by omega,
        show ¬(s - 1 = e + 1) by omega,
        show e + 3 ≤ s - 1 by omega]
      omega
    by_cases xs : x = s
    · subst xs; rw [(gInv_eval (by omega : 9 ≤ s) (by omega)).2.2.2.2.2.1 rfl]
      rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl,
        ite_eq_right (by omega : s ≠ 0), ite_eq_left rfl]
    rw [(gInv_eval (by omega : 9 ≤ s) hx).2.2.2.2.2.2 ⟨by omega, by omega⟩]
    rw [ite_eq_right x0, ite_eq_right xs, ite_eq_right x1, ite_eq_right x2,
      ite_eq_right (by omega : x + 3 ≠ 0), ite_eq_right (by omega : x + 3 ≠ 1)]
    by_cases c1 : x = e + 1
    · subst c1
      rw [ite_eq_right (by omega : e + 1 + 3 ≠ e + 2), ite_eq_right (by omega : e + 1 + 3 ≠ e + 3),
        ite_eq_left (by omega : e + 1 + 3 = e + 4),
        ite_eq_right (by omega : e + 1 ≠ e + 2), ite_eq_left rfl]
    by_cases c2 : x = e + 2
    · subst c2
      rw [ite_eq_right (by omega : e + 2 + 3 ≠ e + 2), ite_eq_right (by omega : e + 2 + 3 ≠ e + 3),
        ite_eq_right (by omega : e + 2 + 3 ≠ e + 4), ite_eq_left (by omega : e + 2 + 3 = e + 5),
        ite_eq_left rfl]
    by_cases c3 : x = e - 1
    · subst c3
      rw [ite_eq_left (by omega : e - 1 + 3 = e + 2),
        ite_eq_right c2, ite_eq_right c1, ite_eq_right (by omega : ¬(e + 3 ≤ e - 1))]
      omega
    by_cases c4 : x = e
    · subst c4
      rw [ite_eq_right (by omega : x + 3 ≠ x + 2), ite_eq_left rfl,
        ite_eq_right c2, ite_eq_right c1, ite_eq_right (by omega : ¬(x + 3 ≤ x))]
      omega
    by_cases hge : e + 3 ≤ x
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right c2, ite_eq_right c1, ite_eq_left hge]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right c2, ite_eq_right c1, ite_eq_right hge]
      by_cases h_s2 : x + 3 + (s - 1 - e) = 2; · omega
      by_cases h_s3 : x + 3 + (s - 1 - e) = 3; · omega
      by_cases h_s4 : x + 3 + (s - 1 - e) = 4; · omega
      by_cases h_s5 : x + 3 + (s - 1 - e) = 5; · omega
      rw [ite_eq_right h_s2, ite_eq_right h_s3, ite_eq_right h_s4, ite_eq_right h_s5]; omega
  unfold t0Word
  by_cases he_eq : e = 1
  · subst he_eq
    have hbl : ((t1Pref s).rotate (1 - 1) ++ [s]).rotate 2 ++ [0] =
        List.range' 4 (s - 4) ++ [2, s, 1, 3, 0] := by
      unfold t1Pref
      have hr1 : List.range' 3 (s - 3) = 3 :: List.range' 4 (s - 4) := by
        have : s - 3 = 1 + (s - 4) := by omega
        rw [this, range'_add]; simp
      rw [hr1]; simp [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
    rw [hbl]
    simp only [List.map_append, List.map_cons, List.map_nil]
    have hm1 : (List.range' 4 (s - 4)).map p = List.range' 3 (s - 4) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < s - 4 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        rw [hpe (4 + i) (by omega)]; split_ifs <;> omega
    have htail : List.range' 3 (s - 4) ++ [s - 1, s] = List.range' 3 (s - 2) := by
      have : s - 2 = (s - 4) + 2 := by omega
      rw [this, range'_add, show 3 + (s - 4) = s - 1 by omega]
      change List.range' 3 (s - 4) ++ [s - 1, s] = List.range' 3 (s - 4) ++ [s - 1, s - 1 + 1]
      rw [show s - 1 + 1 = s by omega]
    rw [hm1, hpe 2 (by omega), hpe s (by omega), hpe 1 (by omega), hpe 3 (by omega), hpe 0 (by omega), ← htail]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine congrArg (List.range' 3 (s - 4) ++ ·) ?_
    simp [ite_eq_right (by omega : 2 ≠ s), ite_eq_right (by omega : 1 ≠ s),
      ite_eq_right (by omega : 3 ≠ s), ite_eq_right (by omega : s ≠ 0)]
  · have hbl : ((t1Pref s).rotate (e - 1) ++ [s]).rotate 2 ++ [0] =
        List.range' (e + 3) (s - 3 - e) ++ [2, 1] ++ List.range' 3 (e - 2) ++ [s, e + 1, e + 2, 0] := by
      unfold t1Pref
      have hlen1 : (1 :: List.range' 3 (e - 2)).length = e - 1 := by simp; omega
      have hr_split : List.range' 3 (s - 3) =
          List.range' 3 (e - 2) ++ [e + 1, e + 2] ++ List.range' (e + 3) (s - 3 - e) := by
        conv_lhs => rw [show s - 3 = (e - 2) + (2 + (s - 3 - e)) by omega, range'_add, range'_add]
        rw [show 3 + (e - 2) = e + 1 by omega]
        change List.range' 3 (e - 2) ++ ((e + 1) :: (e + 1 + 1) :: List.range' (e + 1 + 2) (s - 3 - e)) = _
        rw [show e + 1 + 1 = e + 2 by omega, show e + 1 + 2 = e + 3 by omega]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have ht1_rot : (1 :: List.range' 3 (s - 3) ++ [2]).rotate (e - 1) =
          [e + 1, e + 2] ++ List.range' (e + 3) (s - 3 - e) ++ [2, 1] ++ List.range' 3 (e - 2) := by
        rw [hr_split]
        have heq : (1 :: (List.range' 3 (e - 2) ++ [e + 1, e + 2] ++ List.range' (e + 3) (s - 3 - e))) ++ [2] =
            (1 :: List.range' 3 (e - 2)) ++ ([e + 1, e + 2] ++ List.range' (e + 3) (s - 3 - e) ++ [2]) := by
          simp
        rw [heq, ← hlen1, List.rotate_append_length_eq]; simp [List.append_assoc]
      rw [ht1_rot]; simp [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
    rw [hbl]
    simp only [List.map_append, List.map_cons, List.map_nil]
    have hm1 : (List.range' (e + 3) (s - 3 - e)).map p = List.range' 3 (s - 3 - e) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < s - 3 - e := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        rw [hpe (e + 3 + i) (by omega)]; split_ifs <;> omega
    have hm2 : (List.range' 3 (e - 2)).map p = List.range' (s - e + 2) (e - 2) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < e - 2 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        rw [hpe (3 + i) (by omega)]; split_ifs <;> omega
    have hr_join : List.range' 3 (s - 3 - e) ++ [s - e, s - e + 1] ++ List.range' (s - e + 2) (e - 2) ++ [s] =
        List.range' 3 (s - 2) := by
      have h1 : s - 2 = (s - 3 - e) + (2 + ((e - 2) + 1)) := by omega
      rw [h1, range'_add, range'_add, range'_add, show 3 + (s - 3 - e) = s - e by omega,
        show s - e + 2 + (e - 2) = s by omega]
      simp only [List.range'_succ, List.range'_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [hm1, hm2, ← hr_join]
    have hp2 : p 2 = s - e := by
      rw [hpe 2 (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
    have hp1 : p 1 = s - e + 1 := by
      rw [hpe 1 (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl, ite_eq_right he_eq]
    have hps : p s = s := by
      rw [hpe s (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have hpe1 : p (e + 1) = 2 := by
      rw [hpe (e + 1) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
    have hpe2 : p (e + 2) = 1 := by
      rw [hpe (e + 2) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have hp0 : p 0 = 0 := by rw [hpe 0 (by omega), ite_eq_left rfl]
    rw [hp2, hp1, hps, hpe1, hpe2, hp0]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

end Superperm.Asymptotic.ModelChainMacro
