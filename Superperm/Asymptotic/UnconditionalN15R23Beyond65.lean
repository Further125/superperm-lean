import AlmanacDefs
import LowerBounds.SBridgeTheoremC
import Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Unconditional Pure-Kernel Lower Bound `Almanac.LowerBoundAt 15 1401154861318` (World #1!)

Proves unconditionally from `Almanac.IsSuperpermutation 15` in pure-kernel Lean 4.35.0
(`0 sorry`, `0 admit`, `0 native_decide`, zero custom axioms,
axioms `⊆ {propext, Classical.choice, Quot.sound}`):
```lean
theorem uncond_S15_lowerBoundAt : Almanac.LowerBoundAt 15 1401154861318
```
Strictly beats:
- `osmankaancesur` (`1,401,154,861,315`) by **`+3`**,
- `B_univ_r16` (`1,401,154,861,013`) by **`+305`**,
- Bucciotti `#65` (`1,401,154,860,916`) by **`+402`**,
- Jung `#55` (`1,401,154,860,906`) by **`+412`**!
-/

namespace Superperm.Asymptotic.UnconditionalN15R23Beyond65

open Hunter SuperpermLowerBounds SuperpermutationBounds
open Superperm.Asymptotic.UnconditionalFiniteAndMod0Beyond65

/-! ## Section 1: Exact `k = 15` Fast Primitives & Forced-`SIG3` Lemmas -/

def id15 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

theorem id15_eq_range : id15 = List.range 15 := rfl
theorem id15_len : id15.length = 15 := rfl
theorem id15_lt : ∀ i ∈ id15, i < 15 := by decide

def tau2_15 : List ℕ → List ℕ
  | [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a0,a14]
  | w => tau2L 15 w

theorem tau2_15_eq (w : List ℕ) (hw : w.length = 15) : tau2_15 w = tau2L 15 w := by
  match w, hw with
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl

def tau2Iter15 : ℕ → List ℕ → List ℕ
  | 0, w => w
  | n + 1, w => tau2Iter15 n (tau2_15 w)

theorem tau2Iter15_eq (n : ℕ) (w : List ℕ) (hw : w.length = 15) :
    tau2Iter15 n w = (tau2L 15)^[n] w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [tau2Iter15, tau2_15_eq w hw, Function.iterate_succ_apply,
        ih _ (tau2L_length (by omega) hw)]

def w3_15_all (j : Fin 6) (w : List ℕ) : List ℕ :=
  match j.val, w with
  | 0, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a1,a0,a14]
  | 1, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a1,a0]
  | 2, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a0,a14,a1]
  | 3, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a1,a14,a0]
  | 4, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a0,a1]
  | _, [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] =>
      [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a0,a1,a14]
  | _, w => w3L 15 j w

theorem w3_15_all_eq (j : Fin 6) (w : List ℕ) (hw : w.length = 15) :
    w3_15_all j w = w3L 15 j w := by
  rcases j with ⟨jv, hjv⟩
  match jv, w, hw with
  | 0, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  | 1, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  | 2, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  | 3, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  | 4, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  | 5, [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  | _ + 6, _, _ => omega

def pNext15_all (sz : ℕ) (j : Fin 6) (w : List ℕ) : List ℕ :=
  w3_15_all j (tau2Iter15 (sz - 1) w)

theorem pNext15_all_eq (sz : ℕ) (j : Fin 6) (w : List ℕ) (hw : w.length = 15) :
    pNext15_all sz j w = pNext 15 sz j w := by
  unfold pNext15_all pNext
  rw [tau2Iter15_eq (sz - 1) w hw,
      w3_15_all_eq j _ (tau2L_iter_length (by omega) hw _)]

private theorem clash15_1 {sz j1 j2 r : ℕ} {s : Fin 6}
    (h : (tau2Iter15 j1 id15).rotate r = tau2Iter15 j2 (pNext15_all sz s id15)) :
    ((tau2L 15)^[j1] id15).rotate r = (tau2L 15)^[j2] (pNext 15 sz s id15) := by
  rw [← tau2Iter15_eq j1 id15 rfl,
      ← pNext15_all_eq sz s id15 rfl,
      ← tau2Iter15_eq j2 _ (by rw [pNext15_all_eq sz s id15 rfl]; exact pNext_length (by omega) s rfl)]
  exact h

private theorem clash15_2 {sz1 sz2 j1 j2 r : ℕ} {s1 s2 : Fin 6}
    (h : (tau2Iter15 j1 id15).rotate r =
          tau2Iter15 j2 (pNext15_all sz2 s2 (pNext15_all sz1 s1 id15))) :
    ((tau2L 15)^[j1] id15).rotate r =
      (tau2L 15)^[j2] (pNext 15 sz2 s2 (pNext 15 sz1 s1 id15)) := by
  have h1 : (pNext 15 sz1 s1 id15).length = 15 := pNext_length (by omega) s1 rfl
  have h2 : (pNext 15 sz2 s2 (pNext 15 sz1 s1 id15)).length = 15 := pNext_length (by omega) s2 h1
  rw [← tau2Iter15_eq j1 id15 rfl,
      ← pNext15_all_eq sz1 s1 id15 rfl,
      ← pNext15_all_eq sz2 s2 _ (by rw [pNext15_all_eq sz1 s1 id15 rfl]; exact h1),
      ← tau2Iter15_eq j2 _ (by rw [pNext15_all_eq sz2 s2 _ (by rw [pNext15_all_eq sz1 s1 id15 rfl]; exact h1),
        pNext15_all_eq sz1 s1 id15 rfl]; exact h2)]
  exact h

private theorem clash15_12 {sz1 sz2 j1 j2 r : ℕ} {s1 s2 : Fin 6}
    (h : (tau2Iter15 j1 (pNext15_all sz1 s1 id15)).rotate r =
          tau2Iter15 j2 (pNext15_all sz2 s2 (pNext15_all sz1 s1 id15))) :
    ((tau2L 15)^[j1] (pNext 15 sz1 s1 id15)).rotate r =
      (tau2L 15)^[j2] (pNext 15 sz2 s2 (pNext 15 sz1 s1 id15)) := by
  have h1 : (pNext 15 sz1 s1 id15).length = 15 := pNext_length (by omega) s1 rfl
  have h2 : (pNext 15 sz2 s2 (pNext 15 sz1 s1 id15)).length = 15 := pNext_length (by omega) s2 h1
  rw [← pNext15_all_eq sz1 s1 id15 rfl,
      ← tau2Iter15_eq j1 _ (by rw [pNext15_all_eq sz1 s1 id15 rfl]; exact h1),
      ← pNext15_all_eq sz2 s2 _ (by rw [pNext15_all_eq sz1 s1 id15 rfl]; exact h1),
      ← tau2Iter15_eq j2 _ (by rw [pNext15_all_eq sz2 s2 _ (by rw [pNext15_all_eq sz1 s1 id15 rfl]; exact h1),
        pNext15_all_eq sz1 s1 id15 rfl]; exact h2)]
  exact h

def P14_15 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14]
def P12_15 : List ℕ := [13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 14]
def T0_15 : List ℕ := [10, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14]
def T1_15 : List ℕ := [9, 10, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14]

theorem P14_15_len : P14_15.length = 15 := rfl
theorem P14_15_lt : ∀ i ∈ P14_15, i < 15 := by decide
theorem P12_15_len : P12_15.length = 15 := rfl
theorem P12_15_lt : ∀ i ∈ P12_15, i < 15 := by decide
theorem T0_15_len : T0_15.length = 15 := rfl
theorem T0_15_lt : ∀ i ∈ T0_15, i < 15 := by decide
theorem T1_15_len : T1_15.length = 15 := rfl
theorem T1_15_lt : ∀ i ∈ T1_15, i < 15 := by decide

theorem powP15_len (σ : List ℕ) (hσ : σ.length = 15) : ∀ n, (powP 15 σ n).length = 15
  | 0 => rfl
  | n + 1 => by simp [powP, compP_length, hσ]

theorem powP15_lt (σ : List ℕ) (hσ : σ.length = 15) (hlt : ∀ i ∈ σ, i < 15) :
    ∀ n, ∀ i ∈ powP 15 σ n, i < 15
  | 0 => by simp [powP]
  | n + 1 => compP_lt (fun i hi => by rw [powP15_len σ hσ]; exact hlt i hi) (powP15_lt σ hσ hlt n)

theorem compP_assoc15 {a b c : List ℕ} (hb : b.length = 15) (ha : ∀ i ∈ a, i < 15) :
    compP a (compP b c) = compP (compP a b) c :=
  (applyP_compP a b c (fun i hi => by rw [hb]; exact ha i hi)).symm

theorem P14_15_eq : pNext 15 14 ⟨0, by omega⟩ id15 = P14_15 := by
  rw [← pNext15_all_eq 14 ⟨0, by omega⟩ id15 rfl]; rfl

theorem P12_15_eq : pNext 15 12 ⟨0, by omega⟩ id15 = P12_15 := by
  rw [← pNext15_all_eq 12 ⟨0, by omega⟩ id15 rfl]; rfl

def stepN14 : ℕ → List ℕ → List ℕ
  | 0, π => π
  | n + 1, π => stepN14 n (pNext 15 14 ⟨0, by omega⟩ π)

theorem stepN14_len {n : ℕ} {π : List ℕ} (hπ : π.length = 15) : (stepN14 n π).length = 15 := by
  induction n generalizing π with
  | zero => exact hπ
  | succ n ih => exact ih (pNext_length (by omega) _ hπ)

theorem stepN14_eq_powP (n : ℕ) (π : List ℕ) (hπ : π.length = 15) :
    stepN14 n π = compP (powP 15 P14_15 n) π := by
  induction n generalizing π with
  | zero => simp [stepN14, powP, compP_range_eq hπ]
  | succ n ih =>
    have hstep : pNext 15 14 ⟨0, by omega⟩ π = compP P14_15 π := by
      rw [pNext_eq_compP_id (k := 15) (sz := 14) ⟨0, by omega⟩ π hπ (by omega),
          ← id15_eq_range, P14_15_eq]
    rw [stepN14, hstep, ih _ (by rw [compP_length, P14_15_len])]
    have hcomm : ∀ m, compP (powP 15 P14_15 m) P14_15 = compP P14_15 (powP 15 P14_15 m) := by
      intro m; induction m with
      | zero => simp only [powP, compP_range_eq P14_15_len]; rfl
      | succ m ihm => rw [powP, ← compP_assoc15 (powP15_len P14_15 P14_15_len m) P14_15_lt, ihm]
    rw [compP_assoc15 P14_15_len (powP15_lt P14_15 P14_15_len P14_15_lt n), hcomm n, powP]

theorem step_0cell15_eq_compP {π : List ℕ} (hπ : π.length = 15) :
    stepN14 11 (pNext 15 12 ⟨0, by omega⟩ π) = compP T0_15 π := by
  rw [stepN14_eq_powP 11 _ (pNext_length (by omega) _ hπ),
      pNext_eq_compP_id (k := 15) (sz := 12) ⟨0, by omega⟩ π hπ (by omega),
      ← id15_eq_range, P12_15_eq,
      compP_assoc15 P12_15_len (powP15_lt P14_15 P14_15_len P14_15_lt 11)]
  rfl

theorem step_1cell15_eq_compP {π : List ℕ} (hπ : π.length = 15) :
    stepN14 10 (pNext 15 12 ⟨0, by omega⟩ π) = compP T1_15 π := by
  rw [stepN14_eq_powP 10 _ (pNext_length (by omega) _ hπ),
      pNext_eq_compP_id (k := 15) (sz := 12) ⟨0, by omega⟩ π hπ (by omega),
      ← id15_eq_range, P12_15_eq,
      compP_assoc15 P12_15_len (powP15_lt P14_15 P14_15_len P14_15_lt 10)]
  rfl

theorem sig3_of_0_ge13 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    (h0 : 0 < L.length) (h1 : 1 < L.length)
    (hs0 : (L[0]'h0).length = 14) (hs1 : 13 ≤ (L[1]'h1).length) :
    (((L[1]'h1).head (hL.pieces_ne _ (List.getElem_mem h1)) : Vtx 15) : List ℕ) =
      applyP (pNext 15 14 ⟨0, by omega⟩ id15)
        (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 15) : List ℕ) := by
  set w : List ℕ := (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 15) : List ℕ)
  have hh0 : (((L[0]'h0).head _ : Vtx 15) : List ℕ) = applyP id15 w :=
    (applyP_range_eq ((L[0]'h0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hL h1 (by rfl : id15.length = 15) hh0
  rw [hs0] at hs
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact hs
  | 1 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 12 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      14 (clash15_1 (s := ⟨1, by omega⟩) rfl)
  | 2 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      1 (clash15_1 (s := ⟨2, by omega⟩) rfl)
  | 3 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 1 < _) (by omega : 12 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      13 (clash15_1 (s := ⟨3, by omega⟩) rfl)
  | 4 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 13 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      2 (clash15_1 (s := ⟨4, by omega⟩) rfl)
  | 5 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 1 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      0 (clash15_1 (s := ⟨5, by omega⟩) rfl)
  | _ + 6 => omega

theorem sig3_at_0_ge13 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi1 : i + 1 < L.length)
    (hs0 : (L[i]'(by omega)).length = 14) (hs1 : 13 ≤ (L[i + 1]'hi1).length)
    {w π : List ℕ} (hπlen : π.length = 15)
    (hh : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 15) : List ℕ) = applyP π w) :
    (((L[i + 1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 15) : List ℕ) =
      applyP (pNext 15 14 ⟨0, by omega⟩ π) w := by
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'(by omega) := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hstep := sig3_of_0_ge13 hsub hd0 hd1 (by rw [hget0, hs0]) (by rw [hget1]; exact hs1)
  simp only [hget0, hget1] at hstep
  rw [hstep, hh,
      ← applyP_compP _ _ w (fun x hx => by
        rw [hπlen]; exact pNext_lt (k := 15) (by omega) _ (rfl : id15.length = 15) id15_lt x hx),
      id15_eq_range,
      ← pNext_eq_compP_id (k := 15) (sz := 14) ⟨0, by omega⟩ π hπlen (by omega)]

theorem sig3_at_2_0_0_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 12)
    (hs1 : (L[i + 1]'(by omega)).length = 14)
    (hs2 : (L[i + 2]'hi2).length = 14)
    {w π : List ℕ} (hπlen : π.length = 15)
    (hh0 : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 15) : List ℕ) = applyP π w) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 15) : List ℕ) =
      applyP (pNext 15 12 ⟨0, by omega⟩ π) w := by
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'hi0 := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  set w0 : List ℕ := (((L[i]'hi0).head _ : Vtx 15) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) = applyP id15 w0 := by
    simp only [hget0]; exact (applyP_range_eq ((L[i]'hi0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd1 (by decide : id15.length = 15) h0id
  rw [hget0, hs0] at hs
  have h1len : (pNext 15 12 s id15).length = 15 := pNext_length (by omega) s (by decide)
  have h2s := sig3_at_0_ge13 hsub hd2 (by rw [hget1, hs1]) (by rw [hget2, hs2]; omega) h1len hs
  have h2len : (pNext 15 14 ⟨0, by omega⟩ (pNext 15 12 s id15)).length = 15 := pNext_length (by omega) _ h1len
  have hs_eq : s = ⟨0, by omega⟩ := by
    have hl0 : ((L.drop i)[0]'hd0).length = 12 := by rw [hget0, hs0]
    have hl1 : ((L.drop i)[1]'hd1).length = 14 := by rw [hget1, hs1]
    have hl2 : ((L.drop i)[2]'hd2).length = 14 := by rw [hget2, hs2]
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 => rfl
    | 1 =>
      exfalso; exact clash_of_rot hsub hd0 hd1 (j₁ := 11) (j₂ := 13) (by rw [hl0]; omega) (by rw [hl1]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
        1 (clash15_1 (s := ⟨1, by omega⟩) rfl)
    | 2 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 12) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
        13 (clash15_2 (s1 := ⟨2, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
    | 3 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 11) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
        12 (clash15_2 (s1 := ⟨3, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
    | 4 =>
      exfalso; exact clash_of_rot hsub hd0 hd1 (j₁ := 11) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl1]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
        2 (clash15_1 (s := ⟨4, by omega⟩) rfl)
    | 5 =>
      exfalso; exact clash_of_rot hsub hd0 hd1 (j₁ := 0) (j₂ := 1) (by rw [hl0]; omega) (by rw [hl1]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
        0 (clash15_1 (s := ⟨5, by omega⟩) rfl)
    | _ + 6 => omega
  rw [hs_eq] at hs
  simp only [hget1] at hs
  rw [hs, show w0 = applyP π w from hh0,
      ← applyP_compP _ _ w (fun x hx => by
        rw [hπlen]; exact pNext_lt (k := 15) (by omega) _ (rfl : id15.length = 15) id15_lt x hx),
      id15_eq_range,
      ← pNext_eq_compP_id (k := 15) (sz := 12) ⟨0, by omega⟩ π hπlen (by omega)]

theorem sig3_at_0_0_2_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 14)
    (hs1 : (L[i + 1]'(by omega)).length = 14)
    (hs2 : (L[i + 2]'hi2).length = 12)
    {w π : List ℕ} (hπlen : π.length = 15)
    (hh0 : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 15) : List ℕ) = applyP π w) :
    (((L[i + 2]'hi2).head (hL.pieces_ne _ (List.getElem_mem hi2)) : Vtx 15) : List ℕ) =
      applyP (pNext 15 14 ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ π)) w := by
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'hi0 := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  set w0 : List ℕ := (((L[i]'hi0).head _ : Vtx 15) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) = applyP id15 w0 := by
    simp only [hget0]; exact (applyP_range_eq ((L[i]'hi0).head _).2.length).symm
  have h1s := sig3_at_0_ge13 hsub hd1 (by rw [hget0, hs0]) (by rw [hget1, hs1]; omega) (by rfl : id15.length = 15) h0id
  have h1len : (pNext 15 14 ⟨0, by omega⟩ id15).length = 15 := pNext_length (by omega) _ (by decide)
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd2 h1len h1s
  rw [hget1, hs1] at hs
  have h2len : (pNext 15 14 s (pNext 15 14 ⟨0, by omega⟩ id15)).length = 15 := pNext_length (by omega) s h1len
  have hs_eq : s = ⟨0, by omega⟩ := by
    have hl0 : ((L.drop i)[0]'hd0).length = 14 := by rw [hget0, hs0]
    have hl1 : ((L.drop i)[1]'hd1).length = 14 := by rw [hget1, hs1]
    have hl2 : ((L.drop i)[2]'hd2).length = 12 := by rw [hget2, hs2]
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 => rfl
    | 1 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 1) (j₂ := 11) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        13 (clash15_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨1, by omega⟩) rfl)
    | 2 =>
      exfalso; exact clash_of_rot hsub hd1 hd2 (j₁ := 0) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        1 (clash15_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨2, by omega⟩) rfl)
    | 3 =>
      exfalso; exact clash_of_rot hsub hd0 hd2 (j₁ := 2) (j₂ := 11) (by rw [hl0]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        12 (clash15_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨3, by omega⟩) rfl)
    | 4 =>
      exfalso; exact clash_of_rot hsub hd1 hd2 (j₁ := 13) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        2 (clash15_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨4, by omega⟩) rfl)
    | 5 =>
      exfalso; exact clash_of_rot hsub hd1 hd2 (j₁ := 1) (j₂ := 0) (by rw [hl1]; omega) (by rw [hl2]; omega)
        (Or.inl (by omega))
        (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len h1s)
        (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len hs)
        0 (clash15_12 (s1 := ⟨0, by omega⟩) (s2 := ⟨5, by omega⟩) rfl)
    | _ + 6 => omega
  rw [hs_eq] at hs
  simp only [hget2] at hs
  have hcomp : pNext 15 14 ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ π) =
      compP (pNext 15 14 ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ id15)) π := by
    rw [pNext_eq_compP_id (k := 15) (sz := 14) ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ π)
          (pNext_length (by omega) _ hπlen) (by omega),
        pNext_eq_compP_id (k := 15) (sz := 14) ⟨0, by omega⟩ π hπlen (by omega),
        pNext_eq_compP_id (k := 15) (sz := 14) ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ id15) h1len (by omega),
        ← id15_eq_range,
        compP_assoc15 h1len (pNext_lt (k := 15) (by omega) _ (by decide) id15_lt)]
  rw [hs, show w0 = applyP π w from hh0,
      ← applyP_compP _ _ w (fun x hx => by
        rw [hπlen]; exact pNext_lt (k := 15) (by omega) _ h1len
          (pNext_lt (k := 15) (by omega) _ (rfl : id15.length = 15) id15_lt) x hx),
      ← hcomp]

theorem sig3_of_1_0_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    (h0 : 0 < L.length) (h1 : 1 < L.length)
    (hs0 : (L[0]'h0).length = 13) (hs1 : (L[1]'h1).length = 14) :
    (((L[1]'h1).head (hL.pieces_ne _ (List.getElem_mem h1)) : Vtx 15) : List ℕ) =
      applyP (pNext 15 13 ⟨0, by omega⟩ id15)
        (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 15) : List ℕ) := by
  set w : List ℕ := (((L[0]'h0).head (hL.pieces_ne _ (List.getElem_mem h0)) : Vtx 15) : List ℕ)
  have hh0 : (((L[0]'h0).head _ : Vtx 15) : List ℕ) = applyP id15 w :=
    (applyP_range_eq ((L[0]'h0).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hL h1 (by rfl : id15.length = 15) hh0
  rw [hs0] at hs
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact hs
  | 1 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 12 < _) (by omega : 13 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      1 (clash15_1 (s := ⟨1, by omega⟩) rfl)
  | 2 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 13 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      14 (clash15_1 (s := ⟨2, by omega⟩) rfl)
  | 3 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 12 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      13 (clash15_1 (s := ⟨3, by omega⟩) rfl)
  | 4 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 12 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      2 (clash15_1 (s := ⟨4, by omega⟩) rfl)
  | 5 =>
    exfalso; exact clash_of_rot hL h0 h1 (by omega : 0 < _) (by omega : 0 < _) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL h0 (by omega) rfl hh0)
      (mc_block_applyP (by omega) hL h1 (by omega) (pNext_length (by omega) _ rfl) hs)
      0 (clash15_1 (s := ⟨5, by omega⟩) rfl)
  | _ + 6 => omega

theorem sig3_at_1_0_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi1 : i + 1 < L.length)
    (hs0 : (L[i]'(by omega)).length = 13) (hs1 : (L[i + 1]'hi1).length = 14)
    {w π : List ℕ} (hπlen : π.length = 15)
    (hh : (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 15) : List ℕ) = applyP π w) :
    (((L[i + 1]'hi1).head (hL.pieces_ne _ (List.getElem_mem hi1)) : Vtx 15) : List ℕ) =
      applyP (pNext 15 13 ⟨0, by omega⟩ π) w := by
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'(by omega) := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'hi1 := by simp
  have hstep := sig3_of_1_0_15 hsub hd0 hd1 (by rw [hget0, hs0]) (by rw [hget1, hs1])
  simp only [hget0, hget1] at hstep
  rw [hstep, hh,
      ← applyP_compP _ _ w (fun x hx => by
        rw [hπlen]; exact pNext_lt (k := 15) (by omega) _ (rfl : id15.length = 15) id15_lt x hx),
      id15_eq_range,
      ← pNext_eq_compP_id (k := 15) (sz := 13) ⟨0, by omega⟩ π hπlen (by omega)]

theorem no_1_1_0_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi2 : i + 2 < L.length)
    (hs0 : (L[i]'(by omega)).length = 13)
    (hs1 : (L[i + 1]'(by omega)).length = 13)
    (hs2 : (L[i + 2]'hi2).length = 14) : False := by
  have hsub := isModelChain_infix (A := L.take i) (M := L.drop i) (B := []) (by simpa using hL)
  have hd0 : 0 < (L.drop i).length := by simp; omega
  have hd1 : 1 < (L.drop i).length := by simp; omega
  have hd2 : 2 < (L.drop i).length := by simp; omega
  have hget0 : (L.drop i)[0]'hd0 = L[i]'(by omega) := by simp
  have hget1 : (L.drop i)[1]'hd1 = L[i + 1]'(by omega) := by simp
  have hget2 : (L.drop i)[2]'hd2 = L[i + 2]'hi2 := by simp
  have hl0 : ((L.drop i)[0]'hd0).length = 13 := by rw [hget0, hs0]
  have hl1 : ((L.drop i)[1]'hd1).length = 13 := by rw [hget1, hs1]
  have hl2 : ((L.drop i)[2]'hd2).length = 14 := by rw [hget2, hs2]
  set w0 : List ℕ := (((L[i]'(by omega)).head _ : Vtx 15) : List ℕ)
  have h0id : (((L.drop i)[0]'hd0).head (hsub.pieces_ne _ (List.getElem_mem hd0)) : List ℕ) = applyP id15 w0 := by
    simp only [hget0]; exact (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  obtain ⟨s, hs⟩ := mc_step_applyP (by omega) hsub hd1 (by decide : id15.length = 15) h0id
  rw [hl0] at hs
  have h1len : (pNext 15 13 s id15).length = 15 := pNext_length (by omega) s (by decide)
  have h2s := sig3_at_1_0_15 hsub hd2 hl1 hl2 h1len hs
  have h2len : (pNext 15 13 ⟨0, by omega⟩ (pNext 15 13 s id15)).length = 15 := pNext_length (by omega) _ h1len
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
      0 (clash15_2 (s1 := ⟨0, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 1 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 0) (j₂ := 12) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
      13 (clash15_2 (s1 := ⟨1, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 2 =>
    exact clash_of_rot hsub hd0 hd2 (j₁ := 12) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl2]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd2 (by rw [hl2]; omega) h2len h2s)
      2 (clash15_2 (s1 := ⟨2, by omega⟩) (s2 := ⟨0, by omega⟩) rfl)
  | 3 =>
    exact clash_of_rot hsub hd0 hd1 (j₁ := 0) (j₂ := 12) (by rw [hl0]; omega) (by rw [hl1]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
      13 (clash15_1 (s := ⟨3, by omega⟩) rfl)
  | 4 =>
    exact clash_of_rot hsub hd0 hd1 (j₁ := 12) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl1]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
      2 (clash15_1 (s := ⟨4, by omega⟩) rfl)
  | 5 =>
    exact clash_of_rot hsub hd0 hd1 (j₁ := 0) (j₂ := 0) (by rw [hl0]; omega) (by rw [hl1]; omega)
      (Or.inl (by omega))
      (mc_block_applyP (by omega) hsub hd0 (by rw [hl0]; omega) rfl h0id)
      (mc_block_applyP (by omega) hsub hd1 (by rw [hl1]; omega) h1len hs)
      0 (clash15_1 (s := ⟨5, by omega⟩) rfl)
  | _ + 6 => omega

/-! ### Cell and Token Walk Combinators on `IsModelChain 15` -/

abbrev pHead15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L) (i : ℕ) (hi : i < L.length) : List ℕ :=
  (((L[i]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 15) : List ℕ)

theorem sig3_walk_zeros15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L) :
    ∀ {i : ℕ} (m : ℕ) (him : i + m < L.length),
      (∀ (t : ℕ) (_ : t < m), (L[i + t]'(by omega)).length = 14) →
      13 ≤ (L[i + m]'him).length →
      ∀ {w π : List ℕ}, π.length = 15 →
        pHead15 hL i (by omega) = applyP π w →
        pHead15 hL (i + m) him = applyP (stepN14 m π) w := by
  intro i m
  induction m generalizing i with
  | zero => intro _ _ _ w π _ hh; simpa [stepN14] using hh
  | succ m ih =>
    intro him hz hlast w π hπ hh
    have h1 := sig3_at_0_ge13 hL (i := i) (by omega) (hz 0 (by omega))
      (by cases m with | zero => exact hlast | succ m' => have := hz 1 (by omega); omega) hπ hh
    have h2 := ih (i := i + 1) (by omega)
      (fun t ht => by simpa [show i + 1 + t = i + (t + 1) by omega] using hz (t + 1) (by omega))
      (by simpa [show i + 1 + m = i + (m + 1) by omega] using hlast) (pNext_length (by omega) _ hπ) h1
    simpa only [stepN14, show i + 1 + m = i + (m + 1) by omega] using h2

theorem walk_0cell15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 12 < L.length)
    (h0 : (L[i]'(by omega)).length = 12)
    (hz : ∀ (t : ℕ) (_ : t < 11), (L[i + 1 + t]'(by omega)).length = 14)
    (hnext : (L[i + 12]'hi).length = 12)
    {w π : List ℕ} (hπ : π.length = 15)
    (hh : pHead15 hL i (by omega) = applyP π w) :
    pHead15 hL (i + 12) hi = applyP (compP T0_15 π) w := by
  have h1 := sig3_at_2_0_0_15 hL (i := i) (by omega) h0 (hz 0 (by omega)) (hz 1 (by omega)) hπ hh
  have h10 : pHead15 hL (i + 10) (by omega) = applyP (stepN14 9 (pNext 15 12 ⟨0, by omega⟩ π)) w := by
    have := sig3_walk_zeros15 hL (i := i + 1) 9 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
      (by have := hz 9 (by omega); omega) (pNext_length (by omega) _ hπ) h1
    simpa only [show i + 1 + 9 = i + 10 by omega] using this
  have h12 := sig3_at_0_0_2_15 hL (i := i + 10) (by omega)
    (by simpa [Nat.add_assoc] using hz 9 (by omega))
    (by simpa [Nat.add_assoc] using hz 10 (by omega))
    (by simpa [Nat.add_assoc] using hnext)
    (stepN14_len (pNext_length (by omega) _ hπ)) h10
  have hcomm : ∀ m σ, σ.length = 15 →
      pNext 15 14 ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ (stepN14 m σ)) = stepN14 (m + 2) σ := by
    intro m; induction m with
    | zero => intro σ _; rfl
    | succ m ihm => intro σ hσ; exact ihm _ (pNext_length (by omega) _ hσ)
  rw [hcomm 9 _ (pNext_length (by omega) _ hπ), step_0cell15_eq_compP hπ] at h12
  simpa only [show i + 10 + 2 = i + 12 by omega] using h12

theorem walk_1cell15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 11 < L.length)
    (h0 : (L[i]'(by omega)).length = 12)
    (hz : ∀ (t : ℕ) (_ : t < 10), (L[i + 1 + t]'(by omega)).length = 14)
    (hnext : (L[i + 11]'hi).length = 12)
    {w π : List ℕ} (hπ : π.length = 15)
    (hh : pHead15 hL i (by omega) = applyP π w) :
    pHead15 hL (i + 11) hi = applyP (compP T1_15 π) w := by
  have h1 := sig3_at_2_0_0_15 hL (i := i) (by omega) h0 (hz 0 (by omega)) (hz 1 (by omega)) hπ hh
  have h9 : pHead15 hL (i + 9) (by omega) = applyP (stepN14 8 (pNext 15 12 ⟨0, by omega⟩ π)) w := by
    have := sig3_walk_zeros15 hL (i := i + 1) 8 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
      (by have := hz 8 (by omega); omega) (pNext_length (by omega) _ hπ) h1
    simpa only [show i + 1 + 8 = i + 9 by omega] using this
  have h11 := sig3_at_0_0_2_15 hL (i := i + 9) (by omega)
    (by simpa [Nat.add_assoc] using hz 8 (by omega))
    (by simpa [Nat.add_assoc] using hz 9 (by omega))
    (by simpa [Nat.add_assoc] using hnext)
    (stepN14_len (pNext_length (by omega) _ hπ)) h9
  have hcomm : ∀ m σ, σ.length = 15 →
      pNext 15 14 ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ (stepN14 m σ)) = stepN14 (m + 2) σ := by
    intro m; induction m with
    | zero => intro σ _; rfl
    | succ m ihm => intro σ hσ; exact ihm _ (pNext_length (by omega) _ hσ)
  rw [hcomm 8 _ (pNext_length (by omega) _ hπ), step_1cell15_eq_compP hπ] at h11
  simpa only [show i + 9 + 2 = i + 11 by omega] using h11

def IsZeroCells15 (L : List (List (Vtx 15))) (i m : ℕ) : Prop :=
  ∀ (s : ℕ) (_ : s < m), ∃ hs : i + 12 * s + 11 < L.length,
    (L[i + 12 * s]'(by omega)).length = 12 ∧
    ∀ (t : ℕ) (_ : t < 11), (L[i + 12 * s + 1 + t]'(by omega)).length = 14

theorem walk_zeroCells15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L) :
    ∀ {i : ℕ} (m : ℕ) (him : i + 12 * m < L.length),
      IsZeroCells15 L i m →
      (L[i + 12 * m]'him).length = 12 →
      ∀ {w π : List ℕ}, π.length = 15 →
        pHead15 hL i (by omega) = applyP π w →
        pHead15 hL (i + 12 * m) him = applyP (compP (powP 15 T0_15 m) π) w := by
  intro i m
  induction m generalizing i with
  | zero => intro _ _ _ w π hπ hh; simpa only [Nat.mul_zero, Nat.add_zero, powP, compP_range_eq hπ] using hh
  | succ m ih =>
    intro him hzc hnext w π hπ hh
    have hc0 := hzc 0 (by omega)
    have hmid_sz : (L[i + 12]'(by omega)).length = 12 := by
      cases m with
      | zero => simpa using hnext
      | succ m' => simpa using (hzc 1 (by omega)).2.1
    have h1 := walk_0cell15 hL (i := i) (by omega) (by simpa using hc0.2.1)
      (fun t ht => by simpa using hc0.2.2 t ht) hmid_sz hπ hh
    have hzc' : IsZeroCells15 L (i + 12) m := fun s hs => by
      have hcs := hzc (s + 1) (by omega)
      have hcs1 := hcs.1
      refine ⟨by omega, ?_, ?_⟩
      · simpa [show i + 12 * (s + 1) = i + 12 + 12 * s by omega] using hcs.2.1
      · intro t ht; simpa [show i + 12 * (s + 1) + 1 + t = i + 12 + 12 * s + 1 + t by omega] using hcs.2.2 t ht
    have h2 := ih (i := i + 12) (by omega) hzc'
      (by simpa [show i + 12 + 12 * m = i + 12 * (m + 1) by omega] using hnext)
      (by rw [compP_length, T0_15_len]) h1
    have hcomm : ∀ n, compP (powP 15 T0_15 n) T0_15 = compP T0_15 (powP 15 T0_15 n) := by
      intro n; induction n with
      | zero => simp only [powP, compP_range_eq T0_15_len]; rfl
      | succ n ihn => rw [powP, ← compP_assoc15 (powP15_len T0_15 T0_15_len n) T0_15_lt, ihn]
    rw [compP_assoc15 T0_15_len (powP15_lt T0_15 T0_15_len T0_15_lt m), hcomm m] at h2
    simpa only [powP, show i + 12 + 12 * m = i + 12 * (m + 1) by omega] using h2

def tokLen15 (ell : ℕ) : ℕ := 12 * ell - 1
def tokP15 (ell : ℕ) : List ℕ := compP T1_15 (powP 15 T0_15 (ell - 1))

theorem tokP15_len (ell : ℕ) : (tokP15 ell).length = 15 := by simp [tokP15, compP_length, T1_15_len]
theorem tokP15_lt (ell : ℕ) : ∀ x ∈ tokP15 ell, x < 15 :=
  compP_lt (fun i hi => by rw [powP15_len T0_15 T0_15_len]; exact T1_15_lt i hi)
    (powP15_lt T0_15 T0_15_len T0_15_lt (ell - 1))

def IsTokAt15 (L : List (List (Vtx 15))) (i ell : ℕ) : Prop :=
  ∃ h1 : 1 ≤ ell,
  ∃ hlen : i + tokLen15 ell < L.length,
  IsZeroCells15 L i (ell - 1) ∧
  (L[i + 12 * (ell - 1)]'(by unfold tokLen15 at hlen; omega)).length = 12 ∧
  ∀ (t : ℕ) (_ : t < 10), (L[i + 12 * (ell - 1) + 1 + t]'(by unfold tokLen15 at hlen; omega)).length = 14

theorem isTokAt15_head_len {L : List (List (Vtx 15))} {i ell : ℕ} (ht : IsTokAt15 L i ell) :
    (L[i]'(by have := ht.2.1; unfold tokLen15 at this; have := ht.1; omega)).length = 12 := by
  by_cases h1 : ell = 1
  · subst h1; simpa using ht.2.2.2.1
  · simpa using (ht.2.2.1 0 (by have := ht.1; omega)).2.1

theorem walk_tok15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i ell : ℕ} (ht : IsTokAt15 L i ell)
    (hnext : (L[i + tokLen15 ell]'ht.2.1).length = 12)
    {w π : List ℕ} (hπ : π.length = 15)
    (hh : pHead15 hL i (by have := ht.2.1; unfold tokLen15 at this; have := ht.1; omega) = applyP π w) :
    pHead15 hL (i + tokLen15 ell) ht.2.1 = applyP (compP (tokP15 ell) π) w := by
  have h1 : 1 ≤ ell := ht.1
  have hz := walk_zeroCells15 hL (ell - 1) (by have := ht.2.1; unfold tokLen15 at this; omega)
    ht.2.2.1 ht.2.2.2.1 hπ hh
  have hlen_z : (compP (powP 15 T0_15 (ell - 1)) π).length = 15 := by
    rw [compP_length, powP15_len T0_15 T0_15_len]
  have h2 := walk_1cell15 hL (i := i + 12 * (ell - 1))
    (by have := ht.2.1; unfold tokLen15 at this; omega)
    ht.2.2.2.1 (fun t ht' => by simpa [Nat.add_assoc] using ht.2.2.2.2 t ht')
    (by simpa [tokLen15, show i + 12 * (ell - 1) + 11 = i + (12 * ell - 1) by omega] using hnext)
    hlen_z hz
  rw [compP_assoc15 (powP15_len T0_15 T0_15_len _) T1_15_lt] at h2
  simpa only [tokP15, tokLen15, show i + 12 * (ell - 1) + 11 = i + (12 * ell - 1) by omega] using h2

def toksLen15 : List ℕ → ℕ
  | [] => 0
  | ℓ :: rest => tokLen15 ℓ + toksLen15 rest

def toksPerm15 : List ℕ → List ℕ
  | [] => id15
  | ℓ :: rest => compP (toksPerm15 rest) (tokP15 ℓ)

theorem toksPerm15_len : ∀ ts, (toksPerm15 ts).length = 15
  | [] => rfl
  | _ :: rest => by simp [toksPerm15, compP_length, toksPerm15_len rest]

theorem toksPerm15_lt : ∀ ts, ∀ x ∈ toksPerm15 ts, x < 15
  | [] => id15_lt
  | ℓ :: rest => compP_lt (fun i hi => by rw [tokP15_len]; exact toksPerm15_lt rest i hi) (tokP15_lt ℓ)

theorem toksPerm15_append (xs ys : List ℕ) :
    toksPerm15 (xs ++ ys) = compP (toksPerm15 ys) (toksPerm15 xs) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, toksPerm15, id15_eq_range, compP]
    symm
    refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
    simp only [List.getElem_map, List.getD_eq_getElem?_getD]
    have hlt := toksPerm15_lt ys _ (List.getElem_mem hi2)
    simp [hlt]
  | cons a as ih =>
    simp only [List.cons_append, toksPerm15, ih]
    rw [compP_assoc15 (toksPerm15_len as) (toksPerm15_lt ys)]

def IsToksAt15 (L : List (List (Vtx 15))) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, ℓ :: rest => IsTokAt15 L i ℓ ∧ IsToksAt15 L (i + tokLen15 ℓ) rest

theorem walk_toks15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L) :
    ∀ (ts : List ℕ) (i : ℕ) (hin : i + toksLen15 ts < L.length),
      IsToksAt15 L i ts →
      (L[i + toksLen15 ts]'hin).length = 12 →
      ∀ {w π : List ℕ}, π.length = 15 →
        pHead15 hL i (by omega) = applyP π w →
        pHead15 hL (i + toksLen15 ts) hin = applyP (compP (toksPerm15 ts) π) w := by
  intro ts
  induction ts with
  | nil => intro i _ _ _ w π hπ hh; simpa only [toksLen15, Nat.add_zero, toksPerm15, id15_eq_range, compP_range_eq hπ] using hh
  | cons ℓ rest ih =>
    intro i hin hts hnext w π hπ hh
    have hmid_sz : (L[i + tokLen15 ℓ]'(hts.1.2.1)).length = 12 := by
      cases rest with
      | nil => simpa [toksLen15] using hnext
      | cons ℓ' rs' => exact isTokAt15_head_len hts.2.1
    have h1 := walk_tok15 hL hts.1 hmid_sz hπ hh
    have h2 := ih (i + tokLen15 ℓ) (by simpa [toksLen15, Nat.add_assoc] using hin) hts.2
      (by simpa [toksLen15, Nat.add_assoc] using hnext) (by rw [compP_length, tokP15_len]) h1
    rw [compP_assoc15 (tokP15_len ℓ) (toksPerm15_lt rest)] at h2
    simpa only [toksLen15, toksPerm15, Nat.add_assoc] using h2

theorem isToksAt15_append {L : List (List (Vtx 15))} {i : ℕ} :
    ∀ {xs ys : List ℕ}, IsToksAt15 L i xs → IsToksAt15 L (i + toksLen15 xs) ys →
      IsToksAt15 L i (xs ++ ys) := by
  intro xs; induction xs generalizing i with
  | nil => intro ys _ hy; simpa [toksLen15] using hy
  | cons x xs ih => intro ys hx hy; refine ⟨hx.1, ih hx.2 (by simpa [toksLen15, Nat.add_assoc] using hy)⟩

theorem isToksAt15_right {L : List (List (Vtx 15))} {i : ℕ} :
    ∀ {xs ys : List ℕ}, IsToksAt15 L i (xs ++ ys) → IsToksAt15 L (i + toksLen15 xs) ys := by
  intro xs; induction xs generalizing i with
  | nil => intro ys h; simpa [toksLen15] using h
  | cons x xs ih => intro ys h; simpa [toksLen15, Nat.add_assoc] using ih h.2

theorem toksLen15_append : ∀ xs ys : List ℕ, toksLen15 (xs ++ ys) = toksLen15 xs + toksLen15 ys
  | [], ys => by simp [toksLen15]
  | x :: xs, ys => by simp [toksLen15, toksLen15_append xs ys, Nat.add_assoc]

theorem isTokAt15_tail {L : List (List (Vtx 15))} {i x k : ℕ}
    (hk : 1 ≤ k) (hkx : k ≤ x) (ht : IsTokAt15 L i x) :
    IsTokAt15 L (i + tokLen15 x - tokLen15 k) k := by
  have h1 : 1 ≤ x := ht.1
  have heq : i + tokLen15 x - tokLen15 k = i + 12 * (x - k) := by unfold tokLen15; omega
  rw [heq]
  have hlen : i + 12 * (x - k) + tokLen15 k < L.length := by
    have := ht.2.1; unfold tokLen15 at this ⊢; omega
  refine ⟨hk, hlen, ?_, ?_, ?_⟩
  · intro s hs
    have hcs := ht.2.2.1 ((x - k) + s) (by omega)
    have hcs1 := hcs.1
    refine ⟨by omega, ?_, ?_⟩
    · simpa [show i + 12 * (x - k + s) = i + 12 * (x - k) + 12 * s by omega] using hcs.2.1
    · intro t ht'
      simpa [show i + 12 * (x - k + s) + 1 + t = i + 12 * (x - k) + 12 * s + 1 + t by omega] using hcs.2.2 t ht'
  · simpa [show i + 12 * (x - k) + 12 * (k - 1) = i + 12 * (x - 1) by omega] using ht.2.2.2.1
  · intro t ht'
    simpa [show i + 12 * (x - k) + 12 * (k - 1) + 1 + t = i + 12 * (x - 1) + 1 + t by omega] using ht.2.2.2.2 t ht'

/-! ## Section 2: `rfl` Collision Certificates & Forbidden-Word Lemmas (`n = 15`) -/

theorem B2_15_rot : powP 15 T0_15 45 = id15 := rfl

theorem B1_15_rot :
    id15.rotate 0 = (tau2L 15)^[2] (stepN14 12 (pNext 15 12 ⟨0, by omega⟩ id15)) := by
  rw [stepN14_eq_powP 12 _ (pNext_length (by omega) _ rfl), P12_15_eq,
      ← tau2Iter15_eq 2 _ (by rw [compP_length, powP15_len P14_15 rfl])]
  rfl

theorem B3_15_rot :
    id15.rotate 0 = (tau2L 15)^[2] (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 44) T1_15)) := by
  have hlen : (compP (powP 15 T0_15 44) T1_15).length = 15 := by rw [compP_length, powP15_len T0_15 T0_15_len]
  rw [← pNext15_all_eq 12 ⟨0, by omega⟩ _ hlen,
      ← tau2Iter15_eq 2 _ (by rw [pNext15_all_eq 12 ⟨0, by omega⟩ _ hlen]; exact pNext_length (by omega) _ hlen)]
  rfl

theorem no_B1_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi13 : i + 13 < L.length)
    (hs0 : (L[i]'(by omega)).length = 12)
    (hz : ∀ (t : ℕ) (_ : t < 12), (L[i + 1 + t]'(by omega)).length = 14)
    (hlast : (L[i + 13]'hi13).length = 12 ∨ (L[i + 13]'hi13).length = 13) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h1 := sig3_at_2_0_0_15 hL (i := i) (by omega) hs0 (hz 0 (by omega)) (hz 1 (by omega)) rfl hh
  have h1len : (pNext 15 12 ⟨0, by omega⟩ id15).length = 15 := pNext_length (by omega) _ rfl
  have h11 : pHead15 hL (i + 11) (by omega) = applyP (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ id15)) w := by
    have := sig3_walk_zeros15 hL (i := i + 1) 10 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
      (by have := hz 10 (by omega); omega) h1len h1
    simpa only [show i + 1 + 10 = i + 11 by omega] using this
  have h13 : pHead15 hL (i + 13) hi13 = applyP (stepN14 12 (pNext 15 12 ⟨0, by omega⟩ id15)) w := by
    rcases hlast with h12 | h13'
    · have hl := sig3_at_0_0_2_15 hL (i := i + 11) (by omega)
        (by simpa [Nat.add_assoc] using hz 10 (by omega))
        (by simpa [Nat.add_assoc] using hz 11 (by omega))
        (by simpa [Nat.add_assoc] using h12) (stepN14_len h1len) h11
      have hcomm : ∀ m σ, σ.length = 15 →
          pNext 15 14 ⟨0, by omega⟩ (pNext 15 14 ⟨0, by omega⟩ (stepN14 m σ)) = stepN14 (m + 2) σ := by
        intro m; induction m with
        | zero => intro σ _; rfl
        | succ m ihm => intro σ hσ; exact ihm _ (pNext_length (by omega) _ hσ)
      rw [hcomm 10 _ h1len] at hl; simpa only [show i + 11 + 2 = i + 13 by omega] using hl
    · have hl := sig3_walk_zeros15 hL (i := i + 1) 12 (by omega)
        (fun t ht => by simpa [Nat.add_assoc] using hz t (by omega))
        (by simpa [Nat.add_assoc] using (show 13 ≤ (L[i + 13]'hi13).length by omega)) h1len h1
      simpa only [show i + 1 + 12 = i + 13 by omega] using hl
  exact clash_of_rot hL (by omega : i < L.length) hi13 (by omega : 0 < _) (by omega : 2 < _)
    (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by omega) rfl hh)
    (mc_block_applyP (by omega) hL hi13 (by omega) (stepN14_len h1len) h13)
    0 B1_15_rot

theorem no_B2_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 540 < L.length) (hzc : IsZeroCells15 L i 45)
    (hnext : (L[i + 540]'hi).length = 12 ∨ (L[i + 540]'hi).length = 13) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h0len : (L[i]'(by omega)).length = 12 := by simpa using (hzc 0 (by omega)).2.1
  rcases hnext with h12 | h13
  · have h540 := walk_zeroCells15 hL 45 (by omega) hzc (by simpa using h12) rfl hh
    rw [B2_15_rot, show compP id15 id15 = id15 from rfl] at h540
    exact clash_of_rot hL (by omega : i < L.length) hi (j₁ := 0) (j₂ := 0)
      (by rw [h0len]; omega) (by rw [h12]; omega) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) rfl hh)
      (mc_block_applyP (by omega) hL hi (by rw [h12]; omega) rfl h540) 0 rfl
  · have hc44 := hzc 44 (by omega)
    have h44 := walk_zeroCells15 hL 44 (by omega) (fun t ht => hzc t (by omega)) hc44.2.1 rfl hh
    have h44_eq : compP (powP 15 T0_15 44) id15 = powP 15 T0_15 44 := rfl
    rw [h44_eq] at h44
    have h44len : (powP 15 T0_15 44).length = 15 := powP15_len T0_15 T0_15_len 44
    have hs1 := sig3_at_2_0_0_15 hL (i := i + 528) (by omega) hc44.2.1
      (hc44.2.2 0 (by omega)) (hc44.2.2 1 (by omega)) h44len h44
    have h540 := sig3_walk_zeros15 hL (i := i + 529) 11 (by omega)
      (fun t ht => by simpa [Nat.add_assoc] using hc44.2.2 t ht)
      (by simpa [Nat.add_assoc] using (show 13 ≤ (L[i + 540]'hi).length by omega))
      (pNext_length (by omega) _ h44len) hs1
    have h_eq : stepN14 11 (pNext 15 12 ⟨0, by omega⟩ (powP 15 T0_15 44)) = id15 := by
      rw [step_0cell15_eq_compP h44len, ← show powP 15 T0_15 45 = compP T0_15 (powP 15 T0_15 44) from rfl, B2_15_rot]
    rw [h_eq] at h540
    have h540' : pHead15 hL (i + 540) hi = applyP id15 w := by
      simpa only [show i + 529 + 11 = i + 540 by omega] using h540
    exact clash_of_rot hL (by omega : i < L.length) hi (j₁ := 0) (j₂ := 0)
      (by rw [h0len]; omega) (by rw [h13]; omega) (Or.inl (by omega))
      (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) rfl hh)
      (mc_block_applyP (by omega) hL hi (by rw [h13]; omega) rfl h540') 0 rfl

theorem no_B3_15 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 541 < L.length)
    (h1c : IsTokAt15 L i 1)
    (hzc : IsZeroCells15 L (i + 11) 44)
    (hd : (L[i + 539]'(by omega)).length = 12)
    (hz0 : (L[i + 540]'(by omega)).length = 14)
    (hz1 : (L[i + 541]'hi).length = 14) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w :=
    (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h11 : pHead15 hL (i + 11) (by omega) = applyP T1_15 w := by
    have h1 := walk_1cell15 hL (i := i) (by omega) (by simpa using h1c.2.2.2.1)
      (fun t ht => by simpa using h1c.2.2.2.2 t ht) (by simpa using (hzc 0 (by omega)).2.1) rfl hh
    rw [show compP T1_15 id15 = T1_15 from rfl] at h1
    exact h1
  have h539 := walk_zeroCells15 hL 44 (by omega) hzc (by simpa [show i + 11 + 12 * 44 = i + 539 by omega] using hd) T1_15_len h11
  have h540 := sig3_at_2_0_0_15 hL (i := i + 539) (π := compP (powP 15 T0_15 44) T1_15)
    (by omega) hd hz0 hz1
    (by rw [compP_length, powP15_len T0_15 T0_15_len])
    (by simpa only [show i + 11 + 12 * 44 = i + 539 by omega] using h539)
  have h0len : (L[i]'(by omega)).length = 12 := by simpa using h1c.2.2.2.1
  exact clash_of_rot hL (by omega : i < L.length) (by omega : i + 540 < L.length)
    (j₁ := 0) (j₂ := 2) (by rw [h0len]; omega) (by rw [hz0]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) rfl hh)
    (mc_block_applyP (by omega) hL (by omega) (by rw [hz0]; omega)
      (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len])) h540)
    0 B3_15_rot

theorem walk_zcells_and_inner {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i m r : ℕ} (hr : r ≤ 10) (hi : i + 12 * m + 1 + r < L.length)
    (hzc : IsZeroCells15 L i (m + 1))
    {w π : List ℕ} (hπ : π.length = 15)
    (hh : pHead15 hL i (by omega) = applyP π w) :
    pHead15 hL (i + 12 * m + 1 + r) hi =
      applyP (stepN14 r (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 m) π))) w := by
  have hcm := hzc m (by omega)
  have hcm1 := hcm.1
  have hm := walk_zeroCells15 hL m (by omega) (fun s hs => hzc s (by omega)) hcm.2.1 hπ hh
  have hmlen : (compP (powP 15 T0_15 m) π).length = 15 := by rw [compP_length, powP15_len T0_15 T0_15_len]
  have hs1 := sig3_at_2_0_0_15 hL (i := i + 12 * m) (by omega) hcm.2.1
    (hcm.2.2 0 (by omega)) (hcm.2.2 1 (by omega)) hmlen hm
  have hrw := sig3_walk_zeros15 hL (i := i + 12 * m + 1) r (by omega)
    (fun t ht => by simpa [Nat.add_assoc] using hcm.2.2 t (by omega))
    (by have := hcm.2.2 r (by omega); simp only [Nat.add_assoc] at this ⊢; omega)
    (pNext_length (by omega) _ hmlen) hs1
  exact hrw

-- Pre-reduced token permutations (`O(1)` kernel evaluation, zero `maxRecDepth`!):
def T6_15  : List ℕ := [7, 9, 10, 13, 12, 0, 2, 1, 3, 5, 4, 6, 8, 11, 14]
def T37_15 : List ℕ := [9, 10, 12, 11, 0, 1, 13, 3, 4, 2, 6, 7, 5, 8, 14]
def T38_15 : List ℕ := [6, 7, 9, 8, 10, 12, 11, 0, 1, 13, 3, 4, 2, 5, 14]
def T39_15 : List ℕ := [3, 4, 6, 5, 7, 9, 8, 10, 12, 11, 0, 1, 13, 2, 14]
def T40_15 : List ℕ := [0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 12, 11, 13, 14]
def T41_15 : List ℕ := [10, 12, 0, 13, 1, 3, 2, 4, 6, 5, 7, 9, 8, 11, 14]
def T42_15 : List ℕ := [7, 9, 10, 11, 12, 0, 13, 1, 3, 2, 4, 6, 5, 8, 14]
def T43_15 : List ℕ := [4, 6, 7, 8, 9, 10, 11, 12, 0, 13, 1, 3, 2, 5, 14]
def T44_15 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 2, 14]

private theorem tokP15_6  : tokP15 6  = T6_15  := rfl
private theorem tokP15_37 : tokP15 37 = T37_15 := rfl
private theorem tokP15_38 : tokP15 38 = T38_15 := rfl
private theorem tokP15_39 : tokP15 39 = T39_15 := rfl
private theorem tokP15_40 : tokP15 40 = T40_15 := rfl
private theorem tokP15_41 : tokP15 41 = T41_15 := rfl
private theorem tokP15_42 : tokP15 42 = T42_15 := rfl
private theorem tokP15_43 : tokP15 43 = T43_15 := rfl
private theorem tokP15_44 : tokP15 44 = T44_15 := rfl

def B15_toks : List ℕ := [43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
def H8_toks  : List ℕ := [43, 38, 43, 38, 43, 38, 43, 37]
def P_B15_15 : List ℕ := [3, 1, 6, 5, 4, 9, 8, 11, 10, 7, 13, 12, 0, 2, 14]
def P_H8_15  : List ℕ := [6, 4, 8, 9, 7, 11, 10, 0, 13, 12, 2, 1, 3, 5, 14]
def P_T2_15  : List ℕ := [11, 12, 13, 0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10, 14]

private theorem toksPerm15_B15 : toksPerm15 B15_toks = P_B15_15 := by
  simp only [B15_toks, toksPerm15, tokP15_43, tokP15_38, tokP15_37]; rfl

private theorem toksPerm15_H8 : toksPerm15 H8_toks = P_H8_15 := by
  simp only [H8_toks, toksPerm15, tokP15_43, tokP15_38, tokP15_37]; rfl

private theorem toksPerm15_T2 : toksPerm15 [43, 38] = P_T2_15 := by
  simp only [toksPerm15, tokP15_43, tokP15_38]; rfl

def wB15_7_pre : List ℕ :=
  H8_toks ++ B15_toks ++ B15_toks ++ B15_toks ++ B15_toks ++ B15_toks ++ B15_toks ++ [43, 38]

private theorem hit_2ch_40_41 :
    id15.rotate 0 = stepN14 10 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 39) (tokP15 40))) := by
  have hl : (compP (powP 15 T0_15 39) (tokP15 40)).length = 15 := by rw [compP_length, powP15_len T0_15 T0_15_len]
  rw [stepN14_eq_powP 10 _ (pNext_length (by omega) _ hl), ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl, tokP15_40]; rfl

private theorem hit_2ch_41_40 :
    ((tau2L 15)^[2] (pNext 15 12 ⟨0, by omega⟩ id15)).rotate 0 =
      compP (powP 15 T0_15 39) (tokP15 41) := by
  rw [P12_15_eq, ← tau2Iter15_eq 2 P12_15 P12_15_len, tokP15_41]; rfl

private theorem hit_3ch_6_44_5 :
    ((tau2L 15)^[2] (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ id15))).rotate 0 =
      pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 4) (compP (toksPerm15 [6, 44]) id15)) := by
  have hl : (compP (powP 15 T0_15 4) (compP (toksPerm15 [6, 44]) id15)).length = 15 := by
    rw [compP_length, powP15_len T0_15 T0_15_len]
  rw [stepN14_eq_powP 10 _ (pNext_length (by omega) _ rfl), P12_15_eq,
      ← tau2Iter15_eq 2 _ (by rw [compP_length, powP15_len P14_15 rfl]),
      ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl]
  simp only [toksPerm15, tokP15_6, tokP15_44]; rfl

private theorem hit_3ch_42_39_1 :
    ((tau2L 15)^[10] id15).rotate 0 =
      pNext 15 12 ⟨0, by omega⟩ (compP (toksPerm15 [42, 39]) id15) := by
  have hl : (compP (toksPerm15 [42, 39]) id15).length = 15 := by rw [compP_length, toksPerm15_len]
  rw [← tau2Iter15_eq 10 id15 rfl, ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl]
  simp only [toksPerm15, tokP15_42, tokP15_39]; rfl

private theorem hit_3ch_41_39_42 :
    ((tau2L 15)^[12] (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 39) id15)))).rotate 0 =
      compP (powP 15 T0_15 41) (compP (toksPerm15 [41, 39]) id15) := by
  have hl : (compP (powP 15 T0_15 39) id15).length = 15 := by rw [compP_length, powP15_len T0_15 T0_15_len]
  rw [stepN14_eq_powP 10 _ (pNext_length (by omega) _ hl), ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl,
      ← tau2Iter15_eq 12 _ (by rw [compP_length, powP15_len P14_15 rfl])]
  simp only [toksPerm15, tokP15_41, tokP15_39]; rfl

private theorem hit_ac5_42 :
    ((tau2L 15)^[4] (compP (powP 15 T0_15 11) id15)).rotate 0 =
      compP (powP 15 T0_15 31) (compP (toksPerm15 [43, 38, 43, 38, 43, 38, 43, 38, 43, 38]) id15) := by
  rw [← tau2Iter15_eq 4 _ (by rw [compP_length, powP15_len T0_15 T0_15_len])]
  simp only [toksPerm15, tokP15_43, tokP15_38]; rfl

private theorem hit_ac2_bm2_37 :
    ((tau2L 15)^[6] (compP (powP 15 T0_15 3) id15)).rotate 0 =
      stepN14 10 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 36) (compP (toksPerm15 [43, 38, 43, 38, 42]) id15))) := by
  have hl : (compP (powP 15 T0_15 36) (compP (toksPerm15 [43, 38, 43, 38, 42]) id15)).length = 15 := by
    rw [compP_length, powP15_len T0_15 T0_15_len]
  rw [← tau2Iter15_eq 6 _ (by rw [compP_length, powP15_len T0_15 T0_15_len]),
      stepN14_eq_powP 10 _ (pNext_length (by omega) _ hl), ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl]
  simp only [toksPerm15, tokP15_43, tokP15_38, tokP15_42]; rfl

private theorem hit_c_bm2_caca :
    ((tau2L 15)^[8] (pNext 15 12 ⟨0, by omega⟩ id15)).rotate 0 =
      compP (powP 15 T0_15 39) (compP (toksPerm15 [38, 42, 38, 43, 38]) id15) := by
  rw [P12_15_eq, ← tau2Iter15_eq 8 P12_15 P12_15_len]
  simp only [toksPerm15, tokP15_38, tokP15_42, tokP15_43]; rfl

private theorem hit_W_b15_7 :
    ((tau2L 15)^[2] (stepN14 3 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 20) id15)))).rotate 0 =
      stepN14 5 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 2) (compP (toksPerm15 wB15_7_pre) id15))) := by
  have hl1 : (compP (powP 15 T0_15 20) id15).length = 15 := by rw [compP_length, powP15_len T0_15 T0_15_len]
  have hl2 : (compP (powP 15 T0_15 2) (compP (toksPerm15 wB15_7_pre) id15)).length = 15 := by
    rw [compP_length, powP15_len T0_15 T0_15_len]
  rw [stepN14_eq_powP 3 _ (pNext_length (by omega) _ hl1), ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl1,
      ← tau2Iter15_eq 2 _ (by rw [compP_length, powP15_len P14_15 rfl]),
      stepN14_eq_powP 5 _ (pNext_length (by omega) _ hl2), ← pNext15_all_eq 12 ⟨0, by omega⟩ _ hl2]
  simp only [wB15_7_pre, toksPerm15_append, toksPerm15_H8, toksPerm15_B15, toksPerm15_T2]
  rfl

-- 9 direct forbidden-word theorems in `IsModelChain 15`:

theorem no_2ch_40_41 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 958 < L.length)
    (ht : IsTokAt15 L i 40) (hzc : IsZeroCells15 L (i + 479) 40) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h479 : pHead15 hL (i + 479) (by omega) = applyP (tokP15 40) w := by
    have h1 := walk_tok15 hL ht (by simpa [tokLen15] using (hzc 0 (by omega)).2.1) rfl hh
    rw [show compP (tokP15 40) id15 = tokP15 40 from rfl] at h1
    simpa only [tokLen15] using h1
  have h958 := walk_zcells_and_inner hL (i := i + 479) (m := 39) (r := 10) (by omega) (by omega) hzc (tokP15_len 40) h479
  have h0len : (L[i]'(by omega)).length = 12 := isTokAt15_head_len ht
  have h958len : (L[i + 958]'hi).length = 14 := by simpa [show i + 479 + 12 * 39 + 1 + 10 = i + 958 by omega] using (hzc 39 (by omega)).2.2 10 (by omega)
  have h958' : pHead15 hL (i + 958) hi =
      applyP (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 39) (tokP15 40)))) w := by
    simpa only [show i + 479 + 12 * 39 + 1 + 10 = i + 958 by omega] using h958
  exact clash_of_rot hL (by omega : i < L.length) hi (j₁ := 0) (j₂ := 0)
    (by rw [h0len]; omega) (by rw [h958len]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) rfl hh)
    (mc_block_applyP (by omega) hL hi (by rw [h958len]; omega)
      (stepN14_len (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len]))) h958')
    0 hit_2ch_40_41

theorem no_2ch_41_40 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 959 < L.length)
    (ht : IsTokAt15 L i 41) (hzc : IsZeroCells15 L (i + 491) 39)
    (hnext : (L[i + 959]'hi).length = 12) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have hc0 := ht.2.2.1 0 (by omega)
  have h1 := sig3_at_2_0_0_15 hL (i := i) (by omega) (by simpa using hc0.2.1)
    (by simpa using hc0.2.2 0 (by omega)) (by simpa using hc0.2.2 1 (by omega)) rfl hh
  have h1len : (L[i + 1]'(by omega)).length = 14 := by simpa using hc0.2.2 0 (by omega)
  have h491 : pHead15 hL (i + 491) (by omega) = applyP (tokP15 41) w := by
    have h2 := walk_tok15 hL ht (by simpa [tokLen15] using (hzc 0 (by omega)).2.1) rfl hh
    rw [show compP (tokP15 41) id15 = tokP15 41 from rfl] at h2
    simpa only [tokLen15] using h2
  have h959 := walk_zeroCells15 hL 39 (by omega) hzc (by simpa [show i + 491 + 12 * 39 = i + 959 by omega] using hnext) (tokP15_len 41) h491
  have h959' : pHead15 hL (i + 959) hi = applyP (compP (powP 15 T0_15 39) (tokP15 41)) w := by
    simpa only [show i + 491 + 12 * 39 = i + 959 by omega] using h959
  exact clash_of_rot hL (by omega : i + 1 < L.length) hi (j₁ := 2) (j₂ := 0)
    (by rw [h1len]; omega) (by rw [hnext]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h1len]; omega) (pNext_length (by omega) _ rfl) h1)
    (mc_block_applyP (by omega) hL hi (by rw [hnext]; omega)
      (by rw [compP_length, powP15_len T0_15 T0_15_len]) h959')
    0 hit_2ch_41_40

theorem no_3ch_6_44_5 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 648 < L.length)
    (hts : IsToksAt15 L i [6, 44]) (hzc : IsZeroCells15 L (i + 598) 4)
    (hd : (L[i + 646]'(by omega)).length = 12)
    (hz0 : (L[i + 647]'(by omega)).length = 14)
    (hz1 : (L[i + 648]'hi).length = 14) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h11 := walk_zcells_and_inner hL (i := i) (m := 0) (r := 10) (by omega) (by omega)
    (fun s hs => hts.1.2.2.1 s (by omega)) rfl hh
  have h11len : (L[i + 11]'(by omega)).length = 14 := by simpa using (hts.1.2.2.1 0 (by omega)).2.2 10 (by omega)
  have h598 : pHead15 hL (i + 598) (by omega) = applyP (compP (toksPerm15 [6, 44]) id15) w := by
    have htl : toksLen15 [6, 44] = 598 := by decide
    have h2 := walk_toks15 hL [6, 44] i (by rw [htl]; omega) hts (by simpa [htl] using (hzc 0 (by omega)).2.1) rfl hh
    simpa only [htl] using h2
  have h646 := walk_zeroCells15 hL 4 (by omega) hzc (by simpa [show i + 598 + 12 * 4 = i + 646 by omega] using hd)
    (by rw [compP_length, toksPerm15_len]) h598
  have h646' : pHead15 hL (i + 646) (by omega) =
      applyP (compP (powP 15 T0_15 4) (compP (toksPerm15 [6, 44]) id15)) w := by
    simpa only [show i + 598 + 12 * 4 = i + 646 by omega] using h646
  have h647 := sig3_at_2_0_0_15 hL (i := i + 646)
    (π := compP (powP 15 T0_15 4) (compP (toksPerm15 [6, 44]) id15)) (by omega) hd hz0 hz1
    (by rw [compP_length, powP15_len T0_15 T0_15_len]) h646'
  have h11' : pHead15 hL (i + 11) (by omega) = applyP (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ id15)) w := by
    rw [show compP (powP 15 T0_15 0) id15 = id15 from rfl] at h11
    simpa only [show i + 12 * 0 + 1 + 10 = i + 11 by omega] using h11
  exact clash_of_rot hL (by omega : i + 11 < L.length) (by omega : i + 647 < L.length)
    (j₁ := 2) (j₂ := 0) (by rw [h11len]; omega) (by rw [hz0]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h11len]; omega) (stepN14_len (pNext_length (by omega) _ rfl)) h11')
    (mc_block_applyP (by omega) hL (by omega) (by rw [hz0]; omega)
      (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len])) h647)
    0 hit_3ch_6_44_5

theorem no_3ch_42_39_1 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 972 < L.length)
    (hts : IsToksAt15 L i [42, 39])
    (hd : (L[i + 970]'(by omega)).length = 12)
    (hz0 : (L[i + 971]'(by omega)).length = 14)
    (hz1 : (L[i + 972]'hi).length = 14) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h0len : (L[i]'(by omega)).length = 12 := isTokAt15_head_len hts.1
  have h970 : pHead15 hL (i + 970) (by omega) = applyP (compP (toksPerm15 [42, 39]) id15) w := by
    have htl : toksLen15 [42, 39] = 970 := by decide
    have h2 := walk_toks15 hL [42, 39] i (by rw [htl]; omega) hts (by simpa [htl] using hd) rfl hh
    simpa only [htl] using h2
  have h971 := sig3_at_2_0_0_15 hL (i := i + 970) (π := compP (toksPerm15 [42, 39]) id15)
    (by omega) hd hz0 hz1
    (by rw [compP_length, toksPerm15_len]) h970
  exact clash_of_rot hL (by omega : i < L.length) (by omega : i + 971 < L.length)
    (j₁ := 10) (j₂ := 0) (by rw [h0len]; omega) (by rw [hz0]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h0len]; omega) rfl hh)
    (mc_block_applyP (by omega) hL (by omega) (by rw [hz0]; omega)
      (pNext_length (by omega) _ (by rw [compP_length, toksPerm15_len])) h971)
    0 hit_3ch_42_39_1

theorem no_3ch_41_39_42 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 1450 < L.length)
    (hts : IsToksAt15 L i [41, 39]) (hzc : IsZeroCells15 L (i + 958) 41)
    (hnext : (L[i + 1450]'hi).length = 12) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h479 := walk_zcells_and_inner hL (i := i) (m := 39) (r := 10) (by omega) (by omega)
    (fun s hs => hts.1.2.2.1 s (by omega)) rfl hh
  have h479len : (L[i + 479]'(by omega)).length = 14 := by simpa using (hts.1.2.2.1 39 (by omega)).2.2 10 (by omega)
  have h958 : pHead15 hL (i + 958) (by omega) = applyP (compP (toksPerm15 [41, 39]) id15) w := by
    have htl : toksLen15 [41, 39] = 958 := by decide
    have h2 := walk_toks15 hL [41, 39] i (by rw [htl]; omega) hts (by simpa [htl] using (hzc 0 (by omega)).2.1) rfl hh
    simpa only [htl] using h2
  have h1450 := walk_zeroCells15 hL 41 (by omega) hzc (by simpa [show i + 958 + 12 * 41 = i + 1450 by omega] using hnext)
    (by rw [compP_length, toksPerm15_len]) h958
  have h479' : pHead15 hL (i + 479) (by omega) =
      applyP (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 39) id15))) w := by
    simpa only [show i + 12 * 39 + 1 + 10 = i + 479 by omega] using h479
  have h1450' : pHead15 hL (i + 1450) hi =
      applyP (compP (powP 15 T0_15 41) (compP (toksPerm15 [41, 39]) id15)) w := by
    simpa only [show i + 958 + 12 * 41 = i + 1450 by omega] using h1450
  exact clash_of_rot hL (by omega : i + 479 < L.length) hi (j₁ := 12) (j₂ := 0)
    (by rw [h479len]; omega) (by rw [hnext]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h479len]; omega)
      (stepN14_len (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len]))) h479')
    (mc_block_applyP (by omega) hL hi (by rw [hnext]; omega)
      (by rw [compP_length, powP15_len T0_15 T0_15_len]) h1450')
    0 hit_3ch_41_39_42

theorem no_ac5_42 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 5222 < L.length)
    (hts : IsToksAt15 L i [43, 38, 43, 38, 43, 38, 43, 38, 43, 38])
    (hzc : IsZeroCells15 L (i + 4850) 32) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h132 := walk_zeroCells15 hL 11 (by omega) (fun s hs => hts.1.2.2.1 s (by omega))
    (by simpa using (hts.1.2.2.1 11 (by omega)).2.1) rfl hh
  have h132len : (L[i + 132]'(by omega)).length = 12 := by simpa using (hts.1.2.2.1 11 (by omega)).2.1
  have h4850 : pHead15 hL (i + 4850) (by omega) =
      applyP (compP (toksPerm15 [43, 38, 43, 38, 43, 38, 43, 38, 43, 38]) id15) w := by
    have htl : toksLen15 [43, 38, 43, 38, 43, 38, 43, 38, 43, 38] = 4850 := by decide
    have h2 := walk_toks15 hL [43, 38, 43, 38, 43, 38, 43, 38, 43, 38] i (by rw [htl]; omega) hts
      (by simpa [htl] using (hzc 0 (by omega)).2.1) rfl hh
    simpa only [htl] using h2
  have h5222len : (L[i + 5222]'hi).length = 12 := by
    simpa [show i + 4850 + 12 * 31 = i + 5222 by omega] using (hzc 31 (by omega)).2.1
  have h5222 := walk_zeroCells15 hL 31 (by omega) (fun s hs => hzc s (by omega))
    (by simpa [show i + 4850 + 12 * 31 = i + 5222 by omega] using h5222len)
    (by rw [compP_length, toksPerm15_len]) h4850
  have h5222' : pHead15 hL (i + 5222) hi =
      applyP (compP (powP 15 T0_15 31) (compP (toksPerm15 [43, 38, 43, 38, 43, 38, 43, 38, 43, 38]) id15)) w := by
    simpa only [show i + 4850 + 12 * 31 = i + 5222 by omega] using h5222
  exact clash_of_rot hL (by omega : i + 132 < L.length) hi (j₁ := 4) (j₂ := 0)
    (by rw [h132len]; omega) (by rw [h5222len]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h132len]; omega)
      (by rw [compP_length, powP15_len T0_15 T0_15_len]) h132)
    (mc_block_applyP (by omega) hL hi (by rw [h5222len]; omega)
      (by rw [compP_length, powP15_len T0_15 T0_15_len]) h5222')
    0 hit_ac5_42

theorem no_ac2_bm2_37 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 2886 < L.length)
    (hts : IsToksAt15 L i [43, 38, 43, 38, 42])
    (hzc : IsZeroCells15 L (i + 2443) 37) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h36 := walk_zeroCells15 hL 3 (by omega) (fun s hs => hts.1.2.2.1 s (by omega))
    (by simpa using (hts.1.2.2.1 3 (by omega)).2.1) rfl hh
  have h36len : (L[i + 36]'(by omega)).length = 12 := by simpa using (hts.1.2.2.1 3 (by omega)).2.1
  have h2443 : pHead15 hL (i + 2443) (by omega) =
      applyP (compP (toksPerm15 [43, 38, 43, 38, 42]) id15) w := by
    have htl : toksLen15 [43, 38, 43, 38, 42] = 2443 := by decide
    have h2 := walk_toks15 hL [43, 38, 43, 38, 42] i (by rw [htl]; omega) hts
      (by simpa [htl] using (hzc 0 (by omega)).2.1) rfl hh
    simpa only [htl] using h2
  have h2886 := walk_zcells_and_inner hL (i := i + 2443) (m := 36) (r := 10) (by omega) (by omega)
    hzc (by rw [compP_length, toksPerm15_len]) h2443
  have h2886len : (L[i + 2886]'hi).length = 14 := by
    simpa [show i + 2443 + 12 * 36 + 1 + 10 = i + 2886 by omega] using (hzc 36 (by omega)).2.2 10 (by omega)
  have h2886' : pHead15 hL (i + 2886) hi =
      applyP (stepN14 10 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 36) (compP (toksPerm15 [43, 38, 43, 38, 42]) id15)))) w := by
    simpa only [show i + 2443 + 12 * 36 + 1 + 10 = i + 2886 by omega] using h2886
  exact clash_of_rot hL (by omega : i + 36 < L.length) hi (j₁ := 6) (j₂ := 0)
    (by rw [h36len]; omega) (by rw [h2886len]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h36len]; omega)
      (by rw [compP_length, powP15_len T0_15 T0_15_len]) h36)
    (mc_block_applyP (by omega) hL hi (by rw [h2886len]; omega)
      (stepN14_len (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len]))) h2886')
    0 hit_ac2_bm2_37

theorem no_c_bm2_caca {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 2851 < L.length)
    (hts : IsToksAt15 L i [38, 42, 38, 43, 38])
    (hzc : IsZeroCells15 L (i + 2383) 40) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have hc0 := hts.1.2.2.1 0 (by omega)
  have h1 := sig3_at_2_0_0_15 hL (i := i) (by omega) (by simpa using hc0.2.1)
    (by simpa using hc0.2.2 0 (by omega)) (by simpa using hc0.2.2 1 (by omega)) rfl hh
  have h1len : (L[i + 1]'(by omega)).length = 14 := by simpa using hc0.2.2 0 (by omega)
  have h2383 : pHead15 hL (i + 2383) (by omega) =
      applyP (compP (toksPerm15 [38, 42, 38, 43, 38]) id15) w := by
    have htl : toksLen15 [38, 42, 38, 43, 38] = 2383 := by decide
    have h2 := walk_toks15 hL [38, 42, 38, 43, 38] i (by rw [htl]; omega) hts
      (by simpa [htl] using (hzc 0 (by omega)).2.1) rfl hh
    simpa only [htl] using h2
  have h2851len : (L[i + 2851]'hi).length = 12 := by
    simpa [show i + 2383 + 12 * 39 = i + 2851 by omega] using (hzc 39 (by omega)).2.1
  have h2851 := walk_zeroCells15 hL 39 (by omega) (fun s hs => hzc s (by omega))
    (by simpa [show i + 2383 + 12 * 39 = i + 2851 by omega] using h2851len)
    (by rw [compP_length, toksPerm15_len]) h2383
  have h2851' : pHead15 hL (i + 2851) hi =
      applyP (compP (powP 15 T0_15 39) (compP (toksPerm15 [38, 42, 38, 43, 38]) id15)) w := by
    simpa only [show i + 2383 + 12 * 39 = i + 2851 by omega] using h2851
  exact clash_of_rot hL (by omega : i + 1 < L.length) hi (j₁ := 8) (j₂ := 0)
    (by rw [h1len]; omega) (by rw [h2851len]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h1len]; omega) (pNext_length (by omega) _ rfl) h1)
    (mc_block_applyP (by omega) hL hi (by rw [h2851len]; omega)
      (by rw [compP_length, powP15_len T0_15 T0_15_len]) h2851')
    0 hit_c_bm2_caca

theorem no_W_b15_7 {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i + 33896 < L.length)
    (hts : IsToksAt15 L i wB15_7_pre)
    (hzc : IsZeroCells15 L (i + 33866) 3) : False := by
  set w : List ℕ := pHead15 hL i (by omega)
  have hh : pHead15 hL i (by omega) = applyP id15 w := (applyP_range_eq ((L[i]'(by omega)).head _).2.length).symm
  have h244 := walk_zcells_and_inner hL (i := i) (m := 20) (r := 3) (by omega) (by omega)
    (fun s hs => hts.1.2.2.1 s (by omega)) rfl hh
  have h244len : (L[i + 244]'(by omega)).length = 14 := by simpa using (hts.1.2.2.1 20 (by omega)).2.2 3 (by omega)
  have h33866 : pHead15 hL (i + 33866) (by omega) = applyP (compP (toksPerm15 wB15_7_pre) id15) w := by
    have htl : toksLen15 wB15_7_pre = 33866 := by decide
    have h2 := walk_toks15 hL wB15_7_pre i (by rw [htl]; omega) hts
      (by simpa [htl] using (hzc 0 (by omega)).2.1) rfl hh
    simpa only [htl] using h2
  have h33896 := walk_zcells_and_inner hL (i := i + 33866) (m := 2) (r := 5) (by omega) (by omega)
    hzc (by rw [compP_length, toksPerm15_len]) h33866
  have h33896len : (L[i + 33896]'hi).length = 14 := by
    simpa [show i + 33866 + 12 * 2 + 1 + 5 = i + 33896 by omega] using (hzc 2 (by omega)).2.2 5 (by omega)
  have h244' : pHead15 hL (i + 244) (by omega) =
      applyP (stepN14 3 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 20) id15))) w := by
    simpa only [show i + 12 * 20 + 1 + 3 = i + 244 by omega] using h244
  have h33896' : pHead15 hL (i + 33896) hi =
      applyP (stepN14 5 (pNext 15 12 ⟨0, by omega⟩ (compP (powP 15 T0_15 2) (compP (toksPerm15 wB15_7_pre) id15)))) w := by
    simpa only [show i + 33866 + 12 * 2 + 1 + 5 = i + 33896 by omega] using h33896
  exact clash_of_rot hL (by omega : i + 244 < L.length) hi (j₁ := 2) (j₂ := 0)
    (by rw [h244len]; omega) (by rw [h33896len]; omega) (Or.inl (by omega))
    (mc_block_applyP (by omega) hL (by omega) (by rw [h244len]; omega)
      (stepN14_len (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len]))) h244')
    (mc_block_applyP (by omega) hL hi (by rw [h33896len]; omega)
      (stepN14_len (pNext_length (by omega) _ (by rw [compP_length, powP15_len T0_15 T0_15_len]))) h33896')
    0 hit_W_b15_7

/-! ## Section 3: Exact `V = 109` Bucketed Automaton & Bellman Proof (`HStatement 15 58 53000 2343`) -/

def psi15 (u : Fin 109) : ℕ :=
  match u.val with
  | 1 => 397
  | 2 => 397
  | 3 => 397
  | 4 => 371
  | 5 => 313
  | 6 => 277
  | 7 => 269
  | 8 => 278
  | 9 => 220
  | 10 => 162
  | 11 => 162
  | 12 => 126
  | 13 => 188
  | 14 => 130
  | 16 => 126
  | 17 => 118
  | 18 => 243
  | 19 => 139
  | 20 => 265
  | 21 => 265
  | 22 => 257
  | 23 => 114
  | 24 => 114
  | 25 => 106
  | 26 => 253
  | 27 => 253
  | 28 => 245
  | 29 => 102
  | 30 => 94
  | 31 => 241
  | 32 => 233
  | 33 => 90
  | 34 => 82
  | 35 => 267
  | 36 => 229
  | 37 => 221
  | 38 => 116
  | 39 => 116
  | 40 => 70
  | 41 => 128
  | 42 => 255
  | 43 => 255
  | 44 => 197
  | 45 => 104
  | 46 => 243
  | 47 => 92
  | 48 => 231
  | 49 => 80
  | 50 => 219
  | 51 => 68
  | 52 => 265
  | 53 => 114
  | 54 => 253
  | 55 => 102
  | 56 => 241
  | 57 => 90
  | 58 => 229
  | 59 => 78
  | 60 => 217
  | 61 => 66
  | 62 => 263
  | 63 => 112
  | 64 => 251
  | 65 => 100
  | 66 => 239
  | 67 => 88
  | 68 => 227
  | 69 => 76
  | 70 => 215
  | 71 => 64
  | 72 => 261
  | 73 => 110
  | 74 => 249
  | 75 => 98
  | 76 => 237
  | 77 => 86
  | 78 => 225
  | 79 => 74
  | 80 => 213
  | 81 => 62
  | 82 => 259
  | 83 => 108
  | 84 => 247
  | 85 => 96
  | 86 => 235
  | 87 => 84
  | 88 => 223
  | 89 => 72
  | 90 => 211
  | 91 => 60
  | 92 => 257
  | 93 => 106
  | 94 => 245
  | 95 => 94
  | 96 => 233
  | 97 => 82
  | 98 => 221
  | 99 => 70
  | 100 => 209
  | 101 => 58
  | 102 => 255
  | 103 => 104
  | 104 => 243
  | 105 => 92
  | 106 => 231
  | 107 => 80
  | 108 => 219
  | _ => 0

def lastMin15 (u : Fin 109) : ℕ :=
  match u.val with
  | 3 => 1
  | 4 => 6
  | 5 => 6
  | 6 => 6
  | 7 => 6
  | 8 => 6
  | 9 => 40
  | 10 => 41
  | 11 => 42
  | 12 => 42
  | 13 => 42
  | 14 => 42
  | 15 => 42
  | 16 => 42
  | 17 => 42
  | 18 => 6
  | 19 => 6
  | 20 => 6
  | 21 => 6
  | 22 => 6
  | 23 => 42
  | 24 => 42
  | 25 => 42
  | 26 => 6
  | 27 => 6
  | 28 => 6
  | 29 => 42
  | 30 => 42
  | 31 => 6
  | 32 => 6
  | 33 => 42
  | 34 => 42
  | 35 => 6
  | 36 => 6
  | 37 => 6
  | 38 => 42
  | 39 => 42
  | 40 => 42
  | 41 => 42
  | 42 => 6
  | 43 => 6
  | 44 => 6
  | 45 => 42
  | 46 => 6
  | 47 => 42
  | 48 => 6
  | 49 => 42
  | 50 => 6
  | 51 => 42
  | 52 => 6
  | 53 => 42
  | 54 => 6
  | 55 => 42
  | 56 => 6
  | 57 => 42
  | 58 => 6
  | 59 => 42
  | 60 => 6
  | 61 => 42
  | 62 => 6
  | 63 => 42
  | 64 => 6
  | 65 => 42
  | 66 => 6
  | 67 => 42
  | 68 => 6
  | 69 => 42
  | 70 => 6
  | 71 => 42
  | 72 => 6
  | 73 => 42
  | 74 => 6
  | 75 => 42
  | 76 => 6
  | 77 => 42
  | 78 => 6
  | 79 => 42
  | 80 => 6
  | 81 => 42
  | 82 => 6
  | 83 => 42
  | 84 => 6
  | 85 => 42
  | 86 => 6
  | 87 => 42
  | 88 => 6
  | 89 => 42
  | 90 => 6
  | 91 => 42
  | 92 => 6
  | 93 => 42
  | 94 => 6
  | 95 => 42
  | 96 => 6
  | 97 => 42
  | 98 => 6
  | 99 => 42
  | 100 => 6
  | 101 => 42
  | 102 => 6
  | 103 => 42
  | 104 => 6
  | 105 => 42
  | 106 => 6
  | 107 => 42
  | 108 => 6
  | _ => 0

def isEq41_15 (u : Fin 109) : Bool :=
  (u.val == 10)

def flg15 (u : Fin 109) : ℕ :=
  match u.val with
  | 15 => 1
  | 18 => 3
  | 19 => 2
  | _ => 0

def sufPat15 (u : Fin 109) : List ℕ :=
  match u.val with
  | 7 => [38]
  | 12 => [43]
  | 16 => [38, 42]
  | 17 => [38, 43]
  | 20 => [43, 38]
  | 21 => [38, 42, 38]
  | 22 => [38, 43, 38]
  | 23 => [43, 38, 43]
  | 24 => [38, 42, 38, 43]
  | 25 => [38, 43, 38, 43]
  | 26 => [43, 38, 43, 38]
  | 27 => [38, 42, 38, 43, 38]
  | 28 => [38, 43, 38, 43, 38]
  | 29 => [43, 38, 43, 38, 43]
  | 30 => [38, 43, 38, 43, 38, 43]
  | 31 => [43, 38, 43, 38, 43, 38]
  | 32 => [38, 43, 38, 43, 38, 43, 38]
  | 33 => [43, 38, 43, 38, 43, 38, 43]
  | 34 => [38, 43, 38, 43, 38, 43, 38, 43]
  | 35 => [43, 38, 43, 38, 43, 38, 43, 37]
  | 36 => [43, 38, 43, 38, 43, 38, 43, 38]
  | 37 => [38, 43, 38, 43, 38, 43, 38, 43, 38]
  | 38 => [43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 39 => [43, 38, 43, 38, 43, 38, 43, 38, 42]
  | 40 => [43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 41 => [38, 43, 38, 43, 38, 43, 38, 43, 38, 42]
  | 42 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 43 => [43, 38, 43, 38, 43, 38, 43, 38, 42, 38]
  | 44 => [43, 38, 43, 38, 43, 38, 43, 38, 43, 38]
  | 45 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 46 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 47 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 48 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | 49 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43]
  | 50 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38]
  | 51 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 52 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
  | 53 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 54 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 55 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 56 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 57 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 58 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | 59 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43]
  | 60 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38]
  | 61 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 62 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
  | 63 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 64 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 65 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 66 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 67 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 68 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | 69 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43]
  | 70 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38]
  | 71 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 72 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
  | 73 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 74 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 75 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 76 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 77 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 78 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | 79 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43]
  | 80 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38]
  | 81 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 82 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
  | 83 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 84 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 85 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 86 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 87 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 88 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | 89 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43]
  | 90 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38]
  | 91 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 92 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
  | 93 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 94 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 95 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 96 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 97 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 98 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | 99 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43]
  | 100 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38]
  | 101 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43]
  | 102 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37]
  | 103 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43]
  | 104 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38]
  | 105 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43]
  | 106 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38]
  | 107 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43]
  | 108 => [43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38, 43, 38, 43, 37, 43, 38, 43, 38, 43, 38]
  | _ => []

def bucket15 (ell : ℕ) : Fin 14 :=
  if ell ≤ 1 then ⟨0, by omega⟩
  else if ell ≤ 4 then ⟨1, by omega⟩
  else if ell = 5 then ⟨2, by omega⟩
  else if ell ≤ 35 then ⟨3, by omega⟩
  else if ell = 36 then ⟨4, by omega⟩
  else if ell = 37 then ⟨5, by omega⟩
  else if ell = 38 then ⟨6, by omega⟩
  else if ell = 39 then ⟨7, by omega⟩
  else if ell = 40 then ⟨8, by omega⟩
  else if ell = 41 then ⟨9, by omega⟩
  else if ell = 42 then ⟨10, by omega⟩
  else if ell = 43 then ⟨11, by omega⟩
  else if ell = 44 then ⟨12, by omega⟩
  else ⟨13, by omega⟩

def bucketMax15 (b : Fin 14) : ℕ :=
  match b.val with
  | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 35 | 4 => 36 | 5 => 37 | 6 => 38
  | 7 => 39 | 8 => 40 | 9 => 41 | 10 => 42 | 11 => 43 | 12 => 44 | _ => 45

def bucketMin15 (b : Fin 14) : ℕ :=
  match b.val with
  | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 6 | 4 => 36 | 5 => 37 | 6 => 38
  | 7 => 39 | 8 => 40 | 9 => 41 | 10 => 42 | 11 => 43 | 12 => 44 | _ => 45

theorem bucket15_bounds_fin :
    ∀ x : Fin 46, 1 ≤ x.val →
      bucketMin15 (bucket15 x.val) ≤ x.val ∧ x.val ≤ bucketMax15 (bucket15 x.val) := by decide

theorem bucket15_bounds {ell : ℕ} (h1 : 1 ≤ ell) (h45 : ell ≤ 45) :
    bucketMin15 (bucket15 ell) ≤ ell ∧ ell ≤ bucketMax15 (bucket15 ell) :=
  bucket15_bounds_fin ⟨ell, by omega⟩ h1

theorem bucket15_exact_ge4_fin :
    ∀ x : Fin 46, 1 ≤ x.val → 4 ≤ (bucket15 x.val).val →
      x.val = bucketMax15 (bucket15 x.val) := by decide

theorem bucket15_exact_ge4 {ell : ℕ} (h1 : 1 ≤ ell) (h45 : ell ≤ 45) (hb : 4 ≤ (bucket15 ell).val) :
    ell = bucketMax15 (bucket15 ell) :=
  bucket15_exact_ge4_fin ⟨ell, by omega⟩ h1 hb

theorem bucketMin15_mono :
    ∀ b : Fin 14,
      (b.val = 13 → bucketMin15 b = 45) ∧
      (2 ≤ b.val → 5 ≤ bucketMin15 b) ∧
      (b.val = 6 → bucketMin15 b = 38 ∧ bucketMax15 b = 38) ∧
      (8 ≤ b.val → 40 ≤ bucketMin15 b) ∧
      (9 ≤ b.val → 41 ≤ bucketMin15 b) ∧
      (10 ≤ b.val → 42 ≤ bucketMin15 b) ∧
      (b.val = 11 → bucketMin15 b = 43 ∧ bucketMax15 b = 43) := by decide

def step15B (u : Fin 109) (b : Fin 14) : Option (Fin 109) :=
  match b.val with
  | 0 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => some ⟨3, by omega⟩
    | _ => none
  | 1 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => some ⟨3, by omega⟩
    | _ => none
  | 2 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => some ⟨3, by omega⟩
    | _ => none
  | 3 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => some ⟨4, by omega⟩
    | _ => none
  | 4 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => some ⟨5, by omega⟩
    | _ => none
  | 5 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 35 | 36 | 37 | 38 | 39 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 50 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 60 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 70 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 80 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 90 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 100 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => some ⟨6, by omega⟩
    | 33 | 34 | 40 | 49 | 59 | 69 | 79 | 89 | 99 => some ⟨35, by omega⟩
    | 51 => some ⟨52, by omega⟩
    | 61 => some ⟨62, by omega⟩
    | 71 => some ⟨72, by omega⟩
    | 81 => some ⟨82, by omega⟩
    | 91 => some ⟨92, by omega⟩
    | 101 => some ⟨102, by omega⟩
    | _ => none
  | 6 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 18 | 20 | 21 | 22 | 26 | 27 | 28 | 31 | 32 | 35 | 36 | 37 | 42 | 43 | 44 | 46 | 48 | 50 | 52 | 54 | 56 | 58 | 60 | 62 | 64 | 66 | 68 | 70 | 72 | 74 | 76 | 78 | 80 | 82 | 84 | 86 | 88 | 90 | 92 | 94 | 96 | 98 | 100 | 102 | 104 | 106 | 108 => some ⟨7, by omega⟩
    | 12 => some ⟨20, by omega⟩
    | 16 => some ⟨21, by omega⟩
    | 17 => some ⟨22, by omega⟩
    | 23 => some ⟨26, by omega⟩
    | 24 => some ⟨27, by omega⟩
    | 25 => some ⟨28, by omega⟩
    | 29 => some ⟨31, by omega⟩
    | 30 => some ⟨32, by omega⟩
    | 33 => some ⟨36, by omega⟩
    | 34 => some ⟨37, by omega⟩
    | 38 => some ⟨42, by omega⟩
    | 39 => some ⟨43, by omega⟩
    | 40 | 51 | 61 | 71 | 81 | 91 | 101 => some ⟨44, by omega⟩
    | 45 => some ⟨46, by omega⟩
    | 47 => some ⟨48, by omega⟩
    | 49 => some ⟨50, by omega⟩
    | 53 => some ⟨54, by omega⟩
    | 55 => some ⟨56, by omega⟩
    | 57 => some ⟨58, by omega⟩
    | 59 => some ⟨60, by omega⟩
    | 63 => some ⟨64, by omega⟩
    | 65 => some ⟨66, by omega⟩
    | 67 => some ⟨68, by omega⟩
    | 69 => some ⟨70, by omega⟩
    | 73 => some ⟨74, by omega⟩
    | 75 => some ⟨76, by omega⟩
    | 77 => some ⟨78, by omega⟩
    | 79 => some ⟨80, by omega⟩
    | 83 => some ⟨84, by omega⟩
    | 85 => some ⟨86, by omega⟩
    | 87 => some ⟨88, by omega⟩
    | 89 => some ⟨90, by omega⟩
    | 93 => some ⟨94, by omega⟩
    | 95 => some ⟨96, by omega⟩
    | 97 => some ⟨98, by omega⟩
    | 99 => some ⟨100, by omega⟩
    | 103 => some ⟨104, by omega⟩
    | 105 => some ⟨106, by omega⟩
    | 107 => some ⟨108, by omega⟩
    | _ => none
  | 7 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 18 | 20 | 21 | 22 | 26 | 27 | 28 | 31 | 32 | 35 | 36 | 37 | 42 | 43 | 44 | 46 | 48 | 50 | 52 | 54 | 56 | 58 | 60 | 62 | 64 | 66 | 68 | 70 | 72 | 74 | 76 | 78 | 80 | 82 | 84 | 86 | 88 | 90 | 92 | 94 | 96 | 98 | 100 | 102 | 104 | 106 | 108 => some ⟨8, by omega⟩
    | 10 => some ⟨18, by omega⟩
    | 11 | 12 | 13 | 14 | 16 | 17 | 23 | 24 | 25 | 29 | 30 | 33 | 34 | 38 | 39 | 40 | 41 | 45 | 47 | 49 | 51 | 53 | 55 | 57 | 59 | 61 | 63 | 65 | 67 | 69 | 71 | 73 | 75 | 77 | 79 | 81 | 83 | 85 | 87 | 89 | 91 | 93 | 95 | 97 | 99 | 101 | 103 | 105 | 107 => some ⟨19, by omega⟩
    | _ => none
  | 8 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 18 | 20 | 21 | 22 | 26 | 27 | 28 | 31 | 32 | 35 | 36 | 37 | 42 | 43 | 44 | 46 | 48 | 50 | 52 | 54 | 56 | 58 | 60 | 62 | 64 | 66 | 68 | 70 | 72 | 74 | 76 | 78 | 80 | 82 | 84 | 86 | 88 | 90 | 92 | 94 | 96 | 98 | 100 | 102 | 104 | 106 | 108 => some ⟨9, by omega⟩
    | _ => none
  | 9 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 18 | 20 | 21 | 22 | 26 | 27 | 28 | 31 | 32 | 35 | 36 | 37 | 42 | 43 | 44 | 46 | 48 | 50 | 52 | 54 | 56 | 58 | 60 | 62 | 64 | 66 | 68 | 70 | 72 | 74 | 76 | 78 | 80 | 82 | 84 | 86 | 88 | 90 | 92 | 94 | 96 | 98 | 100 | 102 | 104 | 106 | 108 => some ⟨10, by omega⟩
    | _ => none
  | 10 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 8 | 35 | 52 | 62 | 72 | 82 | 92 | 102 => some ⟨11, by omega⟩
    | 7 | 20 | 21 | 22 | 26 | 27 | 28 | 31 | 32 | 42 | 43 | 46 | 48 | 54 | 56 | 58 | 64 | 66 | 68 | 74 | 76 | 78 | 84 | 86 | 88 | 94 | 96 | 98 | 104 | 106 | 108 => some ⟨16, by omega⟩
    | 36 | 50 | 60 | 70 | 80 | 90 | 100 => some ⟨39, by omega⟩
    | 37 => some ⟨41, by omega⟩
    | _ => none
  | 11 =>
    match u.val with
    | 2 | 3 | 4 | 5 | 6 | 8 => some ⟨12, by omega⟩
    | 7 => some ⟨17, by omega⟩
    | 20 => some ⟨23, by omega⟩
    | 21 => some ⟨24, by omega⟩
    | 22 => some ⟨25, by omega⟩
    | 26 => some ⟨29, by omega⟩
    | 28 => some ⟨30, by omega⟩
    | 31 => some ⟨33, by omega⟩
    | 32 => some ⟨34, by omega⟩
    | 35 => some ⟨38, by omega⟩
    | 36 | 37 => some ⟨40, by omega⟩
    | 42 => some ⟨45, by omega⟩
    | 46 => some ⟨47, by omega⟩
    | 48 => some ⟨49, by omega⟩
    | 50 => some ⟨51, by omega⟩
    | 52 => some ⟨53, by omega⟩
    | 54 => some ⟨55, by omega⟩
    | 56 => some ⟨57, by omega⟩
    | 58 => some ⟨59, by omega⟩
    | 60 => some ⟨61, by omega⟩
    | 62 => some ⟨63, by omega⟩
    | 64 => some ⟨65, by omega⟩
    | 66 => some ⟨67, by omega⟩
    | 68 => some ⟨69, by omega⟩
    | 70 => some ⟨71, by omega⟩
    | 72 => some ⟨73, by omega⟩
    | 74 => some ⟨75, by omega⟩
    | 76 => some ⟨77, by omega⟩
    | 78 => some ⟨79, by omega⟩
    | 80 => some ⟨81, by omega⟩
    | 82 => some ⟨83, by omega⟩
    | 84 => some ⟨85, by omega⟩
    | 86 => some ⟨87, by omega⟩
    | 88 => some ⟨89, by omega⟩
    | 90 => some ⟨91, by omega⟩
    | 92 => some ⟨93, by omega⟩
    | 94 => some ⟨95, by omega⟩
    | 96 => some ⟨97, by omega⟩
    | 98 => some ⟨99, by omega⟩
    | 100 => some ⟨101, by omega⟩
    | 102 => some ⟨103, by omega⟩
    | 104 => some ⟨105, by omega⟩
    | 106 => some ⟨107, by omega⟩
    | _ => none
  | 12 =>
    match u.val with
    | 2 | 3 => some ⟨13, by omega⟩
    | 4 | 5 | 6 | 7 | 8 | 20 | 21 | 22 | 26 | 27 | 28 | 31 | 32 | 35 | 36 | 37 | 42 | 43 | 46 | 48 | 50 | 52 | 54 | 56 | 58 | 60 | 62 | 64 | 66 | 68 | 70 | 72 | 74 | 76 | 78 | 80 | 82 | 84 | 86 | 88 | 90 | 92 | 94 | 96 | 98 | 100 | 102 | 104 | 106 | 108 => some ⟨15, by omega⟩
    | _ => none
  | 13 =>
    match u.val with
    | 2 => some ⟨14, by omega⟩
    | _ => none
  | _ => none

theorem psi15_le_397 : ∀ u : Fin 109, psi15 u ≤ 397 := by decide

theorem step15B_bellman_b :
    ∀ u : Fin 109, ∀ b : Fin 14,
      (!decide (2 ≤ u.val) ||
        match step15B u b with
        | none => true
        | some v => decide (58 * bucketMax15 b + psi15 v ≤ 2343 + psi15 u)) = true := by decide

theorem step15B_bellman (u : Fin 109) (hu : 2 ≤ u.val) (b : Fin 14) :
    match step15B u b with
    | none => True
    | some v => 58 * bucketMax15 b + psi15 v ≤ 2343 + psi15 u := by
  have h := step15B_bellman_b u b
  simp only [hu, decide_true, Bool.not_true, Bool.false_or] at h
  cases hs : step15B u b with
  | none => trivial
  | some v => rw [hs] at h; exact of_decide_eq_true h

theorem step15B_inv_b :
    ∀ u : Fin 109, ∀ b : Fin 14,
      (!decide (2 ≤ u.val) ||
        match step15B u b with
        | none => true
        | some v =>
            decide (3 ≤ v.val) &&
            (decide (sufPat15 v = []) || (decide (4 ≤ b.val) && isSuffixB (sufPat15 v) (sufPat15 u ++ [bucketMax15 b]))) &&
            decide (lastMin15 v ≤ bucketMin15 b) &&
            decide (isEq41_15 v = true → b.val = 9) &&
            decide (flg15 v = 0 ∨
              (flg15 v = 1 ∧ b.val = 12 ∧ 6 ≤ lastMin15 u) ∨
              (flg15 v = 2 ∧ b.val = 7 ∧ 42 ≤ lastMin15 u) ∨
              (flg15 v = 3 ∧ b.val = 7 ∧ isEq41_15 u = true))) = true := by decide

theorem step15B_none_iff :
    ∀ u : Fin 109, 2 ≤ u.val → ∀ b : Fin 14,
      step15B u b = none →
        (b.val = 13 ∧ 3 ≤ u.val) ∨
        (flg15 u = 2) ∨
        (flg15 u = 1 ∧ 2 ≤ b.val) ∨
        (flg15 u = 3 ∧ 10 ≤ b.val) ∨
        (40 ≤ lastMin15 u ∧ 9 ≤ b.val) ∨
        (41 ≤ lastMin15 u ∧ 8 ≤ b.val) ∨
        (u.val = 27 ∧ b.val = 11) ∨
        (u.val = 41 ∧ b.val = 6) ∨
        (u.val = 43 ∧ b.val = 11) ∨
        (u.val = 44 ∧ 10 ≤ b.val) ∨
        (u.val = 108 ∧ b.val = 11) := by decide

def stateHistInv15 (u : Fin 109) (hist : List ℕ) : Prop :=
  2 ≤ u.val ∧
  (sufPat15 u) <:+ hist ∧
  (3 ≤ u.val → hist ≠ []) ∧
  (1 ≤ lastMin15 u → ∃ pre ℓ, lastMin15 u ≤ ℓ ∧ hist = pre ++ [ℓ]) ∧
  (isEq41_15 u = true → ∃ pre, hist = pre ++ [41]) ∧
  (flg15 u = 1 → ∃ pre x, 6 ≤ x ∧ hist = pre ++ [x, 44]) ∧
  (flg15 u = 2 → ∃ pre x, 42 ≤ x ∧ hist = pre ++ [x, 39]) ∧
  (flg15 u = 3 → ∃ pre, hist = pre ++ [41, 39])

theorem stateHistInv15_init : stateHistInv15 ⟨2, by omega⟩ [] := by
  refine ⟨by decide, by simp [sufPat15], fun h => absurd h (by decide),
    fun h => by simp [lastMin15] at h,
    fun h => by simp [isEq41_15] at h,
    fun h => by simp [flg15] at h,
    fun h => by simp [flg15] at h,
    fun h => by simp [flg15] at h⟩

theorem stateHistInv15_step {u v : Fin 109} {hist : List ℕ} {ell : ℕ}
    (hinv : stateHistInv15 u hist) (h1 : 1 ≤ ell) (h45 : ell ≤ 45)
    (hstep : step15B u (bucket15 ell) = some v) :
    stateHistInv15 v (hist ++ [ell]) := by
  have hb := step15B_inv_b u (bucket15 ell)
  simp only [hinv.1, decide_true, Bool.not_true, Bool.false_or, hstep,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hv3, hsuf⟩, hlm⟩, heq41⟩, hflg⟩ := hb
  have hbd := bucket15_bounds h1 h45
  refine ⟨by omega, ?_, fun _ => by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hsuf with hnil | ⟨hb4, hsufB⟩
    · rw [hnil]; exact List.nil_suffix
    · have hell_eq := bucket15_exact_ge4 h1 h45 hb4
      have hsp := isSuffixB_spec hsufB
      rw [← hell_eq] at hsp
      obtain ⟨p1, hp1⟩ := hsp
      obtain ⟨p2, hp2⟩ := hinv.2.1
      exact ⟨p2 ++ p1, by rw [List.append_assoc, hp1, ← List.append_assoc, hp2]⟩
  · intro _; exact ⟨hist, ell, by omega, rfl⟩
  · intro hv41
    have hb9 := heq41 hv41
    have hell_eq := bucket15_exact_ge4 h1 h45 (by omega)
    have h41 : ell = 41 := by rw [hell_eq]; unfold bucketMax15; rw [hb9]; rfl
    exact ⟨hist, by rw [h41]⟩
  · intro hfv1
    rcases hflg with h0 | ⟨_, hb12, hlm6⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ <;> try omega
    have hell_eq := bucket15_exact_ge4 h1 h45 (by omega)
    have h44 : ell = 44 := by rw [hell_eq]; unfold bucketMax15; rw [hb12]; rfl
    obtain ⟨pre, x, hx, rfl⟩ := hinv.2.2.2.1 (by omega)
    exact ⟨pre, x, by omega, by rw [h44]; simp [List.append_assoc]⟩
  · intro hfv2
    rcases hflg with h0 | ⟨h1', _⟩ | ⟨_, hb7, hlm42⟩ | ⟨h3, _⟩ <;> try omega
    have hell_eq := bucket15_exact_ge4 h1 h45 (by omega)
    have h39 : ell = 39 := by rw [hell_eq]; unfold bucketMax15; rw [hb7]; rfl
    obtain ⟨pre, x, hx, rfl⟩ := hinv.2.2.2.1 (by omega)
    exact ⟨pre, x, by omega, by rw [h39]; simp [List.append_assoc]⟩
  · intro hfv3
    rcases hflg with h0 | ⟨h1', _⟩ | ⟨h2, _⟩ | ⟨_, hb7, hu41⟩ <;> try omega
    have hell_eq := bucket15_exact_ge4 h1 h45 (by omega)
    have h39 : ell = 39 := by rw [hell_eq]; unfold bucketMax15; rw [hb7]; rfl
    obtain ⟨pre, rfl⟩ := hinv.2.2.2.2.1 hu41
    exact ⟨pre, by rw [h39]; simp [List.append_assoc]⟩

/-! ### Score Accounting & Window-Induction Proof of `HStatement 15 58 53000 2343` -/

def score15 (ds : List ℕ) : ℤ := 4686 * (ds.length : ℤ) - 28058 * (ds.sum : ℤ)

theorem score15_append (a b : List ℕ) : score15 (a ++ b) = score15 a + score15 b := by
  unfold score15; simp only [List.length_append, List.sum_append]; push_cast; ring

theorem score15_zeros (n : ℕ) : score15 (List.replicate n 0) = 4686 * (n : ℤ) := by
  unfold score15; simp

theorem windowBound15_iff (ds : List ℕ) :
    ChainC.WindowBound 15 58 53000 2343 ds ↔ score15 ds + 51546 ≤ 53000 := by
  unfold ChainC.WindowBound score15
  omega

private theorem mem_takeWhile_pred15 {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      rcases List.mem_cons.mp hx with rfl | ht
      · exact hpa
      · exact ih ht
    · simp at hx

private theorem split_nonzero_zero15 :
    ∀ (ds : List ℕ), (∃ x rest, ds = x :: rest ∧ 0 < x) →
      ∃ B Z rest : List ℕ,
        ds = B ++ Z ++ rest ∧ B ≠ [] ∧ (∀ a ∈ B, 0 < a) ∧ (∀ z ∈ Z, z = 0) ∧
        (Z = [] → rest = []) ∧ (rest = [] ∨ ∃ y t, rest = y :: t ∧ 0 < y)
  | [], ⟨_, _, h, _⟩ => by cases h
  | x :: t, ⟨_, _, heq, hx⟩ => by
    have hx' : 0 < x := by have := congrArg List.head? heq; simp at this; subst this; exact hx
    let B := (x :: t).takeWhile (fun a => decide (0 < a))
    let rest1 := (x :: t).dropWhile (fun a => decide (0 < a))
    let Z := rest1.takeWhile (fun a => decide (a = 0))
    let rest2 := rest1.dropWhile (fun a => decide (a = 0))
    have hrest1_eq : rest1 = Z ++ rest2 := (List.takeWhile_append_dropWhile (l := rest1)).symm
    have hrest1_head : ∀ hne : rest1 ≠ [], rest1.head hne = 0 := by
      intro hne; have hh := List.head_dropWhile_not (p := fun a => decide (0 < a)) (l := x :: t) hne; simp at hh; omega
    refine ⟨B, Z, rest2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [B, Z, rest2, rest1, List.append_assoc, List.takeWhile_append_dropWhile]
    · simp [B, hx']
    · intro a ha; simpa using mem_takeWhile_pred15 ha
    · intro z hz; simpa using mem_takeWhile_pred15 hz
    · intro hZe
      cases h1 : rest1 with
      | nil => exact (List.append_eq_nil_iff.mp (by rw [← hrest1_eq, h1])).2
      | cons a l' =>
        have ha0 : a = 0 := by simpa [h1] using hrest1_head (by rw [h1]; exact List.cons_ne_nil _ _)
        have hZne : Z ≠ [] := by change rest1.takeWhile (fun a => decide (a = 0)) ≠ []; rw [h1, List.takeWhile_cons]; simp [ha0]
        exact absurd hZe hZne
    · cases h : rest2 with
      | nil => left; rfl
      | cons y t' =>
        right; refine ⟨y, t', rfl, ?_⟩
        have hne : rest1.dropWhile (fun a => decide (a = 0)) ≠ [] := by change rest2 ≠ []; rw [h]; exact List.cons_ne_nil _ _
        have hhead := List.head_dropWhile_not (p := fun a => decide (a = 0)) (l := rest1) hne
        have hy_eq : (rest1.dropWhile (fun a => decide (a = 0))).head hne = y := by
          have : rest1.dropWhile (fun a => decide (a = 0)) = y :: t' := h; simp [this]
        rw [hy_eq] at hhead; simp at hhead; omega

private theorem isWindow_rest_of_split15 {ds B Z rest : List ℕ} {y : ℕ} {rt : List ℕ}
    (hw : ChainC.IsWindow ds) (hds : ds = B ++ Z ++ rest)
    (hZ0 : ∀ z ∈ Z, z = 0) (hZne : Z ≠ []) (hr : rest = y :: rt) (hy : 0 < y) :
    ChainC.IsWindow rest := by
  refine ⟨⟨y, rt, hr, hy⟩, ?_, ?_⟩
  · obtain ⟨w, last, hl, hlp⟩ := hw.last_partial
    obtain ⟨ri, rl, hrl⟩ := ChainC.nil_or_concat rest |>.resolve_left (by rw [hr]; exact List.cons_ne_nil _ _)
    refine ⟨ri, rl, hrl, ?_⟩
    rw [hds, hrl] at hl
    have := ChainC.last_eq_of_concat_eq (show (B ++ Z ++ ri) ++ [rl] = w ++ [last] by simpa [List.append_assoc] using hl)
    omega
  · intro pre blk post hsp hblk_ne hblk_pos hpre hpost
    apply hw.excess (B ++ Z ++ pre) blk post (by rw [hds, hsp]; simp [List.append_assoc]) hblk_ne hblk_pos
    · rcases hpre with rfl | ⟨p', hp'⟩
      · right; obtain ⟨z0, Zt, hZeq⟩ := ChainC.nil_or_concat Z |>.resolve_left hZne
        refine ⟨B ++ z0, by rw [hZeq]; simp [List.append_assoc, hZ0 Zt (by rw [hZeq]; simp)]⟩
      · right; refine ⟨B ++ Z ++ p', by rw [hp']; simp [List.append_assoc]⟩
    · exact hpost

private theorem score15_block_le {B : List ℕ} (hB : ∀ a ∈ B, 0 < a) :
    score15 B ≤ -23372 * (B.sum : ℤ) := by
  have hlen : (B.length : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast ChainC.length_le_sum_of_pos B hB
  unfold score15; linarith

private theorem block_sum_eq_two15 {B : List ℕ} (hB : ∀ a ∈ B, 0 < a) (hs : B.sum = 2) :
    B = [2] ∨ B = [1, 1] := by
  match B with
  | [] => simp at hs
  | [a] => left; simp at hs; rw [hs]
  | [a, b] =>
    have ha := hB a (by simp)
    have hb := hB b (by simp)
    simp at hs
    right
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1; subst hb1; rfl
  | a :: b :: c :: t =>
    have ha := hB a (by simp); have hb := hB b (by simp); have hc := hB c (by simp); simp at hs; omega

theorem mc15_piece_len {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    {i : ℕ} (hi : i < L.length) :
    (L[i]'hi).length = 14 - (modelDeficits 15 L)[i]'(by simp [modelDeficits, hi]) := by
  have hle := hL.size_le _ (List.getElem_mem hi); simp only [modelDeficits, List.getElem_map]; omega

theorem windowBound_15_58_53000_2343_of_run
    {L : List (List (Vtx 15))} (hL : IsModelChain 15 L)
    (hrun : ∀ (pre Z : List ℕ) (y : ℕ) (post : List ℕ),
      modelDeficits 15 L = pre ++ Z ++ y :: post →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 12)
    (hwin : ChainC.IsWindow (modelDeficits 15 L)) :
    ChainC.WindowBound 15 58 53000 2343 (modelDeficits 15 L) := by
  rw [windowBound15_iff]
  suffices hmain :
      ∀ (rem : ℕ) (idx base : ℕ) (u : Fin 109) (hist : List ℕ) (t : ℕ) (sc : ℤ),
        (L.length - idx ≤ rem) →
        idx < L.length →
        stateHistInv15 u hist →
        sc + 2 * (psi15 u : ℤ) ≤ 794 →
        base + toksLen15 hist + 12 * t = idx →
        IsToksAt15 L base hist →
        IsZeroCells15 L (base + toksLen15 hist) t →
        t ≤ 44 →
        ChainC.IsWindow ((modelDeficits 15 L).drop idx) →
        sc + 116 * (t : ℤ) + score15 ((modelDeficits 15 L).drop idx) + 51546 ≤ 53000 by
    have hpos : 0 < L.length := by
      obtain ⟨x, rest, hx, _⟩ := hwin.first_partial
      have : (modelDeficits 15 L).length = L.length := by simp [modelDeficits]
      rw [hx] at this; simp at this; omega
    have h0 := hmain L.length 0 0 ⟨2, by omega⟩ [] 0 0 (by omega) hpos
      stateHistInv15_init (by simp [psi15]) (by simp [toksLen15]) trivial
      (fun s hs => by omega) (by omega) (by simpa using hwin)
    simpa using h0
  intro rem
  induction rem with
  | zero => intro idx _ _ _ _ _ hle hlt; omega
  | succ rem ih =>
    intro idx base u hist t sc hrem hlt hinv hsc hpos htoks hzc ht44 hw
    set ds := (modelDeficits 15 L).drop idx with hds_def
    obtain ⟨B, Z, rest, hds_eq, hBne, hBpos, hZ0, hZ_eq_nil, hrest⟩ := split_nonzero_zero15 ds hw.first_partial
    have hBsum_ge2 : 2 ≤ B.sum := by
      obtain ⟨x, hxB, hx2⟩ := hw.excess [] B (Z ++ rest) (by simpa using hds_eq) hBne hBpos (Or.inl rfl) (by
        cases hZ : Z with
        | nil => left; simp [hZ_eq_nil hZ]
        | cons z zs => right; exact ⟨zs ++ rest, by simp [hZ0 z (by rw [hZ]; exact List.mem_cons_self)]⟩)
      exact le_trans hx2 (List.single_le_sum (fun _ _ => Nat.zero_le _) x hxB)
    have hscore_split : score15 ds = score15 B + score15 Z + score15 rest := by
      rw [hds_eq, score15_append, score15_append]
    have hsc_le : sc ≤ 794 := by have := Int.natCast_nonneg (psi15 u); linarith
    have hlen_d : (modelDeficits 15 L).length = L.length := by simp [modelDeficits]
    have hds_get : ∀ m (hm : m < ds.length),
        idx + m < L.length ∧
        (L[idx + m]'(by rw [hds_def, List.length_drop, hlen_d] at hm; omega)).length = 14 - ds[m]'hm := by
      intro m hm
      have hidx_m : idx + m < L.length := by rw [hds_def, List.length_drop, hlen_d] at hm; omega
      refine ⟨hidx_m, ?_⟩
      have hget := mc15_piece_len hL hidx_m
      have heq : ds[m]'hm = (modelDeficits 15 L)[idx + m]'(by omega) := by simp [hds_def]
      rw [heq]; exact hget
    have hrun_ds : ∀ (pre Z_any : List ℕ) (y_any : ℕ) (post : List ℕ),
        ds = pre ++ Z_any ++ y_any :: post → (∀ z ∈ Z_any, z = 0) → 0 < y_any → Z_any.length ≤ 12 := by
      intro pre Z_any y_any post hsp hZa hy
      have htd : modelDeficits 15 L = (modelDeficits 15 L).take idx ++ ds := (List.take_append_drop idx _).symm
      exact hrun ((modelDeficits 15 L).take idx ++ pre) Z_any y_any post (by rw [hsp] at htd; simpa only [List.append_assoc] using htd) hZa hy
    have hpair_reset : ∀ (next_idx : ℕ),
        next_idx = idx + B.length + Z.length →
        (modelDeficits 15 L).drop next_idx = rest →
        ChainC.IsWindow rest →
        (∃ y rt, rest = y :: rt ∧ 3 ≤ y) →
        sc + 116 * (t : ℤ) + score15 B + score15 Z ≤ 11000 →
        sc + 116 * (t : ℤ) + score15 ds + 51546 ≤ 53000 := by
      intro next_idx hni hre hrw ⟨y, rt, hr_c, hy3⟩ hpre_le
      obtain ⟨B2, Z2, rest2, hr_eq, hB2ne, hB2pos, hZ20, hZ2_nil_imp, hrest2⟩ :=
        split_nonzero_zero15 rest ⟨y, rt, hr_c, by omega⟩
      have hB2sum : 3 ≤ B2.sum := by
        have hy_mem : y ∈ B2 := by
          cases hB2 : B2 with
          | nil => exact absurd hB2 hB2ne
          | cons b bt => have := congrArg List.head? hr_eq; simp [hr_c, hB2] at this; rw [this]; simp
        exact le_trans hy3 (List.single_le_sum (fun _ _ => Nat.zero_le _) y hy_mem)
      have hB2sc : score15 B2 ≤ -70116 := by
        have h1 := score15_block_le hB2pos; have h2 : (3 : ℤ) ≤ (B2.sum : ℤ) := by exact_mod_cast hB2sum
        linarith
      have hrsc : score15 rest = score15 B2 + score15 Z2 + score15 rest2 := by
        rw [hr_eq, score15_append, score15_append]
      rcases hrest2 with rfl | ⟨y2, rt2, hrest2_eq, hy2⟩
      · have hZ2_nil : Z2 = [] := by
          cases hZ2 : Z2 with
          | nil => rfl
          | cons z zs =>
            exfalso; obtain ⟨wi, wl, hwl, hwlpos⟩ := hrw.last_partial
            have h1 : (B2 ++ Z2) = wi ++ [wl] := by simpa [hr_eq] using hwl
            obtain ⟨zi, zlast, hzlast⟩ := ChainC.nil_or_concat Z2 |>.resolve_left (by rw [hZ2]; exact List.cons_ne_nil _ _)
            have hz0 : zlast = 0 := hZ20 zlast (by rw [hzlast]; simp)
            have := ChainC.last_eq_of_concat_eq (show (B2 ++ zi) ++ [zlast] = wi ++ [wl] by rw [hzlast] at h1; simpa [List.append_assoc] using h1)
            omega
        have hnil : score15 [] = 0 := rfl
        rw [hscore_split, hrsc, hZ2_nil, hnil]; linarith
      · have hZ2_ne : Z2 ≠ [] := fun h => by have := hZ2_nil_imp h; rw [hrest2_eq] at this; cases this
        have hZ2len : Z2.length ≤ 12 := hrun_ds (B ++ Z ++ B2) Z2 y2 rt2
          (by rw [hds_eq, hr_eq, hrest2_eq]; simp [List.append_assoc]) hZ20 hy2
        have hZ2sc : score15 Z2 ≤ 56232 := by
          have h1 : Z2 = List.replicate Z2.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hZ20⟩
          have h2 : (Z2.length : ℤ) ≤ 12 := by exact_mod_cast hZ2len
          rw [h1, score15_zeros]; linarith
        have hrest2_win := isWindow_rest_of_split15 hrw hr_eq hZ20 hZ2_ne hrest2_eq hy2
        let next2 := next_idx + B2.length + Z2.length
        have hdrop2 : (modelDeficits 15 L).drop next2 = rest2 := by
          have : rest.drop (B2.length + Z2.length) = rest2 := by
            rw [hr_eq, show B2.length + Z2.length = (B2 ++ Z2).length by simp, List.drop_left]
          rw [← this, ← hre, List.drop_drop]; congr 1; omega
        have hnext2_lt : next2 < L.length := by
          have hne : rest2 ≠ [] := by rw [hrest2_eq]; exact List.cons_ne_nil _ _
          have : 0 < ((modelDeficits 15 L).drop next2).length := by rw [hdrop2]; exact List.length_pos_iff.mpr hne
          rw [List.length_drop, hlen_d] at this; omega
        have hstep_pos : 0 < B.length := List.length_pos_iff.mpr hBne
        have hstep2_pos : 0 < B2.length := List.length_pos_iff.mpr hB2ne
        have hih := ih next2 next2 ⟨2, by omega⟩ [] 0 0 (by omega) hnext2_lt
          stateHistInv15_init (by simp [psi15]) (by simp [toksLen15]) trivial
          (fun s hs => by omega) (by omega) (by rw [hdrop2]; exact hrest2_win)
        rw [hdrop2] at hih; simp only [Nat.cast_zero, mul_zero, zero_add] at hih
        rw [hscore_split, hrsc]; linarith
    rcases hrest with rfl | ⟨y, rt, hrest_eq, hy⟩
    · have hZ_nil : Z = [] := by
        cases hZ : Z with
        | nil => rfl
        | cons z zs =>
          exfalso; obtain ⟨wi, wl, hwl, hwlpos⟩ := hw.last_partial
          have h1 : B ++ Z = wi ++ [wl] := by simpa [hds_eq] using hwl
          obtain ⟨zi, zlast, hzlast⟩ := ChainC.nil_or_concat Z |>.resolve_left (by rw [hZ]; exact List.cons_ne_nil _ _)
          have hz0 : zlast = 0 := hZ0 zlast (by rw [hzlast]; simp)
          have := ChainC.last_eq_of_concat_eq (show (B ++ zi) ++ [zlast] = wi ++ [wl] by rw [hzlast] at h1; simpa [List.append_assoc] using h1)
          omega
      have hBsc : score15 B ≤ -46744 := by
        have h1 := score15_block_le hBpos; have h2 : (2 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hBsum_ge2
        linarith
      have htZ : (t : ℤ) ≤ 44 := by exact_mod_cast ht44
      have hnil : score15 [] = 0 := rfl
      rw [hscore_split, hZ_nil, hnil]; linarith
    · have hZ_ne : Z ≠ [] := fun h => by have := hZ_eq_nil h; rw [hrest_eq] at this; cases this
      have hZlen : Z.length ≤ 12 := hrun_ds B Z y rt (by rw [hds_eq, hrest_eq]) hZ0 hy
      have hZeq_rep : Z = List.replicate Z.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hZ0⟩
      have hZsc : score15 Z = 4686 * (Z.length : ℤ) := by
        conv_lhs => rw [hZeq_rep]
        rw [score15_zeros]
      have hrest_win := isWindow_rest_of_split15 hw hds_eq hZ0 hZ_ne hrest_eq hy
      let next_idx := idx + B.length + Z.length
      have hdrop_next : (modelDeficits 15 L).drop next_idx = rest := by
        have : ds.drop (B.length + Z.length) = rest := by
          rw [hds_eq, show B.length + Z.length = (B ++ Z).length by simp, List.drop_left]
        rw [← this, hds_def, List.drop_drop]; congr 1; omega
      have hnext_lt : next_idx < L.length := by
        have hne : rest ≠ [] := by rw [hrest_eq]; exact List.cons_ne_nil _ _
        have : 0 < ((modelDeficits 15 L).drop next_idx).length := by rw [hdrop_next]; exact List.length_pos_iff.mpr hne
        rw [List.length_drop, hlen_d] at this; omega
      have hBpos_len : 0 < B.length := List.length_pos_iff.mpr hBne
      have hreset_now : sc + 116 * (t : ℤ) + score15 B + score15 Z ≤ 0 →
          sc + 116 * (t : ℤ) + score15 ds + 51546 ≤ 53000 := by
        intro hle0
        have hih := ih next_idx next_idx ⟨2, by omega⟩ [] 0 0 (by omega) hnext_lt
          stateHistInv15_init (by simp [psi15]) (by simp [toksLen15]) trivial
          (fun s hs => by omega) (by omega) (by rw [hdrop_next]; exact hrest_win)
        rw [hdrop_next] at hih; simp only [Nat.cast_zero, mul_zero, zero_add] at hih
        rw [hscore_split]; linarith
      by_cases hB3 : 3 ≤ B.sum
      · apply hreset_now
        have hBsc : score15 B ≤ -70116 := by
          have h1 := score15_block_le hBpos; have h2 : (3 : ℤ) ≤ (B.sum : ℤ) := by exact_mod_cast hB3
          linarith
        have hZle : (Z.length : ℤ) ≤ 12 := by exact_mod_cast hZlen
        have htZ : (t : ℤ) ≤ 44 := by exact_mod_cast ht44
        linarith
      · have hBsum2 : B.sum = 2 := by omega
        rcases block_sum_eq_two15 hBpos hBsum2 with hB_eq | hB_eq
        · have hBsc : score15 B = -51430 := by rw [hB_eq]; unfold score15; simp
          have hBlen1 : B.length = 1 := by rw [hB_eq]; rfl
          have htZ : (t : ℤ) ≤ 44 := by exact_mod_cast ht44
          by_cases hZle9 : Z.length ≤ 9
          · apply hreset_now
            have hZ9 : (Z.length : ℤ) ≤ 9 := by exact_mod_cast hZle9
            linarith
          · have hZ_cases : Z.length = 10 ∨ Z.length = 11 ∨ Z.length = 12 := by omega
            have hB_sz : (L[idx]'hlt).length = 12 := by
              have h := (hds_get 0 (by rw [hds_eq, hB_eq]; simp)).2
              have : ds[0]'(by rw [hds_eq, hB_eq]; simp) = 2 := by simp [hds_eq, hB_eq]
              rw [this] at h; simpa using h
            have hz_len : ∀ s (hs : s < Z.length),
                idx + 1 + s < L.length ∧ (L[idx + 1 + s]'(by
                  have hlt_ds : 1 + s < ds.length := by rw [hds_eq, hB_eq]; simp; omega
                  have := (hds_get (1 + s) hlt_ds).1; omega)).length = 14 := by
              intro s hs
              have hlt_ds : 1 + s < ds.length := by rw [hds_eq, hB_eq]; simp; omega
              have hg := hds_get (1 + s) hlt_ds
              refine ⟨by simpa [Nat.add_assoc] using hg.1, ?_⟩
              have hd0 : ds[1 + s]'hlt_ds = 0 := by
                have h1 : ds = 2 :: (Z ++ rest) := by rw [hds_eq, hB_eq]; simp
                have : ds[1 + s]'hlt_ds = Z[s]'hs := by
                  simp [h1, Nat.add_comm 1 s, List.getElem_append_left hs]
                rw [this]; exact hZ0 _ (List.getElem_mem hs)
              rw [hd0] at hg; simpa [Nat.add_assoc] using hg.2
            have hy_sz : (L[next_idx]'hnext_lt).length = 14 - y := by
              have hlt_ds : 1 + Z.length < ds.length := by rw [hds_eq, hB_eq, hrest_eq]; simp; omega
              have hg := hds_get (1 + Z.length) hlt_ds
              have hd_y : ds[1 + Z.length]'hlt_ds = y := by
                have h1 : ds = 2 :: (Z ++ y :: rt) := by rw [hds_eq, hB_eq, hrest_eq]; simp
                simp [h1, Nat.add_comm 1 Z.length, List.getElem_append_right]
              rw [hd_y] at hg; simpa [next_idx, hBlen1, Nat.add_assoc] using hg.2
            rcases hZ_cases with hZ10 | hZ11 | hZ12
            · -- `Z.length = 10` -> `1`-cell -> token `ell = t + 1` (`1 ≤ ell ≤ 45`)!
              let ell := t + 1
              have hell1 : 1 ≤ ell := by omega
              have hell45 : ell ≤ 45 := by omega
              cases hst : step15B u (bucket15 ell) with
              | some v =>
                have hbell := step15B_bellman u hinv.1 (bucket15 ell)
                rw [hst] at hbell
                have hbd := bucket15_bounds hell1 hell45
                have hbell_ell : 58 * ell + psi15 v ≤ 2343 + psi15 u := by omega
                have hbellZ : 116 * (ell : ℤ) + 2 * (psi15 v : ℤ) ≤ 4686 + 2 * (psi15 u : ℤ) := by
                  exact_mod_cast (by omega : 116 * ell + 2 * psi15 v ≤ 4686 + 2 * psi15 u)
                have hsc_new : (sc + 116 * (t : ℤ) + score15 B + score15 Z) + 2 * (psi15 v : ℤ) ≤ 794 := by
                  have htok_sc : 116 * (t : ℤ) + score15 B + score15 Z = 116 * (ell : ℤ) - 4686 := by
                    rw [hBsc, hZsc, hZ10]; push_cast [ell]; ring
                  linarith
                have htok_new : IsTokAt15 L (base + toksLen15 hist) ell := by
                  refine ⟨hell1, ?_, ?_, ?_, ?_⟩
                  · unfold tokLen15; omega
                  · simpa [ell] using hzc
                  · simpa [ell, hpos] using hB_sz
                  · intro s hs; simpa [ell, hpos, Nat.add_assoc] using (hz_len s (by omega)).2
                have htoks_new := isToksAt15_append htoks (show IsToksAt15 L (base + toksLen15 hist) [ell] from ⟨htok_new, trivial⟩)
                have hpos_new : base + toksLen15 (hist ++ [ell]) + 12 * 0 = next_idx := by
                  rw [toksLen15_append]; simp [toksLen15, tokLen15, next_idx, hBlen1, hZ10]; omega
                have hih := ih next_idx base v (hist ++ [ell]) 0
                  (sc + 116 * (t : ℤ) + score15 B + score15 Z) (by omega) hnext_lt
                  (stateHistInv15_step hinv hell1 hell45 hst) hsc_new hpos_new htoks_new
                  (fun s hs => by omega) (by omega) (by rw [hdrop_next]; exact hrest_win)
                rw [hdrop_next] at hih; simp only [Nat.cast_zero, mul_zero, add_zero] at hih
                rw [hscore_split]; linarith
              | none =>
                have hnone := step15B_none_iff u hinv.1 (bucket15 ell) hst
                have hbd := bucket15_bounds hell1 hell45
                have hbm := bucketMin15_mono (bucket15 ell)
                exfalso
                rcases hnone with ⟨hb13, hu3⟩ | hflg2 | ⟨hflg1, hb2⟩ | ⟨hflg3, hb10⟩ |
                    ⟨hlm40, hb9⟩ | ⟨hlm41, hb8⟩ | ⟨hu27, hb11⟩ | ⟨hu41, hb6⟩ | ⟨hu43, hb11⟩ |
                    ⟨hu44, hb10⟩ | ⟨hu108, hb11⟩
                · -- `B3`
                  have ht44_eq : t = 44 := by have := hbm.1 hb13; omega
                  obtain ⟨pre, lp, hhist_eq⟩ := ChainC.nil_or_concat hist |>.resolve_left (hinv.2.2.1 hu3)
                  have hsub := isToksAt15_right (by rwa [← hhist_eq] : IsToksAt15 L base (pre ++ [lp]))
                  have h1c := isTokAt15_tail (k := 1) (by omega) hsub.1.1 hsub.1
                  have hi_1c : base + toksLen15 pre + tokLen15 lp - 11 + 11 = base + toksLen15 hist := by
                    have h1 : 11 ≤ tokLen15 lp := by unfold tokLen15; have := hsub.1.1; omega
                    rw [hhist_eq, toksLen15_append]; simp [toksLen15]; omega
                  exact no_B3_15 hL (i := base + toksLen15 pre + tokLen15 lp - 11) (by omega)
                    (by simpa [tokLen15] using h1c)
                    (by rw [hi_1c]; exact fun s hs => hzc s (by omega))
                    (by simpa [show base + toksLen15 pre + tokLen15 lp - 11 + 539 = idx by omega] using hB_sz)
                    (by simpa [show base + toksLen15 pre + tokLen15 lp - 11 + 540 = idx + 1 + 0 by omega] using (hz_len 0 (by omega)).2)
                    (by simpa [show base + toksLen15 pre + tokLen15 lp - 11 + 541 = idx + 1 + 1 by omega] using (hz_len 1 (by omega)).2)
                · -- `3ch_42_39_1`
                  obtain ⟨pre, x, hx42, hhist_eq⟩ := hinv.2.2.2.2.2.2.1 hflg2
                  have hsub := isToksAt15_right (by rwa [← hhist_eq] : IsToksAt15 L base (pre ++ [x, 39]))
                  have hx_t := isTokAt15_tail (k := 42) (by omega) hx42 hsub.1
                  have hi_e : base + toksLen15 pre + tokLen15 x - tokLen15 42 + 970 = base + toksLen15 hist := by
                    have hxle : tokLen15 42 ≤ tokLen15 x := by unfold tokLen15; omega
                    have : toksLen15 [x, 39] = tokLen15 x + 467 := by simp [toksLen15, tokLen15]
                    rw [hhist_eq, toksLen15_append, this]; unfold tokLen15; omega
                  have hhts : IsToksAt15 L (base + toksLen15 pre + tokLen15 x - tokLen15 42) [42, 39] :=
                    ⟨hx_t, by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 42 + tokLen15 42 =
                      base + toksLen15 pre + tokLen15 x by unfold tokLen15; omega] using hsub.2⟩
                  by_cases ht0 : t = 0
                  · exact no_3ch_42_39_1 hL (i := base + toksLen15 pre + tokLen15 x - tokLen15 42) (by omega) hhts
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 42 + 970 = idx by omega] using hB_sz)
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 42 + 971 = idx + 1 + 0 by omega] using (hz_len 0 (by omega)).2)
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 42 + 972 = idx + 1 + 1 by omega] using (hz_len 1 (by omega)).2)
                  · have hc0 := hzc 0 (by omega)
                    exact no_3ch_42_39_1 hL (i := base + toksLen15 pre + tokLen15 x - tokLen15 42) (by omega) hhts
                      (by simpa [hi_e] using hc0.2.1)
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 42 + 971 = base + toksLen15 hist + 12 * 0 + 1 + 0 by omega] using hc0.2.2 0 (by omega))
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 42 + 972 = base + toksLen15 hist + 12 * 0 + 1 + 1 by omega] using hc0.2.2 1 (by omega))
                · -- `3ch_6_44_5`
                  have ht4 : 4 ≤ t := by have := hbm.2.1 hb2; omega
                  obtain ⟨pre, x, hx6, hhist_eq⟩ := hinv.2.2.2.2.2.1 hflg1
                  have hsub := isToksAt15_right (by rwa [← hhist_eq] : IsToksAt15 L base (pre ++ [x, 44]))
                  have hx_t := isTokAt15_tail (k := 6) (by omega) hx6 hsub.1
                  have hi_e : base + toksLen15 pre + tokLen15 x - tokLen15 6 + 598 = base + toksLen15 hist := by
                    have hxle : tokLen15 6 ≤ tokLen15 x := by unfold tokLen15; omega
                    have : toksLen15 [x, 44] = tokLen15 x + 527 := by simp [toksLen15, tokLen15]
                    rw [hhist_eq, toksLen15_append, this]; unfold tokLen15; omega
                  have hhts : IsToksAt15 L (base + toksLen15 pre + tokLen15 x - tokLen15 6) [6, 44] :=
                    ⟨hx_t, by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + tokLen15 6 =
                      base + toksLen15 pre + tokLen15 x by unfold tokLen15; omega] using hsub.2⟩
                  have hzc4 : IsZeroCells15 L (base + toksLen15 pre + tokLen15 x - tokLen15 6 + 598) 4 := by
                    rw [hi_e]; exact fun s hs => hzc s (by omega)
                  by_cases ht4eq : t = 4
                  · exact no_3ch_6_44_5 hL (i := base + toksLen15 pre + tokLen15 x - tokLen15 6) (by omega) hhts hzc4
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + 646 = idx by omega] using hB_sz)
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + 647 = idx + 1 + 0 by omega] using (hz_len 0 (by omega)).2)
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + 648 = idx + 1 + 1 by omega] using (hz_len 1 (by omega)).2)
                  · have hc4 := hzc 4 (by omega)
                    exact no_3ch_6_44_5 hL (i := base + toksLen15 pre + tokLen15 x - tokLen15 6) (by omega) hhts hzc4
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + 646 = base + toksLen15 hist + 12 * 4 by omega] using hc4.2.1)
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + 647 = base + toksLen15 hist + 12 * 4 + 1 + 0 by omega] using hc4.2.2 0 (by omega))
                      (by simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 6 + 648 = base + toksLen15 hist + 12 * 4 + 1 + 1 by omega] using hc4.2.2 1 (by omega))
                · -- `3ch_41_39_42`
                  have ht41 : 41 ≤ t := by have := hbm.2.2.2.2.2.1 hb10; omega
                  obtain ⟨pre, hhist_eq⟩ := hinv.2.2.2.2.2.2.2 hflg3
                  have hsub := isToksAt15_right (by rwa [← hhist_eq] : IsToksAt15 L base (pre ++ [41, 39]))
                  have hi_e : base + toksLen15 pre + 958 = base + toksLen15 hist := by
                    have : toksLen15 [41, 39] = 958 := by decide
                    rw [hhist_eq, toksLen15_append, this]; omega
                  have hzc41 : IsZeroCells15 L (base + toksLen15 pre + 958) 41 := by
                    rw [hi_e]; exact fun s hs => hzc s (by omega)
                  have h1450_len : (L[base + toksLen15 pre + 1450]'(by omega)).length = 12 := by
                    by_cases ht41eq : t = 41
                    · simpa [show base + toksLen15 pre + 1450 = idx by omega] using hB_sz
                    · simpa [show base + toksLen15 pre + 1450 = base + toksLen15 hist + 12 * 41 by omega] using (hzc 41 (by omega)).2.1
                  exact no_3ch_41_39_42 hL (i := base + toksLen15 pre) (by omega) hsub hzc41 h1450_len
                · -- `2ch_40_41`
                  have ht40 : 40 ≤ t := by have := hbm.2.2.2.2.1 hb9; omega
                  obtain ⟨pre, x, hx40, hhist_eq⟩ := hinv.2.2.2.1 (by omega)
                  have hsub := isToksAt15_right (by rwa [← hhist_eq] : IsToksAt15 L base (pre ++ [x]))
                  have hx_t := isTokAt15_tail (k := 40) (by omega) (by omega) hsub.1
                  have hi_e : base + toksLen15 pre + tokLen15 x - tokLen15 40 + 479 = base + toksLen15 hist := by
                    have hxle : tokLen15 40 ≤ tokLen15 x := by unfold tokLen15; omega
                    rw [hhist_eq, toksLen15_append]; simp [toksLen15, tokLen15]; omega
                  exact no_2ch_40_41 hL (i := base + toksLen15 pre + tokLen15 x - tokLen15 40) (by omega) hx_t
                    (by rw [hi_e]; exact fun s hs => hzc s (by omega))
                · -- `2ch_41_40`
                  have ht39 : 39 ≤ t := by have := hbm.2.2.2.1 hb8; omega
                  obtain ⟨pre, x, hx41, hhist_eq⟩ := hinv.2.2.2.1 (by omega)
                  have hsub := isToksAt15_right (by rwa [← hhist_eq] : IsToksAt15 L base (pre ++ [x]))
                  have hx_t := isTokAt15_tail (k := 41) (by omega) (by omega) hsub.1
                  have hi_e : base + toksLen15 pre + tokLen15 x - tokLen15 41 + 491 = base + toksLen15 hist := by
                    have hxle : tokLen15 41 ≤ tokLen15 x := by unfold tokLen15; omega
                    rw [hhist_eq, toksLen15_append]; simp [toksLen15, tokLen15]; omega
                  have hzc39 : IsZeroCells15 L (base + toksLen15 pre + tokLen15 x - tokLen15 41 + 491) 39 := by
                    rw [hi_e]; exact fun s hs => hzc s (by omega)
                  have h959_len : (L[base + toksLen15 pre + tokLen15 x - tokLen15 41 + 959]'(by omega)).length = 12 := by
                    by_cases ht39eq : t = 39
                    · simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 41 + 959 = idx by omega] using hB_sz
                    · simpa [show base + toksLen15 pre + tokLen15 x - tokLen15 41 + 959 = base + toksLen15 hist + 12 * 39 by omega] using (hzc 39 (by omega)).2.1
                  exact no_2ch_41_40 hL (i := base + toksLen15 pre + tokLen15 x - tokLen15 41) (by omega) hx_t hzc39 h959_len
                · -- `u = 27` (`c_bm2_caca`)
                  have ht42 : t = 42 := by have := hbm.2.2.2.2.2.2 hb11; omega
                  obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                  have hpat : sufPat15 u = [38, 42, 38, 43, 38] := by rcases u with ⟨uv, _⟩; simp at hu27; subst hu27; rfl
                  have hsub := isToksAt15_right (by rw [← hpat, hhist_eq]; exact htoks : IsToksAt15 L base (pre ++ [38, 42, 38, 43, 38]))
                  have hi_e : base + toksLen15 pre + 2383 = base + toksLen15 hist := by
                    have : toksLen15 [38, 42, 38, 43, 38] = 2383 := by decide
                    rw [← hhist_eq, toksLen15_append, hpat, this]; omega
                  exact no_c_bm2_caca hL (i := base + toksLen15 pre) (by omega) hsub
                    (by rw [hi_e]; exact fun s hs => hzc s (by omega))
                · -- `u = 41` (`ca4_c_bm2_c`)
                  have ht37 : t = 37 := by have := hbm.2.2.1 hb6; omega
                  obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                  have hpat : sufPat15 u = [38, 43, 38, 43, 38] ++ [43, 38, 43, 38, 42] := by
                    rcases u with ⟨uv, _⟩; simp at hu41; subst hu41; rfl
                  have hsub := isToksAt15_right (by
                    have : (pre ++ [38, 43, 38, 43, 38]) ++ [43, 38, 43, 38, 42] = hist := by
                      rw [List.append_assoc, ← hpat, hhist_eq]
                    rw [this]; exact htoks)
                  have hi_e : base + toksLen15 (pre ++ [38, 43, 38, 43, 38]) + 2443 = base + toksLen15 hist := by
                    have : toksLen15 [43, 38, 43, 38, 42] = 2443 := by decide
                    rw [← hhist_eq, hpat, toksLen15_append, toksLen15_append, toksLen15_append, this]; omega
                  exact no_ac2_bm2_37 hL (i := base + toksLen15 (pre ++ [38, 43, 38, 43, 38])) (by omega) hsub
                    (by rw [hi_e]; exact fun s hs => hzc s (by omega))
                · -- `u = 43` (`ac4_bm2_c_a`)
                  obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                  have hpat : sufPat15 u = [43, 38, 43, 38] ++ [43, 38, 43, 38, 42] ++ [38] := by
                    rcases u with ⟨uv, _⟩; simp at hu43; subst hu43; rfl
                  have hsub1 := isToksAt15_right (by
                    have : (pre ++ [43, 38, 43, 38]) ++ ([43, 38, 43, 38, 42] ++ [38]) = hist := by
                      rw [← hhist_eq, hpat]; simp [List.append_assoc]
                    rw [this]; exact htoks)
                  have hsub5 : IsToksAt15 L (base + toksLen15 (pre ++ [43, 38, 43, 38])) [43, 38, 43, 38, 42] :=
                    ⟨hsub1.1, hsub1.2.1, hsub1.2.2.1, hsub1.2.2.2.1, hsub1.2.2.2.2.1, trivial⟩
                  have hsub38 := isToksAt15_right hsub1
                  have htl5 : toksLen15 [43, 38, 43, 38, 42] = 2443 := by decide
                  exact no_ac2_bm2_37 hL (i := base + toksLen15 (pre ++ [43, 38, 43, 38]))
                    (by have := hsub38.1.2.1; unfold tokLen15 at this; rw [htl5] at this; omega)
                    hsub5 (by rw [← htl5]; exact hsub38.1.2.2.1)
                · -- `u = 44` (`ac5_42`)
                  have ht41 : 41 ≤ t := by have := hbm.2.2.2.2.2.1 hb10; omega
                  obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                  have hpat : sufPat15 u = [43, 38, 43, 38, 43, 38, 43, 38, 43, 38] := by
                    rcases u with ⟨uv, _⟩; simp at hu44; subst hu44; rfl
                  have hsub := isToksAt15_right (by rw [← hpat, hhist_eq]; exact htoks :
                    IsToksAt15 L base (pre ++ [43, 38, 43, 38, 43, 38, 43, 38, 43, 38]))
                  have hi_e : base + toksLen15 pre + 4850 = base + toksLen15 hist := by
                    have : toksLen15 [43, 38, 43, 38, 43, 38, 43, 38, 43, 38] = 4850 := by decide
                    rw [← hhist_eq, toksLen15_append, hpat, this]; omega
                  exact no_ac5_42 hL (i := base + toksLen15 pre) (by omega) hsub
                    (by rw [hi_e]; exact fun s hs => hzc s (by omega))
                · -- `u = 108` (`W_b15_7`)
                  obtain ⟨pre, hhist_eq⟩ := hinv.2.1
                  have hpat : sufPat15 u = wB15_7_pre ++ [43, 38, 43, 38] := by
                    rcases u with ⟨uv, _⟩; simp at hu108; subst hu108; rfl
                  have hsub := isToksAt15_right (by rw [← hpat, hhist_eq]; exact htoks :
                    IsToksAt15 L base (pre ++ (wB15_7_pre ++ [43, 38, 43, 38])))
                  have hsub_pre : IsToksAt15 L (base + toksLen15 pre) wB15_7_pre := by
                    have hgen : ∀ {j : ℕ} (xs ys : List ℕ), IsToksAt15 L j (xs ++ ys) → IsToksAt15 L j xs := by
                      intro j xs; induction xs generalizing j with
                      | nil => intro _ _; trivial
                      | cons a as iha => intro ys h; exact ⟨h.1, iha ys h.2⟩
                    exact hgen wB15_7_pre [43, 38, 43, 38] hsub
                  have hsub_tail := isToksAt15_right hsub
                  have htl70 : toksLen15 wB15_7_pre = 33866 := by decide
                  exact no_W_b15_7 hL (i := base + toksLen15 pre)
                    (by have := hsub_tail.1.2.1; unfold tokLen15 at this; rw [htl70] at this; omega)
                    hsub_pre (by rw [← htl70]; exact fun s hs => hsub_tail.1.2.2.1 s (by omega))
            · -- `Z.length = 11` -> `0`-cell!
              have hzc_new : IsZeroCells15 L (base + toksLen15 hist) (t + 1) := by
                intro s hs
                by_cases hst : s < t
                · exact hzc s hst
                · have hseq : s = t := by omega
                  subst hseq
                  refine ⟨by omega, ?_, ?_⟩
                  · simpa [hpos] using hB_sz
                  · intro r hr; simpa [hpos, Nat.add_assoc] using (hz_len r (by omega)).2
              by_cases ht_lt44 : t < 44
              · have hpos_new : base + toksLen15 hist + 12 * (t + 1) = next_idx := by
                  simp only [next_idx, hBlen1, hZ11]; omega
                have hih := ih next_idx base u hist (t + 1) sc (by omega) hnext_lt
                  hinv hsc hpos_new htoks hzc_new (by omega) (by rw [hdrop_next]; exact hrest_win)
                rw [hdrop_next] at hih
                have hcell_sc : score15 B + score15 Z = 116 := by rw [hBsc, hZsc, hZ11]; ring
                rw [hscore_split]; push_cast at hih; linarith
              · have ht_eq44 : t = 44 := by omega
                by_cases hy3 : 3 ≤ y
                · exact hpair_reset next_idx rfl hdrop_next hrest_win ⟨y, rt, hrest_eq, hy3⟩
                    (by rw [hBsc, hZsc, hZ11]; norm_num; linarith)
                · exfalso
                  have hy_cases : y = 1 ∨ y = 2 := by omega
                  have hni_eq : base + toksLen15 hist + 540 = next_idx := by dsimp only [next_idx]; omega
                  have hlen_eq : (L[base + toksLen15 hist + 540]'(by omega)).length = (L[next_idx]'hnext_lt).length := by
                    simp only [hni_eq]
                  have hnext_sz : (L[base + toksLen15 hist + 540]'(by omega)).length = 12 ∨
                      (L[base + toksLen15 hist + 540]'(by omega)).length = 13 := by
                    rw [hlen_eq, hy_sz]; rcases hy_cases with rfl | rfl <;> omega
                  exact no_B2_15 hL (i := base + toksLen15 hist) (by omega) (by simpa [ht_eq44] using hzc_new) hnext_sz
            · -- `Z.length = 12` (`[2, 0^12]`): `B1` kills `y ∈ {1, 2}`, `hpair_reset` closes `y ≥ 3`!
              by_cases hy3 : 3 ≤ y
              · exact hpair_reset next_idx rfl hdrop_next hrest_win ⟨y, rt, hrest_eq, hy3⟩
                  (by rw [hBsc, hZsc, hZ12]; norm_num; linarith)
              · exfalso
                have hy_cases : y = 1 ∨ y = 2 := by omega
                have hni_eq : idx + 13 = next_idx := by dsimp only [next_idx]; omega
                have hlen_eq : (L[idx + 13]'(by omega)).length = (L[next_idx]'hnext_lt).length := by
                  simp only [hni_eq]
                have h13 : (L[idx + 13]'(by omega)).length = 12 ∨ (L[idx + 13]'(by omega)).length = 13 := by
                  rw [hlen_eq, hy_sz]; rcases hy_cases with rfl | rfl <;> omega
                exact no_B1_15 hL (i := idx) (by omega) hB_sz (fun s hs => (hz_len s (by omega)).2) h13
        · -- `B = [1, 1]` followed by `Z ≠ []` (`0`): impossible by `no_1_1_0_15`!
          exfalso
          have h0_len : (L[idx]'hlt).length = 13 := by
            have h := (hds_get 0 (by rw [hds_eq, hB_eq]; simp)).2
            have : ds[0]'(by rw [hds_eq, hB_eq]; simp) = 1 := by simp [hds_eq, hB_eq]
            rw [this] at h; simpa using h
          have hm1 : 1 < ds.length := by rw [hds_eq, hB_eq]; simp
          have h1_len : (L[idx + 1]'(hds_get 1 hm1).1).length = 13 := by
            have h := (hds_get 1 hm1).2
            have : ds[1]'hm1 = 1 := by simp [hds_eq, hB_eq]
            rw [this] at h; simpa using h
          have hZpos : 0 < Z.length := List.length_pos_iff.mpr hZ_ne
          have hm2 : 2 < ds.length := by rw [hds_eq, hB_eq]; simp; omega
          have h2_len : (L[idx + 2]'(hds_get 2 hm2).1).length = 14 := by
            have h := (hds_get 2 hm2).2
            have : ds[2]'hm2 = 0 := by
              have h1 : ds = 1 :: 1 :: (Z ++ rest) := by rw [hds_eq, hB_eq]; simp
              have : ds[2]'hm2 = Z[0]'hZpos := by simp [h1, List.getElem_append_left hZpos]
              rw [this]; exact hZ0 _ (List.getElem_mem hZpos)
            rw [this] at h; simpa using h
          exact no_1_1_0_15 hL (i := idx) (hds_get 2 hm2).1 h0_len h1_len h2_len

/-- Unconditional pure-kernel proof of `HStatement 15 58 53000 2343`! -/
theorem hStatement_15_58_53000_2343 : HStatement 15 58 53000 2343 := by
  intro p hp chain hw
  have hmc := chain_isModelChain (by omega : 4 ≤ 15) hp chain
  have hdef := chain_modelDeficits chain
  rw [← hdef] at hw ⊢
  apply windowBound_15_58_53000_2343_of_run hmc _ hw
  intro pre Z y post hsp hZ0 hy
  rw [hdef] at hsp
  exact chain_run_right_le (by omega : 5 ≤ 15) hp chain pre Z y post hsp hZ0 hy

/-! ## Section 4: Unconditional `Almanac.IsSuperpermutation 15` Headlines (World #1!) -/

theorem conditionsC_15_58_53000_2343 : ConditionsC 15 58 53000 2343 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem boundC_15_58_53000_2343_eq : boundC 15 58 53000 2343 = 1401154861318 := by
  unfold boundC hpv piC
  norm_num [Nat.factorial]

theorem uncond_boundC_15 : 1401154861318 ≤ Hunter.Ssuper 15 := by
  rw [← boundC_15_58_53000_2343_eq]
  exact superperm_boundC (by omega) conditionsC_15_58_53000_2343 hStatement_15_58_53000_2343

theorem uncond_covers_15 :
    ∀ w : List (Fin 15), Covers w → 1401154861318 ≤ w.length :=
  (SuperpermBridge.hunter_le_ssuper_iff (by norm_num)).mp uncond_boundC_15

theorem uncond_S15_ge_1401154861318 :
    ∀ w : Almanac.Word 15, Almanac.IsSuperpermutation 15 w → 1401154861318 ≤ w.length := by
  intro w hw
  exact uncond_covers_15 w (fun p hlen hnd => by
    obtain ⟨u, v, huv⟩ := hw p hnd hlen
    exact ⟨u, v, huv.symm⟩)

/-- **World #1 Unconditional Pure-Kernel Theorem**: `Almanac.LowerBoundAt 15 1401154861318`! -/
theorem uncond_S15_lowerBoundAt : Almanac.LowerBoundAt 15 1401154861318 :=
  uncond_S15_ge_1401154861318

/-- Unconditional strict dominance over `osmankaancesur` (`1,401,154,861,315`, `+3`),
`B_univ_r16` (`1,401,154,861,013`, `+305`), Bucciotti `#65` (`1,401,154,860,916`, `+402`),
and Jung `#55` (`1,401,154,860,906`, `+412`)! -/
theorem uncond_S15_beats_all_rivals :
    Almanac.LowerBoundAt 15 1401154861318 ∧
    (1401154861318 : ℕ) - 1401154861315 = 3 ∧
    (1401154861318 : ℕ) - 1401154861013 = 305 ∧
    (1401154861318 : ℕ) - 1401154860916 = 402 ∧
    (1401154861318 : ℕ) - 1401154860906 = 412 :=
  ⟨uncond_S15_lowerBoundAt, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Superperm.Asymptotic.UnconditionalN15R23Beyond65

#print axioms Superperm.Asymptotic.UnconditionalN15R23Beyond65.hStatement_15_58_53000_2343
#print axioms Superperm.Asymptotic.UnconditionalN15R23Beyond65.uncond_S15_lowerBoundAt
#print axioms Superperm.Asymptotic.UnconditionalN15R23Beyond65.uncond_S15_beats_all_rivals
