import Superperm.Asymptotic.ModelChainMacro
import Superperm.Parametric.ParametricMod21

/-!
# Parametric `W_1^{(4)}(q)` and `W_2^{(4)}(q)` Collision Lemmas (`n = 21q + 13`, ALL `q ≥ 1`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms)
translation of `r8_d07/parametric_collisions.py`:
- Exact piecewise evaluators `fBPerm_eval`, `fbm1_eval` (no `split_ifs` blowup!).
- Closed-form piecewise formulas for `M = f_b ∘ f_{b-1}`, `M' = f_{b-1} ∘ f_b`,
  `M^k`, `(M')^k` for ALL `s = 3m ≥ 12` and `1 ≤ k` with `7k ≤ s - 3`.
- Exact universal permutations `q1Target`, `q2Target` on `{0..s}`.
- Theorem 1 (`s = 21q + 12`, `m = 7q + 4`, `k1 = 3q + 1`, `k2 = 3q + 2`, ALL `q ≥ 1`):
  - `W1`: `M^{k1} ∘ (M')^{k2} ∘ gh⁻¹ ∘ g⁻¹ = q1Target`, sending `t_{s-3} ↦ t_0`.
  - `W2`: `M^{k2} ∘ (M')^{k1} ∘ gh⁻¹ = q2Target`, sending `t_0 ↦ rot_2(t1Pref ++ [s]) ++ [0]`.
-/

namespace Superperm.Asymptotic.Mod21Collisions

open Superperm.Asymptotic.ModelChainMacro

/-! ## 1. Cyclic Shift Helpers & Exact Closed Forms -/

/-- Cyclic shift on `{1..s}` preserving `0`. -/
def sh (v : ℕ) (delta : ℤ) (s : ℕ) : ℕ :=
  if v = 0 then 0
  else
    let r : ℤ := ((v : ℤ) - 1 + delta) % (s : ℤ)
    (r + 1).toNat

theorem sh_eq_ite {v s d : ℕ} (_hs : 1 ≤ s) (hd : d < s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v (d : ℤ) s = if v + d ≤ s then v + d else v + d - s := by
  unfold sh
  dsimp only
  rw [ite_eq_right (by omega : v ≠ 0)]
  by_cases hc : v + d ≤ s
  · rw [ite_eq_left hc]
    have h1 : (v : ℤ) - 1 + (d : ℤ) = ((v + d - 1 : ℕ) : ℤ) := by omega
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [ite_eq_right hc]
    have h1 : (v : ℤ) - 1 + (d : ℤ) = (s : ℤ) + ((v + d - s - 1 : ℕ) : ℤ) := by omega
    rw [h1, Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem sh_pos_le {v s : ℕ} {d : ℤ} (hs : 1 ≤ s) (hv : v ≠ 0) :
    1 ≤ sh v d s ∧ sh v d s ≤ s := by
  unfold sh
  dsimp only
  rw [ite_eq_right hv]
  have hmod_nn : 0 ≤ ((v : ℤ) - 1 + d) % (s : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod_lt : ((v : ℤ) - 1 + d) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ (by omega)
  omega

theorem sh_sub5 {s v : ℕ} (hs : 12 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v ((s : ℤ) - 5) s = if 6 ≤ v then v - 5 else v + s - 5 := by
  have hd : ((s : ℤ) - 5) = ((s - 5 : ℕ) : ℤ) := by omega
  rw [hd, sh_eq_ite (by omega) (by omega) hv1 hv2]
  by_cases hc : 6 ≤ v
  · rw [ite_eq_right (by omega), ite_eq_left hc]; omega
  · rw [ite_eq_left (by omega), ite_eq_right hc]; omega

theorem sh_add7 {s v : ℕ} (hs : 12 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v 7 s = if v + 7 ≤ s then v + 7 else v + 7 - s :=
  sh_eq_ite (d := 7) (by omega) (by omega) hv1 hv2

theorem sh_add2 {s v : ℕ} (hs : 12 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v 2 s = if v + 2 ≤ s then v + 2 else v + 2 - s :=
  sh_eq_ite (d := 2) (by omega) (by omega) hv1 hv2

/-- Exact `O(1)` evaluator for `fBPerm (3m) x` (`m ≥ 4`). -/
def fBForm (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 5
  else if x = 2 then 1
  else if x = 3 then 4
  else if x = 4 then 6
  else if x = 5 then 7
  else if x = 6 then 8
  else if x ≤ s - 5 then x + 2
  else if x = s - 4 then s - 2
  else if x = s - 3 then s - 1
  else if x = s - 2 then s
  else if x = s - 1 then 2
  else 3

/-- Exact `O(1)` evaluator for `fbm1 (3m) x = gInv (3m) (fBPerm (3m) x)` (`m ≥ 4`). -/
def fbm1Form (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 8
  else if x = 2 then 5
  else if x = 3 then 7
  else if x = 4 then 9
  else if x = 5 then 10
  else if x = 6 then 11
  else if x ≤ s - 8 then x + 5
  else if x = s - 7 then s - 2
  else if x = s - 6 then s - 1
  else if x = s - 5 then s
  else if x = s - 4 then 2
  else if x = s - 3 then 3
  else if x = s - 2 then 1
  else if x = s - 1 then 4
  else 6

/-- Closed-form `M = f_b ∘ f_{b-1}` on `{0..s}`, `s = 3m ≥ 12`. -/
def mClosed (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 10
  else if x = 2 then 7
  else if x = 3 then 9
  else if x = s then 8
  else if x = s - 6 then 2
  else if x = s - 5 then 3
  else if x = s - 4 then 1
  else sh x 7 s

/-- Closed-form `M' = f_{b-1} ∘ f_b` on `{0..s}`, `s = 3m ≥ 12`. -/
def mpClosed (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 10
  else if x = 2 then 8
  else if x = 3 then 9
  else if x = s - 2 then 6
  else if x = s - 1 then 5
  else if x = s - 6 then 2
  else if x = s - 5 then 3
  else if x = s - 4 then 1
  else sh x 7 s

/-- Closed-form `M^k(x)` for `s = 3m ≥ 12`, `1 ≤ k`, `7k ≤ s - 3`. -/
def mPowClosed (s k x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then sh 3 (7 * k) s
  else if x = 2 then sh s (7 * k) s
  else if x = 3 then sh 2 (7 * k) s
  else if x = s then sh 1 (7 * k) s
  else if x = s - 7 * k + 1 then 2
  else if x = s - 7 * k + 2 then 3
  else if x = s - 7 * k + 3 then 1
  else if s - 7 * (k - 1) ≤ x ∧ x ≤ s - 6 then
    if (s - x) % 7 = 0 then sh (x + 1) (7 * k) s
    else if (s - x) % 7 = 6 then sh (x - 1) (7 * k) s
    else sh x (7 * k) s
  else sh x (7 * k) s

/-- Closed-form `(M')^k(x)` for `s = 3m ≥ 12`, `1 ≤ k`, `7k ≤ s - 3`. -/
def mpPowClosed (s k x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then sh 3 (7 * k) s
  else if x = 2 then sh 1 (7 * k) s
  else if x = 3 then sh 2 (7 * k) s
  else if x = s - 2 then sh (s - 1) (7 * k) s
  else if x = s - 1 then sh (s - 2) (7 * k) s
  else if x = s - 7 * k + 1 then 2
  else if x = s - 7 * k + 2 then 3
  else if x = s - 7 * k + 3 then 1
  else if s - 7 * (k - 1) - 2 ≤ x ∧ x ≤ s - 8 then
    if (s - 2 - x) % 7 = 0 then sh (x + 1) (7 * k) s
    else if (s - 2 - x) % 7 = 6 then sh (x - 1) (7 * k) s
    else sh x (7 * k) s
  else sh x (7 * k) s

/-- Universal permutation `Q1` sending `t_{s-3} ↦ t_0` identically for all `q ≥ 1`. -/
def q1Target (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 6
  else if x = 2 then 5
  else if 3 ≤ x ∧ x ≤ s - 4 then x + 4
  else if x = s - 3 then 2
  else if x = s - 2 then 3
  else if x = s - 1 then 4
  else 1

/-- Universal permutation `Q2` sending `t_0 ↦ rot_2(t1Pref ++ [s]) ++ [0]` identically for all `q ≥ 1`. -/
def q2Target (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 3
  else if x = 2 then 1
  else if 3 ≤ x ∧ x ≤ s - 2 then x + 1
  else if x = s - 1 then 2
  else s

/-- `gh⁻¹` on `{0..s}` (inverse of `ghPerm s`). -/
def ghInv (s x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 6
  else if x = 2 then 5
  else if x = s - 3 then 2
  else if x = s - 2 then 3
  else if x = s - 1 then 4
  else if x = s then 1
  else if x < s then x + 4
  else x

private theorem gPerm_le {s y : ℕ} (hy : y ≤ s) : gPerm s y ≤ s := by
  unfold gPerm; split_ifs <;> omega

private theorem gPow_le {s k y : ℕ} (hy : y ≤ s) : iterPerm (gPerm s) k y ≤ s := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [iterPerm]; exact gPerm_le ih

private theorem ghPerm_le {s y : ℕ} (hy : y ≤ s) : ghPerm s y ≤ s := by
  unfold ghPerm
  have hh : hPerm s y ≤ s := by unfold hPerm; split_ifs <;> omega
  exact gPerm_le hh

theorem ghPerm_ghInv {s x : ℕ} (hs : 9 ≤ s) (hx : x ≤ s) : ghPerm s (ghInv s x) = x := by
  have hge := fun y hy => ghPerm_eval hs (x := y) hy
  unfold ghInv
  by_cases h0 : x = 0; · subst h0; exact (hge 0 (by omega)).1 rfl
  by_cases h1 : x = 1; · subst h1; exact (hge 6 (by omega)).2.2.2.2.2.2.1 rfl
  by_cases h2 : x = 2; · subst h2; exact (hge 5 (by omega)).2.2.2.2.2.1 rfl
  by_cases hm3 : x = s - 3; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left hm3, hm3]; exact (hge 2 (by omega)).2.2.1 rfl
  by_cases hm2 : x = s - 2; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm3, ite_eq_left hm2, hm2]; exact (hge 3 (by omega)).2.2.2.1 rfl
  by_cases hm1 : x = s - 1; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm3, ite_eq_right hm2, ite_eq_left hm1, hm1]; exact (hge 4 (by omega)).2.2.2.2.1 rfl
  by_cases hss : x = s; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm3, ite_eq_right hm2, ite_eq_right hm1, ite_eq_left hss, hss]; exact (hge 1 (by omega)).2.1 rfl
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm3, ite_eq_right hm2,
    ite_eq_right hm1, ite_eq_right hss, ite_eq_left (by omega : x < s),
    (hge (x + 4) (by omega)).2.2.2.2.2.2.2 (by omega)]
  omega

theorem fBPerm_eq_gInv2_gh {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    fBPerm (3 * m) x = gInv (3 * m) (gInv (3 * m) (ghPerm (3 * m) x)) := by
  have h1 : 3 * m / 3 = m := by omega
  unfold fBPerm; rw [h1]
  have hgh : ghPerm (3 * m) x ≤ 3 * m := ghPerm_le hx
  have hstep1 : gPow (3 * m) (2 * m - 2) (ghPerm (3 * m) x) =
      gInv (3 * m) (gPow (3 * m) (2 * m - 1) (ghPerm (3 * m) x)) := by
    have h : gPow (3 * m) (2 * m - 1) (ghPerm (3 * m) x) =
        gPerm (3 * m) (gPow (3 * m) (2 * m - 2) (ghPerm (3 * m) x)) := by
      unfold gPow; rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, iterPerm]
    rw [h]; unfold gPow; rw [gInv_gPerm (by omega) (gPow_le hgh)]
  rw [hstep1, gPow_2m_sub1_eq_gInv (by omega) hgh]

theorem fbm1_eq_gInv_fb {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    gPow (3 * m) (2 * m - 3) (ghPerm (3 * m) x) = gInv (3 * m) (fBPerm (3 * m) x) := by
  have h1 : 3 * m / 3 = m := by omega
  unfold fBPerm; rw [h1]
  have hgh : ghPerm (3 * m) x ≤ 3 * m := ghPerm_le hx
  have hstep : gPow (3 * m) (2 * m - 2) (ghPerm (3 * m) x) =
      gPerm (3 * m) (gPow (3 * m) (2 * m - 3) (ghPerm (3 * m) x)) := by
    unfold gPow; rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, iterPerm]
  rw [hstep]; unfold gPow; rw [gInv_gPerm (by omega) (gPow_le hgh)]

private theorem gInv_eq {s x : ℕ} (hs : 12 ≤ s) (hx : x ≤ s) :
    gInv s x =
      if x = 0 then 0 else if x = 1 then 5 else if x = 2 then 4
      else if x = s - 2 then 2 else if x = s - 1 then 3 else if x = s then 1
      else x + 3 := by
  have hg := gInv_eval (by omega : 9 ≤ s) hx
  by_cases h0 : x = 0; · subst h0; simp only [ite_true]; exact hg.1 rfl
  by_cases h1 : x = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true]; exact hg.2.1 rfl
  by_cases h2 : x = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]; exact hg.2.2.1 rfl
  by_cases hm2 : x = s - 2; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left hm2]; exact hg.2.2.2.1 hm2
  by_cases hm1 : x = s - 1; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm2, ite_eq_left hm1]; exact hg.2.2.2.2.1 hm1
  by_cases hss : x = s; · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm2, ite_eq_right hm1, ite_eq_left hss]; exact hg.2.2.2.2.2.1 hss
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hm2, ite_eq_right hm1, ite_eq_right hss]
  exact hg.2.2.2.2.2.2 ⟨by omega, by omega⟩

private theorem ite_le_cond {p : Prop} [Decidable p] {a b c : ℕ} (ha : p → a ≤ c) (hb : ¬p → b ≤ c) :
    (if p then a else b) ≤ c := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

private theorem le_ite_cond {p : Prop} [Decidable p] {a b c : ℕ} (ha : p → c ≤ a) (hb : ¬p → c ≤ b) :
    c ≤ (if p then a else b) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

local macro "rw_ite" : tactic =>
  `(tactic| ((repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega))

local macro "solve_ite_le" : tactic =>
  `(tactic| repeat (first | omega | (refine ite_le_cond (fun _ => by omega) (fun _ => ?_))))

local macro "solve_le_ite" : tactic =>
  `(tactic| repeat (first | omega | (refine le_ite_cond (fun _ => by omega) (fun _ => ?_))))

theorem fBPerm_eval {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    fBPerm (3 * m) x = fBForm (3 * m) x := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  rw [fBPerm_eq_gInv2_gh hm hx]
  have hgh := ghPerm_eval (by omega : 9 ≤ s) hx
  have hgi : ∀ y, y ≤ s → gInv s y ≤ s := fun y hy => by rw [gInv_eq hs hy]; split_ifs <;> omega
  have hgi_eval := fun y hy => gInv_eq hs (x := y) hy
  change gInv s (gInv s (ghPerm s x)) = fBForm s x
  unfold fBForm
  by_cases h0 : x = 0; · subst h0; rw [hgh.1 rfl, hgi_eval 0 (by omega)]; simp only [ite_true]; rw [hgi_eval 0 (by omega)]; simp
  by_cases h1 : x = 1; · subst h1; rw [hgh.2.1 rfl, hgi_eval s (by omega)]; simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ s - 2 by omega, show s ≠ s - 1 by omega, ite_false, ite_true]; rw [hgi_eval 1 (by omega)]; simp
  by_cases h2 : x = 2; · subst h2; rw [hgh.2.2.1 rfl, hgi_eval (s - 3) (by omega)]; simp only [show s - 3 ≠ 0 by omega, show s - 3 ≠ 1 by omega, show s - 3 ≠ 2 by omega, show s - 3 ≠ s - 2 by omega, show s - 3 ≠ s - 1 by omega, show s - 3 ≠ s by omega, show s - 3 + 3 = s by omega, ite_false, ite_true]; rw [hgi_eval s (by omega)]; rw_ite
  by_cases h3 : x = 3; · subst h3; rw [hgh.2.2.2.1 rfl, hgi_eval (s - 2) (by omega)]; simp only [show s - 2 ≠ 0 by omega, show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, ite_false, ite_true]; rw [hgi_eval 2 (by omega)]; simp
  by_cases h4 : x = 4; · subst h4; rw [hgh.2.2.2.2.1 rfl, hgi_eval (s - 1) (by omega)]; simp only [show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ s - 2 by omega, ite_false, ite_true]; rw [hgi_eval 3 (by omega)]; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ s - 2 by omega, show (3 : ℕ) ≠ s - 1 by omega, show (3 : ℕ) ≠ s by omega, ite_false, ite_true]; simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ite_false, ite_true]
  by_cases h5 : x = 5; · subst h5; rw [hgh.2.2.2.2.2.1 rfl, hgi_eval 2 (by omega)]; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]; rw [hgi_eval 4 (by omega)]; simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ s - 2 by omega, show (4 : ℕ) ≠ s - 1 by omega, show (4 : ℕ) ≠ s by omega, ite_false, ite_true]; simp only [show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false, ite_true]
  by_cases h6 : x = 6; · subst h6; rw [hgh.2.2.2.2.2.2.1 rfl, hgi_eval 1 (by omega)]; simp only [Nat.one_ne_zero, ite_false, ite_true]; rw [hgi_eval 5 (by omega)]; simp only [show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ s - 2 by omega, show (5 : ℕ) ≠ s - 1 by omega, show (5 : ℕ) ≠ s by omega, ite_false, ite_true]; simp only [show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 1 by omega, show (6 : ℕ) ≠ 2 by omega, show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega, ite_false, ite_true]
  simp only [h0, h1, h2, h3, h4, h5, h6, ite_false]
  rw [hgh.2.2.2.2.2.2.2 (by omega)]
  by_cases hmid : x ≤ s - 5
  · rw [ite_eq_left hmid, hgi_eval (x - 4) (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      hgi_eval (x - 4 + 3) (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  rw [ite_eq_right hmid]
  rw [hgi_eval (x - 4) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hgi_eval (x - 4 + 3) (by omega)]
  by_cases hm4 : x = s - 4
  · rw [ite_eq_left hm4]; subst hm4
    simp only [show s - 4 - 4 + 3 = s - 5 by omega, show s - 5 ≠ 0 by omega,
      show s - 5 ≠ 1 by omega, show s - 5 ≠ 2 by omega, show s - 5 ≠ s - 2 by omega,
      show s - 5 ≠ s - 1 by omega, show s - 5 ≠ s by omega, ite_false]; omega
  by_cases hm3 : x = s - 3
  · rw [ite_eq_right hm4, ite_eq_left hm3]; subst hm3
    simp only [show s - 3 - 4 + 3 = s - 4 by omega, show s - 4 ≠ 0 by omega,
      show s - 4 ≠ 1 by omega, show s - 4 ≠ 2 by omega, show s - 4 ≠ s - 2 by omega,
      show s - 4 ≠ s - 1 by omega, show s - 4 ≠ s by omega, ite_false]; omega
  by_cases hm2 : x = s - 2
  · rw [ite_eq_right hm4, ite_eq_right hm3, ite_eq_left hm2]; subst hm2
    simp only [show s - 2 - 4 + 3 = s - 3 by omega, show s - 3 ≠ 0 by omega,
      show s - 3 ≠ 1 by omega, show s - 3 ≠ 2 by omega, show s - 3 ≠ s - 2 by omega,
      show s - 3 ≠ s - 1 by omega, show s - 3 ≠ s by omega, ite_false]; omega
  by_cases hm1 : x = s - 1
  · rw [ite_eq_right hm4, ite_eq_right hm3, ite_eq_right hm2, ite_eq_left hm1]; subst hm1
    simp only [show s - 1 - 4 + 3 = s - 2 by omega, show s - 2 ≠ 0 by omega,
      show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, ite_false, ite_true]
  have hss : x = s := by omega
  rw [ite_eq_right hm4, ite_eq_right hm3, ite_eq_right hm2, ite_eq_right hm1]; subst hss
  simp only [show s - 4 + 3 = s - 1 by omega, show s - 1 ≠ 0 by omega,
    show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ s - 2 by omega,
    ite_false, ite_true]

private theorem fBForm_le {s x : ℕ} (hs : 12 ≤ s) (hx : x ≤ s) : fBForm s x ≤ s := by
  unfold fBForm; solve_ite_le

private theorem fbm1Form_le {s x : ℕ} (hs : 12 ≤ s) (hx : x ≤ s) : fbm1Form s x ≤ s := by
  unfold fbm1Form; solve_ite_le

theorem fbm1_eval {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    gPow (3 * m) (2 * m - 3) (ghPerm (3 * m) x) = fbm1Form (3 * m) x := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  rw [fbm1_eq_gInv_fb hm hx, fBPerm_eval hm hx]
  have hgi := fun y hy => gInv_eq hs (x := y) hy
  have hfb_le : fBForm s x ≤ s := fBForm_le hs hx
  rw [hgi _ hfb_le]
  have hfb_pt : ∀ v, fBForm s v =
      if v = 0 then 0 else if v = 1 then 5 else if v = 2 then 1
      else if v = 3 then 4 else if v = 4 then 6 else if v = 5 then 7
      else if v = 6 then 8 else if v ≤ s - 5 then v + 2
      else if v = s - 4 then s - 2 else if v = s - 3 then s - 1
      else if v = s - 2 then s else if v = s - 1 then 2 else 3 := fun _ => rfl
  have hbm_pt : ∀ v, fbm1Form s v =
      if v = 0 then 0 else if v = 1 then 8 else if v = 2 then 5
      else if v = 3 then 7 else if v = 4 then 9 else if v = 5 then 10
      else if v = 6 then 11 else if v ≤ s - 8 then v + 5
      else if v = s - 7 then s - 2 else if v = s - 6 then s - 1
      else if v = s - 5 then s else if v = s - 4 then 2
      else if v = s - 3 then 3 else if v = s - 2 then 1
      else if v = s - 1 then 4 else 6 := fun _ => rfl
  by_cases h0 : x = 0; · subst h0; rw [show fBForm s 0 = 0 by rw [hfb_pt 0]; rw_ite, hbm_pt 0]; rw_ite
  by_cases h1 : x = 1; · subst h1; rw [show fBForm s 1 = 5 by rw [hfb_pt 1]; rw_ite, hbm_pt 1]; rw_ite
  by_cases h2 : x = 2; · subst h2; rw [show fBForm s 2 = 1 by rw [hfb_pt 2]; rw_ite, hbm_pt 2]; rw_ite
  by_cases h3 : x = 3; · subst h3; rw [show fBForm s 3 = 4 by rw [hfb_pt 3]; rw_ite, hbm_pt 3]; rw_ite
  by_cases h4 : x = 4; · subst h4; rw [show fBForm s 4 = 6 by rw [hfb_pt 4]; rw_ite, hbm_pt 4]; rw_ite
  by_cases h5 : x = 5; · subst h5; rw [show fBForm s 5 = 7 by rw [hfb_pt 5]; rw_ite, hbm_pt 5]; rw_ite
  by_cases h6 : x = 6; · subst h6; rw [show fBForm s 6 = 8 by rw [hfb_pt 6]; rw_ite, hbm_pt 6]; rw_ite
  by_cases hmid : x ≤ s - 8
  · rw [show fBForm s x = x + 2 by rw [hfb_pt x, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left (by omega)], hbm_pt x]; rw_ite
  by_cases hm7 : x = s - 7; · subst hm7; rw [show fBForm s (s - 7) = s - 5 by rw [hfb_pt (s - 7)]; rw_ite, hbm_pt (s - 7)]; rw_ite
  by_cases hm6 : x = s - 6; · subst hm6; rw [show fBForm s (s - 6) = s - 4 by rw [hfb_pt (s - 6)]; rw_ite, hbm_pt (s - 6)]; rw_ite
  by_cases hm5 : x = s - 5; · subst hm5; rw [show fBForm s (s - 5) = s - 3 by rw [hfb_pt (s - 5)]; rw_ite, hbm_pt (s - 5)]; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; rw [show fBForm s (s - 4) = s - 2 by rw [hfb_pt (s - 4)]; rw_ite, hbm_pt (s - 4)]; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw [show fBForm s (s - 3) = s - 1 by rw [hfb_pt (s - 3)]; rw_ite, hbm_pt (s - 3)]; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw [show fBForm s (s - 2) = s by rw [hfb_pt (s - 2)]; rw_ite, hbm_pt (s - 2)]; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw [show fBForm s (s - 1) = 2 by rw [hfb_pt (s - 1)]; rw_ite, hbm_pt (s - 1)]; rw_ite
  have hss : x = s := (by omega); subst hss
  rw [show fBForm s s = 3 by rw [hfb_pt s]; rw_ite, hbm_pt s]; rw_ite

theorem fB_fbm1_eq_mClosed {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    fBPerm (3 * m) (gPow (3 * m) (2 * m - 3) (ghPerm (3 * m) x)) = mClosed (3 * m) x := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  have hbm_le : fbm1Form s x ≤ s := fbm1Form_le hs hx
  rw [fbm1_eval hm hx, fBPerm_eval hm hbm_le]
  have hmc : ∀ v, 1 ≤ v → v ≤ s →
      mClosed s v =
        if v = 1 then 10 else if v = 2 then 7 else if v = 3 then 9
        else if v = s then 8 else if v = s - 6 then 2 else if v = s - 5 then 3
        else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2; unfold mClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 hs hv1 hv2]
  by_cases h0 : x = 0; · subst h0; simp [fbm1Form, fBForm, mClosed]
  rw [hmc x (by omega) hx]
  have hbm_ev : ∀ v, v ≤ s → fbm1Form s v = fbm1Form s v := fun _ _ => rfl
  have hfb_pt : ∀ v, fBForm s v =
      if v = 0 then 0 else if v = 1 then 5 else if v = 2 then 1
      else if v = 3 then 4 else if v = 4 then 6 else if v = 5 then 7
      else if v = 6 then 8 else if v ≤ s - 5 then v + 2
      else if v = s - 4 then s - 2 else if v = s - 3 then s - 1
      else if v = s - 2 then s else if v = s - 1 then 2 else 3 := fun _ => rfl
  have hbm_pt : ∀ v, fbm1Form s v =
      if v = 0 then 0 else if v = 1 then 8 else if v = 2 then 5
      else if v = 3 then 7 else if v = 4 then 9 else if v = 5 then 10
      else if v = 6 then 11 else if v ≤ s - 8 then v + 5
      else if v = s - 7 then s - 2 else if v = s - 6 then s - 1
      else if v = s - 5 then s else if v = s - 4 then 2
      else if v = s - 3 then 3 else if v = s - 2 then 1
      else if v = s - 1 then 4 else 6 := fun _ => rfl
  by_cases h1 : x = 1; · subst h1; rw [show fbm1Form s 1 = 8 by rw [hbm_pt 1]; rw_ite, hfb_pt 8]; by_cases h12 : s = 12 <;> [ (rw [h12]; norm_num); rw_ite ]
  by_cases h2 : x = 2; · subst h2; rw [show fbm1Form s 2 = 5 by rw [hbm_pt 2]; rw_ite, hfb_pt 5]; rw_ite
  by_cases h3 : x = 3; · subst h3; rw [show fbm1Form s 3 = 7 by rw [hbm_pt 3]; rw_ite, hfb_pt 7]; rw_ite
  by_cases h4 : x = 4; · subst h4; rw [show fbm1Form s 4 = 9 by rw [hbm_pt 4]; rw_ite, hfb_pt 9]; by_cases h12 : s = 12 <;> [ (rw [h12]; norm_num); rw_ite ]
  by_cases h5 : x = 5; · subst h5; rw [show fbm1Form s 5 = 10 by rw [hbm_pt 5]; rw_ite, hfb_pt 10]; by_cases h12 : s = 12 <;> [ (rw [h12]; norm_num); rw_ite ]
  by_cases h6 : x = 6; · subst h6; rw [show fbm1Form s 6 = 11 by rw [hbm_pt 6]; rw_ite, hfb_pt 11]; by_cases h12 : s = 12 <;> [ (rw [h12]; norm_num); (by_cases h15 : s = 15 <;> [ (rw [h15]; norm_num); rw_ite ]) ]
  by_cases hmid : x ≤ s - 8
  · rw [show fbm1Form s x = x + 5 by rw [hbm_pt x, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left hmid]]
    by_cases h10 : x ≤ s - 10
    · rw [hfb_pt (x + 5)]; rw_ite
    · by_cases hm9 : x = s - 9
      · subst hm9; rw [show s - 9 + 5 = s - 4 by omega, hfb_pt (s - 4)]; rw_ite
      · have hm8 : x = s - 8 := (by omega); subst hm8; rw [show s - 8 + 5 = s - 3 by omega, hfb_pt (s - 3)]; rw_ite
  by_cases hm7 : x = s - 7; · subst hm7; rw [show fbm1Form s (s - 7) = s - 2 by rw [hbm_pt (s - 7)]; rw_ite, hfb_pt (s - 2)]; rw_ite
  by_cases hm6 : x = s - 6; · subst hm6; rw [show fbm1Form s (s - 6) = s - 1 by rw [hbm_pt (s - 6)]; rw_ite, hfb_pt (s - 1)]; rw_ite
  by_cases hm5 : x = s - 5; · subst hm5; rw [show fbm1Form s (s - 5) = s by rw [hbm_pt (s - 5)]; rw_ite, hfb_pt s]; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; rw [show fbm1Form s (s - 4) = 2 by rw [hbm_pt (s - 4)]; rw_ite, hfb_pt 2]; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw [show fbm1Form s (s - 3) = 3 by rw [hbm_pt (s - 3)]; rw_ite, hfb_pt 3]; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw [show fbm1Form s (s - 2) = 1 by rw [hbm_pt (s - 2)]; rw_ite, hfb_pt 1]; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw [show fbm1Form s (s - 1) = 4 by rw [hbm_pt (s - 1)]; rw_ite, hfb_pt 4]; rw_ite
  have hss : x = s := (by omega); subst hss
  rw [show fbm1Form s s = 6 by rw [hbm_pt s]; rw_ite, hfb_pt 6]; rw_ite

theorem fbm1_fB_eq_mpClosed {m x : ℕ} (hm : 4 ≤ m) (hx : x ≤ 3 * m) :
    gPow (3 * m) (2 * m - 3) (ghPerm (3 * m) (fBPerm (3 * m) x)) = mpClosed (3 * m) x := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  have hfb_le : fBForm s x ≤ s := fBForm_le hs hx
  rw [fBPerm_eval hm hx, fbm1_eval hm hfb_le]
  have hmpc : ∀ v, 1 ≤ v → v ≤ s →
      mpClosed s v =
        if v = 1 then 10 else if v = 2 then 8 else if v = 3 then 9
        else if v = s - 2 then 6 else if v = s - 1 then 5
        else if v = s - 6 then 2 else if v = s - 5 then 3 else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2; unfold mpClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 hs hv1 hv2]
  by_cases h0 : x = 0; · subst h0; simp [fBForm, fbm1Form, mpClosed]
  rw [hmpc x (by omega) hx]
  have hfb_pt : ∀ v, fBForm s v =
      if v = 0 then 0 else if v = 1 then 5 else if v = 2 then 1
      else if v = 3 then 4 else if v = 4 then 6 else if v = 5 then 7
      else if v = 6 then 8 else if v ≤ s - 5 then v + 2
      else if v = s - 4 then s - 2 else if v = s - 3 then s - 1
      else if v = s - 2 then s else if v = s - 1 then 2 else 3 := fun _ => rfl
  have hbm_pt : ∀ v, fbm1Form s v =
      if v = 0 then 0 else if v = 1 then 8 else if v = 2 then 5
      else if v = 3 then 7 else if v = 4 then 9 else if v = 5 then 10
      else if v = 6 then 11 else if v ≤ s - 8 then v + 5
      else if v = s - 7 then s - 2 else if v = s - 6 then s - 1
      else if v = s - 5 then s else if v = s - 4 then 2
      else if v = s - 3 then 3 else if v = s - 2 then 1
      else if v = s - 1 then 4 else 6 := fun _ => rfl
  by_cases h1 : x = 1; · subst h1; rw [show fBForm s 1 = 5 by rw [hfb_pt 1]; rw_ite, hbm_pt 5]; rw_ite
  by_cases h2 : x = 2; · subst h2; rw [show fBForm s 2 = 1 by rw [hfb_pt 2]; rw_ite, hbm_pt 1]; rw_ite
  by_cases h3 : x = 3; · subst h3; rw [show fBForm s 3 = 4 by rw [hfb_pt 3]; rw_ite, hbm_pt 4]; rw_ite
  by_cases h4 : x = 4; · subst h4; rw [show fBForm s 4 = 6 by rw [hfb_pt 4]; rw_ite, hbm_pt 6]; rw_ite
  by_cases h5 : x = 5; · subst h5; rw [show fBForm s 5 = 7 by rw [hfb_pt 5]; rw_ite, hbm_pt 7]; by_cases h12 : s = 12 <;> [ (rw [h12]; norm_num); rw_ite ]
  by_cases h6 : x = 6; · subst h6; rw [show fBForm s 6 = 8 by rw [hfb_pt 6]; rw_ite, hbm_pt 8]; by_cases h12 : s = 12 <;> [ (rw [h12]; norm_num); (by_cases h15 : s = 15 <;> [ (rw [h15]; norm_num); rw_ite ]) ]
  by_cases hmid : x ≤ s - 5
  · rw [show fBForm s x = x + 2 by rw [hfb_pt x, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left hmid]]
    by_cases h10 : x ≤ s - 10
    · rw [hbm_pt (x + 2)]; rw_ite
    · by_cases hm9 : x = s - 9; · subst hm9; rw [show s - 9 + 2 = s - 7 by omega, hbm_pt (s - 7)]; rw_ite
      by_cases hm8 : x = s - 8; · subst hm8; rw [show s - 8 + 2 = s - 6 by omega, hbm_pt (s - 6)]; rw_ite
      by_cases hm7 : x = s - 7; · subst hm7; rw [show s - 7 + 2 = s - 5 by omega, hbm_pt (s - 5)]; rw_ite
      by_cases hm6 : x = s - 6; · subst hm6; rw [show s - 6 + 2 = s - 4 by omega, hbm_pt (s - 4)]; rw_ite
      have hm5 : x = s - 5 := (by omega); subst hm5; rw [show s - 5 + 2 = s - 3 by omega, hbm_pt (s - 3)]; rw_ite
  by_cases hm4 : x = s - 4; · subst hm4; rw [show fBForm s (s - 4) = s - 2 by rw [hfb_pt (s - 4)]; rw_ite, hbm_pt (s - 2)]; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw [show fBForm s (s - 3) = s - 1 by rw [hfb_pt (s - 3)]; rw_ite, hbm_pt (s - 1)]; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw [show fBForm s (s - 2) = s by rw [hfb_pt (s - 2)]; rw_ite, hbm_pt s]; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw [show fBForm s (s - 1) = 2 by rw [hfb_pt (s - 1)]; rw_ite, hbm_pt 2]; rw_ite
  have hss : x = s := (by omega); subst hss
  rw [show fBForm s s = 3 by rw [hfb_pt s]; rw_ite, hbm_pt 3]; rw_ite

/-! ## 2. Exact Induction for `M^k` and `(M')^k` (`1 ≤ k`, `7k ≤ s - 3`) -/

private theorem sh_7k {s k v : ℕ} (hs : 1 ≤ s) (hlt : 7 * k < s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v (7 * (k : ℤ)) s = if v + 7 * k ≤ s then v + 7 * k else v + 7 * k - s := by
  have hd : 7 * (k : ℤ) = ((7 * k : ℕ) : ℤ) := by push_cast; ring
  rw [hd, sh_eq_ite hs hlt hv1 hv2]

private theorem sh_7k1 {s k v : ℕ} (hs : 1 ≤ s) (hlt : 7 * (k + 1) < s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    sh v (7 * ((k + 1 : ℕ) : ℤ)) s = if v + 7 * (k + 1) ≤ s then v + 7 * (k + 1) else v + 7 * (k + 1) - s := by
  have hd : 7 * ((k + 1 : ℕ) : ℤ) = ((7 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hd, sh_eq_ite hs hlt hv1 hv2]

set_option maxHeartbeats 600000 in
/-- Exact induction step for `M^k`: `mClosed s (mPowClosed s k x) = mPowClosed s (k + 1) x`. -/
theorem mClosed_mPowClosed {m k x : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) (hbound : 7 * (k + 1) ≤ 3 * m - 3)
    (hx : x ≤ 3 * m) :
    mClosed (3 * m) (mPowClosed (3 * m) k x) = mPowClosed (3 * m) (k + 1) x := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  have hsh_eq := fun v hv1 hv2 => sh_7k (s := s) (k := k) (v := v) (by omega) (by omega) hv1 hv2
  have hsh_eq1 := fun v hv1 hv2 => sh_7k1 (s := s) (k := k) (v := v) (by omega) (by omega) hv1 hv2
  have hmClosed_step : ∀ v, 1 ≤ v → v ≤ s →
      mClosed s v =
        if v = 1 then 10 else if v = 2 then 7 else if v = 3 then 9
        else if v = s then 8 else if v = s - 6 then 2 else if v = s - 5 then 3
        else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2; unfold mClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 hs hv1 hv2]
  have hm_eval : ∀ v, 4 ≤ v → v ≤ s - 1 → v ≠ s - 6 → v ≠ s - 5 → v ≠ s - 4 →
      mClosed s v = if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2 h6 h5 h4
    rw [hmClosed_step v (by omega) (by omega)]
    simp only [show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega,
      show v ≠ s by omega, h6, h5, h4, ite_false]
  have hsh_add7 : ∀ v, 1 ≤ v → v ≤ s →
      (if sh v (7 * k) s + 7 ≤ s then sh v (7 * k) s + 7 else sh v (7 * k) s + 7 - s) =
        sh v (7 * (k + 1)) s := by
    intro v hv1 hv2
    rw [show sh v (7 * (k + 1)) s = sh v (7 * ((k + 1 : ℕ) : ℤ)) s by push_cast; rfl]
    rw [hsh_eq v hv1 hv2, hsh_eq1 v hv1 hv2]; split_ifs <;> omega
  change mClosed s (mPowClosed s k x) = mPowClosed s (k + 1) x
  unfold mPowClosed
  by_cases h0 : x = 0; · simp [h0, mClosed]
  by_cases h1 : x = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true]; rw [hsh_eq 3 (by omega) (by omega), ite_eq_left (by omega), hsh_eq1 3 (by omega) (by omega), ite_eq_left (by omega), hmClosed_step (3 + 7 * k) (by omega) (by omega)]; rw_ite
  by_cases h2 : x = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]; rw [hsh_eq s (by omega) (by omega), ite_eq_right (by omega), hsh_eq1 s (by omega) (by omega), ite_eq_right (by omega), hmClosed_step (s + 7 * k - s) (by omega) (by omega)]; rw_ite
  by_cases h3 : x = 3; · subst h3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true]; rw [hsh_eq 2 (by omega) (by omega), ite_eq_left (by omega), hsh_eq1 2 (by omega) (by omega), ite_eq_left (by omega), hmClosed_step (2 + 7 * k) (by omega) (by omega)]; rw_ite
  by_cases hsx : x = s; · subst hsx; simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega, ite_false, ite_true]; rw [hsh_eq 1 (by omega) (by omega), ite_eq_left (by omega), hsh_eq1 1 (by omega) (by omega), ite_eq_left (by omega), hmClosed_step (1 + 7 * k) (by omega) (by omega)]; rw_ite
  simp only [h0, h1, h2, h3, hsx, ite_false]
  by_cases ha1 : x = s - 7 * k + 1
  · subst ha1; simp only [ite_true, ite_false, show s - 7 * k + 1 ≠ s - 7 * (k + 1) + 1 by omega, show s - 7 * k + 1 ≠ s - 7 * (k + 1) + 2 by omega, show s - 7 * k + 1 ≠ s - 7 * (k + 1) + 3 by omega]
    rw [show s - 7 * (k + 1 - 1) = s - 7 * k by omega, ite_eq_left ⟨by omega, by omega⟩,
      ite_eq_right (by omega : (s - (s - 7 * k + 1)) % 7 ≠ 0),
      ite_eq_left (by omega : (s - (s - 7 * k + 1)) % 7 = 6),
      show s - 7 * k + 1 - 1 = s - 7 * k by omega,
      hsh_eq1 (s - 7 * k) (by omega) (by omega), hmClosed_step 2 (by omega) (by omega)]; rw_ite
  by_cases ha2 : x = s - 7 * k + 2
  · subst ha2; simp only [ha1, ite_true, ite_false, show s - 7 * k + 2 ≠ s - 7 * (k + 1) + 1 by omega, show s - 7 * k + 2 ≠ s - 7 * (k + 1) + 2 by omega, show s - 7 * k + 2 ≠ s - 7 * (k + 1) + 3 by omega]
    rw [show s - 7 * (k + 1 - 1) = s - 7 * k by omega,
      show mClosed s 3 = 9 by rw [hmClosed_step 3 (by omega) (by omega)]; rw_ite]
    by_cases hle : s - 7 * k + 2 ≤ s - 6
    · rw [ite_eq_left ⟨by omega, hle⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        hsh_eq1 (s - 7 * k + 2) (by omega) (by omega)]; rw_ite
    · rw [ite_eq_right (by omega), hsh_eq1 (s - 7 * k + 2) (by omega) (by omega)]; rw_ite
  by_cases ha3 : x = s - 7 * k + 3
  · subst ha3; simp only [ha1, ha2, ite_true, ite_false, show s - 7 * k + 3 ≠ s - 7 * (k + 1) + 1 by omega, show s - 7 * k + 3 ≠ s - 7 * (k + 1) + 2 by omega, show s - 7 * k + 3 ≠ s - 7 * (k + 1) + 3 by omega]
    rw [show s - 7 * (k + 1 - 1) = s - 7 * k by omega,
      show mClosed s 1 = 10 by rw [hmClosed_step 1 (by omega) (by omega)]; rw_ite]
    by_cases hle : s - 7 * k + 3 ≤ s - 6
    · rw [ite_eq_left ⟨by omega, hle⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        hsh_eq1 (s - 7 * k + 3) (by omega) (by omega)]; rw_ite
    · rw [ite_eq_right (by omega), hsh_eq1 (s - 7 * k + 3) (by omega) (by omega)]; rw_ite
  simp only [ha1, ha2, ha3, ite_false]
  by_cases hswap : s - 7 * (k - 1) ≤ x ∧ x ≤ s - 6
  · have hswap1 : s - 7 * (k + 1 - 1) ≤ x ∧ x ≤ s - 6 := by
      have : 7 * (k + 1 - 1) = 7 * k := by omega
      have : 7 * (k - 1) ≤ 7 * k := by omega
      omega
    have hge_k : s - 7 * k + 7 ≤ x := by
      have : 7 * (k - 1) = 7 * k - 7 := by omega
      omega
    have h7k1 : 7 * (k + 1) = 7 * k + 7 := by ring
    have hne1 : x ≠ s - 7 * (k + 1) + 1 := by omega
    have hne2 : x ≠ s - 7 * (k + 1) + 2 := by omega
    have hne3 : x ≠ s - 7 * (k + 1) + 3 := by omega
    rw [ite_eq_left hswap, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_left hswap1]
    by_cases hr0 : (s - x) % 7 = 0
    · simp only [hr0, ite_true]
      have hw : sh (x + 1) (7 * (k : ℤ)) s = x + 1 + 7 * k - s := by rw [hsh_eq (x + 1) (by omega) (by omega), ite_eq_right (by omega)]
      rw [hw,
        show sh (x + 1) (7 * ((k + 1 : ℕ) : ℤ)) s = if x + 1 + 7 * (k + 1) ≤ s then x + 1 + 7 * (k + 1) else x + 1 + 7 * (k + 1) - s from hsh_eq1 (x + 1) (by omega) (by omega),
        hm_eval _ (by omega) (by omega) (by omega) (by omega) (by omega)]; rw_ite
    · simp only [hr0, ite_false]
      by_cases hr6 : (s - x) % 7 = 6
      · simp only [hr6, ite_true]
        have hw : sh (x - 1) (7 * (k : ℤ)) s = x - 1 + 7 * k - s := by rw [hsh_eq (x - 1) (by omega) (by omega), ite_eq_right (by omega)]
        rw [hw,
          hm_eval (x - 1 + 7 * k - s) (by omega) (by omega) (by omega) (by omega) (by omega),
          hsh_eq1 (x - 1) (by omega) (by omega)]
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
      · simp only [hr6, ite_false]
        have hw : sh x (7 * (k : ℤ)) s = x + 7 * k - s := by rw [hsh_eq x (by omega) (by omega), ite_eq_right (by omega)]
        rw [hw,
          hm_eval (x + 7 * k - s) (by omega) (by omega) (by omega) (by omega) (by omega),
          hsh_eq1 x (by omega) (by omega)]
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · rw [ite_eq_right hswap]
    have hshx := hsh_eq x (by omega) (by omega)
    by_cases hna1 : x = s - 7 * (k + 1) + 1
    · subst hna1; simp only [ite_true]; rw [hsh_eq _ (by omega) (by omega), ite_eq_left (by omega), show s - 7 * (k + 1) + 1 + 7 * k = s - 6 by omega, hmClosed_step (s - 6) (by omega) (by omega)]; rw_ite
    by_cases hna2 : x = s - 7 * (k + 1) + 2
    · subst hna2; simp only [hna1, ite_false, ite_true]; rw [hsh_eq _ (by omega) (by omega), ite_eq_left (by omega), show s - 7 * (k + 1) + 2 + 7 * k = s - 5 by omega, hmClosed_step (s - 5) (by omega) (by omega)]; rw_ite
    by_cases hna3 : x = s - 7 * (k + 1) + 3
    · subst hna3; simp only [hna1, hna2, ite_false, ite_true]; rw [hsh_eq _ (by omega) (by omega), ite_eq_left (by omega), show s - 7 * (k + 1) + 3 + 7 * k = s - 4 by omega, hmClosed_step (s - 4) (by omega) (by omega)]; rw_ite
    simp only [hna1, hna2, hna3, ite_false]
    by_cases hx_new0 : x = s - 7 * k
    · subst hx_new0
      rw [show s - 7 * (k + 1 - 1) = s - 7 * k by omega, ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_left (by omega : (s - (s - 7 * k)) % 7 = 0),
        hsh_eq (s - 7 * k) (by omega) (by omega), ite_eq_left (by omega), show s - 7 * k + 7 * k = s by omega,
        hmClosed_step s (by omega) (by omega),
        hsh_eq1 (s - 7 * k + 1) (by omega) (by omega)]
      rw_ite
    by_cases hnew_swap : s - 7 * (k + 1 - 1) ≤ x ∧ x ≤ s - 6
    · have h7k : 7 * (k + 1 - 1) = 7 * k := by omega
      have h7km1 : 7 * (k - 1) = 7 * k - 7 := by omega
      have h7k1 : 7 * (k + 1) = 7 * k + 7 := by ring
      have hle_top : x ≤ s - 7 * k + 6 := by omega
      have hge_bot : s - 7 * k + 4 ≤ x := by omega
      rw [ite_eq_left hnew_swap, ite_eq_right (by omega : (s - x) % 7 ≠ 0),
        ite_eq_right (by omega : (s - x) % 7 ≠ 6),
        hshx, ite_eq_right (by omega), hm_eval (x + 7 * k - s) (by omega) (by omega) (by omega) (by omega) (by omega),
        hsh_eq1 x (by omega) (by omega)]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hnew_swap]
      have h7k : 7 * (k + 1 - 1) = 7 * k := by omega
      have h7k1 : 7 * (k + 1) = 7 * k + 7 := by ring
      have hsh_add := hsh_add7 x (by omega) (by omega)
      rw [hshx] at hsh_add ⊢
      by_cases hle : x + 7 * k ≤ s
      · rw [ite_eq_left hle] at hsh_add ⊢
        rw [hmClosed_step (x + 7 * k) (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hsh_add
      · rw [ite_eq_right hle] at hsh_add ⊢
        rw [hmClosed_step (x + 7 * k - s) (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hsh_add

set_option maxHeartbeats 1200000 in
/-- Exact induction step for `(M')^k`: `mpClosed s (mpPowClosed s k x) = mpPowClosed s (k + 1) x`. -/
theorem mpClosed_mpPowClosed {m k x : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) (hbound : 7 * (k + 1) ≤ 3 * m - 3)
    (hx : x ≤ 3 * m) :
    mpClosed (3 * m) (mpPowClosed (3 * m) k x) = mpPowClosed (3 * m) (k + 1) x := by
  let s := 3 * m
  have hs : 12 ≤ s := by omega
  have hsh_eq := fun v hv1 hv2 => sh_7k (s := s) (k := k) (v := v) (by omega) (by omega) hv1 hv2
  have hsh_eq1 := fun v hv1 hv2 => sh_7k1 (s := s) (k := k) (v := v) (by omega) (by omega) hv1 hv2
  have hmpStep : ∀ v, 1 ≤ v → v ≤ s →
      mpClosed s v =
        if v = 1 then 10 else if v = 2 then 8 else if v = 3 then 9
        else if v = s - 2 then 6 else if v = s - 1 then 5
        else if v = s - 6 then 2 else if v = s - 5 then 3 else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2; unfold mpClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 hs hv1 hv2]
  have hsh_add7 : ∀ v, 1 ≤ v → v ≤ s →
      (if sh v (7 * k) s + 7 ≤ s then sh v (7 * k) s + 7 else sh v (7 * k) s + 7 - s) =
        sh v (7 * (k + 1)) s := by
    intro v hv1 hv2
    rw [show sh v (7 * (k + 1)) s = sh v (7 * ((k + 1 : ℕ) : ℤ)) s by push_cast; rfl]
    rw [hsh_eq v hv1 hv2, hsh_eq1 v hv1 hv2]; split_ifs <;> omega
  change mpClosed s (mpPowClosed s k x) = mpPowClosed s (k + 1) x
  unfold mpPowClosed
  by_cases h0 : x = 0; · simp [h0, mpClosed]
  by_cases h1 : x = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true]; rw [hsh_eq 3 (by omega) (by omega), ite_eq_left (by omega), hsh_eq1 3 (by omega) (by omega), ite_eq_left (by omega), hmpStep (3 + 7 * k) (by omega) (by omega)]; rw_ite
  by_cases h2 : x = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]; rw [hsh_eq 1 (by omega) (by omega), ite_eq_left (by omega), hsh_eq1 1 (by omega) (by omega), ite_eq_left (by omega), hmpStep (1 + 7 * k) (by omega) (by omega)]; rw_ite
  by_cases h3 : x = 3; · subst h3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true]; rw [hsh_eq 2 (by omega) (by omega), ite_eq_left (by omega), hsh_eq1 2 (by omega) (by omega), ite_eq_left (by omega), hmpStep (2 + 7 * k) (by omega) (by omega)]; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; simp only [show s - 2 ≠ 0 by omega, show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, show s - 2 ≠ 3 by omega, ite_false, ite_true]; rw [hsh_eq (s - 1) (by omega) (by omega), ite_eq_right (by omega), hsh_eq1 (s - 1) (by omega) (by omega), ite_eq_right (by omega), hmpStep (s - 1 + 7 * k - s) (by omega) (by omega)]; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; simp only [show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ 3 by omega, show s - 1 ≠ s - 2 by omega, ite_false, ite_true]; rw [hsh_eq (s - 2) (by omega) (by omega), ite_eq_right (by omega), hsh_eq1 (s - 2) (by omega) (by omega), ite_eq_right (by omega), hmpStep (s - 2 + 7 * k - s) (by omega) (by omega)]; rw_ite
  simp only [h0, h1, h2, h3, hm2, hm1, ite_false]
  by_cases ha1 : x = s - 7 * k + 1
  · subst ha1; simp only [ite_true, ite_false, show s - 7 * k + 1 ≠ s - 7 * (k + 1) + 1 by omega, show s - 7 * k + 1 ≠ s - 7 * (k + 1) + 2 by omega, show s - 7 * k + 1 ≠ s - 7 * (k + 1) + 3 by omega]
    rw [show s - 7 * (k + 1 - 1) - 2 = s - 7 * k - 2 by omega,
      show mpClosed s 2 = 8 by rw [hmpStep 2 (by omega) (by omega)]; rw_ite]
    by_cases hle : s - 7 * k + 1 ≤ s - 8
    · rw [ite_eq_left ⟨by omega, hle⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        hsh_eq1 (s - 7 * k + 1) (by omega) (by omega)]; rw_ite
    · rw [ite_eq_right (by omega), hsh_eq1 (s - 7 * k + 1) (by omega) (by omega)]; rw_ite
  by_cases ha2 : x = s - 7 * k + 2
  · subst ha2; simp only [ha1, ite_true, ite_false, show s - 7 * k + 2 ≠ s - 7 * (k + 1) + 1 by omega, show s - 7 * k + 2 ≠ s - 7 * (k + 1) + 2 by omega, show s - 7 * k + 2 ≠ s - 7 * (k + 1) + 3 by omega]
    rw [show s - 7 * (k + 1 - 1) - 2 = s - 7 * k - 2 by omega,
      show mpClosed s 3 = 9 by rw [hmpStep 3 (by omega) (by omega)]; rw_ite]
    by_cases hle : s - 7 * k + 2 ≤ s - 8
    · rw [ite_eq_left ⟨by omega, hle⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        hsh_eq1 (s - 7 * k + 2) (by omega) (by omega)]; rw_ite
    · rw [ite_eq_right (by omega), hsh_eq1 (s - 7 * k + 2) (by omega) (by omega)]; rw_ite
  by_cases ha3 : x = s - 7 * k + 3
  · subst ha3; simp only [ha1, ha2, ite_true, ite_false, show s - 7 * k + 3 ≠ s - 7 * (k + 1) + 1 by omega, show s - 7 * k + 3 ≠ s - 7 * (k + 1) + 2 by omega, show s - 7 * k + 3 ≠ s - 7 * (k + 1) + 3 by omega]
    rw [show s - 7 * (k + 1 - 1) - 2 = s - 7 * k - 2 by omega,
      show mpClosed s 1 = 10 by rw [hmpStep 1 (by omega) (by omega)]; rw_ite]
    by_cases hle : s - 7 * k + 3 ≤ s - 8
    · rw [ite_eq_left ⟨by omega, hle⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        hsh_eq1 (s - 7 * k + 3) (by omega) (by omega)]; rw_ite
    · rw [ite_eq_right (by omega), hsh_eq1 (s - 7 * k + 3) (by omega) (by omega)]; rw_ite
  simp only [ha1, ha2, ha3, ite_false]
  by_cases hswap : s - 7 * (k - 1) - 2 ≤ x ∧ x ≤ s - 8
  · have hswap1 : s - 7 * (k + 1 - 1) - 2 ≤ x ∧ x ≤ s - 8 := by
      have : 7 * (k + 1 - 1) = 7 * k := by omega
      have : 7 * (k - 1) ≤ 7 * k := by omega
      omega
    have hge_k : s - 7 * k + 5 ≤ x := by
      have : 7 * (k - 1) = 7 * k - 7 := by omega
      omega
    have h7k1 : 7 * (k + 1) = 7 * k + 7 := by ring
    have hne1 : x ≠ s - 7 * (k + 1) + 1 := by omega
    have hne2 : x ≠ s - 7 * (k + 1) + 2 := by omega
    have hne3 : x ≠ s - 7 * (k + 1) + 3 := by omega
    rw [ite_eq_left hswap, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_left hswap1]
    by_cases hr0 : (s - 2 - x) % 7 = 0
    · simp only [hr0, ite_true]
      have hw : sh (x + 1) (7 * (k : ℤ)) s = x + 1 + 7 * k - s := by rw [hsh_eq (x + 1) (by omega) (by omega), ite_eq_right (by omega)]
      rw [hw, hmpStep (x + 1 + 7 * k - s) (by omega) (by omega), hsh_eq1 (x + 1) (by omega) (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw_ite
    · simp only [hr0, ite_false]
      by_cases hr6 : (s - 2 - x) % 7 = 6
      · simp only [hr6, ite_true]
        have hw : sh (x - 1) (7 * (k : ℤ)) s = x - 1 + 7 * k - s := by rw [hsh_eq (x - 1) (by omega) (by omega), ite_eq_right (by omega)]
        rw [hw, hmpStep (x - 1 + 7 * k - s) (by omega) (by omega), hsh_eq1 (x - 1) (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw_ite
      · simp only [hr6, ite_false]
        have hw : sh x (7 * (k : ℤ)) s = x + 7 * k - s := by rw [hsh_eq x (by omega) (by omega), ite_eq_right (by omega)]
        rw [hw, hmpStep (x + 7 * k - s) (by omega) (by omega), hsh_eq1 x (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw_ite
  · rw [ite_eq_right hswap]
    have hshx := hsh_eq x (by omega) (by omega)
    by_cases hna1 : x = s - 7 * (k + 1) + 1
    · subst hna1; simp only [ite_true]; rw [hshx, ite_eq_left (by omega), show s - 7 * (k + 1) + 1 + 7 * k = s - 6 by omega, hmpStep (s - 6) (by omega) (by omega)]; rw_ite
    by_cases hna2 : x = s - 7 * (k + 1) + 2
    · subst hna2; simp only [hna1, ite_false, ite_true]; rw [hshx, ite_eq_left (by omega), show s - 7 * (k + 1) + 2 + 7 * k = s - 5 by omega, hmpStep (s - 5) (by omega) (by omega)]; rw_ite
    by_cases hna3 : x = s - 7 * (k + 1) + 3
    · subst hna3; simp only [hna1, hna2, ite_false, ite_true]; rw [hshx, ite_eq_left (by omega), show s - 7 * (k + 1) + 3 + 7 * k = s - 4 by omega, hmpStep (s - 4) (by omega) (by omega)]; rw_ite
    simp only [hna1, hna2, hna3, ite_false]
    by_cases hnm2 : x = s - 7 * k - 2
    · subst hnm2
      have hsub_eq : s - 7 * (k + 1 - 1) - 2 = s - 7 * k - 2 := by omega
      have hmod0 : (s - 2 - (s - 7 * k - 2)) % 7 = 0 := by omega
      have hle_s : s - 7 * k - 2 + 7 * k ≤ s := by omega
      have hsum : s - 7 * k - 2 + 7 * k = s - 2 := by omega
      have hmp_s2 : mpClosed s (s - 2) = 6 := by rw [hmpStep (s - 2) (by omega) (by omega)]; rw_ite
      rw [hsub_eq, ite_eq_left ⟨le_refl _, by omega⟩, ite_eq_left hmod0,
        hsh_eq (s - 7 * k - 2) (by omega) (by omega), ite_eq_left hle_s, hsum, hmp_s2,
        hsh_eq1 (s - 7 * k - 2 + 1) (by omega) (by omega)]; rw_ite
    by_cases hnm1 : x = s - 7 * k - 1
    · subst hnm1
      have hsub_eq : s - 7 * (k + 1 - 1) - 2 = s - 7 * k - 2 := by omega
      have hmod0 : (s - 2 - (s - 7 * k - 1)) % 7 ≠ 0 := by omega
      have hmod6 : (s - 2 - (s - 7 * k - 1)) % 7 = 6 := by omega
      have hle_s : s - 7 * k - 1 + 7 * k ≤ s := by omega
      have hsum : s - 7 * k - 1 + 7 * k = s - 1 := by omega
      have hmp_s1 : mpClosed s (s - 1) = 5 := by rw [hmpStep (s - 1) (by omega) (by omega)]; rw_ite
      rw [hsub_eq, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right hmod0, ite_eq_left hmod6,
        hsh_eq (s - 7 * k - 1) (by omega) (by omega), ite_eq_left hle_s, hsum, hmp_s1,
        hsh_eq1 (s - 7 * k - 1 - 1) (by omega) (by omega)]; rw_ite
    by_cases hnew : s - 7 * (k + 1 - 1) - 2 ≤ x ∧ x ≤ s - 8
    · have h7k : 7 * (k + 1 - 1) = 7 * k := by omega
      have h7km1 : 7 * (k - 1) = 7 * k - 7 := by omega
      have h7k1 : 7 * (k + 1) = 7 * k + 7 := by ring
      have hmod0 : (s - 2 - x) % 7 ≠ 0 := by omega
      have hmod6 : (s - 2 - x) % 7 ≠ 6 := by omega
      rw [ite_eq_left hnew, ite_eq_right hmod0, ite_eq_right hmod6, hshx, hsh_eq1 x (by omega) (by omega)]
      by_cases hle : x + 7 * k ≤ s
      · rw [ite_eq_left hle, hmpStep (x + 7 * k) (by omega) (by omega)]
        have hxeq : x = s - 7 * k := by omega
        subst hxeq; rw_ite
      · rw [ite_eq_right hle, hmpStep (x + 7 * k - s) (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hnew]
      have h7k : 7 * (k + 1 - 1) = 7 * k := by omega
      have h7k1 : 7 * (k + 1) = 7 * k + 7 := by ring
      have hsh_add := hsh_add7 x (by omega) (by omega)
      rw [hshx] at hsh_add ⊢
      by_cases hle : x + 7 * k ≤ s
      · rw [ite_eq_left hle] at hsh_add ⊢
        rw [hmpStep (x + 7 * k) (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hsh_add
      · rw [ite_eq_right hle] at hsh_add ⊢
        rw [hmpStep (x + 7 * k - s) (by omega) (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hsh_add

/-- Exact closed form for `M^k` (`1 ≤ k`, `7k ≤ 3m - 3`, `m ≥ 4`). -/
theorem mPow_eq_closed {m k x : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) (hbound : 7 * k ≤ 3 * m - 3)
    (hx : x ≤ 3 * m) :
    iterPerm (mClosed (3 * m)) k x = mPowClosed (3 * m) k x := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [iterPerm, Nat.zero_add]
      let s := 3 * m
      have hs : 12 ≤ s := by omega
      have hsh7 := fun v hv1 hv2 => sh_add7 hs (v := v) hv1 hv2
      have hsh1 : ∀ v, 1 ≤ v → v ≤ s → sh v (7 * ((1 : ℕ) : ℤ)) s =
          if v + 7 ≤ s then v + 7 else v + 7 - s := fun v hv1 hv2 => by
        simpa using sh_add7 hs hv1 hv2
      change mClosed s x = mPowClosed s 1 x
      unfold mClosed mPowClosed
      by_cases h0 : x = 0; · simp [h0]
      by_cases h1 : x = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true, hsh1 3 (by omega) (by omega)]; split_ifs <;> omega
      by_cases h2 : x = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hsh1 s (by omega) (by omega)]; split_ifs <;> omega
      by_cases h3 : x = 3; · subst h3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true, hsh1 2 (by omega) (by omega)]; split_ifs <;> omega
      by_cases hsx : x = s; · subst hsx; simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega, ite_false, ite_true, hsh1 1 (by omega) (by omega)]; split_ifs <;> omega
      by_cases h6 : x = s - 6; · subst h6; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h5 : x = s - 5; · subst h5; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h4 : x = s - 4; · subst h4; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [h0, h1, h2, h3, hsx, h6, h5, h4, show x ≠ s - 7 * 1 + 1 by omega,
        show x ≠ s - 7 * 1 + 2 by omega, show x ≠ s - 7 * 1 + 3 by omega,
        show ¬(s - 7 * (1 - 1) ≤ x ∧ x ≤ s - 6) by omega, ite_false]
      simp
    | succ k' =>
      rw [iterPerm, ih (by omega) (by omega)]
      exact mClosed_mPowClosed hm (by omega) hbound hx

/-- Exact closed form for `(M')^k` (`1 ≤ k`, `7k ≤ 3m - 3`, `m ≥ 4`). -/
theorem mpPow_eq_closed {m k x : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) (hbound : 7 * k ≤ 3 * m - 3)
    (hx : x ≤ 3 * m) :
    iterPerm (mpClosed (3 * m)) k x = mpPowClosed (3 * m) k x := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [iterPerm, Nat.zero_add]
      let s := 3 * m
      have hs : 12 ≤ s := by omega
      have hsh1 : ∀ v, 1 ≤ v → v ≤ s → sh v (7 * ((1 : ℕ) : ℤ)) s =
          if v + 7 ≤ s then v + 7 else v + 7 - s := fun v hv1 hv2 => by
        simpa using sh_add7 hs hv1 hv2
      change mpClosed s x = mpPowClosed s 1 x
      unfold mpClosed mpPowClosed
      by_cases h0 : x = 0; · simp [h0]
      by_cases h1 : x = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true, hsh1 3 (by omega) (by omega)]; split_ifs <;> omega
      by_cases h2 : x = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hsh1 1 (by omega) (by omega)]; split_ifs <;> omega
      by_cases h3 : x = 3; · subst h3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true, hsh1 2 (by omega) (by omega)]; split_ifs <;> omega
      by_cases hm2 : x = s - 2; · subst hm2; simp only [show s - 2 ≠ 0 by omega, show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, show s - 2 ≠ 3 by omega, ite_false, ite_true, hsh1 (s - 1) (by omega) (by omega)]; split_ifs <;> omega
      by_cases hm1 : x = s - 1; · subst hm1; simp only [show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ 3 by omega, show s - 1 ≠ s - 2 by omega, ite_false, ite_true, hsh1 (s - 2) (by omega) (by omega)]; split_ifs <;> omega
      by_cases h6 : x = s - 6; · subst h6; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      by_cases h5 : x = s - 5; · subst h5; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      by_cases h4 : x = s - 4; · subst h4; repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      simp only [h0, h1, h2, h3, hm2, hm1, h6, h5, h4, show x ≠ s - 7 * 1 + 1 by omega,
        show x ≠ s - 7 * 1 + 2 by omega, show x ≠ s - 7 * 1 + 3 by omega,
        show ¬(s - 7 * (1 - 1) - 2 ≤ x ∧ x ≤ s - 8) by omega, ite_false]
      simp
    | succ k' =>
      rw [iterPerm, ih (by omega) (by omega)]
      exact mpClosed_mpPowClosed hm (by omega) hbound hx

/-! ## 3. Exact Universal `Q1` and `Q2` Identities (`n = 21q + 13`, `s = 21q + 12`, ALL `q ≥ 1`) -/

private theorem ghInv_eval {s x : ℕ} (hx : x ≤ s) :
    ghInv s x =
      if x = 0 then 0 else if x = 1 then 6 else if x = 2 then 5
      else if x = s - 3 then 2 else if x = s - 2 then 3 else if x = s - 1 then 4
      else if x = s then 1 else x + 4 := by
  unfold ghInv
  by_cases h0 : x = 0; · simp [h0]
  by_cases h1 : x = 1; · simp [h1]
  by_cases h2 : x = 2; · simp [h2]
  by_cases hm3 : x = s - 3; · simp [hm3]
  by_cases hm2 : x = s - 2; · simp [hm2]
  by_cases hm1 : x = s - 1; · simp [hm1]
  by_cases hss : x = s; · simp [hss]
  simp only [h0, h1, h2, hm3, hm2, hm1, hss, show x < s by omega, ite_false, ite_true]

private theorem ghInv_gInv_eval {s x : ℕ} (hs : 12 ≤ s) (hx : x ≤ s) :
    ghInv s (gInv s x) =
      if x = 0 then 0 else if x = 1 then 9 else if x = 2 then 8
      else if x = s - 6 then 2 else if x = s - 5 then 3 else if x = s - 4 then 4
      else if x = s - 3 then 1 else if x = s - 2 then 5 else if x = s - 1 then 7
      else if x = s then 6
      else x + 7 := by
  rw [gInv_eq hs hx]
  by_cases h0 : x = 0; · subst h0; simp [ghInv_eval (s := s) (x := 0) (by omega)]
  by_cases h1 : x = 1; · subst h1; simp [ghInv_eval (s := s) (x := 5) (by omega), show (5 : ℕ) ≠ s - 3 by omega, show (5 : ℕ) ≠ s - 2 by omega, show (5 : ℕ) ≠ s - 1 by omega, show (5 : ℕ) ≠ s by omega]
  by_cases h2 : x = 2; · subst h2; simp [ghInv_eval (s := s) (x := 4) (by omega), show (4 : ℕ) ≠ s - 3 by omega, show (4 : ℕ) ≠ s - 2 by omega, show (4 : ℕ) ≠ s - 1 by omega, show (4 : ℕ) ≠ s by omega]
  by_cases hm2 : x = s - 2; · subst hm2; simp [ghInv_eval (s := s) (x := 2) (by omega), show s - 2 ≠ 0 by omega, show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, show s - 2 ≠ s - 6 by omega, show s - 2 ≠ s - 5 by omega, show s - 2 ≠ s - 4 by omega, show s - 2 ≠ s - 3 by omega]
  by_cases hm1 : x = s - 1; · subst hm1; simp [ghInv_eval (s := s) (x := 3) (by omega), show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ s - 6 by omega, show s - 1 ≠ s - 5 by omega, show s - 1 ≠ s - 4 by omega, show s - 1 ≠ s - 3 by omega, show s - 1 ≠ s - 2 by omega, show (3 : ℕ) ≠ s - 3 by omega, show (3 : ℕ) ≠ s - 2 by omega, show (3 : ℕ) ≠ s - 1 by omega, show (3 : ℕ) ≠ s by omega]
  by_cases hss : x = s; · rw [hss]; simp [ghInv_eval (s := s) (x := 1) (by omega), show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ s - 6 by omega, show s ≠ s - 5 by omega, show s ≠ s - 4 by omega, show s ≠ s - 3 by omega, show s ≠ s - 2 by omega, show s ≠ s - 1 by omega]
  simp only [h0, h1, h2, hm2, hm1, hss, ite_false]
  rw [ghInv_eval (by omega : x + 3 ≤ s)]
  by_cases hm6 : x = s - 6; · subst hm6; simp only [ite_true, ite_false, show s - 6 + 3 = s - 3 by omega, show s - 3 ≠ 0 by omega, show s - 3 ≠ 1 by omega, show s - 3 ≠ 2 by omega]
  by_cases hm5 : x = s - 5; · subst hm5; simp only [hm6, ite_true, ite_false, show s - 5 + 3 = s - 2 by omega, show s - 2 ≠ 0 by omega, show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, show s - 2 ≠ s - 3 by omega]
  by_cases hm4 : x = s - 4; · subst hm4; simp only [hm6, hm5, ite_true, ite_false, show s - 4 + 3 = s - 1 by omega, show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ s - 3 by omega, show s - 1 ≠ s - 2 by omega]
  by_cases hm3 : x = s - 3; · subst hm3; simp only [hm6, hm5, hm4, ite_true, ite_false, show s - 3 + 3 = s by omega, show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ s - 3 by omega, show s ≠ s - 2 by omega, show s ≠ s - 1 by omega]
  simp only [hm6, hm5, hm4, hm3, show x + 3 ≠ 0 by omega, show x + 3 ≠ 1 by omega,
    show x + 3 ≠ 2 by omega, show x + 3 ≠ s - 3 by omega, show x + 3 ≠ s - 2 by omega,
    show x + 3 ≠ s - 1 by omega, show x + 3 ≠ s by omega, ite_false]

/-- Exact `t_{s-3} ↦ t_0` row mapping identity for `q1Target` (`s ≥ 12`). -/
theorem q1Target_ts3_eq_t0 {s : ℕ} (hs : 12 ≤ s) :
    ((t1Pref s).rotate (s - 4) ++ [s, 0]).map (q1Target s) = t0Word s := by
  have ht1 : t1Pref s = (1 :: List.range' 3 (s - 6) ++ [s - 3]) ++ [s - 2, s - 1, 2] := by
    unfold t1Pref
    have hr : List.range' 3 (s - 3) = List.range' 3 (s - 6) ++ [s - 3, s - 2, s - 1] := by
      have h := List.range'_append (s := 3) (m := s - 6) (n := 3) (step := 1)
      simp only [Nat.mul_one, Nat.one_mul, show s - 6 + 3 = s - 3 by omega,
        show 3 + (s - 6) = s - 3 by omega] at h
      have h3 : List.range' (s - 3) 3 = [s - 3, s - 2, s - 1] := by
        simp only [List.range'_succ, List.range'_zero]
        refine List.cons.injEq .. |>.mpr ⟨rfl, List.cons.injEq .. |>.mpr ⟨by omega,
          List.cons.injEq .. |>.mpr ⟨by omega, rfl⟩⟩⟩
      rw [h3] at h; exact h.symm
    rw [hr]; simp [List.append_assoc]
  have hlen : (1 :: List.range' 3 (s - 6) ++ [s - 3]).length = s - 4 := by simp; omega
  have hrot : (t1Pref s).rotate (s - 4) = [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 6) ++ [s - 3] := by
    rw [ht1, ← hlen, List.rotate_append_length_eq]; simp [List.append_assoc]
  rw [hrot]
  have hmap_r : ∀ a n, 3 ≤ a → a + n ≤ s - 3 →
      (List.range' a n).map (q1Target s) = List.range' (a + 4) n := by
    intro a n
    induction n generalizing a with
    | zero => intro _ _; simp
    | succ n ih =>
      intro ha hle
      have hq : q1Target s a = a + 4 := by
        unfold q1Target
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left ⟨ha, by omega⟩]
      simp only [List.range'_succ, List.map_cons, hq, ih (a + 1) (by omega) (by omega),
        show a + 1 + 4 = a + 4 + 1 by omega]
  have h1 : q1Target s (s - 2) = 3 := by unfold q1Target; split_ifs <;> omega
  have h2 : q1Target s (s - 1) = 4 := by unfold q1Target; split_ifs <;> omega
  have h3 : q1Target s 2 = 5 := by unfold q1Target; split_ifs <;> omega
  have h4 : q1Target s 1 = 6 := by unfold q1Target; split_ifs <;> omega
  have hm3 : q1Target s (s - 3) = 2 := by unfold q1Target; split_ifs <;> omega
  have h5 : q1Target s s = 1 := by unfold q1Target; split_ifs <;> omega
  have h6 : q1Target s 0 = 0 := by unfold q1Target; simp
  have hrange : (List.range' 3 (s - 6)).map (q1Target s) = List.range' 7 (s - 6) :=
    hmap_r 3 (s - 6) (by omega) (by omega)
  simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil,
    h1, h2, h3, h4, hm3, h5, h6, hrange]
  unfold t0Word
  have htot : List.range' 3 (s - 2) = [3, 4, 5, 6] ++ List.range' 7 (s - 6) := by
    have h' := List.range'_append (s := 3) (m := 4) (n := s - 6) (step := 1)
    simp only [Nat.one_mul, show 4 + (s - 6) = s - 2 by omega, show 3 + 4 = 7 by omega] at h'
    exact h'.symm
  rw [htot]; simp [List.append_assoc]

/-- Exact `t_0 ↦ rot_2(t1Pref ++ [s]) ++ [0]` row mapping identity for `q2Target` (`s ≥ 12`). -/
theorem q2Target_t0_eq_rot_t1 {s : ℕ} (hs : 12 ≤ s) :
    (t0Word s).map (q2Target s) = (t1Pref s ++ [s]).rotate 2 ++ [0] := by
  have hmap_r : ∀ a n, 3 ≤ a → a + n ≤ s - 1 →
      (List.range' a n).map (q2Target s) = List.range' (a + 1) n := by
    intro a n
    induction n generalizing a with
    | zero => intro _ _; simp
    | succ n ih =>
      intro ha hle
      have hq : q2Target s a = a + 1 := by
        unfold q2Target
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left ⟨ha, by omega⟩]
      simp only [List.range'_succ, List.map_cons, hq, ih (a + 1) (by omega) (by omega)]
  have ht0 : t0Word s = List.range' 3 (s - 4) ++ [s - 1, s, 2, 1, 0] := by
    unfold t0Word
    have h := List.range'_append (s := 3) (m := s - 4) (n := 2) (step := 1)
    simp only [Nat.one_mul, show s - 4 + 2 = s - 2 by omega,
      show 3 + (s - 4) = s - 1 by omega] at h
    have h2 : List.range' (s - 1) 2 = [s - 1, s] := by
      simp only [List.range'_succ, List.range'_zero, show s - 1 + 1 = s by omega]
    rw [h2] at h; rw [← h]; simp [List.append_assoc]
  have ht1 : t1Pref s ++ [s] = [1, 3] ++ (List.range' 4 (s - 4) ++ [2, s]) := by
    unfold t1Pref
    have hr : List.range' 3 (s - 3) = 3 :: List.range' 4 (s - 4) := by
      rw [show s - 3 = (s - 4) + 1 by omega, List.range'_succ]
    rw [hr]; simp [List.append_assoc]
  rw [ht0, ht1]
  have hrot : ([1, 3] ++ (List.range' 4 (s - 4) ++ [2, s])).rotate 2 =
      List.range' 4 (s - 4) ++ [2, s, 1, 3] := by
    simpa [List.append_assoc] using
      List.rotate_append_length_eq [1, 3] (List.range' 4 (s - 4) ++ [2, s])
  rw [hrot]
  have hm1 : q2Target s (s - 1) = 2 := by unfold q2Target; split_ifs <;> omega
  have hms : q2Target s s = s := by unfold q2Target; split_ifs <;> omega
  have h2 : q2Target s 2 = 1 := by unfold q2Target; split_ifs <;> omega
  have h1 : q2Target s 1 = 3 := by unfold q2Target; split_ifs <;> omega
  have h0 : q2Target s 0 = 0 := by unfold q2Target; simp
  simp only [List.map_append, List.map_cons, List.map_nil,
    hmap_r 3 (s - 4) (by omega) (by omega), hm1, hms, h2, h1, h0, List.append_assoc]
  rfl

private theorem mPow_k1_eval {q y : ℕ} (hq : 1 ≤ q) (hy : y ≤ 21 * q + 12) :
    let s := 21 * q + 12
    mPowClosed s (3 * q + 1) y =
      if y = 0 then 0 else if y = 1 then s - 2 else if y = 2 then s - 5
      else if y = 3 then s - 3 else if y = s then s - 4
      else if y = 6 then 2 else if y = 7 then 3 else if y = 8 then 1
      else if y = 4 then s - 1 else if y = 5 then s
      else if 12 ≤ y ∧ y ≤ s - 6 then
        if (s - y) % 7 = 0 then y - 4 else if (s - y) % 7 = 6 then y - 6 else y - 5
      else y - 5 := by
  intro s
  have hs : 33 ≤ s := by omega
  have hshk : ∀ v, 1 ≤ v → v ≤ s → sh v (7 * ((3 * q + 1 : ℕ) : ℤ)) s =
      if 6 ≤ v then v - 5 else v + s - 5 := by
    intro v hv1 hv2
    rw [show 7 * ((3 * q + 1 : ℕ) : ℤ) = (s : ℤ) - 5 by omega, sh_sub5 (by omega) hv1 hv2]
  unfold mPowClosed
  by_cases h0 : y = 0; · simp [h0]
  by_cases h1 : y = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true, hshk 3 (by omega) (by omega)]; split_ifs <;> omega
  by_cases h2 : y = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hshk s (by omega) (by omega)]; split_ifs <;> omega
  by_cases h3 : y = 3; · subst h3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true, hshk 2 (by omega) (by omega)]; split_ifs <;> omega
  by_cases hsx : y = s; · subst hsx; simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega, ite_false, ite_true, hshk 1 (by omega) (by omega)]; split_ifs <;> omega
  simp only [h0, h1, h2, h3, hsx, ite_false,
    show s - 7 * (3 * q + 1) + 1 = 6 by omega,
    show s - 7 * (3 * q + 1) + 2 = 7 by omega,
    show s - 7 * (3 * q + 1) + 3 = 8 by omega,
    show s - 7 * (3 * q + 1 - 1) = 12 by omega]
  by_cases h6 : y = 6; · simp [h6]
  by_cases h7 : y = 7; · simp [h7]
  by_cases h8 : y = 8; · simp [h8]
  by_cases h4 : y = 4; · subst h4; simp only [show (4 : ℕ) ≠ 6 by omega, show (4 : ℕ) ≠ 7 by omega, show (4 : ℕ) ≠ 8 by omega, ite_false, ite_true, hshk 4 (by omega) (by omega)]; split_ifs <;> omega
  by_cases h5 : y = 5; · subst h5; simp only [show (5 : ℕ) ≠ 6 by omega, show (5 : ℕ) ≠ 7 by omega, show (5 : ℕ) ≠ 8 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false, ite_true, hshk 5 (by omega) (by omega)]; split_ifs <;> omega
  simp only [h6, h7, h8, h4, h5, ite_false]
  by_cases hsw : 12 ≤ y ∧ y ≤ s - 6
  · rw [ite_eq_left hsw, ite_eq_left hsw]
    split_ifs <;> first | rw [hshk _ (by omega) (by omega)] | omega
    all_goals split_ifs <;> omega
  · rw [ite_eq_right hsw, ite_eq_right hsw, hshk y (by omega) hy]; split_ifs <;> omega

private theorem mpPow_k1_eval {q y : ℕ} (hq : 1 ≤ q) (hy : y ≤ 21 * q + 12) :
    let s := 21 * q + 12
    mpPowClosed s (3 * q + 1) y =
      if y = 0 then 0 else if y = 1 then s - 2 else if y = 2 then s - 4
      else if y = 3 then s - 3 else if y = s - 2 then s - 6 else if y = s - 1 then s - 7
      else if y = 6 then 2 else if y = 7 then 3 else if y = 8 then 1
      else if y = 4 then s - 1 else if y = 5 then s
      else if 10 ≤ y ∧ y ≤ s - 8 then
        if (s - 2 - y) % 7 = 0 then y - 4 else if (s - 2 - y) % 7 = 6 then y - 6 else y - 5
      else y - 5 := by
  intro s
  have hs : 33 ≤ s := by omega
  have hshk : ∀ v, 1 ≤ v → v ≤ s → sh v (7 * ((3 * q + 1 : ℕ) : ℤ)) s =
      if 6 ≤ v then v - 5 else v + s - 5 := by
    intro v hv1 hv2
    rw [show 7 * ((3 * q + 1 : ℕ) : ℤ) = (s : ℤ) - 5 by omega, sh_sub5 (by omega) hv1 hv2]
  unfold mpPowClosed
  by_cases h0 : y = 0; · simp [h0]
  by_cases h1 : y = 1; · subst h1; simp only [Nat.one_ne_zero, ite_false, ite_true, hshk 3 (by omega) (by omega)]; split_ifs <;> omega
  by_cases h2 : y = 2; · subst h2; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hshk 1 (by omega) (by omega)]; split_ifs <;> omega
  by_cases h3 : y = 3; · subst h3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true, hshk 2 (by omega) (by omega)]; split_ifs <;> omega
  by_cases hm2 : y = s - 2; · subst hm2; simp only [show s - 2 ≠ 0 by omega, show s - 2 ≠ 1 by omega, show s - 2 ≠ 2 by omega, show s - 2 ≠ 3 by omega, ite_false, ite_true, hshk (s - 1) (by omega) (by omega)]; split_ifs <;> omega
  by_cases hm1 : y = s - 1; · subst hm1; simp only [show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 1 ≠ 2 by omega, show s - 1 ≠ 3 by omega, show s - 1 ≠ s - 2 by omega, ite_false, ite_true, hshk (s - 2) (by omega) (by omega)]; split_ifs <;> omega
  simp only [h0, h1, h2, h3, hm2, hm1, ite_false,
    show s - 7 * (3 * q + 1) + 1 = 6 by omega,
    show s - 7 * (3 * q + 1) + 2 = 7 by omega,
    show s - 7 * (3 * q + 1) + 3 = 8 by omega,
    show s - 7 * (3 * q + 1 - 1) - 2 = 10 by omega]
  by_cases h6 : y = 6; · simp [h6]
  by_cases h7 : y = 7; · simp [h7]
  by_cases h8 : y = 8; · simp [h8]
  by_cases h4 : y = 4; · subst h4; simp only [show (4 : ℕ) ≠ 6 by omega, show (4 : ℕ) ≠ 7 by omega, show (4 : ℕ) ≠ 8 by omega, ite_false, ite_true, hshk 4 (by omega) (by omega)]; split_ifs <;> omega
  by_cases h5 : y = 5; · subst h5; simp only [show (5 : ℕ) ≠ 6 by omega, show (5 : ℕ) ≠ 7 by omega, show (5 : ℕ) ≠ 8 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false, ite_true, hshk 5 (by omega) (by omega)]; split_ifs <;> omega
  simp only [h6, h7, h8, h4, h5, ite_false]
  by_cases hsw : 10 ≤ y ∧ y ≤ s - 8
  · rw [ite_eq_left hsw, ite_eq_left hsw]
    split_ifs <;> first | rw [hshk _ (by omega) (by omega)] | omega
    all_goals split_ifs <;> omega
  · rw [ite_eq_right hsw, ite_eq_right hsw, hshk y (by omega) hy]; split_ifs <;> omega

private theorem mClosed_eval {s v : ℕ} (hs : 12 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    mClosed s v =
      if v = 1 then 10 else if v = 2 then 7 else if v = 3 then 9
      else if v = s then 8 else if v = s - 6 then 2 else if v = s - 5 then 3
      else if v = s - 4 then 1
      else if v + 7 ≤ s then v + 7 else v + 7 - s := by
  unfold mClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 hs hv1 hv2]

private theorem mpClosed_eval {s v : ℕ} (hs : 12 ≤ s) (hv1 : 1 ≤ v) (hv2 : v ≤ s) :
    mpClosed s v =
      if v = 1 then 10 else if v = 2 then 8 else if v = 3 then 9
      else if v = s - 2 then 6 else if v = s - 1 then 5
      else if v = s - 6 then 2 else if v = s - 5 then 3 else if v = s - 4 then 1
      else if v + 7 ≤ s then v + 7 else v + 7 - s := by
  unfold mpClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 hs hv1 hv2]

private theorem eval_mPow_val {q y : ℕ} (hq : 1 ≤ q) (hy : y ≤ 21 * q + 12) :
    let s := 21 * q + 12
    mPowClosed s (3 * q + 1) y =
      if y = 0 then 0 else if y = 1 then s - 2 else if y = 2 then s - 5
      else if y = 3 then s - 3 else if y = s then s - 4
      else if y = 6 then 2 else if y = 7 then 3 else if y = 8 then 1
      else if y = 4 then s - 1 else if y = 5 then s
      else if 12 ≤ y ∧ y ≤ s - 6 then
        if (s - y) % 7 = 0 then y - 4 else if (s - y) % 7 = 6 then y - 6 else y - 5
      else y - 5 := mPow_k1_eval hq hy

private theorem mpClosed_mid {s v : ℕ} (hs : 33 ≤ s) (h1 : 4 ≤ v) (h2 : v ≤ s - 7) :
    mpClosed s v = v + 7 := by
  rw [mpClosed_eval (by omega) (by omega) (by omega)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem mClosed_mid {s v : ℕ} (hs : 33 ≤ s) (h1 : 4 ≤ v) (h2 : v ≤ s - 7) :
    mClosed s v = v + 7 := by
  rw [mClosed_eval (by omega) (by omega) (by omega)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem mPow_mid {q v : ℕ} (hq : 1 ≤ q) (h1 : 9 ≤ v) (h2 : v ≤ 21 * q + 12 - 1) :
    mPowClosed (21 * q + 12) (3 * q + 1) v =
      if 12 ≤ v ∧ v ≤ 21 * q + 12 - 6 then
        if (21 * q + 12 - v) % 7 = 0 then v - 4
        else if (21 * q + 12 - v) % 7 = 6 then v - 6 else v - 5
      else v - 5 := by
  rw [mPow_k1_eval hq (by omega)]
  repeat (rw [ite_eq_right (by omega)])

private theorem mpPow_mid {q v : ℕ} (hq : 1 ≤ q) (h1 : 9 ≤ v) (h2 : v ≤ 21 * q + 12) (hm2 : v ≠ 21 * q + 10) (hm1 : v ≠ 21 * q + 11) :
    mpPowClosed (21 * q + 12) (3 * q + 1) v =
      if 10 ≤ v ∧ v ≤ 21 * q + 12 - 8 then
        if (21 * q + 12 - 2 - v) % 7 = 0 then v - 4
        else if (21 * q + 12 - 2 - v) % 7 = 6 then v - 6 else v - 5
      else v - 5 := by
  rw [mpPow_k1_eval hq h2]
  repeat (rw [ite_eq_right (by omega)])

set_option maxHeartbeats 600000 in
/-- Exact `Q1` identity for ALL `q ≥ 1` (`s = 21q + 12`, `k1 = 3q + 1`, `k2 = 3q + 2`). -/
theorem q1_mod21_r4_eq_target {q x : ℕ} (hq : 1 ≤ q) (hx : x ≤ 21 * q + 12) :
    let s := 21 * q + 12
    iterPerm (mClosed s) (3 * q + 1) (iterPerm (mpClosed s) (3 * q + 2) (ghInv s (gInv s x))) =
      q1Target s x := by
  intro s
  let m := 7 * q + 4
  let k1 := 3 * q + 1
  have hs_eq : s = 3 * m := by omega
  have hm : 4 ≤ m := by omega
  have hs : 33 ≤ s := by omega
  have hk1 : 1 ≤ k1 := by omega
  have hb : 7 * k1 ≤ 3 * m - 3 := by omega
  have hgi_le : gInv s x ≤ s := by rw [gInv_eq (by omega) hx]; solve_ite_le
  have hgg_le : ghInv s (gInv s x) ≤ s := by rw [ghInv_eval hgi_le]; solve_ite_le
  have hmp_le : ∀ y, y ≤ s → mpClosed s y ≤ s := fun y hy => by
    by_cases h0 : y = 0; · subst h0; simp [mpClosed]
    rw [mpClosed_eval (by omega) (by omega) hy]; solve_ite_le
  have hmpPow_le : ∀ y, y ≤ s → mpPowClosed s k1 y ≤ s := fun y hy => by
    rw [mpPow_k1_eval hq hy]
    by_cases h1 : y = 0; · subst h1; rw_ite
    by_cases h2 : y = 1; · subst h2; rw_ite
    by_cases h3 : y = 2; · subst h3; rw_ite
    by_cases h4 : y = 3; · subst h4; rw_ite
    by_cases h5 : y = s - 2; · subst h5; rw_ite
    by_cases h6 : y = s - 1; · subst h6; rw_ite
    by_cases h7 : y = 6; · subst h7; rw_ite
    by_cases h8 : y = 7; · subst h8; rw_ite
    by_cases h9 : y = 8; · subst h9; rw_ite
    by_cases h10 : y = 4; · subst h10; rw_ite
    by_cases h11 : y = 5; · subst h11; rw_ite
    repeat (rw [ite_eq_right (by omega)])
    by_cases hsw : 10 ≤ y ∧ y ≤ s - 8
    · rw [ite_eq_left hsw]; solve_ite_le
    · rw [ite_eq_right hsw]; omega
  have hstep1 : iterPerm (mpClosed s) (3 * q + 2) (ghInv s (gInv s x)) =
      mpClosed s (mpPowClosed s k1 (ghInv s (gInv s x))) := by
    rw [show 3 * q + 2 = k1 + 1 by omega, iterPerm, hs_eq, mpPow_eq_closed hm hk1 hb (by rw [← hs_eq]; exact hgg_le)]
  rw [hstep1, hs_eq, mPow_eq_closed hm hk1 hb (by rw [← hs_eq]; exact hmp_le _ (hmpPow_le _ hgg_le)), ← hs_eq]
  have hmP_le9 : ∀ v, 1 ≤ v → v ≤ 8 →
      mpPowClosed s k1 v =
        if v = 1 then s - 2 else if v = 2 then s - 4 else if v = 3 then s - 3
        else if v = 4 then s - 1 else if v = 5 then s
        else if v = 6 then 2 else if v = 7 then 3 else 1 := by
    intro v hv1 hv2; rw [mpPow_k1_eval hq (by omega)]
    by_cases h1 : v = 1; · subst h1; rw_ite
    by_cases h2 : v = 2; · subst h2; rw_ite
    by_cases h3 : v = 3; · subst h3; rw_ite
    by_cases h4 : v = 4; · subst h4; rw_ite
    by_cases h5 : v = 5; · subst h5; rw_ite
    by_cases h6 : v = 6; · subst h6; rw_ite
    by_cases h7 : v = 7; · subst h7; rw_ite
    have h8 : v = 8 := (by omega); subst h8; rw_ite
  have hmPow_sm : ∀ v, 1 ≤ v → v ≤ 8 →
      mPowClosed s k1 v =
        if v = 1 then s - 2 else if v = 2 then s - 5 else if v = 3 then s - 3
        else if v = 4 then s - 1 else if v = 5 then s
        else if v = 6 then 2 else if v = 7 then 3 else 1 := by
    intro v hv1 hv2; rw [mPow_k1_eval hq (by omega)]
    by_cases h1 : v = 1; · subst h1; rw_ite
    by_cases h2 : v = 2; · subst h2; rw_ite
    by_cases h3 : v = 3; · subst h3; rw_ite
    by_cases h4 : v = 4; · subst h4; rw_ite
    by_cases h5 : v = 5; · subst h5; rw_ite
    by_cases h6 : v = 6; · subst h6; rw_ite
    by_cases h7 : v = 7; · subst h7; rw_ite
    have h8 : v = 8 := (by omega); subst h8; rw_ite
  have hmPow_hi : ∀ v, s - 5 ≤ v → v ≤ s →
      mPowClosed s k1 v = if v = s then s - 4 else v - 5 := by
    intro v hv1 hv2; rw [mPow_k1_eval hq hv2]
    by_cases hss : v = s
    · subst hss; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
    · repeat (first | (rw [ite_eq_right (by omega)]) | rfl)
  have hmp_pt : ∀ v, 1 ≤ v → v ≤ s →
      mpClosed s v =
        if v = 1 then 10 else if v = 2 then 8 else if v = 3 then 9
        else if v = s - 2 then 6 else if v = s - 1 then 5
        else if v = s - 6 then 2 else if v = s - 5 then 3 else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := fun v hv1 hv2 => mpClosed_eval (by omega) hv1 hv2
  have hcomp : ∀ w, 1 ≤ w → w ≤ s →
      mPowClosed s k1 (mpClosed s (mpPowClosed s k1 w)) =
        if w = 1 then 2 else if w = 2 then s - 2 else if w = 3 then s - 1
        else if w = 4 then s else if w = 5 then 3 else if w = 6 then 1
        else if w = 7 then 4 else if w = 8 then 5 else if w = 9 then 6
        else w - 3 := by
    intro w hw1 hw2
    by_cases w1 : w = 1; · subst w1; rw [hmP_le9 1 (by omega) (by omega)]; simp only [ite_true]; rw [hmp_pt (s - 2) (by omega) (by omega)]; rw_ite; rw [hmPow_sm 6 (by omega) (by omega)]; rw_ite
    by_cases w2 : w = 2; · subst w2; rw [hmP_le9 2 (by omega) (by omega)]; simp only [show (2:ℕ)≠1 by omega, ite_false, ite_true]; rw [hmp_pt (s - 4) (by omega) (by omega)]; rw_ite; rw [hmPow_sm 1 (by omega) (by omega)]; rw_ite
    by_cases w3 : w = 3; · subst w3; rw [hmP_le9 3 (by omega) (by omega)]; simp only [show (3:ℕ)≠1 by omega, show (3:ℕ)≠2 by omega, ite_false, ite_true]; rw [hmp_pt (s - 3) (by omega) (by omega)]; rw_ite; rw [show s - 3 + 7 - s = 4 by omega, hmPow_sm 4 (by omega) (by omega)]; rw_ite
    by_cases w4 : w = 4; · subst w4; rw [hmP_le9 4 (by omega) (by omega)]; simp only [show (4:ℕ)≠1 by omega, show (4:ℕ)≠2 by omega, show (4:ℕ)≠3 by omega, ite_false, ite_true]; rw [hmp_pt (s - 1) (by omega) (by omega)]; rw_ite; rw [hmPow_sm 5 (by omega) (by omega)]; rw_ite
    by_cases w5 : w = 5; · subst w5; rw [hmP_le9 5 (by omega) (by omega)]; simp only [show (5:ℕ)≠1 by omega, show (5:ℕ)≠2 by omega, show (5:ℕ)≠3 by omega, show (5:ℕ)≠4 by omega, ite_false, ite_true]; rw [hmp_pt s (by omega) (by omega)]; rw_ite; rw [show s + 7 - s = 7 by omega, hmPow_sm 7 (by omega) (by omega)]; rw_ite
    by_cases w6 : w = 6; · subst w6; rw [hmP_le9 6 (by omega) (by omega)]; simp only [show (6:ℕ)≠1 by omega, show (6:ℕ)≠2 by omega, show (6:ℕ)≠3 by omega, show (6:ℕ)≠4 by omega, show (6:ℕ)≠5 by omega, ite_false, ite_true]; rw [hmp_pt 2 (by omega) (by omega)]; simp only [show (2:ℕ)≠1 by omega, ite_false, ite_true]; rw [hmPow_sm 8 (by omega) (by omega)]; rw_ite
    by_cases w7 : w = 7; · subst w7; rw [hmP_le9 7 (by omega) (by omega)]; simp only [show (7:ℕ)≠1 by omega, show (7:ℕ)≠2 by omega, show (7:ℕ)≠3 by omega, show (7:ℕ)≠4 by omega, show (7:ℕ)≠5 by omega, show (7:ℕ)≠6 by omega, ite_false, ite_true]; rw [hmp_pt 3 (by omega) (by omega)]; simp only [show (3:ℕ)≠1 by omega, show (3:ℕ)≠2 by omega, ite_false, ite_true]; rw [mPow_mid hq (by omega) (by omega)]; rw_ite
    by_cases w8 : w = 8; · subst w8; rw [hmP_le9 8 (by omega) (by omega)]; simp only [show (8:ℕ)≠1 by omega, show (8:ℕ)≠2 by omega, show (8:ℕ)≠3 by omega, show (8:ℕ)≠4 by omega, show (8:ℕ)≠5 by omega, show (8:ℕ)≠6 by omega, show (8:ℕ)≠7 by omega, ite_false, ite_true]; rw [hmp_pt 1 (by omega) (by omega)]; simp only [ite_true]; rw [mPow_mid hq (by omega) (by omega)]; rw_ite
    by_cases w9 : w = 9; · subst w9; rw [mpPow_mid hq (by omega) (by omega) (by omega) (by omega)]; rw [ite_eq_right (by omega)]; rw [mpClosed_mid hs (by omega) (by omega)]; rw [mPow_mid hq (by omega) (by omega)]; rw [ite_eq_right (by omega)]; simp
    simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, ite_false]
    by_cases wm2 : w = s - 2
    · subst wm2; rw [mpPow_k1_eval hq (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rw [hmp_pt (s - 6) (by omega) (by omega)]; repeat first | rw [ite_eq_left rfl] | rw [ite_eq_right (by omega)]
      rw [hmPow_sm 2 (by omega) (by omega)]; simp; omega
    by_cases wm1 : w = s - 1
    · subst wm1; rw [mpPow_k1_eval hq (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rw [hmp_pt (s - 7) (by omega) (by omega)]; rw_ite
      rw [show s - 7 + 7 = s by omega, hmPow_hi s (by omega) (by omega)]; rw_ite
    by_cases hmid : w ≤ s - 8
    · rw [mpPow_mid hq (by omega) hw2 wm2 wm1, ite_eq_left ⟨by omega, hmid⟩]
      by_cases hr0 : (s - 2 - w) % 7 = 0
      · rw [ite_eq_left hr0, mpClosed_mid hs (by omega) (by omega), mPow_mid hq (by omega) (by omega)]
        rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · rw [ite_eq_right hr0]
        by_cases hr6 : (s - 2 - w) % 7 = 6
        · rw [ite_eq_left hr6, mpClosed_mid hs (by omega) (by omega), mPow_mid hq (by omega) (by omega)]
          rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right hr6, mpClosed_mid hs (by omega) (by omega), mPow_mid hq (by omega) (by omega)]
          rw [show w - 5 + 7 = w + 2 by omega]
          by_cases h12 : 12 ≤ w + 2 ∧ w + 2 ≤ s - 6
          · rw [ite_eq_left h12, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          · rw [ite_eq_right h12]; omega
    · rw [mpPow_mid hq (by omega) hw2 wm2 wm1, ite_eq_right (by omega)]
      by_cases ws7 : w = s - 7; · subst ws7; rw [mpClosed_mid hs (by omega) (by omega), show s - 7 - 5 + 7 = s - 5 by omega, hmPow_hi (s - 5) (by omega) (by omega)]; rw_ite
      by_cases ws6 : w = s - 6; · subst ws6; rw [mpClosed_mid hs (by omega) (by omega), show s - 6 - 5 + 7 = s - 4 by omega, hmPow_hi (s - 4) (by omega) (by omega)]; rw_ite
      by_cases ws5 : w = s - 5; · subst ws5; rw [mpClosed_mid hs (by omega) (by omega), show s - 5 - 5 + 7 = s - 3 by omega, hmPow_hi (s - 3) (by omega) (by omega)]; rw_ite
      by_cases ws4 : w = s - 4; · subst ws4; rw [mpClosed_mid hs (by omega) (by omega), show s - 4 - 5 + 7 = s - 2 by omega, hmPow_hi (s - 2) (by omega) (by omega)]; rw_ite
      by_cases ws3 : w = s - 3; · subst ws3; rw [mpClosed_mid hs (by omega) (by omega), show s - 3 - 5 + 7 = s - 1 by omega, hmPow_hi (s - 1) (by omega) (by omega)]; rw_ite
      have wss : w = s := (by omega); subst wss
      rw [hmp_pt (s - 5) (by omega) (by omega)]; rw_ite
      rw [hmPow_sm 3 (by omega) (by omega)]; rw_ite
  rw [ghInv_gInv_eval (by omega) hx]
  by_cases h0 : x = 0; · subst h0; simp [mpPowClosed, mpClosed, mPowClosed, q1Target]
  by_cases h1 : x = 1; · subst h1; rw [show (if 1 = 0 then _ else _) = 9 by rw_ite, hcomp 9 (by omega) (by omega)]; unfold q1Target; rw_ite
  by_cases h2 : x = 2; · subst h2; rw [show (if 2 = 0 then _ else _) = 8 by rw_ite, hcomp 8 (by omega) (by omega)]; unfold q1Target; rw_ite
  by_cases hmid : 3 ≤ x ∧ x ≤ s - 4
  · by_cases hm6 : x = s - 6; · subst hm6; rw [show (if s - 6 = 0 then _ else _) = 2 by rw_ite, hcomp 2 (by omega) (by omega)]; unfold q1Target; rw_ite
    by_cases hm5 : x = s - 5; · subst hm5; rw [show (if s - 5 = 0 then _ else _) = 3 by rw_ite, hcomp 3 (by omega) (by omega)]; unfold q1Target; rw_ite
    by_cases hm4 : x = s - 4; · subst hm4; rw [show (if s - 4 = 0 then _ else _) = 4 by rw_ite, hcomp 4 (by omega) (by omega)]; unfold q1Target; rw_ite
    rw [show (if x = 0 then _ else _) = x + 7 by rw_ite, hcomp (x + 7) (by omega) (by omega)]; unfold q1Target; rw_ite
  by_cases hm3 : x = s - 3; · subst hm3; rw [show (if s - 3 = 0 then _ else _) = 1 by rw_ite, hcomp 1 (by omega) (by omega)]; unfold q1Target; rw_ite
  by_cases hm2 : x = s - 2; · subst hm2; rw [show (if s - 2 = 0 then _ else _) = 5 by rw_ite, hcomp 5 (by omega) (by omega)]; unfold q1Target; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw [show (if s - 1 = 0 then _ else _) = 7 by rw_ite, hcomp 7 (by omega) (by omega)]; unfold q1Target; rw_ite
  have hss : x = s := (by omega); subst hss; rw [show (if s = 0 then _ else _) = 6 by rw_ite, hcomp 6 (by omega) (by omega)]; unfold q1Target; rw_ite

/-- Exact `Q2` identity for ALL `q ≥ 1` (`s = 21q + 12`, `k1 = 3q + 1`, `k2 = 3q + 2`). -/
theorem q2_mod21_r4_eq_target {q x : ℕ} (hq : 1 ≤ q) (hx : x ≤ 21 * q + 12) :
    let s := 21 * q + 12
    iterPerm (mClosed s) (3 * q + 2) (iterPerm (mpClosed s) (3 * q + 1) (ghInv s x)) =
      q2Target s x := by
  intro s
  let m := 7 * q + 4
  let k1 := 3 * q + 1
  have hs_eq : s = 3 * m := by omega
  have hm : 4 ≤ m := by omega
  have hs : 33 ≤ s := by omega
  have hk1 : 1 ≤ k1 := by omega
  have hb : 7 * k1 ≤ 3 * m - 3 := by omega
  have hgh_le : ghInv s x ≤ s := by rw [ghInv_eval hx]; solve_ite_le
  have hmpPow_le : ∀ y, y ≤ s → mpPowClosed s k1 y ≤ s := fun y hy => by
    rw [mpPow_k1_eval hq hy]
    by_cases h1 : y = 0; · subst h1; rw_ite
    by_cases h2 : y = 1; · subst h2; rw_ite
    by_cases h3 : y = 2; · subst h3; rw_ite
    by_cases h4 : y = 3; · subst h4; rw_ite
    by_cases h5 : y = s - 2; · subst h5; rw_ite
    by_cases h6 : y = s - 1; · subst h6; rw_ite
    by_cases h7 : y = 6; · subst h7; rw_ite
    by_cases h8 : y = 7; · subst h8; rw_ite
    by_cases h9 : y = 8; · subst h9; rw_ite
    by_cases h10 : y = 4; · subst h10; rw_ite
    by_cases h11 : y = 5; · subst h11; rw_ite
    repeat (rw [ite_eq_right (by omega)])
    by_cases hsw : 10 ≤ y ∧ y ≤ s - 8
    · rw [ite_eq_left hsw]; solve_ite_le
    · rw [ite_eq_right hsw]; omega
  have hstep1 : iterPerm (mClosed s) (3 * q + 2) (iterPerm (mpClosed s) (3 * q + 1) (ghInv s x)) =
      mClosed s (mPowClosed s k1 (mpPowClosed s k1 (ghInv s x))) := by
    rw [show 3 * q + 2 = k1 + 1 by omega, iterPerm, hs_eq,
      mpPow_eq_closed hm hk1 hb (by rw [← hs_eq]; exact hgh_le),
      mPow_eq_closed hm hk1 hb (by rw [← hs_eq]; exact hmpPow_le _ hgh_le)]
  rw [hstep1]
  have hmP_sm : ∀ v, 1 ≤ v → v ≤ 8 →
      mpPowClosed s k1 v =
        if v = 1 then s - 2 else if v = 2 then s - 4 else if v = 3 then s - 3
        else if v = 4 then s - 1 else if v = 5 then s
        else if v = 6 then 2 else if v = 7 then 3 else 1 := by
    intro v hv1 hv2; rw [mpPow_k1_eval hq (by omega)]
    by_cases h1 : v = 1; · subst h1; rw_ite
    by_cases h2 : v = 2; · subst h2; rw_ite
    by_cases h3 : v = 3; · subst h3; rw_ite
    by_cases h4 : v = 4; · subst h4; rw_ite
    by_cases h5 : v = 5; · subst h5; rw_ite
    by_cases h6 : v = 6; · subst h6; rw_ite
    by_cases h7 : v = 7; · subst h7; rw_ite
    have h8 : v = 8 := (by omega); subst h8; rw_ite
  have hmPow_sm : ∀ v, 1 ≤ v → v ≤ 8 →
      mPowClosed s k1 v =
        if v = 1 then s - 2 else if v = 2 then s - 5 else if v = 3 then s - 3
        else if v = 4 then s - 1 else if v = 5 then s
        else if v = 6 then 2 else if v = 7 then 3 else 1 := by
    intro v hv1 hv2; rw [mPow_k1_eval hq (by omega)]
    by_cases h1 : v = 1; · subst h1; rw_ite
    by_cases h2 : v = 2; · subst h2; rw_ite
    by_cases h3 : v = 3; · subst h3; rw_ite
    by_cases h4 : v = 4; · subst h4; rw_ite
    by_cases h5 : v = 5; · subst h5; rw_ite
    by_cases h6 : v = 6; · subst h6; rw_ite
    by_cases h7 : v = 7; · subst h7; rw_ite
    have h8 : v = 8 := (by omega); subst h8; rw_ite
  have hmPow_hi : ∀ v, s - 5 ≤ v → v ≤ s →
      mPowClosed s k1 v = if v = s then s - 4 else v - 5 := by
    intro v hv1 hv2; rw [mPow_k1_eval hq hv2]
    by_cases hss : v = s
    · subst hss; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
    · repeat (first | (rw [ite_eq_right (by omega)]) | rfl)
  have hm_pt : ∀ v, 1 ≤ v → v ≤ s →
      mClosed s v =
        if v = 1 then 10 else if v = 2 then 7 else if v = 3 then 9
        else if v = s then 8 else if v = s - 6 then 2 else if v = s - 5 then 3
        else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := fun v hv1 hv2 => mClosed_eval (by omega) hv1 hv2
  have hcomp : ∀ w, 1 ≤ w → w ≤ s →
      mClosed s (mPowClosed s k1 (mpPowClosed s k1 w)) =
        if w = 1 then s else if w = 2 then s - 2 else if w = 3 then s - 1
        else if w = 4 then 2 else if w = 5 then 1 else if w = 6 then 3
        else w - 3 := by
    intro w hw1 hw2
    by_cases w1 : w = 1; · subst w1; rw [hmP_sm 1 (by omega) (by omega)]; simp only [ite_true]; rw [hmPow_hi (s - 2) (by omega) (by omega), ite_eq_right (by omega), mClosed_mid hs (by omega) (by omega)]; omega
    by_cases w2 : w = 2; · subst w2; rw [hmP_sm 2 (by omega) (by omega)]; simp only [show (2:ℕ)≠1 by omega, ite_false, ite_true]; rw [hmPow_hi (s - 4) (by omega) (by omega), ite_eq_right (by omega), mClosed_mid hs (by omega) (by omega)]; omega
    by_cases w3 : w = 3; · subst w3; rw [hmP_sm 3 (by omega) (by omega)]; simp only [show (3:ℕ)≠1 by omega, show (3:ℕ)≠2 by omega, ite_false, ite_true]; rw [hmPow_hi (s - 3) (by omega) (by omega), ite_eq_right (by omega), mClosed_mid hs (by omega) (by omega)]; omega
    by_cases w4 : w = 4; · subst w4; rw [hmP_sm 4 (by omega) (by omega)]; simp only [show (4:ℕ)≠1 by omega, show (4:ℕ)≠2 by omega, show (4:ℕ)≠3 by omega, ite_false, ite_true]; rw [hmPow_hi (s - 1) (by omega) (by omega), ite_eq_right (by omega), show s - 1 - 5 = s - 6 by omega, hm_pt (s - 6) (by omega) (by omega)]; rw_ite
    by_cases w5 : w = 5; · subst w5; rw [hmP_sm 5 (by omega) (by omega)]; simp only [show (5:ℕ)≠1 by omega, show (5:ℕ)≠2 by omega, show (5:ℕ)≠3 by omega, show (5:ℕ)≠4 by omega, ite_false, ite_true]; rw [hmPow_hi s (by omega) (by omega), ite_eq_left rfl, hm_pt (s - 4) (by omega) (by omega)]; rw_ite
    by_cases w6 : w = 6; · subst w6; rw [hmP_sm 6 (by omega) (by omega)]; simp only [show (6:ℕ)≠1 by omega, show (6:ℕ)≠2 by omega, show (6:ℕ)≠3 by omega, show (6:ℕ)≠4 by omega, show (6:ℕ)≠5 by omega, ite_false, ite_true]; rw [hmPow_sm 2 (by omega) (by omega)]; rw_ite; rw [hm_pt (s - 5) (by omega) (by omega)]; rw_ite
    by_cases w7 : w = 7; · subst w7; rw [hmP_sm 7 (by omega) (by omega)]; simp only [show (7:ℕ)≠1 by omega, show (7:ℕ)≠2 by omega, show (7:ℕ)≠3 by omega, show (7:ℕ)≠4 by omega, show (7:ℕ)≠5 by omega, show (7:ℕ)≠6 by omega, ite_false, ite_true]; rw [hmPow_sm 3 (by omega) (by omega)]; rw_ite; rw [hm_pt (s - 3) (by omega) (by omega)]; rw_ite
    by_cases w8 : w = 8; · subst w8; rw [hmP_sm 8 (by omega) (by omega)]; simp only [show (8:ℕ)≠1 by omega, show (8:ℕ)≠2 by omega, show (8:ℕ)≠3 by omega, show (8:ℕ)≠4 by omega, show (8:ℕ)≠5 by omega, show (8:ℕ)≠6 by omega, show (8:ℕ)≠7 by omega, ite_false, ite_true]; rw [hmPow_sm 1 (by omega) (by omega)]; rw_ite; rw [hm_pt (s - 2) (by omega) (by omega)]; rw_ite
    by_cases w9 : w = 9; · subst w9; rw [mpPow_mid hq (by omega) (by omega) (by omega) (by omega), ite_eq_right (by omega), hmPow_sm 4 (by omega) (by omega)]; rw_ite; rw [hm_pt (s - 1) (by omega) (by omega)]; rw_ite
    simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, ite_false]
    by_cases wm2 : w = s - 2
    · subst wm2; rw [mpPow_k1_eval hq (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rw [mPow_mid hq (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [mClosed_mid hs (by omega) (by omega)]; omega
    by_cases wm1 : w = s - 1
    · subst wm1; rw [mpPow_k1_eval hq (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rw [mPow_mid hq (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
      rw [mClosed_mid hs (by omega) (by omega)]; omega
    by_cases hmid : w ≤ s - 8
    · rw [mpPow_mid hq (by omega) hw2 wm2 wm1, ite_eq_left ⟨by omega, hmid⟩]
      by_cases hr0 : (s - 2 - w) % 7 = 0
      · rw [ite_eq_left hr0]
        by_cases h10 : w = 10; · subst h10; rw [hmPow_sm 6 (by omega) (by omega)]; simp; rw [hm_pt 2 (by omega) (by omega)]; simp
        rw [mPow_mid hq (by omega) (by omega)]
        by_cases h16 : 12 ≤ w - 4 ∧ w - 4 ≤ s - 6
        · have heq : s - (w - 4) = s - 2 - w + 6 := by omega
          have hm0 : (s - (w - 4)) % 7 ≠ 0 := by rw [heq, Nat.add_mod, hr0]; norm_num
          have hm6 : (s - (w - 4)) % 7 = 6 := by rw [heq, Nat.add_mod, hr0]
          rw [ite_eq_left h16, ite_eq_right hm0, ite_eq_left hm6, mClosed_mid hs (by omega) (by omega)]; omega
        · exfalso; have hs_def : s = 21 * q + 12 := rfl; omega
      · rw [ite_eq_right hr0]
        by_cases hr6 : (s - 2 - w) % 7 = 6
        · rw [ite_eq_left hr6]
          by_cases h11 : w = 11; · subst h11; rw [hmPow_sm 5 (by omega) (by omega)]; rw_ite; rw [hm_pt s (by omega) (by omega)]; rw_ite
          rw [mPow_mid hq (by omega) (by omega)]
          by_cases h12 : 12 ≤ w - 6 ∧ w - 6 ≤ s - 6
          · have heq : s - (w - 6) = s - 2 - w + 8 := by omega
            have hm0 : (s - (w - 6)) % 7 = 0 := by rw [heq, Nat.add_mod, hr6]
            rw [ite_eq_left h12, ite_eq_left hm0, mClosed_mid hs (by omega) (by omega)]; omega
          · exfalso; have hs_def : s = 21 * q + 12 := rfl; omega
        · rw [ite_eq_right hr6]
          by_cases h12_13 : w ≤ 13
          · by_cases h12 : w = 12; · subst h12; rw [hmPow_sm 7 (by omega) (by omega)]; rw_ite; rw [hm_pt 3 (by omega) (by omega)]; rw_ite
            have h13 : w = 13 := (by omega); subst h13; rw [hmPow_sm 8 (by omega) (by omega)]; rw_ite; rw [hm_pt 1 (by omega) (by omega)]; rw_ite
          · rw [mPow_mid hq (by omega) (by omega)]
            by_cases hsw : 12 ≤ w - 5 ∧ w - 5 ≤ s - 6
            · rw [ite_eq_left hsw]
              have heq : s - (w - 5) = s - 2 - w + 7 := by omega
              have hm0 : (s - (w - 5)) % 7 ≠ 0 := by rw [heq, Nat.add_mod]; simp; exact hr0
              have hm6 : (s - (w - 5)) % 7 ≠ 6 := by rw [heq, Nat.add_mod]; simp; exact hr6
              rw [ite_eq_right hm0, ite_eq_right hm6, mClosed_mid hs (by omega) (by omega)]; omega
            · rw [ite_eq_right hsw, mClosed_mid hs (by omega) (by omega)]; omega
    · by_cases wss : w = s
      · subst wss; rw [mpPow_mid hq (by omega) hw2 wm2 wm1, ite_eq_right (by omega),
          mPow_mid hq (by omega) (by omega), ite_eq_right (by omega),
          mClosed_mid hs (by omega) (by omega)]; omega
      · rw [mpPow_mid hq (by omega) hw2 wm2 wm1, ite_eq_right (by omega),
          mPow_mid hq (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
        have hm0 : (s - (w - 5)) % 7 ≠ 0 := by
          have : 8 ≤ s - (w - 5) ∧ s - (w - 5) ≤ 12 := by omega
          omega
        have hm6 : (s - (w - 5)) % 7 ≠ 6 := by
          have : 8 ≤ s - (w - 5) ∧ s - (w - 5) ≤ 12 := by omega
          omega
        rw [ite_eq_right hm0, ite_eq_right hm6, mClosed_mid hs (by omega) (by omega)]; omega
  rw [ghInv_eval hx]
  by_cases h0 : x = 0; · subst h0; simp [mpPowClosed, mPowClosed, mClosed, q2Target]
  by_cases h1 : x = 1; · subst h1; rw [show (if 1 = 0 then _ else _) = 6 by rw_ite, hcomp 6 (by omega) (by omega)]; unfold q2Target; rw_ite
  by_cases h2 : x = 2; · subst h2; rw [show (if 2 = 0 then _ else _) = 5 by rw_ite, hcomp 5 (by omega) (by omega)]; unfold q2Target; rw_ite
  by_cases hmid : 3 ≤ x ∧ x ≤ s - 2
  · by_cases hm3 : x = s - 3; · subst hm3; rw [show (if s - 3 = 0 then _ else _) = 2 by rw_ite, hcomp 2 (by omega) (by omega)]; unfold q2Target; rw_ite
    by_cases hm2 : x = s - 2; · subst hm2; rw [show (if s - 2 = 0 then _ else _) = 3 by rw_ite, hcomp 3 (by omega) (by omega)]; unfold q2Target; rw_ite
    rw [show (if x = 0 then _ else _) = x + 4 by rw_ite, hcomp (x + 4) (by omega) (by omega)]; unfold q2Target; rw_ite
  by_cases hm1 : x = s - 1; · subst hm1; rw [show (if s - 1 = 0 then _ else _) = 4 by rw_ite, hcomp 4 (by omega) (by omega)]; unfold q2Target; rw_ite
  have hss : x = s := (by omega); subst hss; rw [show (if s = 0 then _ else _) = 1 by rw_ite, hcomp 1 (by omega) (by omega)]; unfold q2Target; rw_ite

end Superperm.Asymptotic.Mod21Collisions
