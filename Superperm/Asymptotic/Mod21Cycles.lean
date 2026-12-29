import Superperm.Asymptotic.Mod21Collisions

/-!
# Exact Pure-Period Cycle Decomposition of `M` and `M'` (`n = 21q + 13`, ALL `q ≥ 1`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).
For `s = 21q + 12`, `t = 3q + 1`, `R0 = (9q + 5)(12q + 7)`:
- Both `mClosed s` and `mpClosed s` decompose `{1..s}` into two cycles of exact lengths
  `9q + 5 = 3t + 2` and `12q + 7 = 4t + 3`.
- Hence for ALL `x ≤ s`:
  - `iterPerm (mClosed s) R0 x = x`
  - `iterPerm (mpClosed s) R0 x = x`.
-/

namespace Superperm.Asymptotic.Mod21Cycles

open Superperm.Asymptotic.ModelChainMacro Superperm.Asymptotic.Mod21Collisions

/-! ## 1. Generic `iterPerm` Arithmetic & Cyclic-List Period Lemma -/

theorem iterPerm_add (f : ℕ → ℕ) (a b x : ℕ) :
    iterPerm f (a + b) x = iterPerm f a (iterPerm f b x) := by
  induction a with
  | zero => simp [iterPerm]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, iterPerm, ih, iterPerm]

theorem iterPerm_mul_fix {f : ℕ → ℕ} {a x : ℕ} (hfix : iterPerm f a x = x) (k : ℕ) :
    iterPerm f (k * a) x = x := by
  induction k with
  | zero => simp [iterPerm]
  | succ k ih =>
    rw [Nat.succ_mul, iterPerm_add, hfix, ih]

theorem iterPerm_chain_getElem {f : ℕ → ℕ} {L : List ℕ} (hne : 0 < L.length)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      f L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ hne)) :
    ∀ (k i : ℕ) (hi : i < L.length),
      iterPerm f k L[i] = L[(i + k) % L.length]'(Nat.mod_lt _ hne) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [iterPerm, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    intro i hi
    rw [iterPerm, ih i hi, hstep _ (Nat.mod_lt _ hne)]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem iterPerm_len_fix_of_mem {f : ℕ → ℕ} {L : List ℕ}
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      f L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)))
    {x : ℕ} (hx : x ∈ L) :
    iterPerm f L.length x = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hne : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have h := iterPerm_chain_getElem hne (fun j hj => hstep j hj) L.length i hi
  simp only [Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h
  exact h

/-- `List.range'` arithmetic progression of step `7`. -/
def ap7 (a n : ℕ) : List ℕ := List.range' a n 7

theorem ap7_length (a n : ℕ) : (ap7 a n).length = n := List.length_range'

theorem mem_ap7 {a n x : ℕ} : x ∈ ap7 a n ↔ ∃ i < n, x = a + 7 * i := by
  unfold ap7
  rw [List.mem_range']

theorem ap7_step {f : ℕ → ℕ} {a n : ℕ}
    (h : ∀ i, i + 1 < n → f (a + 7 * i) = a + 7 * (i + 1)) :
    ∀ (k : ℕ), k < n → iterPerm f (n - 1 - k) (a + 7 * k) = a + 7 * (n - 1) := by
  have haux : ∀ (d k : ℕ), n - 1 - k = d → k < n → iterPerm f d (a + 7 * k) = a + 7 * (n - 1) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk
      have : k = n - 1 := by omega
      subst this; simp [iterPerm]
    | succ d ih =>
      intro k hd hk
      have hstep := h k (by omega)
      have hpeel : iterPerm f (d + 1) (a + 7 * k) = iterPerm f d (f (a + 7 * k)) := by
        rw [iterPerm_add]; rfl
      rw [hpeel, hstep]
      exact ih (k + 1) (by omega) (by omega)
  exact fun k hk => haux (n - 1 - k) k rfl hk

/-- Stepping forward `n` times from `a` along an AP of step `7` with transition `end → next`. -/
theorem iterPerm_ap7_exit {f : ℕ → ℕ} {a n next : ℕ} (hn : 1 ≤ n)
    (hmid : ∀ i, i + 1 < n → f (a + 7 * i) = a + 7 * (i + 1))
    (hend : f (a + 7 * (n - 1)) = next) :
    iterPerm f n a = next := by
  rw [show n = 1 + (n - 1) by omega, iterPerm_add, show iterPerm f 1 = f by funext y; rfl]
  have h := ap7_step hmid 0 (by omega)
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero] at h
  rw [h, hend]

/-- Stepping forward `n - i` times from `a + 7 * i` (`i < n`) reaches `next`. -/
theorem iterPerm_ap7_from {f : ℕ → ℕ} {a n i next : ℕ} (hi : i < n)
    (hmid : ∀ j, j + 1 < n → f (a + 7 * j) = a + 7 * (j + 1))
    (hend : f (a + 7 * (n - 1)) = next) :
    iterPerm f (n - i) (a + 7 * i) = next := by
  rw [show n - i = 1 + (n - 1 - i) by omega, iterPerm_add,
    show iterPerm f 1 = f by funext y; rfl, ap7_step hmid i hi, hend]

/-- Generic `f` cycle-length lemma: if `y = iterPerm f k x` and `iterPerm f L x = x`,
then `iterPerm f L y = y`! -/
theorem iterPerm_fix_shift {f : ℕ → ℕ} {L k x : ℕ}
    (hfix : iterPerm f L x = x) :
    iterPerm f L (iterPerm f k x) = iterPerm f k x := by
  rw [← iterPerm_add, Nat.add_comm, iterPerm_add, hfix]

theorem iterPerm_ap7_from_start {f : ℕ → ℕ} {a n i : ℕ} (hi : i < n)
    (hmid : ∀ j, j + 1 < n → f (a + 7 * j) = a + 7 * (j + 1)) :
    iterPerm f i a = a + 7 * i := by
  induction i with
  | zero => simp [iterPerm]
  | succ i ih =>
    rw [iterPerm, ih (by omega), hmid i (by omega)]

/-! ## 2. Exact `mClosed` and `mpClosed` Period `R0 = (9q + 5)(12q + 7)` (ALL `q ≥ 1`) -/

/-- Exact period `R0 = (9q + 5) * (12q + 7)` for `M = mClosed (21q + 12)` (`q ≥ 1`, ALL `x ≤ s`). -/
theorem mClosed_pow_r0_eq_id {q x : ℕ} (hq : 1 ≤ q) (hx : x ≤ 21 * q + 12) :
    iterPerm (mClosed (21 * q + 12)) ((9 * q + 5) * (12 * q + 7)) x = x := by
  let s := 21 * q + 12
  let t := 3 * q + 1
  have hs : 33 ≤ s := by omega
  have ht : 4 ≤ t := by omega
  have hmc : ∀ v, 1 ≤ v → v ≤ s →
      mClosed s v =
        if v = 1 then 10 else if v = 2 then 7 else if v = 3 then 9
        else if v = s then 8 else if v = s - 6 then 2 else if v = s - 5 then 3
        else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2; unfold mClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 (by omega) hv1 hv2]
  have hmid7 : ∀ v, 4 ≤ v → v + 7 ≤ s → v ≠ s - 6 → v ≠ s - 5 → v ≠ s - 4 →
      mClosed s v = v + 7 := by
    intro v hv1 hv2 h6 h5 h4
    rw [hmc v (by omega) (by omega)]
    simp only [show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega,
      show v ≠ s by omega, h6, h5, h4, hv2, ite_false, ite_true]
  -- Cycle 1 base point `x = 1`, length `3t + 2 = 9q + 5`:
  -- `1 → 10..s-2 (t) → 5..s (t+1) → 8..s-4 (t) → 1`.
  have hc1 : iterPerm (mClosed s) (9 * q + 5) 1 = 1 := by
    rw [show 9 * q + 5 = t + (t + 1) + t + 1 by omega,
      iterPerm_add, iterPerm_add, iterPerm_add,
      show iterPerm (mClosed s) 1 = mClosed s by funext y; rfl]
    have e0 : mClosed s 1 = 10 := by rw [hmc 1 (by omega) (by omega)]; simp
    have e1 : iterPerm (mClosed s) t 10 = 5 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (10 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 10 + 7 * (t - 1) = s - 2 by omega, hmc (s - 2) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e2 : iterPerm (mClosed s) (t + 1) 5 = 8 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (5 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 5 + 7 * (t + 1 - 1) = s by omega, hmc s (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e3 : iterPerm (mClosed s) t 8 = 1 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (8 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 8 + 7 * (t - 1) = s - 4 by omega, hmc (s - 4) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    rw [e0, e1, e2, e3]
  -- Cycle 2 base point `x = 2`, length `4t + 3 = 12q + 7`:
  -- `2 → 7..s-5 (t) → 3 → 9..s-3 (t) → 4..s-1 (t+1) → 6..s-6 (t) → 2`.
  have hc2 : iterPerm (mClosed s) (12 * q + 7) 2 = 2 := by
    rw [show 12 * q + 7 = t + (t + 1) + t + 1 + t + 1 by omega,
      iterPerm_add, iterPerm_add, iterPerm_add, iterPerm_add, iterPerm_add,
      show iterPerm (mClosed s) 1 = mClosed s by funext y; rfl]
    have e0 : mClosed s 2 = 7 := by rw [hmc 2 (by omega) (by omega)]; simp
    have e1 : iterPerm (mClosed s) t 7 = 3 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (7 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 7 + 7 * (t - 1) = s - 5 by omega, hmc (s - 5) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e2 : mClosed s 3 = 9 := by rw [hmc 3 (by omega) (by omega)]; simp
    have e3 : iterPerm (mClosed s) t 9 = 4 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (9 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 9 + 7 * (t - 1) = s - 3 by omega, hmc (s - 3) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e4 : iterPerm (mClosed s) (t + 1) 4 = 6 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (4 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 4 + 7 * (t + 1 - 1) = s - 1 by omega, hmc (s - 1) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e5 : iterPerm (mClosed s) t 6 = 2 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (6 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 6 + 7 * (t - 1) = s - 6 by omega, hmc (s - 6) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    rw [e0, e1, e2, e3, e4, e5]
  -- Helper: every `x ∈ {1..s}` is an iterate of `1` (Cycle 1) or `2` (Cycle 2)!
  have h1_reach : ∀ k, iterPerm (mClosed s) ((9 * q + 5) * (12 * q + 7)) (iterPerm (mClosed s) k 1) =
      iterPerm (mClosed s) k 1 := fun k => by
    rw [Nat.mul_comm]
    exact iterPerm_mul_fix (iterPerm_fix_shift hc1) (12 * q + 7)
  have h2_reach : ∀ k, iterPerm (mClosed s) ((9 * q + 5) * (12 * q + 7)) (iterPerm (mClosed s) k 2) =
      iterPerm (mClosed s) k 2 := fun k =>
    iterPerm_mul_fix (iterPerm_fix_shift hc2) (9 * q + 5)
  have hreach1_10 : iterPerm (mClosed s) 1 1 = 10 := by rw [iterPerm, iterPerm, hmc 1 (by omega) (by omega)]; simp
  have hreach1_5 : iterPerm (mClosed s) (t + 1) 1 = 5 := by
    rw [iterPerm_add, hreach1_10]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (10 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 10 + 7 * (t - 1) = s - 2 by omega, hmc (s - 2) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach1_8 : iterPerm (mClosed s) (t + 1 + (t + 1)) 1 = 8 := by
    rw [iterPerm_add, hreach1_5]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (5 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 5 + 7 * (t + 1 - 1) = s by omega, hmc s (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach2_7 : iterPerm (mClosed s) 1 2 = 7 := by rw [iterPerm, iterPerm, hmc 2 (by omega) (by omega)]; simp
  have hreach2_3 : iterPerm (mClosed s) (t + 1) 2 = 3 := by
    rw [iterPerm_add, hreach2_7]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (7 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 7 + 7 * (t - 1) = s - 5 by omega, hmc (s - 5) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach2_9 : iterPerm (mClosed s) (1 + (t + 1)) 2 = 9 := by
    rw [iterPerm_add, hreach2_3, show iterPerm (mClosed s) 1 = mClosed s by funext y; rfl,
      hmc 3 (by omega) (by omega)]; simp
  have hreach2_4 : iterPerm (mClosed s) (t + (1 + (t + 1))) 2 = 4 := by
    rw [iterPerm_add, hreach2_9]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (9 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 9 + 7 * (t - 1) = s - 3 by omega, hmc (s - 3) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach2_6 : iterPerm (mClosed s) (t + 1 + (t + (1 + (t + 1)))) 2 = 6 := by
    rw [iterPerm_add, hreach2_4]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (4 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 4 + 7 * (t + 1 - 1) = s - 1 by omega, hmc (s - 1) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  -- Case split on `x = 0` and `x % 7`:
  by_cases h0 : x = 0
  · subst h0
    have hfix0 : ∀ k, iterPerm (mClosed s) k 0 = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => rw [iterPerm, ih]; simp [mClosed]
    exact hfix0 _
  by_cases h1 : x = 1; · subst h1; simpa [iterPerm] using h1_reach 0
  by_cases h2 : x = 2; · subst h2; simpa [iterPerm] using h2_reach 0
  by_cases h3 : x = 3; · subst h3; rw [← hreach2_3]; exact h2_reach _
  have hx4 : 4 ≤ x := by omega
  have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · have hi : (x - 7) / 7 < t := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 7) / 7 + 1) 2 := by
      rw [iterPerm_add, hreach2_7, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (7 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 8) / 7 < t := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 8) / 7 + (t + 1 + (t + 1))) 1 := by
      rw [iterPerm_add, hreach1_8, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (8 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h1_reach _
  · have hi : (x - 9) / 7 < t := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 9) / 7 + (1 + (t + 1))) 2 := by
      rw [iterPerm_add, hreach2_9, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (9 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 10) / 7 < t := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 10) / 7 + 1) 1 := by
      rw [iterPerm_add, hreach1_10, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (10 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h1_reach _
  · have hi : (x - 4) / 7 < t + 1 := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 4) / 7 + (t + (1 + (t + 1)))) 2 := by
      rw [iterPerm_add, hreach2_4, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (4 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 5) / 7 < t + 1 := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 5) / 7 + (t + 1)) 1 := by
      rw [iterPerm_add, hreach1_5, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (5 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h1_reach _
  · have hi : (x - 6) / 7 < t := by omega
    have hx_eq : x = iterPerm (mClosed s) ((x - 6) / 7 + (t + 1 + (t + (1 + (t + 1))))) 2 := by
      rw [iterPerm_add, hreach2_6, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (6 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _

/-- Exact period `R0 = (9q + 5) * (12q + 7)` for `M' = mpClosed (21q + 12)` (`q ≥ 1`, ALL `x ≤ s`). -/
theorem mpClosed_pow_r0_eq_id {q x : ℕ} (hq : 1 ≤ q) (hx : x ≤ 21 * q + 12) :
    iterPerm (mpClosed (21 * q + 12)) ((9 * q + 5) * (12 * q + 7)) x = x := by
  let s := 21 * q + 12
  let t := 3 * q + 1
  have hs : 33 ≤ s := by omega
  have ht : 4 ≤ t := by omega
  have hmc : ∀ v, 1 ≤ v → v ≤ s →
      mpClosed s v =
        if v = 1 then 10 else if v = 2 then 8 else if v = 3 then 9
        else if v = s - 2 then 6 else if v = s - 1 then 5
        else if v = s - 6 then 2 else if v = s - 5 then 3 else if v = s - 4 then 1
        else if v + 7 ≤ s then v + 7 else v + 7 - s := by
    intro v hv1 hv2; unfold mpClosed; rw [ite_eq_right (by omega : v ≠ 0), sh_add7 (by omega) hv1 hv2]
  have hmid7 : ∀ v, 4 ≤ v → v + 7 ≤ s → v ≠ s - 6 → v ≠ s - 5 → v ≠ s - 4 → v ≠ s - 2 → v ≠ s - 1 →
      mpClosed s v = v + 7 := by
    intro v hv1 hv2 h6 h5 h4 hm2 hm1
    rw [hmc v (by omega) (by omega)]
    simp only [show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega,
      hm2, hm1, h6, h5, h4, hv2, ite_false, ite_true]
  -- Cycle 1 base point `x = 1`, length `3t + 2 = 9q + 5`:
  -- `1 → 10..s-2 (t) → 6..s-6 (t) → 2 → 8..s-4 (t) → 1`.
  have hc1 : iterPerm (mpClosed s) (9 * q + 5) 1 = 1 := by
    rw [show 9 * q + 5 = t + 1 + t + t + 1 by omega,
      iterPerm_add, iterPerm_add, iterPerm_add, iterPerm_add,
      show iterPerm (mpClosed s) 1 = mpClosed s by funext y; rfl]
    have e0 : mpClosed s 1 = 10 := by rw [hmc 1 (by omega) (by omega)]; simp
    have e1 : iterPerm (mpClosed s) t 10 = 6 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (10 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 10 + 7 * (t - 1) = s - 2 by omega, hmc (s - 2) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e2 : iterPerm (mpClosed s) t 6 = 2 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (6 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 6 + 7 * (t - 1) = s - 6 by omega, hmc (s - 6) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e3 : mpClosed s 2 = 8 := by rw [hmc 2 (by omega) (by omega)]; simp
    have e4 : iterPerm (mpClosed s) t 8 = 1 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (8 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 8 + 7 * (t - 1) = s - 4 by omega, hmc (s - 4) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    rw [e0, e1, e2, e3, e4]
  -- Cycle 2 base point `x = 3`, length `4t + 3 = 12q + 7`:
  -- `3 → 9..s-3 (t) → 4..s-1 (t+1) → 5..s (t+1) → 7..s-5 (t) → 3`.
  have hc2 : iterPerm (mpClosed s) (12 * q + 7) 3 = 3 := by
    rw [show 12 * q + 7 = t + (t + 1) + (t + 1) + t + 1 by omega,
      iterPerm_add, iterPerm_add, iterPerm_add, iterPerm_add,
      show iterPerm (mpClosed s) 1 = mpClosed s by funext y; rfl]
    have e0 : mpClosed s 3 = 9 := by rw [hmc 3 (by omega) (by omega)]; simp
    have e1 : iterPerm (mpClosed s) t 9 = 4 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (9 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 9 + 7 * (t - 1) = s - 3 by omega, hmc (s - 3) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e2 : iterPerm (mpClosed s) (t + 1) 4 = 5 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (4 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 4 + 7 * (t + 1 - 1) = s - 1 by omega, hmc (s - 1) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e3 : iterPerm (mpClosed s) (t + 1) 5 = 7 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (5 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 5 + 7 * (t + 1 - 1) = s by omega, hmc s (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    have e4 : iterPerm (mpClosed s) t 7 = 3 :=
      iterPerm_ap7_exit (by omega)
        (fun i hi => by rw [hmid7 (7 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
        (by rw [show 7 + 7 * (t - 1) = s - 5 by omega, hmc (s - 5) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
    rw [e0, e1, e2, e3, e4]
  have h1_reach : ∀ k, iterPerm (mpClosed s) ((9 * q + 5) * (12 * q + 7)) (iterPerm (mpClosed s) k 1) =
      iterPerm (mpClosed s) k 1 := fun k => by
    rw [Nat.mul_comm]
    exact iterPerm_mul_fix (iterPerm_fix_shift hc1) (12 * q + 7)
  have h2_reach : ∀ k, iterPerm (mpClosed s) ((9 * q + 5) * (12 * q + 7)) (iterPerm (mpClosed s) k 3) =
      iterPerm (mpClosed s) k 3 := fun k =>
    iterPerm_mul_fix (iterPerm_fix_shift hc2) (9 * q + 5)
  have hreach1_10 : iterPerm (mpClosed s) 1 1 = 10 := by rw [iterPerm, iterPerm, hmc 1 (by omega) (by omega)]; simp
  have hreach1_6 : iterPerm (mpClosed s) (t + 1) 1 = 6 := by
    rw [iterPerm_add, hreach1_10]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (10 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 10 + 7 * (t - 1) = s - 2 by omega, hmc (s - 2) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach1_2 : iterPerm (mpClosed s) (t + (t + 1)) 1 = 2 := by
    rw [iterPerm_add, hreach1_6]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (6 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 6 + 7 * (t - 1) = s - 6 by omega, hmc (s - 6) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach1_8 : iterPerm (mpClosed s) (1 + (t + (t + 1))) 1 = 8 := by
    rw [iterPerm_add, hreach1_2, show iterPerm (mpClosed s) 1 = mpClosed s by funext y; rfl,
      hmc 2 (by omega) (by omega)]; simp
  have hreach2_9 : iterPerm (mpClosed s) 1 3 = 9 := by rw [iterPerm, iterPerm, hmc 3 (by omega) (by omega)]; simp
  have hreach2_4 : iterPerm (mpClosed s) (t + 1) 3 = 4 := by
    rw [iterPerm_add, hreach2_9]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (9 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 9 + 7 * (t - 1) = s - 3 by omega, hmc (s - 3) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach2_5 : iterPerm (mpClosed s) (t + 1 + (t + 1)) 3 = 5 := by
    rw [iterPerm_add, hreach2_4]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (4 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 4 + 7 * (t + 1 - 1) = s - 1 by omega, hmc (s - 1) (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  have hreach2_7 : iterPerm (mpClosed s) (t + 1 + (t + 1 + (t + 1))) 3 = 7 := by
    rw [iterPerm_add, hreach2_5]
    exact iterPerm_ap7_exit (by omega)
      (fun i hi => by rw [hmid7 (5 + 7 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)
      (by rw [show 5 + 7 * (t + 1 - 1) = s by omega, hmc s (by omega) (by omega)]; (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]); try omega)
  by_cases h0 : x = 0
  · subst h0
    have hfix0 : ∀ k, iterPerm (mpClosed s) k 0 = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => rw [iterPerm, ih]; simp [mpClosed]
    exact hfix0 _
  by_cases h1 : x = 1; · subst h1; simpa [iterPerm] using h1_reach 0
  by_cases h2 : x = 2; · subst h2; rw [← hreach1_2]; exact h1_reach _
  by_cases h3 : x = 3; · subst h3; simpa [iterPerm] using h2_reach 0
  have hx4 : 4 ≤ x := by omega
  have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · have hi : (x - 7) / 7 < t := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 7) / 7 + (t + 1 + (t + 1 + (t + 1)))) 3 := by
      rw [iterPerm_add, hreach2_7, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (7 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 8) / 7 < t := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 8) / 7 + (1 + (t + (t + 1)))) 1 := by
      rw [iterPerm_add, hreach1_8, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (8 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h1_reach _
  · have hi : (x - 9) / 7 < t := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 9) / 7 + 1) 3 := by
      rw [iterPerm_add, hreach2_9, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (9 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 10) / 7 < t := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 10) / 7 + 1) 1 := by
      rw [iterPerm_add, hreach1_10, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (10 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h1_reach _
  · have hi : (x - 4) / 7 < t + 1 := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 4) / 7 + (t + 1)) 3 := by
      rw [iterPerm_add, hreach2_4, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (4 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 5) / 7 < t + 1 := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 5) / 7 + (t + 1 + (t + 1))) 3 := by
      rw [iterPerm_add, hreach2_5, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (5 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h2_reach _
  · have hi : (x - 6) / 7 < t := by omega
    have hx_eq : x = iterPerm (mpClosed s) ((x - 6) / 7 + (t + 1)) 1 := by
      rw [iterPerm_add, hreach1_6, iterPerm_ap7_from_start hi (fun j hj => by rw [hmid7 (6 + 7 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring)]; omega
    rw [hx_eq]; exact h1_reach _

end Superperm.Asymptotic.Mod21Cycles
