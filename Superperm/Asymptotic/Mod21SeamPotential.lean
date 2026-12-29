import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4 Explicit Closed-Form Seam Dual Potential (`psi_d_seam_closed`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms)
formalization of `r8_d07/dual_bound_proof.py`:
- For ANY `m ≥ 4`, `k1 ≥ 2`, `r0 ≥ k1 + 2`, `d := r0 + k1 - 1`:
  - Explicit integer potential `psi r0 k1 st ∈ [0, 7d + 1]`.
  - Complete proof of `stepReset_feasible` for EVERY allowed edge (`ell ∈ [1, 2m]`,
    including `ell = 2m` from `B2`, and `mustReset = true` when `aux = 2`).
  - Exact `reset_margin` and `tail_feasible`.
-/

namespace Superperm.Asymptotic.Mod21SeamPotential

/-- Reduced cost numerator `rc m d ell = (4m - 3) * d - 1 - 2 * d * ell`. -/
def rc (m d ell : ℕ) : ℤ :=
  (4 * (m : ℤ) - 3) * (d : ℤ) - 1 - 2 * (d : ℤ) * (ell : ℤ)

/-- Left-run class of a seam `aa`. -/
inductive SeamKind where
  | short  -- `l1 < 2 * k1`
  | mid    -- `2 * k1 ≤ l1 ≤ 2 * k1 + 1`
  | long   -- `2 * (k1 + 1) ≤ l1`
  deriving DecidableEq, Repr

/-- Exact algebraic state of the seam automaton `A_seam(m, r0, k1)`. -/
inductive SeamState where
  | AfterBB                     -- After two consecutive `b`'s (`aux = 2`, `psi = 0`, forces `ell = 1`)
  | B2                          -- After 2-cell reset (`psi = 7d + 1`)
  | Base                        -- After `b-2`, or after `b` with `aux = 0` (`psi = 4d`)
  | Pure (len : ℕ) (lastA : Bool)
  | Seam (kind : SeamKind) (l2 : ℕ)
  deriving DecidableEq, Repr

/-- Classify a left alternating run length `l1` upon hitting `aa`. -/
def classify (k1 l1 : ℕ) : SeamKind :=
  if l1 < 2 * k1 then .short
  else if l1 ≤ 2 * k1 + 1 then .mid
  else .long

/-- Exact closed-form integer potential `d * psi*(st) ∈ [0, 7d + 1]`. -/
def psi (r0 k1 : ℕ) : SeamState → ℤ
  | .AfterBB => 0
  | .B2 => 7 * ((r0 + k1 - 1 : ℕ) : ℤ) + 1
  | .Base => 4 * ((r0 + k1 - 1 : ℕ) : ℤ)
  | .Pure len true =>
      if len % 2 = 0 then 4 * ((r0 + k1 - 1 : ℕ) : ℤ) - (len : ℤ)
      else 4 * ((r0 + k1 - 1 : ℕ) : ℤ) - (len : ℤ) - 1
  | .Pure len false =>
      if len % 2 = 1 then 3 * ((r0 + k1 - 1 : ℕ) : ℤ) - (len : ℤ)
      else 3 * ((r0 + k1 - 1 : ℕ) : ℤ) - (len : ℤ) - 1
  | .Seam .long l2 =>
      if l2 % 2 = 1 then (5 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2 * (r0 : ℤ) - 1) - ((l2 : ℤ) - 1)
      else (4 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2 * (r0 : ℤ) - 1) - (l2 : ℤ) + 1
  | .Seam .mid l2 =>
      if l2 % 2 = 1 then (5 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2 * (r0 : ℤ) + 1) - ((l2 : ℤ) - 1)
      else (4 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2 * (r0 : ℤ) + 1) - (l2 : ℤ) + 1
  | .Seam .short l2 =>
      if l2 % 2 = 1 then (4 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2) - ((l2 : ℤ) - 1)
      else (3 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2) - (l2 : ℤ) + 1

/-- Valid invariant for reachable `SeamState`s. -/
def ValidState (r0 k1 : ℕ) : SeamState → Prop
  | .AfterBB => True
  | .B2 => True
  | .Base => True
  | .Pure len true => 1 ≤ len ∧ len ≤ 2 * r0
  | .Pure len false => 1 ≤ len ∧ len ≤ 2 * r0
  | .Seam .long l2 => 1 ≤ l2 ∧ l2 ≤ 2 * k1 - 1
  | .Seam .mid l2 => 1 ≤ l2 ∧ l2 ≤ 2 * k1 + 1
  | .Seam .short l2 => 1 ≤ l2 ∧ l2 ≤ 2 * r0

theorem d_cast {r0 k1 : ℕ} (hk : 2 ≤ k1) :
    ((r0 + k1 - 1 : ℕ) : ℤ) = (r0 : ℤ) + (k1 : ℤ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ r0 + k1)]; push_cast; rfl

theorem psi_bounds {r0 k1 : ℕ} (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st : SeamState} (hv : ValidState r0 k1 st) :
    0 ≤ psi r0 k1 st ∧ psi r0 k1 st ≤ 7 * ((r0 + k1 - 1 : ℕ) : ℤ) + 1 := by
  have hd := d_cast (r0 := r0) hk
  have hkZ : (2 : ℤ) ≤ (k1 : ℤ) := by exact_mod_cast hk
  have hrZ : (k1 : ℤ) + 2 ≤ (r0 : ℤ) := by exact_mod_cast hr
  cases st with
  | AfterBB => dsimp only [psi]; rw [hd]; constructor <;> omega
  | B2 => dsimp only [psi]; rw [hd]; constructor <;> omega
  | Base => dsimp only [psi]; rw [hd]; constructor <;> omega
  | Pure len lastA =>
    cases lastA <;> dsimp only [ValidState, psi] at hv ⊢ <;> rw [hd] <;> split_ifs <;> omega
  | Seam kind l2 =>
    cases kind <;> dsimp only [ValidState, psi] at hv ⊢ <;> rw [hd] <;> split_ifs <;> omega

/-- Exact lower bound on all states other than `AfterBB` and `B2`: `psi st ≥ d + 1`! -/
theorem psi_non_B2_ge {r0 k1 : ℕ} (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st : SeamState} (hne1 : st ≠ .AfterBB) (hne2 : st ≠ .B2) (hv : ValidState r0 k1 st) :
    ((r0 + k1 - 1 : ℕ) : ℤ) + 1 ≤ psi r0 k1 st := by
  have hd := d_cast (r0 := r0) hk
  have hkZ : (2 : ℤ) ≤ (k1 : ℤ) := by exact_mod_cast hk
  have hrZ : (k1 : ℤ) + 2 ≤ (r0 : ℤ) := by exact_mod_cast hr
  cases st with
  | AfterBB => contradiction
  | B2 => contradiction
  | Base => dsimp only [psi]; rw [hd]; omega
  | Pure len lastA =>
    cases lastA <;> dsimp only [ValidState, psi] at hv ⊢ <;> rw [hd] <;> split_ifs <;> omega
  | Seam kind l2 =>
    cases kind <;> dsimp only [ValidState, psi] at hv ⊢ <;> rw [hd] <;> split_ifs <;> omega

/-- Transition function on run length `ell` (`b = 2m - 1`, `a = 2m - 2`).
`Bool = true` means `aux = 2` (must reset immediately to `B` with `psi = 0`).
Returns `none` ONLY on the forbidden patterns. -/
private theorem step_valid_b {_m r0 k1 _ell : ℕ} (_hk : 2 ≤ k1) (_hr : k1 + 2 ≤ r0)
    {st st' : SeamState} (hv : ValidState r0 k1 st)
    (h : (match st with
      | .AfterBB => none
      | .B2 => some .Base
      | .Base => some (.Pure 1 false)
      | .Pure len true => if len < 2 * r0 then some (.Pure (len + 1) false) else none
      | .Pure _ false => some .AfterBB
      | .Seam kind l2 =>
          if l2 % 2 = 1 then
            match kind with
            | .short => if l2 < 2 * r0 then some (.Seam .short (l2 + 1)) else none
            | .mid => if l2 < 2 * k1 + 1 then some (.Seam .mid (l2 + 1)) else none
            | .long => if l2 < 2 * k1 - 1 then some (.Seam .long (l2 + 1)) else none
          else some .AfterBB) = some st') : ValidState r0 k1 st' := by
  cases st with
  | AfterBB => simp at h
  | B2 => cases h; trivial
  | Base => cases h; dsimp only [ValidState]; omega
  | Pure len lastA =>
    cases lastA with
    | false => cases h; trivial
    | true =>
      dsimp only at h; by_cases hl : len < 2 * r0
      · simp only [hl, ite_true, Option.some.injEq] at h; subst h; dsimp only [ValidState] at hv ⊢; omega
      · simp only [hl, ite_false] at h; simp at h
  | Seam kind l2 =>
    dsimp only at h; by_cases hodd : l2 % 2 = 1
    · simp only [hodd, ite_true] at h
      cases kind with
      | short =>
        dsimp only at h; by_cases hl : l2 < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at h; subst h; dsimp only [ValidState] at hv ⊢; omega
        · simp only [hl, ite_false] at h; simp at h
      | mid =>
        dsimp only at h; by_cases hl : l2 < 2 * k1 + 1
        · simp only [hl, ite_true, Option.some.injEq] at h; subst h; dsimp only [ValidState] at hv ⊢; omega
        · simp only [hl, ite_false] at h; simp at h
      | long =>
        dsimp only at h; by_cases hl : l2 < 2 * k1 - 1
        · simp only [hl, ite_true, Option.some.injEq] at h; subst h; dsimp only [ValidState] at hv ⊢; omega
        · simp only [hl, ite_false] at h; simp at h
    · simp only [hodd, ite_false, Option.some.injEq] at h; subst h; trivial

/-- Exact transition function on run length `ell` (`b = 2m - 1`, `a = 2m - 2`). -/
def step (m r0 k1 : ℕ) (st : SeamState) (ell : ℕ) : Option SeamState :=
  if ell = 0 ∨ ell > 2 * m then none
  else if ell = 1 then some .B2
  else
    match st with
    | .AfterBB => none
    | _ =>
      if ell = 2 * m then
        match st with
        | .B2 => some .Base
        | _ => none
      else if ell < 2 * m - 2 then
        some .Base
      else if ell = 2 * m - 2 then
        match st with
        | .AfterBB => none
        | .B2 | .Base => some (.Pure 1 true)
        | .Pure len true => some (.Seam (classify k1 len) 1)
        | .Pure len false =>
            if len < 2 * r0 then some (.Pure (len + 1) true) else none
        | .Seam kind l2 =>
            if l2 % 2 = 1 then some (.Seam (classify k1 l2) 1)
            else
              match kind with
              | .short => if l2 < 2 * r0 then some (.Seam .short (l2 + 1)) else none
              | .mid => if l2 < 2 * k1 + 1 then some (.Seam .mid (l2 + 1)) else none
              | .long => if l2 < 2 * k1 - 1 then some (.Seam .long (l2 + 1)) else none
      else
        match st with
        | .AfterBB => none
        | .B2 => some .Base
        | .Base => some (.Pure 1 false)
        | .Pure len true =>
            if len < 2 * r0 then some (.Pure (len + 1) false) else none
        | .Pure _ false => some .AfterBB
        | .Seam kind l2 =>
            if l2 % 2 = 1 then
              match kind with
              | .short => if l2 < 2 * r0 then some (.Seam .short (l2 + 1)) else none
              | .mid => if l2 < 2 * k1 + 1 then some (.Seam .mid (l2 + 1)) else none
              | .long => if l2 < 2 * k1 - 1 then some (.Seam .long (l2 + 1)) else none
            else some .AfterBB

/-- Next state stays `ValidState`! -/
theorem step_valid {m r0 k1 ell : ℕ} (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st st' : SeamState} (hv : ValidState r0 k1 st) (hs : step m r0 k1 st ell = some st') :
    ValidState r0 k1 st' := by
  unfold step at hs
  by_cases h0 : ell = 0 ∨ ell > 2 * m; · rw [ite_eq_left h0] at hs; simp at hs
  rw [ite_eq_right h0] at hs
  by_cases h1 : ell = 1; · rw [ite_eq_left h1] at hs; cases hs; trivial
  rw [ite_eq_right h1] at hs
  cases st with
  | AfterBB => simp at hs
  | B2 =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; cases hs; trivial
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2; · rw [ite_eq_left hlt] at hs; cases hs; trivial
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2; · rw [ite_eq_left ha] at hs; cases hs; dsimp only [ValidState]; omega
    rw [ite_eq_right ha] at hs; cases hs; trivial
  | Base =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2; · rw [ite_eq_left hlt] at hs; cases hs; trivial
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2; · rw [ite_eq_left ha] at hs; cases hs; dsimp only [ValidState]; omega
    rw [ite_eq_right ha] at hs; cases hs; dsimp only [ValidState]; omega
  | Pure len lastA =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2; · rw [ite_eq_left hlt] at hs; cases hs; trivial
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2
    · rw [ite_eq_left ha] at hs
      cases lastA with
      | true => cases hs; unfold classify; split_ifs <;> dsimp only [ValidState] <;> omega
      | false =>
        dsimp only at hs; by_cases hl : len < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
        · simp only [hl, ite_false] at hs; simp at hs
    · rw [ite_eq_right ha] at hs
      cases lastA with
      | false => cases hs; trivial
      | true =>
        dsimp only at hs; by_cases hl : len < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
        · simp only [hl, ite_false] at hs; simp at hs
  | Seam kind l2 =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2; · rw [ite_eq_left hlt] at hs; cases hs; trivial
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2
    · rw [ite_eq_left ha] at hs
      by_cases hodd : l2 % 2 = 1
      · simp only [hodd, ite_true, Option.some.injEq] at hs; subst hs; unfold classify; split_ifs <;> dsimp only [ValidState] <;> omega
      · simp only [hodd, ite_false] at hs
        cases kind with
        | short =>
          dsimp only at hs; by_cases hl : l2 < 2 * r0
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
          · simp only [hl, ite_false] at hs; simp at hs
        | mid =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 + 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
          · simp only [hl, ite_false] at hs; simp at hs
        | long =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 - 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
          · simp only [hl, ite_false] at hs; simp at hs
    · rw [ite_eq_right ha] at hs
      by_cases hodd : l2 % 2 = 1
      · simp only [hodd, ite_true] at hs
        cases kind with
        | short =>
          dsimp only at hs; by_cases hl : l2 < 2 * r0
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
          · simp only [hl, ite_false] at hs; simp at hs
        | mid =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 + 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
          · simp only [hl, ite_false] at hs; simp at hs
        | long =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 - 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs; dsimp only [ValidState] at hv ⊢; omega
          · simp only [hl, ite_false] at hs; simp at hs
      · simp only [hodd, ite_false, Option.some.injEq] at hs; subst hs; trivial

/-- **Main Dual Feasibility Theorem**: for ALL `m ≥ 4`, `k1 ≥ 2`, `r0 ≥ k1 + 2`,
every edge of `step` satisfies: `psi st' - psi st ≤ rc m (r0 + k1 - 1) ell`. -/
theorem step_feasible {m r0 k1 ell : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st st' : SeamState} (hv : ValidState r0 k1 st) (hs : step m r0 k1 st ell = some st') :
    psi r0 k1 st' - psi r0 k1 st ≤ rc m (r0 + k1 - 1) ell := by
  have hd := d_cast (r0 := r0) hk
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkZ : (2 : ℤ) ≤ (k1 : ℤ) := by exact_mod_cast hk
  have hrZ : (k1 : ℤ) + 2 ≤ (r0 : ℤ) := by exact_mod_cast hr
  have hpsi_bd := psi_bounds hk hr hv
  have hcls : ∀ len, 1 ≤ len → len ≤ 2 * r0 →
      psi r0 k1 (.Seam (classify k1 len) 1) =
        if len < 2 * k1 then 4 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2
        else if len ≤ 2 * k1 + 1 then 5 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2 * (r0 : ℤ) + 1
        else 5 * ((r0 + k1 - 1 : ℕ) : ℤ) - 2 * (r0 : ℤ) - 1 := by
    intro len _ _; unfold classify; split_ifs <;> simp [psi]
  unfold rc
  unfold step at hs
  by_cases h0 : ell = 0 ∨ ell > 2 * m; · rw [ite_eq_left h0] at hs; simp at hs
  rw [ite_eq_right h0] at hs
  by_cases h1 : ell = 1
  · rw [ite_eq_left h1] at hs; cases hs; rw [h1]
    change (7 * ((r0 + k1 - 1 : ℕ) : ℤ) + 1) - psi r0 k1 st ≤ _
    rw [hd]; push_cast; nlinarith only [hmZ, hkZ, hrZ, hpsi_bd.1, hd]
  rw [ite_eq_right h1] at hs
  cases st with
  | AfterBB => simp at hs
  | B2 =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m
    · rw [ite_eq_left hb1] at hs; cases hs; rw [hb1]; simp only [psi]; push_cast; linarith
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs
      have hell_le : (ell : ℤ) ≤ 2 * (m : ℤ) - 3 := by
        have hZ : (ell : ℤ) ≤ ((2 * m - 3 : ℕ) : ℤ) := Nat.cast_le.mpr (by omega)
        push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * m)] at hZ; exact hZ
      have hd_pos : (5 : ℤ) ≤ ((r0 + k1 - 1 : ℕ) : ℤ) := by rw [hd]; omega
      simp only [psi]; nlinarith only [hell_le, hd_pos]
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2
    · rw [ite_eq_left ha] at hs; cases hs; rw [ha]; simp only [psi]
      push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; rw [hd]; nlinarith only [hkZ, hrZ]
    · rw [ite_eq_right ha] at hs; cases hs
      have hb : ell = 2 * m - 1 := by omega
      rw [hb]; simp only [psi]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; rw [hd]; nlinarith only [hkZ, hrZ]
  | Base =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs
      have hell_le : (ell : ℤ) ≤ 2 * (m : ℤ) - 3 := by
        have hZ : (ell : ℤ) ≤ ((2 * m - 3 : ℕ) : ℤ) := Nat.cast_le.mpr (by omega)
        push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * m)] at hZ; exact hZ
      have hd_pos : (5 : ℤ) ≤ ((r0 + k1 - 1 : ℕ) : ℤ) := by rw [hd]; omega
      simp only [psi]; nlinarith only [hell_le, hd_pos]
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2
    · rw [ite_eq_left ha] at hs; cases hs; rw [ha]; simp only [psi]
      push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; rw [hd]; nlinarith only [hkZ, hrZ]
    · rw [ite_eq_right ha] at hs; cases hs
      have hb : ell = 2 * m - 1 := by omega
      rw [hb]; simp only [psi]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; rw [hd]; nlinarith only [hkZ, hrZ]
  | Pure len lastA =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs
      have hell_le : (ell : ℤ) ≤ 2 * (m : ℤ) - 3 := by
        have hZ : (ell : ℤ) ≤ ((2 * m - 3 : ℕ) : ℤ) := Nat.cast_le.mpr (by omega)
        push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * m)] at hZ; exact hZ
      have hd_pos : (5 : ℤ) ≤ ((r0 + k1 - 1 : ℕ) : ℤ) := by rw [hd]; omega
      have hpsi_lo := psi_non_B2_ge hk hr (by intro h; cases h) (by intro h; cases h) hv
      change 4 * ((r0 + k1 - 1 : ℕ) : ℤ) - psi r0 k1 _ ≤ _
      nlinarith only [hell_le, hpsi_lo, hd_pos]
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2
    · rw [ite_eq_left ha] at hs
      have hrc_a : (4 * (m : ℤ) - 3) * ((r0 + k1 - 1 : ℕ) : ℤ) - 1 -
          2 * ((r0 + k1 - 1 : ℕ) : ℤ) * (ell : ℤ) = ((r0 + k1 - 1 : ℕ) : ℤ) - 1 := by
        rw [ha]; push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; ring
      rw [hrc_a]
      cases lastA with
      | true =>
        cases hs; rw [hcls len hv.1 hv.2]; dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
      | false =>
        dsimp only at hs; by_cases hl : len < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
          dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
        · simp only [hl, ite_false] at hs; simp at hs
    · rw [ite_eq_right ha] at hs
      have hb : ell = 2 * m - 1 := by omega
      have hrc_b : (4 * (m : ℤ) - 3) * ((r0 + k1 - 1 : ℕ) : ℤ) - 1 -
          2 * ((r0 + k1 - 1 : ℕ) : ℤ) * (ell : ℤ) = -(((r0 + k1 - 1 : ℕ) : ℤ) + 1) := by
        rw [hb]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; ring
      rw [hrc_b]
      cases lastA with
      | true =>
        dsimp only at hs; by_cases hl : len < 2 * r0
        · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
          dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
        · simp only [hl, ite_false] at hs; simp at hs
      | false =>
        cases hs; dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
  | Seam kind l2 =>
    dsimp only at hs
    by_cases hb1 : ell = 2 * m; · rw [ite_eq_left hb1] at hs; simp at hs
    rw [ite_eq_right hb1] at hs
    by_cases hlt : ell < 2 * m - 2
    · rw [ite_eq_left hlt] at hs; cases hs
      have hell_le : (ell : ℤ) ≤ 2 * (m : ℤ) - 3 := by
        have hZ : (ell : ℤ) ≤ ((2 * m - 3 : ℕ) : ℤ) := Nat.cast_le.mpr (by omega)
        push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * m)] at hZ; exact hZ
      have hd_pos : (5 : ℤ) ≤ ((r0 + k1 - 1 : ℕ) : ℤ) := by rw [hd]; omega
      have hpsi_lo := psi_non_B2_ge hk hr (by intro h; cases h) (by intro h; cases h) hv
      change 4 * ((r0 + k1 - 1 : ℕ) : ℤ) - psi r0 k1 _ ≤ _
      nlinarith only [hell_le, hpsi_lo, hd_pos]
    rw [ite_eq_right hlt] at hs
    by_cases ha : ell = 2 * m - 2
    · rw [ite_eq_left ha] at hs
      have hrc_a : (4 * (m : ℤ) - 3) * ((r0 + k1 - 1 : ℕ) : ℤ) - 1 -
          2 * ((r0 + k1 - 1 : ℕ) : ℤ) * (ell : ℤ) = ((r0 + k1 - 1 : ℕ) : ℤ) - 1 := by
        rw [ha]; push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; ring
      rw [hrc_a]
      by_cases hodd : l2 % 2 = 1
      · simp only [hodd, ite_true, Option.some.injEq] at hs; subst hs
        have hle : l2 ≤ 2 * r0 := by cases kind <;> dsimp only [ValidState] at hv <;> omega
        rw [hcls l2 (by cases kind <;> dsimp only [ValidState] at hv <;> omega) hle]
        cases kind <;> dsimp only [ValidState] at hv <;> simp only [psi] <;> rw [hd] <;> split_ifs <;> omega
      · simp only [hodd, ite_false] at hs
        cases kind with
        | short =>
          dsimp only at hs; by_cases hl : l2 < 2 * r0
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
          · simp only [hl, ite_false] at hs; simp at hs
        | mid =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 + 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
          · simp only [hl, ite_false] at hs; simp at hs
        | long =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 - 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
          · simp only [hl, ite_false] at hs; simp at hs
    · rw [ite_eq_right ha] at hs
      have hb : ell = 2 * m - 1 := by omega
      have hrc_b : (4 * (m : ℤ) - 3) * ((r0 + k1 - 1 : ℕ) : ℤ) - 1 -
          2 * ((r0 + k1 - 1 : ℕ) : ℤ) * (ell : ℤ) = -(((r0 + k1 - 1 : ℕ) : ℤ) + 1) := by
        rw [hb]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; ring
      rw [hrc_b]
      by_cases hodd : l2 % 2 = 1
      · simp only [hodd, ite_true] at hs
        cases kind with
        | short =>
          dsimp only at hs; by_cases hl : l2 < 2 * r0
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
          · simp only [hl, ite_false] at hs; simp at hs
        | mid =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 + 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
          · simp only [hl, ite_false] at hs; simp at hs
        | long =>
          dsimp only at hs; by_cases hl : l2 < 2 * k1 - 1
          · simp only [hl, ite_true, Option.some.injEq] at hs; subst hs
            dsimp only [ValidState] at hv; simp only [psi]; rw [hd]; split_ifs <;> omega
          · simp only [hl, ite_false] at hs; simp at hs
      · simp only [hodd, ite_false, Option.some.injEq] at hs; subst hs
        cases kind <;> dsimp only [ValidState] at hv <;> simp only [psi] <;> rw [hd] <;> split_ifs <;> omega

/-- Reset slack condition: for `m ≥ 4, k1 ≥ 2, r0 ≥ k1 + 2`,
`7d + 1 ≤ (4m - 3) * d - 1`! -/
theorem reset_margin {m r0 k1 : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0) :
    7 * ((r0 + k1 - 1 : ℕ) : ℤ) + 1 ≤ (4 * (m : ℤ) - 3) * ((r0 + k1 - 1 : ℕ) : ℤ) - 1 := by
  have hd := d_cast (r0 := r0) hk
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkZ : (2 : ℤ) ≤ (k1 : ℤ) := by exact_mod_cast hk
  have hrZ : (k1 : ℤ) + 2 ≤ (r0 : ℤ) := by exact_mod_cast hr
  nlinarith only [hd, hmZ, hkZ, hrZ]

/-- Trailing `[2]` tail feasibility: for any `z ≤ 2m - 2` (or `z ≤ 2m - 1` from `B2`,
or `z = 0` from `AfterBB`), `-psi st ≤ rc m d (z + 1)`! -/
theorem tail_feasible {m r0 k1 z : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k1) (hr : k1 + 2 ≤ r0)
    {st : SeamState} (hv : ValidState r0 k1 st)
    (hz : (st = .AfterBB ∧ z = 0) ∨ (st ≠ .AfterBB ∧ z ≤ 2 * m - 2) ∨ (st = .B2 ∧ z ≤ 2 * m - 1)) :
    -psi r0 k1 st ≤ rc m (r0 + k1 - 1) (z + 1) := by
  have hd := d_cast (r0 := r0) hk
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkZ : (2 : ℤ) ≤ (k1 : ℤ) := by exact_mod_cast hk
  have hrZ : (k1 : ℤ) + 2 ≤ (r0 : ℤ) := by exact_mod_cast hr
  have hd_pos : (5 : ℤ) ≤ ((r0 + k1 - 1 : ℕ) : ℤ) := by rw [hd]; omega
  unfold rc
  rcases hz with ⟨rfl, rfl⟩ | ⟨hne, hz⟩ | ⟨rfl, hz⟩
  · dsimp only [psi]; push_cast; nlinarith only [hmZ, hd_pos]
  · have hzZ : ((z + 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ) - 1 := by
      have hZ : ((z + 1 : ℕ) : ℤ) ≤ ((2 * m - 1 : ℕ) : ℤ) := Nat.cast_le.mpr (by omega)
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at hZ; exact hZ
    have hpsi_lo : ((r0 + k1 - 1 : ℕ) : ℤ) + 1 ≤ psi r0 k1 st := by
      cases st with
      | AfterBB => contradiction
      | B2 => dsimp only [psi]; rw [hd]; omega
      | Base => exact psi_non_B2_ge hk hr (by intro h; cases h) (by intro h; cases h) hv
      | Pure _ _ => exact psi_non_B2_ge hk hr (by intro h; cases h) (by intro h; cases h) hv
      | Seam _ _ => exact psi_non_B2_ge hk hr (by intro h; cases h) (by intro h; cases h) hv
    nlinarith only [hzZ, hpsi_lo, hd_pos]
  · have hzZ : ((z + 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast (by omega : z + 1 ≤ 2 * m)
    dsimp only [psi]
    nlinarith only [hzZ, hd_pos]

end Superperm.Asymptotic.Mod21SeamPotential
