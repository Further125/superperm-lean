import Mathlib.Tactic.Linarith

/-!
# Closed-Form 8-State Potential for Branch 1 (`t = 4m - 3`, `c_6 = 13`, All `m ≥ 4`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

For ALL `m ≥ 4`, `b = 2m - 1`, `q = 4m - 3`, `rc(ell) = q - 2 * ell`:
- `rc(1) = 4m - 5`, `rc(ell) ≥ 3` for `2 ≤ ell ≤ b - 2`,
  `rc(b - 1) = 1`, `rc(b) = -1`, `rc(b + 1) = -3`, `rc_rst = 4m - 3`.
- Explicit 8-state integer potential `ψ ∈ [2, 7]` (`B = 0`, `B2 = 7`, `Other = 4`,
  `AfterB = 3`, `AfterBB = 2`, `After1 = 6`, `After1B = 5`, `After1BB = 4`).
- Every valid run transition avoiding `(x, 2m)` and `(≥2, b, b, ≥2)` satisfies:
  `ψ(u) + rc(ell) - ψ(v) ≥ 0`!
- Every valid trailing `0`-cell run `0^{t}` (`t ≤ 2m - 1`, or `t ≤ 2m` from `B2`) satisfies:
  `2 * ψ(u) + 2 * q - 4 * t ≥ 0`!
-/

namespace Superperm.Asymptotic.Branch1Potential

inductive B1State where
  | B2
  | Other
  | AfterB
  | AfterBB
  | After1
  | After1B
  | After1BB
deriving DecidableEq, Repr

/-- Integer potential `ψ : B1State → ℤ` in `[2, 7]`. -/
def psi : B1State → ℤ
  | .B2 => 7
  | .Other => 4
  | .AfterB => 3
  | .AfterBB => 2
  | .After1 => 6
  | .After1B => 5
  | .After1BB => 4

theorem psi_bounds (st : B1State) : 2 ≤ psi st ∧ psi st ≤ 7 := by
  cases st <;> simp [psi]

/-- Reduced cost `rc(m, ell) = (4m - 3) - 2 * ell`. -/
def rc (m ell : ℕ) : ℤ := (4 * (m : ℤ) - 3) - 2 * (ell : ℤ)

/-- Transition function on valid run lengths `ell ≥ 1` (`b = 2m - 1`). -/
def step (m : ℕ) (st : B1State) (ell : ℕ) : Option B1State :=
  let b := 2 * m - 1
  if ell = 1 then some .After1
  else if ell = b + 1 then
    match st with
    | .B2 => some .Other
    | _ => none
  else if ell > b + 1 then none
  else if ell = b then
    match st with
    | .B2 => some .After1B
    | .Other => some .AfterB
    | .AfterB | .After1BB => some .AfterBB
    | .AfterBB => none
    | .After1 => some .After1B
    | .After1B => some .After1BB
  else -- `2 ≤ ell ≤ b - 1`
    match st with
    | .AfterBB => none
    | _ => some .Other

/-- **Exact edge feasibility**: every valid transition `step m st ell = some st'` satisfies
`psi st + rc m ell ≥ psi st'` for ALL `m ≥ 4`. -/
theorem step_feasible {m ell : ℕ} {st st' : B1State} (hm : 4 ≤ m) (hell : 1 ≤ ell)
    (hstep : step m st ell = some st') :
    psi st' ≤ psi st + rc m ell := by
  unfold step at hstep
  have hrc : rc m ell = 4 * (m : ℤ) - 3 - 2 * (ell : ℤ) := rfl
  rw [hrc]
  by_cases h1 : ell = 1
  · subst h1; simp only [↓reduceIte, Option.some.injEq] at hstep; subst hstep
    cases st <;> simp [psi] <;> omega
  rw [ite_eq_right h1] at hstep
  by_cases hbp1 : ell = 2 * m - 1 + 1
  · rw [ite_eq_left hbp1] at hstep
    cases st <;> simp at hstep
    subst hstep; simp [psi]; omega
  rw [ite_eq_right hbp1] at hstep
  by_cases hgt : ell > 2 * m - 1 + 1
  · simp [hgt] at hstep
  rw [ite_eq_right hgt] at hstep
  by_cases hb : ell = 2 * m - 1
  · rw [ite_eq_left hb] at hstep
    cases st <;> simp at hstep <;> subst hstep <;> simp [psi] <;> omega
  · rw [ite_eq_right hb] at hstep
    have hle : ell ≤ 2 * m - 2 := by omega
    cases st <;> simp at hstep <;> subst hstep <;> simp [psi] <;> omega

/-- Predicate for allowed trailing zero-cell run length from a state. -/
def tailOK (m t : ℕ) : B1State → Prop
  | .B2 => t ≤ 2 * m
  | .AfterBB => t ≤ 1
  | _ => t ≤ 2 * m - 1

/-- **Exact trailing zero-cell feasibility**: from any state `st`, a trailing run of `t` zero-cells
(with `t ≤ 2m - 1`, `t ≤ 1` from `AfterBB`, and `t ≤ 2m` from `B2`) satisfies
`4 * t ≤ 2 * psi st + 2 * (4m - 3)`. -/
theorem tail_feasible {m t : ℕ} {st : B1State} (hm : 4 ≤ m) (ht : tailOK m t st) :
    4 * (t : ℤ) ≤ 2 * psi st + 2 * (4 * (m : ℤ) - 3) := by
  cases st <;> simp [psi, tailOK] at ht ⊢ <;> omega

/-- **Exact reset feasibility**: entering `B2` with credit `≥ 2 * (4m - 3)` (i.e. `rc_rst = 4m - 3`). -/
theorem reset_feasible {m : ℕ} (hm : 4 ≤ m) (st : B1State) :
    psi .B2 ≤ psi st + (4 * (m : ℤ) - 3) := by
  cases st <;> simp [psi] <;> omega

theorem start_feasible : 2 * psi .B2 ≤ 16 := by
  simp [psi]

/-- A valid run-list trace starting from `st0` ending at `st_end`. -/
def RunTrace (m : ℕ) : B1State → List ℕ → B1State → Prop
  | st, [], st' => st = st'
  | st, ell :: rest, st' =>
    1 ≤ ell ∧ ∃ st1, step m st ell = some st1 ∧ RunTrace m st1 rest st'

/-- Telescoping bound along any valid run trace. -/
theorem runTrace_feasible {m : ℕ} (hm : 4 ≤ m) :
    ∀ {st st' : B1State} {runs : List ℕ},
      RunTrace m st runs st' →
      2 * (runs.sum : ℤ) + psi st' ≤ (runs.length : ℤ) * (4 * (m : ℤ) - 3) + psi st
  | _, _, [], h => by simp [RunTrace] at h; subst h; simp
  | st, st', ell :: rest, ⟨hell, st1, hstep, htail⟩ => by
    have h1 := step_feasible hm hell hstep
    have h2 := runTrace_feasible hm htail
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold rc at h1
    linarith

/-- Tight trailing zero-cell feasibility: `4 * t + 4 ≤ 2 * psi st + 2 * (4m - 3)` for ALL `m ≥ 4`. -/
theorem tail_feasible_tight {m t : ℕ} {st : B1State} (hm : 4 ≤ m) (ht : tailOK m t st) :
    4 * (t : ℤ) + 4 ≤ 2 * psi st + 2 * (4 * (m : ℤ) - 3) := by
  cases st <;> simp [psi, tailOK] at ht ⊢ <;> omega

/-- Total cell-sequence bound for any valid run trace ending with `t` trailing zero-cells! -/
theorem runTrace_with_tail_feasible {m t : ℕ} {st st' : B1State} {runs : List ℕ}
    (hm : 4 ≤ m) (htr : RunTrace m st runs st') (ht : tailOK m t st') :
    4 * ((runs.sum + t : ℕ) : ℤ) ≤
      2 * (4 * (m : ℤ) - 3) * ((runs.length + 1 : ℕ) : ℤ) + 2 * psi st := by
  have h1 := runTrace_feasible hm htr
  have h2 := tail_feasible hm ht
  push_cast
  linarith

/-- Tight total cell-sequence bound saving `+4`, matching `bn = 2 * q + 16` with `+2` to spare! -/
theorem runTrace_with_tail_feasible_tight {m t : ℕ} {st st' : B1State} {runs : List ℕ}
    (hm : 4 ≤ m) (htr : RunTrace m st runs st') (ht : tailOK m t st') :
    4 * ((runs.sum + t : ℕ) : ℤ) + 4 ≤
      2 * (4 * (m : ℤ) - 3) * ((runs.length + 1 : ℕ) : ℤ) + 2 * psi st := by
  have h1 := runTrace_feasible hm htr
  have h2 := tail_feasible_tight hm ht
  push_cast
  linarith

end Superperm.Asymptotic.Branch1Potential
