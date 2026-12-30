import Superperm.Asymptotic.Mod0Collisions
import Superperm.Asymptotic.SandwichedCapacity
import Superperm.Asymptotic.HalfarKernel
import Superperm.Parametric.ParametricMod21
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Universal 12-State Dual Potential Automaton & Strict Dominance Over `#65/#55/#34/#9` (`n = 3m`, ALL `m ≥ 5`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, `0 admit`, zero custom axioms).

For EVERY `m ≥ 4` (`s = 3*m + 2 ≥ 14`, `n = 3*m + 3 ≥ 15`, so writing `k = m + 1 ≥ 5`,
`n = 3*k ≥ 15` covers ALL `n ≡ 0 (mod 3)` with `n ≥ 15`, i.e., `1/3` of all integers!):
- Sets `R := m0Order m` (`3 ≤ R ≤ (3*m + 2)^11`), `T0 := 4*m^2 + 5*m - 3`,
  `q := T0 * R - 1`, `cn := 2 * R`, `top := (m + 9) * R + 4`, `bn := 2 * q + 2 * top`.
- Defines the finite 12-constructor dual potential automaton `Mod0State` whose state space and
  transition rules are **independent of `m`**, with `m` and `R` entering only parametrically.
- Proves `psi_bounds`, `step_valid`, `step_feasible`, `tail_feasible` for ALL `m ≥ 4, R ≥ 3`.
- Proves universal `ConditionsC (3*m + 3) (2*R) (2*q + 2*top) q` for ALL `m ≥ 4, 3 ≤ R ≤ (3*m + 2)^11`.
- Proves strict dominance of `boundC` over **Bucciotti `#65` (`bucciotti65Mod0LB`)**,
  **Jung `#55` = Pantone `#34` (`pantone34Mod0LB`)**, and **Halfar `#9` (`halfar9Mod0LB`)**
  for EVERY `m ≥ 4` (`n = 3*m + 3 ≥ 15`)!
-/

namespace Superperm.Asymptotic.Mod0Potential

open SuperpermLowerBounds Superperm.Asymptotic.SandwichedCapacity
open Superperm.Asymptotic.Mod0Collisions Superperm.Parametric

/-! ## 1. Parameters & Automaton States -/

/-- Exact Bucciotti/Dual-B+ slope numerator `T0(m) = 4*m^2 + 5*m - 3` (`m ≥ 4`, `n = 3*m + 3`). -/
def T0Nat (m : ℕ) : ℕ := 4 * m * m + 5 * m - 3

/-- Exact `q = T0(m) * R - 1`. -/
def qMod0 (m R : ℕ) : ℕ := T0Nat m * R - 1

/-- Potential ceiling `top = (m + 9) * R + 4`. -/
def topMod0 (m R : ℕ) : ℕ := (m + 9) * R + 4

/-- Boundary constant `bn = 2 * q + 2 * top`. -/
def bnMod0 (m R : ℕ) : ℕ := 2 * qMod0 m R + 2 * topMod0 m R

/-- Signed base potential `base = (m + 5) * R + 2`. -/
def baseMod0 (m R : ℕ) : ℤ := ((m : ℤ) + 5) * (R : ℤ) + 2

/-- Signed top potential `top = (m + 9) * R + 4`. -/
def topMod0Z (m R : ℕ) : ℤ := ((m : ℤ) + 9) * (R : ℤ) + 4

/-- Reduced cost per run of length `ell`: `rc m R ell = R * (4*m^2 + 5*m - 3 - 2*ell) - 1`. -/
def rc (m R ell : ℕ) : ℤ :=
  (R : ℤ) * ((4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3) - 2 * (ell : ℤ)) - 1

/-- Finite 12-constructor dual potential automaton state (`m`-independent). -/
inductive Mod0State where
  | B2
  | PLeM1
  | PLeM2
  | Flg1
  | Flg2
  | Flg3
  | BOrBp1
  | Lo
  | LoP1
  | HiMid
  | Other
  | Pure (len : ℕ) (lastA : Bool)
deriving DecidableEq, Repr

/-- State invariant: `Pure len _` keeps `1 ≤ len ≤ 2 * R - 1`. -/
def ValidState (R : ℕ) : Mod0State → Prop
  | .Pure len _ => 1 ≤ len ∧ len ≤ 2 * R - 1
  | _ => True

/-- Exact closed-form dual potential `ψ : Mod0State → ℤ`. -/
def psi (m R : ℕ) : Mod0State → ℤ
  | .B2 | .PLeM1 | .PLeM2 => topMod0Z m R
  | .Flg1 | .Flg2 => 0
  | .Flg3 => baseMod0 m R - 2 * (R : ℤ)
  | .BOrBp1 => 4 * (R : ℤ) + 3
  | .Lo => baseMod0 m R - ((m : ℤ) - 2) * (R : ℤ)
  | .LoP1 => baseMod0 m R - ((m : ℤ) - 1) * (R : ℤ) - 2
  | .HiMid => baseMod0 m R - ((m : ℤ) + 1) * (R : ℤ)
  | .Other => baseMod0 m R
  | .Pure len true => baseMod0 m R - ((m : ℤ) + 1) * (R : ℤ) - (len : ℤ)
  | .Pure len false => baseMod0 m R - (len : ℤ)

/-- Previous run had length `≥ 2`. -/
def pGe2 : Mod0State → Bool
  | .B2 | .PLeM1 => false
  | _ => true

/-- Previous run had length `≥ m + 2`. -/
def pGeMp2 : Mod0State → Bool
  | .B2 | .PLeM1 | .PLeM2 => false
  | _ => true

/-- Previous run had length `≥ lo`. -/
def pGeLo : Mod0State → Bool
  | .BOrBp1 | .Lo | .LoP1 | .HiMid | .Pure _ true => true
  | _ => false

/-- Previous run had length `≥ lo + 1`. -/
def pGeLoP1 : Mod0State → Bool
  | .BOrBp1 | .LoP1 | .HiMid | .Pure _ true => true
  | _ => false

/-- Previous run had length `≥ lo + 2`. -/
def pGeLoP2 : Mod0State → Bool
  | .BOrBp1 | .HiMid | .Pure _ true => true
  | _ => false

/-- Inner state-dispatch body of `step` after peeling the 7 guard conditions. -/
def stepBody (m R : ℕ) (st : Mod0State) (ell : ℕ) : Option Mod0State :=
  let b := b0 m
  let a := a0 m
  let lo := lo0 m
  let c := c0 m
  match st with
  | .Pure len true =>
    if ell = c then
      if len = 2 * R - 1 then none else some (.Pure (len + 1) false)
    else if ell = lo - 1 then some .Flg2
    else if ell = 1 then some .PLeM1
    else if ell ≤ m + 1 then some .PLeM2
    else some .Other
  | .Pure len false =>
    if ell = a then
      if len = 2 * R - 1 then none else some (.Pure (len + 1) true)
    else if ell = b then some .Flg1
    else if ell = lo - 1 then some .Flg3
    else if ell = 1 then some .PLeM1
    else if ell ≤ m + 1 then some .PLeM2
    else if ell = c then some (.Pure 1 false)
    else if ell = lo then some .Lo
    else if ell = lo + 1 then some .LoP1
    else if ell ≥ lo + 2 then some .HiMid
    else some .Other
  | _ =>
    if ell = b ∧ pGeMp2 st then some .Flg1
    else if ell = lo - 1 ∧ pGeLoP2 st then some .Flg2
    else if ell = lo - 1 ∧ pGe2 st then some .Flg3
    else if ell = 1 then some .PLeM1
    else if ell ≤ m + 1 then some .PLeM2
    else if ell = c then some (.Pure 1 false)
    else if ell = a then some (.Pure 1 true)
    else if ell = b then some .BOrBp1
    else if ell = lo then some .Lo
    else if ell = lo + 1 then some .LoP1
    else if ell ≥ lo + 2 then some .HiMid
    else some .Other

/-- Deterministic transition function `step m R st ell` (`none` = forbidden by `Mod0Collisions`). -/
def step (m R : ℕ) (st : Mod0State) (ell : ℕ) : Option Mod0State :=
  let p := pOrd0 m
  let lo := lo0 m
  if ell < 1 ∨ ell > p then none
  else if ell = p then
    if st = .B2 then some .BOrBp1 else none
  else if st = .Flg1 ∧ ell ≥ m + 1 then none
  else if st = .Flg2 then none
  else if st = .Flg3 ∧ ell ≥ lo + 2 then none
  else if pGeLo st ∧ ell ≥ lo + 1 then none
  else if pGeLoP1 st ∧ ell ≥ lo then none
  else stepBody m R st ell

/-- Allowed trailing `0`-cell count `zcnt` before a final piece `Q :: F1 :: F2` (`R'.length ≥ 2`). -/
def mod0TailOK (m : ℕ) (st : Mod0State) (zcnt : ℕ) : Prop :=
  match st with
  | .B2 => zcnt ≤ pOrd0 m - 1
  | .Flg1 => zcnt ≤ m - 1
  | .Flg2 => False
  | .Flg3 => zcnt ≤ lo0 m
  | .BOrBp1 | .LoP1 | .HiMid | .Pure _ true => zcnt ≤ lo0 m - 2
  | .Lo => zcnt ≤ lo0 m - 1
  | .PLeM1 | .PLeM2 | .Other | .Pure _ false => zcnt ≤ pOrd0 m - 2

instance instDecidableMod0TailOK (m : ℕ) (st : Mod0State) (zcnt : ℕ) :
    Decidable (mod0TailOK m st zcnt) := by
  cases st with
  | Pure len lastA =>
    cases lastA <;> unfold mod0TailOK <;> infer_instance
  | _ => unfold mod0TailOK; infer_instance

/-! ## 2. Exact Parametric Bounds, Validity, Edge & Tail Feasibility (`∀ m ≥ 4, R ≥ 3`) -/

theorem psi_bounds {m R : ℕ} (hm : 4 ≤ m) (hR : 3 ≤ R) {st : Mod0State} (hv : ValidState R st) :
    0 ≤ psi m R st ∧ psi m R st ≤ topMod0Z m R := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  cases st with
  | B2 | PLeM1 | PLeM2 => unfold psi topMod0Z; constructor <;> nlinarith
  | Flg1 | Flg2 => unfold psi topMod0Z; constructor <;> nlinarith
  | Flg3 => unfold psi baseMod0 topMod0Z; constructor <;> nlinarith
  | BOrBp1 => unfold psi topMod0Z; constructor <;> nlinarith
  | Lo => unfold psi baseMod0 topMod0Z; constructor <;> nlinarith
  | LoP1 => unfold psi baseMod0 topMod0Z; constructor <;> nlinarith
  | HiMid => unfold psi baseMod0 topMod0Z; constructor <;> nlinarith
  | Other => unfold psi baseMod0 topMod0Z; constructor <;> nlinarith
  | Pure len lastA =>
    dsimp only [ValidState] at hv
    have hl1 : (1 : ℤ) ≤ (len : ℤ) := by exact_mod_cast hv.1
    have hl2 : (len : ℤ) ≤ 2 * (R : ℤ) - 1 := by omega
    cases lastA <;> unfold psi baseMod0 topMod0Z <;> constructor <;> nlinarith

theorem ite_none_eq_some {α : Type} {P : Prop} [Decidable P] {b : Option α} {x : α}
    (h : (if P then none else b) = some x) : ¬ P ∧ b = some x := by
  by_cases hP : P
  · rw [if_pos hP] at h; cases h
  · rw [if_neg hP] at h; exact ⟨hP, h⟩

theorem ite_some_eq_some {α : Type} {P : Prop} [Decidable P] {a : α} {b : Option α} {x : α}
    (h : (if P then some a else b) = some x) : (P ∧ x = a) ∨ (¬ P ∧ b = some x) := by
  by_cases hP : P
  · rw [if_pos hP] at h; cases h; exact Or.inl ⟨hP, rfl⟩
  · rw [if_neg hP] at h; exact Or.inr ⟨hP, h⟩

theorem step_peel_guards {m R : ℕ} {st st' : Mod0State} {ell : ℕ}
    (hs : step m R st ell = some st') :
    (1 ≤ ell ∧ ell ≤ pOrd0 m) ∧
    ((ell = pOrd0 m ∧ st = .B2 ∧ st' = .BOrBp1) ∨
     (ell < pOrd0 m ∧
      ¬ (st = .Flg1 ∧ ell ≥ m + 1) ∧
      st ≠ .Flg2 ∧
      ¬ (st = .Flg3 ∧ ell ≥ lo0 m + 2) ∧
      ¬ (pGeLo st = true ∧ ell ≥ lo0 m + 1) ∧
      ¬ (pGeLoP1 st = true ∧ ell ≥ lo0 m) ∧
      stepBody m R st ell = some st')) := by
  unfold step at hs
  dsimp only at hs
  obtain ⟨h1, hs⟩ := ite_none_eq_some hs
  refine ⟨by omega, ?_⟩
  by_cases hp : ell = pOrd0 m
  · rw [if_pos hp] at hs
    by_cases hb2 : st = .B2
    · rw [if_pos hb2] at hs; cases hs; exact Or.inl ⟨hp, hb2, rfl⟩
    · rw [if_neg hb2] at hs; cases hs
  · rw [if_neg hp] at hs
    obtain ⟨h2, hs⟩ := ite_none_eq_some hs
    obtain ⟨h3, hs⟩ := ite_none_eq_some hs
    obtain ⟨h4, hs⟩ := ite_none_eq_some hs
    obtain ⟨h5, hs⟩ := ite_none_eq_some hs
    obtain ⟨h6, hs⟩ := ite_none_eq_some hs
    exact Or.inr ⟨by omega, h2, h3, h4, h5, h6, hs⟩

theorem step_valid {m R : ℕ} (hR : 3 ≤ R) {st st' : Mod0State} {ell : ℕ}
    (hv : ValidState R st) (hs : step m R st ell = some st') :
    ValidState R st' := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, hbody⟩⟩ := step_peel_guards hs
  · trivial
  · unfold stepBody at hbody
    cases st with
    | Pure len lastA =>
      dsimp only [ValidState] at hv
      cases lastA with
      | true =>
        dsimp only at hbody
        by_cases hc : ell = c0 m
        · rw [if_pos hc] at hbody
          obtain ⟨hne, hbody⟩ := ite_none_eq_some hbody
          cases hbody; exact ⟨by omega, by omega⟩
        · rw [if_neg hc] at hbody
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          cases hbody; trivial
      | false =>
        dsimp only at hbody
        by_cases ha : ell = a0 m
        · rw [if_pos ha] at hbody
          obtain ⟨hne, hbody⟩ := ite_none_eq_some hbody
          cases hbody; exact ⟨by omega, by omega⟩
        · rw [if_neg ha] at hbody
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · exact ⟨by omega, by omega⟩
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
          cases hbody; trivial
    | _ =>
      dsimp only at hbody
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · exact ⟨by omega, by omega⟩
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · exact ⟨by omega, by omega⟩
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨_, hbody⟩; · trivial
      cases hbody; trivial

private theorem rc_anti {m R e1 e2 : ℕ} (h : e1 ≤ e2) : rc m R e2 ≤ rc m R e1 := by
  unfold rc
  have hZ : (e1 : ℤ) ≤ (e2 : ℤ) := by exact_mod_cast h
  have hR : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
  nlinarith

private theorem mod0_consts_cast {m : ℕ} (hm : 4 ≤ m) :
    ((pOrd0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) + 1 ∧
    ((b0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) ∧
    ((a0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) - 1 ∧
    ((lo0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 2 * (m : ℤ) ∧
    ((c0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 2 * (m : ℤ) - 2 := by
  have hp : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 16 ≤ m * m := by nlinarith
  have hpZ : ((pOrd0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) + 1 := by
    rw [hp]; push_cast; ring
  have hloZ : ((lo0 m : ℕ) : ℤ) = 2 * (m : ℤ) * (m : ℤ) + 2 * (m : ℤ) := by
    unfold lo0; rw [Nat.cast_sub (by rw [hp]; omega), Nat.cast_sub (by rw [hp]; omega), hpZ]; push_cast; ring
  refine ⟨hpZ, ?_, ?_, hloZ, ?_⟩
  · unfold b0; rw [Nat.cast_sub (by rw [hp]; omega), hpZ]; push_cast; ring
  · unfold a0; rw [Nat.cast_sub (by rw [hp]; omega), hpZ]; push_cast; ring
  · unfold c0; rw [Nat.cast_sub (by unfold lo0; rw [hp]; omega), hloZ]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Universal Edge Feasibility**: for ALL `m ≥ 4`, `R ≥ 3`, every valid transition satisfies
`psi m R st' ≤ psi m R st + rc m R ell`! -/
theorem step_feasible {m R : ℕ} (hm : 4 ≤ m) (hR : 3 ≤ R) {st st' : Mod0State} {ell : ℕ}
    (hv : ValidState R st) (hs : step m R st ell = some st') :
    psi m R st' ≤ psi m R st + rc m R ell := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 16 ≤ m * m := by nlinarith
  obtain ⟨hpZ, hbZ, haZ, hloZ, hcZ⟩ := mod0_consts_cast hm
  have hrc_p : rc m R (pOrd0 m) = -((m : ℤ) + 5) * (R : ℤ) - 1 := by unfold rc; rw [hpZ]; ring
  have hrc_b : rc m R (b0 m) = -((m : ℤ) + 3) * (R : ℤ) - 1 := by unfold rc; rw [hbZ]; ring
  have hrc_a : rc m R (a0 m) = -((m : ℤ) + 1) * (R : ℤ) - 1 := by unfold rc; rw [haZ]; ring
  have hrc_lo : rc m R (lo0 m) = ((m : ℤ) - 3) * (R : ℤ) - 1 := by unfold rc; rw [hloZ]; ring
  have hrc_lop1 : rc m R (lo0 m + 1) = ((m : ℤ) - 5) * (R : ℤ) - 1 := by
    unfold rc; push_cast; rw [hloZ]; ring
  have hrc_lom1 : rc m R (lo0 m - 1) = ((m : ℤ) - 1) * (R : ℤ) - 1 := by
    have h1 : 1 ≤ lo0 m := by unfold lo0; rw [hp_eq]; omega
    unfold rc; rw [Nat.cast_sub h1]; push_cast; rw [hloZ]; ring
  have hrc_c : rc m R (c0 m) = ((m : ℤ) + 1) * (R : ℤ) - 1 := by unfold rc; rw [hcZ]; ring
  have hrc_cm1 : rc m R (c0 m - 1) = ((m : ℤ) + 3) * (R : ℤ) - 1 := by
    have h1 : 1 ≤ c0 m := by unfold c0 lo0; rw [hp_eq]; omega
    unfold rc; rw [Nat.cast_sub h1]; push_cast; rw [hcZ]; ring
  have hrc_am1 : rc m R (a0 m - 1) = -((m : ℤ) - 1) * (R : ℤ) - 1 := by
    have h1 : 1 ≤ a0 m := by unfold a0; rw [hp_eq]; omega
    unfold rc; rw [Nat.cast_sub h1]; push_cast; rw [haZ]; ring
  have hrc_mp1 : rc m R (m + 1) = (4 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) - 5) * (R : ℤ) - 1 := by
    unfold rc; push_cast; ring
  have hrc_mp1_ge : topMod0Z m R ≤ rc m R (m + 1) := by
    rw [hrc_mp1]; unfold topMod0Z
    have hlin : (m : ℤ) + 15 ≤ 4 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) - 5 := by nlinarith
    have hmul : ((m : ℤ) + 15) * (R : ℤ) ≤ (4 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) - 5) * (R : ℤ) :=
      mul_le_mul_of_nonneg_right hlin (by linarith)
    nlinarith
  have hord : m + 1 < c0 m ∧ c0 m + 1 = lo0 m - 1 ∧ lo0 m - 1 < lo0 m ∧
      lo0 m + 1 < a0 m ∧ a0 m + 1 = b0 m ∧ b0 m + 1 = pOrd0 m := by
    unfold c0 lo0 a0 b0; rw [hp_eq]; omega
  -- Helper: when `ell ≤ m + 1`, `rc m R ell ≥ topMod0Z m R`, so ANY `st'` works!
  have hle_mp1 : ∀ st1 st2, ValidState R st1 → ell ≤ m + 1 →
      psi m R st2 ≤ topMod0Z m R → psi m R st2 ≤ psi m R st1 + rc m R ell := by
    intro st1 st2 hv1 hle htop
    have h0 := (psi_bounds hm hR hv1).1
    have hr := rc_anti (m := m) (R := R) hle
    linarith only [h0, hr, hrc_mp1_ge, htop]
  obtain ⟨⟨hell1, hellp⟩, ⟨rfl, rfl, rfl⟩ | ⟨hell_lt, hflg1, hflg2, hflg3, hplo, hplop1, hbody⟩⟩ :=
    step_peel_guards hs
  · rw [hrc_p]; unfold psi topMod0Z; nlinarith only [hmZ, hRZ]
  · by_cases hpure : ∃ len lastA, st = .Pure len lastA
    · obtain ⟨len, lastA, rfl⟩ := hpure
      unfold stepBody at hbody
      dsimp only [ValidState] at hv
      have hl1 : (1 : ℤ) ≤ (len : ℤ) := by exact_mod_cast hv.1
      have hl2 : (len : ℤ) ≤ 2 * (R : ℤ) - 1 := by omega
      cases lastA with
      | true =>
        dsimp only [pGeLo, pGeLoP1] at hplo hplop1
        dsimp only at hbody
        have hlt_lo : ell < lo0 m := by by_contra h; exact hplop1 ⟨rfl, by omega⟩
        by_cases hc : ell = c0 m
        · rw [if_pos hc] at hbody
          obtain ⟨hne, hbody⟩ := ite_none_eq_some hbody
          cases hbody; subst hc; rw [hrc_c]; unfold psi baseMod0; push_cast; linarith
        · rw [if_neg hc] at hbody
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨hnlom1, hbody⟩
          · rw [hrc_lom1]; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2]
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨_, hbody⟩
          · exact hle_mp1 (.Pure len true) .PLeM1 hv (by omega) (by unfold psi; linarith)
          rcases ite_some_eq_some hbody with ⟨hle, rfl⟩ | ⟨_, hbody⟩
          · exact hle_mp1 (.Pure len true) .PLeM2 hv hle (by unfold psi; linarith)
          cases hbody
          have hr := rc_anti (m := m) (R := R) (show ell ≤ c0 m - 1 by omega)
          rw [hrc_cm1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2, hr]
      | false =>
        dsimp only at hbody
        by_cases ha : ell = a0 m
        · rw [if_pos ha] at hbody
          obtain ⟨hne, hbody⟩ := ite_none_eq_some hbody
          cases hbody; subst ha; rw [hrc_a]; unfold psi baseMod0; push_cast; linarith
        · rw [if_neg ha] at hbody
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨hnb, hbody⟩
          · rw [hrc_b]; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2]
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨hnlom1, hbody⟩
          · rw [hrc_lom1]; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2]
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨_, hbody⟩
          · exact hle_mp1 (.Pure len false) .PLeM1 hv (by omega) (by unfold psi; linarith)
          rcases ite_some_eq_some hbody with ⟨hle, rfl⟩ | ⟨_, hbody⟩
          · exact hle_mp1 (.Pure len false) .PLeM2 hv hle (by unfold psi; linarith)
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨hnc, hbody⟩
          · rw [hrc_c]; unfold psi baseMod0; push_cast; nlinarith only [hmZ, hRZ, hl1, hl2]
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨hnlo, hbody⟩
          · rw [hrc_lo]; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2]
          rcases ite_some_eq_some hbody with ⟨rfl, rfl⟩ | ⟨hnlop1, hbody⟩
          · rw [hrc_lop1]; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2]
          rcases ite_some_eq_some hbody with ⟨_, rfl⟩ | ⟨hnge, hbody⟩
          · have hr := rc_anti (m := m) (R := R) (show ell ≤ a0 m - 1 by omega)
            rw [hrc_am1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2, hr]
          cases hbody
          have hr := rc_anti (m := m) (R := R) (show ell ≤ c0 m - 1 by omega)
          rw [hrc_cm1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl1, hl2, hr]
    · -- All 11 non-Pure constructors share ONE uniform dispatch!
      have hbody' :
          (if ell = b0 m ∧ pGeMp2 st then some .Flg1
           else if ell = lo0 m - 1 ∧ pGeLoP2 st then some .Flg2
           else if ell = lo0 m - 1 ∧ pGe2 st then some .Flg3
           else if ell = 1 then some .PLeM1
           else if ell ≤ m + 1 then some .PLeM2
           else if ell = c0 m then some (.Pure 1 false)
           else if ell = a0 m then some (.Pure 1 true)
           else if ell = b0 m then some .BOrBp1
           else if ell = lo0 m then some .Lo
           else if ell = lo0 m + 1 then some .LoP1
           else if ell ≥ lo0 m + 2 then some .HiMid
           else some .Other) = some st' := by
        cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | _ => exact hbody
      rcases ite_some_eq_some hbody' with ⟨⟨rfl, hmp2⟩, rfl⟩ | ⟨hn1, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => simp [pGeMp2] at hmp2
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 => exact (hflg3 ⟨rfl, by omega⟩).elim
        | BOrBp1 | Lo | LoP1 | HiMid => exact (hplo ⟨rfl, by omega⟩).elim
        | Other => rw [hrc_b]; unfold psi baseMod0; nlinarith only [hmZ, hRZ]
      rcases ite_some_eq_some hbody' with ⟨⟨rfl, hlop2⟩, rfl⟩ | ⟨hn2, hbody'⟩
      · have h0 := (psi_bounds hm hR hv).1
        rw [show psi m R .Flg2 = 0 from rfl, hrc_lom1]; nlinarith only [hmZ, hRZ, h0]
      rcases ite_some_eq_some hbody' with ⟨⟨rfl, hp2⟩, rfl⟩ | ⟨hn3, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 => simp [pGe2] at hp2
        | PLeM2 => rw [hrc_lom1]; unfold psi baseMod0 topMod0Z; nlinarith only [hmZ, hRZ]
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 | Lo | Other => rw [hrc_lom1]; unfold psi baseMod0; nlinarith only [hmZ, hRZ]
        | BOrBp1 | HiMid => exact (hn2 ⟨rfl, rfl⟩).elim
        | LoP1 => rw [hrc_lom1]; unfold psi baseMod0; nlinarith only [hmZ, hRZ]
      rcases ite_some_eq_some hbody' with ⟨rfl, rfl⟩ | ⟨hn4, hbody'⟩
      · exact hle_mp1 st .PLeM1 hv (by omega) (by unfold psi; linarith)
      rcases ite_some_eq_some hbody' with ⟨hle, rfl⟩ | ⟨hn5, hbody'⟩
      · exact hle_mp1 st .PLeM2 hv hle (by unfold psi; linarith)
      rcases ite_some_eq_some hbody' with ⟨rfl, rfl⟩ | ⟨hn6, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => rw [hrc_c]; unfold psi baseMod0 topMod0Z; push_cast; nlinarith only [hmZ, hRZ]
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 | BOrBp1 | Lo | LoP1 | HiMid | Other =>
          rw [hrc_c]; unfold psi baseMod0; push_cast; nlinarith only [hmZ, hRZ]
      rcases ite_some_eq_some hbody' with ⟨rfl, rfl⟩ | ⟨hn7, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => rw [hrc_a]; unfold psi baseMod0 topMod0Z; push_cast; nlinarith only [hmZ, hRZ]
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 => exact (hflg3 ⟨rfl, by omega⟩).elim
        | BOrBp1 | Lo | LoP1 | HiMid => exact (hplo ⟨rfl, by omega⟩).elim
        | Other => rw [hrc_a]; unfold psi baseMod0; push_cast; nlinarith only [hmZ, hRZ]
      rcases ite_some_eq_some hbody' with ⟨rfl, rfl⟩ | ⟨hn8, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => rw [hrc_b]; unfold psi topMod0Z; nlinarith only [hmZ, hRZ]
        | Flg1 | Flg2 | Flg3 | BOrBp1 | Lo | LoP1 | HiMid | Other => exact (hn1 ⟨rfl, rfl⟩).elim
      rcases ite_some_eq_some hbody' with ⟨rfl, rfl⟩ | ⟨hn9, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => rw [hrc_lo]; unfold psi baseMod0 topMod0Z; nlinarith only [hmZ, hRZ]
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 | Lo | Other => rw [hrc_lo]; unfold psi baseMod0; nlinarith only [hmZ, hRZ]
        | BOrBp1 | LoP1 | HiMid => exact (hplop1 ⟨rfl, by omega⟩).elim
      rcases ite_some_eq_some hbody' with ⟨rfl, rfl⟩ | ⟨hn10, hbody'⟩
      · cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => rw [hrc_lop1]; unfold psi baseMod0 topMod0Z; nlinarith only [hmZ, hRZ]
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 | Other => rw [hrc_lop1]; unfold psi baseMod0; nlinarith only [hmZ, hRZ]
        | BOrBp1 | Lo | LoP1 | HiMid => exact (hplo ⟨rfl, by omega⟩).elim
      rcases ite_some_eq_some hbody' with ⟨hge, rfl⟩ | ⟨hn11, hbody'⟩
      · have hr := rc_anti (m := m) (R := R) (show ell ≤ a0 m - 1 by omega)
        rw [hrc_am1] at hr
        cases st with
        | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
        | B2 | PLeM1 | PLeM2 => unfold psi baseMod0 topMod0Z; nlinarith only [hmZ, hRZ, hr]
        | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
        | Flg2 => exact (hflg2 rfl).elim
        | Flg3 => exact (hflg3 ⟨rfl, by omega⟩).elim
        | BOrBp1 | Lo | LoP1 | HiMid => exact (hplo ⟨rfl, by omega⟩).elim
        | Other => unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]
      cases hbody'
      have hle_lom1 : ell ≤ lo0 m - 1 := by omega
      have hle_cm1 : pGe2 st = true → ell ≤ c0 m - 1 := fun hp2 => by
        have hne : ell ≠ lo0 m - 1 := fun h => hn3 ⟨h, hp2⟩
        omega
      have hr_lom1 : ((m : ℤ) - 1) * (R : ℤ) - 1 ≤ rc m R ell := by
        rw [← hrc_lom1]; exact rc_anti hle_lom1
      have hr_cm1 : pGe2 st = true → ((m : ℤ) + 3) * (R : ℤ) - 1 ≤ rc m R ell := fun hp2 => by
        rw [← hrc_cm1]; exact rc_anti (hle_cm1 hp2)
      cases st with
      | Pure len lastA => exact (hpure ⟨len, lastA, rfl⟩).elim
      | B2 | PLeM1 => unfold psi baseMod0 topMod0Z; nlinarith only [hmZ, hRZ, hr_lom1]
      | PLeM2 => have hr := hr_cm1 rfl; unfold psi baseMod0 topMod0Z; nlinarith only [hmZ, hRZ, hr]
      | Flg1 => exact (hflg1 ⟨rfl, by omega⟩).elim
      | Flg2 => exact (hflg2 rfl).elim
      | Flg3 | BOrBp1 | Lo | LoP1 | HiMid | Other =>
        have hr := hr_cm1 rfl; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]

/-- **Universal Tail Feasibility**: for ALL `m ≥ 4`, `R ≥ 3`, whenever `mod0TailOK m st zcnt`,
`0 ≤ psi m R st + rc m R (zcnt + 1)`! -/
theorem tail_feasible {m R : ℕ} (hm : 4 ≤ m) (hR : 3 ≤ R) {st : Mod0State} {zcnt : ℕ}
    (hv : ValidState R st) (ht : mod0TailOK m st zcnt) :
    0 ≤ psi m R st + rc m R (zcnt + 1) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hp_eq : pOrd0 m = 2 * m * m + 3 * m + 1 := by unfold pOrd0; ring
  have hm2 : 16 ≤ m * m := by nlinarith only [hm]
  obtain ⟨hpZ, hbZ, _, hloZ, _⟩ := mod0_consts_cast hm
  have hrc_p : rc m R (pOrd0 m) = -((m : ℤ) + 5) * (R : ℤ) - 1 := by unfold rc; rw [hpZ]; ring
  have hrc_b : rc m R (b0 m) = -((m : ℤ) + 3) * (R : ℤ) - 1 := by unfold rc; rw [hbZ]; ring
  have hrc_lo : rc m R (lo0 m) = ((m : ℤ) - 3) * (R : ℤ) - 1 := by unfold rc; rw [hloZ]; ring
  have hrc_lop1 : rc m R (lo0 m + 1) = ((m : ℤ) - 5) * (R : ℤ) - 1 := by
    unfold rc; push_cast; rw [hloZ]; ring
  have hrc_lom1 : rc m R (lo0 m - 1) = ((m : ℤ) - 1) * (R : ℤ) - 1 := by
    have h1 : 1 ≤ lo0 m := by unfold lo0; rw [hp_eq]; omega
    unfold rc; rw [Nat.cast_sub h1]; push_cast; rw [hloZ]; ring
  have hrc_m : rc m R m = (4 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) - 3) * (R : ℤ) - 1 := by
    unfold rc; ring
  cases st with
  | B2 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ pOrd0 m by rw [hp_eq] at ht ⊢; omega)
    rw [hrc_p] at hr; unfold psi topMod0Z; nlinarith only [hmZ, hRZ, hr]
  | Flg1 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ m by omega)
    rw [hrc_m] at hr; unfold psi
    have hlin : (1 : ℤ) ≤ 4 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) - 3 := by nlinarith only [hmZ]
    have hmul := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℤ) ≤ (R : ℤ))
    linarith only [hr, hmul, hRZ]
  | Flg2 => cases ht
  | Flg3 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ lo0 m + 1 by omega)
    rw [hrc_lop1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]
  | BOrBp1 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ lo0 m - 1 by unfold lo0 at ht ⊢; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_lom1] at hr; unfold psi; nlinarith only [hmZ, hRZ, hr]
  | Lo =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ lo0 m by unfold lo0 at ht ⊢; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_lo] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]
  | LoP1 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ lo0 m - 1 by unfold lo0 at ht ⊢; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_lom1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]
  | HiMid =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ lo0 m - 1 by unfold lo0 at ht ⊢; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_lom1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]
  | PLeM1 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ b0 m by unfold b0; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_b] at hr; unfold psi topMod0Z; nlinarith only [hmZ, hRZ, hr]
  | PLeM2 =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ b0 m by unfold b0; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_b] at hr; unfold psi topMod0Z; nlinarith only [hmZ, hRZ, hr]
  | Other =>
    dsimp only [mod0TailOK] at ht
    have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ b0 m by unfold b0; rw [hp_eq] at ht ⊢; omega)
    rw [hrc_b] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hr]
  | Pure len lastA =>
    dsimp only [ValidState] at hv
    have hl2 : (len : ℤ) ≤ 2 * (R : ℤ) - 1 := by omega
    cases lastA with
    | true =>
      dsimp only [mod0TailOK] at ht
      have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ lo0 m - 1 by unfold lo0 at ht ⊢; rw [hp_eq] at ht ⊢; omega)
      rw [hrc_lom1] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl2, hr]
    | false =>
      dsimp only [mod0TailOK] at ht
      have hr := rc_anti (m := m) (R := R) (show zcnt + 1 ≤ b0 m by unfold b0; rw [hp_eq] at ht ⊢; omega)
      rw [hrc_b] at hr; unfold psi baseMod0; nlinarith only [hmZ, hRZ, hl2, hr]

/-! ## 3. Universal `ConditionsC` for ALL `m ≥ 4`, `R ≥ 3` -/

theorem T0Nat_cast {m : ℕ} (hm : 4 ≤ m) :
    (T0Nat m : ℤ) = 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by
  have h3 : 3 ≤ 4 * m * m + 5 * m := by nlinarith
  unfold T0Nat; rw [Nat.cast_sub h3]; push_cast; ring

theorem qMod0_cast {m R : ℕ} (hm : 4 ≤ m) (hR : 1 ≤ R) :
    (qMod0 m R : ℤ) = (4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3) * (R : ℤ) - 1 := by
  have hm2 : 16 ≤ m * m := by nlinarith
  have hT : 1 ≤ T0Nat m := by unfold T0Nat; omega
  have h1 : 1 ≤ T0Nat m * R := Nat.mul_pos hT hR
  unfold qMod0; rw [Nat.cast_sub h1, Nat.cast_mul, T0Nat_cast hm]; push_cast; ring

private theorem conditionsC_of_int {k cn bn q : ℕ} (hk : 5 ≤ k) (hq : 0 < q)
    (hi : (bn : ℤ) + (cn : ℤ) * (k : ℤ) ≤ (q : ℤ) * (k : ℤ) * ((k : ℤ) - 5))
    (hii : (bn : ℤ) + 4 * (cn : ℤ) + 2 * (q : ℤ) * (k : ℤ) ≤
      4 * (q : ℤ) * ((k : ℤ) - 3) + ((q : ℤ) * ((k : ℤ) - 5) - (cn : ℤ)) * ((k : ℤ) - 2))
    (hiii : 2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ) + (cn : ℤ) * ((k : ℤ) - 1) ≤
      (q : ℤ) * ((k : ℤ) * (k : ℤ) - 4 * (k : ℤ) + 1)) :
    ConditionsC k cn bn q where
  q_pos := hq
  cond_i := by
    have hZ : ((bn + cn * k : ℕ) : ℤ) ≤ ((q * k * (k - 5) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hk]; exact hi
    exact_mod_cast hZ
  cond_ii := by
    have hslope : cn ≤ q * (k - 5) := by
      have h1 : (cn : ℤ) * (k : ℤ) ≤ (q : ℤ) * ((k : ℤ) - 5) * (k : ℤ) := by linarith
      have h2 : (cn : ℤ) ≤ (q : ℤ) * ((k : ℤ) - 5) :=
        le_of_mul_le_mul_right h1 (by positivity : (0 : ℤ) < (k : ℤ))
      have h3 : ((cn : ℕ) : ℤ) ≤ ((q * (k - 5) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hk]; exact h2
      exact_mod_cast h3
    have hZ :
        ((bn + 4 * cn + 2 * q * k : ℕ) : ℤ) ≤
          ((4 * q * (k - 3) + (q * (k - 5) - cn) * (k - 2) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hk, Nat.cast_sub (by omega : 3 ≤ k),
        Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub hslope]
      exact hii
    exact_mod_cast hZ
  cond_iii := by
    have hkk : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have hZ :
        ((2 * q * (k - 2) + bn + cn * (k - 1) : ℕ) : ℤ) ≤
          ((q * (k * k - 4 * k + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_sub hkk]
      exact hiii
    exact_mod_cast hZ

/-- Universal `ConditionsC` for ALL `m ≥ 4`, `R ≥ 3`! -/
theorem conditionsC_mod0_all {m R : ℕ} (hm : 4 ≤ m) (hR : 3 ≤ R) :
    ConditionsC (3 * m + 3) (2 * R) (bnMod0 m R) (qMod0 m R) := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hRZ : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hqZ := qMod0_cast hm (by omega : 1 ≤ R)
  have hT_ge : 81 ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith
  have hq_lb : 81 * (R : ℤ) - 1 ≤ (qMod0 m R : ℤ) := by
    rw [hqZ]; have := mul_le_mul_of_nonneg_right hT_ge (by linarith : (0 : ℤ) ≤ (R : ℤ)); linarith
  have hq_pos : 0 < qMod0 m R := by
    have : (0 : ℤ) < (qMod0 m R : ℤ) := by linarith
    exact_mod_cast this
  have hbnZ : (bnMod0 m R : ℤ) = 2 * (qMod0 m R : ℤ) + 2 * (((m : ℤ) + 9) * (R : ℤ) + 4) := by
    unfold bnMod0 topMod0; push_cast; ring
  have hkZ : ((3 * m + 3 : ℕ) : ℤ) = 3 * (m : ℤ) + 3 := by push_cast; ring
  have hq_ge_mR : (m : ℤ) * (R : ℤ) ≤ (qMod0 m R : ℤ) := by
    rw [hqZ]
    have h1 : (m : ℤ) + 1 ≤ 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℤ) ≤ (R : ℤ))
    nlinarith
  apply conditionsC_of_int (by omega) hq_pos
  · rw [hbnZ, hkZ]; push_cast
    -- Need `2*q + 2*(m+9)*R + 8 + 2*R*(3*m+3) ≤ q*(3*m+3)*(3*m-2)`
    have h1 : 10 * (qMod0 m R : ℤ) ≤ (qMod0 m R : ℤ) * (3 * (m : ℤ) + 3) * (3 * (m : ℤ) - 2) := by
      have : 10 ≤ (3 * (m : ℤ) + 3) * (3 * (m : ℤ) - 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℤ) ≤ (qMod0 m R : ℤ))]
    nlinarith
  · rw [hbnZ, hkZ]; push_cast
    have h1 : 20 * (qMod0 m R : ℤ) ≤ (qMod0 m R : ℤ) * (3 * (m : ℤ) - 2) * (3 * (m : ℤ) + 1) := by
      have : 20 ≤ (3 * (m : ℤ) - 2) * (3 * (m : ℤ) + 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℤ) ≤ (qMod0 m R : ℤ))]
    nlinarith
  · rw [hbnZ, hkZ]; push_cast
    have h1 : (qMod0 m R : ℤ) * (9 * (m : ℤ) * (m : ℤ) + 6 * (m : ℤ) - 2) =
        (qMod0 m R : ℤ) * ((3 * (m : ℤ) + 3) * (3 * (m : ℤ) + 3) - 4 * (3 * (m : ℤ) + 3) + 1) := by ring
    have h2 : 8 * (m : ℤ) + 10 ≤ 9 * (m : ℤ) * (m : ℤ) + 6 * (m : ℤ) - 2 := by nlinarith
    have h3 : (qMod0 m R : ℤ) * (8 * (m : ℤ) + 10) ≤
        (qMod0 m R : ℤ) * (9 * (m : ℤ) * (m : ℤ) + 6 * (m : ℤ) - 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith

/-! ## 4. Exact Comparison Bounds (`#65`, `#55/#34`, `#9`) & Universal Strict Dominance -/

/-- Exact Bucciotti `#65` (`bound_bucciotti_mod3_0 (3*m + 3)`) lower bound for `n = 3*m + 3` (`m ≥ 4`):
`h = (4*m^2 + 5*m - 2)/2`, `t_B = 2*h - 1 = 4*m^2 + 5*m - 3`, `p_B = h + (m + 5)/2`. -/
def bucciotti65Mod0LB (m : ℕ) : ℤ :=
  let n : ℕ := 3 * m + 3
  let s : ℤ := 3 * (m : ℤ) + 2
  let dPoly : ℤ := s * s - 2 * s - 2
  let tB : ℤ := 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3
  let fourPB : ℤ := 8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6
  let F : ℤ := ((n - 2).factorial : ℤ)
  (hpv n : ℤ) + ceilDiv (2 * tB * (F - (s - 1)) - fourPB) (tB * dPoly - 2 * s)

/-- Exact Pantone `#34` (= Jung `#55` on `n = 3*m + 3`) lower bound:
`t_P = (8*m^2 + 10*m - 5)/2`, `p_P = (m + 1)*(2*m + 1)`. -/
def pantone34Mod0LB (m : ℕ) : ℤ :=
  let n : ℕ := 3 * m + 3
  let s : ℤ := 3 * (m : ℤ) + 2
  let dPoly : ℤ := s * s - 2 * s - 2
  let twoTP : ℤ := 8 * (m : ℤ) * (m : ℤ) + 10 * (m : ℤ) - 5
  let eightPP : ℤ := 8 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1)
  let F : ℤ := ((n - 2).factorial : ℤ)
  (hpv n : ℤ) + ceilDiv (2 * twoTP * (F - (s - 1)) - eightPP) (twoTP * dPoly - 4 * s)

/-- Exact Halfar `#9` lower bound on `n = 3*m + 3`. -/
def halfar9Mod0LB (m : ℕ) : ℤ :=
  let n : ℕ := 3 * m + 3
  let s : ℤ := 3 * (m : ℤ) + 2
  let dPoly : ℤ := s * s - 2 * s - 2
  let F : ℤ := ((n - 2).factorial : ℤ)
  (hpv n : ℤ) + ceilDiv (2 * (F - (s - 1))) dPoly

/-- Our unconditional `boundC` lower bound for `n = 3*m + 3` (`R = m0Order m`). -/
def boundCMod0 (m : ℕ) : ℕ :=
  boundC (3 * m + 3) (2 * m0Order m) (bnMod0 m (m0Order m)) (qMod0 m (m0Order m))

private theorem ceilDiv_bounds (A B : ℤ) (hB : 0 < B) :
    A ≤ ceilDiv A B * B ∧ ceilDiv A B * B < A + B := by
  unfold ceilDiv
  have hdiv := Int.mul_ediv_add_emod (-A) B
  have hnn := Int.emod_nonneg (-A) (by omega : B ≠ 0)
  have hlt := Int.emod_lt_of_pos (-A) hB
  constructor <;> nlinarith

private theorem ceilDiv_lt_of_cmp (A1 B1 A2 B2 : ℤ) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hcmp : A1 * B2 + 2 * B1 * B2 ≤ A2 * B1) :
    ceilDiv A1 B1 < ceilDiv A2 B2 := by
  have ⟨_, h1hi⟩ := ceilDiv_bounds A1 B1 hB1
  have ⟨h2lo, _⟩ := ceilDiv_bounds A2 B2 hB2
  have h1' : ceilDiv A1 B1 * B1 * B2 < (A1 + B1) * B2 := Int.mul_lt_mul_of_pos_right h1hi hB2
  have h2' : A2 * B1 ≤ ceilDiv A2 B2 * B2 * B1 := Int.mul_le_mul_of_nonneg_right h2lo hB1.le
  have hB12 : 0 < B1 * B2 := Int.mul_pos hB1 hB2
  have h3 : ceilDiv A1 B1 * (B1 * B2) < ceilDiv A2 B2 * (B1 * B2) := by
    have e1 : ceilDiv A1 B1 * (B1 * B2) = ceilDiv A1 B1 * B1 * B2 := by ring
    have e2 : ceilDiv A2 B2 * (B1 * B2) = ceilDiv A2 B2 * B2 * B1 := by ring
    have e3 : (A1 + B1) * B2 = A1 * B2 + B1 * B2 := by ring
    linarith only [h1', h2', hcmp, hB12, e1, e2, e3]
  exact lt_of_mul_lt_mul_right h3 hB12.le

private theorem ceilDiv_le_of_cmp (A1 B1 A2 B2 : ℤ) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hcmp : A1 * B2 ≤ A2 * B1) :
    ceilDiv A1 B1 ≤ ceilDiv A2 B2 := by
  have ⟨_, h1hi⟩ := ceilDiv_bounds A1 B1 hB1
  have ⟨h2lo, _⟩ := ceilDiv_bounds A2 B2 hB2
  have h1' : ceilDiv A1 B1 * B1 * B2 < (A1 + B1) * B2 := Int.mul_lt_mul_of_pos_right h1hi hB2
  have h2' : A2 * B1 ≤ ceilDiv A2 B2 * B2 * B1 := Int.mul_le_mul_of_nonneg_right h2lo hB1.le
  have hB12 : 0 < B1 * B2 := Int.mul_pos hB1 hB2
  have h3 : ceilDiv A1 B1 * (B1 * B2) < (ceilDiv A2 B2 + 1) * (B1 * B2) := by
    have e1 : ceilDiv A1 B1 * (B1 * B2) = ceilDiv A1 B1 * B1 * B2 := by ring
    have e2 : (ceilDiv A2 B2 + 1) * (B1 * B2) = ceilDiv A2 B2 * B2 * B1 + B1 * B2 := by ring
    have e3 : (A1 + B1) * B2 = A1 * B2 + B1 * B2 := by ring
    linarith only [h1', h2', hcmp, hB12, e1, e2, e3]
  have hlt := lt_of_mul_lt_mul_right h3 hB12.le
  omega

private theorem ceilDiv_nat_eq (A B : ℕ) (hB : 0 < B) :
    (((A + B - 1) / B : ℕ) : ℤ) = ceilDiv (A : ℤ) (B : ℤ) := by
  have hmod_lt : (A + B - 1) % B < B := Nat.mod_lt _ hB
  have hdiv : B * ((A + B - 1) / B) + (A + B - 1) % B = A + B - 1 := Nat.div_add_mod _ _
  set k : ℕ := (A + B - 1) / B
  have hlo : (B : ℤ) * (k : ℤ) - (B : ℤ) < (A : ℤ) := by omega
  have hhi : (A : ℤ) ≤ (B : ℤ) * (k : ℤ) := by omega
  unfold ceilDiv
  have h1 : -(A : ℤ) = (B : ℤ) * (-(k : ℤ)) + ((B : ℤ) * (k : ℤ) - (A : ℤ)) := by ring
  rw [h1, Int.mul_add_ediv_left _ _ (by omega : (B : ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

/-- Exact `ceilDiv` form of `boundCMod0 m` for ALL `m ≥ 4`. -/
theorem boundCMod0_eq_ceilDiv {m : ℕ} (hm : 4 ≤ m) :
    let n := 3 * m + 3
    let s : ℤ := 3 * (m : ℤ) + 2
    let dPoly : ℤ := s * s - 2 * s - 2
    let R : ℤ := (m0Order m : ℤ)
    let q : ℤ := (4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3) * R - 1
    let top : ℤ := ((m : ℤ) + 9) * R + 4
    let F : ℤ := ((n - 2).factorial : ℤ)
    (boundCMod0 m : ℤ) = (hpv n : ℤ) + ceilDiv (2 * q * (F - s) - 2 * top) (q * dPoly - 2 * R * s) := by
  intro n s dPoly R q top F
  have hR := (m0Order_bounds hm).1
  have hcond := conditionsC_mod0_all hm hR
  have hpi_pos : 0 < piC n (2 * m0Order m) (qMod0 m (m0Order m)) := hcond.piC_pos (by omega)
  have hnum_le := hcond.full_end_le_factorial (by omega : 5 ≤ n)
  have hpiZ := hcond.piC_cast (by omega : 5 ≤ n)
  have hqZ := qMod0_cast hm (by omega : 1 ≤ m0Order m)
  unfold boundCMod0 boundC
  rw [Nat.cast_add, ceilDiv_nat_eq _ _ hpi_pos]
  congr 1
  have hA : ((2 * qMod0 m (m0Order m) * (n - 2).factorial -
      (2 * qMod0 m (m0Order m) * (n - 2) + bnMod0 m (m0Order m)) : ℕ) : ℤ) =
      2 * q * (F - s) - 2 * top := by
    rw [Nat.cast_sub hnum_le]; unfold bnMod0 topMod0
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)]; rw [hqZ]
    dsimp only [n, s, R, q, top, F]; push_cast; ring
  have hB : (piC n (2 * m0Order m) (qMod0 m (m0Order m)) : ℤ) = q * dPoly - 2 * R * s := by
    rw [hpiZ, hqZ]; dsimp only [n, s, dPoly, R, q]; push_cast; ring
  rw [hA, hB]

/-- Clean inductive bound `k^18 ≤ (k - 1)!` for ALL `k ≥ 29`! -/
private theorem pow18_le_fact_sub1 {k : ℕ} (hk : 29 ≤ k) : k ^ 18 ≤ (k - 1).factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hstep : (k + 1) ^ 18 ≤ k * k ^ 18 := by
      have h56 : 5 * (k + 1) ≤ 6 * k := by omega
      have hp : (5 * (k + 1)) ^ 18 ≤ (6 * k) ^ 18 := Nat.pow_le_pow_left h56 18
      rw [Nat.mul_pow, Nat.mul_pow] at hp
      have hc : 6 ^ 18 ≤ k * 5 ^ 18 := by
        have h29 : 6 ^ 18 ≤ 29 * 5 ^ 18 := by norm_num
        exact le_trans h29 (Nat.mul_le_mul_right _ hk)
      have h1 : 5 ^ 18 * (k + 1) ^ 18 ≤ (k * 5 ^ 18) * k ^ 18 :=
        le_trans hp (Nat.mul_le_mul_right (k ^ 18) hc)
      have h2 : 5 ^ 18 * (k + 1) ^ 18 ≤ 5 ^ 18 * (k * k ^ 18) := by
        calc 5 ^ 18 * (k + 1) ^ 18 ≤ (k * 5 ^ 18) * k ^ 18 := h1
          _ = 5 ^ 18 * (k * k ^ 18) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
    have hfac : (k + 1 - 1).factorial = k * (k - 1).factorial := by
      have := Nat.mul_factorial_pred (n := k) (by omega)
      simpa using this.symm
    rw [hfac]
    exact le_trans hstep (Nat.mul_le_mul_left k ih)

private theorem m0Order_8 : m0Order 8 = 35 := by decide

/-- **Universal Strict Dominance Over Bucciotti `#65`**:
for EVERY `m ≥ 4` (`n = 3*m + 3 ≥ 15`), `bucciotti65Mod0LB m < boundCMod0 m`! -/
theorem boundCMod0_strictly_beats_bucciotti65 {m : ℕ} (hm : 4 ≤ m) :
    bucciotti65Mod0LB m < (boundCMod0 m : ℤ) := by
  by_cases hsmall : m ≤ 8
  · interval_cases m
    · rw [boundCMod0_eq_ceilDiv (by omega), m0Order_4]
      unfold bucciotti65Mod0LB ceilDiv; norm_num [Nat.factorial]
    · rw [boundCMod0_eq_ceilDiv (by omega), m0Order_5]
      unfold bucciotti65Mod0LB ceilDiv; norm_num [Nat.factorial]
    · rw [boundCMod0_eq_ceilDiv (by omega), m0Order_6]
      unfold bucciotti65Mod0LB ceilDiv; norm_num [Nat.factorial]
    · rw [boundCMod0_eq_ceilDiv (by omega), m0Order_7]
      unfold bucciotti65Mod0LB ceilDiv; norm_num [Nat.factorial]
    · rw [boundCMod0_eq_ceilDiv (by omega), m0Order_8]
      unfold bucciotti65Mod0LB ceilDiv; norm_num [Nat.factorial]
  · have hm9 : 9 ≤ m := by omega
    rw [boundCMod0_eq_ceilDiv hm]
    unfold bucciotti65Mod0LB
    dsimp only
    apply Int.add_lt_add_left
    set n : ℕ := 3 * m + 3
    set s : ℤ := 3 * (m : ℤ) + 2
    set dPoly : ℤ := s * s - 2 * s - 2
    set R : ℤ := (m0Order m : ℤ)
    set tB : ℤ := 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3
    set q : ℤ := tB * R - 1
    set top : ℤ := ((m : ℤ) + 9) * R + 4
    set F : ℤ := ((n - 2).factorial : ℤ)
    have hmZ : (9 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm9
    have hsZ : (29 : ℤ) ≤ s := by dsimp only [s]; linarith
    have hRlo : (3 : ℤ) ≤ R := by dsimp only [R]; exact_mod_cast (m0Order_bounds hm).1
    have hRhi : R ≤ s ^ 11 := by
      have hnat := (m0Order_bounds hm).2
      have hZ : (m0Order m : ℤ) ≤ ((3 * m + 2) ^ 11 : ℕ) := by exact_mod_cast hnat
      simpa [R, s] using hZ
    have htB_pos : 0 < tB := by dsimp only [tB]; nlinarith
    have htB_le : tB ≤ s * s := by dsimp only [tB, s]; nlinarith
    have hd_pos : 0 < dPoly := by dsimp only [dPoly]; nlinarith
    have hd_le : dPoly ≤ s * s := by dsimp only [dPoly]; nlinarith
    have hBB_pos : 0 < tB * dPoly - 2 * s := by
      have : 2 * s ≤ tB * dPoly - 1 := by
        have ht1 : 300 ≤ tB := by dsimp only [tB]; nlinarith
        have hd1 : 700 ≤ dPoly := by dsimp only [dPoly]; nlinarith
        nlinarith
      linarith
    have hBB_le : tB * dPoly - 2 * s ≤ s ^ 4 := by
      have h1 : tB * dPoly ≤ (s * s) * (s * s) :=
        Int.mul_le_mul htB_le hd_le hd_pos.le (by positivity)
      have h2 : (s * s) * (s * s) = s ^ 4 := by ring
      linarith
    have hBour_eq : q * dPoly - 2 * R * s = R * (tB * dPoly - 2 * s) - dPoly := by
      dsimp only [q]; ring
    have hBour_pos : 0 < q * dPoly - 2 * R * s := by
      rw [hBour_eq]
      have h1 : dPoly < tB * dPoly - 2 * s := by
        have ht2 : 2 ≤ tB := by dsimp only [tB]; nlinarith
        have hd2 : 2 * s < dPoly := by dsimp only [dPoly]; nlinarith
        nlinarith
      nlinarith
    have hBour_le : q * dPoly - 2 * R * s ≤ s ^ 15 := by
      rw [hBour_eq]
      have h1 : R * (tB * dPoly - 2 * s) ≤ s ^ 11 * s ^ 4 :=
        Int.mul_le_mul hRhi hBB_le hBB_pos.le (by positivity)
      have h2 : s ^ 11 * s ^ 4 = s ^ 15 := by ring
      linarith
    have htop_le : top ≤ s ^ 12 := by
      have h1 : (m : ℤ) + 9 ≤ s - 1 := by dsimp only [s]; linarith
      have h2 : ((m : ℤ) + 9) * R ≤ (s - 1) * s ^ 11 :=
        Int.mul_le_mul h1 hRhi (by linarith) (by linarith)
      have h3 : 4 ≤ s ^ 11 := by
        have : (1 : ℤ) ≤ s ^ 10 := one_le_pow₀ (by linarith)
        have : s ≤ s * s ^ 10 := by nlinarith
        have : s * s ^ 10 = s ^ 11 := by ring
        linarith
      dsimp only [top]
      nlinarith [show (s - 1) * s ^ 11 = s ^ 12 - s ^ 11 by ring]
    have hF18 : s ^ 18 ≤ F := by
      have hnat := pow18_le_fact_sub1 (k := 3 * m + 2) (by omega)
      have hZ : ((3 * m + 2 : ℕ) : ℤ) ^ 18 ≤ (((3 * m + 2 - 1).factorial : ℕ) : ℤ) := by
        exact_mod_cast hnat
      have heq : 3 * m + 2 - 1 = n - 2 := by dsimp only [n]; omega
      rw [heq] at hZ
      simpa [s, F] using hZ
    apply ceilDiv_lt_of_cmp _ _ _ _ hBB_pos hBour_pos
    -- Exact identity:
    -- `(2*q*(F-s) - 2*top)*BB - (2*tB*(F-(s-1)) - (8*m^2+12*m+6))*Bour`
    -- `= 4*s*(F - s) - 2*top*BB + (2*m + 12)*Bour`!
    have hid :
        (2 * q * (F - s) - 2 * top) * (tB * dPoly - 2 * s) -
        (2 * tB * (F - (s - 1)) - (8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6)) *
          (q * dPoly - 2 * R * s) =
        4 * s * (F - s) - 2 * top * (tB * dPoly - 2 * s) +
          (2 * (m : ℤ) + 12) * (q * dPoly - 2 * R * s) := by
      dsimp only [q, tB]; ring
    have h2BB_Bour : 2 * (tB * dPoly - 2 * s) * (q * dPoly - 2 * R * s) ≤ 2 * s ^ 19 := by
      have h1 := Int.mul_le_mul hBB_le hBour_le hBour_pos.le (by positivity)
      calc 2 * (tB * dPoly - 2 * s) * (q * dPoly - 2 * R * s)
          = 2 * ((tB * dPoly - 2 * s) * (q * dPoly - 2 * R * s)) := by ring
        _ ≤ 2 * (s ^ 4 * s ^ 15) := by linarith
        _ = 2 * s ^ 19 := by ring
    have h2top_BB : 2 * top * (tB * dPoly - 2 * s) ≤ 2 * s ^ 16 := by
      have h1 := Int.mul_le_mul htop_le hBB_le hBB_pos.le (by positivity)
      calc 2 * top * (tB * dPoly - 2 * s)
          = 2 * (top * (tB * dPoly - 2 * s)) := by ring
        _ ≤ 2 * (s ^ 12 * s ^ 4) := by linarith
        _ = 2 * s ^ 16 := by ring
    have hs16_le : 2 * s ^ 16 + 4 * s ^ 2 ≤ 2 * s ^ 19 := by
      have h1 : (1 : ℤ) ≤ s ^ 16 := one_le_pow₀ (by linarith)
      have h2 : (1 : ℤ) ≤ s ^ 2 := one_le_pow₀ (by linarith)
      have h3 : (1 : ℤ) ≤ s ^ 14 := one_le_pow₀ (by linarith)
      have h4 : s ^ 2 ≤ s ^ 16 := by
        have := Int.mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℤ) ≤ s ^ 2)
        linarith [show s ^ 2 * s ^ 14 = s ^ 16 by ring]
      have h5 : 4 ≤ s ^ 3 := by nlinarith
      have h6 := Int.mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℤ) ≤ s ^ 16)
      linarith [show s ^ 16 * s ^ 3 = s ^ 19 by ring]
    have h4sF : 4 * s ^ 19 - 4 * s ^ 2 ≤ 4 * s * (F - s) := by
      have h1 := Int.mul_le_mul_of_nonneg_left (by linarith : s ^ 18 - s ≤ F - s) (by linarith : (0 : ℤ) ≤ 4 * s)
      linarith [show 4 * s * (s ^ 18 - s) = 4 * s ^ 19 - 4 * s ^ 2 by ring]
    have hpos3 : 0 ≤ (2 * (m : ℤ) + 12) * (q * dPoly - 2 * R * s) :=
      Int.mul_nonneg (by linarith) hBour_pos.le
    linarith only [hid, h2BB_Bour, h2top_BB, hs16_le, h4sF, hpos3]

/-- Exact dominance hierarchy: `halfar9Mod0LB m ≤ pantone34Mod0LB m ≤ bucciotti65Mod0LB m` for ALL `m ≥ 4`! -/
theorem halfar_le_pantone_le_bucciotti65 {m : ℕ} (hm : 4 ≤ m) :
    halfar9Mod0LB m ≤ pantone34Mod0LB m ∧ pantone34Mod0LB m ≤ bucciotti65Mod0LB m := by
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  set n : ℕ := 3 * m + 3
  set s : ℤ := 3 * (m : ℤ) + 2
  set dPoly : ℤ := s * s - 2 * s - 2
  set tB : ℤ := 4 * (m : ℤ) * (m : ℤ) + 5 * (m : ℤ) - 3
  set twoTP : ℤ := 8 * (m : ℤ) * (m : ℤ) + 10 * (m : ℤ) - 5
  set F : ℤ := ((n - 2).factorial : ℤ)
  have hsZ : (14 : ℤ) ≤ s := by dsimp only [s]; linarith
  have hd_pos : 0 < dPoly := by dsimp only [dPoly]; nlinarith
  have htB_pos : 0 < tB := by dsimp only [tB]; nlinarith
  have htwoTP_pos : 0 < twoTP := by dsimp only [twoTP]; nlinarith
  have hBB_pos : 0 < tB * dPoly - 2 * s := by
    have : 81 ≤ tB := by dsimp only [tB]; nlinarith
    have : 166 ≤ dPoly := by dsimp only [dPoly]; nlinarith
    nlinarith
  have hBP_pos : 0 < twoTP * dPoly - 4 * s := by
    have : 163 ≤ twoTP := by dsimp only [twoTP]; nlinarith
    have : 166 ≤ dPoly := by dsimp only [dPoly]; nlinarith
    nlinarith
  have hF_ge : s ^ 4 ≤ F := by
    have h6 : (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7) ≤ (n - 2).factorial := by
      have f1 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
        have := Nat.mul_factorial_pred (n := n - 2) (by omega)
        rw [show n - 2 - 1 = n - 3 by omega] at this; exact this.symm
      have f2 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
        have := Nat.mul_factorial_pred (n := n - 3) (by omega)
        rw [show n - 3 - 1 = n - 4 by omega] at this; exact this.symm
      have f3 : (n - 4).factorial = (n - 4) * (n - 5).factorial := by
        have := Nat.mul_factorial_pred (n := n - 4) (by omega)
        rw [show n - 4 - 1 = n - 5 by omega] at this; exact this.symm
      have f4 : (n - 5).factorial = (n - 5) * (n - 6).factorial := by
        have := Nat.mul_factorial_pred (n := n - 5) (by omega)
        rw [show n - 5 - 1 = n - 6 by omega] at this; exact this.symm
      have f5 : (n - 6).factorial = (n - 6) * (n - 7).factorial := by
        have := Nat.mul_factorial_pred (n := n - 6) (by omega)
        rw [show n - 6 - 1 = n - 7 by omega] at this; exact this.symm
      have f6 : n - 7 ≤ (n - 7).factorial := Nat.self_le_factorial _
      rw [f1, f2, f3, f4, f5]
      calc (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7)
          ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7).factorial := Nat.mul_le_mul_left _ f6
        _ = (n - 2) * ((n - 3) * ((n - 4) * ((n - 5) * ((n - 6) * (n - 7).factorial)))) := by ring
    have h6Z : (s - 1) * (s - 2) * (s - 3) * (s - 4) * (s - 5) * (s - 6) ≤ F := by
      have hcast : (((n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7) : ℕ) : ℤ) ≤ F := by
        dsimp only [F]; exact_mod_cast h6
      have heq : (((n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7) : ℕ) : ℤ) =
          (s - 1) * (s - 2) * (s - 3) * (s - 4) * (s - 5) * (s - 6) := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
          Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n),
          Nat.cast_sub (by omega : 6 ≤ n), Nat.cast_sub (by omega : 7 ≤ n)]
        dsimp only [n, s]; push_cast; ring
      linarith
    have hp : s ^ 4 ≤ (s - 1) * (s - 2) * (s - 3) * (s - 4) * (s - 5) * (s - 6) := by
      have h1 : s * s ≤ (s - 1) * (s - 2) * (s - 6) := by nlinarith
      have h2 : s * s ≤ (s - 3) * (s - 4) * (s - 5) := by nlinarith
      have h3 := Int.mul_le_mul h1 h2 (by positivity) (by nlinarith)
      linarith [show (s * s) * (s * s) = s ^ 4 by ring,
        show ((s - 1) * (s - 2) * (s - 6)) * ((s - 3) * (s - 4) * (s - 5)) =
          (s - 1) * (s - 2) * (s - 3) * (s - 4) * (s - 5) * (s - 6) by ring]
    linarith
  constructor
  · unfold halfar9Mod0LB pantone34Mod0LB; dsimp only
    apply Int.add_le_add_left
    apply ceilDiv_le_of_cmp _ _ _ _ hd_pos hBP_pos
    -- Need `2*(F - s + 1)*(twoTP*dPoly - 4*s) ≤ (2*twoTP*(F - s + 1) - 8*(m+1)*(2*m+1))*dPoly`
    -- i.e. `8*(m+1)*(2*m+1)*dPoly ≤ 8*s*(F - s + 1)`
    have hd_le : dPoly ≤ s * s := by dsimp only [dPoly]; nlinarith
    have hm_le : ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) ≤ s * s := by dsimp only [s]; nlinarith
    have h1 : ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) * dPoly ≤ s ^ 4 := by
      have := Int.mul_le_mul hm_le hd_le hd_pos.le (by positivity)
      linarith [show (s * s) * (s * s) = s ^ 4 by ring]
    have h2 : s ^ 4 ≤ s * (F - (s - 1)) := by
      have hfs : s ^ 3 ≤ F - (s - 1) := by
        have : s ^ 3 + s ≤ s ^ 4 := by nlinarith [sq_nonneg s]
        linarith
      have := Int.mul_le_mul_of_nonneg_left hfs (by linarith : (0 : ℤ) ≤ s)
      linarith [show s * s ^ 3 = s ^ 4 by ring]
    have hid :
        (2 * twoTP * (F - (s - 1)) - 8 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1)) * dPoly -
        2 * (F - (s - 1)) * (twoTP * dPoly - 4 * s) =
        8 * s * (F - (s - 1)) - 8 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) * dPoly := by ring
    linarith
  · unfold pantone34Mod0LB bucciotti65Mod0LB; dsimp only
    apply Int.add_le_add_left
    apply ceilDiv_le_of_cmp _ _ _ _ hBP_pos hBB_pos
    -- Need `(2*twoTP*(F-(s-1)) - 8*(m+1)*(2*m+1))*(tB*dPoly - 2*s) ≤ (2*tB*(F-(s-1)) - (8*m^2+12*m+6))*(twoTP*dPoly - 4*s)`
    -- Notice `twoTP = 2*tB + 1`!
    -- Leading term in `F - (s - 1)`: `2*tB*(twoTP*dPoly - 4*s) - 2*twoTP*(tB*dPoly - 2*s) = 4*s*(twoTP - 2*tB) = 4*s`!
    have hid :
        (2 * tB * (F - (s - 1)) - (8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6)) * (twoTP * dPoly - 4 * s) -
        (2 * twoTP * (F - (s - 1)) - 8 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1)) * (tB * dPoly - 2 * s) =
        4 * s * (F - (s - 1)) - (8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6) * (twoTP * dPoly - 4 * s) +
          8 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) * (tB * dPoly - 2 * s) := by
      dsimp only [tB, twoTP]; ring
    -- Notice `8*(m+1)*(2*m+1)*(tB*dPoly - 2*s) - (8*m^2+12*m+6)*(twoTP*dPoly - 4*s)`:
    -- Since `twoTP = 2*tB + 1` and `8*(m+1)*(2*m+1) = 16*m^2 + 24*m + 8 = 2*(8*m^2+12*m+6) - 4`,
    -- this difference is `- (8*m^2+12*m+6)*dPoly - 4*(tB*dPoly - 2*s)`!
    -- So we only need `((8*m^2 + 12*m + 6) + 4*tB)*dPoly ≤ 4*s*(F - (s - 1))`!
    have hcoeff : (8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6) * (twoTP * dPoly - 4 * s) -
        8 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) * (tB * dPoly - 2 * s) =
        (8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6 + 4 * tB) * dPoly - 8 * s := by
      dsimp only [tB, twoTP]; ring
    have hc_le : 8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6 + 4 * tB ≤ 3 * s * s := by
      dsimp only [tB, s]; nlinarith
    have hd_le : dPoly ≤ s * s := by dsimp only [dPoly]; nlinarith
    have hprod : (8 * (m : ℤ) * (m : ℤ) + 12 * (m : ℤ) + 6 + 4 * tB) * dPoly ≤ 3 * s ^ 4 := by
      have := Int.mul_le_mul hc_le hd_le hd_pos.le (by positivity)
      linarith [show (3 * s * s) * (s * s) = 3 * s ^ 4 by ring]
    have h4sF : 3 * s ^ 4 ≤ 4 * s * (F - (s - 1)) := by
      have h1 : s ^ 4 - s ≤ F - (s - 1) := by linarith
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ 4 * s)
      have h3 : 3 * s ^ 4 + 4 * s ^ 2 ≤ 4 * s ^ 5 := by
        have : 3 + 1 ≤ 4 * s := by linarith
        nlinarith [sq_nonneg s, sq_nonneg (s * s)]
      linarith [show 4 * s * (s ^ 4 - s) = 4 * s ^ 5 - 4 * s ^ 2 by ring]
    linarith

end Superperm.Asymptotic.Mod0Potential
