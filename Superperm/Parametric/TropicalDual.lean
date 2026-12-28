/-!
# R9D02/TropicalDual.lean

Pure Lean 4 (zero `sorry`, zero `native_decide`) foundations for:
1. Universal **Finite Automaton Tropical Dual Potential Theorem** + decidable checker
   and interval-compression lemma for linear edge classes.
2. Exact integer CEGAR lower-bound formula `cegarLB`, ceiling division `ceilDiv`,
   6 escape-margin inequalities matching `r8_d06`, and transfer-function comparison
   helpers matching Pantone #34 / Jung #55 / Bucciotti #65.
3. Pure `(w=2, SIG3)` row-walk permutation checker (100% independent of `g, h, t0, t1`),
   with proved right-action homomorphism, binary exponentiation (`permPow`),
   run-length expansion (`expandRLE`), and `trunc2` survival soundness.
-/

namespace Superperm.Parametric

/-! ## Part 1: Finite Automaton Tropical Dual Potential Theorem -/

/-- A directed edge in a tropical ratio automaton. -/
structure Edge where
  u : Nat
  v : Nat
  cost : Int
  cov : Int
deriving Repr, DecidableEq

/-- A finite directed multigraph automaton on states `0, 1, ..., numStates - 1`. -/
structure Automaton where
  numStates : Nat
  edges : List Edge
deriving Repr

/-- Total cost along a list of edges. -/
def walkCost : List Edge → Int
  | [] => 0
  | e :: es => e.cost + walkCost es

/-- Total coverage along a list of edges. -/
def walkCov : List Edge → Int
  | [] => 0
  | e :: es => e.cov + walkCov es

/-- Inductive predicate for a valid finite walk from `u` to `w` in automaton `A`. -/
inductive ValidWalk (A : Automaton) : Nat → Nat → List Edge → Prop where
  | nil (u : Nat) : ValidWalk A u u []
  | cons {u w : Nat} (e : Edge) (es : List Edge)
      (he : e ∈ A.edges) (hu : e.u = u)
      (hw : ValidWalk A e.v w es) :
      ValidWalk A u w (e :: es)

/-- Algebraic slack of a single edge under ratio `P/Q` and dual potential `φ`. -/
def edgeSlack (P Q : Int) (φ : Nat → Int) (e : Edge) : Int :=
  Q * e.cost - P * e.cov + φ e.u - φ e.v

/-- **Universal Finite Automaton Tropical Dual Potential Theorem** (potential difference form).
If every edge satisfies `Q * e.cost - P * e.cov + φ e.u - φ e.v ≥ 0`, then every valid
finite walk from `u` to `w` satisfies `Q * walkCost es - P * walkCov es + φ u - φ w ≥ 0`. -/
theorem tropical_dual_walk_slack
    (A : Automaton) (P Q : Int) (φ : Nat → Int)
    (hEdge : ∀ e ∈ A.edges, Q * e.cost - P * e.cov + φ e.u - φ e.v ≥ 0)
    {u w : Nat} {es : List Edge} (hw : ValidWalk A u w es) :
    Q * walkCost es - P * walkCov es + φ u - φ w ≥ 0 := by
  induction hw with
  | nil u =>
    simp [walkCost, walkCov]
  | cons e es he hu hrest ih =>
    have h1 : Q * e.cost - P * e.cov + φ e.u - φ e.v ≥ 0 := hEdge e he
    subst hu
    simp only [walkCost, walkCov, Int.mul_add]
    omega

/-- **Universal Finite Automaton Tropical Dual Potential Theorem** (bounded span form).
If `∀ e ∈ A.edges, Q * e.cost - P * e.cov + φ e.u - φ e.v ≥ 0` and `lo ≤ φ u ≤ hi` for all
reachable endpoints `u, w`, then `Q * walkCost es - P * walkCov es ≥ -(hi - lo)`. -/
theorem tropical_dual_potential_theorem
    (A : Automaton) (P Q lo hi : Int) (φ : Nat → Int)
    (hEdge : ∀ e ∈ A.edges, Q * e.cost - P * e.cov + φ e.u - φ e.v ≥ 0)
    (hLo : ∀ u, u < A.numStates → lo ≤ φ u)
    (hHi : ∀ u, u < A.numStates → φ u ≤ hi)
    {u w : Nat} {es : List Edge}
    (hu : u < A.numStates) (hw_lt : w < A.numStates)
    (hw : ValidWalk A u w es) :
    Q * walkCost es - P * walkCov es ≥ -(hi - lo) := by
  have hsl := tropical_dual_walk_slack A P Q φ hEdge hw
  have h1 := hLo w hw_lt
  have h2 := hHi u hu
  omega

/-- Closed-cycle corollary: every valid directed cycle has non-negative ratio residual. -/
theorem tropical_dual_cycle_nonneg
    (A : Automaton) (P Q : Int) (φ : Nat → Int)
    (hEdge : ∀ e ∈ A.edges, Q * e.cost - P * e.cov + φ e.u - φ e.v ≥ 0)
    {u : Nat} {es : List Edge} (hc : ValidWalk A u u es) :
    Q * walkCost es - P * walkCov es ≥ 0 := by
  have hsl := tropical_dual_walk_slack A P Q φ hEdge hc
  omega

/-- Decidable Boolean checker for all dual edge inequalities in `A`. -/
def checkDualEdges (A : Automaton) (P Q : Int) (φ : List Int) : Bool :=
  A.edges.all (fun e => decide (Q * e.cost - P * e.cov + φ.getD e.u 0 - φ.getD e.v 0 ≥ 0))

/-- Soundness of `checkDualEdges`. -/
theorem checkDualEdges_sound (A : Automaton) (P Q : Int) (φ : List Int)
    (h : checkDualEdges A P Q φ = true) :
    ∀ e ∈ A.edges, Q * e.cost - P * e.cov + φ.getD e.u 0 - φ.getD e.v 0 ≥ 0 := by
  intro e he
  unfold checkDualEdges at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h e he)

/-- Decidable Boolean checker for potential range bounds `lo ≤ φ[i] ≤ hi`. -/
def checkPhiBounds (φ : List Int) (lo hi : Int) : Bool :=
  φ.all (fun x => decide (lo ≤ x ∧ x ≤ hi))

/-- Soundness of `checkPhiBounds`. -/
theorem checkPhiBounds_sound (φ : List Int) (lo hi : Int)
    (h : checkPhiBounds φ lo hi = true) :
    ∀ i, i < φ.length → lo ≤ φ.getD i 0 ∧ φ.getD i 0 ≤ hi := by
  intro i hi_lt
  unfold checkPhiBounds at h
  rw [List.all_eq_true] at h
  have hmem : φ[i] ∈ φ := List.getElem_mem hi_lt
  have hbd : lo ≤ φ[i] ∧ φ[i] ≤ hi := of_decide_eq_true (h φ[i] hmem)
  have hget : φ.getD i 0 = φ[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
  rw [hget]
  exact hbd

/-- End-to-end certified walk lower bound combining `checkDualEdges` and `checkPhiBounds`. -/
theorem certified_walk_bound
    (A : Automaton) (P Q lo hi : Int) (φ : List Int)
    (hLen : φ.length = A.numStates)
    (hEdges : checkDualEdges A P Q φ = true)
    (hBounds : checkPhiBounds φ lo hi = true)
    {u w : Nat} {es : List Edge}
    (hu : u < A.numStates) (hw_lt : w < A.numStates)
    (hw : ValidWalk A u w es) :
    Q * walkCost es - P * walkCov es ≥ -(hi - lo) := by
  apply tropical_dual_potential_theorem A P Q lo hi (fun i => φ.getD i 0)
  · exact checkDualEdges_sound A P Q φ hEdges
  · intro i hi_lt
    exact (checkPhiBounds_sound φ lo hi hBounds i (hLen.symm ▸ hi_lt)).1
  · intro i hi_lt
    exact (checkPhiBounds_sound φ lo hi hBounds i (hLen.symm ▸ hi_lt)).2
  · exact hu
  · exact hw_lt
  · exact hw

/-- Single-edge linear-interval dominance lemma: when `2 * Q - P * D ≤ 0`,
slack for `cost = 2 * ell`, `cov = ell * D - cShift` is antitone in `ell`, so checking
`ell_hi` soundly verifies every `ell` with `ell_lo ≤ ell ≤ ell_hi`. -/
theorem linear_interval_slack_ge
    (P Q D cShift phiU phiV ell ellHi : Int)
    (hSlope : 2 * Q - P * D ≤ 0)
    (hLe : ell ≤ ellHi)
    (hHiOk : Q * (2 * ellHi) - P * (ellHi * D - cShift) + phiU - phiV ≥ 0) :
    Q * (2 * ell) - P * (ell * D - cShift) + phiU - phiV ≥ 0 := by
  have hDiff : (ellHi - ell) ≥ 0 := by omega
  have hProd : (2 * Q - P * D) * (ellHi - ell) ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg hSlope hDiff
  have hEq :
      (Q * (2 * ellHi) - P * (ellHi * D - cShift) + phiU - phiV) -
      (Q * (2 * ell) - P * (ell * D - cShift) + phiU - phiV) =
      (2 * Q - P * D) * (ellHi - ell) := by
    have h1 : Q * (2 * ellHi) - Q * (2 * ell) = 2 * Q * (ellHi - ell) := by
      rw [← Int.mul_sub, ← Int.mul_sub, ← Int.mul_assoc, Int.mul_comm Q 2]
    have h2 : P * (ellHi * D) - P * (ell * D) = P * D * (ellHi - ell) := by
      rw [← Int.mul_sub, ← Int.sub_mul, Int.mul_comm (ellHi - ell) D, ← Int.mul_assoc]
    have h3 : (2 * Q - P * D) * (ellHi - ell) =
        2 * Q * (ellHi - ell) - P * D * (ellHi - ell) := Int.sub_mul _ _ _
    have h4 : P * (ellHi * D - cShift) = P * (ellHi * D) - P * cShift := Int.mul_sub _ _ _
    have h5 : P * (ell * D - cShift) = P * (ell * D) - P * cShift := Int.mul_sub _ _ _
    omega
  omega

/-- Decidable interval checker for a compressed list of `(u, v, ellHi, phiU, phiV)` edges
with `cost = 2 * ell`, `cov = ell * D - cShift`. -/
def checkLinearSlack (P Q D cShift ell phiU phiV : Int) : Bool :=
  decide (Q * (2 * ell) - P * (ell * D - cShift) + phiU - phiV ≥ 0)

theorem checkLinearSlack_interval_sound
    (P Q D cShift ell ellHi phiU phiV : Int)
    (hSlope : 2 * Q - P * D ≤ 0)
    (hLe : ell ≤ ellHi)
    (hOk : checkLinearSlack P Q D cShift ellHi phiU phiV = true) :
    Q * (2 * ell) - P * (ell * D - cShift) + phiU - phiV ≥ 0 :=
  linear_interval_slack_ge P Q D cShift phiU phiV ell ellHi hSlope hLe (of_decide_eq_true hOk)

/-! ## Part 2: Exact Integer CEGAR Formula, Ceiling Division, & Escape Margins -/

/-- Exact natural-number factorial (zero Mathlib import overhead). -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- 4chan universal lower bound `n! + (n-1)! + (n-2)! + n - 3` (matching `src/core/bounds.py`). -/
def lb4Chan (n : Nat) : Int :=
  if n ≤ 1 then 1
  else (natFact n : Int) + (natFact (n - 1) : Int) + (natFact (n - 2) : Int) + (n : Int) - 3

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`, matching Python `-((-a) // b)`. -/
def ceilDiv (a b : Int) : Int :=
  -((-a) / b)

/-- Specification of `ceilDiv`: for `b > 0`, `ceilDiv a b` is the unique integer
satisfying `a ≤ b * ceilDiv a b` and `b * (ceilDiv a b - 1) < a`. -/
theorem ceilDiv_spec (a b : Int) (hb : b > 0) :
    a ≤ b * ceilDiv a b ∧ b * (ceilDiv a b - 1) < a := by
  unfold ceilDiv
  have hb_ne : b ≠ 0 := by omega
  have hmod_nn : 0 ≤ (-a) % b := Int.emod_nonneg (-a) hb_ne
  have hmod_lt : (-a) % b < b := Int.emod_lt_of_pos (-a) hb
  have hdiv := Int.mul_ediv_add_emod (-a) b
  -- hdiv : b * ((-a) / b) + (-a) % b = -a
  constructor
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega

/-- Monotonicity / integer-rounding lemma: if `b > 0`, `k : Int`, and `a ≤ b * k`,
then `ceilDiv a b ≤ k`. -/
theorem ceilDiv_le_of_le_mul (a b k : Int) (hb : b > 0) (h : a ≤ b * k) :
    ceilDiv a b ≤ k := by
  have hlt := (ceilDiv_spec a b hb).2
  if hle : ceilDiv a b ≤ k then
    exact hle
  else
    have hge : k ≤ ceilDiv a b - 1 := by omega
    have hmul : b * k ≤ b * (ceilDiv a b - 1) := Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

/-- Exact integer CEGAR lower-bound formula matching `r8_d06` & `r8_d07`:
`lb4Chan(n) + ⌈(P * s * ((n-2)! - (n-1)) - span) / (s * Q)⌉`, where `s = n - 1`. -/
def cegarLB (n : Nat) (P Q span : Int) : Int :=
  let s : Int := (n : Int) - 1
  let rem2 : Int := (natFact (n - 2) : Int) - ((n : Int) - 1)
  lb4Chan n + ceilDiv (P * s * rem2 - span) (s * Q)

/-- Exact soundness theorem connecting any dual-bounded walk decomposition to `cegarLB`. -/
theorem cegarLB_sound (n : Nat) (P Q span extra L : Int)
    (hn : n ≥ 2) (hQ : Q > 0)
    (hL : L ≥ lb4Chan n + extra)
    (hDual : (n - 1 : Int) * (Q * extra - P * ((natFact (n - 2) : Int) - ((n : Int) - 1))) ≥ -span) :
    L ≥ cegarLB n P Q span := by
  dsimp only [cegarLB]
  have hs : ((n : Int) - 1) > 0 := by omega
  have hden : ((n : Int) - 1) * Q > 0 := Int.mul_pos hs hQ
  have hRewrite :
      P * ((n : Int) - 1) * ((natFact (n - 2) : Int) - ((n : Int) - 1)) - span ≤
      ((n : Int) - 1) * Q * extra := by
    have h1 : ((n : Int) - 1) * (Q * extra - P * ((natFact (n - 2) : Int) - ((n : Int) - 1))) =
        ((n : Int) - 1) * Q * extra -
        P * ((n : Int) - 1) * ((natFact (n - 2) : Int) - ((n : Int) - 1)) := by
      rw [Int.mul_sub, ← Int.mul_assoc ((n : Int) - 1) Q extra,
          ← Int.mul_assoc ((n : Int) - 1) P _, Int.mul_comm ((n : Int) - 1) P]
    omega
  have hceil :
      ceilDiv (P * ((n : Int) - 1) * ((natFact (n - 2) : Int) - ((n : Int) - 1)) - span)
        (((n : Int) - 1) * Q) ≤ extra :=
    ceilDiv_le_of_le_mul _ _ extra hden hRewrite
  omega

/-- Exact integer check of all 6 conservative escape-margin inequalities from `r8_d06`
(`verify_escape_margins`, multiplied through by `Q > 0`). -/
def checkEscapeMargins (n : Nat) (P Q span : Int) : Bool :=
  let s : Int := (n : Int) - 1
  let dPoly : Int := s * s - 2 * s - 2
  let thresh : Int := max (P * s) span
  let m1 := Q * 1 - P * (s - 1) - thresh
  let m2 := Q * 3 - P * (dPoly + s - 1) - thresh
  let m3 := Q * (s - 2) - P * (dPoly + s + 2) - thresh
  let m4 := Q * (s + 1) - P * (dPoly + s + 1) - 2 * P * s - max 0 (span - P * s)
  let m5 := Q * (s + 1) - P * (2 * dPoly + s + 3) - thresh
  let m6 := Q * 1 - P * (s - 1) - thresh
  decide (m1 ≥ 0 ∧ m2 ≥ 0 ∧ m3 ≥ 0 ∧ m4 ≥ 0 ∧ m5 ≥ 0 ∧ m6 ≥ 0)

/-- Exact statement of the 6 escape-margin conditions (multiplied by `Q > 0`). -/
def EscapeMarginsHold (n : Nat) (P Q span : Int) : Prop :=
  let s : Int := (n : Int) - 1
  let dPoly : Int := s * s - 2 * s - 2
  let thresh : Int := max (P * s) span
  Q * 1 - P * (s - 1) - thresh ≥ 0 ∧
  Q * 3 - P * (dPoly + s - 1) - thresh ≥ 0 ∧
  Q * (s - 2) - P * (dPoly + s + 2) - thresh ≥ 0 ∧
  Q * (s + 1) - P * (dPoly + s + 1) - 2 * P * s - max 0 (span - P * s) ≥ 0 ∧
  Q * (s + 1) - P * (2 * dPoly + s + 3) - thresh ≥ 0 ∧
  Q * 1 - P * (s - 1) - thresh ≥ 0

theorem checkEscapeMargins_sound (n : Nat) (P Q span : Int)
    (h : checkEscapeMargins n P Q span = true) :
    EscapeMarginsHold n P Q span := by
  unfold checkEscapeMargins at h
  unfold EscapeMarginsHold
  exact of_decide_eq_true h

/-- Exact integer `s`-scaled `cegarLB` bridge matching `r8_d06` (`phi_span / s`):
when a walk gives `Q * (s * extra) - P * (s * rem2) ≥ -span`, and all 6 escape margins hold,
we get `L ≥ cegarLB n P Q span` together with `EscapeMarginsHold n P Q span`. -/
theorem cegarLB_escape_bundle
    (A : Automaton) (n : Nat) (P Q lo hi span L : Int) (φ : List Int)
    (hn : n ≥ 2) (hQ : Q > 0) (hSpan : hi - lo ≤ span)
    (hLen : φ.length = A.numStates)
    (hEdges : checkDualEdges A P Q φ = true)
    (hBounds : checkPhiBounds φ lo hi = true)
    (hEsc : checkEscapeMargins n P Q span = true)
    (hWalkScaled : ∃ (u w : Nat) (es : List Edge),
      u < A.numStates ∧ w < A.numStates ∧ ValidWalk A u w es ∧
      walkCost es = ((n : Int) - 1) * (L - lb4Chan n) ∧
      walkCov es = ((n : Int) - 1) * ((natFact (n - 2) : Int) - ((n : Int) - 1))) :
    L ≥ cegarLB n P Q span ∧ EscapeMarginsHold n P Q span := by
  refine ⟨?_, checkEscapeMargins_sound n P Q span hEsc⟩
  rcases hWalkScaled with ⟨u, w, es, hu, hw_lt, hwalk, hcost, hcov⟩
  have hbound := certified_walk_bound A P Q lo hi φ hLen hEdges hBounds hu hw_lt hwalk
  rw [hcost, hcov] at hbound
  have hscaled :
      ((n : Int) - 1) * (Q * (L - lb4Chan n) - P * ((natFact (n - 2) : Int) - ((n : Int) - 1))) ≥
      -span := by
    have heq :
        ((n : Int) - 1) * (Q * (L - lb4Chan n) - P * ((natFact (n - 2) : Int) - ((n : Int) - 1))) =
        Q * (((n : Int) - 1) * (L - lb4Chan n)) -
        P * (((n : Int) - 1) * ((natFact (n - 2) : Int) - ((n : Int) - 1))) := by
      have ha : ((n : Int) - 1) * (Q * (L - lb4Chan n)) = Q * (((n : Int) - 1) * (L - lb4Chan n)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((n : Int) - 1) Q, Int.mul_assoc]
      have hb : ((n : Int) - 1) * (P * ((natFact (n - 2) : Int) - ((n : Int) - 1))) =
          P * (((n : Int) - 1) * ((natFact (n - 2) : Int) - ((n : Int) - 1))) := by
        rw [← Int.mul_assoc, Int.mul_comm ((n : Int) - 1) P, Int.mul_assoc]
      rw [Int.mul_sub, ha, hb]
    omega
  exact cegarLB_sound n P Q span (L - lb4Chan n) L hn hQ (by omega) hscaled

/-- Exact transfer-function lower bound `F_n(pNum/pDen, tNum/tDen)` matching
`src/schemes/r8_d06_general_s_escape_and_deep_cegar/references.py:transfer_fn_exact`. -/
def transferFnLB (n : Nat) (pNum pDen tNum tDen : Int) : Int :=
  let rem : Int := 2 * (natFact (n - 2) : Int) - 2 * ((n : Int) - 2)
  let dPoly : Int := (n : Int) * (n : Int) - 4 * (n : Int) + 1
  let num : Int := rem * pDen * tNum - 4 * pNum * tDen
  let den : Int := pDen * (dPoly * tNum - 2 * ((n : Int) - 1) * tDen)
  lb4Chan n + ceilDiv num den

/-- Exact Bucciotti (#65) transfer-function lower bound matching
`references.py:transfer_fn_bucciotti_exact`. -/
def bucciottiTransferLB (n : Nat) (pNum pDen tNum tDen : Int) : Int :=
  let s : Int := (n : Int) - 1
  let sFac : Int := (natFact (n - 1) : Int)
  let dPoly : Int := s * s - 2 * s - 2
  let num : Int := pDen * tNum * ((s - 2) * sFac - 2 * (s - 1)) - pDen * tDen * (2 * sFac) - 4 * pNum * tDen
  let den : Int := pDen * (dPoly * tNum - 2 * s * tDen)
  (n : Int) + ((n : Int) + 1) * sFac - 3 + ceilDiv num den

/-! ## Part 3: Pure `(w=2, SIG3)` Row-Walk Collision Checker (Independent of `g, h, t0, t1`) -/

/-- Exact `w = 2` shift: `p[1:-1] + [p[0], p[-1]]`. Matches `deep_cegar.py:_apply_w2`. -/
def applyW2 : List Nat → List Nat
  | [] => []
  | a :: rest =>
    match rest.reverse with
    | [] => [a]
    | last :: midRev => midRev.reverse ++ [a, last]

/-- Exact `SIG3` cell-exit operation: `p[2:-1] + [p[1], p[0], p[-1]]`.
Matches `deep_cegar.py:_w3_exit_sig3`. -/
def sig3Exit : List Nat → List Nat
  | a :: b :: rest =>
    match rest.reverse with
    | [] => a :: b :: rest
    | last :: midRev => midRev.reverse ++ [b, a, last]
  | p => p

/-- Iterate `applyW2` exactly `k` times. -/
def walkRow : Nat → List Nat → List Nat
  | 0, p => p
  | k + 1, p => walkRow k (applyW2 p)

/-- Walk `numRows` rows of a cell starting from entry permutation `p`.
Row `0` applies `s - 3` shifts (`s - 2` slots); row `j ≥ 1` applies `s - 1` shifts (`s` slots). -/
def walkCellRowsAux (s : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, p => p
  | j, r + 1, p =>
    let limK := if j == 0 then s - 2 else s
    let afterRow := walkRow (limK - 1) p
    walkCellRowsAux s (j + 1) r (sig3Exit afterRow)

/-- Run `j` complete rows starting from row `0` of a cell (landing at the start of row `j`). -/
def walkCellRows (s : Nat) (p : List Nat) (j : Nat) : List Nat :=
  walkCellRowsAux s 0 j p

/-- Walk one full cell of type `c` (`0` => `s - 2` rows; `1` => `s - 3` rows). -/
def walkCell (s : Nat) (p : List Nat) (c : Nat) : List Nat :=
  walkCellRows s p (if c == 0 then s - 2 else s - 3)

/-- Walk a full pattern of cell types (`0` or `1`). -/
def walkPat (s : Nat) (p : List Nat) : List Nat → List Nat
  | [] => p
  | c :: cs => walkPat s (walkCell s p c) cs

/-- Expand a chain-length word `[ℓ₁, ℓ₂, ...]` to cell pattern `0^{ℓ₁-1} 1 0^{ℓ₂-1} 1 ...`. -/
def expandChains (lens : List Nat) : List Nat :=
  lens.flatMap (fun ell => List.replicate (ell - 1) 0 ++ [1])

/-- Expand a run-length-encoded word `[(k₁, w₁), (k₂, w₂), ...]` to a flat word. -/
def expandRLE (rle : List (Nat × List Nat)) : List Nat :=
  rle.flatMap (fun (k, w) => (List.replicate k w).flatten)

/-- Exact pure `(w=2, SIG3)` permutation at slot `(ci, j, k)` of pattern `pat`. -/
def slotPerm (s : Nat) (pat : List Nat) (ci j k : Nat) : List Nat :=
  walkRow k (walkCellRows s (walkPat s (List.range (s + 1)) (pat.take ci)) j)

/-- Helper: index of the minimum element in a list of naturals (matching `p.index(min(p))`). -/
def findMinAux : List Nat → Nat → Nat → Nat → Nat
  | [], _, bestIdx, _ => bestIdx
  | x :: xs, idx, bestIdx, bestVal =>
    if x < bestVal then findMinAux xs (idx + 1) idx x
    else findMinAux xs (idx + 1) bestIdx bestVal

def minIdx : List Nat → Nat
  | [] => 0
  | x :: xs => findMinAux xs 1 0 x

/-- Canonical 1-cycle representative: rotate `p` to start at its minimum element.
Matches `deep_cegar.py:_c1`. -/
def canonC1 (p : List Nat) : List Nat :=
  let i := minIdx p
  p.drop i ++ p.take i

/-- Validity of a slot `(ci, j, k)` in pattern `pat` with optional 2-cell truncation
on the final cell (when it is a `1`-cell). Matches `deep_cegar.py:verify_word_pure_walk`. -/
def isValidSlot (s : Nat) (pat : List Nat) (trunc2 : Bool) (sl : Nat × Nat × Nat) : Bool :=
  let ci := sl.1
  let j := sl.2.1
  let k := sl.2.2
  if ci < pat.length then
    let c := pat.getD ci 0
    let totalRows :=
      if c == 0 then s - 2
      else if trunc2 && ci + 1 == pat.length then s - 4
      else s - 3
    let limK := if j == 0 then s - 2 else s
    decide (j < totalRows ∧ k < limK)
  else
    false

/-- Direct pure-walk collision predicate (100% independent of `g, h, t0, t1`). -/
def PureWalkCollision (s : Nat) (word : List Nat) (trunc2 : Bool)
    (slot1 slot2 : Nat × Nat × Nat) : Prop :=
  let pat := expandChains word
  slot1 ≠ slot2 ∧
  isValidSlot s pat trunc2 slot1 = true ∧
  isValidSlot s pat trunc2 slot2 = true ∧
  canonC1 (slotPerm s pat slot1.1 slot1.2.1 slot1.2.2) =
  canonC1 (slotPerm s pat slot2.1 slot2.2.1 slot2.2.2)

/-! ### Right-Action Homomorphism & Fast Binary-Exponentiation Verification -/

/-- Right-action composition matching `nu_of_g`: `(permComp a b)[i] = a[b[i]]`. -/
def permComp (a b : List Nat) : List Nat :=
  b.map (fun i => a.getD i 0)

/-- Fast fuel-based binary exponentiation of permutations (`O(fuel)` structural recursion,
instant kernel reduction with ZERO `WellFounded.fix`!). For `fuel = 32`, handles all `e < 2^32`. -/
def permPowFuel (n : Nat) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => List.range n
  | fuel + 1, base, e =>
    if e == 0 then List.range n
    else
      let half := permPowFuel n fuel (permComp base base) (e / 2)
      if e % 2 == 1 then permComp half base else half

/-- Fast binary exponentiation of permutations (`O(log e)` compositions, fuel = 32). -/
def permPow (n : Nat) (base : List Nat) (e : Nat) : List Nat :=
  permPowFuel n 32 base e

/-- Linear-time specification power, used for proving `permPow` equivalence cleanly. -/
def permPowLin (n : Nat) (base : List Nat) : Nat → List Nat
  | 0 => List.range n
  | e + 1 => permComp (permPowLin n base e) base

theorem applyW2_map (f : Nat → Nat) (p : List Nat) :
    applyW2 (p.map f) = (applyW2 p).map f := by
  cases p with
  | nil => rfl
  | cons a rest =>
    simp only [applyW2, List.map_cons]
    rw [← List.map_reverse]
    cases hrev : rest.reverse with
    | nil => rfl
    | cons last midRev =>
      simp [List.map_reverse, List.map_append]

theorem sig3Exit_map (f : Nat → Nat) (p : List Nat) :
    sig3Exit (p.map f) = (sig3Exit p).map f := by
  cases p with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b rest =>
      simp only [sig3Exit, List.map_cons]
      rw [← List.map_reverse]
      cases hrev : rest.reverse with
      | nil => rfl
      | cons last midRev =>
        simp [List.map_reverse, List.map_append]

theorem walkRow_map (f : Nat → Nat) (k : Nat) (p : List Nat) :
    walkRow k (p.map f) = (walkRow k p).map f := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [walkRow, applyW2_map, ih]

theorem walkCellRowsAux_map (f : Nat → Nat) (s j r : Nat) (p : List Nat) :
    walkCellRowsAux s j r (p.map f) = (walkCellRowsAux s j r p).map f := by
  induction r generalizing j p with
  | zero => rfl
  | succ r ih =>
    simp only [walkCellRowsAux, walkRow_map, sig3Exit_map, ih]

theorem walkCellRows_map (f : Nat → Nat) (s : Nat) (p : List Nat) (j : Nat) :
    walkCellRows s (p.map f) j = (walkCellRows s p j).map f :=
  walkCellRowsAux_map f s 0 j p

theorem walkCell_map (f : Nat → Nat) (s : Nat) (p : List Nat) (c : Nat) :
    walkCell s (p.map f) c = (walkCell s p c).map f :=
  walkCellRows_map f s p _

theorem walkPat_map (f : Nat → Nat) (s : Nat) (p : List Nat) (pat : List Nat) :
    walkPat s (p.map f) pat = (walkPat s p pat).map f := by
  induction pat generalizing p with
  | nil => rfl
  | cons c cs ih =>
    simp only [walkPat, walkCell_map, ih]

/-- Mapping `fun i => p.getD i 0` over `List.range p.length` recovers `p`. -/
theorem range_map_getD (p : List Nat) :
    (List.range p.length).map (fun i => p.getD i 0) = p := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : i < p.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem permComp_eq_map (a b : List Nat) :
    permComp a b = b.map (fun i => a.getD i 0) := rfl

theorem permComp_length (a b : List Nat) : (permComp a b).length = b.length := by
  simp [permComp]

theorem permComp_id_left {n : Nat} {a : List Nat} (ha : a.length = n) :
    permComp a (List.range n) = a := by
  rw [← ha]; exact range_map_getD a

theorem permComp_id_right {n : Nat} {b : List Nat} (hb : ∀ x ∈ b, x < n) :
    permComp (List.range n) b = b := by
  unfold permComp
  have h : ∀ x ∈ b, (List.range n).getD x 0 = x := by
    intro x hx
    have hlt : x < (List.range n).length := by simpa using hb x hx
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  calc b.map (fun i => (List.range n).getD i 0)
      = b.map (fun i => i) := List.map_congr_left h
    _ = b := List.map_id b

theorem permComp_assoc {a b c : List Nat}
    (hc : ∀ x ∈ c, x < b.length) :
    permComp (permComp a b) c = permComp a (permComp b c) := by
  unfold permComp
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  have hlt : x < b.length := hc x hx
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-- Bounds preservation for `applyW2`. -/
theorem applyW2_mem_lt {n : Nat} {p : List Nat} (hp : ∀ x ∈ p, x < n) :
    ∀ x ∈ applyW2 p, x < n := by
  cases p with
  | nil => simp [applyW2]
  | cons a rest =>
    simp only [applyW2]
    cases hrev : rest.reverse with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      exact hx ▸ hp a (by simp)
    | cons last midRev =>
      intro x hx
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hm | hxa | hxl
      · have : x ∈ rest.reverse := by rw [hrev]; simp [hm]
        rw [List.mem_reverse] at this
        exact hp x (List.mem_cons_of_mem a this)
      · exact hxa ▸ hp a (by simp)
      · have : last ∈ rest.reverse := by rw [hrev]; simp
        rw [List.mem_reverse] at this
        exact hxl ▸ hp last (List.mem_cons_of_mem a this)

theorem applyW2_length (p : List Nat) : (applyW2 p).length = p.length := by
  cases p with
  | nil => rfl
  | cons a rest =>
    simp only [applyW2]
    cases hrev : rest.reverse with
    | nil =>
      have : rest = [] := by
        simpa [List.reverse_eq_nil_iff] using hrev
      subst this; rfl
    | cons last midRev =>
      have hlen : rest.length = midRev.length + 1 := by
        have := congrArg List.length hrev
        simp at this
        exact this
      simp [hlen]

theorem sig3Exit_mem_lt {n : Nat} {p : List Nat} (hp : ∀ x ∈ p, x < n) :
    ∀ x ∈ sig3Exit p, x < n := by
  cases p with
  | nil => simp [sig3Exit]
  | cons a t =>
    cases t with
    | nil => exact hp
    | cons b rest =>
      simp only [sig3Exit]
      cases hrev : rest.reverse with
      | nil => exact hp
      | cons last midRev =>
        intro x hx
        simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hm | hxb | hxa | hxl
        · have : x ∈ rest.reverse := by rw [hrev]; simp [hm]
          rw [List.mem_reverse] at this
          exact hp x (List.mem_cons_of_mem a (List.mem_cons_of_mem b this))
        · exact hxb ▸ hp b (by simp)
        · exact hxa ▸ hp a (by simp)
        · have : last ∈ rest.reverse := by rw [hrev]; simp
          rw [List.mem_reverse] at this
          exact hxl ▸ hp last (List.mem_cons_of_mem a (List.mem_cons_of_mem b this))

theorem sig3Exit_length (p : List Nat) : (sig3Exit p).length = p.length := by
  cases p with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b rest =>
      simp only [sig3Exit]
      cases hrev : rest.reverse with
      | nil => rfl
      | cons last midRev =>
        have hlen : rest.length = midRev.length + 1 := by
          have := congrArg List.length hrev
          simp at this
          exact this
        simp [hlen]

theorem walkRow_length (k : Nat) (p : List Nat) : (walkRow k p).length = p.length := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [walkRow, ih, applyW2_length]

theorem walkRow_mem_lt {n : Nat} (k : Nat) {p : List Nat} (hp : ∀ x ∈ p, x < n) :
    ∀ x ∈ walkRow k p, x < n := by
  induction k generalizing p with
  | zero => exact hp
  | succ k ih => exact ih (applyW2_mem_lt hp)

theorem walkCellRowsAux_length (s j r : Nat) (p : List Nat) :
    (walkCellRowsAux s j r p).length = p.length := by
  induction r generalizing j p with
  | zero => rfl
  | succ r ih => simp only [walkCellRowsAux, ih, sig3Exit_length, walkRow_length]

theorem walkCellRowsAux_mem_lt {n : Nat} (s j r : Nat) {p : List Nat} (hp : ∀ x ∈ p, x < n) :
    ∀ x ∈ walkCellRowsAux s j r p, x < n := by
  induction r generalizing j p with
  | zero => exact hp
  | succ r ih => exact ih _ (sig3Exit_mem_lt (walkRow_mem_lt _ hp))

theorem walkPat_length (s : Nat) (p : List Nat) (pat : List Nat) :
    (walkPat s p pat).length = p.length := by
  induction pat generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [walkPat, walkCell, walkCellRows, ih, walkCellRowsAux_length]

theorem walkPat_mem_lt {n : Nat} (s : Nat) {p : List Nat} (pat : List Nat)
    (hp : ∀ x ∈ p, x < n) :
    ∀ x ∈ walkPat s p pat, x < n := by
  induction pat generalizing p with
  | nil => exact hp
  | cons c cs ih => exact ih (walkCellRowsAux_mem_lt s 0 _ hp)

theorem walkPat_append (s : Nat) (p : List Nat) (p1 p2 : List Nat) :
    walkPat s p (p1 ++ p2) = walkPat s (walkPat s p p1) p2 := by
  induction p1 generalizing p with
  | nil => rfl
  | cons c cs ih => exact ih _

/-- Core pure-walk right-action homomorphism theorem: for any `p` of length `s + 1`. -/
theorem walkPat_eq_permComp (s : Nat) (p : List Nat) (pat : List Nat) (hp : p.length = s + 1) :
    walkPat s p pat = permComp p (walkPat s (List.range (s + 1)) pat) := by
  have h := walkPat_map (fun i => p.getD i 0) s (List.range (s + 1)) pat
  have hrange : (List.range (s + 1)).map (fun i => p.getD i 0) = p := by
    rw [← hp]; exact range_map_getD p
  rw [hrange] at h
  exact h

/-- Helper: `slotPerm` decomposes cleanly as `permComp (walkPatPrefix) (rowSlotOffset)`. -/
theorem slotPerm_eq_permComp (s : Nat) (pat : List Nat) (ci j k : Nat) :
    slotPerm s pat ci j k =
    permComp (walkPat s (List.range (s + 1)) (pat.take ci))
      (walkRow k (walkCellRows s (List.range (s + 1)) j)) := by
  unfold slotPerm
  let nu := walkPat s (List.range (s + 1)) (pat.take ci)
  have hlen : nu.length = s + 1 := by
    change (walkPat s (List.range (s + 1)) (pat.take ci)).length = s + 1
    rw [walkPat_length, List.length_range]
  have hrange : (List.range (s + 1)).map (fun i => nu.getD i 0) = nu := by
    rw [← hlen]; exact range_map_getD nu
  have h1 := walkCellRows_map (fun i => nu.getD i 0) s (List.range (s + 1)) j
  have h2 := walkRow_map (fun i => nu.getD i 0) k (walkCellRows s (List.range (s + 1)) j)
  rw [hrange] at h1
  change walkRow k (walkCellRows s nu j) = _
  rw [h1, h2]
  rfl

/-- Pure-walk `0`-cell generator `g(s)` derived strictly from `applyW2` and `sig3Exit`. -/
def pureCell0 (s : Nat) : List Nat := walkCell s (List.range (s + 1)) 0

/-- Pure-walk `1`-cell generator `gh(s)` derived strictly from `applyW2` and `sig3Exit`. -/
def pureCell1 (s : Nat) : List Nat := walkCell s (List.range (s + 1)) 1

/-- Pure-walk permutation of a cell pattern `pat`. -/
def purePatPerm (s : Nat) (pat : List Nat) : List Nat :=
  walkPat s (List.range (s + 1)) pat

theorem purePatPerm_append (s : Nat) (p1 p2 : List Nat) :
    purePatPerm s (p1 ++ p2) = permComp (purePatPerm s p1) (purePatPerm s p2) := by
  unfold purePatPerm
  rw [walkPat_append]
  apply walkPat_eq_permComp
  rw [walkPat_length, List.length_range]

theorem purePatPerm_replicate_zero (s k : Nat) :
    purePatPerm s (List.replicate k 0) = permPowLin (s + 1) (pureCell0 s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrep : List.replicate (k + 1) 0 = List.replicate k 0 ++ [0] := by
      simp [List.replicate_succ']
    rw [hrep, purePatPerm_append, ih]
    rfl

theorem permPowLin_length {n : Nat} {base : List Nat} (hb_len : base.length = n) (e : Nat) :
    (permPowLin n base e).length = n := by
  induction e with
  | zero => simp [permPowLin]
  | succ e _ => simp [permPowLin, permComp_length, hb_len]

theorem permPowLin_add {n : Nat} {base : List Nat} (hb_len : base.length = n)
    (hb_lt : ∀ x ∈ base, x < n) (a b : Nat) :
    permPowLin n base (a + b) = permComp (permPowLin n base a) (permPowLin n base b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, permPowLin]
    exact (permComp_id_left (permPowLin_length hb_len a)).symm
  | succ b ih =>
    rw [Nat.add_succ, permPowLin, ih, permPowLin]
    exact permComp_assoc (by intro x hx; rw [permPowLin_length hb_len b]; exact hb_lt x hx)

theorem permPowLin_mul {n : Nat} {base : List Nat} (hb_len : base.length = n)
    (hb_lt : ∀ x ∈ base, x < n) (a b : Nat) :
    permPowLin n (permPowLin n base a) b = permPowLin n base (a * b) := by
  induction b with
  | zero => simp [permPowLin]
  | succ b ih =>
    rw [permPowLin, ih, Nat.mul_succ, permPowLin_add hb_len hb_lt]

theorem permPowFuel_eq_permPowLin {n : Nat} : ∀ (fuel : Nat) {base : List Nat},
    base.length = n → (∀ x ∈ base, x < n) → ∀ (e : Nat), e < 2 ^ fuel →
    permPowFuel n fuel base e = permPowLin n base e
  | 0, base, _, _, e, he => by
    have : e = 0 := by omega
    subst this; rfl
  | fuel + 1, base, hb_len, hb_lt, e, he => by
    unfold permPowFuel
    by_cases h0 : e = 0
    · subst h0; rfl
    · have hbeq : (e == 0) = false := by simpa using h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq_len : (permComp base base).length = n := by rw [permComp_length, hb_len]
      have hsq_lt : ∀ x ∈ permComp base base, x < n := by
        intro x hx
        simp only [permComp, List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        have hlt : i < base.length := by rw [hb_len]; exact hb_lt i hi
        have hget : base.getD i 0 = base[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        rw [hget]
        exact hb_lt base[i] (List.getElem_mem hlt)
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hsq_eq : permComp base base = permPowLin n base 2 := by
        simp [permPowLin, permComp_id_right hb_lt]
      have hrec := permPowFuel_eq_permPowLin fuel hsq_len hsq_lt (e / 2) hdiv_lt
      rw [hsq_eq, permPowLin_mul hb_len hb_lt] at hrec
      rw [hsq_eq, hrec]
      split
      · rename_i hodd
        have hmod : e % 2 = 1 := by simpa using hodd
        have hmeq : 2 * (e / 2) + 1 = e := by omega
        exact congrArg (permPowLin n base) hmeq
      · rename_i heven
        have hmod : e % 2 = 0 := by
          have := Nat.mod_two_eq_zero_or_one e
          have hne : ¬(e % 2 = 1) := by intro h; simp [h] at heven
          omega
        have hmeq : 2 * (e / 2) = e := by omega
        exact congrArg (permPowLin n base) hmeq

theorem permPow_eq_permPowLin {n : Nat} {base : List Nat}
    (hb_len : base.length = n) (hb_lt : ∀ x ∈ base, x < n) (e : Nat)
    (he : e < 2 ^ 32 := by omega) :
    permPow n base e = permPowLin n base e :=
  permPowFuel_eq_permPowLin 32 hb_len hb_lt e he

theorem permPowFuel_mem_lt {n : Nat} : ∀ (fuel : Nat) {base : List Nat},
    base.length = n → (∀ x ∈ base, x < n) → ∀ (e : Nat), ∀ x ∈ permPowFuel n fuel base e, x < n
  | 0, _, _, _, _, x, hx => by simpa [permPowFuel] using hx
  | fuel + 1, base, hb_len, hb_lt, e, x, hx => by
    unfold permPowFuel at hx
    split at hx
    · simpa using hx
    · have hsq_len : (permComp base base).length = n := by rw [permComp_length, hb_len]
      have hsq_lt : ∀ y ∈ permComp base base, y < n := by
        intro y hy
        simp only [permComp, List.mem_map] at hy
        rcases hy with ⟨i, hi, rfl⟩
        have hlt : i < base.length := by rw [hb_len]; exact hb_lt i hi
        have hget : base.getD i 0 = base[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        rw [hget]
        exact hb_lt base[i] (List.getElem_mem hlt)
      have hhalf_lt := permPowFuel_mem_lt fuel hsq_len hsq_lt (e / 2)
      split at hx
      · simp only [permComp, List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        have hhalf_len : (permPowFuel n fuel (permComp base base) (e / 2)).length = n := by
          have : ∀ (f : Nat) (b : List Nat), b.length = n → ∀ k, (permPowFuel n f b k).length = n := by
            intro f; induction f with
            | zero => intros; simp [permPowFuel]
            | succ f ihf =>
              intro b hb k; unfold permPowFuel; split
              · simp
              · split
                · simp [permComp_length, hb]
                · exact ihf _ (by rw [permComp_length, hb]) _
          exact this fuel _ hsq_len _
        have hlt : i < (permPowFuel n fuel (permComp base base) (e / 2)).length := by
          rw [hhalf_len]; exact hb_lt i hi
        have hget : (permPowFuel n fuel (permComp base base) (e / 2)).getD i 0 =
            (permPowFuel n fuel (permComp base base) (e / 2))[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        change (permPowFuel n fuel (permComp base base) (e / 2)).getD i 0 < n
        rw [hget]
        exact hhalf_lt _ (List.getElem_mem hlt)
      · exact hhalf_lt x hx

theorem permPow_length {n : Nat} {base : List Nat} (hb_len : base.length = n) (e : Nat) :
    (permPow n base e).length = n := by
  have : ∀ (f : Nat) (b : List Nat), b.length = n → ∀ k, (permPowFuel n f b k).length = n := by
    intro f; induction f with
    | zero => intros; simp [permPowFuel]
    | succ f ihf =>
      intro b hb k; unfold permPowFuel; split
      · simp
      · split
        · simp [permComp_length, hb]
        · exact ihf _ (by rw [permComp_length, hb]) _
  exact this 32 base hb_len e

/-- Pure-walk permutation of a single chain of length `ell ≥ 1`, using supplied `g0, gh`. -/
def chainPermFast (s : Nat) (g0 gh : List Nat) (ell : Nat) : List Nat :=
  permComp (permPow (s + 1) g0 (ell - 1)) gh

theorem purePatPerm_chain_eq_fast (s : Nat) (g0 gh : List Nat) (ell : Nat)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh) (hell : ell < 2 ^ 32 := by omega) :
    purePatPerm s (List.replicate (ell - 1) 0 ++ [1]) = chainPermFast s g0 gh ell := by
  have hlen0 : g0.length = s + 1 := by
    rw [← hg0, pureCell0, walkCell, walkCellRows, walkCellRowsAux_length, List.length_range]
  have hlt0 : ∀ x ∈ g0, x < s + 1 := by
    rw [← hg0, pureCell0, walkCell, walkCellRows]
    exact walkCellRowsAux_mem_lt s 0 _ (fun x hx => by simpa using hx)
  rw [purePatPerm_append, purePatPerm_replicate_zero, hg0,
      ← permPow_eq_permPowLin hlen0 hlt0 (ell - 1) (by omega)]
  unfold chainPermFast
  congr 1

/-- Compute `purePatPerm` of a chain-length word directly using fast `chainPermFast`. -/
def wordPermFast (s : Nat) (g0 gh : List Nat) : List Nat → List Nat
  | [] => List.range (s + 1)
  | ell :: rest =>
    permComp (chainPermFast s g0 gh ell) (wordPermFast s g0 gh rest)

theorem purePatPerm_expandChains_eq_fast (s : Nat) (g0 gh : List Nat) (w : List Nat)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh) (hw_lt : ∀ x ∈ w, x < 2 ^ 32) :
    purePatPerm s (expandChains w) = wordPermFast s g0 gh w := by
  induction w with
  | nil => rfl
  | cons ell rest ih =>
    change purePatPerm s ((List.replicate (ell - 1) 0 ++ [1]) ++ expandChains rest) =
      permComp (chainPermFast s g0 gh ell) (wordPermFast s g0 gh rest)
    rw [purePatPerm_append, purePatPerm_chain_eq_fast s g0 gh ell hg0 hgh (hw_lt ell (by simp)),
        ih (fun x hx => hw_lt x (List.mem_cons_of_mem _ hx))]

/-- Compute `purePatPerm` of a run-length-encoded word `[(k, chunk), ...]` in `O(sum log k)`
permutation compositions. -/
def rlePermFast (s : Nat) (g0 gh : List Nat) : List (Nat × List Nat) → List Nat
  | [] => List.range (s + 1)
  | (k, chunk) :: rest =>
    permComp (permPow (s + 1) (wordPermFast s g0 gh chunk) k) (rlePermFast s g0 gh rest)

theorem purePatPerm_flatten_replicate (s : Nat) (g0 gh : List Nat) (chunk : List Nat) (k : Nat)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh)
    (hchunk_lt : ∀ x ∈ chunk, x < 2 ^ 32) (hk_lt : k < 2 ^ 32) :
    purePatPerm s (expandChains (List.replicate k chunk).flatten) =
    permPow (s + 1) (wordPermFast s g0 gh chunk) k := by
  have hcw : purePatPerm s (expandChains chunk) = wordPermFast s g0 gh chunk :=
    purePatPerm_expandChains_eq_fast s g0 gh chunk hg0 hgh hchunk_lt
  have hlen : (wordPermFast s g0 gh chunk).length = s + 1 := by
    rw [← hcw, purePatPerm, walkPat_length, List.length_range]
  have hlt : ∀ x ∈ wordPermFast s g0 gh chunk, x < s + 1 := by
    rw [← hcw, purePatPerm]
    exact walkPat_mem_lt s _ (fun x hx => by simpa using hx)
  rw [permPow_eq_permPowLin hlen hlt k hk_lt]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrep : (List.replicate (k + 1) chunk).flatten =
        (List.replicate k chunk).flatten ++ chunk := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil]
    rw [hrep]
    have hexp : expandChains ((List.replicate k chunk).flatten ++ chunk) =
        expandChains (List.replicate k chunk).flatten ++ expandChains chunk := by
      simp [expandChains, List.flatMap_append]
    rw [hexp, purePatPerm_append, ih (by omega), hcw, permPowLin]

theorem purePatPerm_expandRLE_eq_fast (s : Nat) (g0 gh : List Nat)
    (rle : List (Nat × List Nat))
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh)
    (hrle_lt : ∀ p ∈ rle, p.1 < 2 ^ 32 ∧ ∀ x ∈ p.2, x < 2 ^ 32) :
    purePatPerm s (expandChains (expandRLE rle)) = rlePermFast s g0 gh rle := by
  induction rle with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, chunk⟩
    have hexp : expandChains (expandRLE ((k, chunk) :: rest)) =
        expandChains (List.replicate k chunk).flatten ++ expandChains (expandRLE rest) := by
      simp [expandRLE, expandChains, List.flatMap_append]
    have hhd := hrle_lt (k, chunk) (by simp)
    rw [hexp, purePatPerm_append, purePatPerm_flatten_replicate s g0 gh chunk k hg0 hgh hhd.2 hhd.1,
        ih (fun p hp => hrle_lt p (List.mem_cons_of_mem _ hp))]
    rfl

/-- Fast sound pure-walk collision theorem using RLE prefix decompositions. -/
theorem pureWalkCollision_of_fast
    (s : Nat) (g0 gh : List Nat) (w : List Nat) (trunc2 : Bool)
    (ci1 j1 k1 ci2 j2 k2 : Nat)
    (rle1 rle2 : List (Nat × List Nat))
    (rOff1 rOff2 : List Nat)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh)
    (hBnd1 : ∀ p ∈ rle1, p.1 < 2 ^ 32 ∧ ∀ x ∈ p.2, x < 2 ^ 32)
    (hBnd2 : ∀ p ∈ rle2, p.1 < 2 ^ 32 ∧ ∀ x ∈ p.2, x < 2 ^ 32)
    (hNe : (ci1, j1, k1) ≠ (ci2, j2, k2))
    (hV1 : isValidSlot s (expandChains w) trunc2 (ci1, j1, k1) = true)
    (hV2 : isValidSlot s (expandChains w) trunc2 (ci2, j2, k2) = true)
    (hTake1 : (expandChains w).take ci1 = expandChains (expandRLE rle1))
    (hTake2 : (expandChains w).take ci2 = expandChains (expandRLE rle2))
    (hRow1 : walkRow k1 (walkCellRows s (List.range (s + 1)) j1) = rOff1)
    (hRow2 : walkRow k2 (walkCellRows s (List.range (s + 1)) j2) = rOff2)
    (hEq : canonC1 (permComp (rlePermFast s g0 gh rle1) rOff1) =
           canonC1 (permComp (rlePermFast s g0 gh rle2) rOff2)) :
    PureWalkCollision s w trunc2 (ci1, j1, k1) (ci2, j2, k2) := by
  refine ⟨hNe, hV1, hV2, ?_⟩
  rw [slotPerm_eq_permComp, slotPerm_eq_permComp, hTake1, hTake2, hRow1, hRow2]
  change canonC1 (permComp (purePatPerm s (expandChains (expandRLE rle1))) rOff1) =
         canonC1 (permComp (purePatPerm s (expandChains (expandRLE rle2))) rOff2)
  rw [purePatPerm_expandRLE_eq_fast s g0 gh rle1 hg0 hgh hBnd1,
      purePatPerm_expandRLE_eq_fast s g0 gh rle2 hg0 hgh hBnd2]
  exact hEq

/-- Direct witness lemma without RLE when the prefix equals `cell0^z`. -/
theorem pureWalkCollision_of_cell_prefix
    (s : Nat) (g0 gh : List Nat) (w : List Nat) (trunc2 : Bool)
    (ci1 j1 k1 ci2 j2 k2 : Nat)
    (rle1 rle2 : List (Nat × List Nat)) (z1 z2 : Nat)
    (rOff1 rOff2 : List Nat)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh)
    (hBnd1 : ∀ p ∈ rle1, p.1 < 2 ^ 32 ∧ ∀ x ∈ p.2, x < 2 ^ 32)
    (hBnd2 : ∀ p ∈ rle2, p.1 < 2 ^ 32 ∧ ∀ x ∈ p.2, x < 2 ^ 32)
    (hz1 : z1 < 2 ^ 32) (hz2 : z2 < 2 ^ 32)
    (hNe : (ci1, j1, k1) ≠ (ci2, j2, k2))
    (hV1 : isValidSlot s (expandChains w) trunc2 (ci1, j1, k1) = true)
    (hV2 : isValidSlot s (expandChains w) trunc2 (ci2, j2, k2) = true)
    (hTake1 : (expandChains w).take ci1 = expandChains (expandRLE rle1) ++ List.replicate z1 0)
    (hTake2 : (expandChains w).take ci2 = expandChains (expandRLE rle2) ++ List.replicate z2 0)
    (hRow1 : walkRow k1 (walkCellRows s (List.range (s + 1)) j1) = rOff1)
    (hRow2 : walkRow k2 (walkCellRows s (List.range (s + 1)) j2) = rOff2)
    (hEq : canonC1 (permComp (permComp (rlePermFast s g0 gh rle1) (permPow (s + 1) g0 z1)) rOff1) =
           canonC1 (permComp (permComp (rlePermFast s g0 gh rle2) (permPow (s + 1) g0 z2)) rOff2)) :
    PureWalkCollision s w trunc2 (ci1, j1, k1) (ci2, j2, k2) := by
  have hlen0 : g0.length = s + 1 := by
    rw [← hg0, pureCell0, walkCell, walkCellRows, walkCellRowsAux_length, List.length_range]
  have hlt0 : ∀ x ∈ g0, x < s + 1 := by
    rw [← hg0, pureCell0, walkCell, walkCellRows]
    exact walkCellRowsAux_mem_lt s 0 _ (fun x hx => by simpa using hx)
  refine ⟨hNe, hV1, hV2, ?_⟩
  rw [slotPerm_eq_permComp, slotPerm_eq_permComp, hTake1, hTake2, hRow1, hRow2]
  change canonC1 (permComp (purePatPerm s (expandChains (expandRLE rle1) ++ List.replicate z1 0)) rOff1) =
         canonC1 (permComp (purePatPerm s (expandChains (expandRLE rle2) ++ List.replicate z2 0)) rOff2)
  rw [purePatPerm_append, purePatPerm_append,
      purePatPerm_expandRLE_eq_fast s g0 gh rle1 hg0 hgh hBnd1,
      purePatPerm_expandRLE_eq_fast s g0 gh rle2 hg0 hgh hBnd2,
      purePatPerm_replicate_zero, purePatPerm_replicate_zero,
      hg0, ← permPow_eq_permPowLin hlen0 hlt0 z1 hz1, ← permPow_eq_permPowLin hlen0 hlt0 z2 hz2]
  exact hEq

/-- Helper: `expandChains (w_pref ++ rem_ell :: w_suf)` taken to `|expandChains w_pref| + z`
with `z < rem_ell` equals `expandChains w_pref ++ replicate z 0`. -/
theorem slot_in_chain_take_eq (w_pref : List Nat) (rem_ell : Nat) (w_suf : List Nat) (z : Nat)
    (hz : z < rem_ell) :
    (expandChains (w_pref ++ rem_ell :: w_suf)).take ((expandChains w_pref).length + z) =
    expandChains w_pref ++ List.replicate z 0 := by
  simp only [expandChains, List.flatMap_append, List.flatMap_cons]
  rw [List.take_append, Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (Nat.le_add_right _ _)]
  congr 1
  rw [List.take_append_of_le_length (by simp; omega)]
  rw [List.take_append_of_le_length (by simp; omega)]
  simp [List.take_replicate, Nat.min_eq_left (show z ≤ rem_ell - 1 by omega)]

/-! ### Recursive Word-Expression AST (`WExpr`) for `O(log |w|)` Kernel Verification -/

/-- Recursive nested run-length word expression over chain lengths. -/
inductive WExpr where
  | empty
  | atom (ell : Nat)
  | rep (k : Nat) (e : WExpr)
  | cat (e1 e2 : WExpr)
deriving Repr, DecidableEq

/-- Flatten `WExpr` to a concrete list of chain lengths (specification only). -/
def WExpr.toWord : WExpr → List Nat
  | .empty => []
  | .atom ell => [ell]
  | .rep k e => (List.replicate k e.toWord).flatten
  | .cat e1 e2 => e1.toWord ++ e2.toWord

/-- Exact cell count of `expandChains e.toWord`, computed purely by arithmetic (`O(|e|)`). -/
def WExpr.cellLen : WExpr → Nat
  | .empty => 0
  | .atom ell => ell
  | .rep k e => k * e.cellLen
  | .cat e1 e2 => e1.cellLen + e2.cellLen

/-- Evaluate `purePatPerm s (expandChains e.toWord)` in `O(|e| log k)` compositions. -/
def WExpr.perm (s : Nat) (g0 gh : List Nat) : WExpr → List Nat
  | .empty => List.range (s + 1)
  | .atom ell => chainPermFast s g0 gh ell
  | .rep k e => permPow (s + 1) (e.perm s g0 gh) k
  | .cat e1 e2 => permComp (e1.perm s g0 gh) (e2.perm s g0 gh)

/-- Total length of `expandChains e.toWord` equals `e.cellLen` whenever all atoms satisfy `ell ≥ 1`. -/
def WExpr.allPos : WExpr → Prop
  | .empty => True
  | .atom ell => 1 ≤ ell ∧ ell < 2 ^ 32
  | .rep k e => k < 2 ^ 32 ∧ e.allPos
  | .cat e1 e2 => e1.allPos ∧ e2.allPos

theorem expandChains_length_append (a b : List Nat) :
    (expandChains (a ++ b)).length = (expandChains a).length + (expandChains b).length := by
  simp [expandChains, List.flatMap_append]

theorem expandChains_WExpr_length (e : WExpr) (hpos : e.allPos) :
    (expandChains e.toWord).length = e.cellLen := by
  induction e with
  | empty => rfl
  | atom ell =>
    simp only [WExpr.toWord, expandChains, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WExpr.cellLen, List.length_append, List.length_replicate, List.length_singleton]
    dsimp [WExpr.allPos] at hpos
    omega
  | rep k e ih =>
    dsimp [WExpr.allPos] at hpos
    have ih' := ih hpos.2
    change (expandChains (List.replicate k e.toWord).flatten).length = k * e.cellLen
    induction k with
    | zero => simp [expandChains]
    | succ k ihk =>
      have hrep : (List.replicate (k + 1) e.toWord).flatten =
          (List.replicate k e.toWord).flatten ++ e.toWord := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil]
      rw [hrep, expandChains_length_append, ihk ⟨by omega, hpos.2⟩, ih', Nat.succ_mul]
  | cat e1 e2 ih1 ih2 =>
    dsimp [WExpr.allPos] at hpos
    change (expandChains (e1.toWord ++ e2.toWord)).length = e1.cellLen + e2.cellLen
    rw [expandChains_length_append, ih1 hpos.1, ih2 hpos.2]

theorem purePatPerm_WExpr_eq_perm (s : Nat) (g0 gh : List Nat) (e : WExpr)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh) (hpos : e.allPos) :
    purePatPerm s (expandChains e.toWord) = e.perm s g0 gh := by
  induction e with
  | empty => rfl
  | atom ell =>
    simp only [WExpr.toWord, expandChains, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WExpr.perm]
    exact purePatPerm_chain_eq_fast s g0 gh ell hg0 hgh hpos.2
  | rep k e ih =>
    dsimp [WExpr.allPos] at hpos
    have ih' := ih hpos.2
    change purePatPerm s (expandChains (List.replicate k e.toWord).flatten) =
      permPow (s + 1) (e.perm s g0 gh) k
    have hlen : (e.perm s g0 gh).length = s + 1 := by
      rw [← ih', purePatPerm, walkPat_length, List.length_range]
    have hlt : ∀ x ∈ e.perm s g0 gh, x < s + 1 := by
      rw [← ih', purePatPerm]
      exact walkPat_mem_lt s _ (fun x hx => by simpa using hx)
    rw [permPow_eq_permPowLin hlen hlt k hpos.1]
    induction k with
    | zero => rfl
    | succ k ihk =>
      have hrep : (List.replicate (k + 1) e.toWord).flatten =
          (List.replicate k e.toWord).flatten ++ e.toWord := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil]
      rw [hrep]
      have hexp : expandChains ((List.replicate k e.toWord).flatten ++ e.toWord) =
          expandChains (List.replicate k e.toWord).flatten ++ expandChains e.toWord := by
        simp [expandChains, List.flatMap_append]
      rw [hexp, purePatPerm_append, ihk ⟨by omega, hpos.2⟩, ih', permPowLin]
  | cat e1 e2 ih1 ih2 =>
    dsimp [WExpr.allPos] at hpos
    have hexp : expandChains (e1.toWord ++ e2.toWord) =
        expandChains e1.toWord ++ expandChains e2.toWord := by
      simp [expandChains, List.flatMap_append]
    simp only [WExpr.toWord, WExpr.perm]
    rw [hexp, purePatPerm_append, ih1 hpos.1, ih2 hpos.2]

/-- Helper step lemma for chaining `walkCellRowsAux` row-by-row without deep kernel recursion. -/
theorem walkCellRowsAux_step (s j r : Nat) (p q : List Nat)
    (h1 : walkCellRowsAux s j 1 p = q) :
    walkCellRowsAux s j (r + 1) p = walkCellRowsAux s (j + 1) r q := by
  have : walkCellRowsAux s j (r + 1) p = walkCellRowsAux s (j + 1) r (walkCellRowsAux s j 1 p) := rfl
  rw [this, h1]

/-- Pure `WExpr` prefix/suffix split identity: never unfolds `e.toWord`! -/
theorem slot_in_WExpr_props (w pref suf : WExpr) (rem z : Nat)
    (_hpos : w.allPos)
    (hSplit : w.toWord = pref.toWord ++ rem :: suf.toWord)
    (hPrefPos : pref.allPos) (hSufPos : suf.allPos)
    (hrem : rem ≥ 1) (hz : z < rem) :
    let ci := pref.cellLen + z
    let pat := expandChains w.toWord
    ci < pat.length ∧
    pat.getD ci 0 = (if z + 1 == rem then 1 else 0) ∧
    (ci + 1 == pat.length) = (z + 1 == rem && suf.cellLen == 0) ∧
    pat.take ci = expandChains pref.toWord ++ List.replicate z 0 := by
  have hlen_p : (expandChains pref.toWord).length = pref.cellLen :=
    expandChains_WExpr_length pref hPrefPos
  have hlen_s : (expandChains suf.toWord).length = suf.cellLen :=
    expandChains_WExpr_length suf hSufPos
  have hpat_eq : expandChains w.toWord =
      expandChains pref.toWord ++ (List.replicate (rem - 1) 0 ++ [1]) ++ expandChains suf.toWord := by
    rw [hSplit]
    simp [expandChains, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpat_len : (expandChains w.toWord).length = pref.cellLen + rem + suf.cellLen := by
    rw [hpat_eq]
    simp only [List.length_append, hlen_p, hlen_s, List.length_replicate, List.length_singleton]
    omega
  refine ⟨by rw [hpat_len]; omega, ?_, ?_, ?_⟩
  · rw [hpat_eq]
    have h1 : (expandChains pref.toWord ++ (List.replicate (rem - 1) 0 ++ [1]) ++
        expandChains suf.toWord).getD (pref.cellLen + z) 0 =
        (List.replicate (rem - 1) 0 ++ [1]).getD z 0 := by
      have hge : (expandChains pref.toWord).length ≤ pref.cellLen + z := by omega
      rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      rw [show pref.cellLen + z - (expandChains pref.toWord).length = z by omega]
      have hlt_mid : z < (List.replicate (rem - 1) 0 ++ [1]).length := by simp; omega
      rw [List.getElem?_append_left hlt_mid, ← List.getD_eq_getElem?_getD]
    rw [h1]
    by_cases hlast : z + 1 = rem
    · have hzeq : z = rem - 1 := by omega
      simp [hzeq, List.getD_eq_getElem?_getD]
      omega
    · have hzlt : z < rem - 1 := by omega
      have hbeq : (z + 1 == rem) = false := by
        simpa using hlast
      rw [hbeq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [hzlt]
  · rw [hpat_len]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.and_eq_true]
    omega
  · rw [← hlen_p, hSplit]
    exact slot_in_chain_take_eq pref.toWord rem suf.toWord z hz

/-- Fast `O(|WExpr| log k)` pure `(w=2, SIG3)` collision theorem requiring ZERO
materialization of `expandChains w.toWord` inside the Lean 4 kernel! -/
theorem pureWalkCollision_of_WExpr
    (s : Nat) (g0 gh : List Nat) (w : WExpr) (trunc2 : Bool)
    (pref1 suf1 pref2 suf2 : WExpr) (rem1 z1 rem2 z2 j1 k1 j2 k2 : Nat)
    (rOff1 rOff2 : List Nat)
    (hg0 : pureCell0 s = g0) (hgh : pureCell1 s = gh)
    (hWPos : w.allPos)
    (hSplit1 : w.toWord = pref1.toWord ++ rem1 :: suf1.toWord)
    (hSplit2 : w.toWord = pref2.toWord ++ rem2 :: suf2.toWord)
    (hP1Pos : pref1.allPos) (hS1Pos : suf1.allPos)
    (hP2Pos : pref2.allPos) (hS2Pos : suf2.allPos)
    (hRem1 : rem1 ≥ 1) (hZ1 : z1 < rem1)
    (hRem2 : rem2 ≥ 1) (hZ2 : z2 < rem2)
    (hZ1B : z1 < 2 ^ 32 := by omega) (hZ2B : z2 < 2 ^ 32 := by omega)
    (hNe : (pref1.cellLen + z1, j1, k1) ≠ (pref2.cellLen + z2, j2, k2))
    (hValid1 : decide (j1 < (if (if z1 + 1 == rem1 then 1 else 0) == 0 then s - 2
                              else if trunc2 && (z1 + 1 == rem1 && suf1.cellLen == 0) then s - 4
                              else s - 3) ∧
                       k1 < (if j1 == 0 then s - 2 else s)) = true)
    (hValid2 : decide (j2 < (if (if z2 + 1 == rem2 then 1 else 0) == 0 then s - 2
                              else if trunc2 && (z2 + 1 == rem2 && suf2.cellLen == 0) then s - 4
                              else s - 3) ∧
                       k2 < (if j2 == 0 then s - 2 else s)) = true)
    (hRow1 : walkRow k1 (walkCellRows s (List.range (s + 1)) j1) = rOff1)
    (hRow2 : walkRow k2 (walkCellRows s (List.range (s + 1)) j2) = rOff2)
    (hEq : canonC1 (permComp (permComp (pref1.perm s g0 gh) (permPow (s + 1) g0 z1)) rOff1) =
           canonC1 (permComp (permComp (pref2.perm s g0 gh) (permPow (s + 1) g0 z2)) rOff2)) :
    PureWalkCollision s w.toWord trunc2 (pref1.cellLen + z1, j1, k1) (pref2.cellLen + z2, j2, k2) := by
  have sp1 := slot_in_WExpr_props w pref1 suf1 rem1 z1 hWPos hSplit1 hP1Pos hS1Pos hRem1 hZ1
  have sp2 := slot_in_WExpr_props w pref2 suf2 rem2 z2 hWPos hSplit2 hP2Pos hS2Pos hRem2 hZ2
  have hlen0 : g0.length = s + 1 := by
    rw [← hg0, pureCell0, walkCell, walkCellRows, walkCellRowsAux_length, List.length_range]
  have hlt0 : ∀ x ∈ g0, x < s + 1 := by
    rw [← hg0, pureCell0, walkCell, walkCellRows]
    exact walkCellRowsAux_mem_lt s 0 _ (fun x hx => by simpa using hx)
  refine ⟨hNe, ?_, ?_, ?_⟩
  · unfold isValidSlot
    simp only [sp1.1, ↓reduceIte, sp1.2.1, sp1.2.2.1]
    exact hValid1
  · unfold isValidSlot
    simp only [sp2.1, ↓reduceIte, sp2.2.1, sp2.2.2.1]
    exact hValid2
  · rw [slotPerm_eq_permComp, slotPerm_eq_permComp, sp1.2.2.2, sp2.2.2.2, hRow1, hRow2]
    change canonC1 (permComp (purePatPerm s (expandChains pref1.toWord ++ List.replicate z1 0)) rOff1) =
           canonC1 (permComp (purePatPerm s (expandChains pref2.toWord ++ List.replicate z2 0)) rOff2)
    rw [purePatPerm_append, purePatPerm_append,
        purePatPerm_WExpr_eq_perm s g0 gh pref1 hg0 hgh hP1Pos,
        purePatPerm_WExpr_eq_perm s g0 gh pref2 hg0 hgh hP2Pos,
        purePatPerm_replicate_zero, purePatPerm_replicate_zero,
        hg0, ← permPow_eq_permPowLin hlen0 hlt0 z1 hZ1B,
        ← permPow_eq_permPowLin hlen0 hlt0 z2 hZ2B]
    exact hEq

/-- Structural `WExpr` split check helper (`O(|w|)`). -/
theorem WExpr_toWord_cat (a b : WExpr) : (WExpr.cat a b).toWord = a.toWord ++ b.toWord := rfl
theorem WExpr_toWord_atom (ell : Nat) : (WExpr.atom ell).toWord = [ell] := rfl
theorem WExpr_toWord_empty : WExpr.empty.toWord = [] := rfl
theorem WExpr_toWord_rep_succ (k : Nat) (e : WExpr) :
    (WExpr.rep (k + 1) e).toWord = (WExpr.rep k e).toWord ++ e.toWord := by
  simp only [WExpr.toWord, List.replicate_succ', List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]
theorem WExpr_toWord_rep_succ_left (k : Nat) (e : WExpr) :
    (WExpr.rep (k + 1) e).toWord = e.toWord ++ (WExpr.rep k e).toWord := by
  simp only [WExpr.toWord, List.replicate_succ, List.flatten_cons]

end Superperm.Parametric
