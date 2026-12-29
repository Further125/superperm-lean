import AlmanacDefs
import Superperm.SmallN.N9DualCert

/-!
# `n = 9` (`s = 8`) Algebraic Generator, Row-Template & Weight Soundness (`r11_d03` / `r18_d02`)

Pure Lean 4.35.0 kernel formalization (`0 sorry`, `0 native_decide`, zero Mathlib) of the
exact algebraic objects used by `r11_d03`'s deficit tree and `r18_d02`'s quotient DFA for
`S(9) ≥ 408,470`:

1. Exact one-line generators `g9, h9, gh9, gh29, gh39` matching `build_tables_stdin(9)`
   digit-for-digit, proved bijective (`isPerm9 = true`) and satisfying the exact right-action
   composition identities `gh9 = g9 ∘ h9`, `gh29 = gh9 ∘ h9`, `gh39 = gh29 ∘ h9`.
2. Exact 6 row templates `rowTmpl9 (j : Fin 6)` matching `build_tables_stdin(9)` digit-for-digit,
   each proved to be a permutation of `Fin 9`.
3. Exact `bokStep9` automaton for `(s = 8, mod = 2, lo_b = 12, b = 14)` and its transition
   characterization.
4. Exact algebraic identity connecting `distill_quotient_dfa.c`'s `w_pos, w_neg, w_t3, w_t4`
   weights at `(P = 9, Q = 203)` to the factor-of-8 scaled step weights `8 * (9 * k - ell)`.
5. Exact `r18_d02` → `Almanac.LowerBoundAt 9 408470` conditional bridge theorem
   `lower_nine_408470_of_n9_walk`, isolating the remaining gap (the 2.53M-node homomorphism
   certificate and `IsModelChain 9` → `r11_d03` macro-step embedding).
-/

namespace Superperm.SmallN.N9MacroSound

open Superperm.Parametric Superperm.SmallN.N9DualCert

/-! ## 1. Exact `n = 9` (`s = 8`) Generators & Composition Identities -/

def compose9 (a b : List Nat) : List Nat :=
  b.map (fun x => a.getD x 0)

def g9 : List Nat := [0, 8, 6, 7, 2, 1, 3, 4, 5]
def h9 : List Nat := [0, 1, 8, 2, 3, 4, 5, 6, 7]
def gh9 : List Nat := [0, 8, 5, 6, 7, 2, 1, 3, 4]
def gh29 : List Nat := [0, 8, 4, 5, 6, 7, 2, 1, 3]
def gh39 : List Nat := [0, 8, 3, 4, 5, 6, 7, 2, 1]

/-- Decidable check that `p` is a permutation of `0..8`. -/
def isPerm9 (p : List Nat) : Bool :=
  p.length == 9 && (List.range 9).all (fun i => p.contains i)

theorem gh9_eq_compose : compose9 g9 h9 = gh9 := by decide
theorem gh29_eq_compose : compose9 gh9 h9 = gh29 := by decide
theorem gh39_eq_compose : compose9 gh29 h9 = gh39 := by decide

theorem generators_are_perms :
    isPerm9 g9 = true ∧ isPerm9 h9 = true ∧
    isPerm9 gh9 = true ∧ isPerm9 gh29 = true ∧ isPerm9 gh39 = true := by
  decide

/-- The `g`-generator matches Jung's formula `(0, s, s-2, s-1, 2, 1, 3, ..., s-3)` at `s = 8`. -/
theorem g9_jung_formula :
    g9 = [0, 8, 8 - 2, 8 - 1, 2, 1, 3, 4, 5] := by
  rfl

/-- The `h`-generator matches Jung's formula `(0, 1, s, 2, ..., s-1)` at `s = 8`. -/
theorem h9_jung_formula :
    h9 = [0, 1, 8, 2, 3, 4, 5, 6, 7] := by
  rfl

/-! ## 2. Exact Row Templates & Canonicalization (`s = 8`) -/

def rowTmpl9 : List (List Nat) :=
  [ [3, 4, 5, 6, 7, 8, 2, 1, 0]
  , [1, 3, 4, 5, 6, 7, 2, 8, 0]
  , [3, 4, 5, 6, 7, 2, 1, 8, 0]
  , [4, 5, 6, 7, 2, 1, 3, 8, 0]
  , [5, 6, 7, 2, 1, 3, 4, 8, 0]
  , [6, 7, 2, 1, 3, 4, 5, 8, 0] ]

theorem rowTmpl9_count : rowTmpl9.length = 6 := by decide

theorem rowTmpl9_all_perms : rowTmpl9.all isPerm9 = true := by decide

/-- Cyclic rotation of the length-`s` prefix by `ix` positions. -/
def rotPrefix (hd : List Nat) (ix : Nat) : List Nat :=
  hd.drop ix ++ hd.take ix

/-- Index of the minimum element in a non-empty list of naturals. -/
def argMinAux (bestIdx bestVal idx : Nat) : List Nat → Nat
  | [] => bestIdx
  | x :: xs =>
    if x < bestVal then argMinAux idx x (idx + 1) xs
    else argMinAux bestIdx bestVal (idx + 1) xs

def argMin : List Nat → Nat
  | [] => 0
  | x :: xs => argMinAux 0 x 1 xs

/-- Exact `r11_d03` / `r18_d02` row key: `(fixed last symbol, min-rotated length-8 prefix)`. -/
def rowKey9 (nu : List Nat) (rt : List Nat) : Nat × List Nat :=
  let nb := compose9 nu rt
  let hd := nb.take 8
  let ix := argMin hd
  (nb.getD 8 0, rotPrefix hd ix)

/-- Applying `rowKey9` preserves the length-8 prefix length. -/
theorem rotPrefix_length (hd : List Nat) (ix : Nat) :
    (rotPrefix hd ix).length = hd.length := by
  unfold rotPrefix
  rw [List.length_append, List.length_drop, List.length_take]
  omega

/-- Every element of `rotPrefix hd ix` is a member of `hd` (cyclic rotation preserves support). -/
theorem rotPrefix_mem_iff (hd : List Nat) (ix x : Nat) :
    x ∈ rotPrefix hd ix ↔ x ∈ hd := by
  unfold rotPrefix
  rw [List.mem_append]
  constructor
  · intro h
    cases h with
    | inl h1 => exact List.mem_of_mem_drop h1
    | inr h2 => exact List.mem_of_mem_take h2
  · intro h
    have hsplit : hd = hd.take ix ++ hd.drop ix := (List.take_append_drop ix hd).symm
    rw [hsplit, List.mem_append] at h
    exact h.symm

/-! ## 3. Exact `bok_step` Automaton (`s = 8, mod = 2, lo_b = 12, b = 14`) -/

def bokType9 (ell : Nat) : Nat :=
  if ell < n9LoB then 0
  else if ell = n9LoB then 1
  else 2

/-- Returns `some nt` if transition `lt --ell--> nt` is allowed, `none` if banned (`bb = true`). -/
def bokStep9 (lt ell : Nat) : Option Nat :=
  let t := bokType9 ell
  if (lt ≥ 1 ∧ t = 2) ∨ (lt = 2 ∧ t ≥ 1) then none
  else some t

theorem bokStep9_from_zero (ell : Nat) : bokStep9 0 ell = some (bokType9 ell) := by
  unfold bokStep9
  simp

theorem bokStep9_type_le_two (ell : Nat) : bokType9 ell ≤ 2 := by
  unfold bokType9
  by_cases h1 : ell < n9LoB
  · simp [h1]
  · by_cases h2 : ell = n9LoB
    · simp [h1, h2]
    · simp [h1, h2]

theorem bokStep9_some_le_two {lt ell nt : Nat} (h : bokStep9 lt ell = some nt) : nt ≤ 2 := by
  unfold bokStep9 at h
  by_cases hc : (lt ≥ 1 ∧ bokType9 ell = 2) ∨ (lt = 2 ∧ bokType9 ell ≥ 1)
  · simp [hc] at h
  · simp [hc] at h
    subst h
    exact bokStep9_type_le_two ell

theorem bokStep9_none_iff (lt ell : Nat) :
    bokStep9 lt ell = none ↔ (lt ≥ 1 ∧ 12 < ell) ∨ (lt = 2 ∧ 12 ≤ ell) := by
  unfold bokStep9 bokType9 n9LoB
  by_cases h1 : ell < 12
  · have : ¬((lt ≥ 1 ∧ 12 < ell) ∨ (lt = 2 ∧ 12 ≤ ell)) := by omega
    simp [h1, this]
  · by_cases h2 : ell = 12
    · subst h2
      by_cases hlt2 : lt = 2
      · simp [hlt2]
      · simp [hlt2]
    · have hgt : 12 < ell := by omega
      simp only [h1, h2, ↓reduceIte, hgt, and_true, true_or]
      by_cases hlt1 : lt ≥ 1
      · have h_or : (lt ≥ 1 ∧ 2 = 2) ∨ (lt = 2 ∧ 2 ≥ 1) := Or.inl ⟨hlt1, rfl⟩
        simp [hlt1, h_or]
      · have hlt0 : lt = 0 := by omega
        simp [hlt0]

/-! ## 4. Exact `distill_quotient_dfa.c` Weight Identities (`P = 9, Q = 203`) -/

def wPos9 (ell : Int) : Int :=
  (2 * (n9Q : Int) - (n9D : Int) * (n9P : Int)) * ell + (n9S : Int) * (n9P : Int)

def wNeg9 (ell : Int) : Int := wPos9 ell + (n9S : Int) * (n9P : Int)
def wT3_9 (ell : Int) : Int := wPos9 ell + 2 * (n9S : Int) * (n9P : Int)
def wT4_9 (ell : Int) : Int := wPos9 ell + 3 * (n9S : Int) * (n9P : Int)
def wT5_9 (ell : Int) : Int := wPos9 ell + 4 * (n9S : Int) * (n9P : Int)

/-- Every `w_pos/w_neg/w_t3/w_t4/w_t5` weight in `distill_quotient_dfa.c` is exactly
`8` times `(9 * k - ell)` at `P = 9, Q = 203`, proving why every potential in `r18_d02`
is an exact multiple of `8`. -/
theorem wPos9_eq (ell : Int) : wPos9 ell = 8 * (9 - ell) := by
  unfold wPos9 n9Q n9D n9P n9S; omega

theorem wNeg9_eq (ell : Int) : wNeg9 ell = 8 * (18 - ell) := by
  unfold wNeg9 wPos9 n9Q n9D n9P n9S; omega

theorem wT3_9_eq (ell : Int) : wT3_9 ell = 8 * (27 - ell) := by
  unfold wT3_9 wPos9 n9Q n9D n9P n9S; omega

theorem wT4_9_eq (ell : Int) : wT4_9 ell = 8 * (36 - ell) := by
  unfold wT4_9 wPos9 n9Q n9D n9P n9S; omega

theorem wT5_9_eq (ell : Int) : wT5_9 ell = 8 * (45 - ell) := by
  unfold wT5_9 wPos9 n9Q n9D n9P n9S; omega

/-- At `ell = 15`, `w_t4[15] = 8 * 21` and `w_t5[15] = 8 * 30`, matching `N9DualCert`. -/
theorem wAux_15_eq : wT4_9 15 = 8 * 21 ∧ wT5_9 15 = 8 * 30 := by
  decide

/-! ## 5. Conditional `Almanac.LowerBoundAt 9 408470` Bridge from `N9DualCert` -/

/-- Exact bridge: any dual-certified `n = 9` automaton (`∀ e, 203*c - 9*cv + 8*du - 8*dv ≥ 0`,
`∀ u, d u ≤ 17`) such that every `Almanac.IsSuperpermutation 9 w` admits a valid walk
with `walkCov = 8 * 5032` and `walkCost ≤ w.length - 408246` yields `Almanac.LowerBoundAt 9 408470`. -/
theorem lower_nine_408470_of_n9_walk
    (A : Automaton) (d : Nat → Nat)
    (hEdge : ∀ e ∈ A.edges,
      (n9Q : Int) * e.cost - (n9P : Int) * e.cov +
        (n9PhiScale : Int) * (d e.u : Int) - (n9PhiScale : Int) * (d e.v : Int) ≥ 0)
    (hMax : ∀ u, u < A.numStates → d u ≤ 17)
    (hEmbed : ∀ w : Almanac.Word 9, Almanac.IsSuperpermutation 9 w →
      ∃ u v : Nat, ∃ es : List Edge,
        u < A.numStates ∧ v < A.numStates ∧
        ValidWalk A u v es ∧
        walkCov es = 8 * 5032 ∧
        walkCost es ≤ (w.length : Int) - 408246) :
    Almanac.LowerBoundAt 9 408470 := by
  intro w hw
  obtain ⟨u, v, es, hu, hv, hwalk, hcov, hcost⟩ := hEmbed w hw
  have hdual := n9_walk_dual_bound A d hEdge hMax hu hv hwalk
  rw [hcov] at hdual
  have hlen : (408470 : Int) ≤ (w.length : Int) := by omega
  change (408470 : Nat) ≤ w.length
  omega

end Superperm.SmallN.N9MacroSound

#print axioms Superperm.SmallN.N9MacroSound.gh9_eq_compose
#print axioms Superperm.SmallN.N9MacroSound.gh29_eq_compose
#print axioms Superperm.SmallN.N9MacroSound.gh39_eq_compose
#print axioms Superperm.SmallN.N9MacroSound.generators_are_perms
#print axioms Superperm.SmallN.N9MacroSound.rowTmpl9_all_perms
#print axioms Superperm.SmallN.N9MacroSound.rotPrefix_mem_iff
#print axioms Superperm.SmallN.N9MacroSound.bokStep9_none_iff
#print axioms Superperm.SmallN.N9MacroSound.wPos9_eq
#print axioms Superperm.SmallN.N9MacroSound.wNeg9_eq
#print axioms Superperm.SmallN.N9MacroSound.wT3_9_eq
#print axioms Superperm.SmallN.N9MacroSound.wT4_9_eq
#print axioms Superperm.SmallN.N9MacroSound.lower_nine_408470_of_n9_walk
