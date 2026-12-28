import AlmanacDefs
import LowerBounds.TheoremCWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clean-Room Sandwiched Chain Capacity & `Theorem C` Bridge

Generalizes `SuperpermLowerBounds.ChainC.IsWindow` / `WindowBound` (which charges the full
`2 * q * (k - 3)` slack budget separately for both flanking full-piece runs `R` and `R'`) to
`IsSandwiched` / `SandwichedBound` on the entire sandwiched block `M = R ++ W ++ R'`:

```
  2 * q * M.length ≤ (q * (k - 3) - cn) * M.sum + 2 * q * (k - 2) + bn
```

(equivalently over `ℕ`: `q * (2 * M.length) + cn * M.sum ≤ q * ((k - 3) * M.sum + 2 * (k - 2)) + bn`).

This eliminates slack loss on trailing/leading zero runs `R` and `R'` while leaving all
upstream vendored `LowerBounds/*.lean` files untouched.

Main results:
1. `SandwichedBound`, `sandwichedBound_iff_int`, `sandwichedBound_of_zeros`,
   `sandwichedBound_of_windowBound`.
2. `IsSandwiched`, `isSandwiched_of_context`, `IsSandwiched.decompose`.
3. `chain_capacity_sandwiched_list`: clean-room replacement for `ChainC.chain_capacity_list`.
4. `SandwichedHStatement`, `sandwichedHStatement_of_hStatement`, `sandwichedHStatement_of_decomp`,
   `sandwichedHStatement_of_bounded`.
5. `chain_capacity_sandwiched_C`, `component_capacity_sandwiched_C_cuts`,
   `component_capacity_sandwiched_C`.
6. `reduced_pathwise_sandwiched_C_of`, `pathwise_sandwiched_C_of`,
   `boundC_le_pathwise_sandwiched_of`, `superperm_boundC_sandwiched`.
7. `covers_length_ge_boundC_sandwiched`, `almanac_length_ge_boundC_sandwiched`.
-/

namespace Superperm.Asymptotic.SandwichedCapacity

open Hunter PreimageChain SuperpermLowerBounds SuperpermBridge SuperpermutationBounds
open scoped BigOperators Classical

/-! ## 1. Sandwiched Windows and Zero-Slack-Loss Bound -/

/-- A sandwiched deficit block `M`: starts with `0`, ends with `0`, contains at least one
positive deficit, and satisfies `UnitRule`. Decomposes uniquely as `M = R ++ W ++ R'` where
`R, R'` are non-empty runs of zeros and `W` is a `ChainC.IsWindow`. -/
structure IsSandwiched (ds : List ℕ) : Prop where
  first_zero : ∃ rest, ds = 0 :: rest
  last_zero : ∃ init, ds = init ++ [0]
  has_partial : ∃ u ∈ ds, 0 < u
  unit_rule : ChainC.UnitRule ds

/-- The sandwiched capacity inequality over `ℕ` (no subtraction on `cn`):
`2 * q * |M| + cn * ΣM ≤ q * ((k - 3) * ΣM + 2 * (k - 2)) + bn`. -/
def SandwichedBound (k cn bn q : ℕ) (ds : List ℕ) : Prop :=
  q * (2 * ds.length) + cn * ds.sum ≤ q * ((k - 3) * ds.sum + 2 * (k - 2)) + bn

/-- Exact equivalence with the signed `ℤ` form
`2 * q * M.length ≤ (q * (k - 3) - cn) * M.sum + 2 * q * (k - 2) + bn`. -/
theorem sandwichedBound_iff_int {k cn bn q : ℕ} (hk : 3 ≤ k) (ds : List ℕ) :
    SandwichedBound k cn bn q ds ↔
      2 * (q : ℤ) * (ds.length : ℤ) ≤
        ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * (ds.sum : ℤ) +
          2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ) := by
  unfold SandwichedBound
  have hcast :
      (q * (2 * ds.length) + cn * ds.sum ≤ q * ((k - 3) * ds.sum + 2 * (k - 2)) + bn) ↔
        ((q * (2 * ds.length) + cn * ds.sum : ℕ) : ℤ) ≤
          ((q * ((k - 3) * ds.sum + 2 * (k - 2)) + bn : ℕ) : ℤ) :=
    ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [hcast]
  push_cast [Nat.cast_sub hk, Nat.cast_sub (by omega : 2 ≤ k)]
  constructor <;> intro h <;> linarith

/-- An all-zero run of length `≤ k - 2` satisfies `SandwichedBound` automatically. -/
theorem sandwichedBound_of_zeros {k cn bn q : ℕ} {ds : List ℕ}
    (hz : ∀ u ∈ ds, u = 0) (hlen : ds.length ≤ k - 2) :
    SandwichedBound k cn bn q ds := by
  unfold SandwichedBound
  rw [ChainC.sum_eq_zero_of_zeros ds hz]
  have h1 : 2 * ds.length ≤ 2 * (k - 2) := Nat.mul_le_mul_left 2 hlen
  have h2 : q * (2 * ds.length) ≤ q * (2 * (k - 2)) := Nat.mul_le_mul_left q h1
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  omega

/-- A `WindowBound` on `W` together with `R.length ≤ k - 3` and `R'.length ≤ k - 3` implies
`SandwichedBound` on `R ++ W ++ R'` (strictly weaker than `WindowBound` in general). -/
theorem sandwichedBound_of_windowBound {k cn bn q : ℕ} (hk : 5 ≤ k)
    {R W R' : List ℕ}
    (hR : ∀ u ∈ R, u = 0) (hR' : ∀ u ∈ R', u = 0)
    (hlenR : R.length ≤ k - 3) (hlenR' : R'.length ≤ k - 3)
    (hW : ChainC.WindowBound k cn bn q W) :
    SandwichedBound k cn bn q (R ++ W ++ R') := by
  rw [sandwichedBound_iff_int (by omega)]
  have hsum : (R ++ W ++ R').sum = W.sum := by
    simp only [List.sum_append]
    rw [ChainC.sum_eq_zero_of_zeros R hR, ChainC.sum_eq_zero_of_zeros R' hR']
    omega
  have hlen : (R ++ W ++ R').length = R.length + W.length + R'.length := by
    simp only [List.length_append]
  have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hR_Z : (R.length : ℤ) ≤ (k : ℤ) - 3 := by
    have h : ((R.length : ℕ) : ℤ) ≤ ((k - 3 : ℕ) : ℤ) := by exact_mod_cast hlenR
    push_cast [Nat.cast_sub (by omega : 3 ≤ k)] at h
    exact h
  have hR'_Z : (R'.length : ℤ) ≤ (k : ℤ) - 3 := by
    have h : ((R'.length : ℕ) : ℤ) ≤ ((k - 3 : ℕ) : ℤ) := by exact_mod_cast hlenR'
    push_cast [Nat.cast_sub (by omega : 3 ≤ k)] at h
    exact h
  have hW_Z : (q : ℤ) * (2 * (W.length : ℤ) + 2 * ((k : ℤ) - 4)) + (cn : ℤ) * (W.sum : ℤ) ≤
      (q : ℤ) * (((k : ℤ) - 3) * (W.sum : ℤ)) + (bn : ℤ) := by
    unfold ChainC.WindowBound at hW
    have h : ((q * (2 * W.length + 2 * (k - 4)) + cn * W.sum : ℕ) : ℤ) ≤
        ((q * ((k - 3) * W.sum) + bn : ℕ) : ℤ) := by exact_mod_cast hW
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 4 ≤ k)] at h
    exact h
  rw [hlen, hsum]
  simp only [Nat.cast_add]
  have m1 := mul_nonneg hq (by linarith : (0 : ℤ) ≤ (k : ℤ) - 3 - (R.length : ℤ))
  have m2 := mul_nonneg hq (by linarith : (0 : ℤ) ≤ (k : ℤ) - 3 - (R'.length : ℤ))
  nlinarith

/-- Any infix `M` of a `UnitRule` list inherits `UnitRule`. -/
theorem unitRule_infix {L1 M L2 : List ℕ} (hU : ChainC.UnitRule (L1 ++ M ++ L2)) :
    ChainC.UnitRule M := by
  intro A B z hM
  apply hU (L1 ++ A) (B ++ L2) z
  rw [hM]
  simp [List.append_assoc]

/-- Decomposition of any `IsSandwiched` list into `R ++ W ++ R'` with non-empty zero runs
`R, R'` and a `ChainC.IsWindow W`. -/
theorem IsSandwiched.decompose {M : List ℕ} (hS : IsSandwiched M) :
    ∃ R W R' : List ℕ,
      M = R ++ W ++ R' ∧
      R ≠ [] ∧ R' ≠ [] ∧
      (∀ u ∈ R, u = 0) ∧ (∀ u ∈ R', u = 0) ∧
      ChainC.IsWindow W := by
  obtain ⟨m0, hM0⟩ := hS.first_zero
  obtain ⟨m1, hM1⟩ := hS.last_zero
  rcases ChainC.trim (fun z => z = 0) M with hMall | ⟨R, W, R', hM, hR, hR', hWf, hWl⟩
  · exfalso
    obtain ⟨u, hu, hupos⟩ := hS.has_partial
    have := hMall u hu
    omega
  · obtain ⟨w0, tW, hW0, hw0⟩ := hWf
    obtain ⟨tW', w1, hW1, hw1⟩ := hWl
    have hw0pos : 0 < w0 := Nat.pos_of_ne_zero hw0
    have hw1pos : 0 < w1 := Nat.pos_of_ne_zero hw1
    have hRne : R ≠ [] := by
      rintro rfl
      rw [hM0, hW0] at hM
      have h1 : 0 :: m0 = w0 :: (tW ++ R') := by simpa using hM
      exact hw0 ((List.cons.inj h1).1).symm
    have hR'ne : R' ≠ [] := by
      rintro rfl
      rw [hM1, hW1] at hM
      have h1 : m1 ++ [0] = (R ++ tW') ++ [w1] := by simpa using hM
      exact hw1 (ChainC.last_eq_of_concat_eq h1).symm
    obtain ⟨_, ⟨Rs, hRs⟩⟩ := ChainC.zeros_forms hRne hR
    obtain ⟨⟨Rt', hRt'⟩, _⟩ := ChainC.zeros_forms hR'ne hR'
    have hMW : M = Rs ++ [0] ++ W ++ 0 :: Rt' := by
      rw [hM]
      conv_lhs => rw [hRs, hRt']
    have hwin : ChainC.IsWindow W :=
      ChainC.isWindow_of_context (hMW ▸ hS.unit_rule) ⟨w0, tW, hW0, hw0pos⟩ ⟨tW', w1, hW1, hw1pos⟩
    exact ⟨R, W, R', hM, hRne, hR'ne, hR, hR', hwin⟩

/-! ## 2. Clean-Room Chain Inequality (Zero Slack Loss) -/

/-- Clean-room generalization of `ChainC.chain_capacity_list`: replaces `WindowBound` on the
inner window `W` with `SandwichedBound` on the full sandwiched middle `M = R ++ W ++ R'`. -/
theorem chain_capacity_sandwiched_list {k cn bn q : ℕ} (hk : 5 ≤ k) (hc : cn ≤ q * (k - 5))
    {D : List ℕ} {x y : ℕ} (hx : ∃ t, D = x :: t) (hy : ∃ t, D = t ++ [y])
    (hrun : ∀ L1 R L2 : List ℕ, D = L1 ++ R ++ L2 → (∀ u ∈ R, u = 0) → R.length ≤ k - 2)
    (hU : ChainC.UnitRule D)
    (hS : ∀ L1 M L2 : List ℕ, D = L1 ++ M ++ L2 → IsSandwiched M →
      SandwichedBound k cn bn q M) :
    4 * (q : ℤ) * (D.length : ℤ) ≤
      2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * ((D.sum : ℕ) : ℤ) +
        ChainC.priceC k cn bn q x D.length + ChainC.priceC k cn bn q y D.length := by
  have hE := ChainC.cast_slope_nonneg hk hc
  have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg _
  have hb : (0 : ℤ) ≤ (bn : ℤ) := Int.natCast_nonneg _
  have hK : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  rcases ChainC.trim (fun z => 0 < z) D with hall | ⟨A, M, Z, hD, hA, hZ, hMf, hMl⟩
  · -- no full piece: identical bare-chain bound
    obtain ⟨tx, hDx⟩ := hx
    obtain ⟨ty, hDy⟩ := hy
    have hxpos : 0 < x := hall x (by rw [hDx]; exact List.mem_cons_self)
    have hypos : 0 < y := hall y (by rw [hDy]; simp)
    have hsum := ChainC.length_le_sum_of_pos D hall
    have hsumZ : ((D.length : ℕ) : ℤ) ≤ ((D.sum : ℕ) : ℤ) := by exact_mod_cast hsum
    have hx1 : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hxpos
    by_cases hlen : D.length ≤ 1
    · have htx : tx = [] := by
        rw [hDx] at hlen
        simp only [List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htx
      have hyx : y = x := by
        rw [hDx] at hDy
        have h1 : ([] : List ℕ) ++ [x] = ty ++ [y] := by simpa using hDy
        exact (ChainC.last_eq_of_concat_eq h1).symm
      subst hyx
      rw [ChainC.priceC_single (by omega : y ≠ 0) hlen, hDx]
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
      push_cast
      have m1 := mul_nonneg hq (by linarith : (0 : ℤ) ≤ (y : ℤ) - 1)
      nlinarith
    · have hxy : x + y ≤ D.sum := by
        rcases ChainC.nil_or_concat tx with rfl | ⟨tx', y', rfl⟩
        · rw [hDx] at hlen
          simp at hlen
        · have hyy : y' = y := by
            rw [hDx] at hDy
            have h1 : (x :: tx') ++ [y'] = ty ++ [y] := by simpa using hDy
            exact ChainC.last_eq_of_concat_eq h1
          subst hyy
          rw [hDx]
          simp only [List.sum_cons, List.sum_append, List.sum_nil]
          omega
      have hxyZ : (x : ℤ) + (y : ℤ) ≤ ((D.sum : ℕ) : ℤ) := by exact_mod_cast hxy
      have hpx := ChainC.priceC_ge_bare (k := k) (cn := cn) (bn := bn) (q := q)
        (by omega : x ≠ 0) D.length
      have hpy := ChainC.priceC_ge_bare (k := k) (cn := cn) (bn := bn) (q := q)
        (by omega : y ≠ 0) D.length
      have m1 := mul_nonneg hE
        (by linarith : (0 : ℤ) ≤ ((D.sum : ℕ) : ℤ) - ((x : ℤ) + (y : ℤ)))
      have m2 := mul_nonneg hq
        (by linarith : (0 : ℤ) ≤ ((D.sum : ℕ) : ℤ) - ((D.length : ℕ) : ℤ))
      nlinarith
  · -- `D = A ++ M ++ Z` with `M` starting and ending with `0`
    obtain ⟨m0, tM, hM0, hm0⟩ := hMf
    obtain ⟨tM', m1, hM1, hm1⟩ := hMl
    have hm0' : m0 = 0 := by omega
    have hm1' : m1 = 0 := by omega
    subst hm0'
    subst hm1'
    have hfront := ChainC.front_price (bn := bn) hk hc (A := A) (rest := M ++ Z) (D := D) (x := x)
      (by rw [hD, List.append_assoc]) hA ⟨tM ++ Z, by rw [hM0]; rfl⟩ hx
    have hback := ChainC.back_price (bn := bn) hk hc (Z := Z) (rest := A ++ M) (D := D) (y := y)
      hD hZ ⟨A ++ tM', by rw [hM1, List.append_assoc]⟩ hy
    have hlenD : D.length = A.length + M.length + Z.length := by
      rw [hD]
      simp only [List.length_append]
    have hsumD : D.sum = A.sum + M.sum + Z.sum := by
      rw [hD]
      simp only [List.sum_append]
    have hlenZ : ((D.length : ℕ) : ℤ) =
        ((A.length : ℕ) : ℤ) + ((M.length : ℕ) : ℤ) + ((Z.length : ℕ) : ℤ) := by
      rw [hlenD]; push_cast; ring
    have hsumZ : ((D.sum : ℕ) : ℤ) =
        ((A.sum : ℕ) : ℤ) + ((M.sum : ℕ) : ℤ) + ((Z.sum : ℕ) : ℤ) := by
      rw [hsumD]; push_cast; ring
    have hMbound : 2 * (q : ℤ) * (M.length : ℤ) ≤
        ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * (M.sum : ℤ) +
          2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ) := by
      by_cases hpart : ∃ u ∈ M, 0 < u
      · have hsand : IsSandwiched M :=
          ⟨⟨tM, hM0⟩, ⟨tM', hM1⟩, hpart, unitRule_infix (hD ▸ hU)⟩
        exact (sandwichedBound_iff_int (by omega) M).mp (hS A M Z hD hsand)
      · have hMall : ∀ u ∈ M, u = 0 := fun u hu => by
          by_contra hne
          exact hpart ⟨u, hu, Nat.pos_of_ne_zero hne⟩
        have hrunM := hrun A M Z hD hMall
        exact (sandwichedBound_iff_int (by omega) M).mp
          (sandwichedBound_of_zeros hMall hrunM)
    rw [hlenZ, hsumZ]
    linarith

/-! ## 3. Sandwiched Window Hypothesis and Compatibility Helpers -/

/-- The sandwiched window hypothesis `H_sand(k; c, b)` with `c = cn / q`, `b = bn / q`:
every sandwiched subchain `M` of a strongly exitless path on `k` symbols satisfies
`SandwichedBound k cn bn q M`. -/
def SandwichedHStatement (k cn bn q : ℕ) : Prop :=
  ∀ (p : HPath k), p.StronglyExitless → ∀ chain : ExactWeightThreePieceChain p,
    IsSandwiched (chain.pieces.map ComponentIntervalPiece.deficit) →
    SandwichedBound k cn bn q (chain.pieces.map ComponentIntervalPiece.deficit)

/-- Any classical `HStatement` immediately implies `SandwichedHStatement`. -/
theorem sandwichedHStatement_of_hStatement {k cn bn q : ℕ} (hk : 5 ≤ k)
    (hH : HStatement k cn bn q) : SandwichedHStatement k cn bn q := by
  intro p hp chain hS
  obtain ⟨R, W, R', hM, hRne, hR'ne, hR, hR', hwin⟩ := hS.decompose
  obtain ⟨w0, tW, hW0, hw0pos⟩ := hwin.first_partial
  obtain ⟨tW', w1, hW1, hw1pos⟩ := hwin.last_partial
  have hlenR : R.length ≤ k - 3 :=
    chain_run_right_le hk hp chain [] R w0 (tW ++ R') (by rw [hM, hW0]; simp) hR hw0pos
  have hlenR' : R'.length ≤ k - 3 :=
    chain_run_left_le hk hp chain (R ++ tW') w1 R' [] (by rw [hM, hW1]; simp) hR' hw1pos
  have hW_bound : ChainC.WindowBound k cn bn q W := by
    obtain ⟨P12, P3, hpieces, hP12, -⟩ := List.map_eq_append_iff.mp hM
    obtain ⟨P1, PW, rfl, -, hPW⟩ := List.map_eq_append_iff.mp hP12
    have hne : PW ≠ [] := by
      rintro rfl
      rw [hW0] at hPW
      simp at hPW
    have h := hH p hp (subchain chain P1 PW P3 hpieces hne)
    rw [subchain_pieces, hPW] at h
    exact h hwin
  rw [hM]
  exact sandwichedBound_of_windowBound hk hR hR' hlenR hlenR' hW_bound

/-- Construct `SandwichedHStatement` from a decomposition-level certificate that receives
`R, W, R'` explicitly along with `1 ≤ R.length ≤ k - 3`, `1 ≤ R'.length ≤ k - 3`,
`ChainC.IsWindow W`, and the underlying `chain : ExactWeightThreePieceChain p`. -/
theorem sandwichedHStatement_of_bounded {k cn bn q : ℕ} (hk : 5 ≤ k)
    (hcert :
      ∀ (p : HPath k), p.StronglyExitless →
        ∀ (chain : ExactWeightThreePieceChain p) (R W R' : List ℕ),
          chain.pieces.map ComponentIntervalPiece.deficit = R ++ W ++ R' →
          1 ≤ R.length → R.length ≤ k - 3 →
          1 ≤ R'.length → R'.length ≤ k - 3 →
          (∀ u ∈ R, u = 0) → (∀ u ∈ R', u = 0) →
          ChainC.IsWindow W →
          SandwichedBound k cn bn q (R ++ W ++ R')) :
    SandwichedHStatement k cn bn q := by
  intro p hp chain hS
  obtain ⟨R, W, R', hM, hRne, hR'ne, hR, hR', hwin⟩ := hS.decompose
  obtain ⟨w0, tW, hW0, hw0pos⟩ := hwin.first_partial
  obtain ⟨tW', w1, hW1, hw1pos⟩ := hwin.last_partial
  have hlenR : R.length ≤ k - 3 :=
    chain_run_right_le hk hp chain [] R w0 (tW ++ R') (by rw [hM, hW0]; simp) hR hw0pos
  have hlenR' : R'.length ≤ k - 3 :=
    chain_run_left_le hk hp chain (R ++ tW') w1 R' [] (by rw [hM, hW1]; simp) hR' hw1pos
  have hRpos : 1 ≤ R.length := List.length_pos_iff.mpr hRne
  have hR'pos : 1 ≤ R'.length := List.length_pos_iff.mpr hR'ne
  rw [hM]
  exact hcert p hp chain R W R' hM hRpos hlenR hR'pos hlenR' hR hR' hwin

/-- Construct `SandwichedHStatement` from a purely combinatorial list-level certificate on
`R ++ W ++ R'` (zero path geometry needed). -/
theorem sandwichedHStatement_of_list_bound {k cn bn q : ℕ} (hk : 5 ≤ k)
    (hcert :
      ∀ (R W R' : List ℕ),
        1 ≤ R.length → R.length ≤ k - 3 →
        1 ≤ R'.length → R'.length ≤ k - 3 →
        (∀ u ∈ R, u = 0) → (∀ u ∈ R', u = 0) →
        ChainC.IsWindow W →
        SandwichedBound k cn bn q (R ++ W ++ R')) :
    SandwichedHStatement k cn bn q :=
  sandwichedHStatement_of_bounded hk
    (fun _ _ _ R W R' _ hR1 hR2 hR'1 hR'2 hzR hzR' hwin =>
      hcert R W R' hR1 hR2 hR'1 hR'2 hzR hzR' hwin)

/-! ## 4. Chain & Component Capacity under `SandwichedHStatement` -/

/-- `(C-chain)` for actual chains under `SandwichedHStatement`, multiplied by `2 q`. -/
theorem chain_capacity_sandwiched_C {k cn bn q : ℕ} {p : HPath k}
    (hk : 5 ≤ k) (hc : cn ≤ q * (k - 5))
    (hH : SandwichedHStatement k cn bn q) (hp : p.StronglyExitless)
    (chain : ExactWeightThreePieceChain p) :
    4 * (q : ℤ) * (chain.pieces.length : ℤ) ≤
      2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) +
        (chainFirstPriceC cn bn q chain + chainLastPriceC cn bn q chain) := by
  have hx : ∃ t, chain.pieces.map ComponentIntervalPiece.deficit =
      firstNatValue ComponentIntervalPiece.deficit chain.pieces :: t := by
    obtain ⟨px, rest, hpieces⟩ := List.exists_cons_of_ne_nil chain.nonempty
    rw [hpieces]
    exact ⟨rest.map ComponentIntervalPiece.deficit, rfl⟩
  have hy : ∃ t, chain.pieces.map ComponentIntervalPiece.deficit =
      t ++ [lastNatValue ComponentIntervalPiece.deficit chain.pieces] := by
    have hrevne : chain.pieces.reverse ≠ [] := by simpa using chain.nonempty
    obtain ⟨py, rest, hrev⟩ := List.exists_cons_of_ne_nil hrevne
    have hpieces : chain.pieces = rest.reverse ++ [py] := by
      have h' := congrArg List.reverse hrev
      simpa using h'
    refine ⟨rest.reverse.map ComponentIntervalPiece.deficit, ?_⟩
    unfold lastNatValue
    rw [hrev, hpieces]
    simp [firstNatValue]
  have hS : ∀ L1 M L2 : List ℕ,
      chain.pieces.map ComponentIntervalPiece.deficit = L1 ++ M ++ L2 → IsSandwiched M →
      SandwichedBound k cn bn q M := by
    intro L1 M L2 hD hsand
    obtain ⟨P12, P3, hpieces, hP12, -⟩ := List.map_eq_append_iff.mp hD
    obtain ⟨P1, PM, rfl, -, hPM⟩ := List.map_eq_append_iff.mp hP12
    have hne : PM ≠ [] := by
      rintro rfl
      obtain ⟨rest, hM0⟩ := hsand.first_zero
      rw [hM0] at hPM
      simp at hPM
    have h := hH p hp (subchain chain P1 PM P3 hpieces hne)
    rw [subchain_pieces, hPM] at h
    exact h hsand
  have h := chain_capacity_sandwiched_list (bn := bn) hk hc hx hy
    (chain_run_le hk hp chain) (chain_unitRule (by omega) hp chain) hS
  rw [List.length_map] at h
  unfold chainFirstPriceC chainLastPriceC pieceListTotalDeficit
  linarith

/-- Component capacity under `SandwichedHStatement`, with seams of weight `≥ 4`. -/
theorem component_capacity_sandwiched_C_cuts {k cn bn q : ℕ} {p : HPath k}
    (hk : 5 ≤ k) (hc : cn ≤ q * (k - 5))
    (hH : SandwichedHStatement k cn bn q) (hp : p.StronglyExitless) :
    4 * (q : ℤ) * (componentPieceCount p : ℤ) ≤
      2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * (componentPieceDeficit p : ℤ) +
        2 * ((2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ)) *
          ((componentPositiveSeams p).card : ℤ)) +
        tailPriceC cn bn q p (by omega) hp + headPriceC cn bn q p (by omega) hp := by
  classical
  obtain ⟨chains, hflatten, hlength⟩ :=
    exists_componentExactWeightThreeChainPartition p (by omega) hp
  have hne : chains ≠ [] := by
    intro h
    rw [h] at hlength
    simp at hlength
  have hlocal : ∀ chain ∈ chains,
      4 * (q : ℤ) * ((chain.pieces.length : ℕ) : ℤ) ≤
        2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) *
            ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) +
          (chainFirstPriceC cn bn q chain + chainLastPriceC cn bn q chain) :=
    fun chain _ => chain_capacity_sandwiched_C hk hc hH hp chain
  have hsum := list_sum_capacity_int (4 * (q : ℤ))
    (2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ))) chains
    (fun chain => chain.pieces.length)
    (fun chain => pieceListTotalDeficit chain.pieces)
    (fun chain => chainFirstPriceC cn bn q chain + chainLastPriceC cn bn q chain) hlocal
  have hr := exactWeightThreeChainPartition_pieceCount_sum p (by omega) hp chains hflatten
  have hΔ := exactWeightThreeChainPartition_totalDeficit_sum (by omega : 4 ≤ k) hp chains
    hflatten
  rw [hr, hΔ] at hsum
  have hends := sum_two_ends_le_int (chainFirstPriceC (p := p) cn bn q)
    (chainLastPriceC (p := p) cn bn q) (2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ))
    (fun _ => ChainC.priceC_le hk hc _ _) (fun _ => ChainC.priceC_le hk hc _ _) chains hne
  have hlenle : ∀ chain ∈ chains, chain.pieces.length ≤ componentPieceCount p := by
    intro chain hmem
    rw [← hr]
    exact le_sum_of_mem_nat _ _
      (List.mem_map_of_mem (f := fun chain : ExactWeightThreePieceChain p =>
        chain.pieces.length) hmem)
  have hfirst : firstZ (chainFirstPriceC cn bn q) chains ≤ tailPriceC cn bn q p (by omega) hp := by
    unfold tailPriceC
    rw [← hflatten]
    cases hch : chains with
    | nil => exact absurd hch hne
    | cons Q rest =>
      rw [List.map_cons, firstNatValue_flatten_cons _ _ _ Q.nonempty]
      exact ChainC.priceC_mono _ (hlenle Q (by rw [hch]; exact List.mem_cons_self))
  have hlast : lastZ (chainLastPriceC cn bn q) chains ≤ headPriceC cn bn q p (by omega) hp := by
    unfold headPriceC
    rw [← hflatten]
    unfold lastZ
    cases hch : chains.reverse with
    | nil =>
      exfalso
      apply hne
      simpa using hch
    | cons Q rest =>
      have hQmem : Q ∈ chains := by
        have : Q ∈ chains.reverse := by rw [hch]; exact List.mem_cons_self
        simpa using this
      have hrev : (chains.map ExactWeightThreePieceChain.pieces).reverse =
          Q.pieces :: rest.map ExactWeightThreePieceChain.pieces := by
        rw [← List.map_reverse, hch, List.map_cons]
      have hflat := lastNatValue_flatten_of_reverse_cons ComponentIntervalPiece.deficit
        (chains.map ExactWeightThreePieceChain.pieces) Q.pieces _ Q.nonempty hrev
      rw [hflat]
      exact ChainC.priceC_mono _ (hlenle Q hQmem)
  have hlenZ : ((chains.length : ℕ) : ℤ) = ((componentPositiveSeams p).card : ℤ) + 1 := by
    rw [hlength]
    push_cast
    ring
  rw [hlenZ] at hends
  linarith

/-- Component capacity under `SandwichedHStatement`, with seam residual `x(p)`. -/
theorem component_capacity_sandwiched_C {k cn bn q : ℕ} {p : HPath k}
    (hk : 5 ≤ k) (hc : cn ≤ q * (k - 5))
    (hH : SandwichedHStatement k cn bn q) (hp : p.StronglyExitless) :
    4 * (q : ℤ) * (componentPieceCount p : ℤ) ≤
      2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * (componentPieceDeficit p : ℤ) +
        2 * ((2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ)) * (componentSeamResidual p : ℤ)) +
        tailPriceC cn bn q p (by omega) hp + headPriceC cn bn q p (by omega) hp := by
  have h := component_capacity_sandwiched_C_cuts (bn := bn) hk hc hH hp
  have hle : ((componentPositiveSeams p).card : ℤ) ≤ (componentSeamResidual p : ℤ) := by
    exact_mod_cast componentPositiveSeams_card_le_residual (p := p)
  have hM : (0 : ℤ) ≤ 2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ) := by
    have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg _
    have hb : (0 : ℤ) ≤ (bn : ℤ) := Int.natCast_nonneg _
    have hK : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have := mul_nonneg hq (by linarith : (0 : ℤ) ≤ (k : ℤ) - 2)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle hM
  linarith

/-! ## 5. Clean-Room `TheoremCCore` / `TheoremC` / `TheoremCWords` / `Almanac` Bridge -/

set_option maxHeartbeats 1600000 in
/-- **Theorem C (sandwiched)** for a `σ²`-reduced Hamiltonian path. -/
theorem reduced_pathwise_sandwiched_C_of {k cn bn q : ℕ} {P : HPath k}
    (hk : 5 ≤ k) (hcond : ConditionsC k cn bn q)
    (hH : SandwichedHStatement k cn bn q) (hP : P.IsHamiltonian) (hred : Sigma2Reduced P) :
    2 * q * (k - 2).factorial + piC k cn q * hpv k ≤
      piC k cn q * (P.wtP + k) + (2 * q * (k - 2) + bn) := by
  have hk2 : 2 ≤ k := by omega
  have hc := hcond.slope (by omega)
  have hw : ∀ C : ActualComponent P, (actualGeom hP C).WeightEquations k :=
    fun C => actualComponentGeometry_weightEquations hP (by omega) C
  have hsumT : ∑ C : ActualComponent P, (actualGeom hP C).t = ((k - 1).factorial : ℤ) :=
    sum_actual_component_t hP hk2
  have hsumP : ∑ C : ActualComponent P, (actualGeom hP C).pValue =
      (actualBaseline P : ℤ) + 1 + (actualMu (distinguishedComponent hP hk2) : ℤ) :=
    sum_actual_component_pValue hP hk2
  obtain ⟨Rz, hRz⟩ : ∃ Rz : ℤ, Rz = ∑ C : ActualComponent P, (actualGeom hP C).r := ⟨_, rfl⟩
  obtain ⟨Xz, hXz⟩ : ∃ Xz : ℤ, Xz = ∑ C : ActualComponent P, (actualGeom hP C).x := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ Dz : ℤ, Dz = ∑ C : ActualComponent P, (actualGeom hP C).Delta :=
    ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ Gz : ℤ, Gz = ∑ C : ActualComponent P, ((actualGeom hP C).mu - 2) :=
    ⟨_, rfl⟩
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℤ, Kt = ∑ C : ActualComponent P, tailPC cn bn q hk hP C :=
    ⟨_, rfl⟩
  obtain ⟨Kh, hKh⟩ : ∃ Kh : ℤ, Kh = ∑ C : ActualComponent P, headPC cn bn q hk hP C :=
    ⟨_, rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ gs : ℤ, gs = ∑ C : ActualComponent P, ((gap hk hP C : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  have hF1 : ((k - 1).factorial : ℤ) = ((k : ℤ) - 1) * Rz - Dz := by
    rw [← hsumT, hRz, hDz, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun C _ => (hw C).1)
  have hF2 : (actualBaseline P : ℤ) + 1 + (actualMu (distinguishedComponent hP hk2) : ℤ) =
      ((k : ℤ) + 1) * ((k - 1).factorial : ℤ) + Rz + Xz + Gz := by
    rw [← hsumP, ← hsumT, hRz, hXz, hGz, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    rw [(hw C).2]
    ring
  have hmu : ∀ C : ActualComponent P, (actualGeom hP C).mu = (compMinto (F P) C.1 : ℤ) := by
    intro C
    show ((actualComponentPath hP C).minto : ℤ) = _
    rw [actualComponentPath_minto hP C]
  have hterm : ∀ C : ActualComponent P, (actualGeom hP C).mu - 2 = ((gap hk hP C : ℕ) : ℤ) +
      (if C = actualRootComponent hP hk2 then
        (compMinto (F P) (actualRootComponent hP hk2).1 : ℤ) - 2 else 0) := by
    intro C
    rw [hmu C]
    by_cases hC : C = actualRootComponent hP hk2
    · have hg : gap hk hP C = 0 := by unfold gap; rw [ite_eq_left hC]
      rw [ite_eq_left hC, hg, hC]; simp
    · have h2 := two_le_minto_of_ne_root hk hP hC
      have hg : gap hk hP C = compMinto (F P) C.1 - 2 := by unfold gap; rw [ite_eq_right hC]
      rw [ite_eq_right hC, hg, Nat.cast_sub h2]; simp
  have hGap : Gz = gs + ((compMinto (F P) (actualRootComponent hP hk2).1 : ℤ) - 2) := by
    rw [hGz, hgs, Finset.sum_congr rfl (fun C _ => hterm C), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (actualRootComponent hP hk2)
        (fun _ => (compMinto (F P) (actualRootComponent hP hk2).1 : ℤ) - 2)]
    simp
  have hroot_le := actualMu_le_distinguished hP hk2 (actualRootComponent hP hk2)
  have hmur : (actualMu (actualRootComponent hP hk2) : ℤ) =
      (compMinto (F P) (actualRootComponent hP hk2).1 : ℤ) := rfl
  have hbud : (actualBaseline P : ℤ) + ((actualMu (distinguishedComponent hP hk2) : ℤ) -
      (actualMu (actualRootComponent hP hk2) : ℤ)) + (actualTerminalIndicatorCore P : ℤ) +
      (actualChainCostSumCore hP hk2 : ℤ) ≤ (P.wtP : ℤ) := by
    have h := actualBaseline_add_actualPathPaymentCore_le hP hk2
    unfold actualPathPaymentCore actualRootGap at h
    have h' : ((actualBaseline P + (actualMu (distinguishedComponent hP hk2) -
        actualMu (actualRootComponent hP hk2) + actualTerminalIndicatorCore P +
        actualChainCostSumCore hP hk2) : ℕ) : ℤ) ≤ (P.wtP : ℤ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hroot_le] at h'
    linarith
  have hcapC : ∀ C : ActualComponent P, 4 * (q : ℤ) * (actualGeom hP C).r ≤
      2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * (actualGeom hP C).Delta +
        2 * ((2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ)) * (actualGeom hP C).x) +
        tailPC cn bn q hk hP C + headPC cn bn q hk hP C := fun C =>
    component_capacity_sandwiched_C (bn := bn) hk hc hH
      (actualComponentPath_stronglyExitless hP hk2 C)
  have hcap : 4 * (q : ℤ) * Rz ≤ 2 * ((q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ)) * Dz +
      2 * ((2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ)) * Xz) + Kt + Kh := by
    have h := Finset.sum_le_sum (fun (C : ActualComponent P) (_ : C ∈ Finset.univ) => hcapC C)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [hRz, hDz, hXz, hKt, hKh]
    exact h
  have hJ : Kt + Kh ≤ 2 * (2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ)) +
      2 * ((piC k cn q : ℕ) : ℤ) * ((actualChainCostSumCore hP hk2 : ℤ) + gs) := by
    have h := sum_prices_le_C hk hcond hP hred
    rw [hKt, hKh, hgs]
    exact h
  have hX0 : 0 ≤ Xz := by
    rw [hXz]
    exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hI0 : (0 : ℤ) ≤ (actualTerminalIndicatorCore P : ℤ) := Int.natCast_nonneg _
  have hf1 : ((k - 1).factorial : ℤ) = ((k : ℤ) - 1) * ((k - 2).factorial : ℤ) := by
    have h := Nat.mul_factorial_pred (n := k - 1) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at h
    rw [← h]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hf0 : (k.factorial : ℤ) = (k : ℤ) * ((k - 1).factorial : ℤ) := by
    have h := Nat.mul_factorial_pred (n := k) (by omega)
    rw [← h]
    push_cast
    ring
  have hH' : (hpv k : ℤ) = (k : ℤ) * (((k : ℤ) - 1) * ((k - 2).factorial : ℤ)) +
      ((k : ℤ) - 1) * ((k - 2).factorial : ℤ) + ((k - 2).factorial : ℤ) + (k : ℤ) - 3 := by
    have h : hpv k + 3 = k.factorial + (k - 1).factorial + (k - 2).factorial + k := by
      unfold hpv; omega
    have h' : ((hpv k + 3 : ℕ) : ℤ) =
        ((k.factorial + (k - 1).factorial + (k - 2).factorial + k : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    rw [hf0, hf1] at h'
    linarith
  have hMle := hcond.full_end_le_cast hk
  have hPiEq := hcond.piC_cast hk
  have hPi0 : (0 : ℤ) ≤ ((piC k cn q : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [hf1] at hF1 hF2
  rw [hGap] at hF2
  rw [hmur] at hbud
  have hm : Rz - ((k - 2).factorial : ℤ) + Xz + gs + (actualChainCostSumCore hP hk2 : ℤ) ≤
      (P.wtP : ℤ) + (k : ℤ) - (hpv k : ℤ) := by
    rw [hH']
    linarith
  obtain ⟨Pi, hPi⟩ : ∃ Pi : ℤ, Pi = ((piC k cn q : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = 2 * (q : ℤ) * ((k : ℤ) - 2) + (bn : ℤ) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℤ, Kc = (q : ℤ) * ((k : ℤ) - 3) - (cn : ℤ) := ⟨_, rfl⟩
  rw [← hPi] at hJ hMle hPiEq hPi0
  rw [← hM] at hJ hMle hcap
  rw [← hKc] at hcap
  have hDz' : Dz = ((k : ℤ) - 1) * (Rz - ((k - 2).factorial : ℤ)) := by linarith
  have hKD : Kc * Dz = (Pi + 2 * (q : ℤ)) * (Rz - ((k - 2).factorial : ℤ)) := by
    rw [hDz', hPiEq, hKc]; ring
  have hMX : M * Xz ≤ Pi * Xz := mul_le_mul_of_nonneg_right hMle hX0
  have hPm := mul_le_mul_of_nonneg_left hm hPi0
  have hZ : 2 * (q : ℤ) * ((k - 2).factorial : ℤ) + Pi * (hpv k : ℤ) ≤
      Pi * ((P.wtP : ℤ) + (k : ℤ)) + M := by
    nlinarith
  have hgoal : ((2 * q * (k - 2).factorial + piC k cn q * hpv k : ℕ) : ℤ) ≤
      ((piC k cn q * (P.wtP + k) + (2 * q * (k - 2) + bn) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hk2]
    rw [← hPi, ← hM]
    linarith
  exact_mod_cast hgoal

/-- **Theorem C (sandwiched)** for every Hamiltonian path. -/
theorem pathwise_sandwiched_C_of {k cn bn q : ℕ} (hk : 5 ≤ k) (hcond : ConditionsC k cn bn q)
    (hH : SandwichedHStatement k cn bn q) {P : HPath k} (hP : P.IsHamiltonian) :
    2 * q * (k - 2).factorial + piC k cn q * hpv k ≤
      piC k cn q * (P.wtP + k) + (2 * q * (k - 2) + bn) := by
  obtain ⟨Q, hQ, hred, hwt⟩ := sigma2_reduced_normal_form (by omega : 3 ≤ k) hP
  have h := reduced_pathwise_sandwiched_C_of hk hcond hH hQ hred
  have hmono := Nat.mul_le_mul_left (piC k cn q) (Nat.add_le_add_right hwt k)
  omega

/-- **Theorem C (sandwiched)** for every Hamiltonian path, with ceiling `boundC`. -/
theorem boundC_le_pathwise_sandwiched_of {k cn bn q : ℕ}
    (hk : 5 ≤ k) (hcond : ConditionsC k cn bn q)
    (hH : SandwichedHStatement k cn bn q) {P : HPath k} (hP : P.IsHamiltonian) :
    boundC k cn bn q ≤ P.wtP + k :=
  boundC_le_of_pathwise (hcond.piC_pos hk) (hcond.full_end_le_factorial hk)
    (pathwise_sandwiched_C_of hk hcond hH hP)

/-- **Theorem C (sandwiched)** for `Hunter.Ssuper k`. -/
theorem superperm_boundC_sandwiched {k cn bn q : ℕ}
    (hk : 5 ≤ k) (hcond : ConditionsC k cn bn q)
    (hH : SandwichedHStatement k cn bn q) : boundC k cn bn q ≤ Hunter.Ssuper k :=
  ssuper_ge_of_pathwise (by omega) (fun _ hP => boundC_le_pathwise_sandwiched_of hk hcond hH hP)

/-- **Theorem C (sandwiched)** for covering words `List (Fin k)`. -/
theorem covers_length_ge_boundC_sandwiched {k cn bn q : ℕ}
    (hk : 5 ≤ k) (hcond : ConditionsC k cn bn q)
    (hH : SandwichedHStatement k cn bn q) :
    ∀ w : List (Fin k), Covers w → boundC k cn bn q ≤ w.length :=
  (hunter_le_ssuper_iff (by omega)).mp (superperm_boundC_sandwiched hk hcond hH)

/-- **Theorem C (sandwiched)** for canonical `Almanac.IsSuperpermutation n w`. -/
theorem almanac_length_ge_boundC_sandwiched {n cn bn q : ℕ}
    (hn : 5 ≤ n) (hcond : ConditionsC n cn bn q)
    (hH : SandwichedHStatement n cn bn q) :
    ∀ w : Almanac.Word n, Almanac.IsSuperpermutation n w → boundC n cn bn q ≤ w.length := by
  intro w hw
  exact covers_length_ge_boundC_sandwiched hn hcond hH w (by
    intro p hlen hnd
    obtain ⟨u, v, huv⟩ := hw p hnd hlen
    exact ⟨u, v, huv.symm⟩)

end Superperm.Asymptotic.SandwichedCapacity

#print axioms Superperm.Asymptotic.SandwichedCapacity.chain_capacity_sandwiched_list
#print axioms Superperm.Asymptotic.SandwichedCapacity.sandwichedHStatement_of_hStatement
#print axioms Superperm.Asymptotic.SandwichedCapacity.chain_capacity_sandwiched_C
#print axioms Superperm.Asymptotic.SandwichedCapacity.component_capacity_sandwiched_C
#print axioms Superperm.Asymptotic.SandwichedCapacity.superperm_boundC_sandwiched
#print axioms Superperm.Asymptotic.SandwichedCapacity.covers_length_ge_boundC_sandwiched
#print axioms Superperm.Asymptotic.SandwichedCapacity.almanac_length_ge_boundC_sandwiched
