import AlmanacDefs
import LowerBounds.TheoremCWords
import LowerBounds.SBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-Kernel Theorem D Sandwiched-Capacity Bridge for `n = 8` (`S(8) ≥ 46134`)

Builds the clean-room `Theorem D` sandwiched-capacity bridge at `k = 8`, proving
`Almanac.LowerBoundAt 8 46134` directly from two `IsModelChain 8` sandwiched-block
hypotheses (eliminating both `cond_ii` and `cond_iii` of `ConditionsC`):

1. `N8SandwichedBlock`, `N8SandwichedLine1Zone`, `N8SandwichedLine2Opt` (the shared
   interface matching the sandwiched DP / certificate modules).
2. `TheoremDParams` and `chain_capacity_D_list`: for any `(a, b, c)` with
   `0 < a`, `a ≤ b`, `6 * a ≤ c`, `6 * b ≤ c + a`, and `c + 2 * a ≤ 8 * b`
   (holding for `(4, 9, 56)`, `(21, 47, 321)`, and `(17, 38, 264)`), proves
   `2 * a * |D| ≤ 2 * b * ΣD + chainPriceD a b c x + chainPriceD a b c y`
   using only `∀ d ∈ D, d ≤ 6`, the run bounds `≤ 6` / `≤ 5`, `UnitRule`, and the
   sandwiched bound on `R ++ W ++ R'`.
3. `compTailPriceD` / `compHeadPriceD`, `component_capacity_D_cuts`, `lemma_ZD_8`,
   `junction_unpaid_le_D`, and `sum_prices_le_D_refined`: preserves the exact
   `2 * c * (cost + gap)` paid-junction bound (no `cond_iii`) and exact negative
   unpaid-junction credit (`≤ -10` for `(4, 9, 56)`).
4. `exists_three_sandwiched_of_p2`: at `p = Xz + gs + cs = 2` with `P.wtP + 8 ≤ 46133`,
   the doubled Line-1 slack is `4 < 10`, forcing `Rz = 766`, `Dz = 322`, zero unpaid
   `μ = 2` junctions, and exactly `3` chains across all components, every one of which
   is a genuine `N8SandwichedBlock`.
5. `lower_eight_46134_of_sandwiched_lines` (main), plus backup compatibility theorems
   `lower_eight_46134_of_sandwiched_lines_halfar` (`(17, 38, 264)` + `109 ≤ d` zone) and
   `lower_eight_46134_of_sandwiched_lines_opt_halfar` (`(21, 47, 321)` + `108 ≤ d` zone).
-/

namespace Superperm.SmallN.N8TheoremDBridge

open Hunter PreimageChain SuperpermLowerBounds SuperpermutationBounds
open scoped BigOperators Classical

/-! ## 1. Shared Predicate Interface and Backup Compatibility Predicates -/

def N8SandwichedBlock (L : List (List (Vtx 8))) (R W R' : List ℕ) : Prop :=
  IsModelChain 8 L ∧
  (∃ pre post, modelDeficits 8 L = pre ++ (R ++ W ++ R') ++ post) ∧
  1 ≤ R.length ∧ R.length ≤ 5 ∧
  1 ≤ R'.length ∧ R'.length ≤ 5 ∧
  (∀ z ∈ R, z = 0) ∧
  (∀ z ∈ R', z = 0) ∧
  ChainC.UnitRule (R ++ W ++ R') ∧
  (∀ pre' y Z post', modelDeficits 8 L = pre' ++ y :: Z ++ post' →
    (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5) ∧
  ChainC.IsWindow W

def N8SandwichedLine1Zone : Prop :=
  ∀ L R W R', N8SandwichedBlock L R W R' →
    let M := R ++ W ++ R'
    4 * M.length ≤ 9 * M.sum + 56 ∧
    (105 ≤ M.sum → 4 * M.length ≤ 9 * M.sum + 54) ∧
    (111 ≤ M.sum → 4 * M.length ≤ 9 * M.sum + 53)

def N8SandwichedLine2Opt : Prop :=
  ∀ L R W R', N8SandwichedBlock L R W R' →
    let M := R ++ W ++ R'
    21 * M.length ≤ 47 * M.sum + 321

/-- General linear sandwiched bound `a * |M| ≤ b * ΣM + c` for `k = 8`. -/
def N8SandwichedLinear (a b c : ℕ) : Prop :=
  ∀ L R W R', N8SandwichedBlock L R W R' →
    let M := R ++ W ++ R'
    a * M.length ≤ b * M.sum + c

/-- Backup Line 2 (Halfar): `17 * |M| ≤ 38 * ΣM + 264`. -/
def N8SandwichedLine2Halfar : Prop :=
  N8SandwichedLinear 17 38 264

/-- Backup Halfar tight zone for `p = 2`. -/
def N8SandwichedZoneHalfar : Prop :=
  ∀ L R W R', N8SandwichedBlock L R W R' →
    let M := R ++ W ++ R'
    109 ≤ M.sum → 9 * M.sum + 54 ≤ 4 * M.length → 17 * M.length ≤ 38 * M.sum + 257

/-- Backup Halfar-style tight zone paired with `N8SandwichedLine2Opt` (`21 * r ≤ 47 * d + 321`). -/
def N8SandwichedZoneOptHalfar : Prop :=
  ∀ L R W R', N8SandwichedBlock L R W R' →
    let M := R ++ W ++ R'
    108 ≤ M.sum → 9 * M.sum + 54 ≤ 4 * M.length → 21 * M.length ≤ 47 * M.sum + 311

theorem N8SandwichedLine1Zone.toLinear (h : N8SandwichedLine1Zone) :
    N8SandwichedLinear 4 9 56 :=
  fun L R W R' hB => (h L R W R' hB).1

theorem N8SandwichedLine2Opt.toLinear (h : N8SandwichedLine2Opt) :
    N8SandwichedLinear 21 47 321 := h

/-! ## 2. Theorem D Parameters and List-Level Chain Capacity -/

/-- Admissible linear parameters `(a, b, c)` for Theorem D at `k = 8` (no `cond_ii` or
`cond_iii` needed). -/
structure TheoremDParams (a b c : ℕ) : Prop where
  a_pos : 0 < a
  a_le_b : a ≤ b
  six_a_le_c : 6 * a ≤ c
  six_b_le_c_add_a : 6 * b ≤ c + a
  c_add_two_a_le_eight_b : c + 2 * a ≤ 8 * b

theorem theoremDParams_line1 : TheoremDParams 4 9 56 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem theoremDParams_line2_opt : TheoremDParams 21 47 321 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem theoremDParams_line2_halfar : TheoremDParams 17 38 264 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- End price of a piece of deficit `dd` in a chain under Theorem D parameters `(a, b, c)`. -/
def chainPriceD (a b c dd : ℕ) : ℤ :=
  if dd = 0 then (c : ℤ) else (c : ℤ) + 2 * (a : ℤ) - 2 * (b : ℤ) * (dd : ℤ)

theorem chainPriceD_zero (a b c : ℕ) : chainPriceD a b c 0 = (c : ℤ) := by
  unfold chainPriceD
  rw [ite_eq_left rfl]

theorem chainPriceD_pos (a b c : ℕ) {dd : ℕ} (hdd : 0 < dd) :
    chainPriceD a b c dd = (c : ℤ) + 2 * (a : ℤ) - 2 * (b : ℤ) * (dd : ℤ) := by
  unfold chainPriceD
  rw [ite_eq_right (by omega)]

theorem chainPriceD_le {a b c : ℕ} (hp : TheoremDParams a b c) (dd : ℕ) :
    chainPriceD a b c dd ≤ (c : ℤ) := by
  by_cases h0 : dd = 0
  · subst h0
    rw [chainPriceD_zero]
  · rw [chainPriceD_pos a b c (Nat.pos_of_ne_zero h0)]
    have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hp.a_le_b
    have hdd : (1 : ℤ) ≤ (dd : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    nlinarith

theorem chainPriceD_le_of_pos {a b c : ℕ} {dd : ℕ} (hdd : 0 < dd) :
    chainPriceD a b c dd ≤ (c : ℤ) - 2 * ((b : ℤ) - (a : ℤ)) := by
  rw [chainPriceD_pos a b c hdd]
  have hd : (1 : ℤ) ≤ (dd : ℤ) := by exact_mod_cast hdd
  have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  nlinarith

theorem unitRule_infix {L1 M L2 : List ℕ} (hU : ChainC.UnitRule (L1 ++ M ++ L2)) :
    ChainC.UnitRule M := by
  intro A B z hM
  apply hU (L1 ++ A) (B ++ L2) z
  rw [hM]
  simp [List.append_assoc]

/-- Leading partial pieces before the first full piece absorb the front price. -/
theorem front_price_D {a b c : ℕ} (hp : TheoremDParams a b c) {A rest D : List ℕ} {x : ℕ}
    (hD : D = A ++ rest) (hA : ∀ u ∈ A, 0 < u) (hrest : ∃ t, rest = 0 :: t)
    (hx : ∃ t, D = x :: t) :
    2 * (a : ℤ) * (A.length : ℤ) + (c : ℤ) ≤
      2 * (b : ℤ) * (A.sum : ℤ) + chainPriceD a b c x := by
  obtain ⟨t, rfl⟩ := hrest
  obtain ⟨tx, hx⟩ := hx
  cases A with
  | nil =>
    have hx0 : x = 0 := by
      rw [hD] at hx
      exact ((List.cons.inj hx).1).symm
    subst hx0
    rw [chainPriceD_zero]
    simp
  | cons a0 A' =>
    have hxa : x = a0 := by
      rw [hD] at hx
      exact ((List.cons.inj hx).1).symm
    subst hxa
    have hxpos : 0 < x := hA x List.mem_cons_self
    rw [chainPriceD_pos a b c hxpos]
    have hsum : A'.length ≤ A'.sum :=
      ChainC.length_le_sum_of_pos A' (fun u hu => hA u (List.mem_cons_of_mem x hu))
    have hsumZ : (A'.length : ℤ) ≤ (A'.sum : ℤ) := by exact_mod_cast hsum
    have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hp.a_le_b
    have hA'0 : (0 : ℤ) ≤ (A'.length : ℤ) := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg _
    simp only [List.length_cons, List.sum_cons]
    push_cast
    nlinarith

/-- Trailing partial pieces after the last full piece absorb the back price. -/
theorem back_price_D {a b c : ℕ} (hp : TheoremDParams a b c) {Z rest D : List ℕ} {y : ℕ}
    (hD : D = rest ++ Z) (hZ : ∀ u ∈ Z, 0 < u) (hrest : ∃ t, rest = t ++ [0])
    (hy : ∃ t, D = t ++ [y]) :
    2 * (a : ℤ) * (Z.length : ℤ) + (c : ℤ) ≤
      2 * (b : ℤ) * (Z.sum : ℤ) + chainPriceD a b c y := by
  obtain ⟨t, rfl⟩ := hrest
  obtain ⟨ty, hy⟩ := hy
  rcases ChainC.nil_or_concat Z with rfl | ⟨Z', z, rfl⟩
  · have hy0 : y = 0 := by
      rw [hD, List.append_nil] at hy
      exact (ChainC.last_eq_of_concat_eq hy).symm
    subst hy0
    rw [chainPriceD_zero]
    simp
  · have hyz : y = z := by
      rw [hD, ← List.append_assoc] at hy
      exact (ChainC.last_eq_of_concat_eq hy).symm
    subst hyz
    have hypos : 0 < y := hZ y (by simp)
    rw [chainPriceD_pos a b c hypos]
    have hsum : Z'.length ≤ Z'.sum :=
      ChainC.length_le_sum_of_pos Z' (fun u hu => hZ u (by simp [hu]))
    have hsumZ : (Z'.length : ℤ) ≤ (Z'.sum : ℤ) := by exact_mod_cast hsum
    have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hp.a_le_b
    have hZ'0 : (0 : ℤ) ≤ (Z'.length : ℤ) := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg _
    simp only [List.length_append, List.length_cons, List.length_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    push_cast
    nlinarith

/-- List-level Theorem D chain capacity at `k = 8`. -/
theorem chain_capacity_D_list {a b c : ℕ} (hp : TheoremDParams a b c)
    {D : List ℕ} {x y : ℕ} (hx : ∃ t, D = x :: t) (hy : ∃ t, D = t ++ [y])
    (hle6 : ∀ d ∈ D, d ≤ 6)
    (hrun : ∀ L1 R L2 : List ℕ, D = L1 ++ R ++ L2 → (∀ u ∈ R, u = 0) → R.length ≤ 6)
    (hrunR : ∀ (L1 R : List ℕ) (z : ℕ) (L2 : List ℕ), D = L1 ++ R ++ z :: L2 →
      (∀ u ∈ R, u = 0) → 0 < z → R.length ≤ 5)
    (hrunL : ∀ (L1 : List ℕ) (z : ℕ) (R L2 : List ℕ), D = L1 ++ z :: R ++ L2 →
      (∀ u ∈ R, u = 0) → 0 < z → R.length ≤ 5)
    (hU : ChainC.UnitRule D)
    (hSand : ∀ pre R W R' post : List ℕ,
      D = pre ++ (R ++ W ++ R') ++ post →
      1 ≤ R.length → R.length ≤ 5 →
      1 ≤ R'.length → R'.length ≤ 5 →
      (∀ z ∈ R, z = 0) → (∀ z ∈ R', z = 0) →
      ChainC.UnitRule (R ++ W ++ R') →
      ChainC.IsWindow W →
      a * (R ++ W ++ R').length ≤ b * (R ++ W ++ R').sum + c) :
    2 * (a : ℤ) * (D.length : ℤ) ≤
      2 * (b : ℤ) * (D.sum : ℤ) + chainPriceD a b c x + chainPriceD a b c y := by
  have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hp.a_le_b
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  rcases ChainC.trim (fun z => 0 < z) D with hall | ⟨A, M, Z, hD, hA, hZ, hMf, hMl⟩
  · -- All-partial chain
    obtain ⟨tx, hDx⟩ := hx
    obtain ⟨ty, hDy⟩ := hy
    have hxpos : 0 < x := hall x (by rw [hDx]; exact List.mem_cons_self)
    have hypos : 0 < y := hall y (by rw [hDy]; simp)
    rw [chainPriceD_pos a b c hxpos, chainPriceD_pos a b c hypos]
    rcases ChainC.nil_or_concat tx with rfl | ⟨mid, y', rfl⟩
    · -- `D = [x]` (single partial piece with `1 ≤ x ≤ 6`)
      have hyx : x = y := by
        rw [hDx] at hDy
        have h1 : ([] : List ℕ) ++ [x] = ty ++ [y] := by simpa using hDy
        exact ChainC.last_eq_of_concat_eq h1
      subst hyx
      have hx6 : x ≤ 6 := hle6 x (by rw [hDx]; exact List.mem_cons_self)
      have h6b : 6 * (b : ℤ) ≤ (c : ℤ) + (a : ℤ) := by exact_mod_cast hp.six_b_le_c_add_a
      have hx6Z : (x : ℤ) ≤ 6 := by exact_mod_cast hx6
      rw [hDx]
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
      push_cast
      nlinarith
    · -- `D = x :: mid ++ [y]` (`r ≥ 2`)
      have hyy : y' = y := by
        rw [hDx] at hDy
        have h1 : (x :: mid) ++ [y'] = ty ++ [y] := by simpa using hDy
        exact ChainC.last_eq_of_concat_eq h1
      subst hyy
      have hmid_pos : ∀ u ∈ mid, 0 < u := fun u hu =>
        hall u (by rw [hDx]; exact List.mem_cons_of_mem x (List.mem_append_left [y'] hu))
      have hmid_sum : mid.length ≤ mid.sum := ChainC.length_le_sum_of_pos mid hmid_pos
      have hmid_sumZ : (mid.length : ℤ) ≤ (mid.sum : ℤ) := by exact_mod_cast hmid_sum
      have hmid0 : (0 : ℤ) ≤ (mid.length : ℤ) := Int.natCast_nonneg _
      rw [hDx]
      simp only [List.length_cons, List.length_append, List.length_nil, List.sum_cons,
        List.sum_append, List.sum_nil]
      push_cast
      nlinarith
  · -- Contains at least one full piece: `D = A ++ M ++ Z`
    obtain ⟨m0, tM, hM0, hm0⟩ := hMf
    obtain ⟨tM', m1, hM1, hm1⟩ := hMl
    have hm0' : m0 = 0 := by omega
    have hm1' : m1 = 0 := by omega
    subst hm0'
    subst hm1'
    have hfront := front_price_D hp (A := A) (rest := M ++ Z) (D := D) (x := x)
      (by rw [hD, List.append_assoc]) hA ⟨tM ++ Z, by rw [hM0]; rfl⟩ hx
    have hback := back_price_D hp (Z := Z) (rest := A ++ M) (D := D) (y := y)
      hD hZ ⟨A ++ tM', by rw [hM1, List.append_assoc]⟩ hy
    have hlenD : (D.length : ℤ) = (A.length : ℤ) + (M.length : ℤ) + (Z.length : ℤ) := by
      rw [hD]; simp only [List.length_append]; push_cast; ring
    have hsumD : (D.sum : ℤ) = (A.sum : ℤ) + (M.sum : ℤ) + (Z.sum : ℤ) := by
      rw [hD]; simp only [List.sum_append]; push_cast; ring
    have hMbound : (a : ℤ) * (M.length : ℤ) ≤ (b : ℤ) * (M.sum : ℤ) + (c : ℤ) := by
      rcases ChainC.trim (fun z => z = 0) M with hMall | ⟨R, W, R', hM, hR, hR', hWf, hWl⟩
      · -- Single zero run
        have hrunM : M.length ≤ 6 := hrun A M Z hD hMall
        have hsumM : M.sum = 0 := ChainC.sum_eq_zero_of_zeros M hMall
        have hNat : a * M.length ≤ c :=
          le_trans (Nat.mul_le_mul_left a hrunM) (by rw [Nat.mul_comm]; exact hp.six_a_le_c)
        rw [hsumM]
        have hZ' : ((a * M.length : ℕ) : ℤ) ≤ (c : ℤ) := by exact_mod_cast hNat
        simp only [Nat.cast_mul, Nat.cast_zero, mul_zero, zero_add] at hZ' ⊢
        exact hZ'
      · -- Multi zero run: `M = R ++ W ++ R'`
        obtain ⟨w0, tW, hW0, hw0⟩ := hWf
        obtain ⟨tW', w1, hW1, hw1⟩ := hWl
        have hw0pos : 0 < w0 := Nat.pos_of_ne_zero hw0
        have hw1pos : 0 < w1 := Nat.pos_of_ne_zero hw1
        have hRne : R ≠ [] := by
          rintro rfl
          rw [hM0, hW0] at hM
          have h1 : 0 :: tM = w0 :: (tW ++ R') := by simpa using hM
          exact hw0 ((List.cons.inj h1).1).symm
        have hR'ne : R' ≠ [] := by
          rintro rfl
          rw [hM1, hW1] at hM
          have h1 : tM' ++ [0] = (R ++ tW') ++ [w1] := by simpa using hM
          exact hw1 (ChainC.last_eq_of_concat_eq h1).symm
        obtain ⟨_, ⟨Rs, hRs⟩⟩ := ChainC.zeros_forms hRne hR
        obtain ⟨⟨Rt', hRt'⟩, _⟩ := ChainC.zeros_forms hR'ne hR'
        have hDW : D = (A ++ Rs) ++ [0] ++ W ++ 0 :: (Rt' ++ Z) := by
          rw [hD, hM]
          conv_lhs => rw [hRs, hRt']
          simp
        have hwin : ChainC.IsWindow W :=
          ChainC.isWindow_of_context (hDW ▸ hU) ⟨w0, tW, hW0, hw0pos⟩ ⟨tW', w1, hW1, hw1pos⟩
        have hrun1 : R.length ≤ 5 :=
          hrunR A R w0 (tW ++ R' ++ Z) (by rw [hD, hM, hW0]; simp) hR hw0pos
        have hrun2 : R'.length ≤ 5 :=
          hrunL (A ++ R ++ tW') w1 R' Z (by rw [hD, hM, hW1]; simp) hR' hw1pos
        have hU_M : ChainC.UnitRule (R ++ W ++ R') := unitRule_infix (by rw [← hM, ← hD]; exact hU)
        have hbound := hSand A R W R' Z (by rw [hD, hM])
          (List.length_pos_iff.mpr hRne) hrun1
          (List.length_pos_iff.mpr hR'ne) hrun2
          hR hR' hU_M hwin
        rw [hM]
        have hZ' : ((a * (R ++ W ++ R').length : ℕ) : ℤ) ≤
            ((b * (R ++ W ++ R').sum + c : ℕ) : ℤ) := by exact_mod_cast hbound
        simp only [Nat.cast_add, Nat.cast_mul] at hZ'
        exact hZ'
    rw [hlenD, hsumD]
    linarith

/-! ## 3. Actual `k = 8` Chains and `N8SandwichedBlock` Extraction -/

/-- Every piece of a `k = 8` path has deficit at most `6`. -/
theorem piece_deficit_le_six {p : HPath 8} (piece : ComponentIntervalPiece p) :
    piece.deficit ≤ 6 := by
  have hpos := piece_size_pos piece
  rw [piece_deficit_eq]
  omega

/-- Any sandwiched infix `R ++ W ++ R'` inside an actual `k = 8` exact weight-three chain
gives an `N8SandwichedBlock` witnessed by `chain.pieces.map pieceEntries`. -/
theorem chain_mk_sandwichedBlock {p : HPath 8} (hp : p.StronglyExitless)
    (chain : ExactWeightThreePieceChain p)
    {pre R W R' post : List ℕ}
    (hD : chain.pieces.map ComponentIntervalPiece.deficit = pre ++ (R ++ W ++ R') ++ post)
    (hR1 : 1 ≤ R.length) (hR'1 : 1 ≤ R'.length)
    (hR : ∀ z ∈ R, z = 0) (hR' : ∀ z ∈ R', z = 0)
    (hwin : ChainC.IsWindow W) :
    N8SandwichedBlock (chain.pieces.map pieceEntries) R W R' := by
  have hmod : IsModelChain 8 (chain.pieces.map pieceEntries) :=
    chain_isModelChain (by omega) hp chain
  have hdef : modelDeficits 8 (chain.pieces.map pieceEntries) =
      chain.pieces.map ComponentIntervalPiece.deficit :=
    chain_modelDeficits chain
  obtain ⟨w0, tW, hW0, hw0pos⟩ := hwin.first_partial
  obtain ⟨tW', w1, hW1, hw1pos⟩ := hwin.last_partial
  have hR5 : R.length ≤ 5 :=
    chain_run_right_le (by omega : 5 ≤ 8) hp chain pre R w0 (tW ++ R' ++ post)
      (by rw [hD, hW0]; simp [List.append_assoc]) hR hw0pos
  have hR'5 : R'.length ≤ 5 :=
    chain_run_left_le (by omega : 5 ≤ 8) hp chain (pre ++ R ++ tW') w1 R' post
      (by rw [hD, hW1]; simp [List.append_assoc]) hR' hw1pos
  have hU_M : ChainC.UnitRule (R ++ W ++ R') :=
    unitRule_infix (hD ▸ chain_unitRule (by omega : 4 ≤ 8) hp chain)
  refine ⟨hmod, ⟨pre, post, by rw [hdef, hD]⟩, hR1, hR5, hR'1, hR'5, hR, hR', hU_M, ?_, hwin⟩
  intro pre' y Z post' hEq hZ hy
  rw [hdef] at hEq
  exact chain_run_left_le (by omega : 5 ≤ 8) hp chain pre' y Z post' hEq hZ hy

/-- Theorem D chain capacity for an actual exact weight-three chain at `k = 8`. -/
theorem chain_capacity_D_actual {a b c : ℕ} (hpar : TheoremDParams a b c)
    (hLin : N8SandwichedLinear a b c) {p : HPath 8} (hp : p.StronglyExitless)
    (chain : ExactWeightThreePieceChain p) :
    2 * (a : ℤ) * (chain.pieces.length : ℤ) ≤
      2 * (b : ℤ) * ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) +
        chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit chain.pieces) +
        chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit chain.pieces) := by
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
  have hle6 : ∀ d ∈ chain.pieces.map ComponentIntervalPiece.deficit, d ≤ 6 := by
    intro d hd
    obtain ⟨piece, _, rfl⟩ := List.mem_map.mp hd
    exact piece_deficit_le_six piece
  have hSand : ∀ pre R W R' post : List ℕ,
      chain.pieces.map ComponentIntervalPiece.deficit = pre ++ (R ++ W ++ R') ++ post →
      1 ≤ R.length → R.length ≤ 5 →
      1 ≤ R'.length → R'.length ≤ 5 →
      (∀ z ∈ R, z = 0) → (∀ z ∈ R', z = 0) →
      ChainC.UnitRule (R ++ W ++ R') →
      ChainC.IsWindow W →
      a * (R ++ W ++ R').length ≤ b * (R ++ W ++ R').sum + c := by
    intro pre R W R' post hD hR1 _ hR'1 _ hR hR' _ hwin
    exact hLin _ R W R' (chain_mk_sandwichedBlock hp chain hD hR1 hR'1 hR hR' hwin)
  have h := chain_capacity_D_list hpar hx hy hle6
    (chain_run_le (by omega : 5 ≤ 8) hp chain)
    (chain_run_right_le (by omega : 5 ≤ 8) hp chain)
    (chain_run_left_le (by omega : 5 ≤ 8) hp chain)
    (chain_unitRule (by omega : 4 ≤ 8) hp chain) hSand
  rw [List.length_map] at h
  unfold pieceListTotalDeficit
  exact h

/-- Dichotomy for a single chain under Line 1 `(4, 9, 56)`: either the entire chain is a
genuine `N8SandwichedBlock`, or its doubled Line-1 bound loses at least `10` (i.e. `≤ +102`
instead of `+112`). -/
theorem chain_sandwiched_or_slack_line1 (hL1 : N8SandwichedLinear 4 9 56)
    {p : HPath 8} (hp : p.StronglyExitless) (chain : ExactWeightThreePieceChain p) :
    (∃ R W R' : List ℕ,
      chain.pieces.map ComponentIntervalPiece.deficit = R ++ W ++ R' ∧
      N8SandwichedBlock (chain.pieces.map pieceEntries) R W R') ∨
    8 * (chain.pieces.length : ℤ) ≤
      18 * ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) + 102 := by
  let D := chain.pieces.map ComponentIntervalPiece.deficit
  let x := firstNatValue ComponentIntervalPiece.deficit chain.pieces
  let y := lastNatValue ComponentIntervalPiece.deficit chain.pieces
  have hcap := chain_capacity_D_actual theoremDParams_line1 hL1 hp chain
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0
    · -- Both ends are full (`0`): `D` starts with `0` and ends with `0`
      have hD0 : ∃ t, D = 0 :: t := by
        obtain ⟨px, rest, hpieces⟩ := List.exists_cons_of_ne_nil chain.nonempty
        have hpx : px.deficit = 0 := by
          change firstNatValue ComponentIntervalPiece.deficit chain.pieces = 0 at hx0
          rw [hpieces] at hx0
          exact hx0
        refine ⟨rest.map ComponentIntervalPiece.deficit, ?_⟩
        change (chain.pieces.map ComponentIntervalPiece.deficit) = _
        rw [hpieces, List.map_cons, hpx]
      have hD1 : ∃ t, D = t ++ [0] := by
        have hrevne : chain.pieces.reverse ≠ [] := by simpa using chain.nonempty
        obtain ⟨py, rest, hrev⟩ := List.exists_cons_of_ne_nil hrevne
        have hpieces : chain.pieces = rest.reverse ++ [py] := by
          have h' := congrArg List.reverse hrev
          simpa using h'
        have hpy : py.deficit = 0 := by
          change lastNatValue ComponentIntervalPiece.deficit chain.pieces = 0 at hy0
          unfold lastNatValue at hy0
          rw [hrev] at hy0
          exact hy0
        refine ⟨rest.reverse.map ComponentIntervalPiece.deficit, ?_⟩
        change (chain.pieces.map ComponentIntervalPiece.deficit) = _
        rw [hpieces, List.map_append, List.map_singleton, hpy]
      rcases ChainC.trim (fun z => z = 0) D with hDall | ⟨R, W, R', hD, hR, hR', hWf, hWl⟩
      · -- All-zero chain: length `≤ 6`, so `8 * len ≤ 48 ≤ 102`
        right
        have hlen : D.length ≤ 6 :=
          chain_run_le (by omega : 5 ≤ 8) hp chain [] D [] (by simp [D]) hDall
        have hlen' : chain.pieces.length ≤ 6 := by
          simpa [D] using hlen
        have hlenZ : (chain.pieces.length : ℤ) ≤ 6 := by exact_mod_cast hlen'
        have hdef0 : (0 : ℤ) ≤ ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) :=
          Int.natCast_nonneg _
        linarith
      · -- Genuine sandwiched block `D = R ++ W ++ R'`
        left
        obtain ⟨t0, hD0⟩ := hD0
        obtain ⟨t1, hD1⟩ := hD1
        obtain ⟨w0, tW, hW0, hw0⟩ := hWf
        obtain ⟨tW', w1, hW1, hw1⟩ := hWl
        have hw0pos : 0 < w0 := Nat.pos_of_ne_zero hw0
        have hw1pos : 0 < w1 := Nat.pos_of_ne_zero hw1
        have hRne : R ≠ [] := by
          rintro rfl
          rw [hD0, hW0] at hD
          have h1 : 0 :: t0 = w0 :: (tW ++ R') := by simpa using hD
          exact hw0 ((List.cons.inj h1).1).symm
        have hR'ne : R' ≠ [] := by
          rintro rfl
          rw [hD1, hW1] at hD
          have h1 : t1 ++ [0] = (R ++ tW') ++ [w1] := by simpa using hD
          exact hw1 (ChainC.last_eq_of_concat_eq h1).symm
        obtain ⟨_, ⟨Rs, hRs⟩⟩ := ChainC.zeros_forms hRne hR
        obtain ⟨⟨Rt', hRt'⟩, _⟩ := ChainC.zeros_forms hR'ne hR'
        have hDW : D = Rs ++ [0] ++ W ++ 0 :: Rt' := by
          rw [hD]
          conv_lhs => rw [hRs, hRt']
        have hU : ChainC.UnitRule D := chain_unitRule (by omega : 4 ≤ 8) hp chain
        have hwin : ChainC.IsWindow W :=
          ChainC.isWindow_of_context (hDW ▸ hU) ⟨w0, tW, hW0, hw0pos⟩ ⟨tW', w1, hW1, hw1pos⟩
        have hblk : N8SandwichedBlock (chain.pieces.map pieceEntries) R W R' :=
          chain_mk_sandwichedBlock hp chain (pre := []) (post := []) (by simpa [D] using hD)
            (List.length_pos_iff.mpr hRne) (List.length_pos_iff.mpr hR'ne) hR hR' hwin
        exact ⟨R, W, R', hD, hblk⟩
    · -- `y > 0` loses `≥ 10`
      right
      have hpx := chainPriceD_le theoremDParams_line1 x
      have hpy := chainPriceD_le_of_pos (a := 4) (b := 9) (c := 56) (Nat.pos_of_ne_zero hy0)
      change 2 * (4 : ℤ) * (chain.pieces.length : ℤ) ≤
        2 * (9 : ℤ) * ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) +
          chainPriceD 4 9 56 x + chainPriceD 4 9 56 y at hcap
      norm_num at hpx hpy hcap ⊢
      linarith
  · -- `x > 0` loses `≥ 10`
    right
    have hpx := chainPriceD_le_of_pos (a := 4) (b := 9) (c := 56) (Nat.pos_of_ne_zero hx0)
    have hpy := chainPriceD_le theoremDParams_line1 y
    change 2 * (4 : ℤ) * (chain.pieces.length : ℤ) ≤
      2 * (9 : ℤ) * ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) +
        chainPriceD 4 9 56 x + chainPriceD 4 9 56 y at hcap
    norm_num at hpx hpy hcap ⊢
    linarith

/-! ## 4. Component Prices and Component Capacity -/

/-- When a strongly exitless `k = 8` path has a single piece, its first and last deficits
both equal `componentPieceDeficit p`, and it has no positive seams. -/
theorem single_piece_props {p : HPath 8} (hp : p.StronglyExitless)
    (h1 : componentPieceCount p = 1) :
    firstNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp) =
      componentPieceDeficit p ∧
    lastNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp) =
      componentPieceDeficit p ∧
    (componentPositiveSeams p).card = 0 := by
  obtain ⟨chains, hflatten, hlength⟩ :=
    exists_componentExactWeightThreeChainPartition p (by omega) hp
  have hr := exactWeightThreeChainPartition_pieceCount_sum p (by omega) hp chains hflatten
  have hΔ := exactWeightThreeChainPartition_totalDeficit_sum (by omega : 4 ≤ 8) hp chains hflatten
  have hlen_le : chains.length ≤ (chains.map (fun Q => Q.pieces.length)).sum := by
    have hpos : ∀ u ∈ chains.map (fun Q => Q.pieces.length), 0 < u := by
      intro u hu
      obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hu
      exact List.length_pos_iff.mpr Q.nonempty
    simpa [List.length_map] using ChainC.length_le_sum_of_pos _ hpos
  have hch1 : chains.length = 1 := by omega
  have hseams : (componentPositiveSeams p).card = 0 := by omega
  obtain ⟨Q, rfl⟩ := List.length_eq_one_iff.mp hch1
  have hQlen : Q.pieces.length = 1 := by
    simpa [h1] using hr
  obtain ⟨piece, hpiece⟩ := List.length_eq_one_iff.mp hQlen
  have hcomp : componentIntervalPieces p (by omega) hp = [piece] := by
    rw [← hflatten, List.map_singleton, List.flatten_singleton, hpiece]
  have hdef : piece.deficit = componentPieceDeficit p := by
    simpa [hpiece, pieceListTotalDeficit] using hΔ
  refine ⟨?_, ?_, hseams⟩
  · rw [hcomp]; exact hdef
  · rw [hcomp]; exact hdef

/-- Theorem D tail (first piece) price of a strongly exitless `k = 8` path. -/
noncomputable def compTailPriceD (a b c : ℕ) (p : HPath 8) (hp : p.StronglyExitless) : ℤ :=
  if componentPieceCount p = 1 ∧
     firstNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp) = 1
  then -((b : ℤ) - (a : ℤ))
  else chainPriceD a b c
    (firstNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp))

/-- Theorem D head (last piece) price of a strongly exitless `k = 8` path. -/
noncomputable def compHeadPriceD (a b c : ℕ) (p : HPath 8) (hp : p.StronglyExitless) : ℤ :=
  if componentPieceCount p = 1 ∧
     lastNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp) = 1
  then -((b : ℤ) - (a : ℤ))
  else chainPriceD a b c
    (lastNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp))

theorem compTailPriceD_le {a b c : ℕ} (hpar : TheoremDParams a b c)
    (p : HPath 8) (hp : p.StronglyExitless) : compTailPriceD a b c p hp ≤ (c : ℤ) := by
  unfold compTailPriceD
  split_ifs
  · have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hpar.a_le_b
    have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
    linarith
  · exact chainPriceD_le hpar _

theorem compHeadPriceD_le {a b c : ℕ} (hpar : TheoremDParams a b c)
    (p : HPath 8) (hp : p.StronglyExitless) : compHeadPriceD a b c p hp ≤ (c : ℤ) := by
  unfold compHeadPriceD
  split_ifs
  · have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hpar.a_le_b
    have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
    linarith
  · exact chainPriceD_le hpar _

/-- Component capacity for Theorem D at `k = 8`, in terms of positive seams. -/
theorem component_capacity_D_cuts {a b c : ℕ} (hpar : TheoremDParams a b c)
    (hLin : N8SandwichedLinear a b c) {p : HPath 8} (hp : p.StronglyExitless) :
    2 * (a : ℤ) * (componentPieceCount p : ℤ) ≤
      2 * (b : ℤ) * (componentPieceDeficit p : ℤ) +
        2 * (c : ℤ) * ((componentPositiveSeams p).card : ℤ) +
        compTailPriceD a b c p hp + compHeadPriceD a b c p hp := by
  by_cases hspec : componentPieceCount p = 1 ∧
      firstNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp) = 1
  · obtain ⟨h1, hf1⟩ := hspec
    obtain ⟨hfeq, hleq, hseams⟩ := single_piece_props hp h1
    have hdef1 : componentPieceDeficit p = 1 := by omega
    have hl1 : lastNatValue ComponentIntervalPiece.deficit
        (componentIntervalPieces p (by omega) hp) = 1 := by omega
    have ht : compTailPriceD a b c p hp = -((b : ℤ) - (a : ℤ)) := by
      unfold compTailPriceD; rw [ite_eq_left ⟨h1, hf1⟩]
    have hh : compHeadPriceD a b c p hp = -((b : ℤ) - (a : ℤ)) := by
      unfold compHeadPriceD; rw [ite_eq_left ⟨h1, hl1⟩]
    rw [h1, hdef1, hseams, ht, hh]
    push_cast
    linarith
  · have hnotL : ¬ (componentPieceCount p = 1 ∧
        lastNatValue ComponentIntervalPiece.deficit (componentIntervalPieces p (by omega) hp) = 1) := by
      intro ⟨h1, hl1⟩
      obtain ⟨hfeq, hleq, _⟩ := single_piece_props hp h1
      exact hspec ⟨h1, by omega⟩
    have ht : compTailPriceD a b c p hp =
        chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit
          (componentIntervalPieces p (by omega) hp)) := by
      unfold compTailPriceD; rw [ite_eq_right hspec]
    have hh : compHeadPriceD a b c p hp =
        chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit
          (componentIntervalPieces p (by omega) hp)) := by
      unfold compHeadPriceD; rw [ite_eq_right hnotL]
    rw [ht, hh]
    obtain ⟨chains, hflatten, hlength⟩ :=
      exists_componentExactWeightThreeChainPartition p (by omega) hp
    have hne : chains ≠ [] := by
      intro h; rw [h] at hlength; simp at hlength
    have hlocal : ∀ chain ∈ chains,
        2 * (a : ℤ) * ((chain.pieces.length : ℕ) : ℤ) ≤
          2 * (b : ℤ) * ((pieceListTotalDeficit chain.pieces : ℕ) : ℤ) +
            (chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit chain.pieces) +
             chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit chain.pieces)) :=
      fun chain _ => by
        have h := chain_capacity_D_actual hpar hLin hp chain
        linarith
    have hsum := list_sum_capacity_int (2 * (a : ℤ)) (2 * (b : ℤ)) chains
      (fun chain => chain.pieces.length)
      (fun chain => pieceListTotalDeficit chain.pieces)
      (fun chain =>
        chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit chain.pieces) +
        chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit chain.pieces))
      hlocal
    have hr := exactWeightThreeChainPartition_pieceCount_sum p (by omega) hp chains hflatten
    have hΔ := exactWeightThreeChainPartition_totalDeficit_sum (by omega : 4 ≤ 8) hp chains hflatten
    rw [hr, hΔ] at hsum
    have hends := sum_two_ends_le_int
      (fun chain : ExactWeightThreePieceChain p =>
        chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit chain.pieces))
      (fun chain : ExactWeightThreePieceChain p =>
        chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit chain.pieces))
      (c : ℤ) (fun _ => chainPriceD_le hpar _) (fun _ => chainPriceD_le hpar _) chains hne
    have hfirst : firstZ (fun chain : ExactWeightThreePieceChain p =>
        chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit chain.pieces)) chains =
        chainPriceD a b c (firstNatValue ComponentIntervalPiece.deficit
          (componentIntervalPieces p (by omega) hp)) := by
      rw [← hflatten]
      cases hch : chains with
      | nil => exact absurd hch hne
      | cons Q rest =>
        rw [List.map_cons, firstNatValue_flatten_cons _ _ _ Q.nonempty]
        rfl
    have hlast : lastZ (fun chain : ExactWeightThreePieceChain p =>
        chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit chain.pieces)) chains =
        chainPriceD a b c (lastNatValue ComponentIntervalPiece.deficit
          (componentIntervalPieces p (by omega) hp)) := by
      rw [← hflatten]
      unfold lastZ
      cases hch : chains.reverse with
      | nil =>
        exfalso; apply hne; simpa using hch
      | cons Q rest =>
        have hrev : (chains.map ExactWeightThreePieceChain.pieces).reverse =
            Q.pieces :: rest.map ExactWeightThreePieceChain.pieces := by
          rw [← List.map_reverse, hch, List.map_cons]
        have hflat := lastNatValue_flatten_of_reverse_cons ComponentIntervalPiece.deficit
          (chains.map ExactWeightThreePieceChain.pieces) Q.pieces _ Q.nonempty hrev
        rw [hflat]
        rfl
    have hlenZ : ((chains.length : ℕ) : ℤ) = ((componentPositiveSeams p).card : ℤ) + 1 := by
      rw [hlength]; push_cast; ring
    rw [hfirst, hlast, hlenZ] at hends
    linarith

/-- Component capacity for Theorem D at `k = 8`, in terms of seam residual `x(p)`. -/
theorem component_capacity_D {a b c : ℕ} (hpar : TheoremDParams a b c)
    (hLin : N8SandwichedLinear a b c) {p : HPath 8} (hp : p.StronglyExitless) :
    2 * (a : ℤ) * (componentPieceCount p : ℤ) ≤
      2 * (b : ℤ) * (componentPieceDeficit p : ℤ) +
        2 * (c : ℤ) * (componentSeamResidual p : ℤ) +
        compTailPriceD a b c p hp + compHeadPriceD a b c p hp := by
  have h := component_capacity_D_cuts hpar hLin hp
  have hle : ((componentPositiveSeams p).card : ℤ) ≤ (componentSeamResidual p : ℤ) := by
    exact_mod_cast componentPositiveSeams_card_le_residual (p := p)
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  nlinarith

/-! ## 5. Junction Accounting (`Lemma Z` with Exact Deficit `1` in Case 1) -/

/-- Tail price of an `ActualComponent P` under Theorem D parameters. -/
noncomputable def tailPD (a b c : ℕ) {P : HPath 8} (hP : P.IsHamiltonian)
    (C : ActualComponent P) : ℤ :=
  compTailPriceD a b c (actualComponentPath hP C)
    (actualComponentPath_stronglyExitless hP (by omega) C)

/-- Head price of an `ActualComponent P` under Theorem D parameters. -/
noncomputable def headPD (a b c : ℕ) {P : HPath 8} (hP : P.IsHamiltonian)
    (C : ActualComponent P) : ℤ :=
  compHeadPriceD a b c (actualComponentPath hP C)
    (actualComponentPath_stronglyExitless hP (by omega) C)

theorem tailPD_le {a b c : ℕ} (hpar : TheoremDParams a b c) {P : HPath 8}
    (hP : P.IsHamiltonian) (C : ActualComponent P) : tailPD a b c hP C ≤ (c : ℤ) :=
  compTailPriceD_le hpar _ _

theorem headPD_le {a b c : ℕ} (hpar : TheoremDParams a b c) {P : HPath 8}
    (hP : P.IsHamiltonian) (C : ActualComponent P) : headPD a b c hP C ≤ (c : ℤ) :=
  compHeadPriceD_le hpar _ _

/-- `Lemma Z` at `k = 8` retaining `componentPieceDeficit = 1` in Case 1 (from
`Z_pieces_sum`'s `componentClassCount = 6`). -/
theorem lemma_ZD_8 {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P)
    (s : {v : Vtx 8 // v ∈ chainStarts P}) (hsEnd : actualChainRouteEnd s ≠ P.last)
    (hzero : actualChainRouteNatCost hP (by omega) s = 0)
    (hmu : compMinto (F P) (tgt (by omega) hP s).1 = 2) :
    (tgt (by omega) hP s = actualChainSourceComponent hP (by omega) s ∧
      componentPieceCount
        (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) = 1 ∧
      componentPieceDeficit
        (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) = 1) ∨
    (2 ≤ lastNatValue ComponentIntervalPiece.deficit
        (componentIntervalPieces
          (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega)
          (actualComponentPath_stronglyExitless hP (by omega)
            (actualChainSourceComponent hP (by omega) s))) ∧
      2 ≤ firstNatValue ComponentIntervalPiece.deficit
        (componentIntervalPieces
          (actualComponentPath hP (tgt (by omega) hP s)) (by omega)
          (actualComponentPath_stronglyExitless hP (by omega) (tgt (by omega) hP s))) ∧
      8 ≤ lastNatValue ComponentIntervalPiece.deficit
            (componentIntervalPieces
              (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega)
              (actualComponentPath_stronglyExitless hP (by omega)
                (actualChainSourceComponent hP (by omega) s))) +
          firstNatValue ComponentIntervalPiece.deficit
            (componentIntervalPieces
              (actualComponentPath hP (tgt (by omega) hP s)) (by omega)
              (actualComponentPath_stronglyExitless hP (by omega) (tgt (by omega) hP s)))) := by
  have htgt : tgt (by omega) hP s = actualNonterminalTargetComponent hP (by omega)
      ⟨actualChainRouteEnd s, actualChainRouteEnd_mem_chainEnds s, hsEnd⟩ := by
    unfold tgt; rw [dite_eq_left hsEnd]
  have hmu' : compMinto (F P) (actualNonterminalTargetComponent hP (by omega)
      ⟨actualChainRouteEnd s, actualChainRouteEnd_mem_chainEnds s, hsEnd⟩).1 = 2 := by
    rw [← htgt]; exact hmu
  have hdich := actual_reduced_zero_cost_dichotomy hP (by omega : 2 ≤ 8) hred s hsEnd hzero hmu'
  let A := tgt (by omega) hP s
  let B := actualChainSourceComponent hP (by omega) s
  have hpB := actualComponentPath_stronglyExitless hP (by omega : 2 ≤ 8) B
  have hpA := actualComponentPath_stronglyExitless hP (by omega : 2 ≤ 8) A
  have hpsi : (actualComponentPath hP A).first = psi (actualComponentPath hP B).last := by
    rw [actualComponentPath_first hP A, actualComponentPath_last hP B]
    change actualComponentTail hP (tgt (by omega) hP s) =
      psi (actualComponentHead hP (actualChainSourceComponent hP (by omega) s))
    rw [htgt, actualNonterminalTargetComponent_tail hP (by omega),
      actualChainSourceComponent_head hP (by omega) s]
    exact hdich.2
  have hpq : actualComponentPath hP A = actualComponentPath hP B ∨
      ∀ v, v ∈ (actualComponentPath hP B).verts → v ∉ (actualComponentPath hP A).verts := by
    by_cases hAB : A = B
    · left; rw [hAB]
    · right
      intro v hvB hvA
      have hdisj := Hunter.ProofsWP.comps_disjoint A.2 B.2 (fun h => hAB (Subtype.ext h))
      have hvB' : v ∈ B.1 := by
        rw [← actualComponentPath_vertsFinset hP B]
        exact HPath.mem_vertsFinset.mpr hvB
      have hvA' : v ∈ A.1 := by
        rw [← actualComponentPath_vertsFinset hP A]
        exact HPath.mem_vertsFinset.mpr hvA
      exact Finset.disjoint_left.mp hdisj hvA' hvB'
  rcases Z_pieces_sum (by omega : 4 ≤ 8) hpB hpA hpsi hpq with ⟨hqp, hcount, hcls⟩ | hlarge
  · left
    have hAB : A = B := by
      apply Subtype.ext
      calc A.1 = (actualComponentPath hP A).vertsFinset :=
            (actualComponentPath_vertsFinset hP A).symm
        _ = (actualComponentPath hP B).vertsFinset := by rw [hqp]
        _ = B.1 := actualComponentPath_vertsFinset hP B
    have hadd := componentClassCount_add_deficit (by omega : 4 ≤ 8) hpB
    have hdef1 : componentPieceDeficit (actualComponentPath hP B) = 1 := by omega
    exact ⟨hAB, hcount, hdef1⟩
  · right
    exact hlarge

/-- Exact upper bound on `tailPD + headPD` at an unpaid (`cost = 0, gap = 0`) junction. -/
theorem junction_unpaid_le_D {a b c : ℕ} {u : ℤ}
    (hu1 : -2 * ((b : ℤ) - (a : ℤ)) ≤ u)
    (hu2 : 2 * ((c : ℤ) + 2 * (a : ℤ) - 8 * (b : ℤ)) ≤ u)
    {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P)
    (s : {v : Vtx 8 // v ∈ chainStarts P}) (hend : actualChainRouteEnd s ≠ P.last)
    (hzero : actualChainRouteNatCost hP (by omega) s = 0)
    (hgap0 : gap (by omega) hP (tgt (by omega) hP s) = 0) :
    tailPD a b c hP (tgt (by omega) hP s) +
      headPD a b c hP (actualChainSourceComponent hP (by omega) s) ≤ u := by
  have htgt : tgt (by omega) hP s = actualNonterminalTargetComponent hP (by omega)
      ⟨actualChainRouteEnd s, actualChainRouteEnd_mem_chainEnds s, hend⟩ := by
    unfold tgt; rw [dite_eq_left hend]
  have hnr : tgt (by omega) hP s ≠ actualRootComponent hP (by omega) := by
    rw [htgt]; exact target_ne_root hP (by omega) _
  have hmu2 := two_le_minto_of_ne_root (by omega : 5 ≤ 8) hP hnr
  have hgap : gap (by omega) hP (tgt (by omega) hP s) =
      compMinto (F P) (tgt (by omega) hP s).1 - 2 := by
    unfold gap; rw [ite_eq_right hnr]
  have hmu : compMinto (F P) (tgt (by omega) hP s).1 = 2 := by omega
  rcases lemma_ZD_8 hP hred s hend hzero hmu with ⟨hAB, hone, hdef1⟩ | ⟨hlast, hfirst, hsum⟩
  · -- Case 1: single piece of deficit `1`
    have hpB := actualComponentPath_stronglyExitless hP (by omega)
      (actualChainSourceComponent hP (by omega) s)
    obtain ⟨hfeq, hleq, _⟩ := single_piece_props hpB hone
    have hf1 : firstNatValue ComponentIntervalPiece.deficit
        (componentIntervalPieces
          (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega) hpB) =
        1 := by rw [hfeq, hdef1]
    have hl1 : lastNatValue ComponentIntervalPiece.deficit
        (componentIntervalPieces
          (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega) hpB) =
        1 := by rw [hleq, hdef1]
    have ht : tailPD a b c hP (tgt (by omega) hP s) = -((b : ℤ) - (a : ℤ)) := by
      rw [hAB]
      unfold tailPD compTailPriceD
      exact ite_eq_left ⟨hone, hf1⟩
    have hh : headPD a b c hP (actualChainSourceComponent hP (by omega) s) =
        -((b : ℤ) - (a : ℤ)) := by
      unfold headPD compHeadPriceD
      exact ite_eq_left ⟨hone, hl1⟩
    rw [ht, hh]
    linarith
  · -- Case 2: `d_last ≥ 2`, `d_first ≥ 2`, `d_last + d_first ≥ 8`
    have ht : tailPD a b c hP (tgt (by omega) hP s) =
        (c : ℤ) + 2 * (a : ℤ) - 2 * (b : ℤ) *
          ((firstNatValue ComponentIntervalPiece.deficit
            (componentIntervalPieces (actualComponentPath hP (tgt (by omega) hP s)) (by omega)
              (actualComponentPath_stronglyExitless hP (by omega)
                (tgt (by omega) hP s))) : ℕ) : ℤ) := by
      unfold tailPD compTailPriceD
      rw [ite_eq_right (by intro h; omega), chainPriceD_pos a b c (by omega)]
    have hh : headPD a b c hP (actualChainSourceComponent hP (by omega) s) =
        (c : ℤ) + 2 * (a : ℤ) - 2 * (b : ℤ) *
          ((lastNatValue ComponentIntervalPiece.deficit
            (componentIntervalPieces
              (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega)
              (actualComponentPath_stronglyExitless hP (by omega)
                (actualChainSourceComponent hP (by omega) s))) : ℕ) : ℤ) := by
      unfold headPD compHeadPriceD
      rw [ite_eq_right (by intro h; omega), chainPriceD_pos a b c (by omega)]
    rw [ht, hh]
    have hsumZ : (8 : ℤ) ≤
        ((lastNatValue ComponentIntervalPiece.deficit
          (componentIntervalPieces
            (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega)
            (actualComponentPath_stronglyExitless hP (by omega)
              (actualChainSourceComponent hP (by omega) s))) : ℕ) : ℤ) +
        ((firstNatValue ComponentIntervalPiece.deficit
          (componentIntervalPieces (actualComponentPath hP (tgt (by omega) hP s)) (by omega)
            (actualComponentPath_stronglyExitless hP (by omega)
              (tgt (by omega) hP s))) : ℕ) : ℤ) := by
      exact_mod_cast hsum
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    nlinarith

/-- Nonterminal chain starts that are paid (`1 ≤ cost + gap`). -/
noncomputable def paidJunc {P : HPath 8} (hP : P.IsHamiltonian) :
    Finset {v : Vtx 8 // v ∈ chainStarts P} :=
  (nonterminal P).filter fun s =>
    1 ≤ actualChainRouteNatCost hP (by omega) s + gap (by omega) hP (tgt (by omega) hP s)

/-- Nonterminal chain starts that are unpaid (`cost = 0 ∧ gap = 0`). -/
noncomputable def unpaidJunc {P : HPath 8} (hP : P.IsHamiltonian) :
    Finset {v : Vtx 8 // v ∈ chainStarts P} :=
  (nonterminal P).filter fun s =>
    ¬ (1 ≤ actualChainRouteNatCost hP (by omega) s + gap (by omega) hP (tgt (by omega) hP s))

theorem card_paid_add_unpaid_add_one {P : HPath 8} (hP : P.IsHamiltonian) :
    (paidJunc hP).card + (unpaidJunc hP).card + 1 = Fintype.card (ActualComponent P) := by
  have hpart : (paidJunc hP).card + (unpaidJunc hP).card = (nonterminal P).card :=
    Finset.card_filter_add_card_filter_not _
  have himg := image_tgt_nonterminal (by omega : 5 ≤ 8) hP
  have hcard_img : ((nonterminal P).image (tgt (by omega) hP)).card = (nonterminal P).card :=
    Finset.card_image_of_injOn
      (fun a ha b hb h => tgt_inj_nonterminal (by omega : 5 ≤ 8) hP a ha b hb h)
  have hcard_erase : (Finset.univ.erase (actualRootComponent hP (by omega))).card + 1 =
      Fintype.card (ActualComponent P) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card (ActualComponent P) :=
      Fintype.card_pos_iff.mpr ⟨actualRootComponent hP (by omega)⟩
    omega
  rw [← himg, hcard_img] at hcard_erase
  omega

theorem card_paidJunc_le {P : HPath 8} (hP : P.IsHamiltonian) :
    (paidJunc hP).card ≤
      actualChainCostSumCore hP (by omega) +
        ∑ C : ActualComponent P, gap (by omega) hP C := by
  have h1 : (paidJunc hP).card ≤
      ∑ s ∈ paidJunc hP,
        (actualChainRouteNatCost hP (by omega) s + gap (by omega) hP (tgt (by omega) hP s)) := by
    calc (paidJunc hP).card = ∑ _s ∈ paidJunc hP, 1 := by simp
      _ ≤ ∑ s ∈ paidJunc hP,
            (actualChainRouteNatCost hP (by omega) s +
              gap (by omega) hP (tgt (by omega) hP s)) :=
          Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2)
  have h2 : ∑ s ∈ paidJunc hP,
        (actualChainRouteNatCost hP (by omega) s + gap (by omega) hP (tgt (by omega) hP s)) ≤
      ∑ s : {v : Vtx 8 // v ∈ chainStarts P},
        (actualChainRouteNatCost hP (by omega) s + gap (by omega) hP (tgt (by omega) hP s)) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ s : {v : Vtx 8 // v ∈ chainStarts P},
        (actualChainRouteNatCost hP (by omega) s + gap (by omega) hP (tgt (by omega) hP s)) =
      actualChainCostSumCore hP (by omega) +
        ∑ s : {v : Vtx 8 // v ∈ chainStarts P}, gap (by omega) hP (tgt (by omega) hP s) := by
    rw [Finset.sum_add_distrib]
    rfl
  have h4 := sum_gap_tgt_le (by omega : 5 ≤ 8) hP
  omega

/-- Refined end-price sum tracking paid and unpaid junctions separately (no `cond_iii`!). -/
theorem sum_prices_le_D_refined {a b c : ℕ} {u : ℤ}
    (hpar : TheoremDParams a b c)
    (hu1 : -2 * ((b : ℤ) - (a : ℤ)) ≤ u)
    (hu2 : 2 * ((c : ℤ) + 2 * (a : ℤ) - 8 * (b : ℤ)) ≤ u)
    {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P) :
    ∑ C : ActualComponent P, tailPD a b c hP C +
      ∑ C : ActualComponent P, headPD a b c hP C ≤
      2 * (c : ℤ) + 2 * (c : ℤ) * ((paidJunc hP).card : ℤ) +
        u * ((unpaidJunc hP).card : ℤ) := by
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  -- Split `∑ tailPD` into root + nonterminal targets
  have ht_eq : ∑ C : ActualComponent P, tailPD a b c hP C =
      tailPD a b c hP (actualRootComponent hP (by omega)) +
        ∑ s ∈ nonterminal P, tailPD a b c hP (tgt (by omega) hP s) := by
    have h1 : ∑ C ∈ Finset.univ.erase (actualRootComponent hP (by omega)), tailPD a b c hP C =
        ∑ s ∈ nonterminal P, tailPD a b c hP (tgt (by omega) hP s) := by
      rw [← image_tgt_nonterminal (by omega : 5 ≤ 8) hP]
      exact Finset.sum_image
        (fun a ha b hb h => tgt_inj_nonterminal (by omega : 5 ≤ 8) hP a ha b hb h)
    rw [← h1]
    exact (Finset.add_sum_erase Finset.univ (tailPD a b c hP) (Finset.mem_univ _)).symm
  -- Split `∑ headPD` into chain sources + uncovered components
  have hh_le : ∑ C : ActualComponent P, headPD a b c hP C ≤
      ∑ s : {v : Vtx 8 // v ∈ chainStarts P},
        headPD a b c hP (actualChainSourceComponent hP (by omega) s) +
      (c : ℤ) * ((Fintype.card (ActualComponent P) -
        Fintype.card {v : Vtx 8 // v ∈ chainStarts P} : ℕ) : ℤ) := by
    have hinj := actualChainSourceComponent_injective hP (by omega : 2 ≤ 8)
    let I : Finset (ActualComponent P) :=
      Finset.univ.image (actualChainSourceComponent hP (by omega : 2 ≤ 8))
    have hsplit : ∑ C : ActualComponent P, headPD a b c hP C =
        ∑ C ∈ I, headPD a b c hP C + ∑ C ∈ Finset.univ \ I, headPD a b c hP C := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    have h1 : ∑ C ∈ I, headPD a b c hP C =
        ∑ s : {v : Vtx 8 // v ∈ chainStarts P},
          headPD a b c hP (actualChainSourceComponent hP (by omega) s) :=
      Finset.sum_image (fun s _ s' _ h => hinj h)
    have h2 : ∑ C ∈ Finset.univ \ I, headPD a b c hP C ≤
        (c : ℤ) * (((Finset.univ \ I).card : ℕ) : ℤ) := by
      calc ∑ C ∈ Finset.univ \ I, headPD a b c hP C
          ≤ ∑ _C ∈ Finset.univ \ I, (c : ℤ) := Finset.sum_le_sum (fun C _ => headPD_le hpar hP C)
        _ = (c : ℤ) * (((Finset.univ \ I).card : ℕ) : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h3 : (Finset.univ \ I).card + I.card = Fintype.card (ActualComponent P) := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    have h4 : I.card = Fintype.card {v : Vtx 8 // v ∈ chainStarts P} := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have h5 : (Finset.univ \ I).card = Fintype.card (ActualComponent P) -
        Fintype.card {v : Vtx 8 // v ∈ chainStarts P} := by omega
    rw [hsplit, h1, ← h5]
    linarith
  -- Split `∑ s, headPD (src s)` into `nonterminal P` and terminal (`actualChainRouteEnd s = P.last`)
  let termS := Finset.univ.filter
    (fun s : {v : Vtx 8 // v ∈ chainStarts P} => actualChainRouteEnd s = P.last)
  have hsrc_split : ∑ s : {v : Vtx 8 // v ∈ chainStarts P},
        headPD a b c hP (actualChainSourceComponent hP (by omega) s) =
      ∑ s ∈ nonterminal P, headPD a b c hP (actualChainSourceComponent hP (by omega) s) +
      ∑ s ∈ termS, headPD a b c hP (actualChainSourceComponent hP (by omega) s) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : {v : Vtx 8 // v ∈ chainStarts P} => actualChainRouteEnd s ≠ P.last)
      (fun s => headPD a b c hP (actualChainSourceComponent hP (by omega) s))).symm
    have hnot : Finset.univ.filter (fun s : {v : Vtx 8 // v ∈ chainStarts P} =>
        ¬ (actualChainRouteEnd s ≠ P.last)) = termS := by
      ext s; simp [termS]
    rw [hnot] at h
    exact h
  have hterm_le : ∑ s ∈ termS, headPD a b c hP (actualChainSourceComponent hP (by omega) s) ≤
      (c : ℤ) * ((termS.card : ℕ) : ℤ) := by
    calc ∑ s ∈ termS, headPD a b c hP (actualChainSourceComponent hP (by omega) s)
        ≤ ∑ _s ∈ termS, (c : ℤ) := Finset.sum_le_sum (fun s _ => headPD_le hpar hP _)
      _ = (c : ℤ) * ((termS.card : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Partition `nonterminal P` into `paidJunc hP` and `unpaidJunc hP`
  have hjunc_split :
      ∑ s ∈ nonterminal P,
        (tailPD a b c hP (tgt (by omega) hP s) +
          headPD a b c hP (actualChainSourceComponent hP (by omega) s)) =
      ∑ s ∈ paidJunc hP,
        (tailPD a b c hP (tgt (by omega) hP s) +
          headPD a b c hP (actualChainSourceComponent hP (by omega) s)) +
      ∑ s ∈ unpaidJunc hP,
        (tailPD a b c hP (tgt (by omega) hP s) +
          headPD a b c hP (actualChainSourceComponent hP (by omega) s)) :=
    (Finset.sum_filter_add_sum_filter_not (nonterminal P) _ _).symm
  have hpaid_le :
      ∑ s ∈ paidJunc hP,
        (tailPD a b c hP (tgt (by omega) hP s) +
          headPD a b c hP (actualChainSourceComponent hP (by omega) s)) ≤
      2 * (c : ℤ) * ((paidJunc hP).card : ℤ) := by
    calc ∑ s ∈ paidJunc hP,
          (tailPD a b c hP (tgt (by omega) hP s) +
            headPD a b c hP (actualChainSourceComponent hP (by omega) s))
        ≤ ∑ _s ∈ paidJunc hP, (2 * (c : ℤ)) := by
          apply Finset.sum_le_sum
          intro s _
          have h1 := tailPD_le hpar hP (tgt (by omega) hP s)
          have h2 := headPD_le hpar hP (actualChainSourceComponent hP (by omega) s)
          linarith
      _ = 2 * (c : ℤ) * ((paidJunc hP).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hunpaid_le :
      ∑ s ∈ unpaidJunc hP,
        (tailPD a b c hP (tgt (by omega) hP s) +
          headPD a b c hP (actualChainSourceComponent hP (by omega) s)) ≤
      u * ((unpaidJunc hP).card : ℤ) := by
    calc ∑ s ∈ unpaidJunc hP,
          (tailPD a b c hP (tgt (by omega) hP s) +
            headPD a b c hP (actualChainSourceComponent hP (by omega) s))
        ≤ ∑ _s ∈ unpaidJunc hP, u := by
          apply Finset.sum_le_sum
          intro s hs
          have hmem := Finset.mem_filter.mp hs
          have hend : actualChainRouteEnd s ≠ P.last := mem_nonterminal.mp hmem.1
          have hzero : actualChainRouteNatCost hP (by omega) s = 0 := by omega
          have hgap0 : gap (by omega) hP (tgt (by omega) hP s) = 0 := by omega
          exact junction_unpaid_le_D hu1 hu2 hP hred s hend hzero hgap0
      _ = u * ((unpaidJunc hP).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hroot := tailPD_le hpar hP (actualRootComponent hP (by omega))
  have hu_one : (((Fintype.card (ActualComponent P) -
        Fintype.card {v : Vtx 8 // v ∈ chainStarts P} : ℕ) : ℤ)) +
      ((termS.card : ℕ) : ℤ) ≤ 1 := by
    exact_mod_cast unpaid_le_one (by omega : 5 ≤ 8) hP
  have hmul_c := mul_le_mul_of_nonneg_left hu_one hc0
  have hsum_add : ∑ s ∈ nonterminal P, tailPD a b c hP (tgt (by omega) hP s) +
      ∑ s ∈ nonterminal P, headPD a b c hP (actualChainSourceComponent hP (by omega) s) =
      ∑ s ∈ nonterminal P,
        (tailPD a b c hP (tgt (by omega) hP s) +
          headPD a b c hP (actualChainSourceComponent hP (by omega) s)) :=
    (Finset.sum_add_distrib).symm
  linarith

/-! ## 6. Global Path Weight Equations and Master Theorem D Inequality -/

/-- The weight equations and path budget specialized to `k = 8` (`hpv 8 = 46085`, `6! = 720`). -/
theorem reduced_path_budget_8 {P : HPath 8} (hP : P.IsHamiltonian) :
    let Rz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).r
    let Dz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).Delta
    let Xz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).x
    let gs : ℤ := ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)
    let cs : ℤ := (actualChainCostSumCore hP (by omega) : ℤ)
    Dz = 7 * (Rz - 720) ∧
    0 ≤ Dz ∧ 0 ≤ Xz ∧ 0 ≤ gs ∧ 0 ≤ cs ∧
    (Rz - 720) + Xz + gs + cs ≤ (P.wtP : ℤ) + 8 - 46085 := by
  have hk2 : 2 ≤ 8 := by omega
  have hw : ∀ C : ActualComponent P, (actualGeom hP C).WeightEquations 8 :=
    fun C => actualComponentGeometry_weightEquations hP (by omega) C
  have hsumT : ∑ C : ActualComponent P, (actualGeom hP C).t = ((8 - 1).factorial : ℤ) :=
    sum_actual_component_t hP hk2
  have hsumP : ∑ C : ActualComponent P, (actualGeom hP C).pValue =
      (actualBaseline P : ℤ) + 1 + (actualMu (distinguishedComponent hP hk2) : ℤ) :=
    sum_actual_component_pValue hP hk2
  obtain ⟨Rz, hRz⟩ : ∃ Rz : ℤ, Rz = ∑ C : ActualComponent P, (actualGeom hP C).r := ⟨_, rfl⟩
  obtain ⟨Xz, hXz⟩ : ∃ Xz : ℤ, Xz = ∑ C : ActualComponent P, (actualGeom hP C).x := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ Dz : ℤ, Dz = ∑ C : ActualComponent P, (actualGeom hP C).Delta := ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ Gz : ℤ, Gz = ∑ C : ActualComponent P, ((actualGeom hP C).mu - 2) :=
    ⟨_, rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ gs : ℤ, gs = ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  have hF1 : ((8 - 1).factorial : ℤ) = 7 * Rz - Dz := by
    rw [← hsumT, hRz, hDz, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun C _ => by simpa using (hw C).1)
  have hF2 : (actualBaseline P : ℤ) + 1 + (actualMu (distinguishedComponent hP hk2) : ℤ) =
      9 * ((8 - 1).factorial : ℤ) + Rz + Xz + Gz := by
    rw [← hsumP, ← hsumT, hRz, hXz, hGz, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    have h2 := (hw C).2
    norm_num at h2 ⊢
    linarith
  have hmu : ∀ C : ActualComponent P, (actualGeom hP C).mu = (compMinto (F P) C.1 : ℤ) := by
    intro C
    show ((actualComponentPath hP C).minto : ℤ) = _
    rw [actualComponentPath_minto hP C]
  have hterm : ∀ C : ActualComponent P, (actualGeom hP C).mu - 2 =
      ((gap (by omega) hP C : ℕ) : ℤ) +
      (if C = actualRootComponent hP hk2 then
        (compMinto (F P) (actualRootComponent hP hk2).1 : ℤ) - 2 else 0) := by
    intro C
    rw [hmu C]
    by_cases hC : C = actualRootComponent hP hk2
    · have hg : gap (by omega) hP C = 0 := by unfold gap; rw [ite_eq_left hC]
      rw [ite_eq_left hC, hg, hC]; simp
    · have h2 := two_le_minto_of_ne_root (by omega : 5 ≤ 8) hP hC
      have hg : gap (by omega) hP C = compMinto (F P) C.1 - 2 := by unfold gap; rw [ite_eq_right hC]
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
  have h7f : ((8 - 1).factorial : ℤ) = 5040 := by decide
  have hI0 : (0 : ℤ) ≤ (actualTerminalIndicatorCore P : ℤ) := Int.natCast_nonneg _
  have hDz0 : 0 ≤ Dz := by
    rw [hDz]; exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hXz0 : 0 ≤ Xz := by
    rw [hXz]; exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hgs0 : 0 ≤ gs := by
    rw [hgs]; exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hcs0 : (0 : ℤ) ≤ (actualChainCostSumCore hP hk2 : ℤ) := Int.natCast_nonneg _
  rw [h7f] at hF1 hF2
  rw [hGap] at hF2
  rw [hmur] at hbud
  dsimp only
  rw [← hRz, ← hDz, ← hXz, ← hgs]
  refine ⟨by linarith, hDz0, hXz0, hgs0, hcs0, by linarith⟩

/-- **Master Theorem D inequality** for a `σ²`-reduced Hamiltonian path at `k = 8`. -/
theorem reduced_path_theoremD_8 {a b c : ℕ} (hpar : TheoremDParams a b c)
    (hLin : N8SandwichedLinear a b c) {P : HPath 8}
    (hP : P.IsHamiltonian) (hred : Sigma2Reduced P) :
    let Rz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).r
    let Dz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).Delta
    let Xz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).x
    let gs : ℤ := ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)
    let cs : ℤ := (actualChainCostSumCore hP (by omega) : ℤ)
    2 * (a : ℤ) * Rz ≤ 2 * (b : ℤ) * Dz + 2 * (c : ℤ) * (1 + Xz + gs + cs) := by
  have hcapC : ∀ C : ActualComponent P,
      2 * (a : ℤ) * (actualGeom hP C).r ≤
        2 * (b : ℤ) * (actualGeom hP C).Delta +
        2 * (c : ℤ) * (actualGeom hP C).x +
        tailPD a b c hP C + headPD a b c hP C := fun C =>
    component_capacity_D hpar hLin (actualComponentPath_stronglyExitless hP (by omega) C)
  have hcap :
      2 * (a : ℤ) * (∑ C : ActualComponent P, (actualGeom hP C).r) ≤
        2 * (b : ℤ) * (∑ C : ActualComponent P, (actualGeom hP C).Delta) +
        2 * (c : ℤ) * (∑ C : ActualComponent P, (actualGeom hP C).x) +
        (∑ C : ActualComponent P, tailPD a b c hP C) +
        (∑ C : ActualComponent P, headPD a b c hP C) := by
    have h := Finset.sum_le_sum (fun (C : ActualComponent P) (_ : C ∈ Finset.univ) => hcapC C)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hu1 : -2 * ((b : ℤ) - (a : ℤ)) ≤ 0 := by
    have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hpar.a_le_b
    linarith
  have hu2 : 2 * ((c : ℤ) + 2 * (a : ℤ) - 8 * (b : ℤ)) ≤ 0 := by
    have h8 : (c : ℤ) + 2 * (a : ℤ) ≤ 8 * (b : ℤ) := by
      exact_mod_cast hpar.c_add_two_a_le_eight_b
    linarith
  have hJ := sum_prices_le_D_refined hpar hu1 hu2 hP hred
  have hpaidZ : ((paidJunc hP).card : ℤ) ≤
      (actualChainCostSumCore hP (by omega) : ℤ) +
        ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ) := by
    exact_mod_cast card_paidJunc_le hP
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  dsimp only
  nlinarith

/-! ## 7. Tight `p = 2` Extraction of Three Sandwiched Blocks -/

theorem flatMap_length_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem flatMap_map_sum_eq_sum {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem sum_map_toList_eq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- At `p = 2` with `P.wtP + 8 ≤ 46133`, Line 1 (`4 * r ≤ 9 * d + 56`) forces `Rz = 766`,
`Dz = 322`, zero unpaid `μ = 2` junctions, and exactly `3` chains across all components,
every one of which is a genuine `N8SandwichedBlock`. -/
theorem exists_three_sandwiched_of_p2 (hL1 : N8SandwichedLinear 4 9 56)
    {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P)
    (hwt : P.wtP + 8 ≤ 46133)
    (hp2 : (∑ C : ActualComponent P, (actualGeom hP C).x) +
      (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
      (actualChainCostSumCore hP (by omega) : ℤ) = 2) :
    ∃ (L₁ L₂ L₃ : List (List (Vtx 8))) (R₁ W₁ R₁' R₂ W₂ R₂' R₃ W₃ R₃' : List ℕ),
      N8SandwichedBlock L₁ R₁ W₁ R₁' ∧
      N8SandwichedBlock L₂ R₂ W₂ R₂' ∧
      N8SandwichedBlock L₃ R₃ W₃ R₃' ∧
      (R₁ ++ W₁ ++ R₁').length + (R₂ ++ W₂ ++ R₂').length + (R₃ ++ W₃ ++ R₃').length = 766 ∧
      (R₁ ++ W₁ ++ R₁').sum + (R₂ ++ W₂ ++ R₂').sum + (R₃ ++ W₃ ++ R₃').sum = 322 := by
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hL1_global := reduced_path_theoremD_8 theoremDParams_line1 hL1 hP hred
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  set Rz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).r
  set Dz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).Delta
  set Xz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).x
  set gs : ℤ := ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)
  set cs : ℤ := (actualChainCostSumCore hP (by omega) : ℤ)
  have hRz766 : Rz = 766 := by omega
  have hDz322 : Dz = 322 := by omega
  -- Refine capacity with `componentPositiveSeams` and `unpaidJunc` credit `-10`
  have hcapC : ∀ C : ActualComponent P,
      8 * (actualGeom hP C).r ≤
        18 * (actualGeom hP C).Delta +
        112 * (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ) +
        tailPD 4 9 56 hP C + headPD 4 9 56 hP C := fun C =>
    component_capacity_D_cuts theoremDParams_line1 hL1
      (actualComponentPath_stronglyExitless hP (by omega) C)
  have hcap :
      8 * Rz ≤
        18 * Dz +
        112 * (∑ C : ActualComponent P,
          (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ)) +
        (∑ C : ActualComponent P, tailPD 4 9 56 hP C) +
        (∑ C : ActualComponent P, headPD 4 9 56 hP C) := by
    have h := Finset.sum_le_sum (fun (C : ActualComponent P) (_ : C ∈ Finset.univ) => hcapC C)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hJ := sum_prices_le_D_refined theoremDParams_line1
    (u := -10) (by norm_num) (by norm_num) hP hred
  have hseams_le :
      (∑ C : ActualComponent P,
        (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ)) ≤ Xz := by
    apply Finset.sum_le_sum
    intro C _
    change (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ) ≤
      ((componentSeamResidual (actualComponentPath hP C) : ℕ) : ℤ)
    exact_mod_cast componentPositiveSeams_card_le_residual (p := actualComponentPath hP C)
  have hpaid_le : ((paidJunc hP).card : ℤ) ≤ cs + gs := by
    change ((paidJunc hP).card : ℤ) ≤
      (actualChainCostSumCore hP (by omega) : ℤ) +
        ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)
    rw [← Nat.cast_sum, ← Nat.cast_add]
    exact_mod_cast card_paidJunc_le hP
  have hunpaid0 : (0 : ℤ) ≤ ((unpaidJunc hP).card : ℤ) := Int.natCast_nonneg _
  have hunpaid_zero : (unpaidJunc hP).card = 0 := by
    have : ((unpaidJunc hP).card : ℤ) = 0 := by omega
    exact_mod_cast this
  have hseams_paid_eq :
      (∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card) +
        (paidJunc hP).card = 2 := by
    have hZ :
        ((∑ C : ActualComponent P,
          (componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ) +
        ((paidJunc hP).card : ℤ) = 2 := by
      push_cast at hseams_le hcap ⊢
      omega
    exact_mod_cast hZ
  -- Choose the chain partition for each component and flatten across all components
  let chainsOf : (C : ActualComponent P) →
      List (ExactWeightThreePieceChain (actualComponentPath hP C)) :=
    fun C => Classical.choose
      (exists_componentExactWeightThreeChainPartition (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C))
  have hflat : ∀ C : ActualComponent P,
      ((chainsOf C).map ExactWeightThreePieceChain.pieces).flatten =
        componentIntervalPieces (actualComponentPath hP C) (by omega)
          (actualComponentPath_stronglyExitless hP (by omega) C) :=
    fun C => (Classical.choose_spec
      (exists_componentExactWeightThreeChainPartition (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C))).1
  have hlen_ch : ∀ C : ActualComponent P,
      (chainsOf C).length = (componentPositiveSeams (actualComponentPath hP C)).card + 1 :=
    fun C => (Classical.choose_spec
      (exists_componentExactWeightThreeChainPartition (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C))).2
  let S : List (ActualComponent P) := Finset.univ.toList
  let allChains : List (Sigma fun C : ActualComponent P =>
      ExactWeightThreePieceChain (actualComponentPath hP C)) :=
    S.flatMap fun C => (chainsOf C).map fun ch => ⟨C, ch⟩
  have hall_len : allChains.length = 3 := by
    rw [flatMap_length_eq_sum]
    have hmap : S.map (fun C => ((chainsOf C).map (fun ch =>
        (⟨C, ch⟩ : Sigma fun C : ActualComponent P =>
          ExactWeightThreePieceChain (actualComponentPath hP C)))).length) =
        S.map (fun C => (chainsOf C).length) := by
      apply List.map_congr_left
      intro C _; simp
    rw [hmap, sum_map_toList_eq]
    have hsum_len : ∑ C : ActualComponent P, (chainsOf C).length =
        (∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card) +
          Fintype.card (ActualComponent P) := by
      calc ∑ C : ActualComponent P, (chainsOf C).length
          = ∑ C : ActualComponent P,
              ((componentPositiveSeams (actualComponentPath hP C)).card + 1) :=
            Finset.sum_congr rfl (fun C _ => hlen_ch C)
        _ = (∑ C : ActualComponent P,
              (componentPositiveSeams (actualComponentPath hP C)).card) +
            Fintype.card (ActualComponent P) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    have hcard := card_paid_add_unpaid_add_one hP
    omega
  have hall_r : (allChains.map (fun e => e.2.pieces.length)).sum = 766 := by
    rw [flatMap_map_sum_eq_sum]
    have hmap : S.map (fun C => (((chainsOf C).map (fun ch =>
          (⟨C, ch⟩ : Sigma fun C : ActualComponent P =>
            ExactWeightThreePieceChain (actualComponentPath hP C)))).map
          (fun e => e.2.pieces.length)).sum) =
        S.map (fun C => componentPieceCount (actualComponentPath hP C)) := by
      apply List.map_congr_left
      intro C _
      rw [List.map_map]
      exact exactWeightThreeChainPartition_pieceCount_sum (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C) (chainsOf C) (hflat C)
    rw [hmap, sum_map_toList_eq]
    have hZ : ((∑ C : ActualComponent P,
        componentPieceCount (actualComponentPath hP C) : ℕ) : ℤ) = 766 := by
      push_cast
      exact hRz766
    exact_mod_cast hZ
  have hall_d : (allChains.map (fun e => pieceListTotalDeficit e.2.pieces)).sum = 322 := by
    rw [flatMap_map_sum_eq_sum]
    have hmap : S.map (fun C => (((chainsOf C).map (fun ch =>
          (⟨C, ch⟩ : Sigma fun C : ActualComponent P =>
            ExactWeightThreePieceChain (actualComponentPath hP C)))).map
          (fun e => pieceListTotalDeficit e.2.pieces)).sum) =
        S.map (fun C => componentPieceDeficit (actualComponentPath hP C)) := by
      apply List.map_congr_left
      intro C _
      rw [List.map_map]
      exact exactWeightThreeChainPartition_totalDeficit_sum (by omega : 4 ≤ 8)
        (actualComponentPath_stronglyExitless hP (by omega) C) (chainsOf C) (hflat C)
    rw [hmap, sum_map_toList_eq]
    have hZ : ((∑ C : ActualComponent P,
        componentPieceDeficit (actualComponentPath hP C) : ℕ) : ℤ) = 322 := by
      push_cast
      exact hDz322
    exact_mod_cast hZ
  -- Destructure `allChains = [e₁, e₂, e₃]`
  match hAC : allChains with
  | [e₁, e₂, e₃] =>
    rw [hAC] at hall_r hall_d
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hall_r hall_d
    have hbd : ∀ (e : Sigma fun C : ActualComponent P =>
        ExactWeightThreePieceChain (actualComponentPath hP C)),
        8 * (e.2.pieces.length : ℤ) ≤
          18 * ((pieceListTotalDeficit e.2.pieces : ℕ) : ℤ) + 112 := by
      intro e
      have h := chain_capacity_D_actual theoremDParams_line1 hL1
        (actualComponentPath_stronglyExitless hP (by omega) e.1) e.2
      have h1 := chainPriceD_le theoremDParams_line1
        (firstNatValue ComponentIntervalPiece.deficit e.2.pieces)
      have h2 := chainPriceD_le theoremDParams_line1
        (lastNatValue ComponentIntervalPiece.deficit e.2.pieces)
      norm_num at h h1 h2
      linarith
    have hb1 := hbd e₁
    have hb2 := hbd e₂
    have hb3 := hbd e₃
    rcases chain_sandwiched_or_slack_line1 hL1
        (actualComponentPath_stronglyExitless hP (by omega) e₁.1) e₁.2 with
      ⟨R₁, W₁, R₁', hD₁, hB₁⟩ | hslack₁
    · rcases chain_sandwiched_or_slack_line1 hL1
          (actualComponentPath_stronglyExitless hP (by omega) e₂.1) e₂.2 with
        ⟨R₂, W₂, R₂', hD₂, hB₂⟩ | hslack₂
      · rcases chain_sandwiched_or_slack_line1 hL1
            (actualComponentPath_stronglyExitless hP (by omega) e₃.1) e₃.2 with
          ⟨R₃, W₃, R₃', hD₃, hB₃⟩ | hslack₃
        · refine ⟨e₁.2.pieces.map pieceEntries, e₂.2.pieces.map pieceEntries,
            e₃.2.pieces.map pieceEntries, R₁, W₁, R₁', R₂, W₂, R₂', R₃, W₃, R₃',
            hB₁, hB₂, hB₃, ?_, ?_⟩
          · have hl₁ : (R₁ ++ W₁ ++ R₁').length = e₁.2.pieces.length := by
              rw [← hD₁, List.length_map]
            have hl₂ : (R₂ ++ W₂ ++ R₂').length = e₂.2.pieces.length := by
              rw [← hD₂, List.length_map]
            have hl₃ : (R₃ ++ W₃ ++ R₃').length = e₃.2.pieces.length := by
              rw [← hD₃, List.length_map]
            omega
          · have hs₁ : (R₁ ++ W₁ ++ R₁').sum = pieceListTotalDeficit e₁.2.pieces := by
              rw [← hD₁]; rfl
            have hs₂ : (R₂ ++ W₂ ++ R₂').sum = pieceListTotalDeficit e₂.2.pieces := by
              rw [← hD₂]; rfl
            have hs₃ : (R₃ ++ W₃ ++ R₃').sum = pieceListTotalDeficit e₃.2.pieces := by
              rw [← hD₃]; rfl
            omega
        · omega
      · omega
    · omega
  | [] => rw [hAC] at hall_len; simp at hall_len
  | [_] => rw [hAC] at hall_len; simp at hall_len
  | [_, _] => rw [hAC] at hall_len; simp at hall_len
  | _ :: _ :: _ :: _ :: _ => rw [hAC] at hall_len; simp at hall_len

/-! ## 8. Tight Zone Contradictions and Almanac `LowerBoundAt 8 46134` Theorems -/

/-- Main `p = 2` zone contradiction under `N8SandwichedLine1Zone`. -/
theorem p2_tight_zone_contradiction_opt
    {r₁ d₁ r₂ d₂ r₃ d₃ : ℕ}
    (hr : r₁ + r₂ + r₃ = 766) (hd : d₁ + d₂ + d₃ = 322)
    (h₁ : 4 * r₁ ≤ 9 * d₁ + 56 ∧ (105 ≤ d₁ → 4 * r₁ ≤ 9 * d₁ + 54) ∧
      (111 ≤ d₁ → 4 * r₁ ≤ 9 * d₁ + 53))
    (h₂ : 4 * r₂ ≤ 9 * d₂ + 56 ∧ (105 ≤ d₂ → 4 * r₂ ≤ 9 * d₂ + 54) ∧
      (111 ≤ d₂ → 4 * r₂ ≤ 9 * d₂ + 53))
    (h₃ : 4 * r₃ ≤ 9 * d₃ + 56 ∧ (105 ≤ d₃ → 4 * r₃ ≤ 9 * d₃ + 54) ∧
      (111 ≤ d₃ → 4 * r₃ ≤ 9 * d₃ + 53)) : False := by
  by_cases h1a : 111 ≤ d₁ <;> by_cases h2a : 111 ≤ d₂ <;> by_cases h3a : 111 ≤ d₃ <;>
  by_cases h1b : 105 ≤ d₁ <;> by_cases h2b : 105 ≤ d₂ <;> by_cases h3b : 105 ≤ d₃ <;>
  omega

/-- Backup `p = 2` zone contradiction under Halfar's `(17, 38, 264)` + `109 ≤ d` zone. -/
theorem p2_tight_zone_contradiction_halfar
    {r₁ d₁ r₂ d₂ r₃ d₃ : ℕ}
    (hr : r₁ + r₂ + r₃ = 766) (hd : d₁ + d₂ + d₃ = 322)
    (hl1₁ : 4 * r₁ ≤ 9 * d₁ + 56) (hl1₂ : 4 * r₂ ≤ 9 * d₂ + 56) (hl1₃ : 4 * r₃ ≤ 9 * d₃ + 56)
    (hl2₁ : 17 * r₁ ≤ 38 * d₁ + 264) (hl2₂ : 17 * r₂ ≤ 38 * d₂ + 264)
    (hl2₃ : 17 * r₃ ≤ 38 * d₃ + 264)
    (hz₁ : 109 ≤ d₁ → 9 * d₁ + 54 ≤ 4 * r₁ → 17 * r₁ ≤ 38 * d₁ + 257)
    (hz₂ : 109 ≤ d₂ → 9 * d₂ + 54 ≤ 4 * r₂ → 17 * r₂ ≤ 38 * d₂ + 257)
    (hz₃ : 109 ≤ d₃ → 9 * d₃ + 54 ≤ 4 * r₃ → 17 * r₃ ≤ 38 * d₃ + 257) : False := by
  have hle104 : ∀ r d : ℕ, 4 * r = 9 * d + 56 → 17 * r ≤ 38 * d + 264 → d ≤ 104 := by
    intro r d h1 h2; omega
  have hcases :
      (4 * r₂ = 9 * d₂ + 56 ∧ 4 * r₃ = 9 * d₃ + 56) ∨
      (4 * r₁ = 9 * d₁ + 56 ∧ 4 * r₃ = 9 * d₃ + 56) ∨
      (4 * r₁ = 9 * d₁ + 56 ∧ 4 * r₂ = 9 * d₂ + 56) ∨
      (4 * r₃ = 9 * d₃ + 56) ∨ (4 * r₂ = 9 * d₂ + 56) ∨ (4 * r₁ = 9 * d₁ + 56) := by
    omega
  rcases hcases with ⟨h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h2⟩ | h3 | h2 | h1
  · have := hle104 r₂ d₂ h2 hl2₂; have := hle104 r₃ d₃ h3 hl2₃
    have := hz₁ (by omega) (by omega); omega
  · have := hle104 r₁ d₁ h1 hl2₁; have := hle104 r₃ d₃ h3 hl2₃
    have := hz₂ (by omega) (by omega); omega
  · have := hle104 r₁ d₁ h1 hl2₁; have := hle104 r₂ d₂ h2 hl2₂
    have := hz₃ (by omega) (by omega); omega
  · have := hle104 r₃ d₃ h3 hl2₃
    by_cases h : 109 ≤ d₁
    · have := hz₁ h (by omega); omega
    · have := hz₂ (by omega) (by omega); omega
  · have := hle104 r₂ d₂ h2 hl2₂
    by_cases h : 109 ≤ d₁
    · have := hz₁ h (by omega); omega
    · have := hz₃ (by omega) (by omega); omega
  · have := hle104 r₁ d₁ h1 hl2₁
    by_cases h : 109 ≤ d₂
    · have := hz₂ h (by omega); omega
    · have := hz₃ (by omega) (by omega); omega

/-- Backup `p = 2` zone contradiction under `(21, 47, 321)` + Halfar-style `108 ≤ d` zone. -/
theorem p2_tight_zone_contradiction_opt_halfar
    {r₁ d₁ r₂ d₂ r₃ d₃ : ℕ}
    (hr : r₁ + r₂ + r₃ = 766) (hd : d₁ + d₂ + d₃ = 322)
    (hl1₁ : 4 * r₁ ≤ 9 * d₁ + 56) (hl1₂ : 4 * r₂ ≤ 9 * d₂ + 56) (hl1₃ : 4 * r₃ ≤ 9 * d₃ + 56)
    (hl2₁ : 21 * r₁ ≤ 47 * d₁ + 321) (hl2₂ : 21 * r₂ ≤ 47 * d₂ + 321)
    (hl2₃ : 21 * r₃ ≤ 47 * d₃ + 321)
    (hz₁ : 108 ≤ d₁ → 9 * d₁ + 54 ≤ 4 * r₁ → 21 * r₁ ≤ 47 * d₁ + 311)
    (hz₂ : 108 ≤ d₂ → 9 * d₂ + 54 ≤ 4 * r₂ → 21 * r₂ ≤ 47 * d₂ + 311)
    (hz₃ : 108 ≤ d₃ → 9 * d₃ + 54 ≤ 4 * r₃ → 21 * r₃ ≤ 47 * d₃ + 311) : False := by
  have hle104 : ∀ r d : ℕ, 4 * r = 9 * d + 56 → 21 * r ≤ 47 * d + 321 →
      (108 ≤ d → 9 * d + 54 ≤ 4 * r → 21 * r ≤ 47 * d + 311) → d ≤ 104 := by
    intro r d h1 h2 h3
    by_cases h : 108 ≤ d
    · have := h3 h (by omega); omega
    · omega
  have hcases :
      (4 * r₁ = 9 * d₁ + 54 ∧ 4 * r₂ = 9 * d₂ + 56 ∧ 4 * r₃ = 9 * d₃ + 56) ∨
      (4 * r₁ = 9 * d₁ + 56 ∧ 4 * r₂ = 9 * d₂ + 54 ∧ 4 * r₃ = 9 * d₃ + 56) ∨
      (4 * r₁ = 9 * d₁ + 56 ∧ 4 * r₂ = 9 * d₂ + 56 ∧ 4 * r₃ = 9 * d₃ + 54) ∨
      (4 * r₁ = 9 * d₁ + 55 ∧ 4 * r₂ = 9 * d₂ + 55 ∧ 4 * r₃ = 9 * d₃ + 56) ∨
      (4 * r₁ = 9 * d₁ + 55 ∧ 4 * r₂ = 9 * d₂ + 56 ∧ 4 * r₃ = 9 * d₃ + 55) ∨
      (4 * r₁ = 9 * d₁ + 56 ∧ 4 * r₂ = 9 * d₂ + 55 ∧ 4 * r₃ = 9 * d₃ + 55) := by
    omega
  rcases hcases with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := hle104 r₂ d₂ h2 hl2₂ hz₂; have := hle104 r₃ d₃ h3 hl2₃ hz₃
    have := hz₁ (by omega) (by omega); omega
  · have := hle104 r₁ d₁ h1 hl2₁ hz₁; have := hle104 r₃ d₃ h3 hl2₃ hz₃
    have := hz₂ (by omega) (by omega); omega
  · have := hle104 r₁ d₁ h1 hl2₁ hz₁; have := hle104 r₂ d₂ h2 hl2₂ hz₂
    have := hz₃ (by omega) (by omega); omega
  · have := hle104 r₃ d₃ h3 hl2₃ hz₃
    by_cases h : 109 ≤ d₁
    · have := hz₁ (by omega) (by omega); omega
    · have := hz₂ (by omega) (by omega); omega
  · have := hle104 r₂ d₂ h2 hl2₂ hz₂
    by_cases h : 109 ≤ d₁
    · have := hz₁ (by omega) (by omega); omega
    · have := hz₃ (by omega) (by omega); omega
  · have := hle104 r₁ d₁ h1 hl2₁ hz₁
    by_cases h : 109 ≤ d₂
    · have := hz₂ (by omega) (by omega); omega
    · have := hz₃ (by omega) (by omega); omega

/-- Standard Almanac bridge from `σ²`-reduced Hamiltonian paths at `k = 8` to
`Almanac.LowerBoundAt 8 46134`. -/
theorem lower_eight_46134_of_reduced_pathwise
    (hred : ∀ P : HPath 8, P.IsHamiltonian → Sigma2Reduced P → 46134 ≤ P.wtP + 8) :
    Almanac.LowerBoundAt 8 46134 := by
  have hpath : ∀ P : HPath 8, P.IsHamiltonian → 46134 ≤ P.wtP + 8 := by
    intro P hP
    obtain ⟨Q, hQ, hQred, hwt⟩ := sigma2_reduced_normal_form (by omega : 3 ≤ 8) hP
    have := hred Q hQ hQred
    omega
  have hssuper : 46134 ≤ Hunter.Ssuper 8 :=
    ssuper_ge_of_pathwise (by omega : 1 ≤ 8) (fun P hP => hpath P hP)
  have hcovers : ∀ w : List (Fin 8), Covers w → 46134 ≤ w.length :=
    (SuperpermBridge.hunter_le_ssuper_iff (by norm_num : 0 < 8)).mp hssuper
  intro w hw
  exact hcovers w (by
    intro p hlen hnd
    obtain ⟨u, v, huv⟩ := hw p hnd hlen
    exact ⟨u, v, huv.symm⟩)

/-- **Main Theorem (`n = 8`, `S(8) ≥ 46134`)**: from `N8SandwichedLine1Zone` and
`N8SandwichedLine2Opt` to `Almanac.LowerBoundAt 8 46134`. -/
theorem lower_eight_46134_of_sandwiched_lines
    (h1 : N8SandwichedLine1Zone) (h2 : N8SandwichedLine2Opt) :
    Almanac.LowerBoundAt 8 46134 := by
  apply lower_eight_46134_of_reduced_pathwise
  intro P hP hred
  by_contra hlt
  have hwt : P.wtP + 8 ≤ 46133 := by omega
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hL1 := reduced_path_theoremD_8 theoremDParams_line1 h1.toLinear hP hred
  have hL2 := reduced_path_theoremD_8 theoremDParams_line2_opt h2.toLinear hP hred
  have hp2 : (∑ C : ActualComponent P, (actualGeom hP C).x) +
      (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
      (actualChainCostSumCore hP (by omega) : ℤ) = 2 := by omega
  obtain ⟨L₁, L₂, L₃, R₁, W₁, R₁', R₂, W₂, R₂', R₃, W₃, R₃', hB₁, hB₂, hB₃, hr, hd⟩ :=
    exists_three_sandwiched_of_p2 h1.toLinear hP hred hwt hp2
  exact p2_tight_zone_contradiction_opt hr hd
    (h1 L₁ R₁ W₁ R₁' hB₁) (h1 L₂ R₂ W₂ R₂' hB₂) (h1 L₃ R₃ W₃ R₃' hB₃)

/-- **Backup Halfar Theorem (`n = 8`, `S(8) ≥ 46134`)**: from `4*r ≤ 9*d + 56`,
`17*r ≤ 38*d + 264`, and `109 ≤ d → 9*d + 54 ≤ 4*r → 17*r ≤ 38*d + 257`. -/
theorem lower_eight_46134_of_sandwiched_lines_halfar
    (h1 : N8SandwichedLinear 4 9 56)
    (h2 : N8SandwichedLine2Halfar)
    (hz : N8SandwichedZoneHalfar) :
    Almanac.LowerBoundAt 8 46134 := by
  apply lower_eight_46134_of_reduced_pathwise
  intro P hP hred
  by_contra hlt
  have hwt : P.wtP + 8 ≤ 46133 := by omega
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hL1 := reduced_path_theoremD_8 theoremDParams_line1 h1 hP hred
  have hL2 := reduced_path_theoremD_8 theoremDParams_line2_halfar h2 hP hred
  have hp2 : (∑ C : ActualComponent P, (actualGeom hP C).x) +
      (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
      (actualChainCostSumCore hP (by omega) : ℤ) = 2 := by omega
  obtain ⟨L₁, L₂, L₃, R₁, W₁, R₁', R₂, W₂, R₂', R₃, W₃, R₃', hB₁, hB₂, hB₃, hr, hd⟩ :=
    exists_three_sandwiched_of_p2 h1 hP hred hwt hp2
  exact p2_tight_zone_contradiction_halfar hr hd
    (h1 L₁ R₁ W₁ R₁' hB₁) (h1 L₂ R₂ W₂ R₂' hB₂) (h1 L₃ R₃ W₃ R₃' hB₃)
    (h2 L₁ R₁ W₁ R₁' hB₁) (h2 L₂ R₂ W₂ R₂' hB₂) (h2 L₃ R₃ W₃ R₃' hB₃)
    (hz L₁ R₁ W₁ R₁' hB₁) (hz L₂ R₂ W₂ R₂' hB₂) (hz L₃ R₃ W₃ R₃' hB₃)

/-- **Backup Opt-Halfar Theorem (`n = 8`, `S(8) ≥ 46134`)**: from `4*r ≤ 9*d + 56`,
`21*r ≤ 47*d + 321`, and `108 ≤ d → 9*d + 54 ≤ 4*r → 21*r ≤ 47*d + 311`. -/
theorem lower_eight_46134_of_sandwiched_lines_opt_halfar
    (h1 : N8SandwichedLinear 4 9 56)
    (h2 : N8SandwichedLine2Opt)
    (hz : N8SandwichedZoneOptHalfar) :
    Almanac.LowerBoundAt 8 46134 := by
  apply lower_eight_46134_of_reduced_pathwise
  intro P hP hred
  by_contra hlt
  have hwt : P.wtP + 8 ≤ 46133 := by omega
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hL1 := reduced_path_theoremD_8 theoremDParams_line1 h1 hP hred
  have hL2 := reduced_path_theoremD_8 theoremDParams_line2_opt h2.toLinear hP hred
  have hp2 : (∑ C : ActualComponent P, (actualGeom hP C).x) +
      (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
      (actualChainCostSumCore hP (by omega) : ℤ) = 2 := by omega
  obtain ⟨L₁, L₂, L₃, R₁, W₁, R₁', R₂, W₂, R₂', R₃, W₃, R₃', hB₁, hB₂, hB₃, hr, hd⟩ :=
    exists_three_sandwiched_of_p2 h1 hP hred hwt hp2
  exact p2_tight_zone_contradiction_opt_halfar hr hd
    (h1 L₁ R₁ W₁ R₁' hB₁) (h1 L₂ R₂ W₂ R₂' hB₂) (h1 L₃ R₃ W₃ R₃' hB₃)
    (h2 L₁ R₁ W₁ R₁' hB₁) (h2 L₂ R₂ W₂ R₂' hB₂) (h2 L₃ R₃ W₃ R₃' hB₃)
    (hz L₁ R₁ W₁ R₁' hB₁) (hz L₂ R₂ W₂ R₂' hB₂) (hz L₃ R₃ W₃ R₃' hB₃)

end Superperm.SmallN.N8TheoremDBridge

#print axioms Superperm.SmallN.N8TheoremDBridge.chain_capacity_D_list
#print axioms Superperm.SmallN.N8TheoremDBridge.component_capacity_D_cuts
#print axioms Superperm.SmallN.N8TheoremDBridge.reduced_path_theoremD_8
#print axioms Superperm.SmallN.N8TheoremDBridge.exists_three_sandwiched_of_p2
#print axioms Superperm.SmallN.N8TheoremDBridge.lower_eight_46134_of_sandwiched_lines
#print axioms Superperm.SmallN.N8TheoremDBridge.lower_eight_46134_of_sandwiched_lines_halfar
#print axioms Superperm.SmallN.N8TheoremDBridge.lower_eight_46134_of_sandwiched_lines_opt_halfar
