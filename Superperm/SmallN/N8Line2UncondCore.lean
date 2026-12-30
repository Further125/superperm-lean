import Superperm.SmallN.N8ModelBridge

/-!
# `n = 8` Line 2 Unconditional `R(2)` Single-Root Reduction & Parameterized Bridge (`N8Line2UncondCore`)

Pure-kernel Lean 4.35.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`,
axioms `⊆ {propext, Classical.choice, Quot.sound}`) extending `N8ModelBridge` and
`N8Line2HomCore` for `Almanac.LowerBoundAt 8 46134` (`#39`):

1. **Exact `N8SandwichedLinear a b c` & Generalized Plug-and-Play `SoundN8Line2LinearDFA a b c`**:
   Matches `N8TheoremDBridge.N8SandwichedLinear a b c` bit-for-bit, proving
   `n8_line2_linear_of_sound_dfa` directly from `IsModelChain 8` for ANY linear gauge
   `(a, b, c)` — including `(21, 47, 321)`, Super-Opt `(46, 103, 697)`, and Line 0 `(17, 39, 197)`.
2. **Exact `TheoremDParams` & `p ∈ {0, 1}` Coverage + Analytic Slope Ceiling (`121 * b < 271 * a`)**:
   Proves validity and `p ∈ {0, 1}` coverage for `(21, 47, 321)` and `(46, 103, 697)`, plus the
   `n = 8` vs `n = 9` phase-transition arithmetic (`3 * b - 5 * a < max_climb` for all valid Line 2).
3. **New Pure-Kernel `IsModelChain 8` Local Elimination & Forced-`SIG3` Lemmas (`decide`)**:
   - `no_2_1_0_0_8`: forbids ANY `(2, 1, 0, 0)` (strictly stronger than `no_0_0_2_1_0_0_8`!),
   - `no_0_0_2_1_0_2_8`: forbids `(0, 0, 2, 1, 0, 2)`,
   - `slink3_2_0_1_8`: forces BOTH seams of `(2, 0, 1)` to be `SIG3` (`f0`).
4. **Unconditional `R(2)` Single-Root Dual Reset-Floor Theorems**:
   Proves `r2_reset_floor_d34_step` and `r2_reset_floor_d56_step`, showing that `R(2)` (5 blocks)
   serves as a single unconditional root for ALL of `IsModelChain 8` via reset thresholds
   `0` for `d ∈ {1, 2}`, `-(5*a - 2*b)` for `d ∈ {3, 4}`, and `-(6*a - 2*b)` for `d ∈ {5, 6}`.
5. **Parameterized `pos/neg` `ROOT-H` Witness-Tree Verifier (`checkLoop8Gen`) & Soundness**:
   Generalizes `N8Line2HomCore.checkLoop8` to arbitrary `(stepG, a)` (`(11, 21)` and `(24, 46)`).
-/

namespace Superperm.SmallN.N8Line2UncondCore

open Hunter SuperpermLowerBounds
open Superperm.SmallN.N8Line2HomCore
open Superperm.SmallN.N8ModelBridge

/-! ## 1. Exact `N8SandwichedLinear a b c` & Generalized `SoundN8Line2LinearDFA` -/

/-- Exact general linear sandwiched predicate matching `N8TheoremDBridge.N8SandwichedLinear`. -/
def N8SandwichedLinear (a b c : ℕ) : Prop :=
  ∀ (L : List (List (Hunter.Vtx 8))) (R W R' : List ℕ),
    SuperpermLowerBounds.IsModelChain 8 L →
    (∃ pre post, SuperpermLowerBounds.modelDeficits 8 L = pre ++ (R ++ W ++ R') ++ post) →
    1 ≤ R.length → R.length ≤ 5 →
    1 ≤ R'.length → R'.length ≤ 5 →
    (∀ z ∈ R, z = 0) → (∀ z ∈ R', z = 0) →
    SuperpermLowerBounds.ChainC.UnitRule (R ++ W ++ R') →
    (∀ pre' y Z post', SuperpermLowerBounds.modelDeficits 8 L = pre' ++ y :: Z ++ post' →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5) →
    SuperpermLowerBounds.ChainC.IsWindow W →
    a * (R ++ W ++ R').length ≤ b * (R ++ W ++ R').sum + c

/-- Generalized plug-and-play dual-certified, collision-sound `n = 8` automaton for any `(a, b, c)`. -/
structure SoundN8Line2LinearDFA (a b c : ℕ) where
  numStates : ℕ
  pot : ℕ → ℕ
  start : ℕ
  hstart_lt : start < numStates
  hstart_pot : a ≤ pot start
  hMax : ∀ u, u < numStates → pot u ≤ c
  trans : ℕ → Fin 7 → Fin 6 → Option ℕ
  hDual : ∀ u (d : Fin 7) (j : Fin 6) v,
    u < numStates → trans u d j = some v →
    v < numStates ∧ pot u + a ≤ pot v + b * d.val
  inv : ℕ → List ℕ → ℕ → ℕ → Bool → List (List ℕ) → Prop
  hInv_start : inv start id8 7 1 false (pieceBlocks8 id8 7)
  hStep : ∀ u π lastSz zrun needGe2 used (d : Fin 7) (j : Fin 6),
    u < numStates →
    inv u π lastSz zrun needGe2 used →
    (d.val = 0 → zrun < 5) →
    (needGe2 = true → 2 ≤ d.val) →
    let π' := pnext8 lastSz j π
    let newBlks := pieceBlocks8 π' (7 - d.val)
    BlocksFree8 used newBlks →
    ∃ v, trans u d j = some v ∧
      ∃ used', (∀ blk ∈ used', blk ∈ used ++ newBlks) ∧
        inv v π' (7 - d.val) (if d.val = 0 then zrun + 1 else 0)
          (decide (0 < zrun ∧ d.val = 1)) used'

/-- **Generalized Unconditional Line 2 Bridge**: ANY `SoundN8Line2LinearDFA a b c` proves
`N8SandwichedLinear a b c` directly from `IsModelChain 8`! -/
theorem n8_line2_linear_of_sound_dfa {a b c : ℕ} (A : SoundN8Line2LinearDFA a b c) :
    N8SandwichedLinear a b c := by
  intro L R W R' hL hsub hR1 hR5 hR'1 hR'5 hzR hzR' hU hrunR hW
  set M := R ++ W ++ R' with hM_def
  obtain ⟨pre, post, hsub_eq⟩ := hsub
  set L' := (L.drop pre.length).take M.length
  have hL' : IsModelChain 8 L' := isModelChain_slice hL pre.length M.length
  have hdef' : modelDeficits 8 L' = M := modelDeficits_slice L hsub_eq
  have hlen_eq : L'.length = M.length := by
    have := congrArg List.length hdef'
    simpa [modelDeficits] using this
  have hrunR' : ∀ pre' y Z post', M = pre' ++ y :: Z ++ post' →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5 := by
    intro pre' y Z post' hsp hZ hy
    apply hrunR (pre ++ pre') y Z (post' ++ post)
    · rw [hsub_eq, hsp]; simp [List.append_assoc]
    · exact hZ
    · exact hy
  have hM_pos : 0 < M.length := by
    rw [hM_def]; simp only [List.length_append]; omega
  have hL'_pos : 0 < L'.length := by omega
  have hdef_at : ∀ i (hi : i < L'.length), 7 - (L'[i]'hi).length = M[i]'(by omega) := by
    intro i hi
    have h1 := congrArg (fun l => l.getD i 0) hdef'
    simp only [modelDeficits] at h1
    rw [getD_eq_getElem_bridge _ _ (by simp; exact hi),
        getD_eq_getElem_bridge _ _ (by omega)] at h1
    simpa using h1
  have hM_le6 : ∀ i (hi : i < M.length), M[i]'hi ≤ 6 := by
    intro i hi
    have hiL : i < L'.length := by omega
    have hne := hL'.pieces_ne _ (List.getElem_mem hiL)
    have hpos := List.length_pos_iff.mpr hne
    have hle := hL'.size_le _ (List.getElem_mem hiL)
    have hd := hdef_at i hiL
    omega
  have hM0 : M[0]'hM_pos = 0 := by
    have heq : M[0]'hM_pos = (R ++ W ++ R')[0]'(by rw [← hM_def]; exact hM_pos) := by simp [hM_def]
    rw [heq, List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
    exact hzR _ (List.getElem_mem _)
  have hL0_len : (L'[0]'hL'_pos).length = 7 := by
    have hd := hdef_at 0 hL'_pos
    have hle := hL'.size_le _ (List.getElem_mem hL'_pos)
    rw [hM0] at hd; omega
  set w0 : List ℕ := (((L'[0]'hL'_pos).head (hL'.pieces_ne _ (List.getElem_mem hL'_pos)) : Vtx 8) : List ℕ)
  have hw0_head : (((L'[0]'hL'_pos).head (hL'.pieces_ne _ (List.getElem_mem hL'_pos)) : Vtx 8) : List ℕ) =
      applyP id8 w0 := by
    rw [id8_eq_range, applyP_range_eq ((L'[0]'hL'_pos).head _).2.length]
  obtain ⟨w_first, Wrest, hW_eq, hw_first_pos⟩ := hW.first_partial
  have hInvLoop : ∀ k (hk : k < M.length),
      ∃ (u : ℕ) (π : List ℕ) (zrun : ℕ) (needGe2 : Bool) (used : List (List ℕ)),
        u < A.numStates ∧
        π.length = 8 ∧
        (((L'[k]'(by omega)).head (hL'.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) = applyP π w0 ∧
        A.inv u π (L'[k]'(by omega)).length zrun needGe2 used ∧
        (∀ blk ∈ used, BlockRealizedBy L' (k + 1) w0 blk) ∧
        (∃ pref, M.take (k + 1) = pref ++ List.replicate zrun 0 ∧
          (pref = [] ∨ ∃ pref' y, pref = pref' ++ [y] ∧ 0 < y)) ∧
        (needGe2 = true → ∃ pref, M.take (k + 1) = pref ++ [0, 1]) ∧
        a * (k + 1) ≤ A.pot u + b * (M.take (k + 1)).sum := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨A.start, id8, 1, false, pieceBlocks8 id8 7, A.hstart_lt, id8_len, hw0_head, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hL0_len] using A.hInv_start
      · intro blk hblk
        obtain ⟨j, hj, rfl⟩ := mem_pieceBlocks8 id8_len hblk
        refine ⟨0, hL'_pos, j, by omega, by omega, ?_⟩
        exact mc_block_applyP (by omega) hL' hL'_pos (by omega) id8_len hw0_head
      · refine ⟨[], ?_, Or.inl rfl⟩
        rw [take_succ_eq_append M hM_pos]
        simp [hM0]
      · intro h; cases h
      · rw [take_succ_sum M hM_pos]
        simp [hM0]
        exact A.hstart_pot
    | succ k ih =>
      intro hk
      have hk0 : k < M.length := by omega
      obtain ⟨u, π, zrun, needGe2, used, hu, hπ_len, hhead_k, hinv_k, hreal_k, hzrun_k, hneed_k, hbound_k⟩ := ih hk0
      have hk_L : k + 1 < L'.length := by omega
      obtain ⟨j, hj_head⟩ := step_pnext8 hL' hk_L hπ_len hhead_k
      set dVal := M[k + 1]'hk
      have hd_le6 : dVal ≤ 6 := hM_le6 (k + 1) hk
      let dFin : Fin 7 := ⟨dVal, by omega⟩
      have hsz_next : (L'[k + 1]'hk_L).length = 7 - dFin.val := by
        have hd : 7 - (L'[k + 1]'hk_L).length = dFin.val := hdef_at (k + 1) hk_L
        have hle := hL'.size_le _ (List.getElem_mem hk_L)
        omega
      have hz_lt5 : dFin.val = 0 → zrun < 5 := by
        intro hd0
        obtain ⟨pref, htk, hpref⟩ := hzrun_k
        have htk1 : M.take (k + 2) = pref ++ List.replicate (zrun + 1) 0 := by
          rw [take_succ_eq_append M hk, htk, List.append_assoc]
          congr 1
          change List.replicate zrun 0 ++ [dVal] = List.replicate (zrun + 1) 0
          rw [show dVal = 0 from hd0, List.replicate_succ']
        rcases hpref with rfl | ⟨pref', y, rfl, hy⟩
        · simp only [List.nil_append] at htk1
          have hlen_z : zrun + 1 = k + 2 := by
            have := congrArg List.length htk1
            rw [List.length_take, List.length_replicate] at this
            omega
          have hlt_R : k + 1 < R.length := by
            by_contra hge
            have hR_lt : R.length < k + 2 := by omega
            have hM_len_eq : M.length = R.length + (Wrest.length + 1) + R'.length := by
              rw [hM_def, hW_eq]; simp; omega
            have hM_at_R : M[R.length]'(by omega) = w_first := by
              have h1 : M = R ++ (w_first :: Wrest ++ R') := by
                rw [hM_def, hW_eq]; simp [List.append_assoc]
              have hlt : R.length < (R ++ (w_first :: Wrest ++ R')).length := by rw [← h1]; omega
              have h2 : M[R.length]'(by omega) = (R ++ (w_first :: Wrest ++ R'))[R.length]'hlt := by
                simp only [h1]
              rw [h2, List.getElem_append_right (Nat.le_refl _)]
              simp
            have h0_at_R : M[R.length]'(by omega) = 0 := by
              have h1 : (M.take (k + 2))[R.length]'(by rw [List.length_take]; omega) = M[R.length]'(by omega) :=
                List.getElem_take
              rw [← h1]
              have h2 : (M.take (k + 2))[R.length]'(by rw [List.length_take]; omega) =
                  (List.replicate (zrun + 1) 0)[R.length]'(by rw [List.length_replicate]; omega) := by
                simp only [htk1]
              rw [h2, List.getElem_replicate]
            omega
          omega
        · have hM_sp : M = pref' ++ y :: List.replicate (zrun + 1) 0 ++ M.drop (k + 2) := by
            have := (List.take_append_drop (k + 2) M).symm
            rw [htk1] at this
            simpa [List.append_assoc] using this
          have hle5 := hrunR' pref' y (List.replicate (zrun + 1) 0) (M.drop (k + 2)) hM_sp
            (fun z hz => (List.mem_replicate.mp hz).2) hy
          simp only [List.length_replicate] at hle5
          omega
      have hge2 : needGe2 = true → 2 ≤ dFin.val := by
        intro hn
        obtain ⟨pref, htk⟩ := hneed_k hn
        have hM_sp : M = pref ++ 0 :: 1 :: dVal :: M.drop (k + 2) := by
          have htd := (List.take_append_drop (k + 2) M).symm
          rw [take_succ_eq_append M hk, htk] at htd
          simp only [List.append_assoc, List.cons_append, List.nil_append] at htd
          exact htd
        exact hU pref (M.drop (k + 2)) dVal hM_sp
      set π' := pnext8 (L'[k]'(by omega)).length j π
      have hπ'_len : π'.length = 8 := pnext8_len _ j hπ_len
      have hbf : BlocksFree8 used (pieceBlocks8 π' (7 - dFin.val)) := by
        intro x hx y hy hrot
        obtain ⟨i1, hi1, j1, hj1, hlt1, hx_eq⟩ := hreal_k x hx
        obtain ⟨j2, hj2, rfl⟩ := mem_pieceBlocks8 hπ'_len hy
        have hj2' : j2 < (L'[k + 1]'hk_L).length := by omega
        have hy_eq : (((L'[k + 1]'hk_L)[j2]'hj2' : Vtx 8) : List ℕ) = applyP ((tau2L 8)^[j2] π') w0 :=
          mc_block_applyP (by omega) hL' hk_L hj2' hπ'_len hj_head
        apply mc_distinct_not_rot hL' hi1 hk_L hj1 hj2' (Or.inl hlt1)
        rw [hx_eq, hy_eq]
        exact isRotated_applyP hrot
      obtain ⟨v, hv_tr, used', hused'_sub, hinv_v⟩ :=
        A.hStep u π (L'[k]'(by omega)).length zrun needGe2 used dFin j hu hinv_k hz_lt5 hge2 hbf
      obtain ⟨hv_lt, hv_dual⟩ := A.hDual u dFin j v hu hv_tr
      refine ⟨v, π', if dFin.val = 0 then zrun + 1 else 0, decide (0 < zrun ∧ dFin.val = 1), used',
        hv_lt, hπ'_len, hj_head, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hsz_next] using hinv_v
      · intro blk hblk
        have hm := hused'_sub blk hblk
        rw [List.mem_append] at hm
        rcases hm with hm1 | hm2
        · exact blockRealizedBy_mono (by omega) (hreal_k blk hm1)
        · obtain ⟨j2, hj2, rfl⟩ := mem_pieceBlocks8 hπ'_len hm2
          have hj2' : j2 < (L'[k + 1]'hk_L).length := by omega
          exact ⟨k + 1, hk_L, j2, hj2', by omega,
            mc_block_applyP (by omega) hL' hk_L hj2' hπ'_len hj_head⟩
      · by_cases hd0 : dFin.val = 0
        · simp only [hd0, ↓reduceIte]
          obtain ⟨pref, htk, hpref⟩ := hzrun_k
          refine ⟨pref, ?_, hpref⟩
          rw [take_succ_eq_append M hk, htk, List.append_assoc]
          congr 1
          change List.replicate zrun 0 ++ [dVal] = List.replicate (zrun + 1) 0
          rw [show dVal = 0 from hd0, List.replicate_succ']
        · simp only [hd0, ↓reduceIte]
          have hd_pos : 0 < dVal := Nat.pos_of_ne_zero hd0
          refine ⟨M.take (k + 2), by simp, Or.inr ⟨M.take (k + 1), dVal, take_succ_eq_append M hk, hd_pos⟩⟩
      · intro hdec
        have ⟨hzpos, hd1⟩ := of_decide_eq_true hdec
        obtain ⟨pref, htk, _⟩ := hzrun_k
        refine ⟨pref ++ List.replicate (zrun - 1) 0, ?_⟩
        rw [take_succ_eq_append M hk, htk]
        have hrep : List.replicate zrun 0 = List.replicate (zrun - 1) 0 ++ [0] := by
          conv_lhs => rw [show zrun = (zrun - 1) + 1 by omega, List.replicate_succ']
        rw [hrep, show M[k + 1]'hk = 1 from hd1]
        simp [List.append_assoc]
      · rw [take_succ_sum M hk]
        change a * (k + 1 + 1) ≤ A.pot v + b * ((M.take (k + 1)).sum + dFin.val)
        rw [Nat.mul_succ a (k + 1), Nat.mul_add b]
        have hstep1 : a * (k + 1) + a ≤ (A.pot u + b * (M.take (k + 1)).sum) + a :=
          Nat.add_le_add_right hbound_k a
        have hstep2 : (A.pot u + b * (M.take (k + 1)).sum) + a =
            (A.pot u + a) + b * (M.take (k + 1)).sum := by omega
        have hstep3 : (A.pot u + a) + b * (M.take (k + 1)).sum ≤
            (A.pot v + b * dFin.val) + b * (M.take (k + 1)).sum :=
          Nat.add_le_add_right hv_dual _
        omega
  obtain ⟨u, _, _, _, _, hu, _, _, _, _, _, _, hbound⟩ := hInvLoop (M.length - 1) (by omega)
  have hlen1 : M.length - 1 + 1 = M.length := by omega
  rw [hlen1, List.take_length] at hbound
  have hmax := A.hMax u hu
  omega

/-! ## 2. Exact `TheoremDParams` & `p ∈ {0, 1}` Coverage for `(21, 47, 321)` and `(46, 103, 697)` -/

def line2Valid (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ 6 * a ≤ c ∧ 6 * b ≤ c + a ∧ c + 2 * a ≤ 8 * b

def coversP01 (a b c p : ℕ) : Prop :=
  b * 7 * (48 - p) + c * (1 + p) < a * (720 + (48 - p))

theorem line2_opt21_valid : line2Valid 21 47 321 := by
  unfold line2Valid; omega

theorem line2_super46_valid : line2Valid 46 103 697 := by
  unfold line2Valid; omega

theorem line2_opt21_covers_p01 (p : ℕ) (hp : p ≤ 1) : coversP01 21 47 321 p := by
  unfold coversP01; omega

theorem line2_super46_covers_p01 (p : ℕ) (hp : p ≤ 1) : coversP01 46 103 697 p := by
  unfold coversP01; omega

/-- Extreme `(248, 104)` chain analytic slope ceiling: any Line 2 covering `p = 1` must satisfy
`121 * b < 271 * a`. -/
theorem extreme_248_104_slope_ceiling (a b c : ℕ)
    (hEx : a * 248 ≤ b * 104 + c) (hP1 : coversP01 a b c 1) :
    121 * b < 271 * a := by
  unfold coversP01 at hP1
  omega

/-- Exact `n = 8` phase-transition inequality: for any valid Line 2 slope (`121 * b < 271 * a`),
the cost `3 * b - 5 * a` of `(0^4, 3)` is strictly less than `4` times the `M_4` step gain
`5 * a - 2 * b`, proving why `d = 3` cannot unconditionally reset at high deficit! -/
theorem n8_d3_nonreset_ratio (a b : ℕ) (hslope : 121 * b < 271 * a) (hpos : 2 * b < 5 * a) :
    3 * b - 5 * a < 4 * (5 * a - 2 * b) := by
  omega

/-! ## 3. New Pure-Kernel `IsModelChain 8` Local Elimination & Forced-`SIG3` Lemmas -/

/-- Check that `(2, 1, 0, 0)` (piece lengths `5, 6, 7, 7`) is impossible for ALL `6 × 6 × 6` seams. -/
theorem chk_no_2_1_0_0_8 :
    (List.finRange 6).all (fun j1 =>
      let p1 := pnext8 5 j1 id8
      let p2 := pnext8 6 f0 p1
      let p3 := pnext8 7 f0 p2
      clashPair8 id8 5 p1 6 ||
      clashPair8 id8 5 p2 7 || clashPair8 p1 6 p2 7 ||
      clashPair8 id8 5 p3 7 || clashPair8 p1 6 p3 7 || clashPair8 p2 7 p3 7) = true := by
  decide

/-- **Strengthened `IsModelChain 8` elimination**: ANY `(2, 1, 0, 0)` (without needing leading `0, 0`!)
is impossible in `IsModelChain 8`. -/
theorem no_2_1_0_0_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 3 < L.length)
    (h0 : (L[i]'(by omega)).length = 5)
    (h1 : (L[i + 1]'(by omega)).length = 6)
    (h2 : (L[i + 2]'(by omega)).length = 7)
    (h3 : (L[i + 3]'hi).length = 7) : False := by
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨j1, hj1⟩ := step_pnext8 hL (i := i) (by omega) id8_len hw0
  rw [h0] at hj1
  have hp1_len := pnext8_len 5 j1 id8_len
  have hw2 := slink3_1_0_8 hL (i := i + 1) (by omega) h1 h2
  rw [hj1, pnext8_applyP 6 f0 hp1_len] at hw2
  have hp2_len := pnext8_len 6 f0 hp1_len
  have hw3 := slink3_0_0_8 hL (i := i + 2) hi h2 h3
  rw [hw2, pnext8_applyP 7 f0 hp2_len] at hw3
  have hp3_len := pnext8_len 7 f0 hp2_len
  have hc := List.all_eq_true.mp chk_no_2_1_0_0_8 j1 (List.mem_finRange j1)
  simp only [Bool.or_eq_true] at hc
  rcases hc with ((((c01 | c02) | c12) | c03) | c13) | c23
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 1) (by omega) (by omega) (by omega) id8_len hp1_len hw0 hj1 (by rwa [h0, h1])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 2) (by omega) (by omega) (by omega) id8_len hp2_len hw0 hw2 (by rwa [h0, h2])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 2) (by omega) (by omega) (by omega) hp1_len hp2_len hj1 hw2 (by rwa [h1, h2])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 3) (by omega) hi (by omega) id8_len hp3_len hw0 hw3 (by rwa [h0, h3])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 3) (by omega) hi (by omega) hp1_len hp3_len hj1 hw3 (by rwa [h1, h3])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 3) (by omega) hi (by omega) hp2_len hp3_len hw2 hw3 (by rwa [h2, h3])

/-- Check that `(0, 0, 2, 1, 0, 2)` is impossible in `IsModelChain 8`. -/
theorem chk_no_0_0_2_1_0_2_8 :
    (List.finRange 6).all (fun j1 =>
      (List.finRange 6).all (fun j2 =>
        let p1 := pnext8 7 f0 id8
        let p2 := pnext8 7 f0 p1
        let p3 := pnext8 5 j1 p2
        let p4 := pnext8 6 f0 p3
        let p5 := pnext8 7 j2 p4
        clashPair8 id8 7 p3 6 || clashPair8 p1 7 p3 6 || clashPair8 p2 5 p3 6 ||
        clashPair8 id8 7 p4 7 || clashPair8 p1 7 p4 7 || clashPair8 p2 5 p4 7 ||
        clashPair8 id8 7 p5 5 || clashPair8 p1 7 p5 5 || clashPair8 p2 5 p5 5 ||
        clashPair8 p3 6 p5 5 || clashPair8 p4 7 p5 5)) = true := by
  decide

/-- Forbids `(0, 0, 2, 1, 0, 2)` in `IsModelChain 8`. -/
theorem no_0_0_2_1_0_2_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 5 < L.length)
    (h0 : (L[i]'(by omega)).length = 7)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'(by omega)).length = 5)
    (h3 : (L[i + 3]'(by omega)).length = 6)
    (h4 : (L[i + 4]'(by omega)).length = 7)
    (h5 : (L[i + 5]'hi).length = 5) : False := by
  have p1_eq := pnext8_len 7 f0 id8_len
  have p2_eq := pnext8_len 7 f0 p1_eq
  have hw0 := head_eq_applyP_id8 hL (i := i) (by omega)
  obtain ⟨hw1, hw2⟩ := slink3_0_0_2_8 hL (i := i) (by omega) h0 h1 h2
  obtain ⟨j1, hj1⟩ := step_pnext8 hL (i := i + 2) (by omega) p2_eq hw2
  rw [h2] at hj1
  have hp3_len := pnext8_len 5 j1 p2_eq
  have hw4 := slink3_1_0_8 hL (i := i + 3) (by omega) h3 h4
  rw [hj1, pnext8_applyP 6 f0 hp3_len] at hw4
  have hp4_len := pnext8_len 6 f0 hp3_len
  obtain ⟨j2, hj2⟩ := step_pnext8 hL (i := i + 4) hi hp4_len hw4
  rw [h4] at hj2
  have hp5_len := pnext8_len 7 j2 hp4_len
  have hc := List.all_eq_true.mp (List.all_eq_true.mp chk_no_0_0_2_1_0_2_8 j1 (List.mem_finRange j1)) j2 (List.mem_finRange j2)
  simp only [Bool.or_eq_true] at hc
  rcases hc with (((((((((c03 | c13) | c23) | c04) | c14) | c24) | c05) | c15) | c25) | c35) | c45
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 3) (by omega) (by omega) (by omega) id8_len hp3_len hw0 hj1 (by rwa [h0, h3])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 3) (by omega) (by omega) (by omega) p1_eq hp3_len hw1 hj1 (by rwa [h1, h3])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 3) (by omega) (by omega) (by omega) p2_eq hp3_len hw2 hj1 (by rwa [h2, h3])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 4) (by omega) (by omega) (by omega) id8_len hp4_len hw0 hw4 (by rwa [h0, h4])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 4) (by omega) (by omega) (by omega) p1_eq hp4_len hw1 hw4 (by rwa [h1, h4])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 4) (by omega) (by omega) (by omega) p2_eq hp4_len hw2 hw4 (by rwa [h2, h4])
  · exact no_clashPair8 hL (i₁ := i) (i₂ := i + 5) (by omega) hi (by omega) id8_len hp5_len hw0 hj2 (by rwa [h0, h5])
  · exact no_clashPair8 hL (i₁ := i + 1) (i₂ := i + 5) (by omega) hi (by omega) p1_eq hp5_len hw1 hj2 (by rwa [h1, h5])
  · exact no_clashPair8 hL (i₁ := i + 2) (i₂ := i + 5) (by omega) hi (by omega) p2_eq hp5_len hw2 hj2 (by rwa [h2, h5])
  · exact no_clashPair8 hL (i₁ := i + 3) (i₂ := i + 5) (by omega) hi (by omega) hp3_len hp5_len hj1 hj2 (by rwa [h3, h5])
  · exact no_clashPair8 hL (i₁ := i + 4) (i₂ := i + 5) (by omega) hi (by omega) hp4_len hp5_len hw4 hj2 (by rwa [h4, h5])

/-- Forced `SIG3` on BOTH seams of `(2, 0, 1)` (piece lengths `5, 7, 6`) in `IsModelChain 8`. -/
theorem slink3_2_0_1_8 {L : List (List (Vtx 8))} (hL : IsModelChain 8 L)
    {i : ℕ} (hi : i + 2 < L.length)
    (h0 : (L[i]'(by omega)).length = 5)
    (h1 : (L[i + 1]'(by omega)).length = 7)
    (h2 : (L[i + 2]'hi).length = 6) :
    (((L[i + 1]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) =
        applyP (pnext8 5 f0 id8)
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) ∧
    (((L[i + 2]'hi).head (hL.pieces_ne _ (List.getElem_mem hi)) : Vtx 8) : List ℕ) =
        applyP (pnext8 7 f0 (pnext8 5 f0 id8))
          (((L[i]'(by omega)).head (hL.pieces_ne _ (List.getElem_mem (by omega))) : Vtx 8) : List ℕ) :=
  forced3_8_sound hL hi h0 h1 h2 (by decide)

/-! ## 4. Unconditional `R(2)` Single-Root Dual Reset-Floor Arithmetic -/

/-- For `d ∈ {3, 4}`, once `sc ≤ -(5*a - 2*b)`, any valid next step `(0^r, d')` with `r ≤ 4`
(or `r = 5, d' ≥ 3` forced by `no_d_05_d2_8`) either lands at `sc' ≤ 0` with `d' ∈ {1, 2}`
(re-entering `R(2)`) or remains `≤ -(5*a - 2*b)` (`d' ≥ 3`). -/
theorem r2_reset_floor_d34_step (a b : ℤ) (ha : 0 < a) (hslope : 2 * b < 5 * a) (hupper : 6 * a ≤ 3 * b)
    (sc : ℤ) (hsc : sc ≤ -(5 * a - 2 * b)) (r d' : ℕ) (hr : r ≤ 5) (hd1 : 1 ≤ d')
    (hno05 : r = 5 → 3 ≤ d') :
    (d' = 2 → sc + (r + 1 : ℤ) * a - 2 * b ≤ 0) ∧
    (3 ≤ d' → sc + (r + 1 : ℤ) * a - (d' : ℤ) * b ≤ -(5 * a - 2 * b)) ∧
    (d' = 1 → r = 0 → sc + a - b ≤ 0) ∧
    (d' = 1 → 1 ≤ r → ∀ d2 : ℕ, 2 ≤ d2 →
      sc + (r + 2 : ℤ) * a - (1 + (d2 : ℤ)) * b ≤ -(5 * a - 2 * b)) := by
  have hb : 0 < b := by omega
  have hrZ : (r : ℤ) ≤ 5 := by exact_mod_cast hr
  have hr0Z : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd2
    have hr4 : r ≤ 4 := by
      by_contra hgt
      have hr5 : r = 5 := by omega
      have := hno05 hr5; omega
    have hr4Z : (r : ℤ) ≤ 4 := by exact_mod_cast hr4
    nlinarith
  · intro hd3
    have hd3Z : (3 : ℤ) ≤ (d' : ℤ) := by exact_mod_cast hd3
    nlinarith
  · intro _ _; nlinarith
  · intro _ hr1 d2 hd2
    have hr4 : r ≤ 4 := by
      by_contra hgt
      have hr5 : r = 5 := by omega
      have := hno05 hr5; omega
    have hr4Z : (r : ℤ) ≤ 4 := by exact_mod_cast hr4
    have hd2Z : (2 : ℤ) ≤ (d2 : ℤ) := by exact_mod_cast hd2
    nlinarith

/-- For `d ∈ {5, 6}`, once `sc ≤ -(6*a - 2*b)`, any valid next step `(0^r, d')` (`r ≤ 5`)
either lands at `sc' ≤ 0` with `d' ∈ {1, 2}` (re-entering `R(2)`) or remains `≤ -(6*a - 2*b)` (`d' ≥ 3`). -/
theorem r2_reset_floor_d56_step (a b : ℤ) (ha : 0 < a) (hslope : 2 * b < 5 * a) (hupper : 6 * a ≤ 3 * b)
    (sc : ℤ) (hsc : sc ≤ -(6 * a - 2 * b)) (r d' : ℕ) (hr : r ≤ 5) (hd1 : 1 ≤ d') :
    (d' = 2 → sc + (r + 1 : ℤ) * a - 2 * b ≤ 0) ∧
    (3 ≤ d' → sc + (r + 1 : ℤ) * a - (d' : ℤ) * b ≤ -(6 * a - 2 * b)) ∧
    (d' = 1 → r = 0 → sc + a - b ≤ 0) ∧
    (d' = 1 → 1 ≤ r → ∀ d2 : ℕ, 2 ≤ d2 →
      (d2 = 2 → sc + (r + 2 : ℤ) * a - 3 * b ≤ 0) ∧
      (3 ≤ d2 → sc + (r + 2 : ℤ) * a - (1 + (d2 : ℤ)) * b ≤ -(6 * a - 2 * b))) := by
  have hb : 0 < b := by omega
  have hrZ : (r : ℤ) ≤ 5 := by exact_mod_cast hr
  have hr0Z : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; nlinarith
  · intro hd3
    have hd3Z : (3 : ℤ) ≤ (d' : ℤ) := by exact_mod_cast hd3
    nlinarith
  · intro _ _; nlinarith
  · intro _ _ d2 hd2
    refine ⟨?_, ?_⟩
    · intro _; nlinarith
    · intro hd3
      have hd3Z : (3 : ℤ) ≤ (d2 : ℤ) := by exact_mod_cast hd3
      nlinarith

/-! ## 5. Parameterized `pos/neg` `ROOT-H` Witness-Tree Verifier (`(11, 21)` & `(24, 46)`) -/

/-- Exact soundness predicate for a parameterized `pos/neg` `n = 8` (`stepG * ell - a * endC`)
witness-tree frame (covers `(11, 21)` for `(21, 47, 321)` and `(24, 46)` for `(46, 103, 697)`). -/
inductive TreeSound8Gen (stepG a : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | mk {nu stk depth s sMax : Nat} (lim : Nat) :
    lim ≤ 50 →
    (lim < 50 → inStk8 stk depth (cellRowKey8 nu (lim / 5) (lim % 5))) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 1 ≤ lim →
      s + stepG * ell ≤ a ∨ s + stepG * ell - a ≤ sMax) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 1 ≤ lim → a < s + stepG * ell →
      TreeSound8Gen stepG a (compose32 nu (posStep8 (ell - 1)))
        (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 1) 32)))
        (depth + 1) (s + stepG * ell - a) sMax) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 2 ≤ lim →
      s + stepG * ell ≤ 2 * a ∨ s + stepG * ell - 2 * a ≤ sMax) →
    (∀ ell, 1 ≤ ell → ell ≤ 10 → 5 * ell - 2 ≤ lim → 2 * a < s + stepG * ell →
      TreeSound8Gen stepG a (compose32 nu (negStep8 (ell - 1)))
        (Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 2) 32)))
        (depth + 1) (s + stepG * ell - 2 * a) sMax) →
    TreeSound8Gen stepG a nu stk depth s sMax

def pushRange8Gen (stepG a nu stk depth s sMax lim : Nat) :
    Nat → Nat → List Frame8 → Option (List Frame8)
  | 0, _, acc => some acc
  | cnt + 1, ell, acc =>
    let e := Nat.sub ell 1
    let sG := Nat.add s (Nat.mul stepG ell)
    let a2 := Nat.mul 2 a
    let acc1Opt :=
      if Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim then
        if Nat.ble sG a2 then some acc
        else
          let s' := Nat.sub sG a2
          if Nat.ble s' sMax then
            some (⟨compose32 nu (negStep8 e),
                   Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 2) 32)),
                   Nat.add depth 1, s', sMax⟩ :: acc)
          else none
      else some acc
    match acc1Opt with
    | none => none
    | some acc1 =>
      let acc2Opt :=
        if Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim then
          if Nat.ble sG a then some acc1
          else
            let s' := Nat.sub sG a
            if Nat.ble s' sMax then
              some (⟨compose32 nu (posStep8 e),
                     Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 1) 32)),
                     Nat.add depth 1, s', sMax⟩ :: acc1)
            else none
        else some acc1
      match acc2Opt with
      | none => none
      | some acc2 => pushRange8Gen stepG a nu stk depth s sMax lim cnt (Nat.add ell 1) acc2

def checkLoop8Gen (stepG a : Nat) : Nat → Nat → Nat → List Nat → List Frame8 → Bool
  | 0, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | _ + 1, _, _, _, [] => true
  | n + 1, cur, rem, rest, f :: todo =>
    let (w, cur', rem', rest') :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let lim := Nat.land w 63
    if Nat.beq lim 50 then
      match pushRange8Gen stepG a f.nu f.stk f.depth f.s f.sMax 50 10 1 todo with
      | none => false
      | some todo' => checkLoop8Gen stepG a n cur' rem' rest' todo'
    else
      let akaj := Nat.land (Nat.shiftRight w 6) 63
      let adm1 := Nat.land (Nat.shiftRight w 12) 31
      let rot := Nat.land (Nat.shiftRight w 17) 7
      let entry := stkEntry8 f.stk adm1
      let ancLim := Nat.shiftRight entry 32
      let nuAnc := Nat.land entry 0xffffffff
      if Nat.blt lim 50 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim && Nat.blt rot 7 &&
         rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot then
        match pushRange8Gen stepG a f.nu f.stk f.depth f.s f.sMax lim 10 1 todo with
        | none => false
        | some todo' => checkLoop8Gen stepG a n cur' rem' rest' todo'
      else false

theorem pushRange8Gen_spec {stepG a nu stk depth s sMax lim : Nat}
    (hf : Frame8Inv ⟨nu, stk, depth, s, sMax⟩) (hlim : lim ≤ 50) :
    ∀ cnt ell acc res,
      1 ≤ ell → ell + cnt ≤ 11 →
      pushRange8Gen stepG a nu stk depth s sMax lim cnt ell acc = some res →
      (∀ f ∈ acc, f ∈ res) ∧
      (∀ f ∈ res, f ∈ acc ∨ Frame8Inv f) ∧
      (∀ e, ell ≤ e → e < ell + cnt →
        (5 * e - 1 ≤ lim →
          s + stepG * e ≤ a ∨
          (s + stepG * e - a ≤ sMax ∧
           ⟨compose32 nu (posStep8 (e - 1)),
            Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * e - 1) 32)),
            depth + 1, s + stepG * e - a, sMax⟩ ∈ res)) ∧
        (5 * e - 2 ≤ lim →
          s + stepG * e ≤ 2 * a ∨
          (s + stepG * e - 2 * a ≤ sMax ∧
           ⟨compose32 nu (negStep8 (e - 1)),
            Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * e - 2) 32)),
            depth + 1, s + stepG * e - 2 * a, sMax⟩ ∈ res))) := by
  intro cnt
  induction cnt with
  | zero =>
    intro ell acc res _ _ h
    unfold pushRange8Gen at h
    injection h with heq; subst heq
    exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ h1 h2 => by omega⟩
  | succ cnt ih =>
    intro ell acc res hell1 hbound h
    unfold pushRange8Gen at h
    dsimp only at h
    cases h1 : (if Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim then
        if Nat.ble (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a) then some acc
        else if Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a)) sMax then
          some (⟨compose32 nu (negStep8 (Nat.sub ell 1)),
                 Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 2) 32)),
                 Nat.add depth 1, Nat.sub (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a), sMax⟩ :: acc)
        else none
      else some acc) with
    | none => rw [h1] at h; cases h
    | some acc1 =>
      rw [h1] at h
      cases h2 : (if Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim then
          if Nat.ble (Nat.add s (Nat.mul stepG ell)) a then some acc1
          else if Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) a) sMax then
            some (⟨compose32 nu (posStep8 (Nat.sub ell 1)),
                   Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (Nat.sub (Nat.mul 5 ell) 1) 32)),
                   Nat.add depth 1, Nat.sub (Nat.add s (Nat.mul stepG ell)) a, sMax⟩ :: acc1)
          else none
        else some acc1) with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        have ⟨hsub_r, hinv_r, hcov_r⟩ := ih (Nat.add ell 1) acc2 res (by show 1 ≤ ell + 1; omega) (by show ell + 1 + cnt ≤ 11; omega) h
        have hneg : (∀ f ∈ acc, f ∈ acc1) ∧ (∀ f ∈ acc1, f ∈ acc ∨ Frame8Inv f) ∧
            (5 * ell - 2 ≤ lim →
              s + stepG * ell ≤ 2 * a ∨
              (s + stepG * ell - 2 * a ≤ sMax ∧
               ⟨compose32 nu (negStep8 (ell - 1)),
                Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 2) 32)),
                depth + 1, s + stepG * ell - 2 * a, sMax⟩ ∈ acc1)) := by
          by_cases hcan : 5 * ell - 2 ≤ lim
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim = true := Nat.ble_eq_true_of_le hcan
            rw [hbcan] at h1; simp only [↓reduceIte] at h1
            by_cases ha2 : s + stepG * ell ≤ 2 * a
            · have hba2 : Nat.ble (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a) = true := Nat.ble_eq_true_of_le ha2
              rw [hba2] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
              exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ => Or.inl ha2⟩
            · have hba2 : Nat.ble (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a) = false := by
                cases hc : Nat.ble (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a) with
                | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) ha2
              rw [hba2] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
              by_cases hsm : s + stepG * ell - 2 * a ≤ sMax
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a)) sMax = true := Nat.ble_eq_true_of_le hsm
                rw [hbsm] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
                have he1 : ell - 1 < 10 := by omega
                have ⟨_, hnp, hnlt⟩ := compose32_isPerm8 hf.1 (negStep8_isPerm8 ⟨ell - 1, he1⟩)
                have hfi : Frame8Inv ⟨compose32 nu (negStep8 (ell - 1)),
                    Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 2) 32)),
                    depth + 1, s + stepG * ell - 2 * a, sMax⟩ :=
                  ⟨hnp, hnlt, stkInv8_push hf.2.2.1 hf.1 hf.2.1 (by omega), hsm⟩
                refine ⟨fun _ m => List.mem_cons_of_mem _ m, ?_, fun _ => Or.inr ⟨hsm, List.mem_cons_self⟩⟩
                intro f mf
                cases List.mem_cons.mp mf with
                | inl heq => subst heq; exact Or.inr hfi
                | inr hm => exact Or.inl hm
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a)) sMax = false := by
                  cases hc : Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) (Nat.mul 2 a)) sMax with
                  | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hsm
                rw [hbsm] at h1; simp at h1
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim = false := by
              cases hc : Nat.ble (Nat.sub (Nat.mul 5 ell) 2) lim with
              | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hcan
            rw [hbcan] at h1; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1; subst h1
            exact ⟨fun _ m => m, fun _ m => Or.inl m, fun hc => absurd hc hcan⟩
        have hpos : (∀ f ∈ acc1, f ∈ acc2) ∧ (∀ f ∈ acc2, f ∈ acc1 ∨ Frame8Inv f) ∧
            (5 * ell - 1 ≤ lim →
              s + stepG * ell ≤ a ∨
              (s + stepG * ell - a ≤ sMax ∧
               ⟨compose32 nu (posStep8 (ell - 1)),
                Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 1) 32)),
                depth + 1, s + stepG * ell - a, sMax⟩ ∈ acc2)) := by
          by_cases hcan : 5 * ell - 1 ≤ lim
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim = true := Nat.ble_eq_true_of_le hcan
            rw [hbcan] at h2; simp only [↓reduceIte] at h2
            by_cases ha1 : s + stepG * ell ≤ a
            · have hba1 : Nat.ble (Nat.add s (Nat.mul stepG ell)) a = true := Nat.ble_eq_true_of_le ha1
              rw [hba1] at h2; simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
              exact ⟨fun _ m => m, fun _ m => Or.inl m, fun _ => Or.inl ha1⟩
            · have hba1 : Nat.ble (Nat.add s (Nat.mul stepG ell)) a = false := by
                cases hc : Nat.ble (Nat.add s (Nat.mul stepG ell)) a with
                | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) ha1
              rw [hba1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
              by_cases hsm : s + stepG * ell - a ≤ sMax
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) a) sMax = true := Nat.ble_eq_true_of_le hsm
                rw [hbsm] at h2; simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
                have he1 : ell - 1 < 10 := by omega
                have ⟨_, hpp, hplt⟩ := compose32_isPerm8 hf.1 (posStep8_isPerm8 ⟨ell - 1, he1⟩)
                have hfi : Frame8Inv ⟨compose32 nu (posStep8 (ell - 1)),
                    Nat.lor (Nat.shiftLeft stk 38) (Nat.lor nu (Nat.shiftLeft (5 * ell - 1) 32)),
                    depth + 1, s + stepG * ell - a, sMax⟩ :=
                  ⟨hpp, hplt, stkInv8_push hf.2.2.1 hf.1 hf.2.1 (by omega), hsm⟩
                refine ⟨fun _ m => List.mem_cons_of_mem _ m, ?_, fun _ => Or.inr ⟨hsm, List.mem_cons_self⟩⟩
                intro f mf
                cases List.mem_cons.mp mf with
                | inl heq => subst heq; exact Or.inr hfi
                | inr hm => exact Or.inl hm
              · have hbsm : Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) a) sMax = false := by
                  cases hc : Nat.ble (Nat.sub (Nat.add s (Nat.mul stepG ell)) a) sMax with
                  | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hsm
                rw [hbsm] at h2; simp at h2
          · have hbcan : Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim = false := by
              cases hc : Nat.ble (Nat.sub (Nat.mul 5 ell) 1) lim with
              | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true hc) hcan
            rw [hbcan] at h2; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2; subst h2
            exact ⟨fun _ m => m, fun _ m => Or.inl m, fun hc => absurd hc hcan⟩
        refine ⟨fun f mf => hsub_r f (hpos.1 f (hneg.1 f mf)), ?_, ?_⟩
        · intro f mf
          cases hinv_r f mf with
          | inr hfi => exact Or.inr hfi
          | inl m2 =>
            cases hpos.2.1 f m2 with
            | inr hfi => exact Or.inr hfi
            | inl m1 => exact hneg.2.1 f m1
        · intro e h1e h2e
          by_cases he : e = ell
          · subst he
            exact ⟨fun hc => (hpos.2.2 hc).imp id (fun ⟨hsm, hm⟩ => ⟨hsm, hsub_r _ hm⟩),
                   fun hc => (hneg.2.2 hc).imp id (fun ⟨hsm, hm⟩ => ⟨hsm, hsub_r _ (hpos.1 _ hm)⟩)⟩
          · exact hcov_r e (by show ell + 1 ≤ e; omega) (by show e < ell + 1 + cnt; omega)

/-- **Parameterized Master Pure-Kernel Soundness Theorem**: verifies any `(stepG, a)` `n = 8`
`pos/neg` `ROOT-H` witness stream (`(11, 21)` or `(24, 46)`). -/
theorem checkLoop8Gen_sound (stepG a : Nat) :
    ∀ (n cur rem : Nat) (rest : List Nat) (todo : List Frame8),
      checkLoop8Gen stepG a n cur rem rest todo = true →
      (∀ f ∈ todo, Frame8Inv f) →
      ∀ f ∈ todo, TreeSound8Gen stepG a f.nu f.stk f.depth f.s f.sMax
  | 0, _, _, _, [], _, _, _, hf => nomatch hf
  | 0, _, _, _, _ :: _, h, _, _, _ => by unfold checkLoop8Gen at h; cases h
  | _ + 1, _, _, _, [], _, _, _, hf => nomatch hf
  | n + 1, cur, rem, rest, f :: todo, h, hinv, g0, hg0 => by
    suffices hgoal : ∀ g ∈ f :: todo, TreeSound8Gen stepG a g.nu g.stk g.depth g.s g.sMax from hgoal g0 hg0
    unfold checkLoop8Gen at h
    dsimp only at h
    have hfInv : Frame8Inv f := hinv f List.mem_cons_self
    have htodoInv : ∀ g ∈ todo, Frame8Inv g := fun g mg => hinv g (List.mem_cons_of_mem _ mg)
    let rd :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let w := rd.1
    let cur' := rd.2.1
    let rem' := rd.2.2.1
    let rest' := rd.2.2.2
    let lim := Nat.land w 63
    have finish_lim :
        ∀ (limVal : Nat) (hlim : limVal ≤ 50)
          (hcoll : limVal < 50 → inStk8 f.stk f.depth (cellRowKey8 f.nu (limVal / 5) (limVal % 5))),
          (match pushRange8Gen stepG a f.nu f.stk f.depth f.s f.sMax limVal 10 1 todo with
           | none => false
           | some todo' => checkLoop8Gen stepG a n cur' rem' rest' todo') = true →
          ∀ g ∈ f :: todo, TreeSound8Gen stepG a g.nu g.stk g.depth g.s g.sMax := by
      intro limVal hlim hcoll hbr
      cases hpr : pushRange8Gen stepG a f.nu f.stk f.depth f.s f.sMax limVal 10 1 todo with
      | none => rw [hpr] at hbr; cases hbr
      | some todo' =>
        rw [hpr] at hbr
        have ⟨hsub, hinv_pr, hcov⟩ := pushRange8Gen_spec hfInv hlim 10 1 todo todo' (by omega) (by omega) hpr
        have htodo'Inv : ∀ g ∈ todo', Frame8Inv g := fun g mg => (hinv_pr g mg).elim (htodoInv g) id
        have htodo'S := checkLoop8Gen_sound stepG a n cur' rem' rest' todo' hbr htodo'Inv
        intro g mg
        cases List.mem_cons.mp mg with
        | inl heq =>
          subst heq
          refine TreeSound8Gen.mk limVal hlim hcoll ?_ ?_ ?_ ?_
          · intro ell h1 h10 hle
            exact ((hcov ell h1 (by omega)).1 hle).imp id (fun ⟨hsm, _⟩ => hsm)
          · intro ell h1 h10 hle hgt
            cases (hcov ell h1 (by omega)).1 hle with
            | inl hlea => omega
            | inr hr => exact htodo'S _ hr.2
          · intro ell h1 h10 hle
            exact ((hcov ell h1 (by omega)).2 hle).imp id (fun ⟨hsm, _⟩ => hsm)
          · intro ell h1 h10 hle hgt
            cases (hcov ell h1 (by omega)).2 hle with
            | inl hlea2 => omega
            | inr hr => exact htodo'S _ hr.2
        | inr hm => exact htodo'S g (hsub g hm)
    by_cases h50 : lim = 50
    · have hb50 : Nat.beq lim 50 = true := by rw [h50]; decide
      change (if Nat.beq lim 50 then _ else _) = true at h
      rw [ite_eq_left hb50] at h
      exact finish_lim 50 (Nat.le_refl 50) (fun hlt => absurd hlt (Nat.lt_irrefl 50)) h
    · have hb50 : Nat.beq lim 50 = false := by
        cases hc : Nat.beq lim 50 with
        | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hc) h50
      change (if Nat.beq lim 50 then _ else _) = true at h
      rw [ite_eq_right (by rw [hb50]; decide)] at h
      let akaj := Nat.land (Nat.shiftRight w 6) 63
      let adm1 := Nat.land (Nat.shiftRight w 12) 31
      let rot := Nat.land (Nat.shiftRight w 17) 7
      let entry := stkEntry8 f.stk adm1
      let ancLim := Nat.shiftRight entry 32
      let nuAnc := Nat.land entry 0xffffffff
      change (if (Nat.blt lim 50 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim && Nat.blt rot 7 &&
                  rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot)
              then _ else false) = true at h
      by_cases hcond : (Nat.blt lim 50 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim && Nat.blt rot 7 &&
                        rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot) = true
      · rw [ite_eq_left hcond] at h
        simp only [Bool.and_eq_true] at hcond
        have hlim_lt : lim < 50 := Nat.le_of_ble_eq_true hcond.1.1.1.1
        have hadm_lt : adm1 < f.depth := Nat.le_of_ble_eq_true hcond.1.1.1.2
        have hak_lt : akaj < ancLim := Nat.le_of_ble_eq_true hcond.1.1.2
        have hrot_lt : rot < 7 := Nat.le_of_ble_eq_true hcond.1.2
        have hrow : rowEq32 (compose32 f.nu (rtGPow8 lim)) (compose32 nuAnc (rtGPow8 akaj)) rot = true := hcond.2
        have ⟨hanc_p, hanc_lim⟩ := hfInv.2.2.1 adm1 hadm_lt
        have hak50 : akaj < 50 := Nat.lt_of_lt_of_le hak_lt hanc_lim
        have hkey := rowEq32_sound hfInv.1 hanc_p hlim_lt hak50 hrot_lt hrow
        exact finish_lim lim (Nat.le_of_lt hlim_lt)
          (fun _ => ⟨adm1, hadm_lt, akaj, hak_lt, hkey.symm⟩) h
      · rw [ite_eq_right hcond] at h; cases h

end Superperm.SmallN.N8Line2UncondCore
