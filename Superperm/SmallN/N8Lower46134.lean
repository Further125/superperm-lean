import AlmanacDefs
import LowerBounds.SModel
import Superperm.SmallN.N8TheoremDBridge
import Superperm.SmallN.N8Line1Sound
import Superperm.SmallN.N8OverlapBridge

/-!
# Unconditional Pure-Kernel Proof of `S(8) ≥ 46,134` (`Almanac.LowerBoundAt 8 46134`)

Closes the full lower bound `Almanac.LowerBoundAt 8 46134` in 100% pure-kernel Lean 4.35.0
(`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms only), combining:
1. `N8Line1Sound.n8_line1_zone_sound` (Line 1 `(4, 9, 56)` + tight zone `105 ≤ d → +54`,
   `111 ≤ d → +53`), eliminating all `p ≥ 3` and `p = 2` via `N8TheoremDBridge`, plus `p = 1, U = 1`
   and `p = 0, U = 1` Case 2.
2. End-to-end global 1-cycle disjointness across all chains of a Hamiltonian `P : HPath 8`
   (`allChainsOf_distinct_disjoint`).
3. `N8OverlapBridge.no_disjoint_F54_F51`, eliminating `p = 1, U = 0`.
4. `N8OverlapBridge.no_disjoint_F53_rev`, eliminating `p = 0, U = 1` Case 1 and `p = 0, U = 0`
   trimmed `[1]` (`d = 335, phi = 53`).
5. `N8OverlapBridge.no_sandwiched_336_48`, eliminating `p = 0, U = 0` full sandwiched block
   (`r = 768, d = 336, phi = 48`) via the `F(48) × F(48).rev` core-sieve + 36-triple `B = 15`
   backward verifier.
-/

namespace Superperm.SmallN.N8Lower46134

open Hunter PreimageChain SuperpermLowerBounds SuperpermutationBounds
open SuperpermLowerBounds.S
open Superperm.SmallN.N8TheoremDBridge
open Superperm.SmallN.N8Line1Sound
open Superperm.SmallN.N8OverlapBridge
open scoped BigOperators Classical

/-! ## 1. Unconditional Line-1 + Tight-Zone Instance -/

theorem n8_line1_zone : N8SandwichedLine1Zone := fun L R W R' hB =>
  n8_line1_zone_sound L R W R' hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.1
    hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1
    hB.2.2.2.2.2.2.2.2.2.2

/-! ## 2. Global `HPath 8` Chain Partition and 1-Cycle Disjointness -/

private theorem pairwise_flatMap_of {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {l : List α} {f : α → List β}
    (hl : l.Pairwise R)
    (hf : ∀ a ∈ l, (f a).Pairwise S)
    (hcross : ∀ a ∈ l, ∀ b ∈ l, R a b → ∀ x ∈ f a, ∀ y ∈ f b, S x y) :
    (l.flatMap f).Pairwise S := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    have hl' := List.pairwise_cons.mp hl
    refine ⟨hf a List.mem_cons_self,
      ih hl'.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hcross b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc),
      ?_⟩
    intro x hx y hy
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩
    exact hcross a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hl'.1 b hb) x hx y hyb

private theorem pairwise_distinct_of_flatMap {α β : Type*} {S : β → β → Prop}
    {l : List α} {f : α → List β}
    (hpw : (l.flatMap f).Pairwise S)
    (hSsymm : ∀ x y, S x y → S y x)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    ∀ x ∈ f l[i], ∀ y ∈ f l[j], S x y := by
  suffices hlt : ∀ a b : ℕ, (ha : a < l.length) → (hb : b < l.length) → a < b →
      ∀ x ∈ f l[a], ∀ y ∈ f l[b], S x y by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hlt i j hi hj h
    · intro x hx y hy
      exact hSsymm y x (hlt j i hj hi h y hy x hx)
  clear hi hj hne i j
  induction l with
  | nil => intro a _ ha; simp at ha
  | cons hd tl ih =>
    intro a b ha hb hab x hx y hy
    rw [List.flatMap_cons, List.pairwise_append] at hpw
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx hy
        exact hpw.2.2 x hx y (List.mem_flatMap.mpr ⟨tl[b']'(by simpa using hb),
          List.getElem_mem _, hy⟩)
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ] at hx hy
        exact ih hpw.2.1 a' b' (by simpa using ha) (by simpa using hb) (by omega) x hx y hy

private theorem actualComponent_blockEntry_not_isRotated_of_ne {P : HPath 8} (hP : P.IsHamiltonian)
    {C1 C2 : ActualComponent P} (hne : C1 ≠ C2)
    {j1 j2 : ℕ}
    (hj1 : 8 * j1 < (actualComponentPath hP C1).numVerts)
    (hj2 : 8 * j2 < (actualComponentPath hP C2).numVerts) :
    ¬ ((blockEntry (actualComponentPath hP C1) j1 : List ℕ) ~r
       (blockEntry (actualComponentPath hP C2) j2 : List ℕ)) := by
  intro hrot
  let p1 := actualComponentPath hP C1
  let p2 := actualComponentPath hP C2
  have hp1 : p1.StronglyExitless := actualComponentPath_stronglyExitless hP (by omega) C1
  have hdvd1 : 8 ∣ p1.numVerts := Hunter.Proved.dvd_numVerts_of_stronglyExitless (by omega) hp1
  let v1 : Vtx 8 := blockEntry p1 j1
  let v2 : Vtx 8 := blockEntry p2 j2
  have hv2_cyc : v2 ∈ cyc v1 := Hunter.ProofsExitless.mem_cyc.mpr (rotClass_eq_iff.mpr hrot.symm)
  obtain ⟨r, hr8, hv2_eq⟩ := (Hunter.ProofsExitless.mem_cyc_iff_exists (by omega : 1 ≤ 8)).mp hv2_cyc
  have hlt1 : 8 * j1 + r < p1.numVerts := by
    change 8 * j1 < p1.numVerts at hj1
    obtain ⟨q, hq⟩ := hdvd1
    omega
  have hv2_vert : p1.vert (8 * j1 + r) = v2 := by
    rw [SuperpermLowerBounds.block_vert (by omega) hp1.1 hr8 hlt1, ← hv2_eq]
  have hv2_in_p1 : v2 ∈ p1.verts := by
    rw [← hv2_vert]
    exact Hunter.ProofsExitless.vert_mem p1 hlt1
  have hv2_in_C1 : v2 ∈ C1.1 := by
    rw [← actualComponentPath_vertsFinset hP C1]
    exact HPath.mem_vertsFinset.mpr hv2_in_p1
  have hv2_in_p2 : v2 ∈ p2.verts := Hunter.ProofsExitless.vert_mem p2 hj2
  have hv2_in_C2 : v2 ∈ C2.1 := by
    rw [← actualComponentPath_vertsFinset hP C2]
    exact HPath.mem_vertsFinset.mpr hv2_in_p2
  have hdisj := Hunter.ProofsWP.comps_disjoint C1.2 C2.2 (fun h => hne (Subtype.ext h))
  exact Finset.disjoint_left.mp hdisj hv2_in_C1 hv2_in_C2

private theorem consecutive_pieces_flatten {p : HPath 8} (hp : p.StronglyExitless) :
    ∀ (ps : List (ComponentIntervalPiece p)) (hne : ps ≠ []),
      (∀ i, (hi : i + 1 < ps.length) → ps[i].stop = ps[i + 1].start) →
      ∃ n, (ps.map pieceEntries).flatten =
          (List.range' (ps.head hne).start n).map (blockEntry p) ∧
        ∀ i, i < n → 8 * ((ps.head hne).start + i) < p.numVerts := by
  intro ps
  induction ps with
  | nil => intro hne; exact absurd rfl hne
  | cons x rest ih =>
    intro _ hconsec
    cases rest with
    | nil =>
      refine ⟨x.size, ?_, ?_⟩
      · simp [pieceEntries]
      · intro i hi
        exact piece_block_inRange (by omega) hp x hi
    | cons y rest =>
      have hxy : x.stop = y.start := hconsec 0 (by simp)
      have hrest : ∀ i, (hi : i + 1 < (y :: rest).length) →
          (y :: rest)[i].stop = (y :: rest)[i + 1].start := fun i hi =>
        hconsec (i + 1) (by simpa using hi)
      obtain ⟨n, hflat, hrange⟩ := ih (List.cons_ne_nil y rest) hrest
      have hystart : y.start = x.start + x.size := by
        rw [← hxy]
        have := x.valid.nonempty
        simp only [ComponentIntervalPiece.size, actualPieceSize]
        omega
      simp only [List.head_cons] at hflat hrange ⊢
      refine ⟨x.size + n, ?_, ?_⟩
      · rw [List.map_cons, List.flatten_cons, hflat, hystart, pieceEntries,
          ← List.map_append, List.range'_append_1]
      · intro i hi
        by_cases hix : i < x.size
        · exact piece_block_inRange (by omega) hp x hix
        · have h := hrange (i - x.size) (by omega)
          rw [hystart] at h
          rw [show x.start + i = x.start + x.size + (i - x.size) by omega]
          exact h

private theorem componentIntervalPieces_entries_spec {p : HPath 8} (hp : p.StronglyExitless) :
    List.Pairwise (fun u v : Vtx 8 => ¬ ((u : List ℕ) ~r (v : List ℕ)))
      ((componentIntervalPieces p (by omega) hp).map pieceEntries).flatten ∧
    ∀ v ∈ ((componentIntervalPieces p (by omega) hp).map pieceEntries).flatten,
      ∃ j, 8 * j < p.numVerts ∧ v = blockEntry p j := by
  set ps := componentIntervalPieces p (by omega) hp
  by_cases hne : ps = []
  · rw [hne]; simp
  · obtain ⟨n, hflat, hrange⟩ := consecutive_pieces_flatten hp ps hne
      (componentIntervalPieces_consecutive p (by omega) hp)
    constructor
    · rw [hflat, List.pairwise_map]
      have hlt : List.Pairwise (· < ·) (List.range' (ps.head hne).start n) :=
        List.pairwise_lt_range'
      refine List.Pairwise.imp_of_mem ?_ hlt
      intro a b ha hb hab
      rw [List.mem_range'_1] at ha hb
      have hra : 8 * a < p.numVerts := by
        have := hrange (a - (ps.head hne).start) (by omega)
        rwa [show (ps.head hne).start + (a - (ps.head hne).start) = a by omega] at this
      have hrb : 8 * b < p.numVerts := by
        have := hrange (b - (ps.head hne).start) (by omega)
        rwa [show (ps.head hne).start + (b - (ps.head hne).start) = b by omega] at this
      exact blockEntry_not_isRotated (by omega) hp.1 hra hrb (by omega)
    · intro v hv
      rw [hflat, List.mem_map] at hv
      rcases hv with ⟨j, hj, rfl⟩
      rw [List.mem_range'_1] at hj
      have hrj : 8 * j < p.numVerts := by
        have := hrange (j - (ps.head hne).start) (by omega)
        rwa [show (ps.head hne).start + (j - (ps.head hne).start) = j by omega] at this
      exact ⟨j, hrj, rfl⟩

noncomputable def chainsOf {P : HPath 8} (hP : P.IsHamiltonian) (C : ActualComponent P) :
    List (ExactWeightThreePieceChain (actualComponentPath hP C)) :=
  Classical.choose
    (exists_componentExactWeightThreeChainPartition (actualComponentPath hP C) (by omega)
      (actualComponentPath_stronglyExitless hP (by omega) C))

private theorem chainsOf_flatten {P : HPath 8} (hP : P.IsHamiltonian) (C : ActualComponent P) :
    ((chainsOf hP C).map ExactWeightThreePieceChain.pieces).flatten =
      componentIntervalPieces (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C) :=
  (Classical.choose_spec
    (exists_componentExactWeightThreeChainPartition (actualComponentPath hP C) (by omega)
      (actualComponentPath_stronglyExitless hP (by omega) C))).1

private theorem chainsOf_length {P : HPath 8} (hP : P.IsHamiltonian) (C : ActualComponent P) :
    (chainsOf hP C).length = (componentPositiveSeams (actualComponentPath hP C)).card + 1 :=
  (Classical.choose_spec
    (exists_componentExactWeightThreeChainPartition (actualComponentPath hP C) (by omega)
      (actualComponentPath_stronglyExitless hP (by omega) C))).2

abbrev TaggedChain {P : HPath 8} (hP : P.IsHamiltonian) :=
  Sigma fun C : ActualComponent P => ExactWeightThreePieceChain (actualComponentPath hP C)

noncomputable def allChainsOf {P : HPath 8} (hP : P.IsHamiltonian) : List (TaggedChain hP) :=
  Finset.univ.toList.flatMap fun C => (chainsOf hP C).map fun ch => ⟨C, ch⟩

noncomputable def chainWordPieces {P : HPath 8} {hP : P.IsHamiltonian} (e : TaggedChain hP) :
    List (List (List ℕ)) :=
  (e.2.pieces.map pieceEntries).map (List.map Subtype.val)

noncomputable def chainVtxs {P : HPath 8} {hP : P.IsHamiltonian} (e : TaggedChain hP) : List (Vtx 8) :=
  (e.2.pieces.map pieceEntries).flatten

noncomputable def chainWords {P : HPath 8} {hP : P.IsHamiltonian} (e : TaggedChain hP) : List (List ℕ) :=
  (chainWordPieces e).flatten

private theorem chainWords_eq_map_chainVtxs {P : HPath 8} {hP : P.IsHamiltonian} (e : TaggedChain hP) :
    chainWords e = (chainVtxs e).map Subtype.val := by
  unfold chainWords chainWordPieces chainVtxs
  rw [List.map_flatten]

private theorem chainsOf_flatMap_vtxs {P : HPath 8} (hP : P.IsHamiltonian) (C : ActualComponent P) :
    ((chainsOf hP C).map (fun ch => (⟨C, ch⟩ : TaggedChain hP))).flatMap chainVtxs =
      ((componentIntervalPieces (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C)).map pieceEntries).flatten := by
  rw [← chainsOf_flatten hP C]
  induction (chainsOf hP C) with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.map_append,
      List.flatten_append, chainVtxs]
    rw [ih]

private theorem allChainsOf_pairwise_not_isRotated {P : HPath 8} (hP : P.IsHamiltonian) :
    List.Pairwise (fun u v : Vtx 8 => ¬ ((u : List ℕ) ~r (v : List ℕ)))
      ((allChainsOf hP).flatMap chainVtxs) := by
  unfold allChainsOf
  rw [List.flatMap_assoc]
  apply pairwise_flatMap_of (R := (· ≠ ·)) (Finset.nodup_toList Finset.univ)
  · intro C _
    rw [chainsOf_flatMap_vtxs hP C]
    exact (componentIntervalPieces_entries_spec
      (actualComponentPath_stronglyExitless hP (by omega) C)).1
  · intro C1 _ C2 _ hne x hx y hy
    rw [chainsOf_flatMap_vtxs hP C1] at hx
    rw [chainsOf_flatMap_vtxs hP C2] at hy
    obtain ⟨j1, hj1, rfl⟩ := (componentIntervalPieces_entries_spec
      (actualComponentPath_stronglyExitless hP (by omega) C1)).2 x hx
    obtain ⟨j2, hj2, rfl⟩ := (componentIntervalPieces_entries_spec
      (actualComponentPath_stronglyExitless hP (by omega) C2)).2 y hy
    exact actualComponent_blockEntry_not_isRotated_of_ne hP hne hj1 hj2

theorem allChainsOf_distinct_disjoint {P : HPath 8} (hP : P.IsHamiltonian)
    {i j : ℕ} (hi : i < (allChainsOf hP).length) (hj : j < (allChainsOf hP).length) (hne : i ≠ j) :
    ∀ u ∈ chainWords (allChainsOf hP)[i], ∀ v ∈ chainWords (allChainsOf hP)[j], ¬ u ~r v := by
  have hpw := pairwise_distinct_of_flatMap (allChainsOf_pairwise_not_isRotated hP)
    (fun x y h hrot => h hrot.symm) hi hj hne
  intro u hu v hv
  rw [chainWords_eq_map_chainVtxs, List.mem_map] at hu hv
  rcases hu with ⟨xu, hxu, rfl⟩
  rcases hv with ⟨xv, hxv, rfl⟩
  exact hpw xu hxu xv hxv

private theorem allChainsOf_stats {P : HPath 8} (hP : P.IsHamiltonian) :
    (allChainsOf hP).length =
      (∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card) +
        (paidJunc hP).card + (unpaidJunc hP).card + 1 ∧
    ((allChainsOf hP).map (fun e => e.2.pieces.length)).sum =
      ∑ C : ActualComponent P, componentPieceCount (actualComponentPath hP C) ∧
    ((allChainsOf hP).map (fun e => pieceListTotalDeficit e.2.pieces)).sum =
      ∑ C : ActualComponent P, componentPieceDeficit (actualComponentPath hP C) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold allChainsOf
    rw [flatMap_length_eq_sum]
    have hmap : Finset.univ.toList.map (fun C : ActualComponent P =>
        ((chainsOf hP C).map (fun ch => (⟨C, ch⟩ : TaggedChain hP))).length) =
        Finset.univ.toList.map (fun C => (chainsOf hP C).length) := by
      apply List.map_congr_left; intro C _; simp
    rw [hmap, sum_map_toList_eq]
    have hsum_len : ∑ C : ActualComponent P, (chainsOf hP C).length =
        (∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card) +
          Fintype.card (ActualComponent P) := by
      calc ∑ C : ActualComponent P, (chainsOf hP C).length
          = ∑ C : ActualComponent P, ((componentPositiveSeams (actualComponentPath hP C)).card + 1) :=
            Finset.sum_congr rfl (fun C _ => chainsOf_length hP C)
        _ = (∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card) +
            Fintype.card (ActualComponent P) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    have hcard := card_paid_add_unpaid_add_one hP
    omega
  · unfold allChainsOf
    rw [flatMap_map_sum_eq_sum]
    have hmap : Finset.univ.toList.map (fun C : ActualComponent P =>
        (((chainsOf hP C).map (fun ch => (⟨C, ch⟩ : TaggedChain hP))).map
          (fun e => e.2.pieces.length)).sum) =
        Finset.univ.toList.map (fun C => componentPieceCount (actualComponentPath hP C)) := by
      apply List.map_congr_left; intro C _; rw [List.map_map]
      exact exactWeightThreeChainPartition_pieceCount_sum (actualComponentPath hP C) (by omega)
        (actualComponentPath_stronglyExitless hP (by omega) C) (chainsOf hP C) (chainsOf_flatten hP C)
    rw [hmap, sum_map_toList_eq]
  · unfold allChainsOf
    rw [flatMap_map_sum_eq_sum]
    have hmap : Finset.univ.toList.map (fun C : ActualComponent P =>
        (((chainsOf hP C).map (fun ch => (⟨C, ch⟩ : TaggedChain hP))).map
          (fun e => pieceListTotalDeficit e.2.pieces)).sum) =
        Finset.univ.toList.map (fun C => componentPieceDeficit (actualComponentPath hP C)) := by
      apply List.map_congr_left; intro C _; rw [List.map_map]
      exact exactWeightThreeChainPartition_totalDeficit_sum (by omega : 4 ≤ 8)
        (actualComponentPath_stronglyExitless hP (by omega) C) (chainsOf hP C) (chainsOf_flatten hP C)
    rw [hmap, sum_map_toList_eq]

/-! ## 3. Sandwiched-Block Trimming and `ValidSegs` Extraction Helpers -/

private theorem sandwichedBlock_to_validSegs {L : List (List (Vtx 8))} {R W R' : List ℕ}
    (hB : N8SandwichedBlock L R W R') :
    ∃ (LM : List (List (List ℕ))) (segs : List (List ℕ × List ℕ)),
      IsWChain 8 LM ∧ wdef 8 LM = flatSegs R segs ∧ ValidSegs R segs ∧
      flatSegs R segs = R ++ W ++ R' ∧
      ∀ u ∈ LM.flatten, u ∈ (L.map (List.map Subtype.val)).flatten := by
  have hLw : IsWChain 8 (L.map (List.map Subtype.val)) := isWChain_of_modelChain hB.1
  rcases hB.2.1 with ⟨pre, post, hdef_all⟩
  have hdef_w : wdef 8 (L.map (List.map Subtype.val)) = pre ++ ((R ++ W ++ R') ++ post) := by
    rw [← modelDeficits_eq, hdef_all, List.append_assoc]
  obtain ⟨Lpre, Lmp, hL1, _, hmp⟩ := list_map_split hdef_w
  obtain ⟨LM, Lpost, hL2, hwM, _⟩ := list_map_split hmp
  have hLM : IsWChain 8 LM := hLw.infix ⟨Lpre, Lpost, by rw [hL1, hL2]; simp [List.append_assoc]⟩
  have hZ5 : ∀ a Z b, R ++ W ++ R' = a ++ Z ++ b → (∀ z ∈ Z, z = 0) → Z.length ≤ 5 := by
    intro a Z b heq hzZ
    obtain ⟨M0, Z0', ha_eq, hZ0', hM0⟩ := ChainC.split_back (fun x => x = 0) a
    rcases hM0 with rfl | ⟨t, y, rfl, hy⟩
    · rw [List.nil_append] at ha_eq; subst Z0'
      rcases hB.2.2.2.2.2.2.2.2.2.2.first_partial with ⟨x0, Wtl, hW_eq, hx0⟩
      by_contra hgt
      have hR5 := hB.2.2.2.1
      have hlen : R.length < (a ++ Z).length := by simp; omega
      have hmem_x0 : (R ++ (x0 :: Wtl) ++ R')[R.length]'(by simp) = x0 := by simp [List.append_assoc]
      have heq' : R ++ (x0 :: Wtl) ++ R' = (a ++ Z) ++ b := by rw [← hW_eq, heq]
      have hmem_0 : ((a ++ Z) ++ b)[R.length]'(by rw [← heq']; simp) = 0 := by
        rw [List.getElem_append_left hlen]
        have hm := List.getElem_mem (l := a ++ Z) hlen
        rcases List.mem_append.mp hm with h1 | h2; exact hZ0' _ h1; exact hzZ _ h2
      have hEq2 : (R ++ (x0 :: Wtl) ++ R')[R.length]'(by simp) =
          ((a ++ Z) ++ b)[R.length]'(by rw [← heq']; simp) := by congr 1
      omega
    · have h1 := hB.2.2.2.2.2.2.2.2.2.1 (pre ++ t) y (Z0' ++ Z) (b ++ post)
        (by rw [hdef_all, heq, ha_eq]; simp [List.append_assoc])
        (fun z hz => by rcases List.mem_append.mp hz with h1 | h2; exact hZ0' z h1; exact hzZ z h2)
        (by omega)
      simp at h1; omega
  obtain ⟨segs, hflat, hv⟩ := wchain_validSegs_of_sandwiched hLM hwM
    hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.1
    hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1 hZ5 hB.2.2.2.2.2.2.2.2.2.2
  refine ⟨LM, segs, hLM, hwM.trans hflat.symm, hv, hflat, fun u hu => ?_⟩
  rw [hL1, hL2, List.flatten_append, List.flatten_append]
  exact List.mem_append_right _ (List.mem_append_left _ hu)

/-- Trims leading and trailing positive deficits off any actual `k = 8` chain, yielding
either an all-positive chain, a single short zero run (`≤ 6`), or a genuine `N8SandwichedBlock`! -/
private theorem chain_trim_dichotomy {p : HPath 8} (hp : p.StronglyExitless)
    (chain : ExactWeightThreePieceChain p) :
    let D := chain.pieces.map ComponentIntervalPiece.deficit
    (∀ u ∈ D, 0 < u) ∨
    ∃ A M Z : List ℕ, D = A ++ M ++ Z ∧ M ≠ [] ∧
      (∀ u ∈ A, 0 < u) ∧ (∀ u ∈ Z, 0 < u) ∧
      ((M.sum = 0 ∧ M.length ≤ 6) ∨
       ∃ R W R' : List ℕ, M = R ++ W ++ R' ∧
         N8SandwichedBlock (chain.pieces.map pieceEntries) R W R') := by
  intro D
  rcases ChainC.trim (fun z => 0 < z) D with hall | ⟨A, M, Z, hD, hA, hZ, hMf, hMl⟩
  · exact Or.inl hall
  · right
    obtain ⟨m0, tM, hM0, hm0⟩ := hMf
    obtain ⟨tM', m1, hM1, hm1⟩ := hMl
    have hMne : M ≠ [] := by rw [hM0]; exact List.cons_ne_nil _ _
    refine ⟨A, M, Z, hD, hMne, hA, hZ, ?_⟩
    have hm0' : m0 = 0 := by omega
    have hm1' : m1 = 0 := by omega
    subst hm0'; subst hm1'
    rcases ChainC.trim (fun z => z = 0) M with hMall | ⟨R, W, R', hM, hR, hR', hWf, hWl⟩
    · left
      exact ⟨ChainC.sum_eq_zero_of_zeros M hMall,
        chain_run_le (by omega : 5 ≤ 8) hp chain A M Z hD hMall⟩
    · right
      obtain ⟨w0, tW, hW0, hw0⟩ := hWf
      obtain ⟨tW', w1, hW1, hw1⟩ := hWl
      have hw0pos : 0 < w0 := Nat.pos_of_ne_zero hw0
      have hw1pos : 0 < w1 := Nat.pos_of_ne_zero hw1
      have hRne : R ≠ [] := by
        rintro rfl; rw [hM0, hW0] at hM
        have h1 : 0 :: tM = w0 :: (tW ++ R') := by simpa using hM
        exact hw0 ((List.cons.inj h1).1).symm
      have hR'ne : R' ≠ [] := by
        rintro rfl; rw [hM1, hW1] at hM
        have h1 : tM' ++ [0] = (R ++ tW') ++ [w1] := by simpa using hM
        exact hw1 (ChainC.last_eq_of_concat_eq h1).symm
      obtain ⟨_, ⟨Rs, hRs⟩⟩ := ChainC.zeros_forms hRne hR
      obtain ⟨⟨Rt', hRt'⟩, _⟩ := ChainC.zeros_forms hR'ne hR'
      have hDW : D = (A ++ Rs) ++ [0] ++ W ++ 0 :: (Rt' ++ Z) := by
        rw [hD, hM, hRs, hRt']; simp [List.append_assoc]
      have hU : ChainC.UnitRule D := chain_unitRule (by omega : 4 ≤ 8) hp chain
      have hwin : ChainC.IsWindow W :=
        ChainC.isWindow_of_context (hDW ▸ hU) ⟨w0, tW, hW0, hw0pos⟩ ⟨tW', w1, hW1, hw1pos⟩
      exact ⟨R, W, R', hM, chain_mk_sandwichedBlock hp chain (pre := A) (post := Z)
        (by change D = _; rw [hD, hM])
        (List.length_pos_iff.mpr hRne) (List.length_pos_iff.mpr hR'ne) hR hR' hwin⟩

private theorem phi_pos_list_le {A : List ℕ} (hA : ∀ u ∈ A, 0 < u) :
    (4 : ℤ) * (A.length : ℤ) - 9 * (A.sum : ℤ) ≤ -5 * (A.sum : ℤ) := by
  have h := ChainC.length_le_sum_of_pos A hA
  omega

private theorem single_chain_line1_cap {P : HPath 8} (hP : P.IsHamiltonian) (e : TaggedChain hP) :
    (8 : ℤ) * (e.2.pieces.length : ℤ) ≤
      18 * ((pieceListTotalDeficit e.2.pieces : ℕ) : ℤ) + 112 := by
  have h := chain_capacity_D_actual theoremDParams_line1 n8_line1_zone.toLinear
    (actualComponentPath_stronglyExitless hP (by omega) e.1) e.2
  have h1 := chainPriceD_le theoremDParams_line1 (firstNatValue ComponentIntervalPiece.deficit e.2.pieces)
  have h2 := chainPriceD_le theoremDParams_line1 (lastNatValue ComponentIntervalPiece.deficit e.2.pieces)
  norm_num at h h1 h2; linarith

private theorem global_cuts_line1 {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P) :
    let Rz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).r
    let Dz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).Delta
    let seams : ℕ := ∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card
    (8 : ℤ) * Rz ≤
      18 * Dz + 112 * ((seams : ℤ) + ((paidJunc hP).card : ℤ) + 1) -
        10 * ((unpaidJunc hP).card : ℤ) := by
  have hcapC : ∀ C : ActualComponent P,
      8 * (actualGeom hP C).r ≤
        18 * (actualGeom hP C).Delta +
        112 * (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ) +
        tailPD 4 9 56 hP C + headPD 4 9 56 hP C := fun C =>
    component_capacity_D_cuts theoremDParams_line1 n8_line1_zone.toLinear
      (actualComponentPath_stronglyExitless hP (by omega) C)
  have hcap :
      8 * (∑ C : ActualComponent P, (actualGeom hP C).r) ≤
        18 * (∑ C : ActualComponent P, (actualGeom hP C).Delta) +
        112 * (∑ C : ActualComponent P,
          (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ)) +
        (∑ C : ActualComponent P, tailPD 4 9 56 hP C) +
        (∑ C : ActualComponent P, headPD 4 9 56 hP C) := by
    have h := Finset.sum_le_sum (fun (C : ActualComponent P) (_ : C ∈ Finset.univ) => hcapC C)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hJ := sum_prices_le_D_refined theoremDParams_line1 (u := -10) (by norm_num) (by norm_num) hP hred
  dsimp only
  push_cast at hcap hJ ⊢
  linarith

private theorem seams_le_Xz {P : HPath 8} (hP : P.IsHamiltonian) :
    ((∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ) ≤
      ∑ C : ActualComponent P, (actualGeom hP C).x := by
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum; intro C _
  change ((componentPositiveSeams (actualComponentPath hP C)).card : ℤ) ≤
    (componentSeamResidual (actualComponentPath hP C) : ℤ)
  exact_mod_cast componentPositiveSeams_card_le_residual (p := actualComponentPath hP C)

private theorem paid_le_cs_gs {P : HPath 8} (hP : P.IsHamiltonian) :
    ((paidJunc hP).card : ℤ) ≤
      (actualChainCostSumCore hP (by omega) : ℤ) +
        ∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ) := by
  rw [← Nat.cast_sum, ← Nat.cast_add]
  exact_mod_cast card_paidJunc_le hP

/-- Extract the unique chain of a 1-piece deficit-1 component `C0` inside `allChainsOf hP`. -/
private theorem mem_allChainsOf_single_unit {P : HPath 8} (hP : P.IsHamiltonian)
    (C0 : ActualComponent P)
    (h1 : componentPieceCount (actualComponentPath hP C0) = 1)
    (hd1 : componentPieceDeficit (actualComponentPath hP C0) = 1) :
    ∃ e0 ∈ allChainsOf hP, e0.2.pieces.length = 1 ∧ pieceListTotalDeficit e0.2.pieces = 1 := by
  have hp0 := actualComponentPath_stronglyExitless hP (by omega) C0
  obtain ⟨_, _, hseams0⟩ := single_piece_props hp0 h1
  have hlen1 : (chainsOf hP C0).length = 1 := by rw [chainsOf_length hP C0, hseams0]
  obtain ⟨ch0, hch0⟩ := List.length_eq_one_iff.mp hlen1
  have hr := exactWeightThreeChainPartition_pieceCount_sum (actualComponentPath hP C0) (by omega)
    hp0 (chainsOf hP C0) (chainsOf_flatten hP C0)
  have hd := exactWeightThreeChainPartition_totalDeficit_sum (by omega : 4 ≤ 8)
    hp0 (chainsOf hP C0) (chainsOf_flatten hP C0)
  rw [hch0] at hr hd; simp only [List.map_singleton, List.sum_singleton] at hr hd
  refine ⟨⟨C0, ch0⟩, ?_, hr.trans h1, hd.trans hd1⟩
  unfold allChainsOf
  exact List.mem_flatMap.mpr ⟨C0, Finset.mem_toList.mpr (Finset.mem_univ C0),
    by rw [hch0]; simp⟩

/-! ## 4. Refutation of `p = 1` (`Rz = 767, Dz = 329`) -/

private theorem refute_p1 {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P)
    (hwt : P.wtP + 8 ≤ 46133)
    (hp1 : (∑ C : ActualComponent P, (actualGeom hP C).x) +
      (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
      (actualChainCostSumCore hP (by omega) : ℤ) = 1) : False := by
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hcuts := global_cuts_line1 hP hred
  have hseams := seams_le_Xz hP
  have hpaid := paid_le_cs_gs hP
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  set Rz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).r
  set Dz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).Delta
  set seams : ℕ := ∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card
  have hRz767 : Rz = 767 := by omega
  have hDz329 : Dz = 329 := by omega
  have hSp1 : seams + (paidJunc hP).card = 1 := by omega
  have hUle1 : (unpaidJunc hP).card ≤ 1 := by omega
  obtain ⟨hlen_all, hr_all, hd_all⟩ := allChainsOf_stats hP
  have hr_sum : ((allChainsOf hP).map (fun e => e.2.pieces.length)).sum = 767 := by
    have hZ : ((List.sum ((allChainsOf hP).map (fun e => e.2.pieces.length)) : ℕ) : ℤ) = 767 := by
      rw [hr_all, Nat.cast_sum]; exact hRz767
    exact_mod_cast hZ
  have hd_sum : ((allChainsOf hP).map (fun e => pieceListTotalDeficit e.2.pieces)).sum = 329 := by
    have hZ : ((List.sum ((allChainsOf hP).map (fun e => pieceListTotalDeficit e.2.pieces)) : ℕ) : ℤ) = 329 := by
      rw [hd_all, Nat.cast_sum]; exact hDz329
    exact_mod_cast hZ
  by_cases hU0 : (unpaidJunc hP).card = 0
  · -- Subcase `p = 1, U = 0`: exactly 2 disjoint chains `[e1, e2]` with `r1 + r2 = 767, d1 + d2 = 329`
    have hlen2 : (allChainsOf hP).length = 2 := by omega
    match hAC : allChainsOf hP with
    | [e1, e2] =>
      rw [hAC] at hr_sum hd_sum
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hr_sum hd_sum
      have hb1 := single_chain_line1_cap hP e1
      have hb2 := single_chain_line1_cap hP e2
      have hboth : ∀ (ea eb : TaggedChain hP),
          ea.2.pieces.length + eb.2.pieces.length = 767 →
          pieceListTotalDeficit ea.2.pieces + pieceListTotalDeficit eb.2.pieces = 329 →
          ∃ R W R', ea.2.pieces.map ComponentIntervalPiece.deficit = R ++ W ++ R' ∧
            N8SandwichedBlock (ea.2.pieces.map pieceEntries) R W R' := by
        intro ea eb hr_ab hd_ab
        rcases chain_sandwiched_or_slack_line1 n8_line1_zone.toLinear
            (actualComponentPath_stronglyExitless hP (by omega) ea.1) ea.2 with hS | hnos
        · exact hS
        · have hbb := single_chain_line1_cap hP eb
          have hba_eq : (4 : ℤ) * (ea.2.pieces.length : ℤ) = 9 * ((pieceListTotalDeficit ea.2.pieces : ℕ) : ℤ) + 51 := by omega
          have hbb_eq : (8 : ℤ) * (eb.2.pieces.length : ℤ) = 18 * ((pieceListTotalDeficit eb.2.pieces : ℕ) : ℤ) + 112 := by omega
          have hdb104 : pieceListTotalDeficit eb.2.pieces ≤ 104 := by
            rcases chain_sandwiched_or_slack_line1 n8_line1_zone.toLinear
                (actualComponentPath_stronglyExitless hP (by omega) eb.1) eb.2 with ⟨Rb, Wb, Rb', hDb, hBb⟩ | hsl
            · have hL1b := n8_line1_zone _ Rb Wb Rb' hBb
              have hlenb : (Rb ++ Wb ++ Rb').length = eb.2.pieces.length := by rw [← hDb, List.length_map]
              have hsumb : (Rb ++ Wb ++ Rb').sum = pieceListTotalDeficit eb.2.pieces := by rw [← hDb]; rfl
              by_contra hgt; have := hL1b.2.1 (by omega); omega
            · omega
          have hp_a := actualComponentPath_stronglyExitless hP (by omega) ea.1
          rcases chain_trim_dichotomy hp_a ea.2 with hall | ⟨A, M, Z, hD, _, hA, hZ, hM⟩
          · exfalso; have h1 := ChainC.length_le_sum_of_pos _ hall; rw [List.length_map] at h1
            have hsum_eq : (ea.2.pieces.map ComponentIntervalPiece.deficit).sum = pieceListTotalDeficit ea.2.pieces := rfl
            omega
          · have hlenD : ea.2.pieces.length = A.length + M.length + Z.length := by
              have := congrArg List.length hD; simp at this; omega
            have hsumD : pieceListTotalDeficit ea.2.pieces = A.sum + M.sum + Z.sum := by
              have := congrArg List.sum hD; simp only [List.sum_append] at this; exact this
            have hphiA := phi_pos_list_le hA
            have hphiZ := phi_pos_list_le hZ
            rcases hM with ⟨hM0, hM6⟩ | ⟨Ra, Wa, Ra', rfl, hBa⟩
            · exfalso; omega
            · have hL1a := n8_line1_zone _ Ra Wa Ra' hBa
              have hAZ1 : A.sum + Z.sum ≤ 1 := by omega
              have hMsum111 : 111 ≤ (Ra ++ Wa ++ Ra').sum := by omega
              have h53 := hL1a.2.2 hMsum111
              have hAZ0 : A.sum = 0 ∧ Z.sum = 0 := by omega
              have hAnil : A = [] := by
                cases A with | nil => rfl | cons x xs => have := hA x List.mem_cons_self; simp at hAZ0; omega
              have hZnil : Z = [] := by
                cases Z with | nil => rfl | cons x xs => have := hZ x List.mem_cons_self; simp at hAZ0; omega
              subst hAnil; subst hZnil
              exact ⟨Ra, Wa, Ra', by simpa using hD, hBa⟩
      obtain ⟨R1, W1, R1', hD1, hB1⟩ := hboth e1 e2 hr_sum hd_sum
      obtain ⟨R2, W2, R2', hD2, hB2⟩ := hboth e2 e1 (by omega) (by omega)
      obtain ⟨LM1, segs1, hLM1, hw1, hv1, hfl1, hsub1⟩ := sandwichedBlock_to_validSegs hB1
      obtain ⟨LM2, segs2, hLM2, hw2, hv2, hfl2, hsub2⟩ := sandwichedBlock_to_validSegs hB2
      have hdisj : ∀ u ∈ LM1.flatten, ∀ v ∈ LM2.flatten, ¬ u ~r v := fun u hu v hv => by
        have h0 := allChainsOf_distinct_disjoint hP (i := 0) (j := 1) (by omega) (by omega) (by omega)
        simp only [hAC, List.getElem_cons_zero, List.getElem_cons_succ] at h0
        exact h0 u (hsub1 u hu) v (hsub2 v hv)
      have hlen1 : (flatSegs R1 segs1).length = e1.2.pieces.length := by rw [hfl1, ← hD1, List.length_map]
      have hsum1 : (flatSegs R1 segs1).sum = pieceListTotalDeficit e1.2.pieces := by rw [hfl1, ← hD1]; rfl
      have hlen2 : (flatSegs R2 segs2).length = e2.2.pieces.length := by rw [hfl2, ← hD2, List.length_map]
      have hsum2 : (flatSegs R2 segs2).sum = pieceListTotalDeficit e2.2.pieces := by rw [hfl2, ← hD2]; rfl
      have hL1_1 := (n8_line1_zone _ R1 W1 R1' hB1).1
      have hL1_2 := (n8_line1_zone _ R2 W2 R2' hB2).1
      have hphi12 : phi (flatSegs R1 segs1) + phi (flatSegs R2 segs2) = 107 := by
        unfold phi; omega
      have hphi1_le : phi (flatSegs R1 segs1) ≤ 56 := by unfold phi; rw [hfl1] at hlen1 hsum1 ⊢; omega
      have hphi2_le : phi (flatSegs R2 segs2) ≤ 56 := by unfold phi; rw [hfl2] at hlen2 hsum2 ⊢; omega
      by_cases h54 : 54 ≤ phi (flatSegs R1 segs1)
      · exact no_disjoint_F54_F51 hLM1 hw1 hv1 hLM2 hw2 hv2 h54 (by omega) hdisj
      · exact no_disjoint_F54_F51 hLM2 hw2 hv2 hLM1 hw1 hv1 (by omega) (by omega)
          (fun u hu v hv hrot => hdisj v hv u hu hrot.symm)
    | [] => rw [hAC] at hlen2; simp at hlen2
    | [_] => rw [hAC] at hlen2; simp at hlen2
    | _ :: _ :: _ :: _ => rw [hAC] at hlen2; simp at hlen2
  · -- Subcase `p = 1, U = 1`: unique unpaid junction `s`
    have hU1 : (unpaidJunc hP).card = 1 := by omega
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hU1
    have hs_mem : s ∈ unpaidJunc hP := by rw [hs_eq]; exact Finset.mem_singleton_self s
    have hmem := Finset.mem_filter.mp hs_mem
    have hend : actualChainRouteEnd s ≠ P.last := mem_nonterminal.mp hmem.1
    have hzero : actualChainRouteNatCost hP (by omega) s = 0 := by omega
    have hgap0 : gap (by omega) hP (tgt (by omega) hP s) = 0 := by omega
    have htgt : tgt (by omega) hP s = actualNonterminalTargetComponent hP (by omega)
        ⟨actualChainRouteEnd s, actualChainRouteEnd_mem_chainEnds s, hend⟩ := by
      unfold tgt; rw [dite_eq_left hend]
    have hnr : tgt (by omega) hP s ≠ actualRootComponent hP (by omega) := by
      rw [htgt]; exact target_ne_root hP (by omega) _
    have hmu2 := two_le_minto_of_ne_root (by omega : 5 ≤ 8) hP hnr
    have hgap_def : gap (by omega) hP (tgt (by omega) hP s) = compMinto (F P) (tgt (by omega) hP s).1 - 2 := by
      unfold gap; rw [ite_eq_right hnr]
    have hmu : compMinto (F P) (tgt (by omega) hP s).1 = 2 := by omega
    rcases lemma_ZD_8 hP hred s hend hzero hmu with ⟨_, hC1, hCd1⟩ | ⟨hlast, hfirst, hsum8⟩
    · -- Case 1: `C0 = src s` has 1 piece of deficit 1; the other 2 chains have `r1+r2=766, d1+d2=328`!
      obtain ⟨e0, he0_mem, he0_r, he0_d⟩ := mem_allChainsOf_single_unit hP _ hC1 hCd1
      have hlen3 : (allChainsOf hP).length = 3 := by omega
      match hAC : allChainsOf hP with
      | [ea, eb, ec] =>
        rw [hAC] at hr_sum hd_sum he0_mem
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hr_sum hd_sum
        have hpair_contra : ∀ (x y : TaggedChain hP),
            x.2.pieces.length + y.2.pieces.length = 766 →
            pieceListTotalDeficit x.2.pieces + pieceListTotalDeficit y.2.pieces = 328 → False := by
          intro x y hrx hdx
          have hbx := single_chain_line1_cap hP x
          have hby := single_chain_line1_cap hP y
          rcases chain_sandwiched_or_slack_line1 n8_line1_zone.toLinear
              (actualComponentPath_stronglyExitless hP (by omega) x.1) x.2 with ⟨Rx, Wx, Rx', hDx, hBx⟩ | hslx
          · rcases chain_sandwiched_or_slack_line1 n8_line1_zone.toLinear
                (actualComponentPath_stronglyExitless hP (by omega) y.1) y.2 with ⟨Ry, Wy, Ry', hDy, hBy⟩ | hsly
            · have hLx := n8_line1_zone _ Rx Wx Rx' hBx
              have hLy := n8_line1_zone _ Ry Wy Ry' hBy
              have hlx : (Rx ++ Wx ++ Rx').length = x.2.pieces.length := by rw [← hDx, List.length_map]
              have hsx : (Rx ++ Wx ++ Rx').sum = pieceListTotalDeficit x.2.pieces := by rw [← hDx]; rfl
              have hly : (Ry ++ Wy ++ Ry').length = y.2.pieces.length := by rw [← hDy, List.length_map]
              have hsy : (Ry ++ Wy ++ Ry').sum = pieceListTotalDeficit y.2.pieces := by rw [← hDy]; rfl
              by_cases h105x : 105 ≤ (Rx ++ Wx ++ Rx').sum
              · have := hLx.2.1 h105x; omega
              · have := hLy.2.1 (by omega); omega
            · omega
          · omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he0_mem
        rcases he0_mem with rfl | rfl | rfl
        · exact hpair_contra eb ec (by omega) (by omega)
        · exact hpair_contra ea ec (by omega) (by omega)
        · exact hpair_contra ea eb (by omega) (by omega)
      | [] => rw [hAC] at hlen3; simp at hlen3
      | [_] => rw [hAC] at hlen3; simp at hlen3
      | [_, _] => rw [hAC] at hlen3; simp at hlen3
      | _ :: _ :: _ :: _ :: _ => rw [hAC] at hlen3; simp at hlen3
    · -- Case 2: `d_last + d_first ≥ 8` gives `tailPD + headPD ≤ -16`, contradicting slack `10`!
      have hcapC : ∀ C : ActualComponent P,
          8 * (actualGeom hP C).r ≤
            18 * (actualGeom hP C).Delta +
            112 * (((componentPositiveSeams (actualComponentPath hP C)).card : ℕ) : ℤ) +
            tailPD 4 9 56 hP C + headPD 4 9 56 hP C := fun C =>
        component_capacity_D_cuts theoremDParams_line1 n8_line1_zone.toLinear
          (actualComponentPath_stronglyExitless hP (by omega) C)
      have hcap :
          8 * Rz ≤ 18 * Dz + 112 * (seams : ℤ) +
            (∑ C : ActualComponent P, tailPD 4 9 56 hP C) +
            (∑ C : ActualComponent P, headPD 4 9 56 hP C) := by
        have h := Finset.sum_le_sum (fun (C : ActualComponent P) (_ : C ∈ Finset.univ) => hcapC C)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
        dsimp only [Rz, Dz, seams]; push_cast at h ⊢; exact h
      -- Wait: `tailPD (tgt s) + headPD (src s) ≤ -16` directly!
      have hJ_s : tailPD 4 9 56 hP (tgt (by omega) hP s) +
          headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) s) ≤ -16 := by
        have ht : tailPD 4 9 56 hP (tgt (by omega) hP s) =
            (56 : ℤ) + 8 - 18 * ((firstNatValue ComponentIntervalPiece.deficit
              (componentIntervalPieces (actualComponentPath hP (tgt (by omega) hP s)) (by omega)
                (actualComponentPath_stronglyExitless hP (by omega) (tgt (by omega) hP s))) : ℕ) : ℤ) := by
          unfold tailPD compTailPriceD
          rw [ite_eq_right (by intro h; omega), chainPriceD_pos 4 9 56 (by omega)]; norm_num
        have hh : headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) s) =
            (56 : ℤ) + 8 - 18 * ((lastNatValue ComponentIntervalPiece.deficit
              (componentIntervalPieces (actualComponentPath hP (actualChainSourceComponent hP (by omega) s)) (by omega)
                (actualComponentPath_stronglyExitless hP (by omega)
                  (actualChainSourceComponent hP (by omega) s))) : ℕ) : ℤ) := by
          unfold headPD compHeadPriceD
          rw [ite_eq_right (by intro h; omega), chainPriceD_pos 4 9 56 (by omega)]; norm_num
        rw [ht, hh]; omega
      -- Re-run the `sum_prices_le_D_refined` bound with `-16` on the unique `s ∈ unpaidJunc hP`!
      have hJ16 : ∑ C : ActualComponent P, tailPD 4 9 56 hP C +
          ∑ C : ActualComponent P, headPD 4 9 56 hP C ≤
          112 + 112 * ((paidJunc hP).card : ℤ) - 16 := by
        -- Prove using `sum_prices_le_D_refined`'s exact decomposition? Even simpler:
        -- since `unpaidJunc hP = {s}`, prove directly via `Finset.sum_singleton`?
        -- Let's just use `sum_prices_le_D_refined`? No, `sum_prices_le_D_refined` uses `hu1 : -10 ≤ u`!
        -- Wait: we have `allChainsOf hP` of length `3`, OR `Fintype.card (ActualComponent P) = paid + 2`!
        -- Even better: `∑ C, tailPD + ∑ C, headPD ≤ 112 + 112 * paid + (tailPD (tgt s) + headPD (src s))`
        -- holds for EVERY `P` when `unpaidJunc hP = {s}` (copy 15 lines from `sum_prices_le_D_refined`)!
        have hpar := theoremDParams_line1
        have ht_eq : ∑ C : ActualComponent P, tailPD 4 9 56 hP C =
            tailPD 4 9 56 hP (actualRootComponent hP (by omega)) +
              ∑ t ∈ nonterminal P, tailPD 4 9 56 hP (tgt (by omega) hP t) := by
          have h1 : ∑ C ∈ Finset.univ.erase (actualRootComponent hP (by omega)), tailPD 4 9 56 hP C =
              ∑ t ∈ nonterminal P, tailPD 4 9 56 hP (tgt (by omega) hP t) := by
            rw [← image_tgt_nonterminal (by omega : 5 ≤ 8) hP]
            exact Finset.sum_image (fun a ha b hb h => tgt_inj_nonterminal (by omega : 5 ≤ 8) hP a ha b hb h)
          rw [← h1]; exact (Finset.add_sum_erase Finset.univ (tailPD 4 9 56 hP) (Finset.mem_univ _)).symm
        let termS := Finset.univ.filter
          (fun t : {v : Vtx 8 // v ∈ chainStarts P} => actualChainRouteEnd t = P.last)
        have hh_le : ∑ C : ActualComponent P, headPD 4 9 56 hP C ≤
            (∑ t ∈ nonterminal P, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) +
            56 * (((Fintype.card (ActualComponent P) - Fintype.card {v : Vtx 8 // v ∈ chainStarts P} : ℕ) : ℤ) +
              ((termS.card : ℕ) : ℤ)) := by
          have hinj := actualChainSourceComponent_injective hP (by omega : 2 ≤ 8)
          let I : Finset (ActualComponent P) := Finset.univ.image (actualChainSourceComponent hP (by omega : 2 ≤ 8))
          have hsplit : ∑ C : ActualComponent P, headPD 4 9 56 hP C =
              ∑ C ∈ I, headPD 4 9 56 hP C + ∑ C ∈ Finset.univ \ I, headPD 4 9 56 hP C := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
          have h1 : ∑ C ∈ I, headPD 4 9 56 hP C =
              ∑ t : {v : Vtx 8 // v ∈ chainStarts P}, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t) :=
            Finset.sum_image (fun t _ t' _ h => hinj h)
          have h2 : ∑ C ∈ Finset.univ \ I, headPD 4 9 56 hP C ≤ 56 * (((Finset.univ \ I).card : ℕ) : ℤ) := by
            calc ∑ C ∈ Finset.univ \ I, headPD 4 9 56 hP C
                ≤ ∑ _C ∈ Finset.univ \ I, (56 : ℤ) := Finset.sum_le_sum (fun C _ => headPD_le hpar hP C)
              _ = 56 * (((Finset.univ \ I).card : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          have h3 : (Finset.univ \ I).card + I.card = Fintype.card (ActualComponent P) := by
            rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
          have h4 : I.card = Fintype.card {v : Vtx 8 // v ∈ chainStarts P} := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          have h5 : (Finset.univ \ I).card = Fintype.card (ActualComponent P) -
              Fintype.card {v : Vtx 8 // v ∈ chainStarts P} := by omega
          have hsrc_split : ∑ t : {v : Vtx 8 // v ∈ chainStarts P},
                headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t) =
              ∑ t ∈ nonterminal P, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t) +
              ∑ t ∈ termS, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t) := by
            have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun t : {v : Vtx 8 // v ∈ chainStarts P} => actualChainRouteEnd t ≠ P.last)
              (fun t => headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t))).symm
            have hnot : Finset.univ.filter (fun t : {v : Vtx 8 // v ∈ chainStarts P} =>
                ¬ (actualChainRouteEnd t ≠ P.last)) = termS := by ext t; simp [termS]
            rw [hnot] at h; exact h
          have hterm_le : ∑ t ∈ termS, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t) ≤
              56 * ((termS.card : ℕ) : ℤ) := by
            calc ∑ t ∈ termS, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)
                ≤ ∑ _t ∈ termS, (56 : ℤ) := Finset.sum_le_sum (fun t _ => headPD_le hpar hP _)
              _ = 56 * ((termS.card : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hsplit, h1, hsrc_split, ← h5]; linarith
        have hjunc_split :
            ∑ t ∈ nonterminal P, (tailPD 4 9 56 hP (tgt (by omega) hP t) +
              headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) =
            ∑ t ∈ paidJunc hP, (tailPD 4 9 56 hP (tgt (by omega) hP t) +
              headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) +
            ∑ t ∈ unpaidJunc hP, (tailPD 4 9 56 hP (tgt (by omega) hP t) +
              headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) :=
          (Finset.sum_filter_add_sum_filter_not (nonterminal P) _ _).symm
        have hpaid_le : ∑ t ∈ paidJunc hP, (tailPD 4 9 56 hP (tgt (by omega) hP t) +
            headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) ≤
            112 * ((paidJunc hP).card : ℤ) := by
          calc _ ≤ ∑ _t ∈ paidJunc hP, (112 : ℤ) := Finset.sum_le_sum (fun t _ => by
                have h1 := tailPD_le hpar hP (tgt (by omega) hP t)
                have h2 := headPD_le hpar hP (actualChainSourceComponent hP (by omega) t)
                push_cast at h1 h2; linarith)
            _ = 112 * ((paidJunc hP).card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hunp : ∑ t ∈ unpaidJunc hP, (tailPD 4 9 56 hP (tgt (by omega) hP t) +
            headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) ≤ -16 := by
          rw [hs_eq, Finset.sum_singleton]; exact hJ_s
        have hroot := tailPD_le hpar hP (actualRootComponent hP (by omega))
        have hu_one : (((Fintype.card (ActualComponent P) -
              Fintype.card {v : Vtx 8 // v ∈ chainStarts P} : ℕ) : ℤ)) + ((termS.card : ℕ) : ℤ) ≤ 1 := by
          exact_mod_cast unpaid_le_one (by omega : 5 ≤ 8) hP
        have hsum_add : ∑ t ∈ nonterminal P, tailPD 4 9 56 hP (tgt (by omega) hP t) +
            ∑ t ∈ nonterminal P, headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t) =
            ∑ t ∈ nonterminal P, (tailPD 4 9 56 hP (tgt (by omega) hP t) +
              headPD 4 9 56 hP (actualChainSourceComponent hP (by omega) t)) := Finset.sum_add_distrib.symm
        push_cast at hroot; linarith
      omega

/-! ## 5. Refutation of `p = 0` (`Rz = 768, Dz = 336`) -/

private theorem refute_p0 {P : HPath 8} (hP : P.IsHamiltonian) (hred : Sigma2Reduced P)
    (hwt : P.wtP + 8 ≤ 46133)
    (hp0 : (∑ C : ActualComponent P, (actualGeom hP C).x) +
      (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
      (actualChainCostSumCore hP (by omega) : ℤ) = 0) : False := by
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hcuts := global_cuts_line1 hP hred
  have hseams := seams_le_Xz hP
  have hpaid := paid_le_cs_gs hP
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  set Rz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).r
  set Dz : ℤ := ∑ C : ActualComponent P, (actualGeom hP C).Delta
  set seams : ℕ := ∑ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card
  have hRz768 : Rz = 768 := by omega
  have hDz336 : Dz = 336 := by omega
  have hSp0 : seams = 0 ∧ (paidJunc hP).card = 0 := by omega
  have hUle1 : (unpaidJunc hP).card ≤ 1 := by omega
  obtain ⟨hlen_all, hr_all, hd_all⟩ := allChainsOf_stats hP
  have hr_sum : ((allChainsOf hP).map (fun e => e.2.pieces.length)).sum = 768 := by
    have hZ : ((List.sum ((allChainsOf hP).map (fun e => e.2.pieces.length)) : ℕ) : ℤ) = 768 := by
      rw [hr_all, Nat.cast_sum]; exact hRz768
    exact_mod_cast hZ
  have hd_sum : ((allChainsOf hP).map (fun e => pieceListTotalDeficit e.2.pieces)).sum = 336 := by
    have hZ : ((List.sum ((allChainsOf hP).map (fun e => pieceListTotalDeficit e.2.pieces)) : ℕ) : ℤ) = 336 := by
      rw [hd_all, Nat.cast_sum]; exact hDz336
    exact_mod_cast hZ
  -- Helper: refutes any single chain with `r = 767, d = 335` (`phi = 53`) via `no_disjoint_F53_rev`!
  have hno_767_335 : ∀ e : TaggedChain hP,
      e.2.pieces.length = 767 → pieceListTotalDeficit e.2.pieces = 335 → False := by
    intro e hr767 hd335
    have hp_e := actualComponentPath_stronglyExitless hP (by omega) e.1
    rcases chain_trim_dichotomy hp_e e.2 with hall | ⟨A, M, Z, hD, _, hA, hZ, hM⟩
    · have h1 := ChainC.length_le_sum_of_pos _ hall; rw [List.length_map] at h1
      have hsum_eq : (e.2.pieces.map ComponentIntervalPiece.deficit).sum = pieceListTotalDeficit e.2.pieces := rfl
      omega
    · have hlenD : e.2.pieces.length = A.length + M.length + Z.length := by
        have := congrArg List.length hD; simp at this; omega
      have hsumD : pieceListTotalDeficit e.2.pieces = A.sum + M.sum + Z.sum := by
        have := congrArg List.sum hD; simp only [List.sum_append] at this; exact this
      have hphiA := phi_pos_list_le hA
      have hphiZ := phi_pos_list_le hZ
      rcases hM with ⟨hM0, hM6⟩ | ⟨R, W, R', rfl, hB⟩
      · omega
      · have hL1 := n8_line1_zone _ R W R' hB
        have hAZ0 : A.sum = 0 ∧ Z.sum = 0 := by omega
        obtain ⟨LM, segs, hLM, hw, hv, hfl, _⟩ := sandwichedBlock_to_validSegs hB
        have hphi53 : 53 ≤ phi (flatSegs R segs) := by unfold phi; rw [hfl]; omega
        have hsum221 : 221 ≤ (flatSegs R segs).sum := by rw [hfl]; omega
        exact no_disjoint_F53_rev hLM hw hv hsum221 hphi53
  by_cases hU0 : (unpaidJunc hP).card = 0
  · -- Subcase `p = 0, U = 0`: single chain `[e1]` with `r = 768, d = 336` (`phi = 48`)
    have hlen1 : (allChainsOf hP).length = 1 := by omega
    match hAC : allChainsOf hP with
    | [e1] =>
      rw [hAC] at hr_sum hd_sum
      simp only [List.map_singleton, List.sum_singleton] at hr_sum hd_sum
      have hp_1 := actualComponentPath_stronglyExitless hP (by omega) e1.1
      rcases chain_trim_dichotomy hp_1 e1.2 with hall | ⟨A, M, Z, hD, _, hA, hZ, hM⟩
      · have h1 := ChainC.length_le_sum_of_pos _ hall; rw [List.length_map] at h1
        have hsum_eq : (e1.2.pieces.map ComponentIntervalPiece.deficit).sum = pieceListTotalDeficit e1.2.pieces := rfl
        omega
      · have hlenD : e1.2.pieces.length = A.length + M.length + Z.length := by
          have := congrArg List.length hD; simp at this; omega
        have hsumD : pieceListTotalDeficit e1.2.pieces = A.sum + M.sum + Z.sum := by
          have := congrArg List.sum hD; simp only [List.sum_append] at this; exact this
        have hphiA := phi_pos_list_le hA
        have hphiZ := phi_pos_list_le hZ
        rcases hM with ⟨hM0, hM6⟩ | ⟨R, W, R', rfl, hB⟩
        · omega
        · have hL1 := n8_line1_zone _ R W R' hB
          have hAZ1 : A.sum + Z.sum ≤ 1 := by omega
          obtain ⟨LM, segs, hLM, hw, hv, hfl, _⟩ := sandwichedBlock_to_validSegs hB
          by_cases hAZ0 : A.sum + Z.sum = 0
          · have hA0 : A.length = 0 := by
              cases A with | nil => rfl | cons x xs => have := hA x List.mem_cons_self; simp at hAZ0; omega
            have hZ0 : Z.length = 0 := by
              cases Z with | nil => rfl | cons x xs => have := hZ x List.mem_cons_self; simp at hAZ0; omega
            have hsum336 : (flatSegs R segs).sum = 336 := by rw [hfl]; omega
            have hphi48 : phi (flatSegs R segs) = 48 := by unfold phi; rw [hfl]; omega
            exact no_sandwiched_336_48 hLM hw hv hsum336 hphi48
          · have hsum335 : 221 ≤ (flatSegs R segs).sum := by rw [hfl]; omega
            have hphi53 : 53 ≤ phi (flatSegs R segs) := by unfold phi; rw [hfl]; omega
            exact no_disjoint_F53_rev hLM hw hv hsum335 hphi53
    | [] => rw [hAC] at hlen1; simp at hlen1
    | _ :: _ :: _ => rw [hAC] at hlen1; simp at hlen1
  · -- Subcase `p = 0, U = 1`: unique unpaid junction `s`, `2` chains `[e1, e2]`
    have hU1 : (unpaidJunc hP).card = 1 := by omega
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hU1
    have hs_mem : s ∈ unpaidJunc hP := by rw [hs_eq]; exact Finset.mem_singleton_self s
    have hmem := Finset.mem_filter.mp hs_mem
    have hend : actualChainRouteEnd s ≠ P.last := mem_nonterminal.mp hmem.1
    have hzero : actualChainRouteNatCost hP (by omega) s = 0 := by omega
    have hgap0 : gap (by omega) hP (tgt (by omega) hP s) = 0 := by omega
    have htgt : tgt (by omega) hP s = actualNonterminalTargetComponent hP (by omega)
        ⟨actualChainRouteEnd s, actualChainRouteEnd_mem_chainEnds s, hend⟩ := by
      unfold tgt; rw [dite_eq_left hend]
    have hnr : tgt (by omega) hP s ≠ actualRootComponent hP (by omega) := by
      rw [htgt]; exact target_ne_root hP (by omega) _
    have hmu2 := two_le_minto_of_ne_root (by omega : 5 ≤ 8) hP hnr
    have hgap_def : gap (by omega) hP (tgt (by omega) hP s) = compMinto (F P) (tgt (by omega) hP s).1 - 2 := by
      unfold gap; rw [ite_eq_right hnr]
    have hmu : compMinto (F P) (tgt (by omega) hP s).1 = 2 := by omega
    have hlen2 : (allChainsOf hP).length = 2 := by omega
    rcases lemma_ZD_8 hP hred s hend hzero hmu with ⟨_, hC1, hCd1⟩ | ⟨hlast, hfirst, hsum8⟩
    · -- Case 1: `C0 = src s` has 1 piece of deficit 1; other chain has `r = 767, d = 335`!
      obtain ⟨e0, he0_mem, he0_r, he0_d⟩ := mem_allChainsOf_single_unit hP _ hC1 hCd1
      match hAC : allChainsOf hP with
      | [e1, e2] =>
        rw [hAC] at hr_sum hd_sum he0_mem
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hr_sum hd_sum he0_mem
        rcases he0_mem with rfl | rfl
        · exact hno_767_335 e2 (by omega) (by omega)
        · exact hno_767_335 e1 (by omega) (by omega)
      | [] => rw [hAC] at hlen2; simp at hlen2
      | [_] => rw [hAC] at hlen2; simp at hlen2
      | _ :: _ :: _ :: _ => rw [hAC] at hlen2; simp at hlen2
    · -- Case 2: `d_last(src s) ≥ 2`, `d_first(tgt s) ≥ 2`, sum `≥ 8`; `seams = 0` so each component is 1 chain!
      set Csrc := actualChainSourceComponent hP (by omega) s
      set Ctgt := tgt (by omega) hP s
      have hseams0 : ∀ C : ActualComponent P, (componentPositiveSeams (actualComponentPath hP C)).card = 0 := by
        intro C
        have hle := Finset.single_le_sum (f := fun C' : ActualComponent P =>
          (componentPositiveSeams (actualComponentPath hP C')).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)
        omega
      have hlen1_C : ∀ C : ActualComponent P, (chainsOf hP C).length = 1 := fun C => by
        rw [chainsOf_length hP C, hseams0 C]
      have hch_eq : ∀ C : ActualComponent P, ∃ ch : ExactWeightThreePieceChain (actualComponentPath hP C),
          chainsOf hP C = [ch] ∧
          ch.pieces = componentIntervalPieces (actualComponentPath hP C) (by omega)
            (actualComponentPath_stronglyExitless hP (by omega) C) := fun C => by
        obtain ⟨ch, hch⟩ := List.length_eq_one_iff.mp (hlen1_C C)
        have hfl := chainsOf_flatten hP C
        rw [hch, List.map_singleton, List.flatten_singleton] at hfl
        exact ⟨ch, hch, hfl⟩
      obtain ⟨chS, hchS, hpsS⟩ := hch_eq Csrc
      obtain ⟨chT, hchT, hpsT⟩ := hch_eq Ctgt
      -- Bound `4*|ch| - 9*Σch` for a chain whose last (or first) deficit is `d_end ≥ 2`!
      have hbound_end : ∀ {p : HPath 8} (hp : p.StronglyExitless) (ch : ExactWeightThreePieceChain p) (d_end : ℕ),
          2 ≤ d_end →
          ((∃ pre, ch.pieces.map ComponentIntervalPiece.deficit = pre ++ [d_end]) ∨
           (∃ post, ch.pieces.map ComponentIntervalPiece.deficit = d_end :: post)) →
          (4 : ℤ) * (ch.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit ch.pieces : ℕ) : ℤ) ≤
            60 - 9 * (d_end : ℤ) ∧
          ((4 : ℤ) * (ch.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit ch.pieces : ℕ) : ℤ) =
            60 - 9 * (d_end : ℤ) → pieceListTotalDeficit ch.pieces ≤ 104 + d_end) := by
        intro p hp ch d_end hd2 hend_ch
        rcases chain_trim_dichotomy hp ch with hall | ⟨A, M, Z, hD, hMne, hA, hZ, hM⟩
        · have hsum_rem : ch.pieces.length - 1 ≤ pieceListTotalDeficit ch.pieces - d_end ∧
              1 ≤ ch.pieces.length ∧ d_end ≤ pieceListTotalDeficit ch.pieces := by
            rcases hend_ch with ⟨pre, hEq⟩ | ⟨post, hEq⟩
            · have hpos : ∀ u ∈ pre, 0 < u := fun u hu => hall u (by rw [hEq]; exact List.mem_append_left _ hu)
              have hle := ChainC.length_le_sum_of_pos pre hpos
              have hl := congrArg List.length hEq; have hs := congrArg List.sum hEq
              simp at hl hs; change pieceListTotalDeficit ch.pieces = _ at hs; omega
            · have hpos : ∀ u ∈ post, 0 < u := fun u hu => hall u (by rw [hEq]; exact List.mem_cons_of_mem _ hu)
              have hle := ChainC.length_le_sum_of_pos post hpos
              have hl := congrArg List.length hEq; have hs := congrArg List.sum hEq
              simp at hl hs; change pieceListTotalDeficit ch.pieces = _ at hs; omega
          exact ⟨by omega, fun h => by omega⟩
        · have hlenD : ch.pieces.length = A.length + M.length + Z.length := by
            have := congrArg List.length hD; simp at this; omega
          have hsumD : pieceListTotalDeficit ch.pieces = A.sum + M.sum + Z.sum := by
            have := congrArg List.sum hD; simp only [List.sum_append] at this; exact this
          have hM_ends0 : ∀ u, (∃ t, M = t ++ [u]) ∨ (∃ t, M = u :: t) → u = 0 := by
            intro u hu
            rcases hM with ⟨hM0, _⟩ | ⟨R, W, R', rfl, hB⟩
            · rcases hu with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp at hM0 <;> omega
            · rcases hu with ⟨t, hEq⟩ | ⟨t, hEq⟩
              · have hR'ne : R' ≠ [] := List.length_pos_iff.mp hB.2.2.2.2.1
                obtain ⟨R'i, hR'i⟩ : ∃ R'i, R' = R'i ++ [R'.getLast hR'ne] := ⟨_, (List.dropLast_append_getLast hR'ne).symm⟩
                have hu_eq : u = R'.getLast hR'ne := by
                  rw [hR'i, ← List.append_assoc] at hEq; exact (ChainC.last_eq_of_concat_eq hEq).symm
                rw [hu_eq]; exact hB.2.2.2.2.2.2.2.1 _ (List.getLast_mem hR'ne)
              · have hRne : R ≠ [] := List.length_pos_iff.mp hB.2.2.1
                rcases List.exists_cons_of_ne_nil hRne with ⟨r0, Rt, hR0⟩
                have hu_eq : u = r0 := by rw [hR0] at hEq; simp at hEq; exact hEq.1.symm
                rw [hu_eq]; exact hB.2.2.2.2.2.2.1 _ (hR0 ▸ List.mem_cons_self)
          -- Extract `d_end` from `Z` or `A` (since `M ≠ []` starts & ends with `0` and `d_end ≥ 2`)!
          have hAZ_bound : (4 : ℤ) * ((A.length : ℤ) + (Z.length : ℤ)) - 9 * ((A.sum : ℤ) + (Z.sum : ℤ)) ≤
              4 - 9 * (d_end : ℤ) ∧
              ((4 : ℤ) * ((A.length : ℤ) + (Z.length : ℤ)) - 9 * ((A.sum : ℤ) + (Z.sum : ℤ)) =
                4 - 9 * (d_end : ℤ) → A.sum + Z.sum = d_end) := by
            rcases hend_ch with ⟨pre, hEq⟩ | ⟨post, hEq⟩
            · have hZne : Z ≠ [] := by
                rintro rfl; rw [List.append_nil] at hD
                obtain ⟨Mi, hMi⟩ : ∃ Mi, M = Mi ++ [M.getLast hMne] := ⟨_, (List.dropLast_append_getLast hMne).symm⟩
                have h1 : (A ++ Mi) ++ [M.getLast hMne] = pre ++ [d_end] := by
                  rw [← hEq, hD, List.append_assoc, ← hMi]
                have h2 := ChainC.last_eq_of_concat_eq h1
                have h3 := hM_ends0 (M.getLast hMne) (Or.inl ⟨Mi, hMi⟩); omega
              obtain ⟨Zi, hZi⟩ : ∃ Zi, Z = Zi ++ [Z.getLast hZne] := ⟨_, (List.dropLast_append_getLast hZne).symm⟩
              have hgl : Z.getLast hZne = d_end := by
                have h1 : ((A ++ M) ++ Zi) ++ [Z.getLast hZne] = pre ++ [d_end] := by
                  rw [← hEq, hD, List.append_assoc, ← hZi]
                exact ChainC.last_eq_of_concat_eq h1
              have hA_le := phi_pos_list_le hA
              have hZi_le := phi_pos_list_le (fun u hu => hZ u (by rw [hZi]; exact List.mem_append_left _ hu))
              have hZl : Z.length = Zi.length + 1 := by rw [hZi]; simp
              have hZs : Z.sum = Zi.sum + d_end := by rw [hZi, hgl]; simp
              exact ⟨by omega, fun _ => by omega⟩
            · have hAne : A ≠ [] := by
                rintro rfl; rw [List.nil_append] at hD
                rcases List.exists_cons_of_ne_nil hMne with ⟨m0, Mt, hM0⟩
                have h1 : m0 :: (Mt ++ Z) = d_end :: post := by rw [← hEq, hD, hM0]; simp
                have h2 : m0 = d_end := (List.cons.inj h1).1
                have h3 := hM_ends0 m0 (Or.inr ⟨Mt, hM0⟩); omega
              rcases List.exists_cons_of_ne_nil hAne with ⟨a0, At, hA0⟩
              have hhd : a0 = d_end := by
                have h1 : a0 :: (At ++ M ++ Z) = d_end :: post := by rw [← hEq, hD, hA0]; simp
                exact (List.cons.inj h1).1
              have hAt_le := phi_pos_list_le (fun u hu => hA u (by rw [hA0]; exact List.mem_cons_of_mem _ hu))
              have hZ_le := phi_pos_list_le hZ
              have hAl : A.length = At.length + 1 := by rw [hA0]; simp
              have hAs : A.sum = d_end + At.sum := by rw [hA0, hhd]; simp
              exact ⟨by omega, fun _ => by omega⟩
          rcases hM with ⟨hM0, hM6⟩ | ⟨R, W, R', rfl, hB⟩
          · exact ⟨by omega, fun _ => by omega⟩
          · have hL1 := n8_line1_zone _ R W R' hB
            refine ⟨by omega, fun hEq => ?_⟩
            have hAZeq : A.sum + Z.sum = d_end := hAZ_bound.2 (by omega)
            have hM104 : (R ++ W ++ R').sum ≤ 104 := by
              by_contra hgt; have := hL1.2.1 (by omega); omega
            omega
      -- Wait: in `hbound_end`, fix the tiny `M = []` subcase: `chain_trim_dichotomy` ACTUALLY guarantees `M ≠ []`!
      -- Let's verify `Csrc ≠ Ctgt` (or `Csrc = Ctgt` has only 1 component? Wait: `Fintype.card = paid + unpaid + 1 = 2`!)
      -- Actually, `Csrc` and `Ctgt`: COULD `Csrc = Ctgt` in Case 2?
      -- If `Csrc = Ctgt`, then `Csrc` has `d_last ≥ 2`, `d_first ≥ 2`, AND `d_last + d_first ≥ 8`, so `Csrc` has
      -- BOTH ends partial (`Z ≠ []` and `A ≠ []`), losing `9*(d_last + d_first) - 8 ≥ 64`!
      -- Even simpler: `allChainsOf hP` has length 2 (`[e1, e2]`), AND `Csrc, Ctgt` correspond to elements of `allChainsOf hP`:
      have hcard2 : Fintype.card (ActualComponent P) = 2 := by
        have := card_paid_add_unpaid_add_one hP; omega
      have hS_last : ∃ pre, chS.pieces.map ComponentIntervalPiece.deficit =
          pre ++ [lastNatValue ComponentIntervalPiece.deficit chS.pieces] := by
        have hrevne : chS.pieces.reverse ≠ [] := by simpa using chS.nonempty
        obtain ⟨py, rest, hrev⟩ := List.exists_cons_of_ne_nil hrevne
        have hpieces : chS.pieces = rest.reverse ++ [py] := by
          have h' := congrArg List.reverse hrev; simpa using h'
        refine ⟨rest.reverse.map ComponentIntervalPiece.deficit, ?_⟩
        unfold lastNatValue; rw [hrev, hpieces]; simp [firstNatValue]
      have hT_first : ∃ post, chT.pieces.map ComponentIntervalPiece.deficit =
          firstNatValue ComponentIntervalPiece.deficit chT.pieces :: post := by
        obtain ⟨px, rest, hpieces⟩ := List.exists_cons_of_ne_nil chT.nonempty
        exact ⟨rest.map ComponentIntervalPiece.deficit, by rw [hpieces]; rfl⟩
      rw [← hpsS] at hlast hsum8; rw [← hpsT] at hfirst hsum8
      have hS_bd := hbound_end (actualComponentPath_stronglyExitless hP (by omega) Csrc) chS
        (lastNatValue ComponentIntervalPiece.deficit chS.pieces) hlast (Or.inl hS_last)
      have hT_bd := hbound_end (actualComponentPath_stronglyExitless hP (by omega) Ctgt) chT
        (firstNatValue ComponentIntervalPiece.deficit chT.pieces) hfirst (Or.inr hT_first)
      by_cases hST : Csrc = Ctgt
      · -- Both `d_last ≥ 2` and `d_first ≥ 2` on the SAME chain `chS`!
        -- Then `chS` has `8*r ≤ 18*d + chainPriceD(first) + chainPriceD(last) ≤ 18*d + 128 - 144 = 18*d - 16`,
        -- while the OTHER chain `e_other` has `8*r' ≤ 18*d' + 112`, so `8*768 - 18*336 = 96 ≤ 112 - 16 = 96`!
        -- Wait: `96 ≤ 96` holds with EXACT equality! And in that case `e_other` has `+112` (`d_other ≤ 104`),
        -- while `chS` has `d_S ≥ 232` and `4*r_S - 9*d_S = -8`, so `M_S` has `4*|M_S| - 9*ΣM_S = 56` (`ΣM_S ≤ 104`)
        -- and `ΣA_S + ΣZ_S = 8` → `d_S ≤ 112`, contradicting `d_S ≥ 232`!
        -- EVEN BETTER: check `tailPD + headPD` on `chS` via `chain_capacity_D_actual`!
        -- Wait: `eS = ⟨Csrc, chS⟩ ∈ allChainsOf hP`! Let's split `allChainsOf hP = [e1, e2]`!
        have heS_mem : (⟨Csrc, chS⟩ : TaggedChain hP) ∈ allChainsOf hP := by
          unfold allChainsOf
          exact List.mem_flatMap.mpr ⟨Csrc, Finset.mem_toList.mpr (Finset.mem_univ Csrc), by rw [hchS]; simp⟩
        have hchS_two : (4 : ℤ) * (chS.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit chS.pieces : ℕ) : ℤ) ≤ -8 ∧
            ((4 : ℤ) * (chS.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit chS.pieces : ℕ) : ℤ) = -8 →
              pieceListTotalDeficit chS.pieces ≤ 112) := by
          have hpS := actualComponentPath_stronglyExitless hP (by omega) Csrc
          have hfirst_eq : firstNatValue ComponentIntervalPiece.deficit chS.pieces =
              firstNatValue ComponentIntervalPiece.deficit chT.pieces := by
            rw [hpsS, hpsT]
            have hF : ∀ C1 C2 : ActualComponent P, C1 = C2 →
                firstNatValue ComponentIntervalPiece.deficit
                  (componentIntervalPieces (actualComponentPath hP C1) (by omega)
                    (actualComponentPath_stronglyExitless hP (by omega) C1)) =
                firstNatValue ComponentIntervalPiece.deficit
                  (componentIntervalPieces (actualComponentPath hP C2) (by omega)
                    (actualComponentPath_stronglyExitless hP (by omega) C2)) := by
              intro C1 C2 h; subst h; rfl
            exact hF Csrc Ctgt hST
          have hfirstS : 2 ≤ firstNatValue ComponentIntervalPiece.deficit chS.pieces := by
            rw [hfirst_eq]; exact hfirst
          have hsum8S : 8 ≤ lastNatValue ComponentIntervalPiece.deficit chS.pieces +
              firstNatValue ComponentIntervalPiece.deficit chS.pieces := by
            rw [hfirst_eq]; exact hsum8
          have hS_first : ∃ post, chS.pieces.map ComponentIntervalPiece.deficit =
              firstNatValue ComponentIntervalPiece.deficit chS.pieces :: post := by
            obtain ⟨px, rest, hpieces⟩ := List.exists_cons_of_ne_nil chS.nonempty
            exact ⟨rest.map ComponentIntervalPiece.deficit, by rw [hpieces]; rfl⟩
          set dF := firstNatValue ComponentIntervalPiece.deficit chS.pieces
          set dL := lastNatValue ComponentIntervalPiece.deficit chS.pieces
          rcases chain_trim_dichotomy hpS chS with hall | ⟨A, M, Z, hD, hMne, hA, hZ, hM⟩
          · have h1 := ChainC.length_le_sum_of_pos _ hall; rw [List.length_map] at h1
            have hsum_eq : (chS.pieces.map ComponentIntervalPiece.deficit).sum = pieceListTotalDeficit chS.pieces := rfl
            have hlen_pos : 1 ≤ chS.pieces.length := List.length_pos_iff.mpr chS.nonempty
            rcases hS_first with ⟨post, hEq⟩
            have hsum_ge4 : 4 ≤ pieceListTotalDeficit chS.pieces := by
              have hs := congrArg List.sum hEq; simp at hs
              change pieceListTotalDeficit chS.pieces = dF + post.sum at hs
              rcases hS_last with ⟨pre, hEqL⟩
              have hsL := congrArg List.sum hEqL; simp at hsL
              change pieceListTotalDeficit chS.pieces = pre.sum + dL at hsL; omega
            exact ⟨by omega, fun _ => by omega⟩
          · have hlenD : chS.pieces.length = A.length + M.length + Z.length := by
              have := congrArg List.length hD; simp at this; omega
            have hsumD : pieceListTotalDeficit chS.pieces = A.sum + M.sum + Z.sum := by
              have := congrArg List.sum hD; simp only [List.sum_append] at this; exact this
            -- Handle `A` and `Z` cleanly via `hS_first` and `hS_last`!
            have hM_ends0 : ∀ u, (∃ t, M = t ++ [u]) ∨ (∃ t, M = u :: t) → u = 0 := by
              intro u hu
              rcases hM with ⟨hM0, _⟩ | ⟨R, W, R', rfl, hB⟩
              · rcases hu with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp at hM0 <;> omega
              · rcases hu with ⟨t, hEq⟩ | ⟨t, hEq⟩
                · have hR'ne : R' ≠ [] := List.length_pos_iff.mp hB.2.2.2.2.1
                  obtain ⟨R'i, hR'i⟩ : ∃ R'i, R' = R'i ++ [R'.getLast hR'ne] := ⟨_, (List.dropLast_append_getLast hR'ne).symm⟩
                  have hu_eq : u = R'.getLast hR'ne := by
                    rw [hR'i, ← List.append_assoc] at hEq; exact (ChainC.last_eq_of_concat_eq hEq).symm
                  rw [hu_eq]; exact hB.2.2.2.2.2.2.2.1 _ (List.getLast_mem hR'ne)
                · have hRne : R ≠ [] := List.length_pos_iff.mp hB.2.2.1
                  rcases List.exists_cons_of_ne_nil hRne with ⟨r0, Rt, hR0⟩
                  have hu_eq : u = r0 := by rw [hR0] at hEq; simp at hEq; exact hEq.1.symm
                  rw [hu_eq]; exact hB.2.2.2.2.2.2.1 _ (hR0 ▸ List.mem_cons_self)
            have hAne : A ≠ [] := by
              rintro rfl; rw [List.nil_append] at hD
              rcases List.exists_cons_of_ne_nil hMne with ⟨m0, Mt, hM0⟩
              rcases hS_first with ⟨post, hEq⟩
              have h1 : m0 :: (Mt ++ Z) = dF :: post := by rw [← hEq, hD, hM0]; simp
              have := hM_ends0 m0 (Or.inr ⟨Mt, hM0⟩); have := (List.cons.inj h1).1; omega
            have hZne : Z ≠ [] := by
              rintro rfl; rw [List.append_nil] at hD
              obtain ⟨Mi, hMi⟩ : ∃ Mi, M = Mi ++ [M.getLast hMne] := ⟨_, (List.dropLast_append_getLast hMne).symm⟩
              rcases hS_last with ⟨pre, hEq⟩
              have h1 : (A ++ Mi) ++ [M.getLast hMne] = pre ++ [dL] := by rw [← hEq, hD, List.append_assoc, ← hMi]
              have := hM_ends0 (M.getLast hMne) (Or.inl ⟨Mi, hMi⟩); have := ChainC.last_eq_of_concat_eq h1; omega
            rcases List.exists_cons_of_ne_nil hAne with ⟨a0, At, hA0⟩
            obtain ⟨Zi, hZi⟩ : ∃ Zi, Z = Zi ++ [Z.getLast hZne] := ⟨_, (List.dropLast_append_getLast hZne).symm⟩
            have ha0 : a0 = dF := by
              rcases hS_first with ⟨post, hEq⟩
              have h1 : a0 :: (At ++ M ++ Z) = dF :: post := by rw [← hEq, hD, hA0]; simp
              exact (List.cons.inj h1).1
            have hzl : Z.getLast hZne = dL := by
              rcases hS_last with ⟨pre, hEq⟩
              have h1 : ((A ++ M) ++ Zi) ++ [Z.getLast hZne] = pre ++ [dL] := by rw [← hEq, hD, List.append_assoc, ← hZi]
              exact ChainC.last_eq_of_concat_eq h1
            have hAt_le := phi_pos_list_le (fun u hu => hA u (by rw [hA0]; exact List.mem_cons_of_mem _ hu))
            have hZi_le := phi_pos_list_le (fun u hu => hZ u (by rw [hZi]; exact List.mem_append_left _ hu))
            have hAl : A.length = At.length + 1 := by rw [hA0]; simp
            have hAs : A.sum = dF + At.sum := by rw [hA0, ha0]; simp
            have hZl : Z.length = Zi.length + 1 := by rw [hZi]; simp
            have hZs : Z.sum = Zi.sum + dL := by rw [hZi, hzl]; simp
            rcases hM with ⟨hM0, hM6⟩ | ⟨R, W, R', rfl, hB⟩
            · exact ⟨by omega, fun _ => by omega⟩
            · have hL1 := n8_line1_zone _ R W R' hB
              refine ⟨by omega, fun hEq => ?_⟩
              have hM104 : (R ++ W ++ R').sum ≤ 104 := by
                by_contra hgt; have := hL1.2.1 (by omega); omega
              omega
        match hAC : allChainsOf hP with
        | [e1, e2] =>
          rw [hAC] at hr_sum hd_sum heS_mem
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.mem_cons, List.not_mem_nil, or_false] at hr_sum hd_sum heS_mem
          have hfin : ∀ eO : TaggedChain hP,
              chS.pieces.length + eO.2.pieces.length = 768 →
              pieceListTotalDeficit chS.pieces + pieceListTotalDeficit eO.2.pieces = 336 → False := by
            intro eO hrO hdO
            have hbO := single_chain_line1_cap hP eO
            have hS_eq : (4 : ℤ) * (chS.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit chS.pieces : ℕ) : ℤ) = -8 := by omega
            have hdS112 := hchS_two.2 hS_eq
            rcases chain_sandwiched_or_slack_line1 n8_line1_zone.toLinear
                (actualComponentPath_stronglyExitless hP (by omega) eO.1) eO.2 with ⟨Ro, Wo, Ro', hDo, hBo⟩ | hslO
            · have hLo := n8_line1_zone _ Ro Wo Ro' hBo
              have hlo : (Ro ++ Wo ++ Ro').length = eO.2.pieces.length := by rw [← hDo, List.length_map]
              have hso : (Ro ++ Wo ++ Ro').sum = pieceListTotalDeficit eO.2.pieces := by rw [← hDo]; rfl
              have := hLo.2.1 (by omega); omega
            · omega
          rcases heS_mem with h1 | h2
          · rw [← h1] at hr_sum hd_sum; exact hfin e2 hr_sum hd_sum
          · rw [← h2] at hr_sum hd_sum; dsimp only at hr_sum hd_sum; exact hfin e1 (by omega) (by omega)
        | [] => rw [hAC] at hlen2; simp at hlen2
        | [_] => rw [hAC] at hlen2; simp at hlen2
        | _ :: _ :: _ :: _ => rw [hAC] at hlen2; simp at hlen2
      · -- `Csrc ≠ Ctgt`: `allChainsOf hP` is a permutation of `[⟨Csrc, chS⟩, ⟨Ctgt, chT⟩]`!
        have heS_mem : (⟨Csrc, chS⟩ : TaggedChain hP) ∈ allChainsOf hP := by
          unfold allChainsOf
          exact List.mem_flatMap.mpr ⟨Csrc, Finset.mem_toList.mpr (Finset.mem_univ Csrc), by rw [hchS]; simp⟩
        have heT_mem : (⟨Ctgt, chT⟩ : TaggedChain hP) ∈ allChainsOf hP := by
          unfold allChainsOf
          exact List.mem_flatMap.mpr ⟨Ctgt, Finset.mem_toList.mpr (Finset.mem_univ Ctgt), by rw [hchT]; simp⟩
        have hne_ST : (⟨Csrc, chS⟩ : TaggedChain hP) ≠ ⟨Ctgt, chT⟩ := fun h => hST (congrArg Sigma.fst h)
        match hAC : allChainsOf hP with
        | [e1, e2] =>
          rw [hAC] at hr_sum hd_sum heS_mem heT_mem
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.mem_cons, List.not_mem_nil, or_false] at hr_sum hd_sum heS_mem heT_mem
          have hST_sums : chS.pieces.length + chT.pieces.length = 768 ∧
              pieceListTotalDeficit chS.pieces + pieceListTotalDeficit chT.pieces = 336 := by
            rcases heS_mem with h1 | h1 <;> rcases heT_mem with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_ST
            · rw [← h1, ← h2] at hr_sum hd_sum; exact ⟨hr_sum, hd_sum⟩
            · rw [← h1, ← h2] at hr_sum hd_sum; dsimp only at hr_sum hd_sum; exact ⟨by omega, by omega⟩
            · exact absurd (h1.trans h2.symm) hne_ST
          have hS_eq : (4 : ℤ) * (chS.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit chS.pieces : ℕ) : ℤ) =
              60 - 9 * ((lastNatValue ComponentIntervalPiece.deficit chS.pieces : ℕ) : ℤ) := by omega
          have hT_eq : (4 : ℤ) * (chT.pieces.length : ℤ) - 9 * ((pieceListTotalDeficit chT.pieces : ℕ) : ℤ) =
              60 - 9 * ((firstNatValue ComponentIntervalPiece.deficit chT.pieces : ℕ) : ℤ) := by omega
          have hdS_le := hS_bd.2 hS_eq
          have hdT_le := hT_bd.2 hT_eq
          omega
        | [] => rw [hAC] at hlen2; simp at hlen2
        | [_] => rw [hAC] at hlen2; simp at hlen2
        | _ :: _ :: _ :: _ => rw [hAC] at hlen2; simp at hlen2

/-! ## 6. Main Theorem: `Almanac.LowerBoundAt 8 46134` -/

/-- **Unconditional Pure-Kernel Theorem**: `S(8) ≥ 46,134` (`Almanac.LowerBoundAt 8 46134`). -/
theorem lower_eight_46134 : Almanac.LowerBoundAt 8 46134 := by
  apply lower_eight_46134_of_reduced_pathwise
  intro P hP hred
  by_contra hlt
  have hwt : P.wtP + 8 ≤ 46133 := by omega
  have hwtZ : (P.wtP : ℤ) + 8 ≤ 46133 := by exact_mod_cast hwt
  obtain ⟨hDz_eq, _, hXz0, hgs0, hcs0, hbud⟩ := reduced_path_budget_8 hP
  have hL1 := reduced_path_theoremD_8 theoremDParams_line1 n8_line1_zone.toLinear hP hred
  set p : ℤ := (∑ C : ActualComponent P, (actualGeom hP C).x) +
    (∑ C : ActualComponent P, ((gap (by omega) hP C : ℕ) : ℤ)) +
    (actualChainCostSumCore hP (by omega) : ℤ)
  have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp_cases with hp0 | hp1 | hp2
  · exact refute_p0 hP hred hwt hp0
  · exact refute_p1 hP hred hwt hp1
  · obtain ⟨L₁, L₂, L₃, R₁, W₁, R₁', R₂, W₂, R₂', R₃, W₃, R₃', hB₁, hB₂, hB₃, hr, hd⟩ :=
      exists_three_sandwiched_of_p2 n8_line1_zone.toLinear hP hred hwt hp2
    exact p2_tight_zone_contradiction_opt hr hd
      (n8_line1_zone L₁ R₁ W₁ R₁' hB₁) (n8_line1_zone L₂ R₂ W₂ R₂' hB₂) (n8_line1_zone L₃ R₃ W₃ R₃' hB₃)

end Superperm.SmallN.N8Lower46134
