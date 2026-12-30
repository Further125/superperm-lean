import Superperm.SmallN.N8Line1Sound
import Superperm.SmallN.N8OverlapBsVer
import Superperm.SmallN.N8OverlapF53
import Superperm.SmallN.N8OverlapF54F51
import Superperm.SmallN.N8OverlapF48
import Superperm.SmallN.N8TriplesBw

/-!
# `n = 8` Pure-Kernel Finite Data Checks for `N8OverlapBridge` (`N8OverlapBridgeChecks`)

Separates all finite `decide +kernel` checks (over `5,040` canonical 1-cycles,
`40,320` $S_8$ permutations, `1,184` `hits48All` records, minimal-representative
covers for `tree54`/`tree53`/`tree51`/`tree48`, `triples36` no-proper-superset,
and `checkUnitRule3`) into a dedicated cached module.
Pure core Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms only).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

namespace Superperm.SmallN.N8OverlapBridgeChecks

open SuperpermLowerBounds
open SuperpermLowerBounds.S
open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Match
open Superperm.SmallN.N8Line1Dict
open Superperm.SmallN.N8Line1Core
open Superperm.SmallN.N8Line1Enc
open Superperm.SmallN.N8Line1Sound
open Superperm.SmallN.N8Hit48Data0
open Superperm.SmallN.N8Hit48Data1
open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapBs1
open Superperm.SmallN.N8OverlapCore
open Superperm.SmallN.N8OverlapBsVer
open Superperm.SmallN.N8TriplesBwCore

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

/-! ## 1. Range-All Combinator & Popcount Tables -/

def allRange (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f (lo + n) && allRange f lo n

theorem allRange_true {f : Nat → Bool} {lo n : Nat} (h : allRange f lo n = true) :
    ∀ k, lo ≤ k → k < lo + n → f k = true := by
  induction n with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 h2
    unfold allRange at h; simp only [Bool.and_eq_true] at h
    by_cases he : k = lo + m
    · subst he; exact h.1
    · exact ih h.2 k h1 (by omega)

theorem pop7_eq_count : ∀ m < 128,
    pop7 m = (List.range 7).countP (fun i => m.testBit i) := by decide +kernel

theorem pop8_eq_count : ∀ m < 256,
    pop8 m = (List.range 8).countP (fun i => m.testBit i) := by decide +kernel

/-! ## 2. `unrank7` (`5,040` items) and Combined `permToG32` (`40,320` items) Checks -/

noncomputable def checkUnrank7 (c : Nat) : Bool :=
  let u := unrank7 c
  isPerm24 u && Nat.beq (Nat.shiftRight u 21) 7 && Nat.beq (canonId24 u) c

private theorem unrank7_chunk0 : allRange checkUnrank7 0 2520 = true := by decide +kernel
private theorem unrank7_chunk1 : allRange checkUnrank7 2520 2520 = true := by decide +kernel

theorem unrank7_all_ok {c : Nat} (hc : c < 5040) : checkUnrank7 c = true := by
  by_cases h : c < 2520
  · exact allRange_true unrank7_chunk0 c (by omega) (by omega)
  · exact allRange_true unrank7_chunk1 c (by omega) (by omega)

def checkPerm8 (k : Nat) : Bool :=
  let x := permToG32 k
  let ginv := permInvRank k
  let y := permToG32 ginv
  let q0 := Nat.land x 7; let q1 := Nat.land (Nat.shiftRight x 4) 7
  let q2 := Nat.land (Nat.shiftRight x 8) 7; let q3 := Nat.land (Nat.shiftRight x 12) 7
  let q4 := Nat.land (Nat.shiftRight x 16) 7; let q5 := Nat.land (Nat.shiftRight x 20) 7
  let q6 := Nat.land (Nat.shiftRight x 24) 7; let q7 := Nat.land (Nat.shiftRight x 28) 7
  let p24 := Nat.lor (Nat.shiftLeft q0 21) (Nat.lor (Nat.shiftLeft q1 18)
    (Nat.lor (Nat.shiftLeft q2 15) (Nat.lor (Nat.shiftLeft q3 12)
    (Nat.lor (Nat.shiftLeft q4 9) (Nat.lor (Nat.shiftLeft q5 6)
    (Nat.lor (Nat.shiftLeft q6 3) q7))))))
  let invD (d : Nat) : Bool :=
    let img := Nat.land (Nat.shiftRight x (Nat.shiftLeft d 2)) 7
    Nat.beq (Nat.land (Nat.shiftRight y (Nat.shiftLeft img 2)) 7) d
  Nat.beq (rank8FromG32 x) k &&
  Nat.blt ginv 40320 &&
  Nat.beq y (invG32 x) &&
  Nat.beq (permInvRank ginv) k &&
  isPerm24 p24 &&
  Nat.beq (packU4 p24) x &&
  Nat.beq (Nat.land x 0x88888888) 0 &&
  Nat.blt x (Nat.shiftLeft 1 32) &&
  invD 0 && invD 1 && invD 2 && invD 3 && invD 4 && invD 5 && invD 6 && invD 7

private theorem perm8_chunk0 : allRange checkPerm8 0 10080 = true := by decide +kernel
private theorem perm8_chunk1 : allRange checkPerm8 10080 10080 = true := by decide +kernel
private theorem perm8_chunk2 : allRange checkPerm8 20160 10080 = true := by decide +kernel
private theorem perm8_chunk3 : allRange checkPerm8 30240 10080 = true := by decide +kernel

theorem perm8_all_ok {k : Nat} (hk : k < 40320) : checkPerm8 k = true := by
  by_cases h1 : k < 10080
  · exact allRange_true perm8_chunk0 k (by omega) (by omega)
  · by_cases h2 : k < 20160
    · exact allRange_true perm8_chunk1 k (by omega) (by omega)
    · by_cases h3 : k < 30240
      · exact allRange_true perm8_chunk2 k (by omega) (by omega)
      · exact allRange_true perm8_chunk3 k (by omega) (by omega)

/-! ## 3. `hits48All` Slot Validity, Index Uniqueness, and `dAcc ≤ 129` -/

noncomputable def checkHit48Slots (h : Hit48Rec) : Bool :=
  let chk (ss : List Nat) : Bool :=
    ss.all fun e =>
      let u0 := slotU0 e
      let isSlow := Nat.land (Nat.shiftRight e 30) 1
      let z := Nat.land (Nat.shiftRight e 27) 7
      let lim := Nat.land (Nat.shiftRight e 24) 7
      isPerm24 u0 && Nat.beq (inv32 u0) (Nat.shiftRight e 32) &&
        Nat.ble z 5 && Nat.ble lim 7 &&
        sel(Nat.beq isSlow 1, Nat.beq z 0 && Nat.beq (seam5 u0) (Nat.land e 0xffffff),
          Nat.beq u0 (Nat.land e 0xffffff))
  chk (histSlots 8 h.curHist) && chk (histSlots 96 h.hist)

theorem hits48All_slots_ok : hits48All.all checkHit48Slots = true := by decide +kernel

noncomputable def checkIdxUniqueAux : Nat → List Hit48Rec → Bool
  | _, [] => true
  | mask, h :: hs =>
    if testBit1 mask h.idx then false else checkIdxUniqueAux (setBit mask h.idx) hs

theorem hits48All_idx_unique_ok : checkIdxUniqueAux 0 hits48All = true := by decide +kernel

theorem hits48All_dAcc_le129_ok :
    hits48All.all (fun h => Nat.ble h.dAcc 129) = true := by decide +kernel

/-! ## 4. Minimal-Representative Cover Checks (`tree54`, `tree53`, `tree51`, `tree48`) -/

def skelLeaves : Nat -> TreeSkel -> List Nat
  | 0, _ => []
  | _ + 1, .leaf i => [i]
  | fuel + 1, .node ch => (ch.map (skelLeaves fuel)).flatten

def nonLeafRep51 : List (Nat × Nat) :=
  [(188,187),(864,863),(933,932),(1057,1056),(1131,1130),(1134,1130)]

def nonLeafRep48 : List (Nat × Nat) :=
  [(16,15),(29,28),(42,41),(43,41),(44,41),(45,41),(46,41),(47,41),(48,41),(49,41),(50,41),(51,41),
   (52,41),(53,41),(54,41),(55,41),(56,41),(57,41),(58,41),(59,41),(60,41),(61,41),(62,41),(63,41),
   (64,41),(65,41),(66,41),(67,41),(68,41),(69,41),(70,41),(71,41),(114,113),(139,138),(144,143),
   (145,143),(146,143),(147,143),(148,143),(149,143),(150,143),(151,143),(152,143),(153,143),(154,143),
   (155,143),(156,143),(157,143),(158,143),(159,143),(160,143),(161,143),(162,143),(163,143),(164,143),
   (165,143),(166,143),(167,143),(168,143),(169,143),(170,143),(171,143),(172,143),(173,143),(174,143),
   (175,143),(176,143),(177,143),(178,143),(179,143),(180,143),(181,143),(182,143),(183,143),(184,143),
   (185,143),(186,143),(187,143),(188,143),(189,143),(190,143),(191,143),(192,143),(193,143),(194,143),
   (195,143),(196,143),(197,143),(198,143),(199,143),(208,207),(217,216),(234,233),(242,241),(243,241),
   (244,241),(245,241),(246,241),(247,241),(284,283),(340,339),(351,350),(361,360),(371,370),(403,402),
   (434,433),(459,458),(539,538),(540,538),(541,538),(542,538),(543,538),(544,538),(545,538),(546,538),
   (547,538),(548,538),(565,564),(566,564),(567,564),(568,564),(614,613),(615,613),(616,613),(617,613),
   (672,671),(711,710),(712,710),(713,710),(714,710),(722,721),(723,721),(724,721),(725,721),(726,721),
   (727,721),(728,721),(729,721),(736,735),(743,742),(760,759),(778,777),(785,784),(786,784),(787,784),
   (814,813),(821,820),(859,858),(860,858),(861,858),(862,858),(863,858),(864,858),(865,858),(866,858),
   (867,858),(868,858),(869,858),(870,858),(871,858),(872,858),(873,858),(874,858),(875,858),(876,858),
   (877,858),(878,858),(879,858),(880,858),(881,858),(882,858),(904,903),(919,918),(928,927),(929,927),
   (930,927),(931,927),(932,927),(933,927),(934,927),(942,941),(966,965),(980,979),(1019,1018),(1031,1030),
   (1038,1037),(1052,1051),(1053,1051),(1054,1051),(1055,1051),(1056,1051),(1057,1051),(1058,1051),(1059,1051),
   (1068,1067),(1077,1076),(1097,1096),(1107,1106),(1120,1119),(1121,1119),(1122,1119),(1123,1119),(1124,1119),
   (1125,1119),(1126,1119),(1127,1119),(1128,1119),(1129,1119),(1130,1119),(1131,1119),(1132,1119),(1133,1119),
   (1134,1119),(1135,1119),(1136,1119),(1137,1119),(1138,1119),(1139,1119),(1143,1142),(1162,1161)]

theorem hits54_in_skel54_ok :
    let lvs := skelLeaves 40 skel54
    hits48All.all (fun h => sel(Nat.ble 62 h.sc20, lvs.contains h.idx, true)) = true := by decide +kernel

theorem hits53_in_skel53_ok :
    let lvs := skelLeaves 40 skel53
    hits48All.all (fun h => sel(Nat.ble 61 h.sc20, lvs.contains h.idx && Nat.ble h.dAcc 110, true)) = true := by
  decide +kernel

theorem hits51_cover_ok :
    let lvs := skelLeaves 40 skel51
    hits48All.all (fun h =>
      sel(Nat.ble 59 h.sc20,
        lvs.contains h.idx || nonLeafRep51.any (fun p => Nat.beq p.1 h.idx), true)) &&
    nonLeafRep51.all (fun p =>
      lvs.contains p.2 && Nat.beq (Nat.land (bs48At p.2) (bs48At p.1)) (bs48At p.2)) = true := by
  decide +kernel

theorem hits48_cover_ok :
    let lvs := skelLeaves 40 skel48
    hits48All.all (fun h =>
      lvs.contains h.idx || nonLeafRep48.any (fun p => Nat.beq p.1 h.idx)) &&
    nonLeafRep48.all (fun p =>
      lvs.contains p.2 && Nat.beq (Nat.land (bs48At p.2) (bs48At p.1)) (bs48At p.2)) = true := by
  decide +kernel

/-! ## 5. `triples36` No-Proper-Superset Check (11 Unique Hits) & `checkUnitRule3` -/

def triples36Hits0 : List Nat := [516, 599, 688, 689, 691, 852]
def triples36Hits1 : List Nat := [888, 958, 991, 994, 995]
def triples36Hits : List Nat := triples36Hits0 ++ triples36Hits1

noncomputable def noProperSuperset (i : Nat) : Bool :=
  let bi := bs48At i
  allRange (fun j => Nat.beq j i || !(Nat.beq (Nat.land bi (bs48At j)) bi)) 0 1184

theorem triples36_hits_mem_ok :
    triples36.all (fun t => triples36Hits.contains t.2.1 && triples36Hits.contains t.2.2) = true := by
  decide +kernel

private theorem noProperSuperset_0 : triples36Hits0.all noProperSuperset = true := by decide +kernel
private theorem noProperSuperset_1 : triples36Hits1.all noProperSuperset = true := by decide +kernel

theorem triples36_no_proper_superset {t : Nat × Nat × Nat} (ht : t ∈ triples36) :
    (∀ j < 1184, Nat.land (bs48At t.2.1) (bs48At j) = bs48At t.2.1 → j = t.2.1) ∧
    (∀ j < 1184, Nat.land (bs48At t.2.2) (bs48At j) = bs48At t.2.2 → j = t.2.2) := by
  have hm := List.all_eq_true.mp triples36_hits_mem_ok t ht
  simp only [Bool.and_eq_true] at hm
  have hcheck : ∀ i, triples36Hits.contains i = true →
      ∀ j < 1184, Nat.land (bs48At i) (bs48At j) = bs48At i → j = i := by
    intro i hi j hj hsub
    have hmem : i ∈ triples36Hits0 ∨ i ∈ triples36Hits1 :=
      List.mem_append.mp (List.contains_iff_mem.mp hi)
    have hns : noProperSuperset i = true := by
      rcases hmem with h0 | h1
      · exact List.all_eq_true.mp noProperSuperset_0 i h0
      · exact List.all_eq_true.mp noProperSuperset_1 i h1
    have h1 := allRange_true hns j (by omega) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with heq | hne
    · exact Nat.eq_of_beq_eq_true heq
    · exfalso; rw [hsub, Nat.beq_refl] at hne; cases hne
  exact ⟨hcheck t.2.1 hm.1, hcheck t.2.2 hm.2⟩

noncomputable def checkUnitRule3 : Bool :=
  match pushPiece 7 pId24 [] with
  | none => false
  | some (y0, t0) =>
    (List.range 6).all fun ek1 =>
      match pushPiece 6 (seam8 y0 ek1) t0 with
      | none => true
      | some (y1, t1) =>
        (List.range 6).all fun ek2 =>
          match pushPiece 6 (seam8 y1 ek2) t1 with
          | none => true
          | some _ => false

theorem checkUnitRule3_ok : checkUnitRule3 = true := by decide +kernel

end Superperm.SmallN.N8OverlapBridgeChecks
