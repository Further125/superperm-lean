import Superperm.SmallN.N8TriplesBw0
import Superperm.SmallN.N8TriplesBw1
import Superperm.SmallN.N8TriplesBw2
import Superperm.SmallN.N8TriplesBw3

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8TriplesBw

open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapCore
open Superperm.SmallN.N8TriplesBwCore
open Superperm.SmallN.N8TriplesBw0
open Superperm.SmallN.N8TriplesBw1
open Superperm.SmallN.N8TriplesBw2
open Superperm.SmallN.N8TriplesBw3

theorem all_triples36_bw15_dead :
    ∀ t ∈ triples36,
      Bw15Dead yBwInit (tripleInitUsed t.1 t.2.1 t.2.2)
        (hitRecAt t.2.2).sc20 (hitRecAt t.2.2).dAcc 0 2 0 ∨
      Bw15Dead yBwInit (tripleInitUsed (permInvRank t.1) t.2.2 t.2.1)
        (hitRecAt t.2.1).sc20 (hitRecAt t.2.1).dAcc 0 2 0 := by
  intro t ht
  unfold triples36 at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw2.bw_0_691_691)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw0.bw_0_691_991)
  · exact Or.inr (by rw [show permInvRank 0 = 0 by decide]; exact checkTripleBw15_sound N8TriplesBw0.bw_0_691_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw3.bw_0_852_852)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw2.bw_0_991_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw1.bw_390_691_691)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw1.bw_390_691_991)
  · exact Or.inr (by rw [show permInvRank 390 = 390 by decide]; exact checkTripleBw15_sound N8TriplesBw1.bw_390_691_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw0.bw_390_991_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw1.bw_5552_516_516)
  · exact Or.inr (by rw [show permInvRank 7392 = 20330 by decide]; exact checkTripleBw15_sound N8TriplesBw2.bw_20330_691_599)
  · exact Or.inr (by rw [show permInvRank 8810 = 20360 by decide]; exact checkTripleBw15_sound N8TriplesBw2.bw_20360_852_852)
  · exact Or.inr (by rw [show permInvRank 8810 = 20360 by decide]; exact checkTripleBw15_sound N8TriplesBw1.bw_20360_852_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw1.bw_9192_691_852)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw3.bw_10800_691_691)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw3.bw_11162_691_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw1.bw_11190_991_691)
  · exact Or.inr (by rw [show permInvRank 11282 = 15878 by decide]; exact checkTripleBw15_sound N8TriplesBw1.bw_15878_852_852)
  · exact Or.inr (by rw [show permInvRank 11282 = 15878 by decide]; exact checkTripleBw15_sound N8TriplesBw2.bw_15878_852_958)
  · exact Or.inr (by rw [show permInvRank 12264 = 12264 by decide]; exact checkTripleBw15_sound N8TriplesBw0.bw_12264_991_691)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw0.bw_12264_991_691)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw3.bw_12264_991_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw0.bw_12654_691_991)
  · exact Or.inr (by rw [show permInvRank 17090 = 23888 by decide]; exact checkTripleBw15_sound N8TriplesBw3.bw_23888_852_852)
  · exact Or.inr (by rw [show permInvRank 17558 = 32642 by decide]; exact checkTripleBw15_sound N8TriplesBw3.bw_32642_688_991)
  · exact Or.inr (by rw [show permInvRank 17558 = 32642 by decide]; exact checkTripleBw15_sound N8TriplesBw2.bw_32642_689_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw2.bw_26070_991_991)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw0.bw_28374_691_691)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw0.bw_28374_691_991)
  · exact Or.inr (by rw [show permInvRank 28374 = 28374 by decide]; exact checkTripleBw15_sound N8TriplesBw0.bw_28374_691_991)
  · exact Or.inr (by rw [show permInvRank 29198 = 32940 by decide]; exact checkTripleBw15_sound N8TriplesBw3.bw_32940_691_991)
  · exact Or.inr (by rw [show permInvRank 29198 = 32940 by decide]; exact checkTripleBw15_sound N8TriplesBw0.bw_32940_691_994)
  · exact Or.inr (by rw [show permInvRank 29198 = 32940 by decide]; exact checkTripleBw15_sound N8TriplesBw1.bw_32940_691_995)
  · exact Or.inl (checkTripleBw15_of_seams N8TriplesBw2.bw_31832_852_852_s0 N8TriplesBw3.bw_31832_852_852_s1 N8TriplesBw2.bw_31832_852_852_s2 N8TriplesBw3.bw_31832_852_852_s3 N8TriplesBw1.bw_31832_852_852_s4 N8TriplesBw0.bw_31832_852_852_s5)
  · exact Or.inr (by rw [show permInvRank 31832 = 31832 by decide]; exact checkTripleBw15_sound N8TriplesBw3.bw_31832_888_852)
  · exact Or.inl (checkTripleBw15_sound N8TriplesBw3.bw_31832_888_852)

theorem triples36_dAcc_le :
    ∀ t ∈ triples36,
      (hitRecAt t.2.1).dAcc ≤ 79 ∧ (hitRecAt t.2.2).dAcc ≤ 79 ∧
      t.2.1 < 1184 ∧ t.2.2 < 1184 := by
  intro t ht
  have h := List.all_eq_true.mp triples36_dAcc_le_ok t ht
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1.1, Nat.le_of_ble_eq_true h.1.1.2,
         Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩

end Superperm.SmallN.N8TriplesBw
