import Superperm.SmallN.N8OverlapBsVer0
import Superperm.SmallN.N8OverlapBsVer1
import Superperm.SmallN.N8OverlapBsVer2
import Superperm.SmallN.N8OverlapBsVer3

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8OverlapBsVer

open Superperm.SmallN.N8OverlapCore
open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapBs0
open Superperm.SmallN.N8OverlapBs1
open Superperm.SmallN.N8OverlapBsVer0
open Superperm.SmallN.N8OverlapBsVer1
open Superperm.SmallN.N8OverlapBsVer2
open Superperm.SmallN.N8OverlapBsVer3

def allVerLeaves : List Nat :=
  bsTrieLeaves 40 trie_0 ++ bsTrieLeaves 40 trie_1 ++ bsTrieLeaves 40 trie_2 ++ bsTrieLeaves 40 trie_3

private def checkCoverAux (ls : List Nat) : Nat -> Bool
  | 0 => true
  | n + 1 => ls.contains n && checkCoverAux ls n

theorem all_covered_ok : checkCoverAux allVerLeaves 1184 = true := by decide +kernel

private theorem checkCoverAux_sound {ls : List Nat} :
    ∀ n, checkCoverAux ls n = true → ∀ i < n, i ∈ ls := by
  intro n; induction n with
  | zero => intro _ i hi; omega
  | succ n' ih =>
    intro h i hi
    unfold checkCoverAux at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n'
    · subst he; exact List.contains_iff_mem.mp h.1
    · exact ih h.2 i (by omega)

theorem bs48At_eq_hitBsOf (i : Nat) (hi : i < 1184) :
    bs48At i = hitBsOf (hitRecAt i) false := by
  have hmem := checkCoverAux_sound 1184 all_covered_ok i hi
  unfold allVerLeaves at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((h0 | h1) | h2) | h3
  · exact checkBsTrie_sound 40 (by simpa using ok_0) i h0
  · exact checkBsTrie_sound 40 (by simpa using ok_1) i h1
  · exact checkBsTrie_sound 40 (by simpa using ok_2) i h2
  · exact checkBsTrie_sound 40 (by simpa using ok_3) i h3

end Superperm.SmallN.N8OverlapBsVer
