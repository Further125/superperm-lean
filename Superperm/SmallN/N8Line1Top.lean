import Superperm.SmallN.N8Line1Data0
import Superperm.SmallN.N8Line1Data1
import Superperm.SmallN.N8Line1Data2
import Superperm.SmallN.N8Line1Data3
import Superperm.SmallN.N8Line1Data4
import Superperm.SmallN.N8Line1Data5
import Superperm.SmallN.N8Line1Data6
import Superperm.SmallN.N8Line1Data7
import Superperm.SmallN.N8Line1Data8
import Superperm.SmallN.N8Line1Data9
import Superperm.SmallN.N8Line1Data10
import Superperm.SmallN.N8Line1Data11
import Superperm.SmallN.N8Line1Data12
import Superperm.SmallN.N8Line1Data13
import Superperm.SmallN.N8Line1Data14
import Superperm.SmallN.N8Line1Data15
import Superperm.SmallN.N8Line1Bw0
import Superperm.SmallN.N8Line1Bw1
import Superperm.SmallN.N8Line1Dfa0
import Superperm.SmallN.N8Line1Dfa1

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Top

open Superperm.SmallN.N8Line1Dict Superperm.SmallN.N8Line1Core
open Superperm.SmallN.N8Line1Data0
open Superperm.SmallN.N8Line1Data1
open Superperm.SmallN.N8Line1Data2
open Superperm.SmallN.N8Line1Data3
open Superperm.SmallN.N8Line1Data4
open Superperm.SmallN.N8Line1Data5
open Superperm.SmallN.N8Line1Data6
open Superperm.SmallN.N8Line1Data7
open Superperm.SmallN.N8Line1Data8
open Superperm.SmallN.N8Line1Data9
open Superperm.SmallN.N8Line1Data10
open Superperm.SmallN.N8Line1Data11
open Superperm.SmallN.N8Line1Data12
open Superperm.SmallN.N8Line1Data13
open Superperm.SmallN.N8Line1Data14
open Superperm.SmallN.N8Line1Data15
open Superperm.SmallN.N8Line1Bw0 Superperm.SmallN.N8Line1Bw1

def skelStream : Nat := 0x800000000000210000000000000000000000000000000006cdb5eb00000000000000000042000000000d9b6bd60000000000000000000000000000000000000000000000000000000000001249

def allCutsSpec : List (Nat × Nat) := [
  (3,0),(7,0),(15,0),(15,1),(14,0),(6,0),(4,0),(15,2),(8,0),(12,0),(11,0),(8,1),(13,0),(4,1),(0,0),(1,0),
  (3,1),(10,0),(8,2),(10,1),(15,3),(14,1),(15,4),(10,2),(3,2),(3,3),(5,0),(2,0),(3,4),(9,0),(1,1),(12,1),
  (9,1),(6,1),(7,1),(9,2),(15,5),(4,2),(6,2),(11,1),(10,3),(2,1),(2,2),(5,1),(8,3),(15,6),(5,2),(6,3),
  (11,2),(15,7),(15,8),(15,9),(5,3),(13,1),(9,3),(8,4),(0,1),(14,2),(13,2),(1,2),(10,4),(6,4),(3,5),(14,3),
  (14,4),(12,2),(14,5),(13,3),(9,4),(1,3),(14,6),(11,3),(5,4),(8,5),(4,3),(7,2),(1,4),(14,7),(11,4),(5,5),
  (2,3),(3,6),(4,4),(13,4),(4,5),(0,2),(2,4),(3,7),(14,8),(13,5),(3,8),(1,5),(0,3),(6,5),(5,6),(3,9),
  (4,6),(2,5),(4,7),(6,6),(12,3),(8,6),(9,5),(9,6),(3,10),(6,7),(10,5),(2,6),(6,8),(11,5),(12,4),(10,6),
  (13,6),(8,7),(3,11),(4,8),(15,10),(5,7),(3,12),(12,5),(0,4),(8,8),(0,5),(12,6),(1,6),(5,8),(1,7),(7,3),
  (14,9),(10,7),(7,4),(12,7),(14,10),(4,9),(3,13),(7,5),(12,8),(11,6),(14,11),(0,6),(12,9),(6,9),(13,7),(2,7),
  (7,6),(0,7),(4,10),(11,7),(1,8),(15,11),(8,9),(6,10),(3,14),(4,11),(14,12),(1,9),(7,7),(6,11),(1,10),(6,12),
  (4,12),(2,8),(9,7),(6,13),(14,13),(8,10),(6,14),(2,9),(0,8),(1,11),(8,11),(8,12),(10,8),(10,9),(11,8),(7,8),
  (3,15),(12,10),(7,9),(4,13),(1,12),(8,13),(12,11),(0,9),(7,10),(8,14),(1,13),(10,10),(0,10),(15,12),(10,11),(7,11),
  (4,14),(4,15),(3,16),(6,15),(11,9),(5,9),(10,12),(13,8),(15,13),(1,14),(14,14),(9,8),(9,9),(14,15),(2,10),(0,11),
  (9,10),(3,17),(0,12),(9,11),(14,16),(11,10),(8,15),(7,12),(1,15),(6,16),(2,11),(15,14),(3,18),(11,11),(0,13),(10,13),
  (14,17),(5,10),(15,15),(12,12),(12,13),(3,19),(7,13),(3,20),(9,12),(15,16),(6,17),(5,11),(2,12),(11,12),(10,14),(6,18),
  (12,14),(15,17),(11,13),(6,19),(4,16),(2,13),(8,16),(6,20),(12,15),(2,14),(0,14),(10,15),(3,21),(4,17),(2,15),(9,13),
  (5,12),(6,21),(5,13),(11,14),(10,16),(10,17),(7,14),(11,15),(7,15),(13,9),(1,16),(10,18),(6,22),(13,10),(14,18),(11,16),
  (11,17),(13,11),(10,19),(0,15),(9,14),(11,18),(9,15),(13,12),(8,17),(0,16),(8,18),(2,16),(6,23),(10,20),(2,17),(9,16),
  (10,21),(6,24),(15,18),(14,19),(3,22),(11,19),(11,20),(11,21),(12,16),(7,16),(5,14),(8,19),(1,17),(15,19),(9,17),(1,18),
  (15,20),(14,20),(10,22),(12,17),(0,17),(1,19),(12,18),(9,18),(6,25),(7,17),(10,23),(7,18),(11,22),(7,19),(4,18),(9,19),
  (0,18),(2,18),(15,21),(1,20),(0,19),(1,21),(15,22),(7,20),(7,21),(2,19),(1,22),(14,21),(2,20),(7,22),(10,24),(13,13),
  (14,22),(7,23),(8,20),(2,21),(11,23),(4,19),(7,24),(12,19),(4,20),(6,26),(8,21),(10,25),(4,21),(14,23),(5,15),(3,23),
  (6,27),(14,24),(6,28),(12,20),(13,14),(3,24),(11,24),(7,25),(15,23),(6,29),(12,21),(8,22),(2,22),(0,20),(0,21),(9,20),
  (14,25),(5,16),(13,15),(13,16),(12,22),(15,24),(5,17),(13,17),(11,25),(1,23),(14,26),(8,23),(14,27),(1,24),(14,28),(9,21),
  (1,25),(5,18),(15,25),(8,24),(3,25),(0,22),(0,23),(3,26),(12,23),(9,22),(5,19),(7,26),(9,23),(7,27),(13,18),(15,26),
  (12,24),(13,19),(15,27),(2,23),(3,27),(10,26),(0,24),(3,28),(15,28),(8,25),(4,22),(7,28),(13,20),(14,29),(3,29),(12,25),
  (2,24),(9,24),(3,30),(0,25),(9,25),(12,26),(5,20),(8,26),(13,21),(2,25),(5,21),(7,29),(13,22),(13,23),(11,26),(7,30),
  (4,23),(8,27),(12,27),(4,24),(6,30),(11,27),(9,26),(13,24),(10,27),(11,28),(10,28),(0,26),(14,30),(1,26),(13,25),(13,26),
  (9,27),(4,25),(11,29),(6,31),(1,27),(11,30),(6,32),(4,26),(9,28),(0,27),(3,31),(1,28),(1,29),(11,31),(15,29),(13,27),
  (7,31),(4,27),(6,33),(10,29),(10,30),(15,30),(4,28),(8,28),(9,29),(2,26),(0,28),(8,29),(14,31),(10,31),(6,34),(14,32),
  (12,28),(10,32),(11,32),(12,29),(1,30),(8,30),(12,30),(14,33),(2,27),(14,34),(9,30),(3,32),(7,32),(5,22),(4,29),(7,33),
  (15,31),(6,35),(3,33),(7,34),(8,31),(6,36),(4,30),(10,33),(12,31),(5,23),(3,34),(10,34),(11,33),(11,34),(8,32),(2,28),
  (2,29),(5,24),(10,35),(8,33),(0,29),(4,31),(0,30),(12,32),(12,33),(2,30),(9,31),(3,35),(3,36),(2,31),(2,32),(3,37),
  (14,35),(13,28),(12,34),(9,32),(6,37),(12,35),(9,33),(15,32),(8,34),(4,32),(11,35),(3,38),(7,35),(14,36),(12,36),(5,25),
  (15,33),(6,38),(6,39),(12,37),(4,33),(1,31),(15,34),(14,37),(0,31),(9,34),(4,34),(0,32),(3,39),(0,33),(15,35),(1,32),
  (2,33),(9,35),(9,36),(8,35),(15,36),(9,37),(14,38),(14,39),(7,36),(15,37),(5,26),(7,37),(8,36),(8,37),(7,38),(13,29),
  (12,38),(13,30),(6,40),(5,27),(4,35),(5,28),(3,40),(3,41),(8,38),(2,34),(1,33),(0,34),(13,31),(13,32),(11,36),(7,39),
  (11,37),(6,41),(10,36),(13,33),(6,42),(7,40),(1,34),(3,42),(8,39),(9,38),(6,43),(12,39),(5,29),(0,35),(5,30),(11,38),
  (4,36),(4,37),(9,39),(2,35),(7,41),(1,35),(7,42),(10,37),(0,36),(15,38),(0,37),(2,36),(11,39),(13,34),(4,38),(3,43),
  (2,37),(1,36),(13,35),(0,38),(13,36),(11,40),(10,38),(12,40),(8,40),(15,39),(14,40),(14,41),(5,31),(1,37),(10,39),(11,41),
  (4,39),(6,44),(0,39),(3,44),(2,38),(1,38),(8,41),(3,45),(0,40),(12,41),(5,32),(14,42),(0,41),(10,40),(9,40),(10,41),
  (5,33),(14,43),(11,42),(10,42),(8,42),(3,46),(10,43),(8,43),(10,44),(12,42),(2,39),(0,42),(13,37),(5,34),(2,40),(2,41),
  (3,47),(5,35),(13,38),(5,36),(7,43),(14,44),(4,40),(10,45),(11,43),(4,41),(15,40),(5,37),(11,44),(1,39),(14,45),(1,40),
  (15,41),(5,38),(11,45),(10,46),(5,39),(8,44),(1,41),(13,39),(2,42),(12,43),(4,42),(12,44),(15,42),(0,43),(8,45),(8,46),
  (5,40),(2,43),(15,43),(12,45),(15,44),(4,43),(10,47),(13,40),(9,41),(2,44),(11,46),(5,41),(14,46),(13,41),(2,45),(2,46),
  (3,48),(14,47),(12,46),(3,49),(15,45),(2,47),(1,42),(14,48),(5,42),(9,42),(0,44),(8,47),(6,45),(0,45),(1,43),(2,48),
  (1,44),(2,49),(11,47),(7,44),(4,44),(5,43),(0,46),(11,48),(7,45),(5,44),(0,47),(13,42),(8,48),(13,43),(8,49),(5,45),
  (6,46),(15,46),(15,47),(1,45),(4,45),(10,48),(6,47),(7,46),(6,48),(9,43),(5,46),(4,46),(12,47),(13,44),(15,48),(14,49),
  (9,44),(5,47),(13,45),(2,50),(10,49),(2,51),(15,49),(4,47),(12,48),(12,49),(11,49),(9,45),(12,50),(11,50),(3,50),(15,50),
  (11,51),(9,46),(13,46),(3,51),(4,48),(6,49),(1,46),(4,49),(8,50),(9,47),(13,47),(13,48),(1,47),(12,51),(13,49),(14,50),
  (14,51),(3,52),(13,50),(3,53),(9,48),(5,48),(0,48),(7,47),(4,50),(9,49),(5,49),(6,50),(6,51),(0,49),(14,52),(15,51),
  (4,51),(5,50),(9,50),(0,50),(8,51),(13,51),(4,52),(2,52),(1,48),(2,53),(1,49),(4,53),(6,52),(9,51),(15,52),(7,48),
  (0,51),(1,50),(8,52),(12,52),(13,52),(7,49),(7,50),(1,51),(5,51),(0,52),(10,50),(7,51),(1,52),(5,52),(10,51),(10,52),
  (11,52),(1,53),(0,53),(7,52),(9,52)
]

def getShardCut (sh pos : Nat) : CutRec :=
  match sh with
  | 0 => cutList_0.getD pos defaultCut
  | 1 => cutList_1.getD pos defaultCut
  | 2 => cutList_2.getD pos defaultCut
  | 3 => cutList_3.getD pos defaultCut
  | 4 => cutList_4.getD pos defaultCut
  | 5 => cutList_5.getD pos defaultCut
  | 6 => cutList_6.getD pos defaultCut
  | 7 => cutList_7.getD pos defaultCut
  | 8 => cutList_8.getD pos defaultCut
  | 9 => cutList_9.getD pos defaultCut
  | 10 => cutList_10.getD pos defaultCut
  | 11 => cutList_11.getD pos defaultCut
  | 12 => cutList_12.getD pos defaultCut
  | 13 => cutList_13.getD pos defaultCut
  | 14 => cutList_14.getD pos defaultCut
  | _ => cutList_15.getD pos defaultCut

def allCuts : List CutRec := allCutsSpec.map (fun p => getShardCut p.1 p.2)

def allShardsOk : Bool :=
  allCutsSpec.all (fun p =>
    match p.1 with
    | 0 => Nat.blt p.2 cutList_0.length
    | 1 => Nat.blt p.2 cutList_1.length
    | 2 => Nat.blt p.2 cutList_2.length
    | 3 => Nat.blt p.2 cutList_3.length
    | 4 => Nat.blt p.2 cutList_4.length
    | 5 => Nat.blt p.2 cutList_5.length
    | 6 => Nat.blt p.2 cutList_6.length
    | 7 => Nat.blt p.2 cutList_7.length
    | 8 => Nat.blt p.2 cutList_8.length
    | 9 => Nat.blt p.2 cutList_9.length
    | 10 => Nat.blt p.2 cutList_10.length
    | 11 => Nat.blt p.2 cutList_11.length
    | 12 => Nat.blt p.2 cutList_12.length
    | 13 => Nat.blt p.2 cutList_13.length
    | 14 => Nat.blt p.2 cutList_14.length
    | 15 => Nat.blt p.2 cutList_15.length
    | _ => false)

theorem allShardsOk_true : allShardsOk = true := by decide +kernel

theorem skel_ok : checkSkelRoot 140 skelStream allCuts = true := by decide +kernel

private theorem getD_safe : ∀ (L : List CutRec) (pos : Nat),
    (∀ c ∈ L, SafeCut 420 c) → Nat.blt pos L.length = true →
    SafeCut 420 (L.getD pos defaultCut)
  | [], _, _, hp => by cases hp
  | c :: cs, 0, hL, _ => by simpa [List.getD] using hL c (List.Mem.head _)
  | _ :: cs, pos + 1, hL, hp => by
    simpa [List.getD] using getD_safe cs pos (fun x hx => hL x (List.Mem.tail _ hx))
      (Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ (Nat.le_of_ble_eq_true hp)))

private theorem getShardCut_safe (p : Nat × Nat)
    (hp : (match p.1 with
      | 0 => Nat.blt p.2 cutList_0.length
      | 1 => Nat.blt p.2 cutList_1.length
      | 2 => Nat.blt p.2 cutList_2.length
      | 3 => Nat.blt p.2 cutList_3.length
      | 4 => Nat.blt p.2 cutList_4.length
      | 5 => Nat.blt p.2 cutList_5.length
      | 6 => Nat.blt p.2 cutList_6.length
      | 7 => Nat.blt p.2 cutList_7.length
      | 8 => Nat.blt p.2 cutList_8.length
      | 9 => Nat.blt p.2 cutList_9.length
      | 10 => Nat.blt p.2 cutList_10.length
      | 11 => Nat.blt p.2 cutList_11.length
      | 12 => Nat.blt p.2 cutList_12.length
      | 13 => Nat.blt p.2 cutList_13.length
      | 14 => Nat.blt p.2 cutList_14.length
      | 15 => Nat.blt p.2 cutList_15.length
      | _ => false) = true) :
    SafeCut 420 (getShardCut p.1 p.2) := by
  rcases p with ⟨sh, pos⟩
  dsimp only [getShardCut] at hp ⊢
  match sh with
  | 0 => exact getD_safe _ _ cuts_safe_0 hp
  | 1 => exact getD_safe _ _ cuts_safe_1 hp
  | 2 => exact getD_safe _ _ cuts_safe_2 hp
  | 3 => exact getD_safe _ _ cuts_safe_3 hp
  | 4 => exact getD_safe _ _ cuts_safe_4 hp
  | 5 => exact getD_safe _ _ cuts_safe_5 hp
  | 6 => exact getD_safe _ _ cuts_safe_6 hp
  | 7 => exact getD_safe _ _ cuts_safe_7 hp
  | 8 => exact getD_safe _ _ cuts_safe_8 hp
  | 9 => exact getD_safe _ _ cuts_safe_9 hp
  | 10 => exact getD_safe _ _ cuts_safe_10 hp
  | 11 => exact getD_safe _ _ cuts_safe_11 hp
  | 12 => exact getD_safe _ _ cuts_safe_12 hp
  | 13 => exact getD_safe _ _ cuts_safe_13 hp
  | 14 => exact getD_safe _ _ cuts_safe_14 hp
  | 15 => exact getD_safe _ _ cuts_safe_15 hp
  | _ + 16 => cases hp

theorem allCuts_safe : ∀ c ∈ allCuts, SafeCut 420 c := by
  intro c hc
  unfold allCuts at hc
  rw [List.mem_map] at hc
  rcases hc with ⟨p, hp, rfl⟩
  have hok := List.all_eq_true.mp allShardsOk_true p hp
  exact getShardCut_safe p hok

theorem root02_safe : SafeRoot02 560 :=
  checkSkelRoot_sound 140 420 skelStream allCuts skel_ok allCuts_safe

def bwAllCovered : Bool :=
  (List.range 22).all (fun i => (bwList_0 ++ bwList_1).any (fun b => Nat.beq b.hitIdx i))

theorem bwAllCovered_true : bwAllCovered = true := by decide +kernel

theorem hits22_bw_safe : ∀ i < 22, SafeBwIdx 176 i := by
  intro i hi
  have hmem : i ∈ List.range 22 := List.mem_range.mpr hi
  have hany := List.all_eq_true.mp bwAllCovered_true i hmem
  rcases List.any_eq_true.mp hany with ⟨b, hb, heq⟩
  have hbi : b.hitIdx = i := Nat.eq_of_beq_eq_true heq
  rw [← hbi]
  rcases List.mem_append.mp hb with hb0 | hb1
  · exact bw_safe_0 b hb0
  · exact bw_safe_1 b hb1

end Superperm.SmallN.N8Line1Top
