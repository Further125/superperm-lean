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
  (6,0),(10,0),(3,0),(1,0),(7,0),(15,0),(4,0),(8,0),(14,0),(2,0),(12,0),(15,1),(15,2),(10,1),(2,1),(4,1),
  (9,0),(0,0),(3,1),(12,1),(15,3),(8,1),(8,2),(11,0),(6,1),(10,2),(3,2),(8,3),(9,1),(15,4),(7,1),(7,2),
  (15,5),(12,2),(2,2),(0,1),(5,0),(10,3),(6,2),(11,1),(10,4),(1,1),(2,3),(13,0),(8,4),(8,5),(13,1),(12,3),
  (1,2),(0,2),(1,3),(3,3),(10,5),(12,4),(9,2),(14,1),(6,3),(12,5),(10,6),(4,2),(11,2),(6,4),(8,6),(9,3),
  (14,2),(8,7),(4,3),(3,4),(1,4),(1,5),(9,4),(1,6),(11,3),(14,3),(4,4),(14,4),(7,3),(0,3),(1,7),(11,4),
  (8,8),(9,5),(13,2),(9,6),(11,5),(3,5),(8,9),(9,7),(0,4),(12,6),(8,10),(7,4),(6,5),(12,7),(11,6),(3,6),
  (10,7),(14,5),(11,7),(3,7),(13,3),(14,6),(15,6),(1,8),(9,8),(3,8),(2,4),(10,8),(12,8),(1,9),(2,5),(0,5),
  (15,7),(8,11),(8,12),(2,6),(5,1),(11,8),(10,9),(1,10),(7,5),(8,13),(6,6),(2,7),(7,6),(10,10),(10,11),(15,8),
  (4,5),(4,6),(15,9),(4,7),(4,8),(4,9),(8,14),(13,4),(2,8),(10,12),(7,7),(6,7),(2,9),(6,8),(13,5),(14,7),
  (5,2),(0,6),(10,13),(9,9),(4,10),(3,9),(2,10),(3,10),(2,11),(10,14),(0,7),(0,8),(2,12),(7,8),(9,10),(9,11),
  (1,11),(2,13),(4,11),(3,11),(13,6),(14,8),(12,9),(11,9),(7,9),(4,12),(2,14),(13,7),(10,15),(1,12),(13,8),(0,9),
  (3,12),(2,15),(13,9),(10,16),(7,10),(14,9),(7,11),(4,13),(5,3),(3,13),(1,13),(1,14),(10,17),(14,10),(3,14),(7,12),
  (4,14),(4,15),(3,15),(6,9),(1,15),(9,12),(13,10),(3,16),(5,4),(7,13),(4,16),(15,10),(6,10),(4,17),(2,16),(0,10),
  (2,17),(3,17),(0,11),(15,11),(4,18),(11,10),(13,11),(7,14),(12,10),(1,16),(5,5),(3,18),(8,15),(12,11),(0,12),(7,15),
  (3,19),(13,12),(15,12),(12,12),(7,16),(1,17),(5,6),(3,20),(11,11),(8,16),(12,13),(11,12),(11,13),(1,18),(0,13),(2,18),
  (1,19),(6,11),(13,13),(15,13),(4,19),(3,21),(13,14),(7,17),(8,17),(2,19),(1,20),(7,18),(6,12),(6,13),(1,21),(1,22),
  (9,13),(12,14),(11,14),(11,15),(5,7),(7,19),(13,15),(6,14),(15,14),(10,18),(10,19),(7,20),(14,11),(3,22),(4,20),(2,20),
  (9,14),(3,23),(0,14),(7,21),(1,23),(1,24),(15,15),(14,12),(14,13),(6,15),(14,14),(8,18),(14,15),(8,19),(8,20),(1,25),
  (0,15),(12,15),(15,16),(14,16),(3,24),(13,16),(10,20),(9,15),(2,21),(5,8),(8,21),(8,22),(1,26),(8,23),(2,22),(1,27),
  (0,16),(14,17),(7,22),(0,17),(14,18),(4,21),(9,16),(9,17),(12,16),(13,17),(0,18),(0,19),(9,18),(13,18),(10,21),(15,17),
  (6,16),(14,19),(5,9),(7,23),(5,10),(7,24),(5,11),(15,18),(13,19),(8,24),(7,25),(4,22),(2,23),(2,24),(0,20),(12,17),
  (4,23),(13,20),(5,12),(5,13),(10,22),(15,19),(5,14),(7,26),(4,24),(15,20),(2,25),(0,21),(6,17),(14,20),(6,18),(9,19),
  (12,18),(0,22),(12,19),(13,21),(12,20),(10,23),(6,19),(5,15),(8,25),(12,21),(7,27),(14,21),(5,16),(9,20),(0,23),(11,16),
  (0,24),(6,20),(10,24),(14,22),(13,22),(3,25),(13,23),(12,22),(11,17),(4,25),(9,21),(8,26),(0,25),(1,28),(9,22),(11,18),
  (1,29),(9,23),(14,23),(7,28),(3,26),(6,21),(6,22),(9,24),(9,25),(4,26),(11,19),(13,24),(15,21),(13,25),(3,27),(5,17),
  (2,26),(3,28),(5,18),(8,27),(9,26),(10,25),(0,26),(2,27),(15,22),(8,28),(8,29),(13,26),(10,26),(0,27),(7,29),(7,30),
  (5,19),(9,27),(3,29),(10,27),(1,30),(9,28),(5,20),(2,28),(13,27),(5,21),(6,23),(15,23),(12,23),(3,30),(1,31),(5,22),
  (6,24),(14,24),(13,28),(6,25),(14,25),(13,29),(15,24),(3,31),(10,28),(12,24),(1,32),(0,28),(4,27),(3,32),(3,33),(12,25),
  (4,28),(6,26),(11,20),(1,33),(3,34),(9,29),(12,26),(10,29),(9,30),(0,29),(8,30),(7,31),(15,25),(1,34),(1,35),(3,35),
  (5,23),(10,30),(12,27),(0,30),(3,36),(5,24),(15,26),(14,26),(15,27),(8,31),(15,28),(15,29),(0,31),(2,29),(13,30),(4,29),
  (2,30),(0,32),(1,36),(2,31),(8,32),(14,27),(2,32),(4,30),(8,33),(12,28),(15,30),(8,34),(4,31),(11,21),(10,31),(13,31),
  (5,25),(6,27),(6,28),(13,32),(3,37),(12,29),(2,33),(0,33),(12,30),(11,22),(9,31),(12,31),(1,37),(15,31),(14,28),(8,35),
  (14,29),(11,23),(12,32),(14,30),(6,29),(10,32),(6,30),(4,32),(13,33),(15,32),(5,26),(8,36),(8,37),(8,38),(7,32),(9,32),
  (4,33),(3,38),(2,34),(15,33),(6,31),(9,33),(7,33),(5,27),(3,39),(10,33),(10,34),(9,34),(5,28),(6,32),(12,33),(11,24),
  (5,29),(12,34),(14,31),(14,32),(4,34),(7,34),(5,30),(9,35),(7,35),(4,35),(11,25),(6,33),(9,36),(7,36),(3,40),(10,35),
  (8,39),(15,34),(15,35),(14,33),(5,31),(15,36),(12,35),(4,36),(13,34),(0,34),(3,41),(13,35),(14,34),(14,35),(13,36),(1,38),
  (4,37),(3,42),(12,36),(11,26),(10,36),(11,27),(9,37),(11,28),(14,36),(8,40),(7,37),(6,34),(3,43),(12,37),(11,29),(13,37),
  (1,39),(12,38),(0,35),(4,38),(5,32),(13,38),(4,39),(2,35),(14,37),(5,33),(12,39),(2,36),(11,30),(7,38),(11,31),(0,36),
  (10,37),(10,38),(15,37),(15,38),(13,39),(7,39),(13,40),(2,37),(6,35),(5,34),(6,36),(11,32),(9,38),(12,40),(10,39),(9,39),
  (8,41),(7,40),(9,40),(6,37),(3,44),(1,40),(0,37),(12,41),(2,38),(1,41),(5,35),(4,40),(11,33),(11,34),(12,42),(14,38),
  (5,36),(15,39),(0,38),(11,35),(8,42),(7,41),(2,39),(2,40),(6,38),(2,41),(9,41),(4,41),(12,43),(10,40),(6,39),(13,41),
  (13,42),(0,39),(2,42),(0,40),(9,42),(6,40),(1,42),(14,39),(7,42),(2,43),(15,40),(0,41),(4,42),(13,43),(5,37),(8,43),
  (9,43),(10,41),(14,40),(5,38),(5,39),(0,42),(4,43),(0,43),(1,43),(11,36),(15,41),(10,42),(14,41),(7,43),(4,44),(4,45),
  (1,44),(9,44),(1,45),(0,44),(8,44),(14,42),(12,44),(12,45),(8,45),(13,44),(10,43),(2,44),(5,40),(6,41),(8,46),(2,45),
  (10,44),(5,41),(5,42),(3,45),(5,43),(8,47),(11,37),(3,46),(1,46),(15,42),(1,47),(9,45),(0,45),(12,46),(11,38),(8,48),
  (9,46),(0,46),(7,44),(6,42),(3,47),(8,49),(7,45),(14,43),(8,50),(6,43),(6,44),(3,48),(12,47),(6,45),(7,46),(8,51),
  (5,44),(11,39),(6,46),(13,45),(10,45),(11,40),(0,47),(10,46),(14,44),(6,47),(7,47),(3,49),(0,48),(12,48),(3,50),(11,41),
  (5,45),(14,45),(14,46),(7,48),(10,47),(0,49),(12,49),(2,46),(15,43),(2,47),(9,47),(15,44),(2,48),(9,48),(8,52),(0,50),
  (11,42),(5,46),(13,46),(5,47),(2,49),(2,50),(15,45),(11,43),(7,49),(7,50),(9,49),(11,44),(2,51),(11,45),(9,50),(5,48),
  (1,48),(15,46),(12,50),(9,51),(10,48),(6,48),(4,46),(6,49),(14,47),(15,47),(15,48),(10,49),(4,47),(11,46),(12,51),(6,50),
  (14,48),(3,51),(10,50),(9,52),(9,53),(13,47),(10,51),(5,49),(11,47),(15,49),(11,48),(13,48),(14,49),(4,48),(4,49),(5,50),
  (15,50),(6,51),(15,51),(7,51),(14,50),(13,49),(6,52),(2,52),(4,50),(5,51),(12,52),(11,49),(13,50),(11,50),(14,51),(15,52),
  (6,53),(7,52),(13,51),(1,49),(3,52),(1,50),(13,52),(1,51),(4,51),(0,51),(11,51),(10,52),(4,52),(8,53),(1,52),(5,52),
  (10,53),(14,52),(0,52),(7,53),(11,52)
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

private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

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
  | 0 =>
    have hlt : pos < cutList_0.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_0 _ (List.getElem_mem hlt)
  | 1 =>
    have hlt : pos < cutList_1.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_1 _ (List.getElem_mem hlt)
  | 2 =>
    have hlt : pos < cutList_2.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_2 _ (List.getElem_mem hlt)
  | 3 =>
    have hlt : pos < cutList_3.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_3 _ (List.getElem_mem hlt)
  | 4 =>
    have hlt : pos < cutList_4.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_4 _ (List.getElem_mem hlt)
  | 5 =>
    have hlt : pos < cutList_5.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_5 _ (List.getElem_mem hlt)
  | 6 =>
    have hlt : pos < cutList_6.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_6 _ (List.getElem_mem hlt)
  | 7 =>
    have hlt : pos < cutList_7.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_7 _ (List.getElem_mem hlt)
  | 8 =>
    have hlt : pos < cutList_8.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_8 _ (List.getElem_mem hlt)
  | 9 =>
    have hlt : pos < cutList_9.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_9 _ (List.getElem_mem hlt)
  | 10 =>
    have hlt : pos < cutList_10.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_10 _ (List.getElem_mem hlt)
  | 11 =>
    have hlt : pos < cutList_11.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_11 _ (List.getElem_mem hlt)
  | 12 =>
    have hlt : pos < cutList_12.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_12 _ (List.getElem_mem hlt)
  | 13 =>
    have hlt : pos < cutList_13.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_13 _ (List.getElem_mem hlt)
  | 14 =>
    have hlt : pos < cutList_14.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_14 _ (List.getElem_mem hlt)
  | 15 =>
    have hlt : pos < cutList_15.length := Nat.le_of_ble_eq_true hp
    rw [getD_eq_getElem' _ _ hlt]
    exact cuts_safe_15 _ (List.getElem_mem hlt)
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
