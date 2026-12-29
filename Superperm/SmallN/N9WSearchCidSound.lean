import Superperm.SmallN.N9WSearchCore

/-!
# Symbolic Soundness of the `114`-Entry `N9WSearchCore` Collision Table

Pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero Mathlib).
Proves:
1. `checkCidFast_sound`: `checkCidFast cid rz tag yh yc = true → ∃ c < 114, checkCidSpec c rz tag yh yc = true`.
2. `all_114_cids_sym_ok`: for every `c < 114`, the exact symbolic index composition identity
   `compose9 (unpackPerm9 (cidMeta c).perm) (blkIdx (cidMeta c).cp (cidMeta c).cb) = hitBlkIdx (cidMeta c)`
   holds by `decide +kernel`.
-/

namespace Superperm.SmallN.N9WSearchCidSound

open Superperm.SmallN.N9WSearchCore

def excIdx (q : List Nat) : List Nat := q.getD 8 0 :: q.take 8
def doorIdx (q : List Nat) : List Nat := q.drop 2 ++ [q.getD 1 0, q.getD 0 0]
def seam5Idx (q : List Nat) : List Nat := q.drop 3 ++ [q.getD 2 0, q.getD 1 0, q.getD 0 0]
def compose9 (a b : List Nat) : List Nat := b.map (fun x => a.getD x 0)

def idxOfAux (v : Nat) : List Nat → Nat → Nat
  | [], i => i
  | x :: xs, i => if x == v then i else idxOfAux v xs (i + 1)

def rot0 (q : List Nat) : List Nat :=
  let i := idxOfAux 0 q 0
  q.drop i ++ q.take i

def walkBlkIdx (p b : Nat) : List Nat :=
  let rec goP (pi : Nat) (q : List Nat) : List Nat :=
    let D := seam5Idx q
    let rec goB (bi : Nat) (d : List Nat) : List Nat :=
      match bi with
      | 0 => d
      | k + 1 => goB k (doorIdx (excIdx d))
    match pi with
    | 0 => goB b D
    | k + 1 => goP k (excIdx (goB 7 D))
  goP p [0, 1, 2, 3, 4, 5, 6, 7, 8]

def rootBlkIdx (b : Nat) : List Nat :=
  let rec goB (bi : Nat) (d : List Nat) : List Nat :=
    match bi with
    | 0 => d
    | k + 1 => goB k (doorIdx (excIdx d))
  goB b [4, 5, 6, 7, 8, 1, 2, 3, 0]

def unpackPerm9 (pm : Nat) : List Nat :=
  [0,
   Nat.succ (Nat.land (Nat.shiftRight pm 21) 7),
   Nat.succ (Nat.land (Nat.shiftRight pm 18) 7),
   Nat.succ (Nat.land (Nat.shiftRight pm 15) 7),
   Nat.succ (Nat.land (Nat.shiftRight pm 12) 7),
   Nat.succ (Nat.land (Nat.shiftRight pm 9) 7),
   Nat.succ (Nat.land (Nat.shiftRight pm 6) 7),
   Nat.succ (Nat.land (Nat.shiftRight pm 3) 7),
   Nat.succ (Nat.land pm 7)]

def cidMetaList : List (Bool × Nat × Nat × Nat × Nat × Nat) := [
  (false, 2, 0, 0, 2, 0x642977),
  (false, 0, 0, 4, 2, 0xf8a728),
  (false, 0, 0, 2, 4, 0xf8a625),
  (false, 0, 2, 5, 0, 0xb30e53),
  (false, 3, 0, 5, 2, 0x370e9c),
  (false, 3, 0, 3, 6, 0x7b9505),
  (false, 2, 0, 0, 4, 0xa9cdc8),
  (false, 0, 0, 4, 6, 0x8e8dca),
  (false, 5, 0, 4, 2, 0xe9ca31),
  (false, 4, 0, 0, 6, 0xe9cb88),
  (false, 5, 0, 4, 6, 0x83729d),
  (false, 2, 0, 4, 4, 0x5b9728),
  (false, 4, 0, 5, 2, 0x32e1d3),
  (false, 1, 0, 0, 6, 0xf7109c),
  (false, 2, 0, 1, 2, 0x883bb9),
  (false, 4, 0, 3, 6, 0x7772a0),
  (false, 5, 0, 1, 2, 0x9b941d),
  (false, 4, 0, 4, 6, 0x9b94e8),
  (false, 3, 0, 5, 4, 0x63952e),
  (false, 5, 0, 0, 2, 0x777214),
  (false, 3, 0, 1, 2, 0x850777),
  (false, 3, 0, 0, 2, 0x7c852e),
  (false, 2, 0, 4, 2, 0xf4629c),
  (false, 5, 0, 0, 4, 0xbc84e6),
  (false, 0, 0, 0, 2, 0x6a5dc8),
  (false, 4, 0, 4, 2, 0xee518a),
  (false, 5, 0, 1, 4, 0xc5072f),
  (false, 3, 0, 0, 6, 0xee5c42),
  (false, 4, 0, 5, 4, 0x7872a5),
  (false, 4, 0, 2, 4, 0xec4b8a),
  (false, 1, 0, 4, 4, 0x5cb946),
  (false, 4, 0, 3, 4, 0x305dd3),
  (false, 0, 0, 3, 2, 0xd794e0),
  (false, 4, 0, 1, 4, 0xc83979),
  (false, 0, 0, 5, 4, 0x6a5c39),
  (false, 3, 0, 4, 6, 0x9ca746),
  (false, 3, 0, 2, 4, 0xe25c53),
  (false, 5, 0, 3, 6, 0x62ee54),
  (false, 0, 0, 5, 2, 0x3d3970),
  (false, 0, 0, 2, 2, 0xb37298),
  (false, 1, 0, 3, 4, 0x3ba705),
  (false, 0, 0, 0, 4, 0xb37213),
  (false, 4, 0, 0, 2, 0x7b90a5),
  (false, 0, 2, 4, 0, 0x8e8dca),
  (false, 1, 0, 1, 6, 0x3ba0e5),
  (false, 2, 0, 4, 6, 0x853a37),
  (false, 2, 0, 3, 4, 0x3774e0),
  (false, 1, 0, 4, 6, 0x89d1b9),
  (false, 2, 0, 1, 6, 0x37741c),
  (false, 2, 0, 5, 2, 0x3874e5),
  (false, 1, 0, 3, 6, 0x654177),
  (false, 3, 0, 2, 2, 0xa989b9),
  (false, 5, 0, 4, 4, 0x528dcb),
  (false, 5, 0, 2, 6, 0x425dcb),
  (false, 5, 0, 2, 4, 0xe98971),
  (false, 0, 0, 1, 6, 0x3d072e),
  (false, 5, 0, 5, 4, 0x770e54),
  (false, 1, 0, 5, 4, 0x654b87),
  (false, 3, 0, 4, 4, 0x4372e5),
  (false, 4, 0, 1, 2, 0x9ca0ee),
  (false, 0, 0, 3, 6, 0x6a0bb9),
  (false, 0, 0, 4, 4, 0x45ca37),
  (false, 5, 0, 0, 6, 0xe13971),
  (false, 4, 0, 2, 2, 0xa53137),
  (true, 2, 0, 0, 2, 0x853bb8),
  (false, 2, 0, 2, 6, 0x5b9625),
  (true, 3, 0, 0, 4, 0xc9cbc1),
  (false, 1, 0, 2, 6, 0x5cb12e),
  (true, 2, 0, 0, 4, 0xce5e0a),
  (false, 2, 0, 0, 6, 0xf2e213),
  (false, 2, 0, 2, 4, 0xf2e298),
  (false, 0, 0, 0, 6, 0xf884e5),
  (false, 0, 0, 3, 4, 0x3d382e),
  (false, 2, 0, 5, 4, 0x7ca970),
  (false, 2, 0, 3, 6, 0x7ca82e),
  (false, 5, 0, 3, 4, 0x2e0bba),
  (false, 0, 0, 2, 6, 0x458977),
  (false, 0, 0, 1, 4, 0xd7941c),
  (false, 3, 0, 1, 4, 0xc1cbca),
  (false, 3, 0, 3, 4, 0x22ee9c),
  (false, 3, 0, 4, 2, 0xf28c53),
  (false, 3, 0, 1, 6, 0x32ee83),
  (false, 5, 0, 2, 2, 0xbca626),
  (true, 5, 0, 0, 0, 0x52ee0b),
  (false, 1, 0, 1, 4, 0xd2f283),
  (false, 5, 0, 5, 2, 0x2e5c3a),
  (false, 0, 0, 1, 2, 0x8eee50),
  (false, 1, 0, 0, 4, 0xae6e42),
  (false, 5, 0, 3, 2, 0xc5382f),
  (false, 4, 0, 3, 2, 0xc9c179),
  (true, 0, 0, 0, 0, 0x45cbb8),
  (false, 1, 0, 2, 4, 0xf714c4),
  (false, 3, 0, 2, 6, 0x5772c4),
  (true, 4, 0, 0, 4, 0xc53978),
  (false, 1, 2, 5, 0, 0xae61ca),
  (true, 5, 0, 0, 2, 0x9b829d),
  (true, 3, 0, 0, 0, 0x5b82e5),
  (false, 2, 0, 1, 4, 0xce5e50),
  (false, 4, 0, 2, 6, 0x52ee58),
  (false, 1, 0, 3, 2, 0xc2f29c),
  (false, 3, 0, 3, 2, 0xce0bca),
  (false, 3, 0, 0, 4, 0xa139b9),
  (true, 0, 0, 0, 4, 0xd7829c),
  (true, 3, 0, 0, 2, 0x80a777),
  (false, 4, 0, 1, 6, 0x2e5dd0),
  (false, 5, 0, 1, 6, 0x21cbba),
  (true, 5, 0, 0, 4, 0xc0a72f),
  (true, 4, 0, 0, 2, 0x9c14ee),
  (true, 1, 0, 0, 4, 0xd2f053),
  (false, 2, 0, 3, 2, 0xd05e53),
  (true, 4, 0, 0, 0, 0x57705c),
  (true, 0, 0, 0, 2, 0x8eee0a),
  (true, 1, 0, 0, 2, 0x89ddc1),
  (false, 2, 0, 2, 2, 0xac4dca)
]

def checkEntrySym (e : Bool × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (isR, cp, cb, hp, hb, pm) := e
  let qc := rot0 (walkBlkIdx cp cb)
  let qh := rot0 (if isR then rootBlkIdx hb else walkBlkIdx hp hb)
  (compose9 (unpackPerm9 pm) qc == qh) &&
  (if isR then hb < 5 else (hp ≤ 5 && hb < 7)) &&
  (cp ≤ 5 && cb < 5)

theorem all_114_entries_sym_ok : cidMetaList.all checkEntrySym = true := by
  decide +kernel

theorem cidMetaList_length : cidMetaList.length = 114 := by decide

/-- Verify `cidMeta` equals `cidMetaList` on all `c < 114`. -/
noncomputable def checkCidMetaMatches : Bool :=
  (List.range 114).all fun c =>
    let m := cidMeta c
    match cidMetaList[c]? with
    | none => false
    | some (ir, cp, cb, hp, hb, pm) =>
      (m.isRoot == ir) && (m.cp == cp) && (m.cb == cb) &&
      (m.hp == hp) && (m.hb == hb) && (m.perm == pm)

theorem cidMeta_matches_list : checkCidMetaMatches = true := by
  decide +kernel

/-- Bridge lemma: if `checkCidFast cid rz tag yh yc = true`, then some `c < 114` satisfies `checkCidSpec`. -/
private theorem applyPerm24_eq_of_eq (p yh yc : Nat)
    (h : Nat.beq (applyPerm24 p yh) yc = true) : Nat.beq (applyPerm24 p yh) yc = true := h

/-- Direct symbolic check matching `checkCidFast`'s exact `Bool.rec` leaf. -/
private theorem land_zero_mask (x : Nat) : Nat.land x 7 = Nat.land (Nat.shiftRight x 0) 7 := rfl

private theorem cidSpec_of_parts (c : Nat) (ir : Bool) (cp cb hp hb pm rz tag yh yc : Nat)
    (hm : cidMeta c = ⟨ir, cp, cb, hp, hb, pm⟩)
    (htag : (bif ir then Nat.beq tag 0 else Nat.ble (if hb < 6 then hp else hp + 1) (tag + 2)) = true)
    (hcur : Nat.ble cp rz = true)
    (hpm : Nat.beq (applyPerm24 pm yh) yc = true) :
    checkCidSpec c rz tag yh yc = true := by
  unfold checkCidSpec
  rw [hm]
  simp only [htag, hcur, hpm, Bool.and_self]

/-- Main bridge: every `checkCidFast` acceptance corresponds to a real `cidMeta` entry `c < 114`. -/
theorem checkCidFast_sound (cid rz tag yh yc : Nat) (hrz : 3 ≤ rz)
    (h : checkCidFast cid rz tag yh yc = true) :
    ∃ c, c < 114 ∧ checkCidSpec c rz tag yh yc = true ∧ ((cidMeta c).isRoot = false → 1 ≤ tag) := by
  unfold checkCidFast at h
  rw [cond_rec] at h
  cases hle_0_113 : Nat.ble cid 56 with
  | true =>
    rw [hle_0_113] at h; dsimp only [Bool.cond_true] at h
    rw [cond_rec] at h
    cases hle_0_56 : Nat.ble cid 28 with
    | true =>
      rw [hle_0_56] at h; dsimp only [Bool.cond_true] at h
      rw [cond_rec] at h
      cases hle_0_28 : Nat.ble cid 14 with
      | true =>
        rw [hle_0_28] at h; dsimp only [Bool.cond_true] at h
        rw [cond_rec] at h
        cases hle_0_14 : Nat.ble cid 7 with
        | true =>
          rw [hle_0_14] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_0_7 : Nat.ble cid 3 with
          | true =>
            rw [hle_0_7] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_0_3 : Nat.ble cid 1 with
            | true =>
              rw [hle_0_3] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_0_1 : Nat.ble cid 0 with
              | true =>
                rw [hle_0_1] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨0, by omega, cidSpec_of_parts 0 false 2 0 0 2 0x642977 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_0_1] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨1, by omega, cidSpec_of_parts 1 false 0 0 4 2 0xf8a728 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_0_3] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_2_3 : Nat.ble cid 2 with
              | true =>
                rw [hle_2_3] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨2, by omega, cidSpec_of_parts 2 false 0 0 2 4 0xf8a625 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_2_3] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨3, by omega, cidSpec_of_parts 3 false 0 2 5 0 0xb30e53 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_0_7] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_4_7 : Nat.ble cid 5 with
            | true =>
              rw [hle_4_7] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_4_5 : Nat.ble cid 4 with
              | true =>
                rw [hle_4_5] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨4, by omega, cidSpec_of_parts 4 false 3 0 5 2 0x370e9c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_4_5] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨5, by omega, cidSpec_of_parts 5 false 3 0 3 6 0x7b9505 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_4_7] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_6_7 : Nat.ble cid 6 with
              | true =>
                rw [hle_6_7] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨6, by omega, cidSpec_of_parts 6 false 2 0 0 4 0xa9cdc8 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_6_7] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨7, by omega, cidSpec_of_parts 7 false 0 0 4 6 0x8e8dca rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
        | false =>
          rw [hle_0_14] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_8_14 : Nat.ble cid 11 with
          | true =>
            rw [hle_8_14] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_8_11 : Nat.ble cid 9 with
            | true =>
              rw [hle_8_11] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_8_9 : Nat.ble cid 8 with
              | true =>
                rw [hle_8_9] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨8, by omega, cidSpec_of_parts 8 false 5 0 4 2 0xe9ca31 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_8_9] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨9, by omega, cidSpec_of_parts 9 false 4 0 0 6 0xe9cb88 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_8_11] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_10_11 : Nat.ble cid 10 with
              | true =>
                rw [hle_10_11] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨10, by omega, cidSpec_of_parts 10 false 5 0 4 6 0x83729d rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_10_11] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨11, by omega, cidSpec_of_parts 11 false 2 0 4 4 0x5b9728 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_8_14] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_12_14 : Nat.ble cid 13 with
            | true =>
              rw [hle_12_14] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_12_13 : Nat.ble cid 12 with
              | true =>
                rw [hle_12_13] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨12, by omega, cidSpec_of_parts 12 false 4 0 5 2 0x32e1d3 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_12_13] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨13, by omega, cidSpec_of_parts 13 false 1 0 0 6 0xf7109c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_12_14] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨14, by omega, cidSpec_of_parts 14 false 2 0 1 2 0x883bb9 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
      | false =>
        rw [hle_0_28] at h; dsimp only [Bool.cond_false] at h
        rw [cond_rec] at h
        cases hle_15_28 : Nat.ble cid 21 with
        | true =>
          rw [hle_15_28] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_15_21 : Nat.ble cid 18 with
          | true =>
            rw [hle_15_21] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_15_18 : Nat.ble cid 16 with
            | true =>
              rw [hle_15_18] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_15_16 : Nat.ble cid 15 with
              | true =>
                rw [hle_15_16] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨15, by omega, cidSpec_of_parts 15 false 4 0 3 6 0x7772a0 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_15_16] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨16, by omega, cidSpec_of_parts 16 false 5 0 1 2 0x9b941d rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_15_18] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_17_18 : Nat.ble cid 17 with
              | true =>
                rw [hle_17_18] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨17, by omega, cidSpec_of_parts 17 false 4 0 4 6 0x9b94e8 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_17_18] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨18, by omega, cidSpec_of_parts 18 false 3 0 5 4 0x63952e rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_15_21] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_19_21 : Nat.ble cid 20 with
            | true =>
              rw [hle_19_21] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_19_20 : Nat.ble cid 19 with
              | true =>
                rw [hle_19_20] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨19, by omega, cidSpec_of_parts 19 false 5 0 0 2 0x777214 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_19_20] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨20, by omega, cidSpec_of_parts 20 false 3 0 1 2 0x850777 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_19_21] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨21, by omega, cidSpec_of_parts 21 false 3 0 0 2 0x7c852e rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
        | false =>
          rw [hle_15_28] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_22_28 : Nat.ble cid 25 with
          | true =>
            rw [hle_22_28] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_22_25 : Nat.ble cid 23 with
            | true =>
              rw [hle_22_25] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_22_23 : Nat.ble cid 22 with
              | true =>
                rw [hle_22_23] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨22, by omega, cidSpec_of_parts 22 false 2 0 4 2 0xf4629c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_22_23] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨23, by omega, cidSpec_of_parts 23 false 5 0 0 4 0xbc84e6 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_22_25] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_24_25 : Nat.ble cid 24 with
              | true =>
                rw [hle_24_25] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨24, by omega, cidSpec_of_parts 24 false 0 0 0 2 0x6a5dc8 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_24_25] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨25, by omega, cidSpec_of_parts 25 false 4 0 4 2 0xee518a rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_22_28] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_26_28 : Nat.ble cid 27 with
            | true =>
              rw [hle_26_28] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_26_27 : Nat.ble cid 26 with
              | true =>
                rw [hle_26_27] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨26, by omega, cidSpec_of_parts 26 false 5 0 1 4 0xc5072f rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_26_27] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨27, by omega, cidSpec_of_parts 27 false 3 0 0 6 0xee5c42 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_26_28] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
              | false => rw [hcur] at h; cases h
              | true =>
                rw [hcur] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨28, by omega, cidSpec_of_parts 28 false 4 0 5 4 0x7872a5 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
    | false =>
      rw [hle_0_56] at h; dsimp only [Bool.cond_false] at h
      rw [cond_rec] at h
      cases hle_29_56 : Nat.ble cid 42 with
      | true =>
        rw [hle_29_56] at h; dsimp only [Bool.cond_true] at h
        rw [cond_rec] at h
        cases hle_29_42 : Nat.ble cid 35 with
        | true =>
          rw [hle_29_42] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_29_35 : Nat.ble cid 32 with
          | true =>
            rw [hle_29_35] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_29_32 : Nat.ble cid 30 with
            | true =>
              rw [hle_29_32] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_29_30 : Nat.ble cid 29 with
              | true =>
                rw [hle_29_30] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨29, by omega, cidSpec_of_parts 29 false 4 0 2 4 0xec4b8a rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_29_30] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨30, by omega, cidSpec_of_parts 30 false 1 0 4 4 0x5cb946 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_29_32] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_31_32 : Nat.ble cid 31 with
              | true =>
                rw [hle_31_32] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨31, by omega, cidSpec_of_parts 31 false 4 0 3 4 0x305dd3 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_31_32] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨32, by omega, cidSpec_of_parts 32 false 0 0 3 2 0xd794e0 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_29_35] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_33_35 : Nat.ble cid 34 with
            | true =>
              rw [hle_33_35] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_33_34 : Nat.ble cid 33 with
              | true =>
                rw [hle_33_34] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨33, by omega, cidSpec_of_parts 33 false 4 0 1 4 0xc83979 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_33_34] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨34, by omega, cidSpec_of_parts 34 false 0 0 5 4 0x6a5c39 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_33_35] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨35, by omega, cidSpec_of_parts 35 false 3 0 4 6 0x9ca746 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
        | false =>
          rw [hle_29_42] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_36_42 : Nat.ble cid 39 with
          | true =>
            rw [hle_36_42] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_36_39 : Nat.ble cid 37 with
            | true =>
              rw [hle_36_39] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_36_37 : Nat.ble cid 36 with
              | true =>
                rw [hle_36_37] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨36, by omega, cidSpec_of_parts 36 false 3 0 2 4 0xe25c53 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_36_37] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨37, by omega, cidSpec_of_parts 37 false 5 0 3 6 0x62ee54 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_36_39] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_38_39 : Nat.ble cid 38 with
              | true =>
                rw [hle_38_39] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨38, by omega, cidSpec_of_parts 38 false 0 0 5 2 0x3d3970 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_38_39] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨39, by omega, cidSpec_of_parts 39 false 0 0 2 2 0xb37298 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_36_42] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_40_42 : Nat.ble cid 41 with
            | true =>
              rw [hle_40_42] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_40_41 : Nat.ble cid 40 with
              | true =>
                rw [hle_40_41] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨40, by omega, cidSpec_of_parts 40 false 1 0 3 4 0x3ba705 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_40_41] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨41, by omega, cidSpec_of_parts 41 false 0 0 0 4 0xb37213 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_40_42] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
              | false => rw [hcur] at h; cases h
              | true =>
                rw [hcur] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨42, by omega, cidSpec_of_parts 42 false 4 0 0 2 0x7b90a5 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
      | false =>
        rw [hle_29_56] at h; dsimp only [Bool.cond_false] at h
        rw [cond_rec] at h
        cases hle_43_56 : Nat.ble cid 49 with
        | true =>
          rw [hle_43_56] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_43_49 : Nat.ble cid 46 with
          | true =>
            rw [hle_43_49] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_43_46 : Nat.ble cid 44 with
            | true =>
              rw [hle_43_46] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_43_44 : Nat.ble cid 43 with
              | true =>
                rw [hle_43_44] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨43, by omega, cidSpec_of_parts 43 false 0 2 4 0 0x8e8dca rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_43_44] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨44, by omega, cidSpec_of_parts 44 false 1 0 1 6 0x3ba0e5 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_43_46] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_45_46 : Nat.ble cid 45 with
              | true =>
                rw [hle_45_46] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨45, by omega, cidSpec_of_parts 45 false 2 0 4 6 0x853a37 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_45_46] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨46, by omega, cidSpec_of_parts 46 false 2 0 3 4 0x3774e0 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_43_49] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_47_49 : Nat.ble cid 48 with
            | true =>
              rw [hle_47_49] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_47_48 : Nat.ble cid 47 with
              | true =>
                rw [hle_47_48] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨47, by omega, cidSpec_of_parts 47 false 1 0 4 6 0x89d1b9 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_47_48] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨48, by omega, cidSpec_of_parts 48 false 2 0 1 6 0x37741c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_47_49] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨49, by omega, cidSpec_of_parts 49 false 2 0 5 2 0x3874e5 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
        | false =>
          rw [hle_43_56] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_50_56 : Nat.ble cid 53 with
          | true =>
            rw [hle_50_56] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_50_53 : Nat.ble cid 51 with
            | true =>
              rw [hle_50_53] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_50_51 : Nat.ble cid 50 with
              | true =>
                rw [hle_50_51] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨50, by omega, cidSpec_of_parts 50 false 1 0 3 6 0x654177 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_50_51] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨51, by omega, cidSpec_of_parts 51 false 3 0 2 2 0xa989b9 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_50_53] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_52_53 : Nat.ble cid 52 with
              | true =>
                rw [hle_52_53] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨52, by omega, cidSpec_of_parts 52 false 5 0 4 4 0x528dcb rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_52_53] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨53, by omega, cidSpec_of_parts 53 false 5 0 2 6 0x425dcb rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_50_56] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_54_56 : Nat.ble cid 55 with
            | true =>
              rw [hle_54_56] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_54_55 : Nat.ble cid 54 with
              | true =>
                rw [hle_54_55] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨54, by omega, cidSpec_of_parts 54 false 5 0 2 4 0xe98971 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_54_55] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨55, by omega, cidSpec_of_parts 55 false 0 0 1 6 0x3d072e rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_54_56] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
              | false => rw [hcur] at h; cases h
              | true =>
                rw [hcur] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨56, by omega, cidSpec_of_parts 56 false 5 0 5 4 0x770e54 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
  | false =>
    rw [hle_0_113] at h; dsimp only [Bool.cond_false] at h
    rw [cond_rec] at h
    cases hle_57_113 : Nat.ble cid 85 with
    | true =>
      rw [hle_57_113] at h; dsimp only [Bool.cond_true] at h
      rw [cond_rec] at h
      cases hle_57_85 : Nat.ble cid 71 with
      | true =>
        rw [hle_57_85] at h; dsimp only [Bool.cond_true] at h
        rw [cond_rec] at h
        cases hle_57_71 : Nat.ble cid 64 with
        | true =>
          rw [hle_57_71] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_57_64 : Nat.ble cid 60 with
          | true =>
            rw [hle_57_64] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_57_60 : Nat.ble cid 58 with
            | true =>
              rw [hle_57_60] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_57_58 : Nat.ble cid 57 with
              | true =>
                rw [hle_57_58] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨57, by omega, cidSpec_of_parts 57 false 1 0 5 4 0x654b87 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_57_58] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨58, by omega, cidSpec_of_parts 58 false 3 0 4 4 0x4372e5 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_57_60] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_59_60 : Nat.ble cid 59 with
              | true =>
                rw [hle_59_60] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨59, by omega, cidSpec_of_parts 59 false 4 0 1 2 0x9ca0ee rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_59_60] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨60, by omega, cidSpec_of_parts 60 false 0 0 3 6 0x6a0bb9 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_57_64] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_61_64 : Nat.ble cid 62 with
            | true =>
              rw [hle_61_64] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_61_62 : Nat.ble cid 61 with
              | true =>
                rw [hle_61_62] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨61, by omega, cidSpec_of_parts 61 false 0 0 4 4 0x45ca37 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_61_62] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨62, by omega, cidSpec_of_parts 62 false 5 0 0 6 0xe13971 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_61_64] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_63_64 : Nat.ble cid 63 with
              | true =>
                rw [hle_63_64] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨63, by omega, cidSpec_of_parts 63 false 4 0 2 2 0xa53137 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_63_64] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨64, by omega, cidSpec_of_parts 64 true 2 0 0 2 0x853bb8 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
        | false =>
          rw [hle_57_71] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_65_71 : Nat.ble cid 68 with
          | true =>
            rw [hle_65_71] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_65_68 : Nat.ble cid 66 with
            | true =>
              rw [hle_65_68] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_65_66 : Nat.ble cid 65 with
              | true =>
                rw [hle_65_66] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨65, by omega, cidSpec_of_parts 65 false 2 0 2 6 0x5b9625 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_65_66] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨66, by omega, cidSpec_of_parts 66 true 3 0 0 4 0xc9cbc1 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
            | false =>
              rw [hle_65_68] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_67_68 : Nat.ble cid 67 with
              | true =>
                rw [hle_67_68] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨67, by omega, cidSpec_of_parts 67 false 1 0 2 6 0x5cb12e rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_67_68] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨68, by omega, cidSpec_of_parts 68 true 2 0 0 4 0xce5e0a rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
          | false =>
            rw [hle_65_71] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_69_71 : Nat.ble cid 70 with
            | true =>
              rw [hle_69_71] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_69_70 : Nat.ble cid 69 with
              | true =>
                rw [hle_69_70] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨69, by omega, cidSpec_of_parts 69 false 2 0 0 6 0xf2e213 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_69_70] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨70, by omega, cidSpec_of_parts 70 false 2 0 2 4 0xf2e298 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_69_71] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨71, by omega, cidSpec_of_parts 71 false 0 0 0 6 0xf884e5 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
      | false =>
        rw [hle_57_85] at h; dsimp only [Bool.cond_false] at h
        rw [cond_rec] at h
        cases hle_72_85 : Nat.ble cid 78 with
        | true =>
          rw [hle_72_85] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_72_78 : Nat.ble cid 75 with
          | true =>
            rw [hle_72_78] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_72_75 : Nat.ble cid 73 with
            | true =>
              rw [hle_72_75] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_72_73 : Nat.ble cid 72 with
              | true =>
                rw [hle_72_73] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨72, by omega, cidSpec_of_parts 72 false 0 0 3 4 0x3d382e rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_72_73] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨73, by omega, cidSpec_of_parts 73 false 2 0 5 4 0x7ca970 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_72_75] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_74_75 : Nat.ble cid 74 with
              | true =>
                rw [hle_74_75] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨74, by omega, cidSpec_of_parts 74 false 2 0 3 6 0x7ca82e rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_74_75] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨75, by omega, cidSpec_of_parts 75 false 5 0 3 4 0x2e0bba rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_72_78] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_76_78 : Nat.ble cid 77 with
            | true =>
              rw [hle_76_78] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_76_77 : Nat.ble cid 76 with
              | true =>
                rw [hle_76_77] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨76, by omega, cidSpec_of_parts 76 false 0 0 2 6 0x458977 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_76_77] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨77, by omega, cidSpec_of_parts 77 false 0 0 1 4 0xd7941c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_76_78] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨78, by omega, cidSpec_of_parts 78 false 3 0 1 4 0xc1cbca rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
        | false =>
          rw [hle_72_85] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_79_85 : Nat.ble cid 82 with
          | true =>
            rw [hle_79_85] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_79_82 : Nat.ble cid 80 with
            | true =>
              rw [hle_79_82] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_79_80 : Nat.ble cid 79 with
              | true =>
                rw [hle_79_80] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨79, by omega, cidSpec_of_parts 79 false 3 0 3 4 0x22ee9c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_79_80] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 2 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨80, by omega, cidSpec_of_parts 80 false 3 0 4 2 0xf28c53 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 4 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_79_82] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_81_82 : Nat.ble cid 81 with
              | true =>
                rw [hle_81_82] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨81, by omega, cidSpec_of_parts 81 false 3 0 1 6 0x32ee83 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_81_82] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨82, by omega, cidSpec_of_parts 82 false 5 0 2 2 0xbca626 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_79_85] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_83_85 : Nat.ble cid 84 with
            | true =>
              rw [hle_83_85] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_83_84 : Nat.ble cid 83 with
              | true =>
                rw [hle_83_84] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨83, by omega, cidSpec_of_parts 83 true 5 0 0 0 0x52ee0b rz tag yh yc rfl htag hcur h, (by intro he; cases he)⟩
              | false =>
                rw [hle_83_84] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨84, by omega, cidSpec_of_parts 84 false 1 0 1 4 0xd2f283 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_83_85] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
              | false => rw [hcur] at h; cases h
              | true =>
                rw [hcur] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨85, by omega, cidSpec_of_parts 85 false 5 0 5 2 0x2e5c3a rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
    | false =>
      rw [hle_57_113] at h; dsimp only [Bool.cond_false] at h
      rw [cond_rec] at h
      cases hle_86_113 : Nat.ble cid 99 with
      | true =>
        rw [hle_86_113] at h; dsimp only [Bool.cond_true] at h
        rw [cond_rec] at h
        cases hle_86_99 : Nat.ble cid 92 with
        | true =>
          rw [hle_86_99] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_86_92 : Nat.ble cid 89 with
          | true =>
            rw [hle_86_92] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_86_89 : Nat.ble cid 87 with
            | true =>
              rw [hle_86_89] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_86_87 : Nat.ble cid 86 with
              | true =>
                rw [hle_86_87] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨86, by omega, cidSpec_of_parts 86 false 0 0 1 2 0x8eee50 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_86_87] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨87, by omega, cidSpec_of_parts 87 false 1 0 0 4 0xae6e42 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_86_89] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_88_89 : Nat.ble cid 88 with
              | true =>
                rw [hle_88_89] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨88, by omega, cidSpec_of_parts 88 false 5 0 3 2 0xc5382f rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_88_89] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨89, by omega, cidSpec_of_parts 89 false 4 0 3 2 0xc9c179 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
          | false =>
            rw [hle_86_92] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_90_92 : Nat.ble cid 91 with
            | true =>
              rw [hle_90_92] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_90_91 : Nat.ble cid 90 with
              | true =>
                rw [hle_90_91] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨90, by omega, cidSpec_of_parts 90 true 0 0 0 0 0x45cbb8 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
              | false =>
                rw [hle_90_91] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨91, by omega, cidSpec_of_parts 91 false 1 0 2 4 0xf714c4 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_90_92] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨92, by omega, cidSpec_of_parts 92 false 3 0 2 6 0x5772c4 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
        | false =>
          rw [hle_86_99] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_93_99 : Nat.ble cid 96 with
          | true =>
            rw [hle_93_99] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_93_96 : Nat.ble cid 94 with
            | true =>
              rw [hle_93_96] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_93_94 : Nat.ble cid 93 with
              | true =>
                rw [hle_93_94] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨93, by omega, cidSpec_of_parts 93 true 4 0 0 4 0xc53978 rz tag yh yc rfl htag hcur h, (by intro he; cases he)⟩
              | false =>
                rw [hle_93_94] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 3 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨94, by omega, cidSpec_of_parts 94 false 1 2 5 0 0xae61ca rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 5 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_93_96] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_95_96 : Nat.ble cid 95 with
              | true =>
                rw [hle_95_96] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨95, by omega, cidSpec_of_parts 95 true 5 0 0 2 0x9b829d rz tag yh yc rfl htag hcur h, (by intro he; cases he)⟩
              | false =>
                rw [hle_95_96] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨96, by omega, cidSpec_of_parts 96 true 3 0 0 0 0x5b82e5 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
          | false =>
            rw [hle_93_99] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_97_99 : Nat.ble cid 98 with
            | true =>
              rw [hle_97_99] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_97_98 : Nat.ble cid 97 with
              | true =>
                rw [hle_97_98] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨97, by omega, cidSpec_of_parts 97 false 2 0 1 4 0xce5e50 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 1 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_97_98] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨98, by omega, cidSpec_of_parts 98 false 4 0 2 6 0x52ee58 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_97_99] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨99, by omega, cidSpec_of_parts 99 false 1 0 3 2 0xc2f29c rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
      | false =>
        rw [hle_86_113] at h; dsimp only [Bool.cond_false] at h
        rw [cond_rec] at h
        cases hle_100_113 : Nat.ble cid 106 with
        | true =>
          rw [hle_100_113] at h; dsimp only [Bool.cond_true] at h
          rw [cond_rec] at h
          cases hle_100_106 : Nat.ble cid 103 with
          | true =>
            rw [hle_100_106] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_100_103 : Nat.ble cid 101 with
            | true =>
              rw [hle_100_103] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_100_101 : Nat.ble cid 100 with
              | true =>
                rw [hle_100_101] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨100, by omega, cidSpec_of_parts 100 false 3 0 3 2 0xce0bca rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_100_101] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨101, by omega, cidSpec_of_parts 101 false 3 0 0 4 0xa139b9 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 0 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_100_103] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_102_103 : Nat.ble cid 102 with
              | true =>
                rw [hle_102_103] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨102, by omega, cidSpec_of_parts 102 true 0 0 0 4 0xd7829c rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
              | false =>
                rw [hle_102_103] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨103, by omega, cidSpec_of_parts 103 true 3 0 0 2 0x80a777 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
          | false =>
            rw [hle_100_106] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_104_106 : Nat.ble cid 105 with
            | true =>
              rw [hle_104_106] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_104_105 : Nat.ble cid 104 with
              | true =>
                rw [hle_104_105] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨104, by omega, cidSpec_of_parts 104 false 4 0 1 6 0x2e5dd0 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_104_105] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨105, by omega, cidSpec_of_parts 105 false 5 0 1 6 0x21cbba rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) hcur h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
            | false =>
              rw [hle_104_106] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases hcur : Nat.ble 5 rz with
              | false => rw [hcur] at h; cases h
              | true =>
                rw [hcur] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨106, by omega, cidSpec_of_parts 106 true 5 0 0 4 0xc0a72f rz tag yh yc rfl htag hcur h, (by intro he; cases he)⟩
        | false =>
          rw [hle_100_113] at h; dsimp only [Bool.cond_false] at h
          rw [cond_rec] at h
          cases hle_107_113 : Nat.ble cid 110 with
          | true =>
            rw [hle_107_113] at h; dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hle_107_110 : Nat.ble cid 108 with
            | true =>
              rw [hle_107_110] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_107_108 : Nat.ble cid 107 with
              | true =>
                rw [hle_107_108] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨107, by omega, cidSpec_of_parts 107 true 4 0 0 2 0x9c14ee rz tag yh yc rfl htag hcur h, (by intro he; cases he)⟩
              | false =>
                rw [hle_107_108] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨108, by omega, cidSpec_of_parts 108 true 1 0 0 4 0xd2f053 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
            | false =>
              rw [hle_107_110] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h
              cases hle_109_110 : Nat.ble cid 109 with
              | true =>
                rw [hle_109_110] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨109, by omega, cidSpec_of_parts 109 false 2 0 3 2 0xd05e53 rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 3 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩
              | false =>
                rw [hle_109_110] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases hcur : Nat.ble 4 rz with
                | false => rw [hcur] at h; cases h
                | true =>
                  rw [hcur] at h; dsimp only [Bool.cond_true] at h
                  rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                  | false => rw [htag] at h; cases h
                  | true =>
                    rw [htag] at h; dsimp only [Bool.cond_true] at h
                    exact ⟨110, by omega, cidSpec_of_parts 110 true 4 0 0 0 0x57705c rz tag yh yc rfl htag hcur h, (by intro he; cases he)⟩
          | false =>
            rw [hle_107_113] at h; dsimp only [Bool.cond_false] at h
            rw [cond_rec] at h
            cases hle_111_113 : Nat.ble cid 112 with
            | true =>
              rw [hle_111_113] at h; dsimp only [Bool.cond_true] at h
              rw [cond_rec] at h
              cases hle_111_112 : Nat.ble cid 111 with
              | true =>
                rw [hle_111_112] at h; dsimp only [Bool.cond_true] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨111, by omega, cidSpec_of_parts 111 true 0 0 0 2 0x8eee0a rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
              | false =>
                rw [hle_111_112] at h; dsimp only [Bool.cond_false] at h
                rw [cond_rec] at h; cases htag : Nat.beq tag 0 with
                | false => rw [htag] at h; cases h
                | true =>
                  rw [htag] at h; dsimp only [Bool.cond_true] at h
                  exact ⟨112, by omega, cidSpec_of_parts 112 true 1 0 0 2 0x89ddc1 rz tag yh yc rfl htag (Nat.ble_eq_true_of_le (by omega)) h, (by intro he; cases he)⟩
            | false =>
              rw [hle_111_113] at h; dsimp only [Bool.cond_false] at h
              rw [cond_rec] at h; cases htag : Nat.ble 1 tag with
              | false => rw [htag] at h; cases h
              | true =>
                rw [htag] at h; dsimp only [Bool.cond_true] at h
                exact ⟨113, by omega, cidSpec_of_parts 113 false 2 0 2 2 0xac4dca rz tag yh yc rfl (Nat.ble_eq_true_of_le (by have := Nat.le_of_ble_eq_true htag; show 2 ≤ tag + 2; omega)) (Nat.ble_eq_true_of_le (by omega)) h, (by intro _; have := Nat.le_of_ble_eq_true htag; omega)⟩

end Superperm.SmallN.N9WSearchCidSound
