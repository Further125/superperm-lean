/-!
# `n = 9` Direct `S.WStatement 9 1 55 9` Macro Witness Verifier Core

Zero imports, pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero custom axioms).
Verifies the exact `2,778,446`-node (`904,643`-collision) macro tree equivalent to the
`25,214,918`-node `S.search 9 53 18 90 108 55 1066` refutation.
-/

namespace Superperm.SmallN.N9WSearchCore

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

theorem cond_rec {α : Type} (c : Bool) (a b : α) :
    @Bool.rec (fun _ => α) b a c = (bif c then a else b) := by
  cases c <;> rfl

/-- Initial `24`-bit packed exit word after the root `d = 2` piece (`967812345`). -/
def yRoot24 : Nat := 0xbb829c

/-- Total number of collision table entries. -/
def nCids : Nat := 114

/-- Metadata for a collision table entry. -/
structure CidMeta where
  isRoot : Bool
  cp : Nat
  cb : Nat
  hp : Nat
  hb : Nat
  perm : Nat

/-- Exact `114`-entry collision metadata table (`mismatch = 0`, `bad_rz = 0`). -/
noncomputable def cidMeta (cid : Nat) : CidMeta :=
  sel(Nat.ble cid 56,
  sel(Nat.ble cid 28,
    sel(Nat.ble cid 14,
      sel(Nat.ble cid 7,
        sel(Nat.ble cid 3,
          sel(Nat.ble cid 1,
            sel(Nat.ble cid 0,
              ⟨false, 2, 0, 0, 2, 0x642977⟩,
              ⟨false, 0, 0, 4, 2, 0xf8a728⟩),
            sel(Nat.ble cid 2,
              ⟨false, 0, 0, 2, 4, 0xf8a625⟩,
              ⟨false, 0, 2, 5, 0, 0xb30e53⟩)),
          sel(Nat.ble cid 5,
            sel(Nat.ble cid 4,
              ⟨false, 3, 0, 5, 2, 0x370e9c⟩,
              ⟨false, 3, 0, 3, 6, 0x7b9505⟩),
            sel(Nat.ble cid 6,
              ⟨false, 2, 0, 0, 4, 0xa9cdc8⟩,
              ⟨false, 0, 0, 4, 6, 0x8e8dca⟩))),
        sel(Nat.ble cid 11,
          sel(Nat.ble cid 9,
            sel(Nat.ble cid 8,
              ⟨false, 5, 0, 4, 2, 0xe9ca31⟩,
              ⟨false, 4, 0, 0, 6, 0xe9cb88⟩),
            sel(Nat.ble cid 10,
              ⟨false, 5, 0, 4, 6, 0x83729d⟩,
              ⟨false, 2, 0, 4, 4, 0x5b9728⟩)),
          sel(Nat.ble cid 13,
            sel(Nat.ble cid 12,
              ⟨false, 4, 0, 5, 2, 0x32e1d3⟩,
              ⟨false, 1, 0, 0, 6, 0xf7109c⟩),
            ⟨false, 2, 0, 1, 2, 0x883bb9⟩))),
      sel(Nat.ble cid 21,
        sel(Nat.ble cid 18,
          sel(Nat.ble cid 16,
            sel(Nat.ble cid 15,
              ⟨false, 4, 0, 3, 6, 0x7772a0⟩,
              ⟨false, 5, 0, 1, 2, 0x9b941d⟩),
            sel(Nat.ble cid 17,
              ⟨false, 4, 0, 4, 6, 0x9b94e8⟩,
              ⟨false, 3, 0, 5, 4, 0x63952e⟩)),
          sel(Nat.ble cid 20,
            sel(Nat.ble cid 19,
              ⟨false, 5, 0, 0, 2, 0x777214⟩,
              ⟨false, 3, 0, 1, 2, 0x850777⟩),
            ⟨false, 3, 0, 0, 2, 0x7c852e⟩)),
        sel(Nat.ble cid 25,
          sel(Nat.ble cid 23,
            sel(Nat.ble cid 22,
              ⟨false, 2, 0, 4, 2, 0xf4629c⟩,
              ⟨false, 5, 0, 0, 4, 0xbc84e6⟩),
            sel(Nat.ble cid 24,
              ⟨false, 0, 0, 0, 2, 0x6a5dc8⟩,
              ⟨false, 4, 0, 4, 2, 0xee518a⟩)),
          sel(Nat.ble cid 27,
            sel(Nat.ble cid 26,
              ⟨false, 5, 0, 1, 4, 0xc5072f⟩,
              ⟨false, 3, 0, 0, 6, 0xee5c42⟩),
            ⟨false, 4, 0, 5, 4, 0x7872a5⟩)))),
    sel(Nat.ble cid 42,
      sel(Nat.ble cid 35,
        sel(Nat.ble cid 32,
          sel(Nat.ble cid 30,
            sel(Nat.ble cid 29,
              ⟨false, 4, 0, 2, 4, 0xec4b8a⟩,
              ⟨false, 1, 0, 4, 4, 0x5cb946⟩),
            sel(Nat.ble cid 31,
              ⟨false, 4, 0, 3, 4, 0x305dd3⟩,
              ⟨false, 0, 0, 3, 2, 0xd794e0⟩)),
          sel(Nat.ble cid 34,
            sel(Nat.ble cid 33,
              ⟨false, 4, 0, 1, 4, 0xc83979⟩,
              ⟨false, 0, 0, 5, 4, 0x6a5c39⟩),
            ⟨false, 3, 0, 4, 6, 0x9ca746⟩)),
        sel(Nat.ble cid 39,
          sel(Nat.ble cid 37,
            sel(Nat.ble cid 36,
              ⟨false, 3, 0, 2, 4, 0xe25c53⟩,
              ⟨false, 5, 0, 3, 6, 0x62ee54⟩),
            sel(Nat.ble cid 38,
              ⟨false, 0, 0, 5, 2, 0x3d3970⟩,
              ⟨false, 0, 0, 2, 2, 0xb37298⟩)),
          sel(Nat.ble cid 41,
            sel(Nat.ble cid 40,
              ⟨false, 1, 0, 3, 4, 0x3ba705⟩,
              ⟨false, 0, 0, 0, 4, 0xb37213⟩),
            ⟨false, 4, 0, 0, 2, 0x7b90a5⟩))),
      sel(Nat.ble cid 49,
        sel(Nat.ble cid 46,
          sel(Nat.ble cid 44,
            sel(Nat.ble cid 43,
              ⟨false, 0, 2, 4, 0, 0x8e8dca⟩,
              ⟨false, 1, 0, 1, 6, 0x3ba0e5⟩),
            sel(Nat.ble cid 45,
              ⟨false, 2, 0, 4, 6, 0x853a37⟩,
              ⟨false, 2, 0, 3, 4, 0x3774e0⟩)),
          sel(Nat.ble cid 48,
            sel(Nat.ble cid 47,
              ⟨false, 1, 0, 4, 6, 0x89d1b9⟩,
              ⟨false, 2, 0, 1, 6, 0x37741c⟩),
            ⟨false, 2, 0, 5, 2, 0x3874e5⟩)),
        sel(Nat.ble cid 53,
          sel(Nat.ble cid 51,
            sel(Nat.ble cid 50,
              ⟨false, 1, 0, 3, 6, 0x654177⟩,
              ⟨false, 3, 0, 2, 2, 0xa989b9⟩),
            sel(Nat.ble cid 52,
              ⟨false, 5, 0, 4, 4, 0x528dcb⟩,
              ⟨false, 5, 0, 2, 6, 0x425dcb⟩)),
          sel(Nat.ble cid 55,
            sel(Nat.ble cid 54,
              ⟨false, 5, 0, 2, 4, 0xe98971⟩,
              ⟨false, 0, 0, 1, 6, 0x3d072e⟩),
            ⟨false, 5, 0, 5, 4, 0x770e54⟩))))),
  sel(Nat.ble cid 85,
    sel(Nat.ble cid 71,
      sel(Nat.ble cid 64,
        sel(Nat.ble cid 60,
          sel(Nat.ble cid 58,
            sel(Nat.ble cid 57,
              ⟨false, 1, 0, 5, 4, 0x654b87⟩,
              ⟨false, 3, 0, 4, 4, 0x4372e5⟩),
            sel(Nat.ble cid 59,
              ⟨false, 4, 0, 1, 2, 0x9ca0ee⟩,
              ⟨false, 0, 0, 3, 6, 0x6a0bb9⟩)),
          sel(Nat.ble cid 62,
            sel(Nat.ble cid 61,
              ⟨false, 0, 0, 4, 4, 0x45ca37⟩,
              ⟨false, 5, 0, 0, 6, 0xe13971⟩),
            sel(Nat.ble cid 63,
              ⟨false, 4, 0, 2, 2, 0xa53137⟩,
              ⟨true, 2, 0, 0, 2, 0x853bb8⟩))),
        sel(Nat.ble cid 68,
          sel(Nat.ble cid 66,
            sel(Nat.ble cid 65,
              ⟨false, 2, 0, 2, 6, 0x5b9625⟩,
              ⟨true, 3, 0, 0, 4, 0xc9cbc1⟩),
            sel(Nat.ble cid 67,
              ⟨false, 1, 0, 2, 6, 0x5cb12e⟩,
              ⟨true, 2, 0, 0, 4, 0xce5e0a⟩)),
          sel(Nat.ble cid 70,
            sel(Nat.ble cid 69,
              ⟨false, 2, 0, 0, 6, 0xf2e213⟩,
              ⟨false, 2, 0, 2, 4, 0xf2e298⟩),
            ⟨false, 0, 0, 0, 6, 0xf884e5⟩))),
      sel(Nat.ble cid 78,
        sel(Nat.ble cid 75,
          sel(Nat.ble cid 73,
            sel(Nat.ble cid 72,
              ⟨false, 0, 0, 3, 4, 0x3d382e⟩,
              ⟨false, 2, 0, 5, 4, 0x7ca970⟩),
            sel(Nat.ble cid 74,
              ⟨false, 2, 0, 3, 6, 0x7ca82e⟩,
              ⟨false, 5, 0, 3, 4, 0x2e0bba⟩)),
          sel(Nat.ble cid 77,
            sel(Nat.ble cid 76,
              ⟨false, 0, 0, 2, 6, 0x458977⟩,
              ⟨false, 0, 0, 1, 4, 0xd7941c⟩),
            ⟨false, 3, 0, 1, 4, 0xc1cbca⟩)),
        sel(Nat.ble cid 82,
          sel(Nat.ble cid 80,
            sel(Nat.ble cid 79,
              ⟨false, 3, 0, 3, 4, 0x22ee9c⟩,
              ⟨false, 3, 0, 4, 2, 0xf28c53⟩),
            sel(Nat.ble cid 81,
              ⟨false, 3, 0, 1, 6, 0x32ee83⟩,
              ⟨false, 5, 0, 2, 2, 0xbca626⟩)),
          sel(Nat.ble cid 84,
            sel(Nat.ble cid 83,
              ⟨true, 5, 0, 0, 0, 0x52ee0b⟩,
              ⟨false, 1, 0, 1, 4, 0xd2f283⟩),
            ⟨false, 5, 0, 5, 2, 0x2e5c3a⟩)))),
    sel(Nat.ble cid 99,
      sel(Nat.ble cid 92,
        sel(Nat.ble cid 89,
          sel(Nat.ble cid 87,
            sel(Nat.ble cid 86,
              ⟨false, 0, 0, 1, 2, 0x8eee50⟩,
              ⟨false, 1, 0, 0, 4, 0xae6e42⟩),
            sel(Nat.ble cid 88,
              ⟨false, 5, 0, 3, 2, 0xc5382f⟩,
              ⟨false, 4, 0, 3, 2, 0xc9c179⟩)),
          sel(Nat.ble cid 91,
            sel(Nat.ble cid 90,
              ⟨true, 0, 0, 0, 0, 0x45cbb8⟩,
              ⟨false, 1, 0, 2, 4, 0xf714c4⟩),
            ⟨false, 3, 0, 2, 6, 0x5772c4⟩)),
        sel(Nat.ble cid 96,
          sel(Nat.ble cid 94,
            sel(Nat.ble cid 93,
              ⟨true, 4, 0, 0, 4, 0xc53978⟩,
              ⟨false, 1, 2, 5, 0, 0xae61ca⟩),
            sel(Nat.ble cid 95,
              ⟨true, 5, 0, 0, 2, 0x9b829d⟩,
              ⟨true, 3, 0, 0, 0, 0x5b82e5⟩)),
          sel(Nat.ble cid 98,
            sel(Nat.ble cid 97,
              ⟨false, 2, 0, 1, 4, 0xce5e50⟩,
              ⟨false, 4, 0, 2, 6, 0x52ee58⟩),
            ⟨false, 1, 0, 3, 2, 0xc2f29c⟩))),
      sel(Nat.ble cid 106,
        sel(Nat.ble cid 103,
          sel(Nat.ble cid 101,
            sel(Nat.ble cid 100,
              ⟨false, 3, 0, 3, 2, 0xce0bca⟩,
              ⟨false, 3, 0, 0, 4, 0xa139b9⟩),
            sel(Nat.ble cid 102,
              ⟨true, 0, 0, 0, 4, 0xd7829c⟩,
              ⟨true, 3, 0, 0, 2, 0x80a777⟩)),
          sel(Nat.ble cid 105,
            sel(Nat.ble cid 104,
              ⟨false, 4, 0, 1, 6, 0x2e5dd0⟩,
              ⟨false, 5, 0, 1, 6, 0x21cbba⟩),
            ⟨true, 5, 0, 0, 4, 0xc0a72f⟩)),
        sel(Nat.ble cid 110,
          sel(Nat.ble cid 108,
            sel(Nat.ble cid 107,
              ⟨true, 4, 0, 0, 2, 0x9c14ee⟩,
              ⟨true, 1, 0, 0, 4, 0xd2f053⟩),
            sel(Nat.ble cid 109,
              ⟨false, 2, 0, 3, 2, 0xd05e53⟩,
              ⟨true, 4, 0, 0, 0, 0x57705c⟩)),
          sel(Nat.ble cid 112,
            sel(Nat.ble cid 111,
              ⟨true, 0, 0, 0, 2, 0x8eee0a⟩,
              ⟨true, 1, 0, 0, 2, 0x89ddc1⟩),
            ⟨false, 2, 0, 2, 2, 0xac4dca⟩))))))

/-- `M_5` transition on `24`-bit packed tail: `d5 d6 d0 d7 d1 d2 d3 d4`. -/
def stepM5 (y : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 3) 0x3f) 18)
    (Nat.lor (Nat.shiftLeft (Nat.shiftRight y 21) 15)
      (Nat.lor (Nat.shiftLeft (Nat.land y 0x7) 12)
        (Nat.land (Nat.shiftRight y 9) 0xfff)))

/-- `M_4` transition on `24`-bit packed tail: `d4 d5 d0 d6 d7 d1 d2 d3`. -/
def stepM4 (y : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 6) 0x3f) 18)
    (Nat.lor (Nat.shiftLeft (Nat.shiftRight y 21) 15)
      (Nat.lor (Nat.shiftLeft (Nat.land y 0x3f) 9)
        (Nat.land (Nat.shiftRight y 12) 0x1ff)))

/-- `M_3` transition on `24`-bit packed tail: `d3 d4 d0 d5 d6 d7 d1 d2`. -/
def stepM3 (y : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 9) 0x3f) 18)
    (Nat.lor (Nat.shiftLeft (Nat.shiftRight y 21) 15)
      (Nat.lor (Nat.shiftLeft (Nat.land y 0x1ff) 6)
        (Nat.land (Nat.shiftRight y 15) 0x3f)))

/-- Push a `26`-bit `(tag <<< 24) ||| y` entry onto `hist`. -/
def pushHist (tag y hist : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft hist 26) (Nat.lor (Nat.shiftLeft tag 24) y)

/-- Read the `26`-bit entry at slot `k` (`0` = most recent). -/
def getEntry (hist k : Nat) : Nat :=
  Nat.land (Nat.shiftRight hist (Nat.mul 26 k)) 0x3ffffff

/-- Apply a `24`-bit permutation code (8 × 3-bit source indices, MSB-first) to a `24`-bit word. -/
def applyPerm24 (p y : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 21) 7)))) 7) 21)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 18) 7)))) 7) 18)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 15) 7)))) 7) 15)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 12) 7)))) 7) 12)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 9) 7)))) 7) 9)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 6) 7)))) 7) 6)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 3) 7)))) 7) 3)
           (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land p 7)))) 7)))))))

/-- Fast unrolled `Bool.rec` BST checking a collision witness `(cid, rz, tag, yh, yc)`. -/
noncomputable def checkCidFast (cid rz tag yh yc : Nat) : Bool :=
  sel(Nat.ble cid 56,
  sel(Nat.ble cid 28,
    sel(Nat.ble cid 14,
      sel(Nat.ble cid 7,
        sel(Nat.ble cid 3,
          sel(Nat.ble cid 1,
            sel(Nat.ble cid 0,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false)),
            sel(Nat.ble cid 2,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false),
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false))),
          sel(Nat.ble cid 5,
            sel(Nat.ble cid 4,
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false)),
            sel(Nat.ble cid 6,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false),
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false)))),
        sel(Nat.ble cid 11,
          sel(Nat.ble cid 9,
            sel(Nat.ble cid 8,
              sel(Nat.ble 5 rz, sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false), false),
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false), false)),
            sel(Nat.ble cid 10,
              sel(Nat.ble 5 rz, sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false), false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false))),
          sel(Nat.ble cid 13,
            sel(Nat.ble cid 12,
              sel(Nat.ble 4 rz, sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false), false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false)))),
      sel(Nat.ble cid 21,
        sel(Nat.ble cid 18,
          sel(Nat.ble cid 16,
            sel(Nat.ble cid 15,
              sel(Nat.ble 4 rz, sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false), false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false), false)),
            sel(Nat.ble cid 17,
              sel(Nat.ble 4 rz, sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false), false),
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false))),
          sel(Nat.ble cid 20,
            sel(Nat.ble cid 19,
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false), false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false))),
        sel(Nat.ble cid 25,
          sel(Nat.ble cid 23,
            sel(Nat.ble cid 22,
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false), false)),
            sel(Nat.ble cid 24,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false),
              sel(Nat.ble 4 rz, sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false), false))),
          sel(Nat.ble cid 27,
            sel(Nat.ble cid 26,
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land yh 7)))))))) yc, false), false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false)),
            sel(Nat.ble 4 rz, sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false), false))))),
    sel(Nat.ble cid 42,
      sel(Nat.ble cid 35,
        sel(Nat.ble cid 32,
          sel(Nat.ble cid 30,
            sel(Nat.ble cid 29,
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false), false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false)),
            sel(Nat.ble cid 31,
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false), false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false))),
          sel(Nat.ble cid 34,
            sel(Nat.ble cid 33,
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false), false),
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false)),
            sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false))),
        sel(Nat.ble cid 39,
          sel(Nat.ble cid 37,
            sel(Nat.ble cid 36,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false),
              sel(Nat.ble 5 rz, sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false), false)),
            sel(Nat.ble cid 38,
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false))),
          sel(Nat.ble cid 41,
            sel(Nat.ble cid 40,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false)),
            sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false), false)))),
      sel(Nat.ble cid 49,
        sel(Nat.ble cid 46,
          sel(Nat.ble cid 44,
            sel(Nat.ble cid 43,
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false)),
            sel(Nat.ble cid 45,
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false))),
          sel(Nat.ble cid 48,
            sel(Nat.ble cid 47,
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false)),
            sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false))),
        sel(Nat.ble cid 53,
          sel(Nat.ble cid 51,
            sel(Nat.ble cid 50,
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false)),
            sel(Nat.ble cid 52,
              sel(Nat.ble 5 rz, sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false), false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false), false))),
          sel(Nat.ble cid 55,
            sel(Nat.ble cid 54,
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false), false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false)),
            sel(Nat.ble 5 rz, sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false), false)))))),
  sel(Nat.ble cid 85,
    sel(Nat.ble cid 71,
      sel(Nat.ble cid 64,
        sel(Nat.ble cid 60,
          sel(Nat.ble cid 58,
            sel(Nat.ble cid 57,
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land yh 7)))))))) yc, false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false)),
            sel(Nat.ble cid 59,
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false), false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false))),
          sel(Nat.ble cid 62,
            sel(Nat.ble cid 61,
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false), false)),
            sel(Nat.ble cid 63,
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false), false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false)))),
        sel(Nat.ble cid 68,
          sel(Nat.ble cid 66,
            sel(Nat.ble cid 65,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false)),
            sel(Nat.ble cid 67,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false))),
          sel(Nat.ble cid 70,
            sel(Nat.ble cid 69,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false)))),
      sel(Nat.ble cid 78,
        sel(Nat.ble cid 75,
          sel(Nat.ble cid 73,
            sel(Nat.ble cid 72,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false),
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false)),
            sel(Nat.ble cid 74,
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false), false))),
          sel(Nat.ble cid 77,
            sel(Nat.ble cid 76,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false))),
        sel(Nat.ble cid 82,
          sel(Nat.ble cid 80,
            sel(Nat.ble cid 79,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false),
              sel(Nat.ble 2 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false)),
            sel(Nat.ble cid 81,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false), false))),
          sel(Nat.ble cid 84,
            sel(Nat.ble cid 83,
              sel(Nat.ble 5 rz, sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false), false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false)),
            sel(Nat.ble 5 rz, sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false), false))))),
    sel(Nat.ble cid 99,
      sel(Nat.ble cid 92,
        sel(Nat.ble cid 89,
          sel(Nat.ble cid 87,
            sel(Nat.ble cid 86,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false)),
            sel(Nat.ble cid 88,
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land yh 7)))))))) yc, false), false),
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false), false))),
          sel(Nat.ble cid 91,
            sel(Nat.ble cid 90,
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false))),
        sel(Nat.ble cid 96,
          sel(Nat.ble cid 94,
            sel(Nat.ble cid 93,
              sel(Nat.ble 4 rz, sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false), false),
              sel(Nat.ble 3 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false)),
            sel(Nat.ble cid 95,
              sel(Nat.ble 5 rz, sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false), false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 3) (Nat.land (Nat.shiftRight yh 6) 7)))))))) yc, false))),
          sel(Nat.ble cid 98,
            sel(Nat.ble cid 97,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false),
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false), false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false)))),
      sel(Nat.ble cid 106,
        sel(Nat.ble cid 103,
          sel(Nat.ble cid 101,
            sel(Nat.ble cid 100,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false),
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false)),
            sel(Nat.ble cid 102,
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 3) (Nat.land yh 7)))))))) yc, false))),
          sel(Nat.ble cid 105,
            sel(Nat.ble cid 104,
              sel(Nat.ble 4 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 21) 7)))))))) yc, false), false),
              sel(Nat.ble 5 rz, sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false), false)),
            sel(Nat.ble 5 rz, sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land yh 7)))))))) yc, false), false))),
        sel(Nat.ble cid 110,
          sel(Nat.ble cid 108,
            sel(Nat.ble cid 107,
              sel(Nat.ble 4 rz, sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 3) (Nat.land (Nat.shiftRight yh 3) 7)))))))) yc, false), false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false)),
            sel(Nat.ble cid 109,
              sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 3) (Nat.land (Nat.shiftRight yh 12) 7)))))))) yc, false),
              sel(Nat.ble 4 rz, sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 3) (Nat.land (Nat.shiftRight yh 9) 7)))))))) yc, false), false))),
          sel(Nat.ble cid 112,
            sel(Nat.ble cid 111,
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false),
              sel(Nat.beq tag 0, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 15) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 3) (Nat.land (Nat.shiftRight yh 18) 7)))))))) yc, false)),
            sel(Nat.ble 1 tag, Nat.beq (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 6) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 12) 7) 18) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 21) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 9) 7) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 3) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land yh 7) 6) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight yh 18) 7) 3) (Nat.land (Nat.shiftRight yh 15) 7)))))))) yc, false)))))))

/-- Spec-level collision check against `cidMeta`. -/
noncomputable def checkCidSpec (cid rz tag yh yc : Nat) : Bool :=
  let m := cidMeta cid
  let tagOk := bif m.isRoot then Nat.beq tag 0
    else Nat.ble (if m.hb < 6 then m.hp else m.hp + 1) (tag + 2)
  let curOk := Nat.ble m.cp rz
  tagOk && curOk && Nat.beq (applyPerm24 m.perm yh) yc

/-- Check a single collision witness `(dist, cid)` for macro-step `rz` from `y` against `hist`. -/
noncomputable def checkColl (rz dist cid y hist : Nat) : Bool :=
  sel(Nat.beq dist 0, false,
    let ent := getEntry hist dist
    checkCidFast cid rz (Nat.shiftRight ent 24) (Nat.land ent 0xffffff) y)

/-- State of the macro walk: `(t, y, hist)`. -/
structure MSt where
  t : Nat
  y : Nat
  hist : Nat

/-- Step state by macro choice `code ∈ {1, 2, 3}` (`M_3, M_4, M_5`). -/
noncomputable def stepState (st : MSt) (code : Nat) : MSt :=
  sel(Nat.beq code 1,
    ⟨Nat.sub st.t 17, stepM3 st.y, pushHist 1 st.y st.hist⟩,
    sel(Nat.beq code 2,
      ⟨Nat.sub st.t 8, stepM4 st.y, pushHist 2 st.y st.hist⟩,
      ⟨Nat.succ st.t, stepM5 st.y, pushHist 3 st.y st.hist⟩))

/-- Initial state after the root `d = 2` piece. -/
def initSt : MSt := ⟨0, yRoot24, pushHist 0 yRoot24 0⟩

/-- Walk `len` steps along a `2`-bit-per-step MSB-first path from `st` (`code` of last step in bits `0..1`). -/
noncomputable def walkPathFrom (len : Nat) : Nat → MSt → MSt :=
  @Nat.rec (fun _ => Nat → MSt → MSt)
    (fun _ st => st)
    (fun _ ih p st => stepState (ih (Nat.shiftRight p 2) st) (Nat.land p 3))
    len

theorem walkPathFrom_zero (p : Nat) (st : MSt) : walkPathFrom 0 p st = st := rfl

theorem walkPathFrom_succ (len p : Nat) (st : MSt) :
    walkPathFrom (len + 1) p st = stepState (walkPathFrom len (Nat.shiftRight p 2) st) (Nat.land p 3) := rfl

private theorem shiftRight_lor_shiftLeft (p c : Nat) (hc : c < 4) :
    Nat.shiftRight (Nat.lor (Nat.shiftLeft p 2) c) 2 = p := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (((p <<< 2) ||| c) >>> 2).testBit i = p.testBit i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hge : 2 ≤ 2 + i := by omega
  simp only [hge, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
  have hcbit : c.testBit (2 + i) = false := by
    apply Nat.testBit_lt_two_pow
    have h4 : 4 ≤ 2 ^ (2 + i) := by
      have : 2 ^ 2 ≤ 2 ^ (2 + i) := Nat.pow_le_pow_right (by omega) hge
      omega
    omega
  rw [hcbit, Bool.or_false]

private theorem land_lor_shiftLeft_3 (p c : Nat) (hc : c < 4) :
    Nat.land (Nat.lor (Nat.shiftLeft p 2) c) 3 = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (((p <<< 2) ||| c) &&& 3).testBit i = c.testBit i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases i with
  | zero => simp
  | succ j =>
    cases j with
    | zero => simp [show Nat.testBit 3 1 = true from rfl]
    | succ k =>
      have h3 : (3 : Nat).testBit (k + 2) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4 ≤ 2 ^ (k + 2) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ k + 2)
          omega
        omega
      have hc' : c.testBit (k + 2) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4 ≤ 2 ^ (k + 2) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ k + 2)
          omega
        omega
      rw [h3, hc', Bool.and_false]

theorem walkPathFrom_push (len path code : Nat) (hc : code < 4) (st : MSt) :
    walkPathFrom (len + 1) (Nat.lor (Nat.shiftLeft path 2) code) st =
      stepState (walkPathFrom len path st) code := by
  rw [walkPathFrom_succ, shiftRight_lor_shiftLeft path code hc, land_lor_shiftLeft_3 path code hc]

/-- Check that the previous `13` macro-steps are all `M_5` (`tag = 3`) and the `14`-th is `M_3/M_4/M_5` (`tag ≥ 1`). -/
noncomputable def tagsAllM5 (n : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool)
    (fun h => Nat.ble 1 (Nat.land (Nat.shiftRight h 24) 3))
    (fun _ ih h =>
      sel(Nat.beq (Nat.land (Nat.shiftRight h 24) 3) 3,
        ih (Nat.shiftRight h 26),
        false))
    n

noncomputable def run5Ge13 (hist : Nat) : Bool := tagsAllM5 13 hist

/-- Check a single edge (`0` = alive/recurse, `1` = coll `dist:8, cid:7`). Returns `0` on fail, `s' + 1` on ok. -/
noncomputable def checkEdge (go : Nat → Nat → Nat → Nat → Nat)
    (rz tNext yCur yNext hNext s : Nat) : Nat :=
  sel(Nat.beq (Nat.land s 1) 1,
    sel(checkColl rz (Nat.land (Nat.shiftRight s 1) 0xff) (Nat.land (Nat.shiftRight s 9) 0x7f) yCur hNext,
      Nat.succ (Nat.shiftRight s 16),
      0),
    go tNext yNext hNext (Nat.shiftRight s 1))

/-- Check the `M_5` edge, additionally enforcing `run5Ge13 hist` when `t = 25` and `M_5` does not collide. -/
noncomputable def checkEdgeM5 (go : Nat → Nat → Nat → Nat → Nat)
    (t yCur yNext hNext hist s : Nat) : Nat :=
  sel(Nat.beq (Nat.land s 1) 1,
    sel(checkColl 5 (Nat.land (Nat.shiftRight s 1) 0xff) (Nat.land (Nat.shiftRight s 9) 0x7f) yCur hNext,
      Nat.succ (Nat.shiftRight s 16),
      0),
    sel(Nat.beq t 25,
      sel(run5Ge13 hist, go (Nat.succ t) yNext hNext (Nat.shiftRight s 1), 0),
      go (Nat.succ t) yNext hNext (Nat.shiftRight s 1)))

/-- Verify an entire macro subtree against bit-stream `s`. Returns `0` on fail, `s' + 1` on ok. -/
noncomputable def checkNode (fuel : Nat) : Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun _ _ _ _ => 0)
    (fun _ ih t y hist s =>
      sel(Nat.ble 27 t, 0,
        let r1 := sel(Nat.ble 18 t,
          checkEdge ih 3 (Nat.sub t 17) y (stepM3 y) (pushHist 1 y hist) s,
          Nat.succ s)
        sel(Nat.beq r1 0, 0,
          let r2 := sel(Nat.ble 9 t,
            checkEdge ih 4 (Nat.sub t 8) y (stepM4 y) (pushHist 2 y hist) (Nat.pred r1),
            r1)
          sel(Nat.beq r2 0, 0,
            checkEdgeM5 ih t y (stepM5 y) (pushHist 3 y hist) hist (Nat.pred r2)))))
    fuel

/-- Check a subtree rooted at `path` (of length `len` from `initSt`). -/
noncomputable def checkAtPath (fuel len path s : Nat) : Bool :=
  let st := walkPathFrom len path initSt
  Nat.beq (checkNode (Nat.sub fuel len) st.t st.y st.hist s) 1

/-- Prop: no collision-free extension exists from `(t, y, hist)` staying in `t ≤ 26` within `fuel` steps
(and whenever `t = 25` and `M_5` survives, `run5Ge13 hist = true`, which kills `0^5 + d = 3` locally). -/
def Safe : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => False
  | fuel + 1, t, y, hist =>
      t ≤ 26 ∧
      (18 ≤ t →
        (∃ dist cid, checkColl 3 dist cid y (pushHist 1 y hist) = true) ∨
        Safe fuel (t - 17) (stepM3 y) (pushHist 1 y hist)) ∧
      (9 ≤ t →
        (∃ dist cid, checkColl 4 dist cid y (pushHist 2 y hist) = true) ∨
        Safe fuel (t - 8) (stepM4 y) (pushHist 2 y hist)) ∧
      ((∃ dist cid, checkColl 5 dist cid y (pushHist 3 y hist) = true) ∨
        ((t = 25 → run5Ge13 hist = true) ∧ Safe fuel (t + 1) (stepM5 y) (pushHist 3 y hist)))

/-- Prop: `Safe` holds at `walkPathFrom len path initSt`. -/
def SafeAt (fuel len path : Nat) : Prop :=
  let st := walkPathFrom len path initSt
  Safe (fuel - len) st.t st.y st.hist

/-- Helper for building `∀ p ∈ cuts, SafeAt fuel p.1 p.2` with zero Mathlib. -/
theorem safeAt_list_cons {fuel : Nat} {a : Nat × Nat} {l : List (Nat × Nat)}
    (ha : SafeAt fuel a.1 a.2) (hl : ∀ p ∈ l, SafeAt fuel p.1 p.2) :
    ∀ p ∈ a :: l, SafeAt fuel p.1 p.2 := by
  intro p hp
  cases hp with
  | head => exact ha
  | tail _ h => exact hl p h

theorem safeAt_list_nil {fuel : Nat} : ∀ p ∈ ([] : List (Nat × Nat)), SafeAt fuel p.1 p.2 :=
  fun _ h => nomatch h

theorem safeAt_list_append {fuel : Nat} {l1 l2 : List (Nat × Nat)}
    (h1 : ∀ p ∈ l1, SafeAt fuel p.1 p.2) (h2 : ∀ p ∈ l2, SafeAt fuel p.1 p.2) :
    ∀ p ∈ l1 ++ l2, SafeAt fuel p.1 p.2 := by
  intro p hp
  induction l1 with
  | nil => exact h2 p hp
  | cons x t ih =>
    cases hp with
    | head => exact h1 _ (List.Mem.head t)
    | tail _ h => exact ih (fun q hq => h1 q (List.Mem.tail _ hq)) h

private theorem checkEdge_sound (go : Nat → Nat → Nat → Nat → Nat)
    (P : Nat → Nat → Nat → Prop)
    (hgo : ∀ t y h s, go t y h s ≠ 0 → P t y h)
    (rz tNext yCur yNext hNext s : Nat)
    (h : checkEdge go rz tNext yCur yNext hNext s ≠ 0) :
    (∃ dist cid, checkColl rz dist cid yCur hNext = true) ∨ P tNext yNext hNext := by
  unfold checkEdge at h
  rw [cond_rec] at h
  cases hb : Nat.beq (Nat.land s 1) 1 with
  | true =>
    rw [hb] at h
    dsimp only [Bool.cond_true] at h
    rw [cond_rec] at h
    cases hc : checkColl rz (Nat.land (Nat.shiftRight s 1) 0xff)
        (Nat.land (Nat.shiftRight s 9) 0x7f) yCur hNext with
    | true => exact Or.inl ⟨_, _, hc⟩
    | false =>
      rw [hc] at h
      exact absurd rfl h
  | false =>
    rw [hb] at h
    exact Or.inr (hgo _ _ _ _ h)

private theorem checkEdgeM5_sound (go : Nat → Nat → Nat → Nat → Nat)
    (P : Nat → Nat → Nat → Prop)
    (hgo : ∀ t y h s, go t y h s ≠ 0 → P t y h)
    (t yCur yNext hNext hist s : Nat)
    (h : checkEdgeM5 go t yCur yNext hNext hist s ≠ 0) :
    (∃ dist cid, checkColl 5 dist cid yCur hNext = true) ∨
      ((t = 25 → run5Ge13 hist = true) ∧ P (t + 1) yNext hNext) := by
  unfold checkEdgeM5 at h
  rw [cond_rec] at h
  cases hb : Nat.beq (Nat.land s 1) 1 with
  | true =>
    rw [hb] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
    cases hc : checkColl 5 (Nat.land (Nat.shiftRight s 1) 0xff)
        (Nat.land (Nat.shiftRight s 9) 0x7f) yCur hNext with
    | true => exact Or.inl ⟨_, _, hc⟩
    | false => rw [hc] at h; exact absurd rfl h
  | false =>
    rw [hb] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases ht25 : Nat.beq t 25 with
    | false =>
      rw [ht25] at h
      exact Or.inr ⟨(fun he => by rw [he] at ht25; cases ht25), hgo _ _ _ _ h⟩
    | true =>
      rw [ht25] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
      cases hr : run5Ge13 hist with
      | false => rw [hr] at h; exact absurd rfl h
      | true => rw [hr] at h; exact Or.inr ⟨fun _ => rfl, hgo _ _ _ _ h⟩

/-- Soundness of `checkNode`: any non-zero return implies `Safe fuel t y hist`. -/
theorem checkNode_sound : ∀ (fuel t y hist s : Nat),
    checkNode fuel t y hist s ≠ 0 → Safe fuel t y hist
  | 0, _, _, _, _, h => absurd rfl h
  | fuel + 1, t, y, hist, s, h => by
    change sel(Nat.ble 27 t, 0, _) ≠ 0 at h
    rw [cond_rec] at h
    cases hle : Nat.ble 27 t with
    | true =>
      rw [hle] at h
      exact absurd rfl h
    | false =>
      rw [hle] at h
      dsimp only [Bool.cond_false] at h
      have ht : t ≤ 26 := by
        cases Nat.lt_or_ge t 27 with
        | inl hlt => omega
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at hle; cases hle
      let r1 := sel(Nat.ble 18 t,
        checkEdge (checkNode fuel) 3 (Nat.sub t 17) y (stepM3 y) (pushHist 1 y hist) s,
        Nat.succ s)
      have h1 : sel(Nat.beq r1 0, 0,
        let r2 := sel(Nat.ble 9 t,
          checkEdge (checkNode fuel) 4 (Nat.sub t 8) y (stepM4 y) (pushHist 2 y hist) (Nat.pred r1),
          r1)
        sel(Nat.beq r2 0, 0,
          checkEdgeM5 (checkNode fuel) t y (stepM5 y) (pushHist 3 y hist) hist (Nat.pred r2))) ≠ 0 := h
      rw [cond_rec] at h1
      cases hr1z : Nat.beq r1 0 with
      | true =>
        rw [hr1z] at h1
        exact absurd rfl h1
      | false =>
        rw [hr1z] at h1
        dsimp only [Bool.cond_false] at h1
        have hr1_ne : r1 ≠ 0 := fun e => by rw [e] at hr1z; cases hr1z
        let r2 := sel(Nat.ble 9 t,
          checkEdge (checkNode fuel) 4 (Nat.sub t 8) y (stepM4 y) (pushHist 2 y hist) (Nat.pred r1),
          r1)
        have h2 : sel(Nat.beq r2 0, 0,
          checkEdgeM5 (checkNode fuel) t y (stepM5 y) (pushHist 3 y hist) hist (Nat.pred r2)) ≠ 0 := h1
        rw [cond_rec] at h2
        cases hr2z : Nat.beq r2 0 with
        | true =>
          rw [hr2z] at h2
          exact absurd rfl h2
        | false =>
          rw [hr2z] at h2
          dsimp only [Bool.cond_false] at h2
          have hr2_ne : r2 ≠ 0 := fun e => by rw [e] at hr2z; cases hr2z
          have hM3 : 18 ≤ t →
              (∃ dist cid, checkColl 3 dist cid y (pushHist 1 y hist) = true) ∨
              Safe fuel (t - 17) (stepM3 y) (pushHist 1 y hist) := by
            intro hge
            have hne : checkEdge (checkNode fuel) 3 (Nat.sub t 17) y (stepM3 y) (pushHist 1 y hist) s ≠ 0 := by
              have : r1 = checkEdge (checkNode fuel) 3 (Nat.sub t 17) y (stepM3 y) (pushHist 1 y hist) s := by
                show sel(Nat.ble 18 t, _, _) = _
                rw [cond_rec, Nat.ble_eq_true_of_le hge]; rfl
              rwa [← this]
            exact checkEdge_sound (checkNode fuel) (Safe fuel) (checkNode_sound fuel) _ _ _ _ _ _ hne
          have hM4 : 9 ≤ t →
              (∃ dist cid, checkColl 4 dist cid y (pushHist 2 y hist) = true) ∨
              Safe fuel (t - 8) (stepM4 y) (pushHist 2 y hist) := by
            intro hge
            have hne : checkEdge (checkNode fuel) 4 (Nat.sub t 8) y (stepM4 y) (pushHist 2 y hist) (Nat.pred r1) ≠ 0 := by
              have : r2 = checkEdge (checkNode fuel) 4 (Nat.sub t 8) y (stepM4 y) (pushHist 2 y hist) (Nat.pred r1) := by
                show sel(Nat.ble 9 t, _, _) = _
                rw [cond_rec, Nat.ble_eq_true_of_le hge]; rfl
              rwa [← this]
            exact checkEdge_sound (checkNode fuel) (Safe fuel) (checkNode_sound fuel) _ _ _ _ _ _ hne
          have hM5 : (∃ dist cid, checkColl 5 dist cid y (pushHist 3 y hist) = true) ∨
              ((t = 25 → run5Ge13 hist = true) ∧ Safe fuel (t + 1) (stepM5 y) (pushHist 3 y hist)) :=
            checkEdgeM5_sound (checkNode fuel) (Safe fuel) (checkNode_sound fuel) _ _ _ _ _ _ h2
          exact ⟨ht, hM3, hM4, hM5⟩

/-- Soundness of `checkAtPath`. -/
theorem checkAtPath_sound (fuel len path s : Nat) (h : checkAtPath fuel len path s = true) :
    SafeAt fuel len path := by
  unfold checkAtPath at h
  have hne : checkNode (Nat.sub fuel len) (walkPathFrom len path initSt).t
      (walkPathFrom len path initSt).y (walkPathFrom len path initSt).hist s ≠ 0 := by
    have he := Nat.eq_of_beq_eq_true h
    rw [he]; exact Nat.one_ne_zero
  exact checkNode_sound _ _ _ _ _ hne

/-- Skeleton edge checker: `0` = interior recurse, `1` = cut leaf, `2` = collision. -/
noncomputable def checkSkelEdge
    (go : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)))
    (rz tNext yCur yNext hNext depth path code s : Nat) (cuts : List (Nat × Nat)) :
    Option (Nat × List (Nat × Nat)) :=
  let op := Nat.land s 3
  sel(Nat.beq op 0,
    go tNext yNext hNext (Nat.succ depth) (Nat.lor (Nat.shiftLeft path 2) code)
      (Nat.shiftRight s 2) cuts,
    sel(Nat.beq op 1,
      match cuts with
      | [] => none
      | (clen, cpath) :: rest =>
        sel(Nat.beq clen (Nat.succ depth),
          sel(Nat.beq cpath (Nat.lor (Nat.shiftLeft path 2) code),
            some (Nat.shiftRight s 2, rest),
            none),
          none),
      sel(Nat.beq op 2,
        sel(checkColl rz (Nat.land (Nat.shiftRight s 2) 0xff) (Nat.land (Nat.shiftRight s 10) 0x7f) yCur hNext,
          some (Nat.shiftRight s 17, cuts),
          none),
        none)))

/-- Skeleton edge checker for `M_5`, also enforcing `run5Ge13 hist` when `t = 25` and `M_5` survives. -/
noncomputable def checkSkelEdgeM5
    (go : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)))
    (t yCur yNext hNext hist depth path s : Nat) (cuts : List (Nat × Nat)) :
    Option (Nat × List (Nat × Nat)) :=
  let op := Nat.land s 3
  sel(Nat.beq op 0,
    sel(Nat.beq t 25,
      sel(run5Ge13 hist,
        go (Nat.succ t) yNext hNext (Nat.succ depth) (Nat.lor (Nat.shiftLeft path 2) 3)
          (Nat.shiftRight s 2) cuts,
        none),
      go (Nat.succ t) yNext hNext (Nat.succ depth) (Nat.lor (Nat.shiftLeft path 2) 3)
        (Nat.shiftRight s 2) cuts),
    sel(Nat.beq op 1,
      match cuts with
      | [] => none
      | (clen, cpath) :: rest =>
        sel(Nat.beq clen (Nat.succ depth),
          sel(Nat.beq cpath (Nat.lor (Nat.shiftLeft path 2) 3),
            sel(Nat.beq t 25,
              sel(run5Ge13 hist, some (Nat.shiftRight s 2, rest), none),
              some (Nat.shiftRight s 2, rest)),
            none),
          none),
      sel(Nat.beq op 2,
        sel(checkColl 5 (Nat.land (Nat.shiftRight s 2) 0xff) (Nat.land (Nat.shiftRight s 10) 0x7f) yCur hNext,
          some (Nat.shiftRight s 17, cuts),
          none),
        none)))

/-- Skeleton verifier from `(t, y, hist, depth, path)`. -/
noncomputable def checkSkel (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)) :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)))
    (fun _ _ _ _ _ _ _ => none)
    (fun _ ih t y hist depth path s cuts =>
      sel(Nat.ble 27 t, none,
        let st1 := sel(Nat.ble 18 t,
          checkSkelEdge ih 3 (Nat.sub t 17) y (stepM3 y) (pushHist 1 y hist) depth path 1 s cuts,
          some (s, cuts))
        match st1 with
        | none => none
        | some (s1, c1) =>
          let st2 := sel(Nat.ble 9 t,
            checkSkelEdge ih 4 (Nat.sub t 8) y (stepM4 y) (pushHist 2 y hist) depth path 2 s1 c1,
            some (s1, c1))
          match st2 with
          | none => none
          | some (s2, c2) =>
            checkSkelEdgeM5 ih t y (stepM5 y) (pushHist 3 y hist) hist depth path s2 c2))
    fuel

private theorem checkSkelEdge_sound
    (go : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)))
    (totalFuel : Nat) (P : Nat → Nat → Nat → Prop)
    (rz tNext yCur yNext hNext depth path code s : Nat) (cuts : List (Nat × Nat))
    (res : Nat × List (Nat × Nat))
    (hNextEq : walkPathFrom (depth + 1) (Nat.lor (Nat.shiftLeft path 2) code) initSt = ⟨tNext, yNext, hNext⟩)
    (hgo : ∀ s' cuts' res',
      go tNext yNext hNext (depth + 1) (Nat.lor (Nat.shiftLeft path 2) code) s' cuts' = some res' →
      (∀ p ∈ cuts', SafeAt totalFuel p.1 p.2) →
      P tNext yNext hNext ∧ (∀ p ∈ res'.2, SafeAt totalFuel p.1 p.2))
    (hPSafe : Safe (totalFuel - (depth + 1)) tNext yNext hNext → P tNext yNext hNext)
    (h : checkSkelEdge go rz tNext yCur yNext hNext depth path code s cuts = some res)
    (hcuts : ∀ p ∈ cuts, SafeAt totalFuel p.1 p.2) :
    ((∃ dist cid, checkColl rz dist cid yCur hNext = true) ∨ P tNext yNext hNext) ∧
      (∀ p ∈ res.2, SafeAt totalFuel p.1 p.2) := by
  unfold checkSkelEdge at h
  rw [cond_rec] at h
  cases hop0 : Nat.beq (Nat.land s 3) 0 with
  | true =>
    rw [hop0] at h
    dsimp only [Bool.cond_true] at h
    obtain ⟨hp, hrest⟩ := hgo _ _ _ h hcuts
    exact ⟨Or.inr hp, hrest⟩
  | false =>
    rw [hop0] at h
    dsimp only [Bool.cond_false] at h
    rw [cond_rec] at h
    cases hop1 : Nat.beq (Nat.land s 3) 1 with
    | true =>
      rw [hop1] at h
      dsimp only [Bool.cond_true] at h
      cases cuts with
      | nil => cases h
      | cons hd tl =>
        cases hd with
        | mk clen cpath =>
          dsimp only at h
          rw [cond_rec] at h
          cases hcl : Nat.beq clen (Nat.succ depth) with
          | false => rw [hcl] at h; cases h
          | true =>
            rw [hcl] at h
            dsimp only [Bool.cond_true] at h
            rw [cond_rec] at h
            cases hcp : Nat.beq cpath (Nat.lor (Nat.shiftLeft path 2) code) with
            | false => rw [hcp] at h; cases h
            | true =>
              rw [hcp] at h
              dsimp only [Bool.cond_true] at h
              cases h
              have hcl' : clen = depth + 1 := Nat.eq_of_beq_eq_true hcl
              have hcp' : cpath = Nat.lor (Nat.shiftLeft path 2) code := Nat.eq_of_beq_eq_true hcp
              have hs_hd : SafeAt totalFuel clen cpath := hcuts (clen, cpath) (List.Mem.head tl)
              unfold SafeAt at hs_hd
              rw [hcl', hcp', hNextEq] at hs_hd
              exact ⟨Or.inr (hPSafe hs_hd), fun q hq => hcuts q (List.Mem.tail _ hq)⟩
    | false =>
      rw [hop1] at h
      dsimp only [Bool.cond_false] at h
      rw [cond_rec] at h
      cases hop2 : Nat.beq (Nat.land s 3) 2 with
      | false => rw [hop2] at h; cases h
      | true =>
        rw [hop2] at h
        dsimp only [Bool.cond_true] at h
        rw [cond_rec] at h
        cases hc : checkColl rz (Nat.land (Nat.shiftRight s 2) 0xff)
            (Nat.land (Nat.shiftRight s 10) 0x7f) yCur hNext with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h
          dsimp only [Bool.cond_true] at h
          cases h
          exact ⟨Or.inl ⟨_, _, hc⟩, hcuts⟩

private theorem checkSkelEdgeM5_sound
    (go : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)))
    (totalFuel : Nat) (P : Nat → Nat → Nat → Prop)
    (t yCur yNext hNext hist depth path s : Nat) (cuts : List (Nat × Nat))
    (res : Nat × List (Nat × Nat))
    (hNextEq : walkPathFrom (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 3) initSt = ⟨t + 1, yNext, hNext⟩)
    (hgo : ∀ s' cuts' res',
      go (t + 1) yNext hNext (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 3) s' cuts' = some res' →
      (∀ p ∈ cuts', SafeAt totalFuel p.1 p.2) →
      P (t + 1) yNext hNext ∧ (∀ p ∈ res'.2, SafeAt totalFuel p.1 p.2))
    (hPSafe : Safe (totalFuel - (depth + 1)) (t + 1) yNext hNext → P (t + 1) yNext hNext)
    (h : checkSkelEdgeM5 go t yCur yNext hNext hist depth path s cuts = some res)
    (hcuts : ∀ p ∈ cuts, SafeAt totalFuel p.1 p.2) :
    ((∃ dist cid, checkColl 5 dist cid yCur hNext = true) ∨
      ((t = 25 → run5Ge13 hist = true) ∧ P (t + 1) yNext hNext)) ∧
      (∀ p ∈ res.2, SafeAt totalFuel p.1 p.2) := by
  unfold checkSkelEdgeM5 at h
  rw [cond_rec] at h
  cases hop0 : Nat.beq (Nat.land s 3) 0 with
  | true =>
    rw [hop0] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
    cases ht25 : Nat.beq t 25 with
    | false =>
      rw [ht25] at h
      obtain ⟨hp, hrest⟩ := hgo _ _ _ h hcuts
      exact ⟨Or.inr ⟨(fun he => by rw [he] at ht25; cases ht25), hp⟩, hrest⟩
    | true =>
      rw [ht25] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
      cases hr : run5Ge13 hist with
      | false => rw [hr] at h; cases h
      | true =>
        rw [hr] at h
        obtain ⟨hp, hrest⟩ := hgo _ _ _ h hcuts
        exact ⟨Or.inr ⟨fun _ => rfl, hp⟩, hrest⟩
  | false =>
    rw [hop0] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases hop1 : Nat.beq (Nat.land s 3) 1 with
    | true =>
      rw [hop1] at h; dsimp only [Bool.cond_true] at h
      cases cuts with
      | nil => cases h
      | cons hd tl =>
        cases hd with
        | mk clen cpath =>
          dsimp only at h; rw [cond_rec] at h
          cases hcl : Nat.beq clen (Nat.succ depth) with
          | false => rw [hcl] at h; cases h
          | true =>
            rw [hcl] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
            cases hcp : Nat.beq cpath (Nat.lor (Nat.shiftLeft path 2) 3) with
            | false => rw [hcp] at h; cases h
            | true =>
              rw [hcp] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
              have hcl' : clen = depth + 1 := Nat.eq_of_beq_eq_true hcl
              have hcp' : cpath = Nat.lor (Nat.shiftLeft path 2) 3 := Nat.eq_of_beq_eq_true hcp
              have hs_hd : SafeAt totalFuel clen cpath := hcuts (clen, cpath) (List.Mem.head tl)
              unfold SafeAt at hs_hd
              rw [hcl', hcp', hNextEq] at hs_hd
              cases ht25 : Nat.beq t 25 with
              | false =>
                rw [ht25] at h; cases h
                exact ⟨Or.inr ⟨(fun he => by rw [he] at ht25; cases ht25), hPSafe hs_hd⟩,
                  fun q hq => hcuts q (List.Mem.tail _ hq)⟩
              | true =>
                rw [ht25] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
                cases hr : run5Ge13 hist with
                | false => rw [hr] at h; cases h
                | true =>
                  rw [hr] at h; cases h
                  exact ⟨Or.inr ⟨fun _ => rfl, hPSafe hs_hd⟩,
                    fun q hq => hcuts q (List.Mem.tail _ hq)⟩
    | false =>
      rw [hop1] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
      cases hop2 : Nat.beq (Nat.land s 3) 2 with
      | false => rw [hop2] at h; cases h
      | true =>
        rw [hop2] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
        cases hc : checkColl 5 (Nat.land (Nat.shiftRight s 2) 0xff)
            (Nat.land (Nat.shiftRight s 10) 0x7f) yCur hNext with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; dsimp only [Bool.cond_true] at h; cases h
          exact ⟨Or.inl ⟨_, _, hc⟩, hcuts⟩

/-- Soundness of `checkSkel`: verifies `Safe (remFuel) st.t st.y st.hist` from any path-aligned state. -/
theorem checkSkel_sound (totalFuel : Nat) : ∀ (remFuel depth path : Nat) (cuts : List (Nat × Nat))
    (res : Nat × List (Nat × Nat)) (s : Nat),
    remFuel = totalFuel - depth →
    checkSkel remFuel (walkPathFrom depth path initSt).t (walkPathFrom depth path initSt).y
      (walkPathFrom depth path initSt).hist depth path s cuts = some res →
    (∀ p ∈ cuts, SafeAt totalFuel p.1 p.2) →
    Safe remFuel (walkPathFrom depth path initSt).t (walkPathFrom depth path initSt).y
      (walkPathFrom depth path initSt).hist ∧ (∀ p ∈ res.2, SafeAt totalFuel p.1 p.2)
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | remFuel + 1, depth, path, cuts, res, s, hfeq, h, hcuts => by
    let st := walkPathFrom depth path initSt
    change sel(Nat.ble 27 st.t, none, _) = some res at h
    rw [cond_rec] at h
    cases hle : Nat.ble 27 st.t with
    | true => rw [hle] at h; cases h
    | false =>
      rw [hle] at h
      dsimp only [Bool.cond_false] at h
      have ht : st.t ≤ 26 := by
        cases Nat.lt_or_ge st.t 27 with
        | inl hlt => omega
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at hle; cases hle
      have hrf : remFuel = totalFuel - (depth + 1) := by omega
      have hM3Eq : walkPathFrom (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 1) initSt =
          ⟨st.t - 17, stepM3 st.y, pushHist 1 st.y st.hist⟩ := by
        rw [walkPathFrom_push depth path 1 (by omega) initSt]; rfl
      have hM4Eq : walkPathFrom (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 2) initSt =
          ⟨st.t - 8, stepM4 st.y, pushHist 2 st.y st.hist⟩ := by
        rw [walkPathFrom_push depth path 2 (by omega) initSt]; rfl
      have hM5Eq : walkPathFrom (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 3) initSt =
          ⟨st.t + 1, stepM5 st.y, pushHist 3 st.y st.hist⟩ := by
        rw [walkPathFrom_push depth path 3 (by omega) initSt]; rfl
      let st1 := sel(Nat.ble 18 st.t,
        checkSkelEdge (checkSkel remFuel) 3 (Nat.sub st.t 17) st.y (stepM3 st.y) (pushHist 1 st.y st.hist)
          depth path 1 s cuts,
        some (s, cuts))
      have h_match1 : (match st1 with
        | none => none
        | some (s1, c1) =>
          let st2 := sel(Nat.ble 9 st.t,
            checkSkelEdge (checkSkel remFuel) 4 (Nat.sub st.t 8) st.y (stepM4 st.y) (pushHist 2 st.y st.hist)
              depth path 2 s1 c1,
            some (s1, c1))
          match st2 with
          | none => none
          | some (s2, c2) =>
            checkSkelEdgeM5 (checkSkel remFuel) st.t st.y (stepM5 st.y) (pushHist 3 st.y st.hist)
              st.hist depth path s2 c2) = some res := h
      cases hst1 : st1 with
      | none => rw [hst1] at h_match1; cases h_match1
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        rw [hst1] at h_match1
        dsimp only at h_match1
        have hM3_and_c1 :
            (18 ≤ st.t → (∃ dist cid, checkColl 3 dist cid st.y (pushHist 1 st.y st.hist) = true) ∨
              Safe remFuel (st.t - 17) (stepM3 st.y) (pushHist 1 st.y st.hist)) ∧
            (∀ p ∈ c1, SafeAt totalFuel p.1 p.2) := by
          cases hge : Nat.ble 18 st.t with
          | false =>
            have hst1' : some (s, cuts) = some (s1, c1) := by
              rw [← hst1]; show _ = sel(Nat.ble 18 st.t, _, _)
              rw [cond_rec, hge]; rfl
            cases hst1'
            refine ⟨fun h18 => ?_, hcuts⟩
            rw [Nat.ble_eq_true_of_le h18] at hge; cases hge
          | true =>
            have hst1' : checkSkelEdge (checkSkel remFuel) 3 (Nat.sub st.t 17) st.y (stepM3 st.y)
                (pushHist 1 st.y st.hist) depth path 1 s cuts = some (s1, c1) := by
              rw [← hst1]; show _ = sel(Nat.ble 18 st.t, _, _)
              rw [cond_rec, hge]; rfl
            have hrec := checkSkelEdge_sound (checkSkel remFuel) totalFuel (Safe remFuel)
              3 (st.t - 17) st.y (stepM3 st.y) (pushHist 1 st.y st.hist) depth path 1 s cuts (s1, c1) hM3Eq
              (fun s' cuts' res' heq hc => by
                have := checkSkel_sound totalFuel remFuel (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 1) cuts' res' s' hrf
                rw [hM3Eq] at this
                exact this heq hc)
              (fun hs => hrf ▸ hs) hst1' hcuts
            exact ⟨fun _ => hrec.1, hrec.2⟩
        let st2 := sel(Nat.ble 9 st.t,
          checkSkelEdge (checkSkel remFuel) 4 (Nat.sub st.t 8) st.y (stepM4 st.y) (pushHist 2 st.y st.hist)
            depth path 2 s1 c1,
          some (s1, c1))
        have h_match2 : (match st2 with
          | none => none
          | some (s2, c2) =>
            checkSkelEdgeM5 (checkSkel remFuel) st.t st.y (stepM5 st.y) (pushHist 3 st.y st.hist)
              st.hist depth path s2 c2) = some res := h_match1
        cases hst2 : st2 with
        | none => rw [hst2] at h_match2; cases h_match2
        | some p2 =>
          obtain ⟨s2, c2⟩ := p2
          rw [hst2] at h_match2
          dsimp only at h_match2
          have hM4_and_c2 :
              (9 ≤ st.t → (∃ dist cid, checkColl 4 dist cid st.y (pushHist 2 st.y st.hist) = true) ∨
                Safe remFuel (st.t - 8) (stepM4 st.y) (pushHist 2 st.y st.hist)) ∧
              (∀ p ∈ c2, SafeAt totalFuel p.1 p.2) := by
            cases hge : Nat.ble 9 st.t with
            | false =>
              have hst2' : some (s1, c1) = some (s2, c2) := by
                rw [← hst2]; show _ = sel(Nat.ble 9 st.t, _, _)
                rw [cond_rec, hge]; rfl
              cases hst2'
              refine ⟨fun h9 => ?_, hM3_and_c1.2⟩
              rw [Nat.ble_eq_true_of_le h9] at hge; cases hge
            | true =>
              have hst2' : checkSkelEdge (checkSkel remFuel) 4 (Nat.sub st.t 8) st.y (stepM4 st.y)
                  (pushHist 2 st.y st.hist) depth path 2 s1 c1 = some (s2, c2) := by
                rw [← hst2]; show _ = sel(Nat.ble 9 st.t, _, _)
                rw [cond_rec, hge]; rfl
              have hrec := checkSkelEdge_sound (checkSkel remFuel) totalFuel (Safe remFuel)
                4 (st.t - 8) st.y (stepM4 st.y) (pushHist 2 st.y st.hist) depth path 2 s1 c1 (s2, c2) hM4Eq
                (fun s' cuts' res' heq hc => by
                  have := checkSkel_sound totalFuel remFuel (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 2) cuts' res' s' hrf
                  rw [hM4Eq] at this
                  exact this heq hc)
                (fun hs => hrf ▸ hs) hst2' hM3_and_c1.2
              exact ⟨fun _ => hrec.1, hrec.2⟩
          have hM5 := checkSkelEdgeM5_sound (checkSkel remFuel) totalFuel (Safe remFuel)
            st.t st.y (stepM5 st.y) (pushHist 3 st.y st.hist) st.hist depth path s2 c2 res hM5Eq
            (fun s' cuts' res' heq hc => by
              have := checkSkel_sound totalFuel remFuel (depth + 1) (Nat.lor (Nat.shiftLeft path 2) 3) cuts' res' s' hrf
              rw [hM5Eq] at this
              exact this heq hc)
            (fun hs => hrf ▸ hs) h_match2 hM4_and_c2.2
          exact ⟨⟨ht, hM3_and_c1.1, hM4_and_c2.1, hM5.1⟩, hM5.2⟩

/-- Check `checkSkel` returns `some _` (Boolean wrapper for `decide +kernel`). -/
noncomputable def checkSkelBool (fuel s : Nat) (cuts : List (Nat × Nat)) : Bool :=
  match checkSkel fuel initSt.t initSt.y initSt.hist 0 0 s cuts with
  | some (_, []) => true
  | _ => false

theorem safe_root_of_checkSkelBool (fuel s : Nat) (cuts : List (Nat × Nat))
    (hcuts : ∀ p ∈ cuts, SafeAt fuel p.1 p.2)
    (hok : checkSkelBool fuel s cuts = true) :
    Safe fuel initSt.t initSt.y initSt.hist := by
  unfold checkSkelBool at hok
  cases h : checkSkel fuel initSt.t initSt.y initSt.hist 0 0 s cuts with
  | none => rw [h] at hok; cases hok
  | some res =>
    exact (checkSkel_sound fuel fuel 0 0 cuts res s (by omega) h hcuts).1

end Superperm.SmallN.N9WSearchCore
