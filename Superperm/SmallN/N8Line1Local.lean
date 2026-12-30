/-!
# `n = 8` Line 1 Local Dead-Branch & Structural Lemmas (v6 `+4`-Tightened, Zero Imports)

Zero imports, pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero custom axioms).
-/

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Local

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

theorem cond_rec {A : Type} (c : Bool) (a b : A) :
    @Bool.rec (fun _ => A) b a c = (bif c then a else b) := by
  cases c <;> rfl

def pId24 : Nat := 0o01234567

def exc8 (w : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land w 7) 21) (Nat.shiftRight w 3)

def doorc8 (w : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land w 0x3ffff) 6)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight w 18) 7) 3) (Nat.shiftRight w 21))

def blkOf (p s : Nat) : Nat :=
  let top := Nat.shiftRight p 3
  let lo3 := Nat.land p 7
  let shL := Nat.mul 3 s
  let shR := Nat.sub 21 shL
  let rotTop := Nat.land (Nat.lor (Nat.shiftLeft top shL) (Nat.shiftRight top shR)) 0x1fffff
  Nat.lor (Nat.shiftLeft rotTop 3) lo3

def rotL24 (w r : Nat) : Nat :=
  let sh := Nat.mul 3 r
  let shR := Nat.sub 24 sh
  Nat.land (Nat.lor (Nat.shiftLeft w sh) (Nat.shiftRight w shR)) 0xffffff

noncomputable def rot7 (w : Nat) : Nat :=
  sel(Nat.beq (Nat.shiftRight w 21) 7, w,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 18) 7) 7, Nat.lor (Nat.shiftLeft (Nat.land w 0x1fffff) 3) (Nat.shiftRight w 21),
  sel(Nat.beq (Nat.land (Nat.shiftRight w 15) 7) 7, Nat.lor (Nat.shiftLeft (Nat.land w 0x3ffff) 6) (Nat.shiftRight w 18),
  sel(Nat.beq (Nat.land (Nat.shiftRight w 12) 7) 7, Nat.lor (Nat.shiftLeft (Nat.land w 0x7fff) 9) (Nat.shiftRight w 15),
  sel(Nat.beq (Nat.land (Nat.shiftRight w 9) 7) 7,  Nat.lor (Nat.shiftLeft (Nat.land w 0xfff) 12) (Nat.shiftRight w 12),
  sel(Nat.beq (Nat.land (Nat.shiftRight w 6) 7) 7,  Nat.lor (Nat.shiftLeft (Nat.land w 0x1ff) 15) (Nat.shiftRight w 9),
  sel(Nat.beq (Nat.land (Nat.shiftRight w 3) 7) 7,  Nat.lor (Nat.shiftLeft (Nat.land w 0x3f) 18) (Nat.shiftRight w 6),
                                                    Nat.lor (Nat.shiftLeft (Nat.land w 0x7) 21) (Nat.shiftRight w 3))))))))

noncomputable def seam8 (y ek : Nat) : Nat :=
  let a := Nat.shiftRight y 21
  let b := Nat.land (Nat.shiftRight y 18) 7
  let c := Nat.land (Nat.shiftRight y 15) 7
  let base := Nat.shiftLeft (Nat.land y 0x7fff) 9
  sel(Nat.ble ek 2,
    sel(Nat.ble ek 1,
      sel(Nat.beq ek 0, Nat.lor base (Nat.lor (Nat.shiftLeft a 6) (Nat.lor (Nat.shiftLeft b 3) c)),
                        Nat.lor base (Nat.lor (Nat.shiftLeft a 6) (Nat.lor (Nat.shiftLeft c 3) b))),
                        Nat.lor base (Nat.lor (Nat.shiftLeft b 6) (Nat.lor (Nat.shiftLeft a 3) c))),
    sel(Nat.ble ek 4,
      sel(Nat.beq ek 3, Nat.lor base (Nat.lor (Nat.shiftLeft b 6) (Nat.lor (Nat.shiftLeft c 3) a)),
                        Nat.lor base (Nat.lor (Nat.shiftLeft c 6) (Nat.lor (Nat.shiftLeft a 3) b))),
                        Nat.lor base (Nat.lor (Nat.shiftLeft c 6) (Nat.lor (Nat.shiftLeft b 3) a))))

def seam5 (y : Nat) : Nat :=
  let a := Nat.shiftRight y 21
  let b := Nat.land (Nat.shiftRight y 18) 7
  let c := Nat.land (Nat.shiftRight y 15) 7
  Nat.lor (Nat.shiftLeft (Nat.land y 0x7fff) 9) (Nat.lor (Nat.shiftLeft c 6) (Nat.lor (Nat.shiftLeft b 3) a))

def stepZ1 (y : Nat) : Nat :=
  Nat.lor (Nat.land y 0xfc0000) (Nat.lor (Nat.shiftLeft (Nat.land y 0x7fff) 3) (Nat.land (Nat.shiftRight y 15) 7))

def exitFastD2 (y : Nat) : Nat :=
  Nat.lor (Nat.land y 0xe00000)
    (Nat.lor (Nat.shiftLeft (Nat.land y 7) 18)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 15) 7) 15)
        (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 7) 12)
          (Nat.land (Nat.shiftRight y 3) 0xfff))))

def exitFastD3 (y : Nat) : Nat :=
  Nat.lor (Nat.land y 0xe00000)
    (Nat.lor (Nat.shiftLeft (Nat.land y 0x3f) 15)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 15) 7) 12)
        (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 7) 9)
          (Nat.land (Nat.shiftRight y 6) 0x1ff))))

def invL1 : Nat := 0x6000000033000000303000003003000030003000300003003000003030000003420000001500000012300000120300001200300012000300120000301200000340200000132000001050000010230000102030001020030010200030102000034002000013020000103200001005000010023000100203001002003010020003400020001300200010302000100320001000500010002300100020301000200340000200130002001030020010030200100032001000050010000230100002034000002013000020103000201003002010003020100003201000005010000023400000021300000210300002100300021000300210000302100000321000000551000000240000002130000021030000210030002100030021000030210000033300000006000000033000000303000003003000030003000300003003000003312000000420000001500000012300000120300001200300012000300120000331020000040200000132000001050000010230000102030001020030010200033100200004002000013020000103200001005000010023000100203001002003310002000400020001300200010302000100320001000500010002300100020331000020040000200130002001030020010030200100032001000050010000233100000204000002013000020103000201003002010003020100003201000005501000002310000020400000201300002010300020100300201000302010000332100000051000000240000002130000021030000210030002100030021000033030000003300000006000000033000000303000003003000030003000300003301200000312000000420000001500000012300000120300001200300012000330102000031020000040200000132000001050000010230000102030001020033010020003100200004002000013020000103200001005000010023000100203301000200310002000400020001300200010302000100320001000500010002330100002031000020040000200130002001030020010030200100032001000055001000023010000203100002004000020013000200103002001003020010003320100000501000002310000020400000201300002010300020100300201000330210000032100000051000000240000002130000021030000210030002100033003000003030000003300000006000000033000000303000003003000030003300120000301200000312000000420000001500000012300000120300001200330010200030102000031020000040200000132000001050000010230000102033001002003010020003100200004002000013020000103200001005000010023300100020301000200310002000400020001300200010302000100320001000550001000230010002030100020031000200040002000130020001030200010033200100005001000023010000203100002004000020013000200103002001003302010000320100000501000002310000020400000201300002010300020100330021000030210000032100000051000000240000002130000021030000210033000300003003000003030000003300000006000000033000000303000003003300012000300120000301200000312000000420000001500000012300000120330001020030010200030102000031020000040200000132000001050000010233000100203001002003010020003100200004002000013020000103200001005500001002300010020300100200301002000310020000400200001302000010332000100050001000230010002030100020031000200040002000130020001033020010003200100005001000023010000203100002004000020013000200103300201000302010000320100000501000002310000020400000201300002010330002100030021000030210000032100000051000000240000002130000021033000030003000300003003000003030000003300000006000000033000000303300001200300012000300120000301200000312000000420000001500000012330000102030001020030010200030102000031020000040200000132000001055000001023000010203000102003001020003010200003102000004020000013320000100500001002300010020300100200301002000310020000400200001330200010032000100050001000230010002030100020031000200040002000133002001003020010003200100005001000023010000203100002004000020013300020100300201000302010000320100000501000002310000020400000201330000210030002100030021000030210000032100000051000000240000002133000003003000030003000300003003000003030000003300000006000000033300000120300001200300012000300120000301200000312000000420000001550000001230000012030000120030001200030012000030120000031200000043200000105000001023000010203000102003001020003010200003102000004302000010320000100500001002300010020300100200301002000310020000430020001030200010032000100050001000230010002030100020031000200043000200103002001003020010003200100005001000023010000203100002004300002010300020100300201000302010000320100000501000002310000020430000021030000210030002100030021000030210000032100000051000000243000000303000003003000030003000300003003000003030000003300000006
def invL2 : Nat := 0xf000000096000000906000009006000090006000900006009000006090000006a50000004b000000456000004506000045006000450006004500006045000006a05000004650000040b000004056000040506000405006004050006040500006a00500004605000040650000400b000040056000400506004005006040050006a00050004600500040605000400650004000b000400056004000506040005006a00005004600050040600500400605004000650040000b004000056040000506a00000504600005040600050400600504000605040000650400000b040000056a00000054600000540600005400600054000600540000605400000654000000bb40000005a000000546000005406000054006000540006005400006054000006690000000f000000096000000906000009006000090006000900006009000006645000000a50000004b000000456000004506000045006000450006004500006640500000a05000004650000040b000004056000040506000405006004050006640050000a00500004605000040650000400b000040056000400506004005006640005000a00050004600500040605000400650004000b000400056004000506640000500a00005004600050040600500400605004000650040000b004000056640000050a00000504600005040600050400600504000605040000650400000bb04000005640000050a000005046000050406000504006005040006050400006654000000b40000005a000000546000005406000054006000540006005400006609000000690000000f000000096000000906000009006000090006000900006604500000645000000a50000004b000000456000004506000045006000450006604050000640500000a05000004650000040b000004056000040506000405006604005000640050000a00500004605000040650000400b000040056000400506604000500640005000a00050004600500040605000400650004000b000400056604000050640000500a00005004600050040600500400605004000650040000bb00400005604000050640000500a000050046000500406005004006050040006650400000b04000005640000050a000005046000050406000504006005040006605400000654000000b40000005a000000546000005406000054006000540006600900000609000000690000000f000000096000000906000009006000090006600450000604500000645000000a50000004b000000456000004506000045006600405000604050000640500000a05000004650000040b000004056000040506600400500604005000640050000a00500004605000040650000400b000040056600400050604000500640005000a00050004600500040605000400650004000bb00040005600400050604000500640005000a000500046005000406050004006650040000b00400005604000050640000500a000050046000500406005004006605040000650400000b04000005640000050a000005046000050406000504006600540000605400000654000000b40000005a000000546000005406000054006600090000600900000609000000690000000f000000096000000906000009006600045000600450000604500000645000000a50000004b000000456000004506600040500600405000604050000640500000a05000004650000040b000004056600040050600400500604005000640050000a00500004605000040650000400bb00004005600040050600400500604005000640050000a005000046050000406650004000b00040005600400050604000500640005000a000500046005000406605004000650040000b00400005604000050640000500a000050046000500406600504000605040000650400000b04000005640000050a000005046000050406600054000600540000605400000654000000b40000005a000000546000005406600009000600090000600900000609000000690000000f000000096000000906600004500600045000600450000604500000645000000a50000004b000000456600004050600040500600405000604050000640500000a05000004650000040bb00000405600004050600040500600405000604050000640500000a050000046650000400b00004005600040050600400500604005000640050000a005000046605000400650004000b00040005600400050604000500640005000a000500046600500400605004000650040000b00400005604000050640000500a000050046600050400600504000605040000650400000b04000005640000050a000005046600005400600054000600540000605400000654000000b40000005a000000546600000900600009000600090000600900000609000000690000000f000000096600000450600004500600045000600450000604500000645000000a50000004bb00000045600000450600004500600045000600450000604500000645000000a650000040b00000405600004050600040500600405000604050000640500000a605000040650000400b00004005600040050600400500604005000640050000a600500040605000400650004000b00040005600400050604000500640005000a600050040600500400605004000650040000b00400005604000050640000500a600005040600050400600504000605040000650400000b04000005640000050a600000540600005400600054000600540000605400000654000000b40000005a600000090600000900600009000600090000600900000609000000690000000f

noncomputable def checkInvLuts : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
    (fun _ ih idx =>
      let d1 := Nat.land (Nat.shiftRight idx 6) 7
      let d2 := Nat.land (Nat.shiftRight idx 3) 7
      let d3 := Nat.land idx 7
      let v1 := Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft d1 2)) (Nat.add (Nat.shiftLeft 2 (Nat.shiftLeft d2 2)) (Nat.shiftLeft 3 (Nat.shiftLeft d3 2)))
      let v2 := Nat.add (Nat.shiftLeft 4 (Nat.shiftLeft d1 2)) (Nat.add (Nat.shiftLeft 5 (Nat.shiftLeft d2 2)) (Nat.shiftLeft 6 (Nat.shiftLeft d3 2)))
      let sh := Nat.shiftLeft idx 5
      Nat.beq (Nat.land (Nat.shiftRight invL1 sh) 0xffffffff) v1 &&
      Nat.beq (Nat.land (Nat.shiftRight invL2 sh) 0xffffffff) v2 && ih (Nat.add idx 1))
    512 0

theorem invLuts_ok : checkInvLuts = true := by decide +kernel

noncomputable def lmem (c : Nat) : List Nat -> Bool :=
  @List.rec Nat (fun _ => Bool) false (fun x _ ih => sel(Nat.beq c x, true, ih))

noncomputable def pushPiece (k : Nat) (D : Nat) (T : List Nat) : Option (Prod Nat (List Nat)) :=
  @Nat.rec (fun _ => Nat -> List Nat -> Option (Prod Nat (List Nat)))
    (fun _ _ => none)
    (fun m ih D T =>
      let cn := rot7 D
      sel(lmem cn T, none,
        let E := exc8 D
        let T' := cn :: T
        match m with
        | 0 => some (E, T')
        | _ + 1 => ih (doorc8 E) T'))
    k D T

noncomputable def pushS5Zeros (k : Nat) (y : Nat) (T : List Nat) : Option (Prod Nat (List Nat)) :=
  @Nat.rec (fun _ => Nat -> List Nat -> Option (Prod Nat (List Nat)))
    (fun y T => some (y, T))
    (fun _ ih y T =>
      match pushPiece 7 (seam5 y) T with
      | none => none
      | some p => ih p.1 p.2)
    k y T

noncomputable def checkTwoZerosSeam5 : Bool :=
  match pushPiece 7 pId24 [] with
  | none => false
  | some p =>
    let dead (ek : Nat) : Bool :=
      match pushPiece 7 (seam8 p.1 ek) p.2 with
      | none => true
      | some _ => false
    dead 0 && dead 1 && dead 2 && dead 3 && dead 4

theorem two_zeros_seam5_ok : checkTwoZerosSeam5 = true := by decide +kernel

noncomputable def checkFiveZeroColl : Bool :=
  let chkD1 (d1 : Nat) : Bool :=
    match pushPiece (Nat.sub 7 d1) pId24 [] with
    | none => true
    | some p0 =>
      let chkEk0 (ek0 : Nat) : Bool :=
        match pushPiece 7 (seam8 p0.1 ek0) p0.2 with
        | none => true
        | some p1 =>
          match pushS5Zeros 4 p1.1 p1.2 with
          | none => true
          | some p5 =>
            let chkEk6 (ek6 : Nat) : Bool :=
              let chkD2 (d2 : Nat) : Bool :=
                sel(Nat.ble (Nat.add d1 d2) 6,
                  match pushPiece (Nat.sub 7 d2) (seam8 p5.1 ek6) p5.2 with
                  | none => true
                  | some _ => false,
                  true)
              chkD2 1 && chkD2 2 && chkD2 3 && chkD2 4 && chkD2 5
            chkEk6 0 && chkEk6 1 && chkEk6 2 && chkEk6 3 && chkEk6 4 && chkEk6 5
      chkEk0 0 && chkEk0 1 && chkEk0 2 && chkEk0 3 && chkEk0 4 && chkEk0 5
  chkD1 1 && chkD1 2 && chkD1 3 && chkD1 4 && chkD1 5

theorem fiveZeroColl_ok : checkFiveZeroColl = true := by decide +kernel

@[inline] noncomputable def minNscM1 (d : Nat) : Nat :=
  sel(Nat.ble d 4, 12, 8)

noncomputable def locWalk (ih : Nat -> List Nat -> Nat -> Nat -> Nat -> Bool)
    (sc20 f zrun : Nat) (allowD0 : Bool) : Nat -> Nat -> List Nat -> Bool :=
  @Nat.rec (fun _ => Nat -> List Nat -> Bool)
    (fun _ _ => false)
    (fun d ihW D T =>
      let cn := rot7 D
      sel(lmem cn T, false,
        let E := exc8 D
        let T' := cn :: T
        let here : Bool :=
          sel(Nat.beq d 0,
            sel(allowD0, sel(Nat.beq f 1, false,
              sel(Nat.ble 5 zrun, false, ih E T' (Nat.add sc20 4) 0 (Nat.add zrun 1))), false),
            let cost := Nat.mul 9 d
            sel(Nat.ble (Nat.add sc20 4) (Nat.add cost (minNscM1 d)), false,
              let nsc := Nat.sub (Nat.add sc20 4) cost
              sel(Nat.beq f 0,
                sel(Nat.ble sc20 (sel(Nat.ble 2 zrun, 28, 26)), false,
                  sel(Nat.beq d 1,
                    sel(Nat.ble nsc 26, false, ih E T' nsc 1 0),
                    ih E T' nsc 2 0)),
                ih E T' nsc (sel(Nat.ble 2 d, 2, f)) 0)))
        here || ihW (doorc8 E) T'))

noncomputable def locDfs (fuel : Nat) : Nat -> List Nat -> Nat -> Nat -> Nat -> Bool :=
  @Nat.rec (fun _ => Nat -> List Nat -> Nat -> Nat -> Nat -> Bool)
    (fun _ _ _ _ _ => true)
    (fun _ ih y T sc20 f zrun =>
      sel(Nat.beq f 0 && Nat.ble 62 sc20, true,
        let a0 := Nat.beq zrun 0
        let skip04 := Nat.ble 1 zrun && Nat.ble sc20 (sel(Nat.ble 2 zrun, 28, 26))
        sel(skip04, locWalk ih sc20 f zrun true 7 (seam8 y 5) T,
          locWalk ih sc20 f zrun a0 7 (seam8 y 0) T ||
          locWalk ih sc20 f zrun a0 7 (seam8 y 1) T ||
          locWalk ih sc20 f zrun a0 7 (seam8 y 2) T ||
          locWalk ih sc20 f zrun a0 7 (seam8 y 3) T ||
          locWalk ih sc20 f zrun a0 7 (seam8 y 4) T ||
          locWalk ih sc20 f zrun true 7 (seam8 y 5) T)))
    fuel

noncomputable def locMinPack (key : Nat) : Nat :=
  sel(Nat.ble key 74,
    sel(Nat.ble key 37,
      sel(Nat.ble key 18,
        sel(Nat.ble key 9,
          sel(Nat.ble key 4,
            sel(Nat.ble key 2,
              sel(Nat.ble key 1,
                sel(Nat.ble key 0,
                  0x18b15a90da000c58ad486d8b162c58b162c58b162b521b52c58b15a918a062c58b162c58b1,
                  0x1ab55a90da900d5aad48d5ab56ad5ab56ad5ab56ad5ab56ad5ab55a91ab56ad5ab56ad5ab5),
                0x18305a90e3000c182d60c183060c183060c183060c183060c18305ac183060c183060c1830),
              sel(Nat.ble key 3,
                0x16ad5a9002d00b56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad,
                0x15ab569002b50ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab)),
            sel(Nat.ble key 7,
              sel(Nat.ble key 6,
                sel(Nat.ble key 5,
                  0x162c5890da000b162c486d01758b162c58b162c58b121b525d62c589162058b162c58b162c,
                  0x18305a90da900c182d48c183060c183060c183060c183060c18305a9183060c183060c1830),
                0x18305a90eb000c182d60c183060c183060c183060c183060c18305ac183060c183060c1830),
              sel(Nat.ble key 8,
                0x1a345a90eb400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a34,
                0x1c365a9003864e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38))),
          sel(Nat.ble key 14,
            sel(Nat.ble key 12,
              sel(Nat.ble key 11,
                sel(Nat.ble key 10,
                  0x11a3468cda0008d1a3466d017468d1a3468d1a3468d19b465d1a3468d19c468d1a3468d1a3,
                  0x13a74e90da0009d3a7486d3a74e9d3a74e9d3a74e9d3a74e9d3a74e913a74e9d3a74e9d3a7),
                0x15ab5690eab00ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56915ab56ad5ab56ad5ab),
              sel(Nat.ble key 13,
                0x17af5890eaf00bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af,
                0x19b35a9003352cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3)),
            sel(Nat.ble key 16,
              sel(Nat.ble key 15,
                0xf1e3c78d9e0078f1e3c6cf153c78f1e3c78f1e3c78f1b3c54f1e3c78f1a3c78f1e3c78f1e,
                0x11224488da00089122446d1224489122448912244891224489122448912244891224489122),
              sel(Nat.ble key 17,
                0x12244890ea4009122448912244891224489122448912244891224489122448912244891224,
                0x14285090ea800a142850a142850a142850a142850a142850a142850a142850a142850a1428)))),
        sel(Nat.ble key 28,
          sel(Nat.ble key 23,
            sel(Nat.ble key 21,
              sel(Nat.ble key 20,
                sel(Nat.ble key 19,
                  0x162c589002c40b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c,
                  0xc993264c990064c993264c913264c993264c993264c993244c993264c953264c993264c99),
                0xe9d3a74d9d0074e9d3a6ce9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d),
              sel(Nat.ble key 22,
                0xf9f3e7ce9f007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f,
                0x11a3468cea3008d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3)),
            sel(Nat.ble key 26,
              sel(Nat.ble key 25,
                sel(Nat.ble key 24,
                  0x13a74e8c027009d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a7,
                  0xa142850a140050a142850a002850a142850a142850a142800a142850a122850a142850a14),
                0xc183060c180060c183060c183060c183060c183060c183060c183060c183060c183060c18),
              sel(Nat.ble key 27,
                0xd1a3468d1a0068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a,
                0xf1e3c78e1e0078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e))),
          sel(Nat.ble key 33,
            sel(Nat.ble key 31,
              sel(Nat.ble key 30,
                sel(Nat.ble key 29,
                  0x11224488022008912244891224489122448912244891224489122448912244891224489122,
                  0x1ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ab52006ad5ab56ad5ab56ad5ab56ad5ab5),
                0x0),
              sel(Nat.ble key 32,
                0x0,
                0x0)),
            sel(Nat.ble key 35,
              sel(Nat.ble key 34,
                0x0,
                0x162c5890da000b162c486d01758b162c58b162c58b162c58b162c589162058b162c58b162c),
              sel(Nat.ble key 36,
                0x18305a90da900c182d48c183060c183060c183060c183060c18305a9183060c183060c1830,
                0x15ab5690eab00ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab))))),
      sel(Nat.ble key 56,
        sel(Nat.ble key 47,
          sel(Nat.ble key 42,
            sel(Nat.ble key 40,
              sel(Nat.ble key 39,
                sel(Nat.ble key 38,
                  0x17af5a90eaf00bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af,
                  0x19b3629003366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3),
                0x11a3468cda0008d1a3466d017468d1a3468d1a3468d19b465d1a3468d19c468d1a3468d1a3),
              sel(Nat.ble key 41,
                0x13a74e90da0009d3a7486d3a74e9d3a74e9d3a74e9d3a74e9d3a74e913a74e9d3a74e9d3a7,
                0x15ab5690eab00ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56915ab56ad5ab56ad5ab)),
            sel(Nat.ble key 45,
              sel(Nat.ble key 44,
                sel(Nat.ble key 43,
                  0x17af5a90eaf00bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af,
                  0x19b35a980335acd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3),
                0xd1a3468d1a0068d1a3468d153468d1a3468d1a3468d1a3454d1a3468d1a3468d1a3468d1a),
              sel(Nat.ble key 46,
                0xf1e3c78d9e0078f1e3c6cf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e,
                0x11224488ea2008912244891224489122448912244891224489122448912244891224489122))),
          sel(Nat.ble key 52,
            sel(Nat.ble key 50,
              sel(Nat.ble key 49,
                sel(Nat.ble key 48,
                  0x13264c90ea600993264c993264c993264c993264c993264c993264c993264c993264c99326,
                  0x152a549002a48a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a),
                0x8912244891004489122448912244891224489122448912244891224489122448912244891),
              sel(Nat.ble key 51,
                0xa952a54a950054a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a95,
                0xc993264c990064c993264c993264c993264c993264c993264c993264c993264c993264c99)),
            sel(Nat.ble key 54,
              sel(Nat.ble key 53,
                0xe9d3a74e9d0074e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d,
                0x10a1428402100850a142850a142850a142850a142850a142850a142850a142850a142850a1),
              sel(Nat.ble key 55,
                0x0,
                0x0)))),
        sel(Nat.ble key 65,
          sel(Nat.ble key 61,
            sel(Nat.ble key 59,
              sel(Nat.ble key 58,
                sel(Nat.ble key 57,
                  0x0,
                  0x0),
                0x0),
              sel(Nat.ble key 60,
                0x1cb972e5cb972e5cb972e5cb972e5cb972e5cb96ca403972e5cb972e5cb972e5cb972e5cb9,
                0x0)),
            sel(Nat.ble key 63,
              sel(Nat.ble key 62,
                0x0,
                0x0),
              sel(Nat.ble key 64,
                0x0,
                0x18305a90da000c182d486d02060c183060c183060c183060c18305a9182060c183060c1830))),
          sel(Nat.ble key 70,
            sel(Nat.ble key 68,
              sel(Nat.ble key 67,
                sel(Nat.ble key 66,
                  0x1a345a914a900d1a2d48d1a3468d1a3468d1a3468d1a3468d1a345a91a3468d1a3468d1a34,
                  0x1c365a90eb200e1b2d70e1c3870e1c3870e1c3870e1c3870e1c365ae1c3870e1c3870e1c38),
                0x1e365a90eba00f1b3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3678f1e3c78f1e3c78f1e3c),
              sel(Nat.ble key 69,
                0x1f366290040750204081020408102040810204081020408101f40810204081020408102040,
                0x13a74e90da0009d3a7486d0174e9d3a74e9d3a74e9d21b4e5d3a74e9139c4e9d3a74e9d3a7)),
            sel(Nat.ble key 72,
              sel(Nat.ble key 71,
                0x15ab5690da000ad5ab486d5ab56ad5ab56ad5ab56ad5ab56ad5ab56915ab56ad5ab56ad5ab,
                0x17af5a90eaf00bd7ad5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5a917af5ebd7af5ebd7af),
              sel(Nat.ble key 73,
                0x19b35a90eb300cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3,
                0x1bb55a9803762ddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb7)))))),
    sel(Nat.ble key 112,
      sel(Nat.ble key 93,
        sel(Nat.ble key 84,
          sel(Nat.ble key 79,
            sel(Nat.ble key 77,
              sel(Nat.ble key 76,
                sel(Nat.ble key 75,
                  0xf1e3c78d9e0078f1e3c6cf153c78f1e3c78f1e3c78f1b3c54f1e3c78f1a3c78f1e3c78f1e,
                  0x11224488da00089122446d1224489122448912244891224489122448912244891224489122),
                0x13264c90ea6009932648993264c993264c993264c993264c993264c913264c993264c99326),
              sel(Nat.ble key 78,
                0x152a5490eaa00a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a,
                0x172e589002e50b972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e)),
            sel(Nat.ble key 82,
              sel(Nat.ble key 81,
                sel(Nat.ble key 80,
                  0xa952a54a950054a952a54a912a54a952a54a952a54a952a44a952a54a952a54a952a54a95,
                  0xc993264c990064c993264c993264c993264c993264c993264c993264c993264c993264c99),
                0xe9d3a74e9d0074e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d),
              sel(Nat.ble key 83,
                0x10a14284ea100850a142850a142850a142850a142850a142850a142850a142850a142850a1,
                0x12a54a8c02500952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a5))),
          sel(Nat.ble key 89,
            sel(Nat.ble key 87,
              sel(Nat.ble key 86,
                sel(Nat.ble key 85,
                  0x0,
                  0x0),
                0x0),
              sel(Nat.ble key 88,
                0x0,
                0x0)),
            sel(Nat.ble key 91,
              sel(Nat.ble key 90,
                0x1ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd0001ebd7af5ebd7af5ebd7af5ebd7af5ebd,
                0x0),
              sel(Nat.ble key 92,
                0x0,
                0x0)))),
        sel(Nat.ble key 103,
          sel(Nat.ble key 98,
            sel(Nat.ble key 96,
              sel(Nat.ble key 95,
                sel(Nat.ble key 94,
                  0x0,
                  0x1a345a90da000d1a2d486d02068d1a3468d1a3468d1a3468d1a345a9192068d1a3468d1a34),
                0x1c365a914a900e1b2d48e1c3870e1c3870e1c3870e1c3870e1c365a91c3870e1c3870e1c38),
              sel(Nat.ble key 97,
                0x1e365a90eb200f1b2d78f1e3c78f1e3c78f1e3c78f1e3c78f1e365af1e3c78f1e3c78f1e3c,
                0x1f365a90eba0101b4081020408102040810204081020408101f36810204081020408102040)),
            sel(Nat.ble key 101,
              sel(Nat.ble key 100,
                sel(Nat.ble key 99,
                  0x1f366290042750a142850a142850a142850a142850a1428509f42850a142850a142850a142,
                  0x15ab5690da000ad5ab486d01756ad5ab56ad5ab56ad21b525d5ab569159c56ad5ab56ad5ab),
                0x17af5a90da000bd7ad486d7af5ebd7af5ebd7af5ebd7af5ebd7af5a917af5ebd7af5ebd7af),
              sel(Nat.ble key 102,
                0x19b35a90eb100cd9ad66cd9b366cd9b366cd9b366cd9b366cd9b35a919b366cd9b366cd9b3,
                0x1bb55a90eb700ddab76eddbb76eddbb76eddbb76eddbb76eddbb56eddbb76eddbb76eddbb7))),
          sel(Nat.ble key 108,
            sel(Nat.ble key 106,
              sel(Nat.ble key 105,
                sel(Nat.ble key 104,
                  0x1db55a9803b66eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb,
                  0x11224488da00089122446d01544891224489122448911b4455122448911a44891224489122),
                0x13264c90da00099326486d3264c993264c993264c993264c993264c913264c993264c99326),
              sel(Nat.ble key 107,
                0x152a5490ea800a952a48a952a54a952a54a952a54a952a54a952a549152a54a952a54a952a,
                0x162c5890eac00b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c)),
            sel(Nat.ble key 110,
              sel(Nat.ble key 109,
                0x1830589003054c183060c183060c183060c183060c183060c183060c183060c183060c1830,
                0xc993264c990064c993264c913264c993264c993264c993244c993264c953264c993264c99),
              sel(Nat.ble key 111,
                0xe9d3a74d9d0074e9d3a6ce9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d,
                0x10a14284ea100850a142850a142850a142850a142850a142850a142850a142850a142850a1))))),
      sel(Nat.ble key 131,
        sel(Nat.ble key 122,
          sel(Nat.ble key 117,
            sel(Nat.ble key 115,
              sel(Nat.ble key 114,
                sel(Nat.ble key 113,
                  0x11a3468cea3008d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3,
                  0x13a74e8c0274a9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a7),
                0x8102040810004081020408002040810204081020408102000810204081020408102040810),
              sel(Nat.ble key 116,
                0xa142850a140050a142850a142850a142850a142850a142850a142850a142850a142850a14,
                0xc183060c180060c183060c183060c183060c183060c183060c183060c183060c183060c18)),
            sel(Nat.ble key 120,
              sel(Nat.ble key 119,
                sel(Nat.ble key 118,
                  0xe1c3870e1c0070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c,
                  0x0),
                0x20c183060c183060c183060c183060c183060c101060c183060c183060c183060c183060c1),
              sel(Nat.ble key 121,
                0x0,
                0x0))),
          sel(Nat.ble key 127,
            sel(Nat.ble key 125,
              sel(Nat.ble key 124,
                sel(Nat.ble key 123,
                  0x0,
                  0x0),
                0x1c345a90da000e1b2d486d02070e1c3870e1c3870e1c3870e1c365a9192070e1c3870e1c38),
              sel(Nat.ble key 126,
                0x1d365a914a900e9b2d48e9d3a74e9d3a74e9d3a74e9d3a74e9d365a91d3a74e9d3a74e9d3a,
                0x1f365a90eb200f9b2d7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f365af9f3e7cf9f3e7cf9f3e)),
            sel(Nat.ble key 129,
              sel(Nat.ble key 128,
                0x1fb65a90ebb0109b42850a142850a142850a142850a1428509fb6850a142850a142850a142,
                0x1fb66290042750a142850a142850a142850a142850a1428509fc2850a142850a142850a142),
              sel(Nat.ble key 130,
                0x17af5a90da000bd7ad486d0175ebd7af5ebd7af5eb521b525d7af5a9179c5ebd7af5ebd7af,
                0x18b15a90da000c58ad486d8b162c58b162c58b162c58b162c58b15a918b162c58b162c58b1)))),
        sel(Nat.ble key 140,
          sel(Nat.ble key 136,
            sel(Nat.ble key 134,
              sel(Nat.ble key 133,
                sel(Nat.ble key 132,
                  0x1ab55a90eb200d5aad6ad5ab56ad5ab56ad5ab56ad5ab56ad5ab55a91ab56ad5ab56ad5ab5,
                  0x1cb65a90eb900e5b3972e5cb972e5cb972e5cb972e5cb972e5cb672e5cb972e5cb972e5cb9),
                0x1eb65a9803d6ef5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd),
              sel(Nat.ble key 135,
                0x13264c90da00099326486d0154c993264c993264c9921b4c553264c9131a4c993264c99326,
                0x152a5490da000a952a486d52a54a952a54a952a54a952a54a952a549152a54a952a54a952a)),
            sel(Nat.ble key 138,
              sel(Nat.ble key 137,
                0x172e5890ea900b972c48b972e5cb972e5cb972e5cb972e5cb972e589172e5cb972e5cb972e,
                0x19325890eb200c993264c993264c993264c993264c993264c993258c993264c993264c9932),
              sel(Nat.ble key 139,
                0x1b365a900365cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b36,
                0x10a14284d9f00850a1427cf9142850a142850a1428509b42450a1428509642850a142850a1))),
          sel(Nat.ble key 145,
            sel(Nat.ble key 143,
              sel(Nat.ble key 142,
                sel(Nat.ble key 141,
                  0x11a3468cd9f008d1a3466d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3,
                  0x12a54a8cea500952a546952a54a952a54a952a54a952a54a952a54a8d2a54a952a54a952a5),
                0x14a9528cea900a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a9),
              sel(Nat.ble key 144,
                0x16ad5a9002d4ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad,
                0xc183060c181a60c183060c0d3060c183060c183060c183034c183060c123060c183060c18)),
            sel(Nat.ble key 147,
              sel(Nat.ble key 146,
                0xc183060c180060c183060c183060c183060c183060c183060c183060c183060c183060c18,
                0xe1c3870e1c0070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c),
              sel(Nat.ble key 148,
                0xf1e3c78e1e0078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e,
                0x11224488022408912244891224489122448912244891224489122448912244891224489122)))))))

noncomputable def fastPack (idx : Nat) : Nat :=
  sel(Nat.ble idx 14,
    sel(Nat.ble idx 7,
      sel(Nat.ble idx 3,
        sel(Nat.ble idx 1,
          sel(Nat.ble idx 0,
            0x4801424000121c0090d80486c018,
            0x48019243a0121d0090d80486c017),
          sel(Nat.ble idx 2,
            0x48014a43a0121d0090d80466c017,
            0x48010243a0121d0088d803c6c010)),
        sel(Nat.ble idx 5,
          sel(Nat.ble idx 4,
            0x46000233a00f9d0074d803264000,
            0x440001e3800d1a0060c002850000),
          sel(Nat.ble idx 6,
            0x6ad5a80,
            0x48019a43a0121d0090d80486c017))),
      sel(Nat.ble idx 11,
        sel(Nat.ble idx 9,
          sel(Nat.ble idx 8,
            0x4c016a43a0121d0090d80466c017,
            0x48012243a0111d0078d803468014),
          sel(Nat.ble idx 10,
            0x420001d3a00c990054a802244000,
            0x0)),
        sel(Nat.ble idx 13,
          sel(Nat.ble idx 12,
            0x72e5c80,
            0x4801d243a0121d0091480486c01b),
          0x4c018a43a0121d0090d80486c017))),
    sel(Nat.ble idx 22,
      sel(Nat.ble idx 18,
        sel(Nat.ble idx 16,
          sel(Nat.ble idx 15,
            0x48014243a0121d0088d803c6c015,
            0x46000213a00e9d0064c802a54000),
          sel(Nat.ble idx 17,
            0x0,
            0x7af5e80)),
        sel(Nat.ble idx 20,
          sel(Nat.ble idx 19,
            0x4801d243a0121d0091480486c01b,
            0x4c019a43a0121d0090d80486c017),
          sel(Nat.ble idx 21,
            0x48015243a0121d0090d80446c015,
            0x46012a33a0109d0074d803264011))),
      sel(Nat.ble idx 26,
        sel(Nat.ble idx 24,
          sel(Nat.ble idx 23,
            0x1c3800c180050a002040000,
            0x8306080),
          sel(Nat.ble idx 25,
            0x4801d243a0121d0091480486c01b,
            0x4c01ba43a0121d0090d80486c017)),
        sel(Nat.ble idx 28,
          sel(Nat.ble idx 27,
            0x48017243a0121d0090d80486c015,
            0x48012a33a0119d008cd80426c011),
          0x440101e3800e1c0060c00306068d))))

noncomputable def seedState (pz pd z : Nat) : Option (Prod Nat (List Nat)) :=
  let st0 : Option (Prod Nat (List Nat)) :=
    match pz with
    | 0 => pushPiece (Nat.sub 7 pd) pId24 []
    | pz' + 1 =>
      match pushPiece 7 pId24 [] with
      | none => none
      | some p0 =>
        match pushS5Zeros pz' p0.1 p0.2 with
        | none => none
        | some p1 => pushPiece (Nat.sub 7 pd) (seam5 p1.1) p1.2
  match st0 with
  | none => none
  | some p => pushS5Zeros z p.1 p.2

noncomputable def checkOneMoveDead (y : Nat) (T : List Nat) (f z ek d thr : Nat) : Bool :=
  match thr with
  | 0 => true
  | sc20 + 1 =>
    match pushPiece (Nat.sub 7 d) (seam8 y ek) T with
    | none => true
    | some p =>
      sel(Nat.beq d 0,
        sel(Nat.ble 1 z && !(Nat.beq ek 5), true,
          sel(Nat.beq f 1, true,
            sel(Nat.ble 5 z, true, !(locDfs 14 p.1 p.2 (Nat.add sc20 4) 0 (Nat.add z 1))))),
        let cost := Nat.mul 9 d
        sel(Nat.ble (Nat.add sc20 4) (Nat.add cost (minNscM1 d)), true,
          let nsc := Nat.sub (Nat.add sc20 4) cost
          sel(Nat.beq f 0,
            sel(Nat.ble sc20 (sel(Nat.ble 2 z, 28, 26)), true,
              sel(Nat.beq d 1,
                sel(Nat.ble nsc 26, true, !(locDfs 14 p.1 p.2 nsc 1 0)),
                !(locDfs 14 p.1 p.2 nsc 2 0))),
            !(locDfs 14 p.1 p.2 nsc (sel(Nat.ble 2 d, 2, f)) 0))))

noncomputable def checkAllMoves (y : Nat) (T : List Nat) (f z pack : Nat) : Bool :=
  let chkD (ek : Nat) : Bool :=
    let c (d : Nat) : Bool :=
      let m := Nat.add (Nat.mul 7 ek) d
      let thr := Nat.land (Nat.shiftRight pack (Nat.mul 7 m)) 127
      checkOneMoveDead y T f z ek d thr
    c 0 && c 1 && c 2 && c 3 && c 4 && c 5 && c 6
  chkD 0 && chkD 1 && chkD 2 && chkD 3 && chkD 4 && chkD 5

noncomputable def checkKey (key : Nat) : Bool :=
  let pz := Nat.div key 30
  let rem := Nat.mod key 30
  let pd := Nat.add (Nat.div rem 5) 1
  let z := Nat.mod rem 5
  match seedState pz pd z with
  | none => true
  | some p =>
    let f := sel(Nat.beq z 0, 2, 0)
    checkAllMoves p.1 p.2 f z (locMinPack key)

noncomputable def checkKeyRange (start cnt : Nat) : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true) (fun _ ih k => checkKey k && ih (Nat.add k 1)) cnt start

theorem locTable_ok_0 : checkKeyRange 0 50 = true := by decide +kernel
theorem locTable_ok_1 : checkKeyRange 50 50 = true := by decide +kernel
theorem locTable_ok_2 : checkKeyRange 100 50 = true := by decide +kernel

noncomputable def checkFastEntry (idx : Nat) : Bool :=
  let pz := Nat.div idx 6
  let pd := Nat.add (Nat.mod idx 6) 1
  let fp := fastPack idx
  let lim := Nat.land fp 127
  let chkZ (z : Nat) : Bool :=
    let lp := locMinPack (Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) z))
    let off := Nat.add 7 (Nat.mul 21 z)
    let t0 := Nat.land (Nat.shiftRight fp off) 127
    let t2 := Nat.land (Nat.shiftRight fp (Nat.add off 7)) 127
    let t3 := Nat.land (Nat.shiftRight fp (Nat.add off 14)) 127
    let okFast :=
      Nat.beq t0 (Nat.land (Nat.shiftRight lp 245) 127) &&
      Nat.beq t2 (Nat.land (Nat.shiftRight lp 259) 127) &&
      Nat.beq t3 (Nat.land (Nat.shiftRight lp 266) 127)
    let chkNonFast : Bool :=
      @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
        (fun _ ih m =>
          let okM := sel(Nat.beq lim 0 || Nat.beq m 35 || Nat.beq m 37 || Nat.beq m 38, true,
            Nat.ble (Nat.add lim (Nat.mul 4 z)) (Nat.land (Nat.shiftRight lp (Nat.mul 7 m)) 127))
          okM && ih (Nat.add m 1)) 42 0
    okFast && chkNonFast
  Nat.ble lim 51 && chkZ 0 && chkZ 1 && chkZ 2 && chkZ 3 && chkZ 4

noncomputable def checkFastAll (cnt : Nat) : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true) (fun _ ih k => checkFastEntry k && ih (Nat.add k 1)) cnt 0

theorem fastPack_ok : checkFastAll 30 = true := by decide +kernel

end Superperm.SmallN.N8Line1Local
