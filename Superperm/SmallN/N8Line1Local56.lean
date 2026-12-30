import Superperm.SmallN.N8Line1Local
import Superperm.SmallN.N8Line1Dict

/-!
# `n = 8` Line 1 Local Dead-Branch Tables for `sc20 >= 56` (`N8Line1Local56`)

Proves the `sc20 >= 56` local dead-branch table (`locMinPack56`), verifies that
`N8Line1Local.fastPack` and `N8Line1Dict.fastZ1Max` remain 100% valid for `56`,
and defines `smProbe56` (widening `N8Line1Dict.smProbe` on the 21 slots at `sc20 >= 52`).
Pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero custom axioms).
-/

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Local56

open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Dict

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

noncomputable def locDfs56 (fuel : Nat) : Nat -> List Nat -> Nat -> Nat -> Nat -> Bool :=
  @Nat.rec (fun _ => Nat -> List Nat -> Nat -> Nat -> Nat -> Bool)
    (fun _ _ _ _ _ => true)
    (fun _ ih y T sc20 f zrun =>
      sel(Nat.beq f 0 && Nat.ble 56 sc20, true,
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

noncomputable def locMinPack56 (key : Nat) : Nat :=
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
                0x17af5a90eaf00bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af,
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
                  0x13a74e90027009d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a7,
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
                0x1f366290040690204081020408102040810204081020408101f40810204081020408102040,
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
                0x1ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd6c01ebd7af5ebd7af5ebd7af5ebd7af5ebd,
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
                0x1f365a90ebb0101b4081020408102040810204081020408101f36810204081020408102040)),
            sel(Nat.ble key 101,
              sel(Nat.ble key 100,
                sel(Nat.ble key 99,
                  0x1fb66290042690a142850a142850a142850a142850a1428509fc2850a142850a142850a142,
                  0x15ab5690da000ad5ab486d01756ad5ab56ad5ab56ad21b525d5ab569159c56ad5ab56ad5ab),
                0x17af5a90da000bd7ad486d7af5ebd7af5ebd7af5ebd7af5ebd7af5a917af5ebd7af5ebd7af),
              sel(Nat.ble key 102,
                0x19b35a90eb100cd9ad66cd9b366cd9b366cd9b366cd9b366cd9b35a919b366cd9b366cd9b3,
                0x1bb55a90eb700ddab76eddbb76eddbb76eddbb76eddbb76eddbb56eddbb76eddbb76eddbb7))),
          sel(Nat.ble key 108,
            sel(Nat.ble key 106,
              sel(Nat.ble key 105,
                sel(Nat.ble key 104,
                  0x1db65a9803b66eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb,
                  0x11224488da00089122446d01544891224489122448911b4455122448911a44891224489122),
                0x13264c90da00099326486d3264c993264c993264c993264c993264c913264c993264c99326),
              sel(Nat.ble key 107,
                0x152a5490ea800a952a48a952a54a952a54a952a54a952a54a952a549152a54a952a54a952a,
                0x162c5890eac00b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c)),
            sel(Nat.ble key 110,
              sel(Nat.ble key 109,
                0x18305a9003054c183060c183060c183060c183060c183060c183060c183060c183060c1830,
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
                  0x13a74e900274a9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a7),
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
                0x1fb66290042690a142850a142850a142850a142850a1428509fc2850a142850a142850a142),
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
                0x1eb65a9803d68f5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd),
              sel(Nat.ble key 135,
                0x13264c90da00099326486d0154c993264c993264c9921b4c553264c9131a4c993264c99326,
                0x152a5490da000a952a486d52a54a952a54a952a54a952a54a952a549152a54a952a54a952a)),
            sel(Nat.ble key 138,
              sel(Nat.ble key 137,
                0x172e5890ea900b972c48b972e5cb972e5cb972e5cb972e5cb972e589172e5cb972e5cb972e,
                0x19325a90eb200c993264c993264c993264c993264c993264c99325ac993264c993264c9932),
              sel(Nat.ble key 139,
                0x1b365a900365cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b36,
                0x10a14284d9f00850a1427cf9142850a142850a1428509b42450a1428509642850a142850a1))),
          sel(Nat.ble key 145,
            sel(Nat.ble key 143,
              sel(Nat.ble key 142,
                sel(Nat.ble key 141,
                  0x11a3468cd9f008d1a3466d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3,
                  0x12a54a8cea500952a546952a54a952a54a952a54a952a54a952a54a8d2a54a952a54a952a5),
                0x14a95290ea900a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a9),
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


noncomputable def checkOneMoveDead56 (y : Nat) (T : List Nat) (f z ek d thr : Nat) : Bool :=
  match thr with
  | 0 => true
  | sc20 + 1 =>
    match pushPiece (Nat.sub 7 d) (seam8 y ek) T with
    | none => true
    | some p =>
      sel(Nat.beq d 0,
        sel(Nat.ble 1 z && !(Nat.beq ek 5), true,
          sel(Nat.beq f 1, true,
            sel(Nat.ble 5 z, true, !(locDfs56 14 p.1 p.2 (Nat.add sc20 4) 0 (Nat.add z 1))))),
        let cost := Nat.mul 9 d
        sel(Nat.ble (Nat.add sc20 4) (Nat.add cost (minNscM1 d)), true,
          let nsc := Nat.sub (Nat.add sc20 4) cost
          sel(Nat.beq f 0,
            sel(Nat.ble sc20 (sel(Nat.ble 2 z, 28, 26)), true,
              sel(Nat.beq d 1,
                sel(Nat.ble nsc 26, true, !(locDfs56 14 p.1 p.2 nsc 1 0)),
                !(locDfs56 14 p.1 p.2 nsc 2 0))),
            !(locDfs56 14 p.1 p.2 nsc (sel(Nat.ble 2 d, 2, f)) 0))))

noncomputable def checkAllMoves56 (y : Nat) (T : List Nat) (f z pack : Nat) : Bool :=
  let chkD (ek : Nat) : Bool :=
    let c (d : Nat) : Bool :=
      let m := Nat.add (Nat.mul 7 ek) d
      let thr := Nat.land (Nat.shiftRight pack (Nat.mul 7 m)) 127
      checkOneMoveDead56 y T f z ek d thr
    c 0 && c 1 && c 2 && c 3 && c 4 && c 5 && c 6
  chkD 0 && chkD 1 && chkD 2 && chkD 3 && chkD 4 && chkD 5

noncomputable def checkKey56 (key : Nat) : Bool :=
  let pz := Nat.div key 30
  let rem := Nat.mod key 30
  let pd := Nat.add (Nat.div rem 5) 1
  let z := Nat.mod rem 5
  match seedState pz pd z with
  | none => true
  | some p =>
    let f := sel(Nat.beq z 0, 2, 0)
    checkAllMoves56 p.1 p.2 f z (locMinPack56 key)

noncomputable def checkKeyRange56 (start cnt : Nat) : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true) (fun _ ih k => checkKey56 k && ih (Nat.add k 1)) cnt start

theorem locTable56_ok_0 : checkKeyRange56 0 50 = true := by decide +kernel
theorem locTable56_ok_1 : checkKeyRange56 50 50 = true := by decide +kernel
theorem locTable56_ok_2 : checkKeyRange56 100 50 = true := by decide +kernel

noncomputable def checkFastEntry56 (idx : Nat) : Bool :=
  let pz := Nat.div idx 6
  let pd := Nat.add (Nat.mod idx 6) 1
  let fp := fastPack idx
  let lim := Nat.land fp 127
  let chkZ (z : Nat) : Bool :=
    let lp := locMinPack56 (Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) z))
    let off := Nat.add 7 (Nat.mul 21 z)
    let t0 := Nat.land (Nat.shiftRight fp off) 127
    let t2 := Nat.land (Nat.shiftRight fp (Nat.add off 7)) 127
    let t3 := Nat.land (Nat.shiftRight fp (Nat.add off 14)) 127
    let lp0 := Nat.land (Nat.shiftRight lp 245) 127
    let lp2 := Nat.land (Nat.shiftRight lp 259) 127
    let lp3 := Nat.land (Nat.shiftRight lp 266) 127
    let limZ := Nat.add lim (Nat.mul 4 z)
    let okThr (a b : Nat) : Bool :=
      Nat.beq lim 0 || Nat.beq a b || (Nat.ble limZ a && Nat.ble limZ b)
    let okFast := okThr t0 lp0 && okThr t2 lp2 && okThr t3 lp3
    let chkNonFast : Bool :=
      @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
        (fun _ ih m =>
          let okM := sel(Nat.beq lim 0 || Nat.beq m 35 || Nat.beq m 37 || Nat.beq m 38, true,
            Nat.ble (Nat.add lim (Nat.mul 4 z)) (Nat.land (Nat.shiftRight lp (Nat.mul 7 m)) 127))
          okM && ih (Nat.add m 1)) 42 0
    okFast && chkNonFast
  Nat.ble lim 51 && chkZ 0 && chkZ 1 && chkZ 2 && chkZ 3 && chkZ 4

noncomputable def checkFastAll56 (cnt : Nat) : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true) (fun _ ih k => checkFastEntry56 k && ih (Nat.add k 1)) cnt 0

theorem fastPack56_ok : checkFastAll56 30 = true := by decide +kernel

@[inline] noncomputable def isWide21 (slot : Nat) : Bool :=
  (Nat.ble 6252 slot && Nat.ble slot 6257) ||
  (Nat.ble 8940 slot && Nat.ble slot 8945) ||
  (Nat.ble 11628 slot && Nat.ble slot 11633) ||
  (Nat.ble 12076 slot && Nat.ble slot 12078)

@[inline] noncomputable def smProbe56 (slot : Nat) : Nat :=
  let m := smProbe slot
  sel(isWide21 slot, Nat.lor m 0x800000000, m)

-- Check that smProbe56 is a superset of the exact locMinPack56-pruned mask for EVERY (idx, fc, sc20)!
noncomputable def checkSmCell56 (idx fc : Nat) : Bool :=
  let pz := Nat.div idx 6
  let pd := Nat.add (Nat.mod idx 6) 1
  let zrun := sel(Nat.ble 3 fc, Nat.sub fc 2, 0)
  let f := sel(Nat.ble 3 fc, 0, sel(Nat.beq fc 2, 2, 1))
  let p01 := sel(Nat.beq fc 1, 1, 0)
  let lp := locMinPack56 (Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) zrun))
  let base := Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
    (fun _ ih scOff =>
      let sc20 := Nat.add scOff 8
      let m := smProbe56 (Nat.add base scOff)
      let rm := fwdRuleMask sc20 f p01 zrun 1
      let okEk (ek : Nat) : Bool :=
        @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
          (fun _ ihd d =>
            let mm := Nat.add (Nat.mul 7 ek) d
            let thr := Nat.land (Nat.shiftRight lp (Nat.mul 7 mm)) 127
            let allowed := Nat.ble thr sc20 &&
              !(Nat.beq d 0 && Nat.ble 1 zrun && !(Nat.beq ek 5)) &&
              !(Nat.beq (Nat.land (Nat.shiftRight rm d) 1) 0)
            let got := !(Nat.beq (Nat.land (Nat.shiftRight m mm) 1) 0)
            sel(allowed, got, true) && ihd (Nat.add d 1)) 7 0
      okEk 0 && okEk 1 && okEk 2 && okEk 3 && okEk 4 && okEk 5 && ih (Nat.add scOff 1))
    59 0

noncomputable def checkSmRange56 (idxStart idxCnt : Nat) : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
    (fun _ ih idx =>
      @Nat.rec (fun _ => Nat -> Bool) (fun _ => true)
        (fun _ ihf fc => checkSmCell56 idx fc && ihf (Nat.add fc 1)) 7 0 && ih (Nat.add idx 1))
    idxCnt idxStart

theorem smLut56_ok_0 : checkSmRange56 0 5 = true := by decide +kernel
theorem smLut56_ok_1 : checkSmRange56 5 5 = true := by decide +kernel
theorem smLut56_ok_2 : checkSmRange56 10 5 = true := by decide +kernel
theorem smLut56_ok_3 : checkSmRange56 15 5 = true := by decide +kernel
theorem smLut56_ok_4 : checkSmRange56 20 5 = true := by decide +kernel
theorem smLut56_ok_5 : checkSmRange56 25 5 = true := by decide +kernel

noncomputable def checkFastZ1MaxEntry56 (idx : Nat) : Bool :=
  let mx := fastZ1Max idx
  let chkSc (sc : Nat) : Bool :=
    let chkZ (z : Nat) : Bool :=
      let zsc := Nat.add sc (Nat.shiftLeft z 2)
      Nat.ble zsc 66 &&
      let mz := smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) (Nat.add 2 z)) 6) (Nat.sub zsc 8))
      let w5 := Nat.land (Nat.shiftRight mz 35) 127
      Nat.beq (Nat.land mz 0x7ffffffff) 0 && Nat.beq (Nat.land w5 114) 0 &&
        sel(Nat.beq z 4, Nat.beq (Nat.land w5 1) 0, true)
    chkZ 1 && chkZ 2 && chkZ 3 && chkZ 4
  Nat.ble 8 mx && Nat.ble mx 64 &&
    @Nat.rec (fun _ => Nat -> Bool) (fun _ => true) (fun _ ih k => chkSc (Nat.add k 8) && ih (Nat.add k 1)) (Nat.sub mx 8) 0

noncomputable def checkFastZ1MaxAll56 : Bool :=
  @Nat.rec (fun _ => Nat -> Bool) (fun _ => true) (fun _ ih idx => checkFastZ1MaxEntry56 idx && ih (Nat.add idx 1)) 30 0

theorem fastZ1MaxTbl56_ok : checkFastZ1MaxAll56 = true := by decide +kernel

end Superperm.SmallN.N8Line1Local56
