import Superperm.SmallN.N8TriplesBwCore

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8TriplesBw0

open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8TriplesBwCore

theorem triples36_dAcc_le_ok :
    triples36.all (fun t =>
      Nat.ble (N8OverlapCore.hitRecAt t.2.1).dAcc 79 &&
      Nat.ble (N8OverlapCore.hitRecAt t.2.2).dAcc 79 &&
      Nat.blt t.2.1 1184 && Nat.blt t.2.2 1184) = true := by
  decide +kernel

theorem bw_28374_691_691 : checkTripleBw15 28374 691 691 = true := by decide +kernel

theorem bw_31832_852_852_s5 : checkTripleBw15Seam 31832 852 852 5 = true := by decide +kernel

theorem bw_12654_691_991 : checkTripleBw15 12654 691 991 = true := by decide +kernel

theorem bw_12264_991_691 : checkTripleBw15 12264 991 691 = true := by decide +kernel

theorem bw_28374_691_991 : checkTripleBw15 28374 691 991 = true := by decide +kernel

theorem bw_0_691_991 : checkTripleBw15 0 691 991 = true := by decide +kernel

theorem bw_390_991_991 : checkTripleBw15 390 991 991 = true := by decide +kernel

theorem bw_32940_691_994 : checkTripleBw15 32940 691 994 = true := by decide +kernel

end Superperm.SmallN.N8TriplesBw0
