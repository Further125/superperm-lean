import Superperm.SmallN.N8TriplesBwCore

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8TriplesBw2

open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8TriplesBwCore

theorem bw_31832_852_852_s0 : checkTripleBw15Seam 31832 852 852 0 = true := by decide +kernel

theorem bw_31832_852_852_s2 : checkTripleBw15Seam 31832 852 852 2 = true := by decide +kernel

theorem bw_0_691_691 : checkTripleBw15 0 691 691 = true := by decide +kernel

theorem bw_0_991_991 : checkTripleBw15 0 991 991 = true := by decide +kernel

theorem bw_26070_991_991 : checkTripleBw15 26070 991 991 = true := by decide +kernel

theorem bw_20360_852_852 : checkTripleBw15 20360 852 852 = true := by decide +kernel

theorem bw_20330_691_599 : checkTripleBw15 20330 691 599 = true := by decide +kernel

theorem bw_15878_852_958 : checkTripleBw15 15878 852 958 = true := by decide +kernel

theorem bw_32642_689_991 : checkTripleBw15 32642 689 991 = true := by decide +kernel

end Superperm.SmallN.N8TriplesBw2
