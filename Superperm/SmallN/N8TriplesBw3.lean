import Superperm.SmallN.N8TriplesBwCore
import Superperm.SmallN.N8TriplesBw2

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8TriplesBw3

open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8TriplesBwCore

theorem bw_31832_852_852_s1 : checkTripleBw15Seam 31832 852 852 1 = true := by decide +kernel

theorem bw_31832_852_852_s3 : checkTripleBw15Seam 31832 852 852 3 = true := by decide +kernel

theorem bw_0_852_852 : checkTripleBw15 0 852 852 = true := by decide +kernel

theorem bw_12264_991_991 : checkTripleBw15 12264 991 991 = true := by decide +kernel

theorem bw_32940_691_991 : checkTripleBw15 32940 691 991 = true := by decide +kernel

theorem bw_10800_691_691 : checkTripleBw15 10800 691 691 = true := by decide +kernel

theorem bw_11162_691_991 : checkTripleBw15 11162 691 991 = true := by decide +kernel

theorem bw_23888_852_852 : checkTripleBw15 23888 852 852 = true := by decide +kernel

theorem bw_32642_688_991 : checkTripleBw15 32642 688 991 = true := by decide +kernel

theorem bw_31832_888_852 : checkTripleBw15 31832 888 852 = true := by decide +kernel

end Superperm.SmallN.N8TriplesBw3
