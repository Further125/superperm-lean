import Superperm.SmallN.N8TriplesBwCore
import Superperm.SmallN.N8TriplesBw0

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8TriplesBw1

open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8TriplesBwCore

theorem bw_15878_852_852 : checkTripleBw15 15878 852 852 = true := by decide +kernel

theorem bw_31832_852_852_s4 : checkTripleBw15Seam 31832 852 852 4 = true := by decide +kernel

theorem bw_9192_691_852 : checkTripleBw15 9192 691 852 = true := by decide +kernel

theorem bw_390_691_691 : checkTripleBw15 390 691 691 = true := by decide +kernel

theorem bw_11190_991_691 : checkTripleBw15 11190 991 691 = true := by decide +kernel

theorem bw_390_691_991 : checkTripleBw15 390 691 991 = true := by decide +kernel

theorem bw_20360_852_991 : checkTripleBw15 20360 852 991 = true := by decide +kernel

theorem bw_32940_691_995 : checkTripleBw15 32940 691 995 = true := by decide +kernel

theorem bw_5552_516_516 : checkTripleBw15 5552 516 516 = true := by decide +kernel

end Superperm.SmallN.N8TriplesBw1
