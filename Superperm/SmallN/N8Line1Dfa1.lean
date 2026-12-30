import Superperm.SmallN.N8Line1DfaDefs

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Dfa1

open Superperm.SmallN.N8Line1DfaDefs

theorem dfaTrans_ok_8 : checkTransRange 8192 1024 = true := by decide +kernel
theorem dfaTrans_ok_9 : checkTransRange 9216 1024 = true := by decide +kernel
theorem dfaTrans_ok_10 : checkTransRange 10240 1024 = true := by decide +kernel
theorem dfaTrans_ok_11 : checkTransRange 11264 1024 = true := by decide +kernel
theorem dfaTrans_ok_12 : checkTransRange 12288 1024 = true := by decide +kernel
theorem dfaTrans_ok_13 : checkTransRange 13312 1024 = true := by decide +kernel
theorem dfaTrans_ok_14 : checkTransRange 14336 1024 = true := by decide +kernel
theorem dfaTrans_ok_15 : checkTransRange 15360 1023 = true := by decide +kernel

theorem dfaMinSc_ok_8 : checkMinScRange 8192 1024 = true := by decide +kernel
theorem dfaMinSc_ok_9 : checkMinScRange 9216 1024 = true := by decide +kernel
theorem dfaMinSc_ok_10 : checkMinScRange 10240 1024 = true := by decide +kernel
theorem dfaMinSc_ok_11 : checkMinScRange 11264 1024 = true := by decide +kernel
theorem dfaMinSc_ok_12 : checkMinScRange 12288 1024 = true := by decide +kernel
theorem dfaMinSc_ok_13 : checkMinScRange 13312 1024 = true := by decide +kernel
theorem dfaMinSc_ok_14 : checkMinScRange 14336 1024 = true := by decide +kernel
theorem dfaMinSc_ok_15 : checkMinScRange 15360 1023 = true := by decide +kernel

end Superperm.SmallN.N8Line1Dfa1
