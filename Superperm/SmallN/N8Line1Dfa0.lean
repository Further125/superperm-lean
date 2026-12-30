import Superperm.SmallN.N8Line1DfaDefs
import Superperm.SmallN.N8Line1LocalK0
import Superperm.SmallN.N8Line1LocalK1

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Dfa0

open Superperm.SmallN.N8Line1Match Superperm.SmallN.N8Line1DfaDefs Superperm.SmallN.N8Line1LocalK0 Superperm.SmallN.N8Line1LocalK1

theorem dfaRoot_ok : dfaWord 0 = 0 ∧ dfaMinSc 0 = 0 := by decide +kernel
def allPats : List MacPat := pats_0 ++ pats_1

noncomputable def checkPatLutList : Nat -> List MacPat -> Bool
  | i, [] => Nat.beq i dfaNPats
  | i, p :: rest =>
    let exp := Nat.lor (Nat.shiftLeft p.msc 53) (Nat.lor (Nat.shiftLeft p.len 48) p.code)
    Nat.beq (patLutProbe i) exp && checkPatLutList (Nat.add i 1) rest

theorem patLut_ok : checkPatLutList 0 allPats = true := by decide +kernel

theorem dfaTrans_ok_0 : checkTransRange 0 1024 = true := by decide +kernel
theorem dfaTrans_ok_1 : checkTransRange 1024 1024 = true := by decide +kernel
theorem dfaTrans_ok_2 : checkTransRange 2048 1024 = true := by decide +kernel
theorem dfaTrans_ok_3 : checkTransRange 3072 1024 = true := by decide +kernel
theorem dfaTrans_ok_4 : checkTransRange 4096 1024 = true := by decide +kernel
theorem dfaTrans_ok_5 : checkTransRange 5120 1024 = true := by decide +kernel
theorem dfaTrans_ok_6 : checkTransRange 6144 1024 = true := by decide +kernel
theorem dfaTrans_ok_7 : checkTransRange 7168 1024 = true := by decide +kernel

theorem dfaMinSc_ok_0 : checkMinScRange 0 1024 = true := by decide +kernel
theorem dfaMinSc_ok_1 : checkMinScRange 1024 1024 = true := by decide +kernel
theorem dfaMinSc_ok_2 : checkMinScRange 2048 1024 = true := by decide +kernel
theorem dfaMinSc_ok_3 : checkMinScRange 3072 1024 = true := by decide +kernel
theorem dfaMinSc_ok_4 : checkMinScRange 4096 1024 = true := by decide +kernel
theorem dfaMinSc_ok_5 : checkMinScRange 5120 1024 = true := by decide +kernel
theorem dfaMinSc_ok_6 : checkMinScRange 6144 1024 = true := by decide +kernel
theorem dfaMinSc_ok_7 : checkMinScRange 7168 1024 = true := by decide +kernel

end Superperm.SmallN.N8Line1Dfa0
