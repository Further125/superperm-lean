/-!
# R9-D01 Helper Module: Cert5

Zero-Mathlib module that performs pure Lean 4 kernel reduction for the optimal
`n = 5` superpermutation (`length = 153`, `5! = 120` distinct permutations) in
~1.9s and minimal RAM (zero `native_decide`, zero axioms, zero `sorry`).
-/

namespace Superperm.Common

/-- Fast boolean duplicate-freeness test on `List Nat` using `Nat.beq`. -/
def checkNodupNat (l acc : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: r => !(acc.any (fun y => Nat.beq x y)) && checkNodupNat r (x :: acc)

/-- Specialized linear-time scanner for `n = 4` (proved equal to `scanValidCodes 4`
in `Superperm.Common.SuperpermCore`). -/
def scan4 : List (Fin 4) → List Nat
  | a :: b :: c :: d :: rest =>
    let nd := !(Nat.beq a.val b.val) && !(Nat.beq a.val c.val) && !(Nat.beq a.val d.val) &&
              !(Nat.beq b.val c.val) && !(Nat.beq b.val d.val) && !(Nat.beq c.val d.val)
    if nd then (((a.val * 4 + b.val) * 4 + c.val) * 4 + d.val) :: scan4 (b :: c :: d :: rest)
    else scan4 (b :: c :: d :: rest)
  | _ => []

/-- Combined kernel check for `n = 4`: `scan4 w` has 24 pairwise distinct codes. -/
def checkScan4 (w : List (Fin 4)) : Bool :=
  let cs := scan4 w
  Nat.beq cs.length 24 && checkNodupNat cs []

/-- Optimal `n = 4` superpermutation of length `33`. -/
def certWord4 : List (Fin 4) :=
  [0, 1, 2, 3, 0, 1, 2, 0, 3, 1, 2, 0, 1, 3, 2, 0, 1, 0, 2, 3, 1, 0, 2, 1, 3, 0, 2, 1, 0, 3, 2, 1, 0]

theorem checkScan4_certWord4 : checkScan4 certWord4 = true := by decide

/-- Specialized linear-time scanner for `n = 5` (proved equal to `scanValidCodes 5`
in `Superperm.Common.SuperpermCore`). -/
def scan5 : List (Fin 5) → List Nat
  | a :: b :: c :: d :: e :: rest =>
    let nd := !(Nat.beq a.val b.val) && !(Nat.beq a.val c.val) && !(Nat.beq a.val d.val) && !(Nat.beq a.val e.val) &&
              !(Nat.beq b.val c.val) && !(Nat.beq b.val d.val) && !(Nat.beq b.val e.val) &&
              !(Nat.beq c.val d.val) && !(Nat.beq c.val e.val) && !(Nat.beq d.val e.val)
    if nd then ((((a.val * 5 + b.val) * 5 + c.val) * 5 + d.val) * 5 + e.val) :: scan5 (b :: c :: d :: e :: rest)
    else scan5 (b :: c :: d :: e :: rest)
  | _ => []

/-- Combined kernel check: `scan5 w` has 120 pairwise distinct codes. -/
def checkScan5 (w : List (Fin 5)) : Bool :=
  let cs := scan5 w
  Nat.beq cs.length 120 && checkNodupNat cs []

/-- Optimal `n = 5` Ashlock–Tillotson superpermutation of length `153`. -/
def certWord5 : List (Fin 5) :=
  [0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 4, 1, 2, 3, 0, 1, 4, 2, 3, 0,
   1, 2, 4, 3, 0, 1, 2, 0, 3, 4, 1, 2, 0, 3, 1, 4, 2, 0, 3, 1,
   2, 4, 0, 3, 1, 2, 0, 4, 3, 1, 2, 0, 1, 3, 4, 2, 0, 1, 3, 2,
   4, 0, 1, 3, 2, 0, 4, 1, 3, 2, 0, 1, 4, 3, 2, 0, 1, 0, 2, 3,
   4, 1, 0, 2, 3, 1, 4, 0, 2, 3, 1, 0, 4, 2, 3, 1, 0, 2, 4, 3,
   1, 0, 2, 1, 3, 4, 0, 2, 1, 3, 0, 4, 2, 1, 3, 0, 2, 4, 1, 3,
   0, 2, 1, 4, 3, 0, 2, 1, 0, 3, 4, 2, 1, 0, 3, 2, 4, 1, 0, 3,
   2, 1, 4, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

set_option maxRecDepth 2000 in
theorem checkScan5_certWord5 : checkScan5 certWord5 = true := by decide

end Superperm.Common
