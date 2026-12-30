import Superperm.SmallN.N8Line1Local
import Superperm.SmallN.N8Line1Dict

/-!
# `n = 8` Line 1 Permutation Primitives, Cuckoo Matchers & `lgoMac` Verifier

Pure core Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, zero custom axioms).
-/

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Match

open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Dict

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

/-! ## 1. Packed 24-bit Permutation, Macro Step & History Primitives -/

@[inline] def unseam5 (p : Nat) : Nat :=
  let a := Nat.land p 7
  let b := Nat.land (Nat.shiftRight p 3) 7
  let c := Nat.land (Nat.shiftRight p 6) 7
  Nat.lor (Nat.shiftLeft a 21) (Nat.lor (Nat.shiftLeft b 18)
    (Nat.lor (Nat.shiftLeft c 15) (Nat.land (Nat.shiftRight p 9) 0x7fff)))

@[inline] def inv32Spec (y : Nat) : Nat :=
  let s1 := Nat.land (Nat.shiftRight y 16) 28
  let s2 := Nat.land (Nat.shiftRight y 13) 28
  let s3 := Nat.land (Nat.shiftRight y 10) 28
  let s4 := Nat.land (Nat.shiftRight y 7) 28
  let s5 := Nat.land (Nat.shiftRight y 4) 28
  let s6 := Nat.land (Nat.shiftRight y 1) 28
  let s7 := Nat.land (Nat.shiftLeft y 2) 28
  Nat.add (Nat.shiftLeft 1 s1) (Nat.add (Nat.shiftLeft 2 s2) (Nat.add (Nat.shiftLeft 3 s3)
    (Nat.add (Nat.shiftLeft 4 s4) (Nat.add (Nat.shiftLeft 5 s5) (Nat.add (Nat.shiftLeft 6 s6)
      (Nat.shiftLeft 7 s7))))))

@[inline] def inv32 (y : Nat) : Nat :=
  Nat.add
    (Nat.land (Nat.shiftRight invL1 (Nat.shiftLeft (Nat.land (Nat.shiftRight y 12) 511) 5)) 0xffffffff)
    (Nat.add
      (Nat.land (Nat.shiftRight invL2 (Nat.shiftLeft (Nat.land (Nat.shiftRight y 3) 511) 5)) 0xffffffff)
      (Nat.shiftLeft 7 (Nat.land (Nat.shiftLeft y 2) 28)))

private theorem checkInvLuts_at : ∀ (cnt start k : Nat),
    @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
      (fun _ ih idx =>
        let d1 := Nat.land (Nat.shiftRight idx 6) 7
        let d2 := Nat.land (Nat.shiftRight idx 3) 7
        let d3 := Nat.land idx 7
        let v1 := Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft d1 2)) (Nat.add (Nat.shiftLeft 2 (Nat.shiftLeft d2 2)) (Nat.shiftLeft 3 (Nat.shiftLeft d3 2)))
        let v2 := Nat.add (Nat.shiftLeft 4 (Nat.shiftLeft d1 2)) (Nat.add (Nat.shiftLeft 5 (Nat.shiftLeft d2 2)) (Nat.shiftLeft 6 (Nat.shiftLeft d3 2)))
        let sh := Nat.shiftLeft idx 5
        Nat.beq (Nat.land (Nat.shiftRight invL1 sh) 0xffffffff) v1 &&
        Nat.beq (Nat.land (Nat.shiftRight invL2 sh) 0xffffffff) v2 && ih (Nat.add idx 1))
      cnt start = true →
    start ≤ k → k < start + cnt →
    let d1 := Nat.land (Nat.shiftRight k 6) 7
    let d2 := Nat.land (Nat.shiftRight k 3) 7
    let d3 := Nat.land k 7
    let sh := Nat.shiftLeft k 5
    Nat.land (Nat.shiftRight invL1 sh) 0xffffffff =
      Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft d1 2)) (Nat.add (Nat.shiftLeft 2 (Nat.shiftLeft d2 2)) (Nat.shiftLeft 3 (Nat.shiftLeft d3 2))) ∧
    Nat.land (Nat.shiftRight invL2 sh) 0xffffffff =
      Nat.add (Nat.shiftLeft 4 (Nat.shiftLeft d1 2)) (Nat.add (Nat.shiftLeft 5 (Nat.shiftLeft d2 2)) (Nat.shiftLeft 6 (Nat.shiftLeft d3 2)))
  | 0, _, _, _, h1, h2 => by omega
  | cnt + 1, start, k, h, h1, h2 => by
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    by_cases he : k = start
    · subst he; exact ⟨Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2⟩
    · exact checkInvLuts_at cnt (start + 1) k h.2 (by omega) (by omega)

private theorem inv_digit_sh (y a b c : Nat) (hb : b ≤ 6) (h1 : a + b = c + 2) :
    Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight y a) 511) b) 7) 2 =
      Nat.land (Nat.shiftRight y c) 28 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (((((y >>> a) &&& 511) >>> b) &&& 7) <<< 2).testBit i = ((y >>> c) &&& 28).testBit i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 2
  · have h28 : (28 : Nat).testBit i = false := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hge : ¬ 2 ≤ i := by omega
    simp [hge, h28]
  · by_cases hi5 : i < 5
    · have h2 : i = 2 ∨ i = 3 ∨ i = 4 := by omega
      have h511 : ∀ k < 9, (511 : Nat).testBit k = true := by decide
      have h7 : ∀ k < 3, (7 : Nat).testBit k = true := by decide
      have h28 : ∀ k, k = 2 ∨ k = 3 ∨ k = 4 → (28 : Nat).testBit k = true := by
        intro k hk; rcases hk with rfl | rfl | rfl <;> decide
      have hle : 2 ≤ i := by omega
      have hlt9 : b + (i - 2) < 9 := by omega
      have hlt3 : i - 2 < 3 := by omega
      have heq : a + (b + (i - 2)) = c + i := by omega
      simp [hle, h511 _ hlt9, h7 _ hlt3, h28 i h2, heq]
    · have h7f : (7 : Nat).testBit (i - 2) = false := Nat.testBit_lt_two_pow (show 7 < 2 ^ (i - 2) by
        calc 7 < 2 ^ 3 := by decide
          _ ≤ 2 ^ (i - 2) := Nat.pow_le_pow_right (by omega) (by omega))
      have h28f : (28 : Nat).testBit i = false := Nat.testBit_lt_two_pow (show 28 < 2 ^ i by
        calc 28 < 2 ^ 5 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
      simp [h7f, h28f]

private theorem inv_digit_sh0 (y a c : Nat) (h1 : a = c + 2) :
    Nat.shiftLeft (Nat.land (Nat.land (Nat.shiftRight y a) 511) 7) 2 =
      Nat.land (Nat.shiftRight y c) 28 := by
  have := inv_digit_sh y a 0 c (by omega) (by omega)
  simpa [Nat.shiftRight_zero] using this

theorem inv32_eq_spec (y : Nat) : inv32 y = inv32Spec y := by
  have h1 := (checkInvLuts_at 512 0 (Nat.land (Nat.shiftRight y 12) 511) invLuts_ok (Nat.zero_le _)
    (Nat.lt_succ_of_le (Nat.and_le_right (n := Nat.shiftRight y 12) (m := 511)))).1
  have h2 := (checkInvLuts_at 512 0 (Nat.land (Nat.shiftRight y 3) 511) invLuts_ok (Nat.zero_le _)
    (Nat.lt_succ_of_le (Nat.and_le_right (n := Nat.shiftRight y 3) (m := 511)))).2
  unfold inv32 inv32Spec
  rw [h1, h2]
  rw [inv_digit_sh y 12 6 16 (by omega) (by omega), inv_digit_sh y 12 3 13 (by omega) (by omega),
      inv_digit_sh0 y 12 10 (by omega),
      inv_digit_sh y 3 6 7 (by omega) (by omega), inv_digit_sh y 3 3 4 (by omega) (by omega),
      inv_digit_sh0 y 3 1 (by omega)]
  simp only [Nat.add_eq, Nat.add_assoc]

@[inline] def compose21 (invA yB : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 19) 28)) 7) 18)
  (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 16) 28)) 7) 15)
  (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 13) 28)) 7) 12)
  (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 10) 28)) 7) 9)
  (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 7) 28)) 7) 6)
  (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 4) 28)) 7) 3)
           (Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 1) 28)) 7))))))

@[inline] def compose24 (invA yB : Nat) : Nat :=
  let p0 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 19) 28)) 7
  let p1 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 16) 28)) 7
  let p2 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 13) 28)) 7
  let p3 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 10) 28)) 7
  let p4 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 7) 28)) 7
  let p5 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 4) 28)) 7
  let p6 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftRight yB 1) 28)) 7
  let p7 := Nat.land (Nat.shiftRight invA (Nat.land (Nat.shiftLeft yB 2) 28)) 7
  Nat.add (Nat.shiftLeft p0 21) (Nat.add (Nat.shiftLeft p1 18) (Nat.add (Nat.shiftLeft p2 15)
    (Nat.add (Nat.shiftLeft p3 12) (Nat.add (Nat.shiftLeft p4 9) (Nat.add (Nat.shiftLeft p5 6)
      (Nat.add (Nat.shiftLeft p6 3) p7))))))

@[inline] def stepZ1D2 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 12) 0x3f) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 12) (Nat.land y 0xfff)))
@[inline] def stepZ1D3 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land y 0x7) 18) (Nat.lor (Nat.land y 0x3f000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 9) (Nat.land (Nat.shiftRight y 3) 0x1ff))))
@[inline] def stepZ2D2 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 9) 0x3f) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 12) (Nat.lor (Nat.shiftLeft (Nat.land y 0x1ff) 3) (Nat.land (Nat.shiftRight y 15) 0x7))))
@[inline] def stepZ2D3 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 9) 0x1ff) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 9) (Nat.land y 0x1ff)))
@[inline] def stepZ3D2 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 6) 0x3f) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 12) (Nat.lor (Nat.shiftLeft (Nat.land y 0x3f) 6) (Nat.land (Nat.shiftRight y 12) 0x3f))))
@[inline] def stepZ3D3 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 6) 0x1ff) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 9) (Nat.lor (Nat.shiftLeft (Nat.land y 0x3f) 3) (Nat.land (Nat.shiftRight y 15) 0x7))))
@[inline] def stepZ4D2 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 3) 0x3f) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 12) (Nat.lor (Nat.shiftLeft (Nat.land y 0x7) 9) (Nat.land (Nat.shiftRight y 9) 0x1ff))))
@[inline] def stepZ4D3 (y : Nat) : Nat := Nat.lor (Nat.land y 0xe00000) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 3) 0x1ff) 12) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight y 18) 0x7) 9) (Nat.lor (Nat.shiftLeft (Nat.land y 0x7) 6) (Nat.land (Nat.shiftRight y 12) 0x3f))))

@[inline] def excBlk0 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.shiftRight p 3)
@[inline] def excBlk1 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.lor (Nat.land p 0x1ffff8) (Nat.shiftRight p 21))
@[inline] def excBlk2 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight p 3) 0x7fff) 6) (Nat.shiftRight p 18))
@[inline] def excBlk3 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight p 3) 0xfff) 9) (Nat.shiftRight p 15))
@[inline] def excBlk4 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight p 3) 0x1ff) 12) (Nat.shiftRight p 12))
@[inline] def excBlk5 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight p 3) 0x3f) 15) (Nat.shiftRight p 9))
@[inline] def excBlk6 (p : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land p 0x7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight p 3) 0x7) 18) (Nat.shiftRight p 6))

@[inline] def packMacroEnt (y0 zLim limLast inv0 : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft inv0 32)
    (Nat.lor (Nat.shiftLeft zLim 27) (Nat.lor (Nat.shiftLeft limLast 24) y0))

@[inline] def packSlowEnt (p24 lim invP : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft invP 32)
    (Nat.lor 0x40000000 (Nat.lor (Nat.shiftLeft lim 24) p24))

@[inline] def pushHist (ent hist : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft hist 64) ent

@[inline] def getSlot (hist md : Nat) : Nat :=
  Nat.land (Nat.shiftRight hist (Nat.shiftLeft md 6)) 0xffffffffffffffff

@[inline] noncomputable def getSlowSlot (curLen curHist hist md : Nat) : Nat :=
  sel(Nat.blt md curLen, getSlot curHist md, getSlot hist (Nat.sub md curLen))

@[inline] def appendHist (curLen curHist hist : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft hist (Nat.shiftLeft curLen 6)) curHist

@[inline] def packSlowSt (sc20 dAcc f p01 zrun pz pd s5z started curLen e19 : Nat) : Nat :=
  Nat.lor sc20 (Nat.lor (Nat.shiftLeft dAcc 7) (Nat.lor (Nat.shiftLeft f 16)
    (Nat.lor (Nat.shiftLeft p01 18) (Nat.lor (Nat.shiftLeft zrun 19)
      (Nat.lor (Nat.shiftLeft pz 22) (Nat.lor (Nat.shiftLeft pd 25)
        (Nat.lor (Nat.shiftLeft s5z 28) (Nat.lor (Nat.shiftLeft started 29)
          (Nat.lor (Nat.shiftLeft curLen 30) (Nat.shiftLeft e19 33))))))))))

/-! ## 2. 21-bit Cuckoo Collision Lookups & Soundness -/

@[inline] noncomputable def ctFLookup1 (key21 e k : Nat) : Nat :=
  sel(Nat.beq (Nat.land e 0x1fffff) key21, Nat.shiftRight e 21, k)

noncomputable def ctFLookup (key21 : Nat) : Nat :=
  ctFLookup1 key21 (ctFProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctFM1) 20) 4095))
    (ctFLookup1 key21 (ctFProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctFM2) 20) 4095)) 0x3ffffffffff)

@[inline] noncomputable def matchFastWith (anc ws : Nat) : Nat :=
  let lim6 := Nat.land (Nat.shiftRight anc 24) 63
  sel(Nat.blt (Nat.land ws 63) lim6, Nat.succ (Nat.land (Nat.shiftRight ws 6) 255),
    let w1 := Nat.shiftRight ws 14
    sel(Nat.blt (Nat.land w1 63) lim6, Nat.succ (Nat.land (Nat.shiftRight w1 6) 255),
      let w2 := Nat.shiftRight ws 28
      sel(Nat.blt (Nat.land w2 63) lim6, Nat.succ (Nat.land (Nat.shiftRight w2 6) 255), 0)))

noncomputable def matchFast (anc yB : Nat) : Nat :=
  matchFastWith anc (ctFLookup (compose21 (Nat.shiftRight anc 32) yB))

@[inline] noncomputable def slowCtLookup1 (key21 e k : Nat) : Nat :=
  sel(Nat.beq (Nat.land e 0x1fffff) key21, Nat.shiftRight e 21, k)

noncomputable def slowCtLookup (key21 : Nat) : Nat :=
  slowCtLookup1 key21 (slowCtProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctSM1) 21) 2047))
    (slowCtLookup1 key21 (slowCtProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctSM2) 21) 2047)) 0x7ffffff)

@[inline] noncomputable def matchSlowWith (anc ws : Nat) : Nat :=
  let lim6 := Nat.land (Nat.shiftRight anc 24) 63
  sel(Nat.blt (Nat.land ws 63) lim6, Nat.succ (Nat.land (Nat.shiftRight ws 6) 7),
    let w1 := Nat.shiftRight ws 9
    sel(Nat.blt (Nat.land w1 63) lim6, Nat.succ (Nat.land (Nat.shiftRight w1 6) 7),
      let w2 := Nat.shiftRight ws 18
      sel(Nat.blt (Nat.land w2 63) lim6, Nat.succ (Nat.land (Nat.shiftRight w2 6) 7), 0)))

noncomputable def matchSlow (anc yB : Nat) : Nat :=
  matchSlowWith anc (slowCtLookup (compose21 (Nat.shiftRight anc 32) yB))

/-- Verified fast collision witness between history entry `anc` and `yB` producing `keepMask8 = km`. -/
def EntCollFast (anc yB km : Nat) : Prop :=
  0 < Nat.land (Nat.shiftRight anc 24) 63 ∧
  (compose21 (Nat.shiftRight anc 32) yB = 0 ∨
   ∃ h hb z s,
     h ≤ 5 ∧ hb < 7 ∧ h * 8 + hb < Nat.land (Nat.shiftRight anc 24) 63 ∧
     z ≤ 4 ∧ s < 7 ∧ keepMask8Of z s = km ∧
     rot7 (blkOf (seam5 (stepZPow h pId24)) hb) =
       rot7 (blkOf (seam5 (stepZPow z (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)))) s))

/-- Verified slow collision witness between history entry `anc` and `yB` at step `s`. -/
def EntCollSlow (anc yB s : Nat) : Prop :=
  0 < Nat.land (Nat.shiftRight anc 24) 63 ∧
  (compose21 (Nat.shiftRight anc 32) yB = 0 ∨
   ∃ h hb,
     h ≤ 5 ∧ hb < 7 ∧ h * 8 + hb < Nat.land (Nat.shiftRight anc 24) 63 ∧
     s < 7 ∧
     rot7 (blkOf (seam5 (stepZPow h pId24)) hb) =
       rot7 (blkOf (seam5 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB))) s))

private theorem checkCtFRange_mem : ∀ (cnt start k : Nat),
    checkCtFRange start cnt = true → start ≤ k → k < start + cnt → checkCtFSlot k = true
  | 0, _, _, _, h1, h2 => by omega
  | cnt + 1, start, k, h, h1, h2 => by
    change (checkCtFSlot start && checkCtFRange (Nat.add start 1) cnt) = true at h
    cases hc : checkCtFSlot start with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; rw [Bool.true_and] at h
      by_cases he : k = start
      · subst he; exact hc
      · exact checkCtFRange_mem cnt (start + 1) k h (by omega) (by omega)

theorem checkCtFSlot_all (slot : Nat) (hlt : slot < 4096) : checkCtFSlot slot = true := by
  by_cases h1 : slot < 1024
  · exact checkCtFRange_mem 1024 0 slot ctFLut_ok_0 (by omega) h1
  · by_cases h2 : slot < 2048
    · exact checkCtFRange_mem 1024 1024 slot ctFLut_ok_1 (by omega) h2
    · by_cases h3 : slot < 3072
      · exact checkCtFRange_mem 1024 2048 slot ctFLut_ok_2 (by omega) h3
      · exact checkCtFRange_mem 1024 3072 slot ctFLut_ok_3 (by omega) hlt

private theorem checkSlowCtRange_mem : ∀ (cnt start k : Nat),
    checkSlowCtRange start cnt = true → start ≤ k → k < start + cnt → checkSlowCtSlot k = true
  | 0, _, _, _, h1, h2 => by omega
  | cnt + 1, start, k, h, h1, h2 => by
    change (checkSlowCtSlot start && checkSlowCtRange (Nat.add start 1) cnt) = true at h
    cases hc : checkSlowCtSlot start with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; rw [Bool.true_and] at h
      by_cases he : k = start
      · subst he; exact hc
      · exact checkSlowCtRange_mem cnt (start + 1) k h (by omega) (by omega)

theorem checkSlowCtSlot_all (slot : Nat) (hlt : slot < 2048) : checkSlowCtSlot slot = true := by
  by_cases h1 : slot < 1024
  · exact checkSlowCtRange_mem 1024 0 slot slowCtLut_ok_0 (by omega) h1
  · exact checkSlowCtRange_mem 1024 1024 slot slowCtLut_ok_1 (by omega) hlt

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro he; subst he; rw [Nat.beq_refl] at h; cases h

private theorem land_lt_mask (x m : Nat) : Nat.land x m < m + 1 :=
  Nat.lt_succ_of_le (Nat.and_le_right (n := x) (m := m))

private theorem checkCtFSlot_wits (slot key21 : Nat) (hlt : slot < 4096) (hk0 : key21 ≠ 0)
    (hm : Nat.beq (Nat.land (ctFProbe slot) 0x1fffff) key21 = true) :
    let ws := Nat.shiftRight (ctFProbe slot) 21
    checkFastWit14 (restoreP7 key21) (Nat.land ws 0x3fff) = true ∧
    checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 14) 0x3fff) = true ∧
    checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 28) 0x3fff) = true := by
  have hs := checkCtFSlot_all slot hlt
  unfold checkCtFSlot at hs
  generalize ctFProbe slot = e at hs hm ⊢
  dsimp only at hs ⊢; rw [cond_rec] at hs
  cases he : Nat.beq e 0 with
  | true =>
    have he0 : e = 0 := Nat.eq_of_beq_eq_true he
    subst he0
    have : (0 : Nat) = key21 := Nat.eq_of_beq_eq_true hm
    exact absurd this.symm hk0
  | false =>
    rw [he] at hs; dsimp only [Bool.cond_false] at hs
    have hk : Nat.land e 0x1fffff = key21 := Nat.eq_of_beq_eq_true hm
    rw [hk] at hs
    simp only [Bool.and_eq_true] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2⟩

private theorem ctFLookup1_wits (key21 e k : Nat)
    (he : Nat.beq (Nat.land e 0x1fffff) key21 = true →
      checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight e 21) 0x3fff) = true ∧
      checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight (Nat.shiftRight e 21) 14) 0x3fff) = true ∧
      checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight (Nat.shiftRight e 21) 28) 0x3fff) = true)
    (hk : checkFastWit14 (restoreP7 key21) (Nat.land k 0x3fff) = true ∧
      checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight k 14) 0x3fff) = true ∧
      checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight k 28) 0x3fff) = true) :
    let ws := ctFLookup1 key21 e k
    checkFastWit14 (restoreP7 key21) (Nat.land ws 0x3fff) = true ∧
    checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 14) 0x3fff) = true ∧
    checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 28) 0x3fff) = true := by
  unfold ctFLookup1; dsimp only; rw [cond_rec]
  cases hm : Nat.beq (Nat.land e 0x1fffff) key21 with
  | true => exact he hm
  | false => dsimp only [Bool.cond_false]; exact hk

private theorem ctFLookup_wits (key21 : Nat) (hk0 : key21 ≠ 0) :
    let ws := ctFLookup key21
    checkFastWit14 (restoreP7 key21) (Nat.land ws 0x3fff) = true ∧
    checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 14) 0x3fff) = true ∧
    checkFastWit14 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 28) 0x3fff) = true :=
  ctFLookup1_wits key21
    (ctFProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctFM1) 20) 4095))
    (ctFLookup1 key21 (ctFProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctFM2) 20) 4095)) 0x3ffffffffff)
    (checkCtFSlot_wits _ key21 (land_lt_mask _ 4095) hk0)
    (ctFLookup1_wits key21
      (ctFProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctFM2) 20) 4095))
      0x3ffffffffff
      (checkCtFSlot_wits _ key21 (land_lt_mask _ 4095) hk0)
      ⟨rfl, rfl, rfl⟩)

private theorem checkSlowCtSlot_wits (slot key21 : Nat) (hlt : slot < 2048) (hk0 : key21 ≠ 0)
    (hm : Nat.beq (Nat.land (slowCtProbe slot) 0x1fffff) key21 = true) :
    let ws := Nat.shiftRight (slowCtProbe slot) 21
    checkSlowWit9 (restoreP7 key21) (Nat.land ws 0x1ff) = true ∧
    checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 9) 0x1ff) = true ∧
    checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 18) 0x1ff) = true := by
  have hs := checkSlowCtSlot_all slot hlt
  unfold checkSlowCtSlot at hs
  generalize slowCtProbe slot = e at hs hm ⊢
  dsimp only at hs ⊢; rw [cond_rec] at hs
  cases he : Nat.beq e 0 with
  | true =>
    have he0 : e = 0 := Nat.eq_of_beq_eq_true he
    subst he0
    have : (0 : Nat) = key21 := Nat.eq_of_beq_eq_true hm
    exact absurd this.symm hk0
  | false =>
    rw [he] at hs; dsimp only [Bool.cond_false] at hs
    have hk : Nat.land e 0x1fffff = key21 := Nat.eq_of_beq_eq_true hm
    rw [hk] at hs
    simp only [Bool.and_eq_true] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2⟩

private theorem slowCtLookup1_wits (key21 e k : Nat)
    (he : Nat.beq (Nat.land e 0x1fffff) key21 = true →
      checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight e 21) 0x1ff) = true ∧
      checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight (Nat.shiftRight e 21) 9) 0x1ff) = true ∧
      checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight (Nat.shiftRight e 21) 18) 0x1ff) = true)
    (hk : checkSlowWit9 (restoreP7 key21) (Nat.land k 0x1ff) = true ∧
      checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight k 9) 0x1ff) = true ∧
      checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight k 18) 0x1ff) = true) :
    let ws := slowCtLookup1 key21 e k
    checkSlowWit9 (restoreP7 key21) (Nat.land ws 0x1ff) = true ∧
    checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 9) 0x1ff) = true ∧
    checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 18) 0x1ff) = true := by
  unfold slowCtLookup1; dsimp only; rw [cond_rec]
  cases hm : Nat.beq (Nat.land e 0x1fffff) key21 with
  | true => exact he hm
  | false => dsimp only [Bool.cond_false]; exact hk

private theorem slowCtLookup_wits (key21 : Nat) (hk0 : key21 ≠ 0) :
    let ws := slowCtLookup key21
    checkSlowWit9 (restoreP7 key21) (Nat.land ws 0x1ff) = true ∧
    checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 9) 0x1ff) = true ∧
    checkSlowWit9 (restoreP7 key21) (Nat.land (Nat.shiftRight ws 18) 0x1ff) = true :=
  slowCtLookup1_wits key21
    (slowCtProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctSM1) 21) 2047))
    (slowCtLookup1 key21 (slowCtProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctSM2) 21) 2047)) 0x7ffffff)
    (checkSlowCtSlot_wits _ key21 (land_lt_mask _ 2047) hk0)
    (slowCtLookup1_wits key21
      (slowCtProbe (Nat.land (Nat.shiftRight (Nat.mul key21 ctSM2) 21) 2047))
      0x7ffffff
      (checkSlowCtSlot_wits _ key21 (land_lt_mask _ 2047) hk0)
      ⟨rfl, rfl, rfl⟩)

private theorem land_63_split (x : Nat) :
    Nat.shiftRight (Nat.land x 63) 3 * 8 + Nat.land (Nat.land x 63) 7 = Nat.land x 63 := by
  have h1 : Nat.shiftRight (Nat.land x 63) 3 = Nat.land x 63 / 8 := Nat.shiftRight_eq_div_pow _ 3
  have h2 : Nat.land (Nat.land x 63) 7 = Nat.land x 63 % 8 := Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [h1, h2]; omega

private theorem land_63_of_land_mask (w m : Nat) (h63 : Nat.land m 63 = 63) :
    Nat.land (Nat.land w m) 63 = Nat.land w 63 := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((w &&& m) &&& 63).testBit i = (w &&& 63).testBit i
  simp only [Nat.testBit_and]
  have hm : (m &&& 63).testBit i = (63 : Nat).testBit i := congrArg (fun n => n.testBit i) h63
  rw [Nat.testBit_and] at hm
  cases h6 : (63 : Nat).testBit i <;> simp_all

private theorem shiftRight6_land_mask (w m k : Nat)
    (hmk : Nat.land (Nat.shiftRight m 6) k = k) :
    Nat.land (Nat.shiftRight (Nat.land w m) 6) k = Nat.land (Nat.shiftRight w 6) k := by
  apply Nat.eq_of_testBit_eq; intro i
  change (((w &&& m) >>> 6) &&& k).testBit i = ((w >>> 6) &&& k).testBit i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  have hm : ((m >>> 6) &&& k).testBit i = k.testBit i := congrArg (fun n => n.testBit i) hmk
  rw [Nat.testBit_and, Nat.testBit_shiftRight] at hm
  cases hk : k.testBit i <;> simp_all

private theorem findFastWitZS_elim (p target km : Nat) (h : findFastWitZS p target km = true) :
    ∃ z s, z ≤ 4 ∧ s < 7 ∧ keepMask8Of z s = km ∧
      rot7 (blkOf (seam5 (stepZPow z p)) s) = target := by
  unfold findFastWitZS at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((hz0 | hz1) | hz2) | hz3) | hz4
  · rcases hz0 with (((((hs | hs) | hs) | hs) | hs) | hs) | hs <;>
      exact ⟨0, _, by omega, by omega, Nat.eq_of_beq_eq_true hs.1, Nat.eq_of_beq_eq_true hs.2⟩
  · rcases hz1 with (((((hs | hs) | hs) | hs) | hs) | hs) | hs <;>
      exact ⟨1, _, by omega, by omega, Nat.eq_of_beq_eq_true hs.1, Nat.eq_of_beq_eq_true hs.2⟩
  · rcases hz2 with (((((hs | hs) | hs) | hs) | hs) | hs) | hs <;>
      exact ⟨2, _, by omega, by omega, Nat.eq_of_beq_eq_true hs.1, Nat.eq_of_beq_eq_true hs.2⟩
  · rcases hz3 with (((((hs | hs) | hs) | hs) | hs) | hs) | hs <;>
      exact ⟨3, _, by omega, by omega, Nat.eq_of_beq_eq_true hs.1, Nat.eq_of_beq_eq_true hs.2⟩
  · rcases hz4 with (((((hs | hs) | hs) | hs) | hs) | hs) | hs <;>
      exact ⟨4, _, by omega, by omega, Nat.eq_of_beq_eq_true hs.1, Nat.eq_of_beq_eq_true hs.2⟩

private theorem checkFastWit14_elim (anc yB w : Nat)
    (hw : checkFastWit14 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land w 0x3fff) = true)
    (hlt : Nat.blt (Nat.land w 63) (Nat.land (Nat.shiftRight anc 24) 63) = true) :
    EntCollFast anc yB (Nat.land (Nat.shiftRight w 6) 255) := by
  have hlt' : Nat.land w 63 < Nat.land (Nat.shiftRight anc 24) 63 := Nat.le_of_ble_eq_true hlt
  refine ⟨by omega, Or.inr ?_⟩
  have hlim6 : Nat.land (Nat.shiftRight anc 24) 63 < 64 := land_lt_mask _ 63
  have hne63 : Nat.beq (Nat.land (Nat.land w 0x3fff) 63) 63 = false := by
    rw [land_63_of_land_mask w 0x3fff rfl]
    exact beq_false_of_ne (by omega)
  unfold checkFastWit14 at hw; dsimp only at hw; rw [cond_rec, hne63] at hw
  dsimp only [Bool.cond_false] at hw
  simp only [Bool.and_eq_true] at hw
  rw [land_63_of_land_mask w 0x3fff rfl] at hw
  rw [shiftRight6_land_mask w 0x3fff 255 rfl] at hw
  rcases findFastWitZS_elim _ _ _ hw.2 with ⟨z, s, hz, hs, hkm, heq⟩
  refine ⟨Nat.shiftRight (Nat.land w 63) 3, Nat.land (Nat.land w 63) 7, z, s,
    Nat.le_of_ble_eq_true hw.1.1, Nat.le_of_ble_eq_true hw.1.2, ?_, hz, hs, hkm, heq.symm⟩
  rw [land_63_split]; exact hlt'

private theorem matchFastWith_lim_pos (anc ws : Nat) (h : matchFastWith anc ws ≠ 0) :
    0 < Nat.land (Nat.shiftRight anc 24) 63 := by
  unfold matchFastWith at h; dsimp only at h; rw [cond_rec] at h
  cases hc0 : Nat.blt (Nat.land ws 63) (Nat.land (Nat.shiftRight anc 24) 63) with
  | true => have := Nat.le_of_ble_eq_true hc0; omega
  | false =>
    rw [hc0] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases hc1 : Nat.blt (Nat.land (Nat.shiftRight ws 14) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
    | true => have := Nat.le_of_ble_eq_true hc1; omega
    | false =>
      rw [hc1] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
      cases hc2 : Nat.blt (Nat.land (Nat.shiftRight ws 28) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
      | true => have := Nat.le_of_ble_eq_true hc2; omega
      | false => rw [hc2] at h; exact absurd rfl h

private theorem matchFastWith_sound (anc yB ws : Nat)
    (hw0 : checkFastWit14 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land ws 0x3fff) = true)
    (hw1 : checkFastWit14 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land (Nat.shiftRight ws 14) 0x3fff) = true)
    (hw2 : checkFastWit14 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land (Nat.shiftRight ws 28) 0x3fff) = true)
    (h : matchFastWith anc ws ≠ 0) :
    EntCollFast anc yB (Nat.pred (matchFastWith anc ws)) := by
  unfold matchFastWith at h ⊢; dsimp only at h ⊢; rw [cond_rec] at h ⊢
  cases hc0 : Nat.blt (Nat.land ws 63) (Nat.land (Nat.shiftRight anc 24) 63) with
  | true => dsimp only [Bool.cond_true, Nat.pred_succ]; exact checkFastWit14_elim anc yB ws hw0 hc0
  | false =>
    rw [hc0] at h; dsimp only [Bool.cond_false] at h ⊢; rw [cond_rec] at h ⊢
    cases hc1 : Nat.blt (Nat.land (Nat.shiftRight ws 14) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
    | true => dsimp only [Bool.cond_true, Nat.pred_succ]; exact checkFastWit14_elim anc yB (Nat.shiftRight ws 14) hw1 hc1
    | false =>
      rw [hc1] at h; dsimp only [Bool.cond_false] at h ⊢; rw [cond_rec] at h ⊢
      cases hc2 : Nat.blt (Nat.land (Nat.shiftRight ws 28) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
      | true => dsimp only [Bool.cond_true, Nat.pred_succ]; exact checkFastWit14_elim anc yB (Nat.shiftRight ws 28) hw2 hc2
      | false => rw [hc2] at h; exact absurd rfl h

theorem matchFast_sound (anc yB : Nat) (h : matchFast anc yB ≠ 0) :
    EntCollFast anc yB (Nat.pred (matchFast anc yB)) := by
  by_cases hk0 : compose21 (Nat.shiftRight anc 32) yB = 0
  · exact ⟨matchFastWith_lim_pos anc _ h, Or.inl hk0⟩
  · have ⟨hw0, hw1, hw2⟩ := ctFLookup_wits (compose21 (Nat.shiftRight anc 32) yB) hk0
    exact matchFastWith_sound anc yB _ hw0 hw1 hw2 h

private theorem checkSlowWit9_elim (anc yB w : Nat)
    (hw : checkSlowWit9 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land w 0x1ff) = true)
    (hlt : Nat.blt (Nat.land w 63) (Nat.land (Nat.shiftRight anc 24) 63) = true) :
    EntCollSlow anc yB (Nat.land (Nat.shiftRight w 6) 7) := by
  have hlt' : Nat.land w 63 < Nat.land (Nat.shiftRight anc 24) 63 := Nat.le_of_ble_eq_true hlt
  refine ⟨by omega, Or.inr ?_⟩
  have hlim6 : Nat.land (Nat.shiftRight anc 24) 63 < 64 := land_lt_mask _ 63
  have hne63 : Nat.beq (Nat.land (Nat.land w 0x1ff) 63) 63 = false := by
    rw [land_63_of_land_mask w 0x1ff rfl]
    exact beq_false_of_ne (by omega)
  unfold checkSlowWit9 at hw; dsimp only at hw; rw [cond_rec, hne63] at hw
  dsimp only [Bool.cond_false] at hw
  simp only [Bool.and_eq_true] at hw
  rw [land_63_of_land_mask w 0x1ff rfl] at hw
  rw [shiftRight6_land_mask w 0x1ff 7 rfl] at hw
  refine ⟨Nat.shiftRight (Nat.land w 63) 3, Nat.land (Nat.land w 63) 7,
    Nat.le_of_ble_eq_true hw.1.1.1, Nat.le_of_ble_eq_true hw.1.1.2, ?_,
    Nat.le_of_ble_eq_true hw.1.2, Nat.eq_of_beq_eq_true hw.2⟩
  rw [land_63_split]; exact hlt'

private theorem matchSlowWith_lim_pos (anc ws : Nat) (h : matchSlowWith anc ws ≠ 0) :
    0 < Nat.land (Nat.shiftRight anc 24) 63 := by
  unfold matchSlowWith at h; dsimp only at h; rw [cond_rec] at h
  cases hc0 : Nat.blt (Nat.land ws 63) (Nat.land (Nat.shiftRight anc 24) 63) with
  | true => have := Nat.le_of_ble_eq_true hc0; omega
  | false =>
    rw [hc0] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases hc1 : Nat.blt (Nat.land (Nat.shiftRight ws 9) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
    | true => have := Nat.le_of_ble_eq_true hc1; omega
    | false =>
      rw [hc1] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
      cases hc2 : Nat.blt (Nat.land (Nat.shiftRight ws 18) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
      | true => have := Nat.le_of_ble_eq_true hc2; omega
      | false => rw [hc2] at h; exact absurd rfl h

private theorem matchSlowWith_sound (anc yB ws : Nat)
    (hw0 : checkSlowWit9 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land ws 0x1ff) = true)
    (hw1 : checkSlowWit9 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land (Nat.shiftRight ws 9) 0x1ff) = true)
    (hw2 : checkSlowWit9 (restoreP7 (compose21 (Nat.shiftRight anc 32) yB)) (Nat.land (Nat.shiftRight ws 18) 0x1ff) = true)
    (h : matchSlowWith anc ws ≠ 0) :
    EntCollSlow anc yB (Nat.pred (matchSlowWith anc ws)) := by
  unfold matchSlowWith at h ⊢; dsimp only at h ⊢; rw [cond_rec] at h ⊢
  cases hc0 : Nat.blt (Nat.land ws 63) (Nat.land (Nat.shiftRight anc 24) 63) with
  | true => dsimp only [Bool.cond_true, Nat.pred_succ]; exact checkSlowWit9_elim anc yB ws hw0 hc0
  | false =>
    rw [hc0] at h; dsimp only [Bool.cond_false] at h ⊢; rw [cond_rec] at h ⊢
    cases hc1 : Nat.blt (Nat.land (Nat.shiftRight ws 9) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
    | true => dsimp only [Bool.cond_true, Nat.pred_succ]; exact checkSlowWit9_elim anc yB (Nat.shiftRight ws 9) hw1 hc1
    | false =>
      rw [hc1] at h; dsimp only [Bool.cond_false] at h ⊢; rw [cond_rec] at h ⊢
      cases hc2 : Nat.blt (Nat.land (Nat.shiftRight ws 18) 63) (Nat.land (Nat.shiftRight anc 24) 63) with
      | true => dsimp only [Bool.cond_true, Nat.pred_succ]; exact checkSlowWit9_elim anc yB (Nat.shiftRight ws 18) hw2 hc2
      | false => rw [hc2] at h; exact absurd rfl h

theorem matchSlow_sound (anc yB : Nat) (h : matchSlow anc yB ≠ 0) :
    EntCollSlow anc yB (Nat.pred (matchSlow anc yB)) := by
  by_cases hk0 : compose21 (Nat.shiftRight anc 32) yB = 0
  · exact ⟨matchSlowWith_lim_pos anc _ h, Or.inl hk0⟩
  · have ⟨hw0, hw1, hw2⟩ := slowCtLookup_wits (compose21 (Nat.shiftRight anc 32) yB) hk0
    exact matchSlowWith_sound anc yB _ hw0 hw1 hw2 h

/-! ## 3. Macro-Step Pattern Verifier (`chkMac` / `checkMacPat`) & Soundness -/

structure MacPat where
  len    : Nat
  code   : Nat
  msc    : Nat
  stream : Nat

def yMacStart : Nat := 0o76501234

@[inline] def macStep1 (sym y hist : Nat) : Nat × Nat :=
  let invSh := Nat.shiftLeft (inv32 y) 32
  match sym with
  | 0 => (stepZ1D2 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xd000000 y)))
  | 1 => (stepZ1D3 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xc000000 y)))
  | 2 => (stepZ2D2 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x15000000 y)))
  | 3 => (stepZ2D3 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x14000000 y)))
  | 4 => (stepZ3D2 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1d000000 y)))
  | 5 => (stepZ3D3 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1c000000 y)))
  | 6 => (stepZ4D2 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x25000000 y)))
  | _ => (stepZ4D3 y, Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x24000000 y)))

def buildMacPat : Nat → Nat → Nat × Nat
  | 0, _ => (yMacStart, 0)
  | len + 1, code =>
    let prev := buildMacPat len (Nat.shiftRight code 3)
    macStep1 (Nat.land code 7) prev.1 prev.2

abbrev MacFn := Nat → Nat → Nat → Nat → Nat

noncomputable def mGo12 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 448 (Nat.sub sc20 10)) (stepZ1D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xd000000 y))) s
noncomputable def mGo13 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 512 (Nat.sub sc20 19)) (stepZ1D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xc000000 y))) s
noncomputable def mGo22 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 832 (Nat.sub sc20 6)) (stepZ2D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x15000000 y))) s
noncomputable def mGo23 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 896 (Nat.sub sc20 15)) (stepZ2D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x14000000 y))) s
noncomputable def mGo32 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 1216 (Nat.sub sc20 2)) (stepZ3D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1d000000 y))) s
noncomputable def mGo33 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 1280 (Nat.sub sc20 11)) (stepZ3D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1c000000 y))) s
noncomputable def mGo42 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 1600 (Nat.add sc20 2)) (stepZ4D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x25000000 y))) s
noncomputable def mGo43 (go : MacFn) (sc20 invSh y hist s : Nat) : Nat :=
  go (Nat.add 1664 (Nat.sub sc20 7)) (stepZ4D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x24000000 y))) s

noncomputable def mChD2 (go : MacFn) (m8 sc20 invSh y hist s : Nat) : Nat :=
  let s1 := sel(Nat.beq (Nat.land m8 1) 0, s, mGo12 go sc20 invSh y hist s)
  sel(Nat.beq s1 0, 0,
  let s2 := sel(Nat.beq (Nat.land m8 2) 0, s1, mGo22 go sc20 invSh y hist s1)
  sel(Nat.beq s2 0, 0,
  let s3 := sel(Nat.beq (Nat.land m8 4) 0, s2, mGo32 go sc20 invSh y hist s2)
  sel(Nat.beq s3 0, 0,
  sel(Nat.beq (Nat.land m8 8) 0, s3, mGo42 go sc20 invSh y hist s3))))

noncomputable def mCh34 (go : MacFn) (m8 sc20 invSh y hist s : Nat) : Nat :=
  let s5 := sel(Nat.beq (Nat.land m8 4) 0, s, mGo32 go sc20 invSh y hist s)
  sel(Nat.beq s5 0, 0,
  let s6 := sel(Nat.beq (Nat.land m8 64) 0, s5, mGo33 go sc20 invSh y hist s5)
  sel(Nat.beq s6 0, 0,
  let s7 := sel(Nat.beq (Nat.land m8 8) 0, s6, mGo42 go sc20 invSh y hist s6)
  sel(Nat.beq s7 0, 0,
  sel(Nat.beq (Nat.land m8 128) 0, s7, mGo43 go sc20 invSh y hist s7))))

noncomputable def mCh12 (go : MacFn) (m8 sc20 invSh y hist s : Nat) : Nat :=
  let s1 := sel(Nat.beq (Nat.land m8 1) 0, s, mGo12 go sc20 invSh y hist s)
  sel(Nat.beq s1 0, 0,
  let s2 := sel(Nat.beq (Nat.land m8 16) 0, s1, mGo13 go sc20 invSh y hist s1)
  sel(Nat.beq s2 0, 0,
  let s3 := sel(Nat.beq (Nat.land m8 2) 0, s2, mGo22 go sc20 invSh y hist s2)
  sel(Nat.beq s3 0, 0,
  sel(Nat.beq (Nat.land m8 32) 0, s3, mGo23 go sc20 invSh y hist s3))))

noncomputable def mChildren (go : MacFn) (m8 sc20 y hist s : Nat) : Nat :=
  let invSh := Nat.shiftLeft (inv32 y) 32
  sel(Nat.beq m8 8, mGo42 go sc20 invSh y hist s,
  sel(Nat.blt m8 16,
    sel(Nat.beq m8 12,
      let s1 := mGo32 go sc20 invSh y hist s
      sel(Nat.beq s1 0, 0, mGo42 go sc20 invSh y hist s1),
      mChD2 go m8 sc20 invSh y hist s),
    sel(Nat.beq (Nat.land m8 0x33) 0,
      mCh34 go m8 sc20 invSh y hist s,
      let s1 := mCh12 go m8 sc20 invSh y hist s
      sel(Nat.beq s1 0, 0, mCh34 go m8 sc20 invSh y hist s1))))

noncomputable def mCollBody (go : MacFn) (m8 sc20 y hist s1 mr : Nat) : Nat :=
  sel(Nat.beq mr 0, 0,
    let m8' := Nat.land m8 (Nat.pred mr)
    sel(Nat.beq m8' 0, s1, mChildren go m8' sc20 y hist s1))

noncomputable def mColl (go : MacFn) (m8 sc20 y hist s : Nat) : Nat :=
  let he := Nat.land (Nat.shiftRight mdFastHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s 1) 1023) 4)) 4095
  mCollBody go m8 sc20 y hist (Nat.shiftRight s (Nat.land he 15)) (matchFast (getSlot hist (Nat.shiftRight he 4)) y)

noncomputable def mStepCore (go : MacFn) (m8 sc20 y hist s : Nat) : Nat :=
  sel(Nat.beq m8 0, s,
    sel(Nat.beq (Nat.land s 1) 0,
      mChildren go m8 sc20 y hist (Nat.shiftRight s 1),
      mColl go m8 sc20 y hist s))

noncomputable def mStepBody (go : MacFn) (st y hist s : Nat) : Nat :=
  let sc20 := Nat.land st 63
  sel(Nat.blt sc20 (fastMax (Nat.shiftRight st 6)),
    mStepCore go (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft st 3)) 255) sc20 y hist s,
    0)

noncomputable def chkMac (fuel : Nat) : MacFn :=
  @Nat.rec (fun _ => MacFn) (fun _ _ _ _ => 0) (fun _ ih => mStepBody ih) fuel

noncomputable def checkMacPat (fuel : Nat) (p : MacPat) : Bool :=
  let lsym := Nat.land p.code 7
  let lz := Nat.add (Nat.shiftRight lsym 1) 1
  let ld := Nat.add (Nat.land lsym 1) 2
  let idx := Nat.add (Nat.mul 6 lz) (Nat.sub ld 1)
  let yh := buildMacPat p.len p.code
  Nat.blt 0 p.len && Nat.blt 0 p.msc &&
    Nat.beq (chkMac fuel (Nat.lor (Nat.shiftLeft idx 6) (Nat.sub p.msc 1)) yh.1 yh.2 p.stream) 1

def SafeMacChild (P : Nat → Nat → Nat → Prop) (sc20 y hist z d : Nat) : Prop :=
  let invSh := Nat.shiftLeft (inv32 y) 32
  match z, d with
  | 1, 2 => P (Nat.add 448 (Nat.sub sc20 10)) (stepZ1D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xd000000 y)))
  | 1, 3 => P (Nat.add 512 (Nat.sub sc20 19)) (stepZ1D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xc000000 y)))
  | 2, 2 => P (Nat.add 832 (Nat.sub sc20 6)) (stepZ2D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x15000000 y)))
  | 2, 3 => P (Nat.add 896 (Nat.sub sc20 15)) (stepZ2D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x14000000 y)))
  | 3, 2 => P (Nat.add 1216 (Nat.sub sc20 2)) (stepZ3D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1d000000 y)))
  | 3, 3 => P (Nat.add 1280 (Nat.sub sc20 11)) (stepZ3D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1c000000 y)))
  | 4, 2 => P (Nat.add 1600 (Nat.add sc20 2)) (stepZ4D2 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x25000000 y)))
  | 4, 3 => P (Nat.add 1664 (Nat.sub sc20 7)) (stepZ4D3 y) (Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x24000000 y)))
  | _, _ => True

def SafeMacMask (P : Nat → Nat → Nat → Prop) (m8 sc20 y hist : Nat) : Prop :=
  (Nat.land m8 1 ≠ 0 → SafeMacChild P sc20 y hist 1 2) ∧
  (Nat.land m8 16 ≠ 0 → SafeMacChild P sc20 y hist 1 3) ∧
  (Nat.land m8 2 ≠ 0 → SafeMacChild P sc20 y hist 2 2) ∧
  (Nat.land m8 32 ≠ 0 → SafeMacChild P sc20 y hist 2 3) ∧
  (Nat.land m8 4 ≠ 0 → SafeMacChild P sc20 y hist 3 2) ∧
  (Nat.land m8 64 ≠ 0 → SafeMacChild P sc20 y hist 3 3) ∧
  (Nat.land m8 8 ≠ 0 → SafeMacChild P sc20 y hist 4 2) ∧
  (Nat.land m8 128 ≠ 0 → SafeMacChild P sc20 y hist 4 3)

def SafeMac : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => False
  | fuel + 1, st, y, hist =>
    let sc20 := Nat.land st 63
    let idx := Nat.shiftRight st 6
    let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft st 3)) 255
    sc20 < fastMax idx ∧
    (m8 = 0 ∨
     SafeMacMask (SafeMac fuel) m8 sc20 y hist ∨
     ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeMacMask (SafeMac fuel) (Nat.land m8 km) sc20 y hist)

def SafeMacPat (fuel : Nat) (p : MacPat) : Prop :=
  let lsym := Nat.land p.code 7
  let lz := Nat.add (Nat.shiftRight lsym 1) 1
  let ld := Nat.add (Nat.land lsym 1) 2
  let idx := Nat.add (Nat.mul 6 lz) (Nat.sub ld 1)
  let yh := buildMacPat p.len p.code
  0 < p.len ∧ 0 < p.msc ∧
    SafeMac fuel (Nat.lor (Nat.shiftLeft idx 6) (Nat.sub p.msc 1)) yh.1 yh.2

private theorem m_seq_step {f : Nat → Nat} {P : Prop} {s : Nat} {c : Bool}
    (hf : ∀ x, f x ≠ 0 → P) (hne : sel(c, s, f s) ≠ 0) : c = false → P := by
  intro hc; rw [cond_rec, hc] at hne; exact hf s hne

private theorem m_guard {r k : Nat} (h : sel(Nat.beq r 0, 0, k) ≠ 0) : r ≠ 0 ∧ k ≠ 0 := by
  rw [cond_rec] at h
  cases hr : Nat.beq r 0 with
  | true => rw [hr] at h; exact absurd rfl h
  | false => rw [hr] at h; exact ⟨ne_of_beq_false hr, h⟩

private theorem m8_eq_8_bits (m8 : Nat) (h : m8 = 8) :
    Nat.land m8 1 = 0 ∧ Nat.land m8 16 = 0 ∧ Nat.land m8 2 = 0 ∧ Nat.land m8 32 = 0 ∧
    Nat.land m8 4 = 0 ∧ Nat.land m8 64 = 0 ∧ Nat.land m8 128 = 0 := by subst h; decide

private theorem m8_eq_12_bits (m8 : Nat) (h : m8 = 12) :
    Nat.land m8 1 = 0 ∧ Nat.land m8 16 = 0 ∧ Nat.land m8 2 = 0 ∧ Nat.land m8 32 = 0 ∧
    Nat.land m8 64 = 0 ∧ Nat.land m8 128 = 0 := by subst h; decide

private theorem m8_lt_16_hi (m8 : Nat) (h : m8 < 16) :
    Nat.land m8 16 = 0 ∧ Nat.land m8 32 = 0 ∧ Nat.land m8 64 = 0 ∧ Nat.land m8 128 = 0 := by
  have : ∀ k < 16, Nat.land k 16 = 0 ∧ Nat.land k 32 = 0 ∧ Nat.land k 64 = 0 ∧ Nat.land k 128 = 0 := by decide
  exact this m8 h

private theorem m8_land_33_zero (m8 : Nat) (h : Nat.land m8 0x33 = 0) :
    Nat.land m8 1 = 0 ∧ Nat.land m8 16 = 0 ∧ Nat.land m8 2 = 0 ∧ Nat.land m8 32 = 0 := by
  have step : ∀ b, Nat.land b 0x33 = b → Nat.land m8 b = 0 := fun b hbb => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    change (m8 &&& b).testBit i = false
    rw [Nat.testBit_and]
    have h0 : (m8 &&& 0x33).testBit i = false := by rw [← Nat.zero_testBit i, ← h]; rfl
    rw [Nat.testBit_and] at h0
    have hb : (b &&& 0x33).testBit i = b.testBit i := congrArg (fun n => n.testBit i) hbb
    rw [Nat.testBit_and] at hb
    cases hm : m8.testBit i <;> cases hbi : b.testBit i <;> simp_all
  exact ⟨step 1 rfl, step 16 rfl, step 2 rfl, step 32 rfl⟩

private theorem SafeMacMask_zero {P : Nat → Nat → Nat → Prop} (sc20 y hist : Nat) :
    SafeMacMask P 0 sc20 y hist :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
   fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩

private theorem mChD2_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s : Nat) (hlt : m8 < 16)
    (h : mChD2 go m8 sc20 (Nat.shiftLeft (inv32 y) 32) y hist s ≠ 0) :
    SafeMacMask P m8 sc20 y hist := by
  have ⟨h16, h32, h64, h128⟩ := m8_lt_16_hi m8 hlt
  unfold mChD2 at h
  have ⟨hs1, h2⟩ := m_guard h
  have ⟨hs2, h3⟩ := m_guard h2
  have ⟨hs3, h4⟩ := m_guard h3
  have p1 := m_seq_step (fun x hx => hP _ _ _ x hx) hs1
  have p2 := m_seq_step (fun x hx => hP _ _ _ x hx) hs2
  have p3 := m_seq_step (fun x hx => hP _ _ _ x hx) hs3
  have p4 := m_seq_step (fun x hx => hP _ _ _ x hx) h4
  exact ⟨fun a => p1 (beq_false_of_ne a), fun a => absurd h16 a,
    fun a => p2 (beq_false_of_ne a), fun a => absurd h32 a,
    fun a => p3 (beq_false_of_ne a), fun a => absurd h64 a,
    fun a => p4 (beq_false_of_ne a), fun a => absurd h128 a⟩

private theorem mCh12_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s : Nat)
    (h : mCh12 go m8 sc20 (Nat.shiftLeft (inv32 y) 32) y hist s ≠ 0) :
    (Nat.land m8 1 ≠ 0 → SafeMacChild P sc20 y hist 1 2) ∧
    (Nat.land m8 16 ≠ 0 → SafeMacChild P sc20 y hist 1 3) ∧
    (Nat.land m8 2 ≠ 0 → SafeMacChild P sc20 y hist 2 2) ∧
    (Nat.land m8 32 ≠ 0 → SafeMacChild P sc20 y hist 2 3) := by
  unfold mCh12 at h
  have ⟨hs1, h2⟩ := m_guard h
  have ⟨hs2, h3⟩ := m_guard h2
  have ⟨hs3, h4⟩ := m_guard h3
  exact ⟨fun a => m_seq_step (fun x hx => hP _ _ _ x hx) hs1 (beq_false_of_ne a),
    fun a => m_seq_step (fun x hx => hP _ _ _ x hx) hs2 (beq_false_of_ne a),
    fun a => m_seq_step (fun x hx => hP _ _ _ x hx) hs3 (beq_false_of_ne a),
    fun a => m_seq_step (fun x hx => hP _ _ _ x hx) h4 (beq_false_of_ne a)⟩

private theorem mCh34_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s : Nat)
    (h : mCh34 go m8 sc20 (Nat.shiftLeft (inv32 y) 32) y hist s ≠ 0) :
    (Nat.land m8 4 ≠ 0 → SafeMacChild P sc20 y hist 3 2) ∧
    (Nat.land m8 64 ≠ 0 → SafeMacChild P sc20 y hist 3 3) ∧
    (Nat.land m8 8 ≠ 0 → SafeMacChild P sc20 y hist 4 2) ∧
    (Nat.land m8 128 ≠ 0 → SafeMacChild P sc20 y hist 4 3) := by
  unfold mCh34 at h
  have ⟨hs5, h6⟩ := m_guard h
  have ⟨hs6, h7⟩ := m_guard h6
  have ⟨hs7, h8⟩ := m_guard h7
  exact ⟨fun a => m_seq_step (fun x hx => hP _ _ _ x hx) hs5 (beq_false_of_ne a),
    fun a => m_seq_step (fun x hx => hP _ _ _ x hx) hs6 (beq_false_of_ne a),
    fun a => m_seq_step (fun x hx => hP _ _ _ x hx) hs7 (beq_false_of_ne a),
    fun a => m_seq_step (fun x hx => hP _ _ _ x hx) h8 (beq_false_of_ne a)⟩

private theorem mChildren_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s : Nat) (h : mChildren go m8 sc20 y hist s ≠ 0) :
    SafeMacMask P m8 sc20 y hist := by
  unfold mChildren at h; dsimp only at h; rw [cond_rec] at h
  cases h8 : Nat.beq m8 8 with
  | true =>
    rw [h8] at h
    have ⟨a, b, c, d, e, f, g⟩ := m8_eq_8_bits m8 (Nat.eq_of_beq_eq_true h8)
    exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q,
      fun q => absurd e q, fun q => absurd f q, fun _ => hP _ _ _ s h, fun q => absurd g q⟩
  | false =>
    rw [h8] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases h16 : Nat.blt m8 16 with
    | true =>
      rw [h16] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
      cases h12 : Nat.beq m8 12 with
      | true =>
        rw [h12] at h; dsimp only [Bool.cond_true] at h
        have ⟨hs1, hs2⟩ := m_guard h
        have ⟨a, b, c, d, f, g⟩ := m8_eq_12_bits m8 (Nat.eq_of_beq_eq_true h12)
        exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q,
          fun _ => hP _ _ _ s hs1, fun q => absurd f q, fun _ => hP _ _ _ _ hs2, fun q => absurd g q⟩
      | false =>
        rw [h12] at h; exact mChD2_sound hP m8 sc20 y hist s (Nat.le_of_ble_eq_true h16) h
    | false =>
      rw [h16] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
      cases h33 : Nat.beq (Nat.land m8 0x33) 0 with
      | true =>
        rw [h33] at h
        have ⟨a, b, c, d⟩ := m8_land_33_zero m8 (Nat.eq_of_beq_eq_true h33)
        have ⟨p5, p6, p7, p8⟩ := mCh34_sound hP m8 sc20 y hist s h
        exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q, p5, p6, p7, p8⟩
      | false =>
        rw [h33] at h; dsimp only [Bool.cond_false] at h
        have ⟨hs1, hs2⟩ := m_guard h
        have ⟨p1, p2, p3, p4⟩ := mCh12_sound hP m8 sc20 y hist s hs1
        have ⟨p5, p6, p7, p8⟩ := mCh34_sound hP m8 sc20 y hist _ hs2
        exact ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩

private theorem mCollBody_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s1 md mr : Nat)
    (hmr_eq : matchFast (getSlot hist md) y = mr)
    (hr : mCollBody go m8 sc20 y hist s1 mr ≠ 0) :
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeMacMask P (Nat.land m8 km) sc20 y hist := by
  unfold mCollBody at hr; dsimp only at hr
  have ⟨hmr, h2⟩ := m_guard hr
  have hc := matchFast_sound (getSlot hist md) y (hmr_eq.symm ▸ hmr)
  rw [hmr_eq] at hc
  refine ⟨md, Nat.pred mr, hc, ?_⟩
  rw [cond_rec] at h2
  cases hm0' : Nat.beq (Nat.land m8 (Nat.pred mr)) 0 with
  | true => rw [Nat.eq_of_beq_eq_true hm0']; exact SafeMacMask_zero _ y hist
  | false => rw [hm0'] at h2; exact mChildren_sound hP _ _ y hist _ h2

private theorem mColl_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s : Nat) (h : mColl go m8 sc20 y hist s ≠ 0) :
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeMacMask P (Nat.land m8 km) sc20 y hist :=
  mCollBody_sound hP m8 sc20 y hist _ _ _ rfl h

private theorem m_sel_split {c : Bool} {a b : Nat} (h : sel(c, a, b) ≠ 0) :
    (c = true ∧ a ≠ 0) ∨ (c = false ∧ b ≠ 0) := by
  rw [cond_rec] at h
  cases hc : c with
  | true => rw [hc] at h; exact Or.inl ⟨rfl, h⟩
  | false => rw [hc] at h; exact Or.inr ⟨rfl, h⟩

private theorem mStepCore_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (m8 sc20 y hist s : Nat) (hm : mStepCore go m8 sc20 y hist s ≠ 0) :
    m8 = 0 ∨ SafeMacMask P m8 sc20 y hist ∨
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeMacMask P (Nat.land m8 km) sc20 y hist := by
  unfold mStepCore at hm
  rcases m_sel_split hm with ⟨h0, _⟩ | ⟨_, h2⟩
  · exact Or.inl (Nat.eq_of_beq_eq_true h0)
  · rcases m_sel_split h2 with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact Or.inr (Or.inl (mChildren_sound hP m8 sc20 y hist _ h3))
    · exact Or.inr (Or.inr (mColl_sound hP m8 sc20 y hist s h3))

private theorem mStepBody_sound {go : MacFn} {P : Nat → Nat → Nat → Prop}
    (hP : ∀ st y hist s, go st y hist s ≠ 0 → P st y hist)
    (st y hist s : Nat) (h : mStepBody go st y hist s ≠ 0) :
    let sc20 := Nat.land st 63
    let idx := Nat.shiftRight st 6
    let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft st 3)) 255
    sc20 < fastMax idx ∧
    (m8 = 0 ∨
     SafeMacMask P m8 sc20 y hist ∨
     ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeMacMask P (Nat.land m8 km) sc20 y hist) := by
  unfold mStepBody at h
  rcases m_sel_split h with ⟨hfm, h2⟩ | ⟨_, h0⟩
  · exact ⟨Nat.le_of_ble_eq_true hfm, mStepCore_sound hP _ _ y hist s h2⟩
  · exact absurd rfl h0

theorem chkMac_sound : ∀ fuel st y hist s, chkMac fuel st y hist s ≠ 0 → SafeMac fuel st y hist
  | 0, _, _, _, _, h => absurd rfl h
  | fuel + 1, st, y, hist, s, h => mStepBody_sound (chkMac_sound fuel) st y hist s h

theorem checkMacPat_sound (fuel : Nat) (p : MacPat) (h : checkMacPat fuel p = true) :
    SafeMacPat fuel p := by
  unfold checkMacPat at h; unfold SafeMacPat; dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  have h1 : chkMac fuel _ _ _ p.stream = 1 := Nat.eq_of_beq_eq_true h.2
  exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2,
    chkMac_sound fuel _ _ _ p.stream (by rw [h1]; decide)⟩

end Superperm.SmallN.N8Line1Match
