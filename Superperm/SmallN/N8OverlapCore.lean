import Superperm.SmallN.N8Line1Core
import Superperm.SmallN.N8OverlapTrees
import Superperm.SmallN.N8OverlapBs1
import Superperm.SmallN.N8Line1Top

/-!
# `n = 8` Core-Sieve Overlap Verifier & Soundness (`N8OverlapCore`)

Pure-kernel Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms only).
Verifies hierarchical compressed-trie 1-cycle overlap certificates over all `40,320`
relabelings `g ∈ S_8`, using pre-verified 5,040-bit `Nat` bitsets (`N8OverlapBs0/1`),
reversed-hist prefix-trie bitset verification (`checkBsTrie`), and 512-bit `SRes` streams.
-/

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8OverlapCore

open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Core
open Superperm.SmallN.N8Hit48Data0
open Superperm.SmallN.N8Hit48Data1
open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapBs1

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

/-! ## 1. 24-bit 1-Cycle Canonicalization, Reversal, Relabeling, and `S_8` Ranking -/

def buildPop7 : Nat -> Nat -> Nat
  | 0, acc => acc
  | k + 1, acc =>
    let b := (Nat.land k 1) + (Nat.land (Nat.shiftRight k 1) 1) + (Nat.land (Nat.shiftRight k 2) 1) +
             (Nat.land (Nat.shiftRight k 3) 1) + (Nat.land (Nat.shiftRight k 4) 1) +
             (Nat.land (Nat.shiftRight k 5) 1) + (Nat.land (Nat.shiftRight k 6) 1)
    buildPop7 k (Nat.lor acc (Nat.shiftLeft b (Nat.mul 3 k)))

def pop7Lut : Nat := buildPop7 128 0

@[inline] def pop7 (m : Nat) : Nat :=
  Nat.land (Nat.shiftRight pop7Lut (Nat.mul 3 m)) 7

@[inline] def bitOf (d : Nat) : Nat := Nat.shiftLeft 1 d

@[inline] def rank7 (w21 : Nat) : Nat :=
  let d0 := Nat.shiftRight w21 18
  let s0 := bitOf d0
  let d1 := Nat.land (Nat.shiftRight w21 15) 7
  let r1 := Nat.sub d1 (pop7 (Nat.land s0 (Nat.sub (bitOf d1) 1)))
  let s1 := Nat.lor s0 (bitOf d1)
  let d2 := Nat.land (Nat.shiftRight w21 12) 7
  let r2 := Nat.sub d2 (pop7 (Nat.land s1 (Nat.sub (bitOf d2) 1)))
  let s2 := Nat.lor s1 (bitOf d2)
  let d3 := Nat.land (Nat.shiftRight w21 9) 7
  let r3 := Nat.sub d3 (pop7 (Nat.land s2 (Nat.sub (bitOf d3) 1)))
  let s3 := Nat.lor s2 (bitOf d3)
  let d4 := Nat.land (Nat.shiftRight w21 6) 7
  let r4 := Nat.sub d4 (pop7 (Nat.land s3 (Nat.sub (bitOf d4) 1)))
  let s4 := Nat.lor s3 (bitOf d4)
  let d5 := Nat.land (Nat.shiftRight w21 3) 7
  let r5 := Nat.sub d5 (pop7 (Nat.land s4 (Nat.sub (bitOf d5) 1)))
  Nat.add (Nat.mul d0 720)
    (Nat.add (Nat.mul r1 120)
      (Nat.add (Nat.mul r2 24)
        (Nat.add (Nat.mul r3 6)
          (Nat.add (Nat.mul r4 2) r5))))

@[inline] noncomputable def rot7lo21 (w : Nat) : Nat :=
  sel(Nat.beq (Nat.shiftRight w 21) 7, Nat.land w 0x1fffff,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 18) 7) 7, Nat.land (Nat.lor (Nat.shiftLeft w 3) (Nat.shiftRight w 21)) 0x1fffff,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 15) 7) 7, Nat.land (Nat.lor (Nat.shiftLeft w 6) (Nat.shiftRight w 18)) 0x1fffff,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 12) 7) 7, Nat.land (Nat.lor (Nat.shiftLeft w 9) (Nat.shiftRight w 15)) 0x1fffff,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 9) 7) 7,  Nat.land (Nat.lor (Nat.shiftLeft w 12) (Nat.shiftRight w 12)) 0x1fffff,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 6) 7) 7,  Nat.land (Nat.lor (Nat.shiftLeft w 15) (Nat.shiftRight w 9)) 0x1fffff,
  sel(Nat.beq (Nat.land (Nat.shiftRight w 3) 7) 7,  Nat.land (Nat.lor (Nat.shiftLeft w 18) (Nat.shiftRight w 6)) 0x1fffff,
                                                    Nat.shiftRight w 3)))))))

@[inline] noncomputable def canonId24 (w24 : Nat) : Nat := rank7 (rot7lo21 w24)

@[inline] def rev24 (w24 : Nat) : Nat :=
  let d0 := Nat.shiftRight w24 21
  let d1 := Nat.land (Nat.shiftRight w24 18) 7
  let d2 := Nat.land (Nat.shiftRight w24 15) 7
  let d3 := Nat.land (Nat.shiftRight w24 12) 7
  let d4 := Nat.land (Nat.shiftRight w24 9) 7
  let d5 := Nat.land (Nat.shiftRight w24 6) 7
  let d6 := Nat.land (Nat.shiftRight w24 3) 7
  let d7 := Nat.land w24 7
  Nat.lor (Nat.shiftLeft d7 21)
    (Nat.lor (Nat.shiftLeft d6 18)
      (Nat.lor (Nat.shiftLeft d5 15)
        (Nat.lor (Nat.shiftLeft d4 12)
          (Nat.lor (Nat.shiftLeft d3 9)
            (Nat.lor (Nat.shiftLeft d2 6)
              (Nat.lor (Nat.shiftLeft d1 3) d0))))))

@[inline] def applyG24 (g32 w24 : Nat) : Nat :=
  let a0 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.shiftRight w24 21) 2)) 7
  let a1 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 18) 7) 2)) 7
  let a2 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 15) 7) 2)) 7
  let a3 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 12) 7) 2)) 7
  let a4 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 9) 7) 2)) 7
  let a5 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 6) 7) 2)) 7
  let a6 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 3) 7) 2)) 7
  let a7 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land w24 7) 2)) 7
  Nat.lor (Nat.shiftLeft a0 21)
    (Nat.lor (Nat.shiftLeft a1 18)
      (Nat.lor (Nat.shiftLeft a2 15)
        (Nat.lor (Nat.shiftLeft a3 12)
          (Nat.lor (Nat.shiftLeft a4 9)
            (Nat.lor (Nat.shiftLeft a5 6)
              (Nat.lor (Nat.shiftLeft a6 3) a7))))))

@[inline] def unrank7 (c : Nat) : Nat :=
  Nat.land (Nat.shiftRight unrank7Lut (Nat.mul 24 c)) 0xffffff

@[inline] noncomputable def applyCid (g32 c : Nat) : Nat :=
  canonId24 (applyG24 g32 (unrank7 c))

@[inline] noncomputable def applyCidRev (g32 c : Nat) : Nat :=
  canonId24 (rev24 (applyG24 g32 (unrank7 c)))

@[inline] noncomputable def applyCidMode (revB : Bool) (g32 c : Nat) : Nat :=
  sel(revB, applyCidRev g32 c, applyCid g32 c)

/-- Unrank `g ∈ 0..40319` into 32-bit packed `g32` (nibble `d` = `g(d) ∈ 0..7`). -/
def takeNth (avail : List Nat) (q : Nat) : Nat × List Nat :=
  match avail, q with
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, q' + 1 =>
    let r := takeNth xs q'
    (r.1, x :: r.2)

def permToG32 (g : Nat) : Nat :=
  let av0 := [0, 1, 2, 3, 4, 5, 6, 7]
  let q0 := Nat.div g 5040; let r0 := Nat.mod g 5040; let p0 := takeNth av0 q0
  let q1 := Nat.div r0 720; let r1 := Nat.mod r0 720; let p1 := takeNth p0.2 q1
  let q2 := Nat.div r1 120; let r2 := Nat.mod r1 120; let p2 := takeNth p1.2 q2
  let q3 := Nat.div r2 24;  let r3 := Nat.mod r2 24;  let p3 := takeNth p2.2 q3
  let q4 := Nat.div r3 6;   let r4 := Nat.mod r3 6;   let p4 := takeNth p3.2 q4
  let q5 := Nat.div r4 2;   let r5 := Nat.mod r4 2;   let p5 := takeNth p4.2 q5
  let p6 := takeNth p5.2 r5
  let d7 := p6.2.headD 0
  Nat.lor p0.1
    (Nat.lor (Nat.shiftLeft p1.1 4)
      (Nat.lor (Nat.shiftLeft p2.1 8)
        (Nat.lor (Nat.shiftLeft p3.1 12)
          (Nat.lor (Nat.shiftLeft p4.1 16)
            (Nat.lor (Nat.shiftLeft p5.1 20)
              (Nat.lor (Nat.shiftLeft p6.1 24)
                (Nat.shiftLeft d7 28)))))))

def pop8 (m : Nat) : Nat :=
  Nat.add (pop7 (Nat.land m 127)) (Nat.land (Nat.shiftRight m 7) 1)

def rank8FromG32 (g32 : Nat) : Nat :=
  let d0 := Nat.land g32 7
  let s0 := bitOf d0
  let d1 := Nat.land (Nat.shiftRight g32 4) 7
  let r1 := Nat.sub d1 (pop8 (Nat.land s0 (Nat.sub (bitOf d1) 1)))
  let s1 := Nat.lor s0 (bitOf d1)
  let d2 := Nat.land (Nat.shiftRight g32 8) 7
  let r2 := Nat.sub d2 (pop8 (Nat.land s1 (Nat.sub (bitOf d2) 1)))
  let s2 := Nat.lor s1 (bitOf d2)
  let d3 := Nat.land (Nat.shiftRight g32 12) 7
  let r3 := Nat.sub d3 (pop8 (Nat.land s2 (Nat.sub (bitOf d3) 1)))
  let s3 := Nat.lor s2 (bitOf d3)
  let d4 := Nat.land (Nat.shiftRight g32 16) 7
  let r4 := Nat.sub d4 (pop8 (Nat.land s3 (Nat.sub (bitOf d4) 1)))
  let s4 := Nat.lor s3 (bitOf d4)
  let d5 := Nat.land (Nat.shiftRight g32 20) 7
  let r5 := Nat.sub d5 (pop8 (Nat.land s4 (Nat.sub (bitOf d5) 1)))
  let s5 := Nat.lor s4 (bitOf d5)
  let d6 := Nat.land (Nat.shiftRight g32 24) 7
  let r6 := Nat.sub d6 (pop8 (Nat.land s5 (Nat.sub (bitOf d6) 1)))
  Nat.add (Nat.mul d0 5040)
    (Nat.add (Nat.mul r1 720)
      (Nat.add (Nat.mul r2 120)
        (Nat.add (Nat.mul r3 24)
          (Nat.add (Nat.mul r4 6)
            (Nat.add (Nat.mul r5 2) r6)))))

def invG32 (g32 : Nat) : Nat :=
  let d1 := Nat.land (Nat.shiftRight g32 4) 7
  let d2 := Nat.land (Nat.shiftRight g32 8) 7
  let d3 := Nat.land (Nat.shiftRight g32 12) 7
  let d4 := Nat.land (Nat.shiftRight g32 16) 7
  let d5 := Nat.land (Nat.shiftRight g32 20) 7
  let d6 := Nat.land (Nat.shiftRight g32 24) 7
  let d7 := Nat.land (Nat.shiftRight g32 28) 7
  Nat.lor (Nat.shiftLeft 1 (Nat.shiftLeft d1 2))
    (Nat.lor (Nat.shiftLeft 2 (Nat.shiftLeft d2 2))
      (Nat.lor (Nat.shiftLeft 3 (Nat.shiftLeft d3 2))
        (Nat.lor (Nat.shiftLeft 4 (Nat.shiftLeft d4 2))
          (Nat.lor (Nat.shiftLeft 5 (Nat.shiftLeft d5 2))
            (Nat.lor (Nat.shiftLeft 6 (Nat.shiftLeft d6 2))
              (Nat.shiftLeft 7 (Nat.shiftLeft d7 2)))))))

def permInvRank (g : Nat) : Nat := rank8FromG32 (invG32 (permToG32 g))

/-! ## 2. Decoding `Hit48Rec` into 5,040-bit 1-Cycle Bitsets & Prefix-Trie Verifier -/

@[inline] noncomputable def setBit (acc c : Nat) : Nat := Nat.lor acc (Nat.shiftLeft 1 c)

noncomputable def pieceBits (useRev : Bool) : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | s + 1, w, acc =>
    let c := canonId24 (sel(useRev, rev24 w, w))
    pieceBits useRev s (doorc8 (exc8 w)) (setBit acc c)

noncomputable def macroBits (y0 : Nat) (useRev : Bool) : Nat -> Nat -> Nat -> Nat
  | 0, limLast, acc => pieceBits useRev limLast (seam5 y0) acc
  | z + 1, limLast, acc =>
    let acc1 := pieceBits useRev 7 (seam5 y0) acc
    macroBits (stepZ1 y0) useRev z limLast acc1

noncomputable def slotBits (ent : Nat) (useRev : Bool) (acc : Nat) : Nat :=
  let isSlow := Nat.land (Nat.shiftRight ent 30) 1
  sel(Nat.beq isSlow 1,
    pieceBits useRev (Nat.land (Nat.shiftRight ent 24) 7) (Nat.land ent 0xffffff) acc,
    macroBits (Nat.land ent 0xffffff) useRev
      (Nat.land (Nat.shiftRight ent 27) 7) (Nat.land (Nat.shiftRight ent 24) 7) acc)

noncomputable def histBitsAux (useRev : Bool) : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | fuel + 1, h, acc =>
    sel(Nat.beq h 0, acc,
      histBitsAux useRev fuel (Nat.shiftRight h 64)
        (slotBits (Nat.land h 0xffffffffffffffff) useRev acc))

noncomputable def hitBsOf (h : Hit48Rec) (useRev : Bool) : Nat :=
  histBitsAux useRev 8 h.curHist (histBitsAux useRev 96 h.hist 0)

def hits48ByIdxAux : List Hit48Rec -> Nat -> Hit48Rec
  | [], _ => defaultHit48
  | h :: hs, i => if h.idx == i then h else hits48ByIdxAux hs i

def hitRecAt (i : Nat) : Hit48Rec := hits48ByIdxAux hits48All i

/-! ### Prefix-Trie Verification of `bs48At i = hitBsOf (hitRecAt i) false` -/

inductive BsTrie where
  | mk (ents : List Nat) (leaves : List (Nat × Nat)) (edges : List BsTrie)

def bsTrieLeaves : Nat -> BsTrie -> List Nat
  | 0, _ => []
  | fuel + 1, .mk _ lvs ch =>
    lvs.map Prod.fst ++ (ch.map (bsTrieLeaves fuel)).flatten

noncomputable def pushEnts : Nat -> List Nat -> Nat -> Nat -> Option (Nat × Nat × Nat)
  | rem, [], accHist, accBs => some (rem, accHist, accBs)
  | 0, _ :: _, _, _ => none
  | rem + 1, e :: es, accHist, accBs =>
    sel(Nat.blt 0 e && Nat.blt e 0x10000000000000000,
      pushEnts rem es (Nat.lor (Nat.shiftLeft accHist 64) e) (slotBits e false accBs),
      none)

noncomputable def checkBsTrieAux : Nat -> Nat -> Nat -> Nat -> BsTrie -> Bool
  | 0, _, _, _, _ => false
  | fuel + 1, rem, accHist, accBs, .mk ents lvs ch =>
    match pushEnts rem ents accHist accBs with
    | none => false
    | some (rem1, h1, b1) =>
      lvs.all (fun p =>
        let r := hitRecAt p.1
        Nat.beq h1 r.hist && Nat.beq p.2 r.curHist &&
        Nat.beq (histBitsAux false 8 p.2 b1) (bs48At p.1)) &&
      ch.all (checkBsTrieAux fuel rem1 h1 b1)

noncomputable def checkBsTrie (fuel accHist accBs : Nat) (tr : BsTrie) : Bool :=
  checkBsTrieAux fuel 96 accHist accBs tr

private theorem nat_lor_zero (a : Nat) : Nat.lor a 0 = a := Nat.or_zero a
private theorem nat_zero_lor (a : Nat) : Nat.lor 0 a = a := Nat.zero_or a
private theorem nat_lor_assoc (a b c : Nat) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc a b c
private theorem nat_lor_comm (a b : Nat) : Nat.lor a b = Nat.lor b a := Nat.or_comm a b

private theorem pieceBits_lor (useRev : Bool) :
    ∀ s w acc, pieceBits useRev s w acc = Nat.lor acc (pieceBits useRev s w 0) := by
  intro s; induction s with
  | zero => intro _ acc; exact (nat_lor_zero acc).symm
  | succ s' ih =>
    intro w acc
    unfold pieceBits setBit
    rw [ih (doorc8 (exc8 w)) (Nat.lor acc _), ih (doorc8 (exc8 w)) (Nat.lor 0 _)]
    rw [nat_zero_lor, nat_lor_assoc]

private theorem macroBits_lor (useRev : Bool) :
    ∀ z y0 lim acc, macroBits y0 useRev z lim acc = Nat.lor acc (macroBits y0 useRev z lim 0) := by
  intro z; induction z with
  | zero => intro y0 lim acc; exact pieceBits_lor useRev lim (seam5 y0) acc
  | succ z' ih =>
    intro y0 lim acc
    unfold macroBits
    rw [ih (stepZ1 y0) lim (pieceBits useRev 7 (seam5 y0) acc),
        ih (stepZ1 y0) lim (pieceBits useRev 7 (seam5 y0) 0),
        pieceBits_lor useRev 7 (seam5 y0) acc, nat_lor_assoc]

private theorem slotBits_lor (e : Nat) (useRev : Bool) (acc : Nat) :
    slotBits e useRev acc = Nat.lor acc (slotBits e useRev 0) := by
  unfold slotBits; dsimp only
  cases Nat.beq (Nat.land (Nat.shiftRight e 30) 1) 1 with
  | true => exact pieceBits_lor useRev _ _ acc
  | false => exact macroBits_lor useRev _ _ _ acc

private theorem histBitsAux_lor (useRev : Bool) :
    ∀ k h acc, histBitsAux useRev k h acc = Nat.lor acc (histBitsAux useRev k h 0) := by
  intro k; induction k with
  | zero => intro _ acc; exact (nat_lor_zero acc).symm
  | succ k' ih =>
    intro h acc
    unfold histBitsAux
    cases Nat.beq h 0 with
    | true => exact (nat_lor_zero acc).symm
    | false =>
      dsimp only
      rw [ih _ (slotBits _ useRev acc), ih _ (slotBits _ useRev 0), slotBits_lor _ useRev acc, nat_lor_assoc]

private theorem histBitsAux_stable (useRev : Bool) :
    ∀ k h, h < 2 ^ (64 * k) → histBitsAux useRev (k + 1) h 0 = histBitsAux useRev k h 0 := by
  intro k; induction k with
  | zero =>
    intro h hh
    have h0 : h = 0 := by simp at hh; omega
    subst h0; rfl
  | succ k' ih =>
    intro h hh
    unfold histBitsAux
    cases hbeq : Nat.beq h 0 with
    | true => rfl
    | false =>
      dsimp only
      rw [histBitsAux_lor useRev (k' + 1) (Nat.shiftRight h 64) _,
          histBitsAux_lor useRev k' (Nat.shiftRight h 64) _]
      congr 1
      apply ih
      change h >>> 64 < 2 ^ (64 * k')
      rw [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (64 * (k' + 1)) = 2 ^ (64 * k') * 2 ^ 64 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow] at hh
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hh)

private theorem histBitsAux_ge (useRev : Bool) :
    ∀ d k h, d ≤ k → h < 2 ^ (64 * d) → histBitsAux useRev k h 0 = histBitsAux useRev d h 0 := by
  intro d k h hdk hh
  induction k with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0; rfl
  | succ k' ih =>
    by_cases he : d = k' + 1
    · subst he; rfl
    · have hle : d ≤ k' := by omega
      have hlt : h < 2 ^ (64 * k') :=
        Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 64 hle))
      rw [histBitsAux_stable useRev k' h hlt, ih hle]

private theorem lor_shift64_props {h e : Nat} (he0 : 0 < e) (he64 : e < 2 ^ 64) :
    let v := Nat.lor (Nat.shiftLeft h 64) e
    v = h * 2 ^ 64 + e ∧ v ≠ 0 ∧ Nat.land v 0xffffffffffffffff = e ∧ Nat.shiftRight v 64 = h := by
  have heq : Nat.lor (Nat.shiftLeft h 64) e = h * 2 ^ 64 + e := by
    apply Nat.eq_of_testBit_eq; intro i
    change ((h <<< 64) ||| e).testBit i = (h * 2 ^ 64 + e).testBit i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 64
    · have hge : ¬ (64 ≤ i) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 64 = 2 ^ i * (2 * 2 ^ (64 - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hdiv : (h * 2 ^ 64 + e) / 2 ^ i = 2 * (h * 2 ^ (64 - i - 1)) + e / 2 ^ i := by
        have hmul : h * 2 ^ 64 = 2 ^ i * (2 * (h * 2 ^ (64 - i - 1))) := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm h (2 ^ i), Nat.mul_assoc]
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc]
        rw [hmul, Nat.mul_add_div (Nat.pow_pos (by omega))]
      rw [hdiv, Nat.mul_add_mod]
    · have hge : 64 ≤ i := by omega
      have hbf : e.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he64 (Nat.pow_le_pow_right (by omega) hge))
      simp only [hge, decide_true, Bool.true_and, hbf, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm h (2 ^ 64),
          Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt he64, Nat.add_zero]
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq]; omega
  · rw [heq]; change (h * 2 ^ 64 + e) &&& (2 ^ 64 - 1) = e
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he64]
  · rw [heq]; change (h * 2 ^ 64 + e) >>> 64 = h
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm h (2 ^ 64),
        Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt he64, Nat.add_zero]

private theorem pushEnts_sound :
    ∀ ents rem accHist accBs rem1 h1 b1,
      pushEnts rem ents accHist accBs = some (rem1, h1, b1) →
      rem ≤ 96 →
      accHist < 2 ^ (64 * (96 - rem)) →
      accBs = histBitsAux false 96 accHist 0 →
      rem1 ≤ 96 ∧ h1 < 2 ^ (64 * (96 - rem1)) ∧ b1 = histBitsAux false 96 h1 0 := by
  intro ents; induction ents with
  | nil =>
    intro rem accHist accBs rem1 h1 b1 hp hrem hlt hbs
    unfold pushEnts at hp
    cases hp; exact ⟨hrem, hlt, hbs⟩
  | cons e es ih =>
    intro rem accHist accBs rem1 h1 b1 hp hrem hlt hbs
    cases rem with
    | zero => cases hp
    | succ rem' =>
      unfold pushEnts at hp
      cases hok : (Nat.blt 0 e && Nat.blt e 0x10000000000000000) with
      | false => rw [hok] at hp; cases hp
      | true =>
        rw [hok] at hp; dsimp only at hp
        rw [Bool.and_eq_true] at hok
        have he0 : 0 < e := Nat.le_of_ble_eq_true hok.1
        have he64 : e < 2 ^ 64 := Nat.le_of_ble_eq_true hok.2
        have ⟨heq, hne, hland, hshr⟩ := lor_shift64_props (h := accHist) he0 he64
        have hlt' : Nat.lor (Nat.shiftLeft accHist 64) e < 2 ^ (64 * (96 - rem')) := by
          rw [heq]
          have hpow : 2 ^ (64 * (96 - rem')) = 2 ^ (64 * (96 - (rem' + 1))) * 2 ^ 64 := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hpow]
          have : accHist + 1 ≤ 2 ^ (64 * (96 - (rem' + 1))) := hlt
          have hmul : (accHist + 1) * 2 ^ 64 ≤ 2 ^ (64 * (96 - (rem' + 1))) * 2 ^ 64 :=
            Nat.mul_le_mul_right _ this
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hbs' : slotBits e false accBs = histBitsAux false 96 (Nat.lor (Nat.shiftLeft accHist 64) e) 0 := by
          change _ = histBitsAux false (95 + 1) (Nat.lor (Nat.shiftLeft accHist 64) e) 0
          unfold histBitsAux
          have hbeq : Nat.beq (Nat.lor (Nat.shiftLeft accHist 64) e) 0 = false := by
            cases hb : Nat.beq (Nat.lor (Nat.shiftLeft accHist 64) e) 0 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
          rw [hbeq]; dsimp only
          rw [hshr, hland, histBitsAux_lor false 95 accHist (slotBits e false 0)]
          have h95 : histBitsAux false 95 accHist 0 = histBitsAux false 96 accHist 0 := by
            have hle : 96 - (rem' + 1) ≤ 95 := by omega
            rw [histBitsAux_ge false (96 - (rem' + 1)) 95 accHist hle hlt,
                histBitsAux_ge false (96 - (rem' + 1)) 96 accHist (by omega) hlt]
          rw [h95, ← hbs, nat_lor_comm, ← slotBits_lor e false accBs]
        exact ih rem' _ _ rem1 h1 b1 hp (by omega) hlt' hbs'

private theorem checkBsTrieAux_sound :
    ∀ fuel rem accHist accBs tr,
      checkBsTrieAux fuel rem accHist accBs tr = true →
      rem ≤ 96 →
      accHist < 2 ^ (64 * (96 - rem)) →
      accBs = histBitsAux false 96 accHist 0 →
      ∀ i ∈ bsTrieLeaves fuel tr, bs48At i = hitBsOf (hitRecAt i) false := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ i hi; cases hi
  | succ fuel' ih =>
    intro rem accHist accBs tr hchk hrem hlt hbs i hi
    cases tr with
    | mk ents lvs ch =>
      unfold checkBsTrieAux at hchk
      cases hp : pushEnts rem ents accHist accBs with
      | none => rw [hp] at hchk; cases hchk
      | some st =>
        rcases st with ⟨rem1, h1, b1⟩
        rw [hp] at hchk; dsimp only at hchk
        rw [Bool.and_eq_true] at hchk
        obtain ⟨hlvs, hch⟩ := hchk
        have ⟨hrem1, hlt1, hbs1⟩ := pushEnts_sound ents rem accHist accBs rem1 h1 b1 hp hrem hlt hbs
        unfold bsTrieLeaves at hi
        rcases List.mem_append.mp hi with h1m | h2m
        · rcases List.mem_map.mp h1m with ⟨⟨idx, curH⟩, hp_mem, rfl⟩
          have hok := List.all_eq_true.mp hlvs (idx, curH) hp_mem
          dsimp only at hok
          rw [Bool.and_eq_true, Bool.and_eq_true] at hok
          obtain ⟨⟨hh_eq, hc_eq⟩, hb_eq⟩ := hok
          have hh' := Nat.eq_of_beq_eq_true hh_eq
          have hc' := Nat.eq_of_beq_eq_true hc_eq
          have hb' := Nat.eq_of_beq_eq_true hb_eq
          rw [← hb', hc', hbs1, hh']
          rfl
        · rcases List.mem_flatten.mp h2m with ⟨ls, hls, hils⟩
          rcases List.mem_map.mp hls with ⟨sub, hsub, rfl⟩
          exact ih rem1 h1 b1 sub (List.all_eq_true.mp hch sub hsub) hrem1 hlt1 hbs1 i hils

theorem checkBsTrie_sound (fuel : Nat) {tr : BsTrie}
    (h : checkBsTrie fuel 0 0 tr = true) :
    ∀ i ∈ bsTrieLeaves fuel tr, bs48At i = hitBsOf (hitRecAt i) false :=
  checkBsTrieAux_sound fuel 96 0 0 tr h (Nat.le_refl 96) (by decide) rfl

/-! ## 3. Compressed Sieve Trees (`SieveTree`) Built From `bs48At` & 512-bit `SRes` Verifier -/

inductive SieveTree where
  | leaf (hIdx : Nat) (bs : Nat)
  | node (bs : Nat) (ch : List SieveTree)

def SieveTree.bs : SieveTree -> Nat
  | .leaf _ b => b
  | .node b _ => b

def allOnes5040 : Nat := Nat.sub (Nat.shiftLeft 1 5040) 1

noncomputable def evalTreeBs : Nat -> TreeSkel -> SieveTree
  | 0, _ => .leaf 0 0
  | _ + 1, .leaf i => .leaf i (bs48At i)
  | fuel + 1, .node ch =>
    let cs := ch.map (evalTreeBs fuel)
    let b := cs.foldl (fun acc c => Nat.land acc c.bs) allOnes5040
    .node b cs

noncomputable def tree54 : SieveTree := evalTreeBs 40 skel54
noncomputable def tree51 : SieveTree := evalTreeBs 40 skel51
noncomputable def tree53 : SieveTree := evalTreeBs 40 skel53
noncomputable def tree48 : SieveTree := evalTreeBs 40 skel48

def triplesFor (g : Nat) (ts : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  (ts.filter (fun t => Nat.beq t.1 g)).map (fun t => (t.2.1, t.2.2))

def inPairs (ha hb : Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.any (fun p => Nat.beq p.1 ha && Nat.beq p.2 hb)

@[inline] def testBit1 (bs c : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight bs c) 1) 1

noncomputable def checkSievePairAux (g32 : Nat) (revB : Bool) (excs : List (Nat × Nat)) :
    Nat -> SieveTree -> SieveTree -> Nat -> List Nat -> SRes
  | 0, _, _, _, _ => SRes.fail
  | fuel + 1, a, b, s, rs =>
    pullS s rs fun s0 rs0 =>
      sel(Nat.beq (Nat.land s0 1) 0,
        let c := Nat.land (Nat.shiftRight s0 1) 8191
        let s1 := Nat.shiftRight s0 14
        sel(Nat.beq c 8191,
          match a, b with
          | .leaf ha _, .leaf hb _ => sel(inPairs ha hb excs, SRes.ok s1 rs0, SRes.fail)
          | _, _ => SRes.fail,
          sel(Nat.blt c 5040 && testBit1 a.bs c && testBit1 b.bs (applyCidMode revB g32 c),
            SRes.ok s1 rs0, SRes.fail)),
        let s1 := Nat.shiftRight s0 2
        sel(Nat.beq (Nat.land (Nat.shiftRight s0 1) 1) 0,
          match a with
          | .leaf _ _ => SRes.fail
          | .node _ ch =>
            ch.foldl (fun res c => res.bind fun sa rsa => checkSievePairAux g32 revB excs fuel c b sa rsa) (SRes.ok s1 rs0),
          match b with
          | .leaf _ _ => SRes.fail
          | .node _ ch =>
            ch.foldl (fun res c => res.bind fun sa rsa => checkSievePairAux g32 revB excs fuel a c sa rsa) (SRes.ok s1 rs0)))

noncomputable def checkSievePair (g32 : Nat) (revB : Bool) (excs : List (Nat × Nat))
    (a b : SieveTree) (s : Nat) (rs : List Nat) : SRes :=
  checkSievePairAux g32 revB excs 80 a b s rs

noncomputable def checkSieveLoop (onlySym : Bool) (tA tB : SieveTree) (allExcs : List (Nat × Nat × Nat)) :
    Nat -> Nat -> Nat -> List Nat -> SRes
  | 0, _, s, rs => SRes.ok s rs
  | cnt + 1, g, s, rs =>
    let doIt := sel(onlySym, Nat.ble g (permInvRank g), true)
    let r1 := sel(doIt, checkSievePair (permToG32 g) onlySym (triplesFor g allExcs) tA tB s rs, SRes.ok s rs)
    r1.bind fun s1 rs1 => checkSieveLoop onlySym tA tB allExcs cnt (Nat.add g 1) s1 rs1

noncomputable def checkSieveRange (gStart cnt : Nat) (onlySym : Bool) (tA tB : SieveTree)
    (allExcs : List (Nat × Nat × Nat)) (chunks : List Nat) : Bool :=
  (checkSieveLoop onlySym tA tB allExcs cnt gStart 1 chunks).isDone

/-! ## 4. Semantic Soundness of `checkSievePair` and `checkSieveRange` -/

inductive HasLeaf : SieveTree -> Nat -> Prop where
  | leaf (i b : Nat) : HasLeaf (.leaf i b) i
  | node {b : Nat} {ch : List SieveTree} {c : SieveTree} {i : Nat} :
      c ∈ ch → HasLeaf c i → HasLeaf (.node b ch) i

def TreesOverlap (g32 : Nat) (revB : Bool) (tA tB : SieveTree) (excs : List (Nat × Nat)) : Prop :=
  ∀ ha hb, HasLeaf tA ha → HasLeaf tB hb →
    (∃ c < 5040, testBit1 (bs48At ha) c = true ∧
      testBit1 (bs48At hb) (applyCidMode revB g32 c) = true) ∨
    (ha, hb) ∈ excs

inductive TreeValid : SieveTree -> Prop where
  | leaf (i b : Nat)
      (h : ∀ c, testBit1 b c = true → testBit1 (bs48At i) c = true) :
      TreeValid (.leaf i b)
  | node (b : Nat) (ch : List SieveTree)
      (hsub : ∀ sub ∈ ch, ∀ c, testBit1 b c = true → testBit1 sub.bs c = true)
      (hch : ∀ sub ∈ ch, TreeValid sub) :
      TreeValid (.node b ch)

theorem TreeValid.bsSub {t : SieveTree} (hv : TreeValid t) :
    ∀ i, HasLeaf t i → ∀ c, testBit1 t.bs c = true → testBit1 (bs48At i) c = true := by
  induction hv with
  | leaf i b h =>
    intro j hj c hc
    cases hj
    exact h c hc
  | node b ch hsub _ ih =>
    intro j hj c hc
    cases hj with
    | node hmem hleaf =>
      exact ih _ hmem j hleaf c (hsub _ hmem c hc)

private theorem testBit1_eq_testBit (x c : Nat) : testBit1 x c = x.testBit c := by
  unfold testBit1 Nat.testBit
  rw [Nat.and_comm 1 (x >>> c)]
  have hlt : (x >>> c) &&& 1 < 2 := by
    have : (x >>> c) &&& 1 ≤ 1 := Nat.and_le_right
    omega
  change Nat.beq ((x >>> c) &&& 1) 1 = (((x >>> c) &&& 1) != 0)
  match hv : (x >>> c) &&& 1 with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem testBit1_land {a b c : Nat} (h : testBit1 (Nat.land a b) c = true) :
    testBit1 a c = true ∧ testBit1 b c = true := by
  rw [testBit1_eq_testBit] at h
  rw [testBit1_eq_testBit, testBit1_eq_testBit]
  change (a &&& b).testBit c = true at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h

private theorem foldl_land_le (cs : List SieveTree) (init : Nat) (x : SieveTree) (hx : x ∈ cs)
    (c : Nat) (h : testBit1 (cs.foldl (fun acc t => Nat.land acc t.bs) init) c = true) :
    testBit1 x.bs c = true := by
  induction cs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hinit : ∀ (l : List SieveTree) a, testBit1 (l.foldl (fun acc (t : SieveTree) => Nat.land acc t.bs) a) c = true →
          testBit1 a c = true := by
        intro l; induction l with
        | nil => intro a ha; exact ha
        | cons z zs ihz => intro a ha; exact (testBit1_land (ihz _ ha)).1
      exact (testBit1_land (hinit ys _ h)).2
    · exact ih _ hmem h

theorem evalTreeBs_valid : ∀ fuel sk, TreeValid (evalTreeBs fuel sk) := by
  intro fuel; induction fuel with
  | zero =>
    intro sk
    exact TreeValid.leaf 0 0 (fun c hc => by
      rw [testBit1_eq_testBit] at hc; rw [Nat.zero_testBit] at hc; cases hc)
  | succ fuel' ih =>
    intro sk
    cases sk with
    | leaf i => exact TreeValid.leaf i (bs48At i) (fun _ hc => hc)
    | node ch =>
      exact TreeValid.node _ (ch.map (evalTreeBs fuel'))
        (fun sub hsub c hbit => foldl_land_le (ch.map (evalTreeBs fuel')) allOnes5040 sub hsub c hbit)
        (fun sub hsub => by
          rcases List.mem_map.mp hsub with ⟨s, _, rfl⟩
          exact ih s)

private theorem sres_bind_ne_fail {r : SRes} {k : Nat -> List Nat -> SRes}
    (h : r.bind k ≠ SRes.fail) : ∃ s rs, r = SRes.ok s rs ∧ k s rs ≠ SRes.fail := by
  cases r with
  | fail => cases h rfl
  | ok s rs => exact ⟨s, rs, rfl, h⟩

private theorem pullS_ne_fail {s : Nat} {rs : List Nat} {k : Nat -> List Nat -> SRes}
    (h : pullS s rs k ≠ SRes.fail) : ∃ s0 rs0, k s0 rs0 ≠ SRes.fail := by
  unfold pullS at h
  cases h1 : Nat.beq s 1 with
  | false => rw [h1] at h; exact ⟨s, rs, h⟩
  | true =>
    rw [h1] at h
    cases rs with
    | nil => cases h rfl
    | cons w ws => exact ⟨w, ws, h⟩

private theorem foldl_sres_mem {α : Type} (l : List α) (f : α -> Nat -> List Nat -> SRes)
    (init : SRes) (h : l.foldl (fun res x => res.bind (f x)) init ≠ SRes.fail) :
    ∀ x ∈ l, ∃ s rs, f x s rs ≠ SRes.fail := by
  induction l generalizing init with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons] at h
    have h1 : init.bind (f y) ≠ SRes.fail := by
      intro hfail
      have hprop : ∀ (ls : List α), ls.foldl (fun res x => res.bind (f x)) SRes.fail = SRes.fail := by
        intro ls; induction ls with | nil => rfl | cons _ _ ihs => exact ihs
      rw [hfail, hprop] at h; exact h rfl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · obtain ⟨s, rs, _, hy⟩ := sres_bind_ne_fail h1
      exact ⟨s, rs, hy⟩
    · exact ih _ h x hmem

theorem checkSievePairAux_sound {g32 : Nat} {revB : Bool} {excs : List (Nat × Nat)} :
    ∀ fuel {a b : SieveTree}, TreeValid a → TreeValid b →
      ∀ {s : Nat} {rs : List Nat}, checkSievePairAux g32 revB excs fuel a b s rs ≠ SRes.fail →
      TreesOverlap g32 revB a b excs := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; exact absurd rfl h
  | succ fuel' ih =>
    intro a b haV hbV s rs h
    unfold checkSievePairAux at h
    obtain ⟨s0, rs0, h0⟩ := pullS_ne_fail h
    cases hb0 : Nat.beq (Nat.land s0 1) 0 with
    | true =>
      rw [hb0] at h0; dsimp only at h0
      cases hc : Nat.beq (Nat.land (Nat.shiftRight s0 1) 8191) 8191 with
      | true =>
        rw [hc] at h0; dsimp only at h0
        cases a with
        | node _ _ => dsimp only at h0; cases h0 rfl
        | leaf ha _ =>
          cases b with
          | node _ _ => dsimp only at h0; cases h0 rfl
          | leaf hb _ =>
            dsimp only at h0
            cases hin : inPairs ha hb excs with
            | false => rw [hin] at h0; cases h0 rfl
            | true =>
              intro ha' hb' hla hlb
              cases hla; cases hlb
              right
              rcases List.any_eq_true.mp hin with ⟨⟨p1, p2⟩, hp, hpeq⟩
              simp only [Bool.and_eq_true] at hpeq
              rw [← Nat.eq_of_beq_eq_true hpeq.1, ← Nat.eq_of_beq_eq_true hpeq.2]
              exact hp
      | false =>
        rw [hc] at h0; dsimp only at h0
        let c := Nat.land (Nat.shiftRight s0 1) 8191
        cases hok : (Nat.blt c 5040 && testBit1 a.bs c && testBit1 b.bs (applyCidMode revB g32 c)) with
        | false =>
          change Bool.rec SRes.fail (SRes.ok (s0.shiftRight 14) rs0)
            (Nat.blt c 5040 && testBit1 a.bs c && testBit1 b.bs (applyCidMode revB g32 c)) ≠ SRes.fail at h0
          rw [hok] at h0; cases h0 rfl
        | true =>
          simp only [Bool.and_eq_true] at hok
          have hlt : c < 5040 := Nat.le_of_ble_eq_true hok.1.1
          intro ha' hb' hla hlb
          left
          exact ⟨c, hlt, haV.bsSub ha' hla c hok.1.2, hbV.bsSub hb' hlb (applyCidMode revB g32 c) hok.2⟩
    | false =>
      rw [hb0] at h0; dsimp only at h0
      cases hb1 : Nat.beq (Nat.land (Nat.shiftRight s0 1) 1) 0 with
      | true =>
        rw [hb1] at h0; dsimp only at h0
        cases haV with
        | leaf _ _ _ => dsimp only at h0; cases h0 rfl
        | node bA ch _ hchA =>
          dsimp only at h0
          intro ha' hb' hla hlb
          cases hla with
          | node hsub hleaf =>
            obtain ⟨sa, rsa, hsub_ok⟩ := foldl_sres_mem ch (fun c sa rsa => checkSievePairAux g32 revB excs fuel' c b sa rsa) _ h0 _ hsub
            exact ih (hchA _ hsub) hbV hsub_ok ha' hb' hleaf hlb
      | false =>
        rw [hb1] at h0; dsimp only at h0
        cases hbV with
        | leaf _ _ _ => dsimp only at h0; cases h0 rfl
        | node bB ch _ hchB =>
          dsimp only at h0
          intro ha' hb' hla hlb
          cases hlb with
          | node hsub hleaf =>
            obtain ⟨sa, rsa, hsub_ok⟩ := foldl_sres_mem ch (fun c sa rsa => checkSievePairAux g32 revB excs fuel' a c sa rsa) _ h0 _ hsub
            exact ih haV (hchB _ hsub) hsub_ok ha' hb' hla hleaf

theorem checkSievePair_sound {g32 : Nat} {revB : Bool} {excs : List (Nat × Nat)}
    {a b : SieveTree} (haV : TreeValid a) (hbV : TreeValid b)
    {s : Nat} {rs : List Nat} (h : checkSievePair g32 revB excs a b s rs ≠ SRes.fail) :
    TreesOverlap g32 revB a b excs :=
  checkSievePairAux_sound 80 haV hbV h

private theorem checkSieveLoop_sound {onlySym : Bool} {tA tB : SieveTree}
    (haV : TreeValid tA) (hbV : TreeValid tB)
    {allExcs : List (Nat × Nat × Nat)} :
    ∀ cnt gStart s rs,
      checkSieveLoop onlySym tA tB allExcs cnt gStart s rs ≠ SRes.fail →
      ∀ g, gStart ≤ g → g < gStart + cnt →
        (onlySym = true → g ≤ permInvRank g) →
        TreesOverlap (permToG32 g) onlySym tA tB (triplesFor g allExcs) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ g h1 h2; omega
  | succ cnt' ih =>
    intro gStart s rs h g hlo hhi hsym
    unfold checkSieveLoop at h
    obtain ⟨s1, rs1, hr1, hnext⟩ := sres_bind_ne_fail h
    by_cases hge : g = gStart
    · subst hge
      cases onlySym with
      | false =>
        dsimp only at hr1
        have hne : checkSievePair (permToG32 g) false (triplesFor g allExcs) tA tB s rs ≠ SRes.fail := by
          rw [hr1]; intro hc; cases hc
        exact checkSievePair_sound haV hbV hne
      | true =>
        have hle : Nat.ble g (permInvRank g) = true := Nat.ble_eq.mpr (hsym rfl)
        dsimp only at hr1; rw [hle] at hr1; dsimp only at hr1
        have hne : checkSievePair (permToG32 g) true (triplesFor g allExcs) tA tB s rs ≠ SRes.fail := by
          rw [hr1]; intro hc; cases hc
        exact checkSievePair_sound haV hbV hne
    · exact ih (gStart + 1) s1 rs1 hnext g (by omega) (by omega) hsym

private theorem sres_ne_fail_of_isDone {r : SRes} (h : r.isDone = true) : r ≠ SRes.fail := by
  intro hc; subst hc; cases h

theorem checkSieveRange_sound {gStart cnt : Nat} {skA skB : TreeSkel} {chunks : List Nat}
    (h : checkSieveRange gStart cnt false (evalTreeBs 40 skA) (evalTreeBs 40 skB) [] chunks = true) :
    ∀ g, gStart ≤ g → g < gStart + cnt → TreesOverlap (permToG32 g) false (evalTreeBs 40 skA) (evalTreeBs 40 skB) [] := by
  intro g hlo hhi
  exact checkSieveLoop_sound (evalTreeBs_valid 40 skA) (evalTreeBs_valid 40 skB) cnt gStart 1 chunks
    (sres_ne_fail_of_isDone h) g hlo hhi (fun hc => by cases hc)

theorem checkSieveRangeSym_sound {gStart cnt : Nat} {skA skB : TreeSkel} {chunks : List Nat}
    (h : checkSieveRange gStart cnt true (evalTreeBs 40 skA) (evalTreeBs 40 skB) [] chunks = true) :
    ∀ g, gStart ≤ g → g < gStart + cnt → g ≤ permInvRank g →
      TreesOverlap (permToG32 g) true (evalTreeBs 40 skA) (evalTreeBs 40 skB) [] := by
  intro g hlo hhi hsym
  exact checkSieveLoop_sound (evalTreeBs_valid 40 skA) (evalTreeBs_valid 40 skB) cnt gStart 1 chunks
    (sres_ne_fail_of_isDone h) g hlo hhi (fun _ => hsym)

theorem checkSieveRangeSymOff_sound {gStart cnt : Nat} {skA skB : TreeSkel}
    {allExcs : List (Nat × Nat × Nat)} {chunks : List Nat}
    (h : checkSieveRange gStart cnt true (evalTreeBs 40 skA) (evalTreeBs 40 skB) allExcs chunks = true) :
    ∀ g, gStart ≤ g → g < gStart + cnt → g ≤ permInvRank g →
      TreesOverlap (permToG32 g) true (evalTreeBs 40 skA) (evalTreeBs 40 skB) (triplesFor g allExcs) := by
  intro g hlo hhi hsym
  exact checkSieveLoop_sound (evalTreeBs_valid 40 skA) (evalTreeBs_valid 40 skB) cnt gStart 1 chunks
    (sres_ne_fail_of_isDone h) g hlo hhi (fun _ => hsym)

theorem rangeEmpty {P : Nat -> Prop} : ∀ g, 40320 ≤ g → g < 40320 → P g := fun _ h1 h2 => by omega

theorem rangeJoin {P : Nat -> Prop} {a b c : Nat}
    (h1 : ∀ g, a ≤ g → g < b → P g) (h2 : ∀ g, b ≤ g → g < c → P g) :
    ∀ g, a ≤ g → g < c → P g := fun g ha hc => by
  by_cases hlt : g < b
  · exact h1 g ha hlt
  · exact h2 g (by omega) hc

theorem rangeEmptySym {P : Nat -> Prop} : ∀ g, 40320 ≤ g → g < 40320 → g ≤ permInvRank g → P g :=
  fun _ h1 h2 _ => by omega

theorem rangeJoinSym {P : Nat -> Prop} {a b c : Nat}
    (h1 : ∀ g, a ≤ g → g < b → g ≤ permInvRank g → P g)
    (h2 : ∀ g, b ≤ g → g < c → g ≤ permInvRank g → P g) :
    ∀ g, a ≤ g → g < c → g ≤ permInvRank g → P g := fun g ha hc hs => by
  by_cases hlt : g < b
  · exact h1 g ha hlt hs
  · exact h2 g (by omega) hc hs

theorem rangeEmptySymOff (n : Nat) {P : Nat -> Prop} : ∀ g, n ≤ g → g < n → g ≤ permInvRank g → P g :=
  fun _ h1 h2 _ => by omega

theorem rangeJoinSymOff {P : Nat -> Prop} {a b c : Nat}
    (h1 : ∀ g, a ≤ g → g < b → g ≤ permInvRank g → P g)
    (h2 : ∀ g, b ≤ g → g < c → g ≤ permInvRank g → P g) :
    ∀ g, a ≤ g → g < c → g ≤ permInvRank g → P g := fun g ha hc hs => by
  by_cases hlt : g < b
  · exact h1 g ha hlt hs
  · exact h2 g (by omega) hc hs

end Superperm.SmallN.N8OverlapCore
