import Superperm.SmallN.N8Line1Match
import Superperm.SmallN.N8Line1DfaDefs
import Superperm.SmallN.N8Line1Local56
import Superperm.SmallN.N8Hit48Data1

/-!
# `n = 8` Line 1 v8c Ultra-Fast Pure-Kernel Verifier Core (512-bit `SRes` Chunks)
-/

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8Line1Core

open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Dict
open Superperm.SmallN.N8Line1Match
open Superperm.SmallN.N8Line1DfaDefs
open Superperm.SmallN.N8Line1Local56
open Superperm.SmallN.N8Hit48Data0
open Superperm.SmallN.N8Hit48Data1

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro he; subst he; rw [Nat.beq_refl] at h; cases h

/-! ## 3. Tiny-AST `v7c` Chunked-Stream Forward Verifier (`chkFwd`) -/

inductive SRes where
  | fail : SRes
  | ok (s : Nat) (rs : List Nat) : SRes

@[inline] noncomputable def SRes.bind (r : SRes) (k : Nat → List Nat → SRes) : SRes :=
  @SRes.rec (fun _ => SRes) SRes.fail k r

@[inline] def SRes.isDone : SRes → Bool
  | .ok 1 [] => true
  | _ => false

@[inline] noncomputable def pullS (s : Nat) (rs : List Nat) (k : Nat → List Nat → SRes) : SRes :=
  sel(Nat.beq s 1, @List.rec Nat (fun _ => SRes) SRes.fail (fun w ws _ => k w ws) rs, k s rs)

abbrev FastFn := Nat → Nat → Nat → Nat → List Nat → SRes
abbrev SlowFn := Nat → Nat → Nat → Nat → Nat → Nat → List Nat → SRes

noncomputable def inHits22 (y sc20 curLen curHist hist : Nat) : Bool :=
  hits22.any (fun h =>
    Nat.beq h.y y && Nat.beq h.sc20 sc20 &&
    Nat.beq h.curLen curLen && Nat.beq h.curHist curHist && Nat.beq h.hist hist)

noncomputable def fToSlow (goS : SlowFn) (nsc z d e19 ny nh s : Nat) (rs : List Nat) : SRes :=
  goS (packSlowSt nsc 0 2 0 0 z d 1 1 0 e19) ny 0 0 nh s rs

noncomputable def fGo12 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ1D2 y; let e19 := dfaStep0 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xd000000 y))
  sel(Nat.blt sc20 33, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 438 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 10) 1 2 e19 ny nh s rs)
noncomputable def fGo13 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ1D3 y; let e19 := dfaStep1 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xc000000 y))
  sel(Nat.blt sc20 42, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 493 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 19) 1 3 e19 ny nh s rs)
noncomputable def fGo22 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ2D2 y; let e19 := dfaStep2 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x15000000 y))
  sel(Nat.blt sc20 33, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 826 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 6) 2 2 e19 ny nh s rs)
noncomputable def fGo23 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ2D3 y; let e19 := dfaStep3 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x14000000 y))
  sel(Nat.blt sc20 38, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 881 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 15) 2 3 e19 ny nh s rs)
noncomputable def fGo32 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ3D2 y; let e19 := dfaStep4 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1d000000 y))
  sel(Nat.blt sc20 29, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1214 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 2) 3 2 e19 ny nh s rs)
noncomputable def fGo33 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ3D3 y; let e19 := dfaStep5 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1c000000 y))
  sel(Nat.blt sc20 34, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1269 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 11) 3 3 e19 ny nh s rs)
noncomputable def fGo42 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ4D2 y; let e19 := dfaStep6 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x25000000 y))
  sel(Nat.blt sc20 25, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1602 sc20)) ny nh s rs, fToSlow goS (Nat.add sc20 2) 4 2 e19 ny nh s rs)
noncomputable def fGo43 (goF : FastFn) (goS : SlowFn) (q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  let ny := stepZ4D3 y; let e19 := dfaStep7 q
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x24000000 y))
  sel(Nat.blt sc20 30, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1657 sc20)) ny nh s rs, fToSlow goS (Nat.sub sc20 7) 4 3 e19 ny nh s rs)

noncomputable def fChD2 (goF : FastFn) (goS : SlowFn) (m8 q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land m8 1) 0, SRes.ok s rs, fGo12 goF goS q sc20 invSh y hist s rs)).bind fun s1 rs1 =>
  (sel(Nat.beq (Nat.land m8 2) 0, SRes.ok s1 rs1, fGo22 goF goS q sc20 invSh y hist s1 rs1)).bind fun s2 rs2 =>
  (sel(Nat.beq (Nat.land m8 4) 0, SRes.ok s2 rs2, fGo32 goF goS q sc20 invSh y hist s2 rs2)).bind fun s3 rs3 =>
    sel(Nat.beq (Nat.land m8 8) 0, SRes.ok s3 rs3, fGo42 goF goS q sc20 invSh y hist s3 rs3)

noncomputable def fCh34 (goF : FastFn) (goS : SlowFn) (m8 q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land m8 4) 0, SRes.ok s rs, fGo32 goF goS q sc20 invSh y hist s rs)).bind fun s5 rs5 =>
  (sel(Nat.beq (Nat.land m8 64) 0, SRes.ok s5 rs5, fGo33 goF goS q sc20 invSh y hist s5 rs5)).bind fun s6 rs6 =>
  (sel(Nat.beq (Nat.land m8 8) 0, SRes.ok s6 rs6, fGo42 goF goS q sc20 invSh y hist s6 rs6)).bind fun s7 rs7 =>
    sel(Nat.beq (Nat.land m8 128) 0, SRes.ok s7 rs7, fGo43 goF goS q sc20 invSh y hist s7 rs7)

noncomputable def fCh12 (goF : FastFn) (goS : SlowFn) (m8 q sc20 invSh y hist s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land m8 1) 0, SRes.ok s rs, fGo12 goF goS q sc20 invSh y hist s rs)).bind fun s1 rs1 =>
  (sel(Nat.beq (Nat.land m8 16) 0, SRes.ok s1 rs1, fGo13 goF goS q sc20 invSh y hist s1 rs1)).bind fun s2 rs2 =>
  (sel(Nat.beq (Nat.land m8 2) 0, SRes.ok s2 rs2, fGo22 goF goS q sc20 invSh y hist s2 rs2)).bind fun s3 rs3 =>
    sel(Nat.beq (Nat.land m8 32) 0, SRes.ok s3 rs3, fGo23 goF goS q sc20 invSh y hist s3 rs3)

noncomputable def fChildren (goF : FastFn) (goS : SlowFn) (m8 st y hist s : Nat) (rs : List Nat) : SRes :=
  let sc20 := Nat.land st 63
  let q := Nat.land (Nat.shiftRight st 11) 16383
  let invSh := Nat.shiftLeft (inv32 y) 32
  sel(Nat.beq m8 8, fGo42 goF goS q sc20 invSh y hist s rs,
  sel(Nat.blt m8 16,
    sel(Nat.beq m8 12,
      (fGo32 goF goS q sc20 invSh y hist s rs).bind fun s1 rs1 => fGo42 goF goS q sc20 invSh y hist s1 rs1,
      fChD2 goF goS m8 q sc20 invSh y hist s rs),
    sel(Nat.beq (Nat.land m8 0x33) 0,
      fCh34 goF goS m8 q sc20 invSh y hist s rs,
      (fCh12 goF goS m8 q sc20 invSh y hist s rs).bind fun s1 rs1 => fCh34 goF goS m8 q sc20 invSh y hist s1 rs1)))

noncomputable def fCollBody (goF : FastFn) (goS : SlowFn) (m8 st y hist s1 : Nat) (rs : List Nat) (mr : Nat) : SRes :=
  sel(Nat.beq mr 0, SRes.fail,
    let m8' := Nat.land m8 (Nat.pred mr)
    sel(Nat.beq m8' 0, SRes.ok s1 rs, fChildren goF goS m8' st y hist s1 rs))

noncomputable def fColl (goF : FastFn) (goS : SlowFn) (m8 st y hist s : Nat) (rs : List Nat) : SRes :=
  let he := Nat.land (Nat.shiftRight mdFastHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s 1) 1023) 4)) 4095
  fCollBody goF goS m8 st y hist (Nat.shiftRight s (Nat.land he 15)) rs (matchFast (getSlot hist (Nat.shiftRight he 4)) y)

noncomputable def sDoD0 (goS : SlowFn) (sst y curY0 curHist hist ek p s : Nat) (rs : List Nat) : SRes :=
  let sc20 := Nat.land sst 127
  let zrun := Nat.land (Nat.shiftRight sst 19) 7
  let pz := Nat.land (Nat.shiftRight sst 22) 7
  let pd := Nat.land (Nat.shiftRight sst 25) 7
  let s5z := Nat.land (Nat.shiftRight sst 28) 1
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  let ny0 := sel(Nat.beq curLen 0, y, curY0)
  let nCurH := pushHist (packSlowEnt p 7 (inv32 (unseam5 p))) curHist
  let ns5z := sel(Nat.beq s5z 1 && Nat.beq ek 5, 1, 0)
  goS (packSlowSt (Nat.add sc20 4) 0 0 0 (Nat.add zrun 1) pz pd ns5z 1 (Nat.add curLen 1) (Nat.shiftRight sst 33))
      (excBlk6 p) ny0 nCurH hist s rs

noncomputable def sDoDPos (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p d k yExit s : Nat) (rs : List Nat) : SRes :=
  let sc20 := Nat.land sst 127
  let f := Nat.land (Nat.shiftRight sst 16) 3
  let zrun := Nat.land (Nat.shiftRight sst 19) 7
  let s5z := Nat.land (Nat.shiftRight sst 28) 1
  let started := Nat.land (Nat.shiftRight sst 29) 1
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  let isMac := (Nat.beq curLen 0 && Nat.beq ek 5) || (Nat.blt 0 curLen && Nat.beq s5z 1 && Nat.beq ek 5)
  let nh := sel(isMac,
    let my0 := sel(Nat.beq curLen 0, y, curY0)
    pushHist (packMacroEnt my0 curLen (Nat.add k 1) (inv32 my0)) hist,
    pushHist (packSlowEnt p (Nat.add k 1) (inv32 (unseam5 p))) (appendHist curLen curHist hist))
  let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
  let nf := sel(Nat.beq started 0 || Nat.beq f 0, sel(Nat.ble 2 d, 2, 1), sel(Nat.ble 2 d, 2, f))
  let np01 := sel((Nat.beq started 0 || Nat.beq f 0) && Nat.beq d 1, 1, 0)
  let npz := sel(Nat.beq f 0 && Nat.beq ek 5 && (Nat.beq s5z 1 || Nat.beq started 0), zrun, 0)
  let pz2 := sel(Nat.ble npz 4, npz, 4)
  let nidx := Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
  let ne19 := sel(isMac && Nat.ble 1 curLen && Nat.ble curLen 4 && (Nat.beq d 2 || Nat.beq d 3),
    dfaStep (Nat.lor (Nat.shiftLeft (Nat.sub curLen 1) 1) (Nat.sub d 2)) (Nat.land (Nat.shiftRight sst 33) 16383), 0)
  sel(Nat.beq nf 2 && Nat.beq np01 0 && Nat.blt nsc (fastMax nidx),
    goF (Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft nidx 6) nsc)) yExit nh s rs,
    goS (packSlowSt nsc 0 nf np01 0 pz2 d 1 1 0 ne19) yExit 0 0 nh s rs)

noncomputable def sKHigh (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p wmE s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land wmE 8) 0, SRes.ok s rs, sDoDPos goF goS sst y curY0 curHist hist ek p 3 3 (excBlk3 p) s rs)).bind fun s3 rs3 =>
  (sel(Nat.beq (Nat.land wmE 16) 0, SRes.ok s3 rs3, sDoDPos goF goS sst y curY0 curHist hist ek p 4 2 (excBlk2 p) s3 rs3)).bind fun s4 rs4 =>
  (sel(Nat.beq (Nat.land wmE 32) 0, SRes.ok s4 rs4, sDoDPos goF goS sst y curY0 curHist hist ek p 5 1 (excBlk1 p) s4 rs4)).bind fun s5 rs5 =>
    sel(Nat.beq (Nat.land wmE 64) 0, SRes.ok s5 rs5, sDoDPos goF goS sst y curY0 curHist hist ek p 6 0 (excBlk0 p) s5 rs5)

noncomputable def sKUnroll (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p wmE s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land wmE 1) 0, SRes.ok s rs, sDoD0 goS sst y curY0 curHist hist ek p s rs)).bind fun s0 rs0 =>
  (sel(Nat.beq (Nat.land wmE 2) 0, SRes.ok s0 rs0, sDoDPos goF goS sst y curY0 curHist hist ek p 1 5 (excBlk5 p) s0 rs0)).bind fun s1 rs1 =>
  (sel(Nat.beq (Nat.land wmE 4) 0, SRes.ok s1 rs1, sDoDPos goF goS sst y curY0 curHist hist ek p 2 4 (excBlk4 p) s1 rs1)).bind fun s2 rs2 =>
    sel(Nat.blt wmE 8, SRes.ok s2 rs2, sKHigh goF goS sst y curY0 curHist hist ek p wmE s2 rs2)

noncomputable def sEkCollBody (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p wm s1 : Nat) (rs : List Nat) (mr : Nat) : SRes :=
  sel(Nat.beq mr 0, SRes.fail,
    let wmE := Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 (Nat.pred mr))))
    sel(Nat.beq wmE 0, SRes.ok s1 rs, sKUnroll goF goS sst y curY0 curHist hist ek p wmE s1 rs))

noncomputable def sEkRun (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek wm s : Nat) (rs : List Nat) : SRes :=
  let p := seam8 y ek
  pullS s rs fun s0 rs0 =>
    sel(Nat.beq (Nat.land s0 1) 0,
      sKUnroll goF goS sst y curY0 curHist hist ek p wm (Nat.shiftRight s0 1) rs0,
      let he := Nat.land (Nat.shiftRight mdSlowHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s0 1) 1023) 4)) 4095
      let curLen := Nat.land (Nat.shiftRight sst 30) 7
      sEkCollBody goF goS sst y curY0 curHist hist ek p wm (Nat.shiftRight s0 (Nat.land he 15)) rs0
        (matchSlow (getSlowSlot curLen curHist hist (Nat.shiftRight he 4)) (unseam5 p)))

noncomputable def sStepBody (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist s : Nat) (rs : List Nat) (m42 : Nat) : SRes :=
  sel(Nat.beq m42 0, SRes.ok s rs,
    sel(Nat.beq (Nat.land m42 0x7ffffffff) 0,
      sEkRun goF goS sst y curY0 curHist hist 5 (Nat.land (Nat.shiftRight m42 35) 127) s rs,
      let w0 := Nat.land m42 127
      (sel(Nat.beq w0 0, SRes.ok s rs, sEkRun goF goS sst y curY0 curHist hist 0 w0 s rs)).bind fun s0 rs0 =>
      let w1 := Nat.land (Nat.shiftRight m42 7) 127
      (sel(Nat.beq w1 0, SRes.ok s0 rs0, sEkRun goF goS sst y curY0 curHist hist 1 w1 s0 rs0)).bind fun s1 rs1 =>
      let w2 := Nat.land (Nat.shiftRight m42 14) 127
      (sel(Nat.beq w2 0, SRes.ok s1 rs1, sEkRun goF goS sst y curY0 curHist hist 2 w2 s1 rs1)).bind fun s2 rs2 =>
      let w3 := Nat.land (Nat.shiftRight m42 21) 127
      (sel(Nat.beq w3 0, SRes.ok s2 rs2, sEkRun goF goS sst y curY0 curHist hist 3 w3 s2 rs2)).bind fun s3 rs3 =>
      let w4 := Nat.land (Nat.shiftRight m42 28) 127
      (sel(Nat.beq w4 0, SRes.ok s3 rs3, sEkRun goF goS sst y curY0 curHist hist 4 w4 s3 rs3)).bind fun s4 rs4 =>
      let w5 := Nat.land (Nat.shiftRight m42 35) 127
      sel(Nat.beq w5 0, SRes.ok s4 rs4, sEkRun goF goS sst y curY0 curHist hist 5 w5 s4 rs4)))

@[inline] noncomputable def slowFwdM42 (sc20 f p01 zrun pz pd s5z started : Nat) : Nat :=
  let useLoc := Nat.beq started 1 && Nat.beq s5z 1 && Nat.ble 1 pd && Nat.ble pd 6 &&
    Nat.ble zrun 4 && Nat.ble 8 sc20 && Nat.ble sc20 66
  sel(useLoc,
    let pzC := sel(Nat.ble pz 4, pz, 4)
    let fc := sel(Nat.beq zrun 0, sel(Nat.beq f 2, 2, p01), Nat.add zrun 2)
    smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 (Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1))) fc) 6) (Nat.sub sc20 8)),
    let raw := Nat.mul (fwdRuleMask sc20 f p01 zrun started) 0x810204081
    sel(Nat.ble 1 zrun, Nat.land raw 0x3ffefdfbf7e, raw))

noncomputable def sStep (goF : FastFn) (goS : SlowFn) : SlowFn :=
  fun sst y curY0 curHist hist s rs =>
    let sc20 := Nat.land sst 127
    let f := Nat.land (Nat.shiftRight sst 16) 3
    let p01 := Nat.land (Nat.shiftRight sst 18) 1
    let zrun := Nat.land (Nat.shiftRight sst 19) 7
    let s5z := Nat.land (Nat.shiftRight sst 28) 1
    let started := Nat.land (Nat.shiftRight sst 29) 1
    sel(Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 && Nat.beq zrun 0 &&
        Nat.ble sc20 36 && Nat.blt sc20 (Nat.shiftRight sst 47), SRes.ok s rs,
      let curLen := Nat.land (Nat.shiftRight sst 30) 7
      let hitOk := sel(Nat.beq started 1 && Nat.beq f 0 && Nat.ble 56 sc20,
        inHits48 y sc20 curLen curHist hist, true)
      sel(hitOk,
        let pz := Nat.land (Nat.shiftRight sst 22) 7
        let pd := Nat.land (Nat.shiftRight sst 25) 7
        let m42 := slowFwdM42 sc20 f p01 zrun pz pd s5z started
        let pzC := sel(Nat.ble pz 4, pz, 4)
        let idx := Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1)
        let doHyb := Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 &&
          Nat.beq zrun 0 && Nat.beq curLen 0 && Nat.ble 1 pd && Nat.ble pd 6 &&
          Nat.blt sc20 (fastZ1Max idx) && !(Nat.beq (Nat.land m42 0x800000000) 0)
        sel(doHyb,
          (sStepBody goF goS sst y curY0 curHist hist s rs (Nat.land m42 0x3f7ffffffff)).bind fun s1 rs1 =>
            goF (Nat.lor (Nat.shiftLeft (Nat.shiftRight sst 33) 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) y hist s1 rs1,
          sStepBody goF goS sst y curY0 curHist hist s rs m42),
        SRes.fail))

noncomputable def fStepBody (goF : FastFn) (goS : SlowFn) (st y hist s : Nat) (rs : List Nat) : SRes :=
  sel(Nat.blt (Nat.land st 63) (Nat.shiftRight st 25), SRes.ok s rs,
    let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255
    sel(Nat.beq m8 0, SRes.ok s rs,
      pullS s rs fun s0 rs0 =>
        sel(Nat.beq (Nat.land s0 1) 0,
          fChildren goF goS m8 st y hist (Nat.shiftRight s0 1) rs0,
          fColl goF goS m8 st y hist s0 rs0)))

noncomputable def chkFwd (fuel : Nat) : FastFn × SlowFn :=
  @Nat.rec (fun _ => FastFn × SlowFn)
    (fun _ _ _ _ _ => SRes.fail, fun _ _ _ _ _ _ _ => SRes.fail)
    (fun _ ih => (fStepBody ih.1 ih.2, sStep ih.1 ih.2))
    fuel

/-! ## 4. Forward Semantic Safety & `chkFwd_sound` -/

def SafeFwdChild (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (st y hist z d : Nat) : Prop :=
  let sc20 := Nat.land st 63
  let q := Nat.land (Nat.shiftRight st 11) 16383
  let invSh := Nat.shiftLeft (inv32 y) 32
  match z, d with
  | 1, 2 =>
    let ny := stepZ1D2 y; let e19 := dfaStep0 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xd000000 y))
    if sc20 < 33 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 438 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 10) 0 2 0 0 1 2 1 1 0 e19) ny 0 0 nh
  | 1, 3 =>
    let ny := stepZ1D3 y; let e19 := dfaStep1 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0xc000000 y))
    if sc20 < 42 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 493 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 19) 0 2 0 0 1 3 1 1 0 e19) ny 0 0 nh
  | 2, 2 =>
    let ny := stepZ2D2 y; let e19 := dfaStep2 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x15000000 y))
    if sc20 < 33 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 826 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 6) 0 2 0 0 2 2 1 1 0 e19) ny 0 0 nh
  | 2, 3 =>
    let ny := stepZ2D3 y; let e19 := dfaStep3 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x14000000 y))
    if sc20 < 38 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 881 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 15) 0 2 0 0 2 3 1 1 0 e19) ny 0 0 nh
  | 3, 2 =>
    let ny := stepZ3D2 y; let e19 := dfaStep4 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1d000000 y))
    if sc20 < 29 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1214 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 2) 0 2 0 0 3 2 1 1 0 e19) ny 0 0 nh
  | 3, 3 =>
    let ny := stepZ3D3 y; let e19 := dfaStep5 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x1c000000 y))
    if sc20 < 34 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1269 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 11) 0 2 0 0 3 3 1 1 0 e19) ny 0 0 nh
  | 4, 2 =>
    let ny := stepZ4D2 y; let e19 := dfaStep6 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x25000000 y))
    if sc20 < 25 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1602 sc20)) ny nh else PS (packSlowSt (Nat.add sc20 2) 0 2 0 0 4 2 1 1 0 e19) ny 0 0 nh
  | 4, 3 =>
    let ny := stepZ4D3 y; let e19 := dfaStep7 q; let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor 0x24000000 y))
    if sc20 < 30 then PF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add 1657 sc20)) ny nh else PS (packSlowSt (Nat.sub sc20 7) 0 2 0 0 4 3 1 1 0 e19) ny 0 0 nh
  | _, _ => True

def SafeFwdMask (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (m8 st y hist : Nat) : Prop :=
  (Nat.land m8 1 ≠ 0 → SafeFwdChild PF PS st y hist 1 2) ∧
  (Nat.land m8 16 ≠ 0 → SafeFwdChild PF PS st y hist 1 3) ∧
  (Nat.land m8 2 ≠ 0 → SafeFwdChild PF PS st y hist 2 2) ∧
  (Nat.land m8 32 ≠ 0 → SafeFwdChild PF PS st y hist 2 3) ∧
  (Nat.land m8 4 ≠ 0 → SafeFwdChild PF PS st y hist 3 2) ∧
  (Nat.land m8 64 ≠ 0 → SafeFwdChild PF PS st y hist 3 3) ∧
  (Nat.land m8 8 ≠ 0 → SafeFwdChild PF PS st y hist 4 2) ∧
  (Nat.land m8 128 ≠ 0 → SafeFwdChild PF PS st y hist 4 3)

def SafeFwdSlowStep (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (sst y curY0 curHist hist ek p d : Nat) : Prop :=
  let sc20 := Nat.land sst 127
  let f := Nat.land (Nat.shiftRight sst 16) 3
  let zrun := Nat.land (Nat.shiftRight sst 19) 7
  let pz := Nat.land (Nat.shiftRight sst 22) 7
  let pd := Nat.land (Nat.shiftRight sst 25) 7
  let s5z := Nat.land (Nat.shiftRight sst 28) 1
  let started := Nat.land (Nat.shiftRight sst 29) 1
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  if d = 0 then
    let ny0 := bif Nat.beq curLen 0 then y else curY0
    let nCurH := pushHist (packSlowEnt p 7 (inv32 (unseam5 p))) curHist
    let ns5z := bif (Nat.beq s5z 1 && Nat.beq ek 5) then 1 else 0
    PS (packSlowSt (Nat.add sc20 4) 0 0 0 (Nat.add zrun 1) pz pd ns5z 1 (Nat.add curLen 1) (Nat.shiftRight sst 33))
      (excBlk6 p) ny0 nCurH hist
  else
    let k := Nat.sub 6 d
    let yExit := match d with
      | 1 => excBlk5 p | 2 => excBlk4 p | 3 => excBlk3 p
      | 4 => excBlk2 p | 5 => excBlk1 p | _ => excBlk0 p
    let isMac := (Nat.beq curLen 0 && Nat.beq ek 5) || (Nat.blt 0 curLen && Nat.beq s5z 1 && Nat.beq ek 5)
    let nh := bif isMac then
      let my0 := bif Nat.beq curLen 0 then y else curY0
      pushHist (packMacroEnt my0 curLen (Nat.add k 1) (inv32 my0)) hist
    else
      pushHist (packSlowEnt p (Nat.add k 1) (inv32 (unseam5 p))) (appendHist curLen curHist hist)
    let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
    let nf := bif (Nat.beq started 0 || Nat.beq f 0) then (bif Nat.ble 2 d then 2 else 1) else (bif Nat.ble 2 d then 2 else f)
    let np01 := bif ((Nat.beq started 0 || Nat.beq f 0) && Nat.beq d 1) then 1 else 0
    let npz := bif (Nat.beq f 0 && Nat.beq ek 5 && (Nat.beq s5z 1 || Nat.beq started 0)) then zrun else 0
    let pz2 := bif Nat.ble npz 4 then npz else 4
    let nidx := Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
    let ne19 := bif (isMac && Nat.ble 1 curLen && Nat.ble curLen 4 && (Nat.beq d 2 || Nat.beq d 3)) then
      dfaStep (Nat.lor (Nat.shiftLeft (Nat.sub curLen 1) 1) (Nat.sub d 2)) (Nat.land (Nat.shiftRight sst 33) 16383) else 0
    if (Nat.beq nf 2 && Nat.beq np01 0 && Nat.blt nsc (fastMax nidx)) = true then
      PF (Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft nidx 6) nsc)) yExit nh
    else
      PS (packSlowSt nsc 0 nf np01 0 pz2 d 1 1 0 ne19) yExit 0 0 nh

def SafeFwdSlowEk (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (sst y curY0 curHist hist ek wm : Nat) : Prop :=
  wm = 0 ∨
  let p := seam8 y ek
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  (∀ d ≤ 6, Nat.land wm (Nat.shiftLeft 1 d) ≠ 0 → SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p d) ∨
  ∃ md sCol, EntCollSlow (getSlowSlot curLen curHist hist md) (unseam5 p) sCol ∧
    ∀ d ≤ 6, Nat.land (Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 sCol)))) (Nat.shiftLeft 1 d) ≠ 0 →
      SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p d

def SafeFwdPair : Nat → (Nat → Nat → Nat → Prop) × (Nat → Nat → Nat → Nat → Nat → Prop)
  | 0 => (fun _ _ _ => False, fun _ _ _ _ _ => False)
  | fuel + 1 =>
    let ih := SafeFwdPair fuel
    (fun st y hist =>
      let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255
      let sc20 := Nat.land st 63
      sc20 < Nat.shiftRight st 25 ∨
      m8 = 0 ∨
      SafeFwdMask ih.1 ih.2 m8 st y hist ∨
      ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeFwdMask ih.1 ih.2 (Nat.land m8 km) st y hist,
     fun sst y curY0 curHist hist =>
      let sc20 := Nat.land sst 127
      let f := Nat.land (Nat.shiftRight sst 16) 3
      let p01 := Nat.land (Nat.shiftRight sst 18) 1
      let zrun := Nat.land (Nat.shiftRight sst 19) 7
      let pz := Nat.land (Nat.shiftRight sst 22) 7
      let pd := Nat.land (Nat.shiftRight sst 25) 7
      let s5z := Nat.land (Nat.shiftRight sst 28) 1
      let started := Nat.land (Nat.shiftRight sst 29) 1
      let curLen := Nat.land (Nat.shiftRight sst 30) 7
      (started = 1 ∧ s5z = 1 ∧ f = 2 ∧ p01 = 0 ∧ zrun = 0 ∧ sc20 ≤ 36 ∧ sc20 < Nat.shiftRight sst 47) ∨
      (((started = 1 ∧ f = 0 ∧ 56 ≤ sc20) → inHits48 y sc20 curLen curHist hist = true) ∧
       let m42 := slowFwdM42 sc20 f p01 zrun pz pd s5z started
       let pzC := sel(Nat.ble pz 4, pz, 4)
       let idx := Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1)
       let doHyb := Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 &&
         Nat.beq zrun 0 && Nat.beq curLen 0 && Nat.ble 1 pd && Nat.ble pd 6 &&
         Nat.blt sc20 (fastZ1Max idx) && !(Nat.beq (Nat.land m42 0x800000000) 0)
       if doHyb = true then
         (∀ ek < 6, SafeFwdSlowEk ih.1 ih.2 sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight (Nat.land m42 0x3f7ffffffff) (Nat.mul 7 ek)) 127)) ∧
         ih.1 (Nat.lor (Nat.shiftLeft (Nat.shiftRight sst 33) 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) y hist
       else
         ∀ ek < 6, SafeFwdSlowEk ih.1 ih.2 sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127)))

def SafeFwdFast (fuel st y hist : Nat) : Prop := (SafeFwdPair fuel).1 st y hist
def SafeFwdSlow (fuel sst y curY0 curHist hist : Nat) : Prop := (SafeFwdPair fuel).2 sst y curY0 curHist hist

private theorem if_imp {p : Prop} [Decidable p] {a b a' b' : Prop}
    (ha : a → a') (hb : b → b') (h : if p then a else b) : if p then a' else b' := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h ⊢
  · exact ha h
  · exact hb h

private theorem sres_ne_fail_of_isDone {r : SRes} (h : r.isDone = true) : r ≠ SRes.fail := by
  cases r with
  | fail => cases h
  | ok _ _ => intro hc; cases hc

private theorem sres_bind {r : SRes} {k : Nat → List Nat → SRes}
    (h : SRes.bind r k ≠ SRes.fail) : ∃ s rs, r = SRes.ok s rs ∧ k s rs ≠ SRes.fail := by
  cases r with
  | fail => exact absurd rfl h
  | ok s rs => exact ⟨s, rs, rfl, h⟩

private theorem sres_bind_ne {r : SRes} {k : Nat → List Nat → SRes}
    (h : SRes.bind r k ≠ SRes.fail) : r ≠ SRes.fail ∧ ∃ s rs, k s rs ≠ SRes.fail := by
  rcases sres_bind h with ⟨s, rs, rfl, hk⟩
  exact ⟨fun hc => (by cases hc), s, rs, hk⟩

private theorem pullS_sound {s : Nat} {rs : List Nat} {k : Nat → List Nat → SRes}
    (h : pullS s rs k ≠ SRes.fail) : ∃ s' rs', k s' rs' ≠ SRes.fail := by
  unfold pullS at h; rw [cond_rec] at h
  cases hb : Nat.beq s 1 with
  | false => rw [hb] at h; exact ⟨s, rs, h⟩
  | true =>
    rw [hb] at h; dsimp only [Bool.cond_true] at h
    cases rs with
    | nil => exact absurd rfl h
    | cons w ws => exact ⟨w, ws, h⟩

private theorem sel_blt_imp {a b : Nat} {x y : SRes} {P Q : Prop}
    (hx : x ≠ SRes.fail → P) (hy : y ≠ SRes.fail → Q) (h : sel(Nat.blt a b, x, y) ≠ SRes.fail) :
    if a < b then P else Q := by
  rw [cond_rec] at h
  cases hlt : Nat.blt a b with
  | true =>
    rw [hlt] at h; have h1 : a < b := Nat.le_of_ble_eq_true hlt
    simp only [h1, ↓reduceIte]; exact hx h
  | false =>
    rw [hlt] at h
    have h1 : ¬ a < b := fun q => by have h' : a.blt b = true := Nat.ble_eq.mpr q; rw [h'] at hlt; cases hlt
    simp only [h1, ↓reduceIte]; exact hy h

private theorem SafeFwdPair_mono : ∀ fuel,
    (∀ st y hist, (SafeFwdPair fuel).1 st y hist → (SafeFwdPair (fuel + 1)).1 st y hist) ∧
    (∀ sst y curY0 curHist hist, (SafeFwdPair fuel).2 sst y curY0 curHist hist → (SafeFwdPair (fuel + 1)).2 sst y curY0 curHist hist)
  | 0 => ⟨fun _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h⟩
  | fuel + 1 =>
    let ⟨ihF, ihS⟩ := SafeFwdPair_mono fuel
    have hCh : ∀ st y hist z d, SafeFwdChild (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 st y hist z d →
        SafeFwdChild (SafeFwdPair (fuel + 1)).1 (SafeFwdPair (fuel + 1)).2 st y hist z d := by
      intro st y hist z d h; unfold SafeFwdChild at h ⊢
      match z with
      | 1 => match d with | 2 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 3 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 0 | 1 | _ + 4 => exact True.intro
      | 2 => match d with | 2 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 3 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 0 | 1 | _ + 4 => exact True.intro
      | 3 => match d with | 2 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 3 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 0 | 1 | _ + 4 => exact True.intro
      | 4 => match d with | 2 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 3 => exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h | 0 | 1 | _ + 4 => exact True.intro
      | 0 | _ + 5 => exact True.intro
    have hMk : ∀ m8 st y hist, SafeFwdMask (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 m8 st y hist →
        SafeFwdMask (SafeFwdPair (fuel + 1)).1 (SafeFwdPair (fuel + 1)).2 m8 st y hist := by
      intro m8 st y hist ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨fun a => hCh _ _ _ _ _ (h1 a), fun a => hCh _ _ _ _ _ (h2 a),
        fun a => hCh _ _ _ _ _ (h3 a), fun a => hCh _ _ _ _ _ (h4 a),
        fun a => hCh _ _ _ _ _ (h5 a), fun a => hCh _ _ _ _ _ (h6 a),
        fun a => hCh _ _ _ _ _ (h7 a), fun a => hCh _ _ _ _ _ (h8 a)⟩
    have hSt : ∀ sst y curY0 curHist hist ek p d,
        SafeFwdSlowStep (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 sst y curY0 curHist hist ek p d →
        SafeFwdSlowStep (SafeFwdPair (fuel + 1)).1 (SafeFwdPair (fuel + 1)).2 sst y curY0 curHist hist ek p d := by
      intro sst y curY0 curHist hist ek p d h
      unfold SafeFwdSlowStep at h ⊢
      exact if_imp (ihS _ _ _ _ _) (if_imp (ihF _ _ _) (ihS _ _ _ _ _)) h
    ⟨fun st y hist h => by
      rcases h with h0 | hk | hm | ⟨md, km, hc, hm⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl (hMk _ _ _ _ hm)))
      · exact Or.inr (Or.inr (Or.inr ⟨md, km, hc, hMk _ _ _ _ hm⟩)),
     fun sst y curY0 curHist hist hs => by
      rcases hs with hac | ⟨hh, hek⟩
      · exact Or.inl hac
      · refine Or.inr ⟨hh, if_imp (fun ⟨ha, hb⟩ => ⟨fun ek hlt => ?_, ihF _ _ _ hb⟩) (fun ha ek hlt => ?_) hek⟩
        · rcases ha ek hlt with h0 | hno | ⟨md, sCol, hc, hcol⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl (fun d hd hm => hSt _ _ _ _ _ _ _ _ (hno d hd hm)))
          · exact Or.inr (Or.inr ⟨md, sCol, hc, fun d hd hm => hSt _ _ _ _ _ _ _ _ (hcol d hd hm)⟩)
        · rcases ha ek hlt with h0 | hno | ⟨md, sCol, hc, hcol⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl (fun d hd hm => hSt _ _ _ _ _ _ _ _ (hno d hd hm)))
          · exact Or.inr (Or.inr ⟨md, sCol, hc, fun d hd hm => hSt _ _ _ _ _ _ _ _ (hcol d hd hm)⟩)⟩

theorem SafeFwdFast_le {f1 f2 : Nat} (hle : f1 ≤ f2) {st y hist : Nat}
    (h : SafeFwdFast f1 st y hist) : SafeFwdFast f2 st y hist := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (SafeFwdPair_mono _).1 _ _ _ ih

theorem SafeFwdSlow_le {f1 f2 : Nat} (hle : f1 ≤ f2) {sst y curY0 curHist hist : Nat}
    (h : SafeFwdSlow f1 sst y curY0 curHist hist) : SafeFwdSlow f2 sst y curY0 curHist hist := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (SafeFwdPair_mono _).2 _ _ _ _ _ ih

private theorem sres_seq_step {f : Nat → List Nat → SRes} {P : Prop} {s : Nat} {rs : List Nat} {c : Bool}
    (hf : ∀ x xs, f x xs ≠ SRes.fail → P) (hne : sel(c, SRes.ok s rs, f s rs) ≠ SRes.fail) :
    c = false → P := by
  intro hc; rw [cond_rec, hc] at hne; exact hf s rs hne

private theorem sres_guard_nat {r : Nat} {k : SRes} (h : sel(Nat.beq r 0, SRes.fail, k) ≠ SRes.fail) :
    r ≠ 0 ∧ k ≠ SRes.fail := by
  rw [cond_rec] at h
  cases hr : Nat.beq r 0 with
  | true => rw [hr] at h; exact absurd rfl h
  | false => rw [hr] at h; exact ⟨ne_of_beq_false hr, h⟩

private theorem fGo_all_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (st y hist s : Nat) (rs : List Nat) :
    let sc20 := Nat.land st 63
    let q := Nat.land (Nat.shiftRight st 11) 16383
    let invSh := Nat.shiftLeft (inv32 y) 32
    (fGo12 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 1 2) ∧
    (fGo13 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 1 3) ∧
    (fGo22 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 2 2) ∧
    (fGo23 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 2 3) ∧
    (fGo32 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 3 2) ∧
    (fGo33 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 3 3) ∧
    (fGo42 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 4 2) ∧
    (fGo43 goF goS q sc20 invSh y hist s rs ≠ SRes.fail → SafeFwdChild PF PS st y hist 4 3) := by
  refine ⟨fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h,
    fun h => sel_blt_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h⟩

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
    have h1 := congrArg (fun n => n.testBit i) h
    have h2 := congrArg (fun n => n.testBit i) hbb
    rw [Nat.zero_testBit] at h1
    change (m8 &&& 0x33).testBit i = false at h1
    change (b &&& 0x33).testBit i = b.testBit i at h2
    rw [Nat.testBit_and] at h1 h2
    cases hbi : b.testBit i <;> simp_all
  exact ⟨step 1 rfl, step 16 rfl, step 2 rfl, step 32 rfl⟩

private theorem fChD2_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (hlt : m8 < 16)
    (h : fChD2 goF goS m8 (Nat.land (Nat.shiftRight st 11) 16383)
      (Nat.land st 63) (Nat.shiftLeft (inv32 y) 32) y hist s rs ≠ SRes.fail) :
    SafeFwdMask PF PS m8 st y hist := by
  have ⟨h16, h32, h64, h128⟩ := m8_lt_16_hi m8 hlt
  unfold fChD2 at h
  have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h
  have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
  have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
  have p1 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).1 hx) hr1
  have p2 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.1 hx) hr2
  have p3 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.2.1 hx) hr3
  have p4 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.2.2.2.1 hx) h4
  exact ⟨fun a => p1 (beq_false_of_ne a), fun a => absurd h16 a,
    fun a => p2 (beq_false_of_ne a), fun a => absurd h32 a,
    fun a => p3 (beq_false_of_ne a), fun a => absurd h64 a,
    fun a => p4 (beq_false_of_ne a), fun a => absurd h128 a⟩

private theorem fCh12_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat)
    (h : fCh12 goF goS m8 (Nat.land (Nat.shiftRight st 11) 16383)
      (Nat.land st 63) (Nat.shiftLeft (inv32 y) 32) y hist s rs ≠ SRes.fail) :
    (Nat.land m8 1 ≠ 0 → SafeFwdChild PF PS st y hist 1 2) ∧
    (Nat.land m8 16 ≠ 0 → SafeFwdChild PF PS st y hist 1 3) ∧
    (Nat.land m8 2 ≠ 0 → SafeFwdChild PF PS st y hist 2 2) ∧
    (Nat.land m8 32 ≠ 0 → SafeFwdChild PF PS st y hist 2 3) := by
  unfold fCh12 at h
  have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h
  have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
  have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
  have p1 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).1 hx) hr1
  have p2 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.1 hx) hr2
  have p3 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.1 hx) hr3
  have p4 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.1 hx) h4
  exact ⟨fun a => p1 (beq_false_of_ne a), fun a => p2 (beq_false_of_ne a),
    fun a => p3 (beq_false_of_ne a), fun a => p4 (beq_false_of_ne a)⟩

private theorem fCh34_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat)
    (h : fCh34 goF goS m8 (Nat.land (Nat.shiftRight st 11) 16383)
      (Nat.land st 63) (Nat.shiftLeft (inv32 y) 32) y hist s rs ≠ SRes.fail) :
    (Nat.land m8 4 ≠ 0 → SafeFwdChild PF PS st y hist 3 2) ∧
    (Nat.land m8 64 ≠ 0 → SafeFwdChild PF PS st y hist 3 3) ∧
    (Nat.land m8 8 ≠ 0 → SafeFwdChild PF PS st y hist 4 2) ∧
    (Nat.land m8 128 ≠ 0 → SafeFwdChild PF PS st y hist 4 3) := by
  unfold fCh34 at h
  have ⟨hr5, s5, rs5, h6⟩ := sres_bind_ne h
  have ⟨hr6, s6, rs6, h7⟩ := sres_bind_ne h6
  have ⟨hr7, s7, rs7, h8⟩ := sres_bind_ne h7
  have p5 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.2.1 hx) hr5
  have p6 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.2.2.1 hx) hr6
  have p7 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.2.2.2.1 hx) hr7
  have p8 := sres_seq_step (fun x xs hx => (fGo_all_sound hF hS st y hist x xs).2.2.2.2.2.2.2 hx) h8
  exact ⟨fun a => p5 (beq_false_of_ne a), fun a => p6 (beq_false_of_ne a),
    fun a => p7 (beq_false_of_ne a), fun a => p8 (beq_false_of_ne a)⟩

private theorem fChildren_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (h : fChildren goF goS m8 st y hist s rs ≠ SRes.fail) :
    SafeFwdMask PF PS m8 st y hist := by
  unfold fChildren at h; dsimp only at h; rw [cond_rec] at h
  cases h8 : Nat.beq m8 8 with
  | true =>
    rw [h8] at h; have ⟨a, b, c, d, e, f, g⟩ := m8_eq_8_bits m8 (Nat.eq_of_beq_eq_true h8)
    exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q,
      fun q => absurd e q, fun q => absurd f q, fun _ => (fGo_all_sound hF hS st y hist s rs).2.2.2.2.2.2.1 h,
      fun q => absurd g q⟩
  | false =>
    rw [h8] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases h16 : Nat.blt m8 16 with
    | true =>
      rw [h16] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
      cases h12 : Nat.beq m8 12 with
      | true =>
        rw [h12] at h; dsimp only [Bool.cond_true] at h
        have ⟨hr, s1, rs1, hr2⟩ := sres_bind_ne h
        have ⟨a, b, c, d, f, g⟩ := m8_eq_12_bits m8 (Nat.eq_of_beq_eq_true h12)
        exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q,
          fun _ => (fGo_all_sound hF hS st y hist s rs).2.2.2.2.1 hr, fun q => absurd f q,
          fun _ => (fGo_all_sound hF hS st y hist s1 rs1).2.2.2.2.2.2.1 hr2, fun q => absurd g q⟩
      | false =>
        rw [h12] at h; exact fChD2_sound hF hS m8 st y hist s rs (Nat.le_of_ble_eq_true h16) h
    | false =>
      rw [h16] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
      cases h33 : Nat.beq (Nat.land m8 0x33) 0 with
      | true =>
        rw [h33] at h
        have ⟨a, b, c, d⟩ := m8_land_33_zero m8 (Nat.eq_of_beq_eq_true h33)
        have ⟨p5, p6, p7, p8⟩ := fCh34_sound hF hS m8 st y hist s rs h
        exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q, p5, p6, p7, p8⟩
      | false =>
        rw [h33] at h; dsimp only [Bool.cond_false] at h
        have ⟨hr, s1, rs1, hr2⟩ := sres_bind_ne h
        have ⟨p1, p2, p3, p4⟩ := fCh12_sound hF hS m8 st y hist s rs hr
        have ⟨p5, p6, p7, p8⟩ := fCh34_sound hF hS m8 st y hist s1 rs1 hr2
        exact ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩

private theorem SafeFwdMask_zero {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (st y hist : Nat) : SafeFwdMask PF PS 0 st y hist :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
   fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩

private theorem fCollBody_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s1 : Nat) (rs : List Nat) (md mr : Nat)
    (hmr_eq : matchFast (getSlot hist md) y = mr)
    (h : fCollBody goF goS m8 st y hist s1 rs mr ≠ SRes.fail) :
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeFwdMask PF PS (Nat.land m8 km) st y hist := by
  unfold fCollBody at h; dsimp only at h
  have ⟨hmr, h2⟩ := sres_guard_nat h
  have hc := matchFast_sound (getSlot hist md) y (hmr_eq.symm ▸ hmr)
  rw [hmr_eq] at hc
  refine ⟨md, Nat.pred mr, hc, ?_⟩
  rw [cond_rec] at h2
  cases hm0 : Nat.beq (Nat.land m8 (Nat.pred mr)) 0 with
  | true =>
    rw [Nat.eq_of_beq_eq_true hm0]; exact SafeFwdMask_zero st y hist
  | false =>
    rw [hm0] at h2; exact fChildren_sound hF hS _ st y hist _ _ h2

private theorem fColl_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (h : fColl goF goS m8 st y hist s rs ≠ SRes.fail) :
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeFwdMask PF PS (Nat.land m8 km) st y hist :=
  fCollBody_sound hF hS m8 st y hist _ rs _ _ rfl h

private theorem sDoD0_sound {goS : SlowFn} {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p s : Nat) (rs : List Nat) (h : sDoD0 goS sst y curY0 curHist hist ek p s rs ≠ SRes.fail) :
    SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p 0 := by
  unfold sDoD0 at h; unfold SafeFwdSlowStep; dsimp only at h ⊢
  simp only [cond_rec] at h; exact hS _ _ _ _ _ _ _ h

private theorem bif_imp {c : Bool} {x y : SRes} {P Q : Prop}
    (hx : x ≠ SRes.fail → P) (hy : y ≠ SRes.fail → Q) (h : (bif c then x else y) ≠ SRes.fail) :
    if c = true then P else Q := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hy h
  · simp only [↓reduceIte]; exact hx h

private theorem sDoDPos_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p d s : Nat) (rs : List Nat)
    (h : sDoDPos goF goS sst y curY0 curHist hist ek p d (Nat.sub 6 d)
      (match d with | 1 => excBlk5 p | 2 => excBlk4 p | 3 => excBlk3 p | 4 => excBlk2 p | 5 => excBlk1 p | _ => excBlk0 p) s rs ≠ SRes.fail)
    (hne0 : d ≠ 0) :
    SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p d := by
  unfold sDoDPos at h; unfold SafeFwdSlowStep; dsimp only at h ⊢
  simp only [hne0, ↓reduceIte]; simp only [cond_rec] at h
  exact bif_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h

private theorem wm_lt_8_hi (wm : Nat) (h : wm < 8) :
    Nat.land wm 8 = 0 ∧ Nat.land wm 16 = 0 ∧ Nat.land wm 32 = 0 ∧ Nat.land wm 64 = 0 := by
  have : ∀ k < 8, Nat.land k 8 = 0 ∧ Nat.land k 16 = 0 ∧ Nat.land k 32 = 0 ∧ Nat.land k 64 = 0 := by decide
  exact this wm h

private theorem sKUnroll_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p wmE s : Nat) (rs : List Nat)
    (h : sKUnroll goF goS sst y curY0 curHist hist ek p wmE s rs ≠ SRes.fail) :
    ∀ d ≤ 6, Nat.land wmE (Nat.shiftLeft 1 d) ≠ 0 → SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p d := by
  unfold sKUnroll at h
  have ⟨hr0, s0, rs0, h1⟩ := sres_bind_ne h
  have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h1
  have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
  have p0 := sres_seq_step (fun x xs hx => sDoD0_sound (PF := PF) hS sst y curY0 curHist hist ek p x xs hx) hr0
  have p1 := sres_seq_step (fun x xs hx => sDoDPos_sound hF hS sst y curY0 curHist hist ek p 1 x xs hx (by omega)) hr1
  have p2 := sres_seq_step (fun x xs hx => sDoDPos_sound hF hS sst y curY0 curHist hist ek p 2 x xs hx (by omega)) hr2
  rw [cond_rec] at h3
  have pHi : (Nat.land wmE 8 ≠ 0 → SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p 3) ∧
      (Nat.land wmE 16 ≠ 0 → SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p 4) ∧
      (Nat.land wmE 32 ≠ 0 → SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p 5) ∧
      (Nat.land wmE 64 ≠ 0 → SafeFwdSlowStep PF PS sst y curY0 curHist hist ek p 6) := by
    cases hlt : Nat.blt wmE 8 with
    | true =>
      have ⟨a, b, c, d⟩ := wm_lt_8_hi wmE (Nat.le_of_ble_eq_true hlt)
      exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q⟩
    | false =>
      rw [hlt] at h3; unfold sKHigh at h3
      have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
      have ⟨hr4, s4, rs4, h5⟩ := sres_bind_ne h4
      have ⟨hr5, s5, rs5, h6⟩ := sres_bind_ne h5
      exact ⟨fun a => sres_seq_step (fun x xs hx => sDoDPos_sound hF hS sst y curY0 curHist hist ek p 3 x xs hx (by omega)) hr3 (beq_false_of_ne a),
        fun a => sres_seq_step (fun x xs hx => sDoDPos_sound hF hS sst y curY0 curHist hist ek p 4 x xs hx (by omega)) hr4 (beq_false_of_ne a),
        fun a => sres_seq_step (fun x xs hx => sDoDPos_sound hF hS sst y curY0 curHist hist ek p 5 x xs hx (by omega)) hr5 (beq_false_of_ne a),
        fun a => sres_seq_step (fun x xs hx => sDoDPos_sound hF hS sst y curY0 curHist hist ek p 6 x xs hx (by omega)) h6 (beq_false_of_ne a)⟩
  intro d hd hm
  match d with
  | 0 => exact p0 (beq_false_of_ne hm)
  | 1 => exact p1 (beq_false_of_ne hm)
  | 2 => exact p2 (beq_false_of_ne hm)
  | 3 => exact pHi.1 hm
  | 4 => exact pHi.2.1 hm
  | 5 => exact pHi.2.2.1 hm
  | 6 => exact pHi.2.2.2 hm
  | _ + 7 => omega

private theorem sel_split {c : Bool} {a b : SRes} (h : sel(c, a, b) ≠ SRes.fail) :
    (c = true ∧ a ≠ SRes.fail) ∨ (c = false ∧ b ≠ SRes.fail) := by
  rw [cond_rec] at h; cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

private theorem sel_guard_true {c : Bool} {a : SRes} (h : sel(c, a, SRes.fail) ≠ SRes.fail) :
    c = true ∧ a ≠ SRes.fail := by
  rw [cond_rec] at h; cases c
  · exact absurd rfl h
  · exact ⟨rfl, h⟩

private theorem sel_guard_false {c : Bool} {b : SRes} (h : sel(c, SRes.fail, b) ≠ SRes.fail) :
    c = false ∧ b ≠ SRes.fail := by
  rw [cond_rec] at h; cases c
  · exact ⟨rfl, h⟩
  · exact absurd rfl h

private theorem sEkCollBody_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek wm s1 : Nat) (rs : List Nat) (md mr : Nat)
    (hmr_eq : matchSlow (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist md) (unseam5 (seam8 y ek)) = mr)
    (h : sEkCollBody goF goS sst y curY0 curHist hist ek (seam8 y ek) wm s1 rs mr ≠ SRes.fail) :
    SafeFwdSlowEk PF PS sst y curY0 curHist hist ek wm := by
  unfold sEkCollBody at h; dsimp only at h
  have ⟨hmr, h2⟩ := sres_guard_nat h
  have hc := matchSlow_sound (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist md) (unseam5 (seam8 y ek)) (hmr_eq.symm ▸ hmr)
  rw [hmr_eq] at hc
  refine Or.inr (Or.inr ⟨md, Nat.pred mr, hc, ?_⟩)
  rw [cond_rec] at h2
  cases h0 : Nat.beq (Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 (Nat.pred mr))))) 0 with
  | true =>
    have hz := Nat.eq_of_beq_eq_true h0
    intro d _ hm; rw [hz] at hm; exact absurd (Nat.zero_and _) hm
  | false =>
    rw [h0] at h2; exact sKUnroll_sound hF hS sst y curY0 curHist hist ek _ _ _ _ h2

private theorem sEkRun_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek wm s : Nat) (rs : List Nat)
    (h : sEkRun goF goS sst y curY0 curHist hist ek wm s rs ≠ SRes.fail) :
    SafeFwdSlowEk PF PS sst y curY0 curHist hist ek wm := by
  unfold sEkRun at h; dsimp only at h
  rcases pullS_sound h with ⟨s0, rs0, h0⟩
  rcases sel_split h0 with ⟨_, ht⟩ | ⟨_, hf⟩
  · exact Or.inr (Or.inl (sKUnroll_sound hF hS sst y curY0 curHist hist ek _ wm _ _ ht))
  · exact sEkCollBody_sound hF hS sst y curY0 curHist hist ek wm _ rs0 _ _ rfl hf

private theorem m42_lo35_zero (m42 : Nat) (h : Nat.land m42 0x7ffffffff = 0) (ek : Nat) (hlt : ek < 5) :
    Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  change ((m42 >>> (7 * ek)) &&& 127).testBit i = false
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 7
  · have hm := congrArg (fun n => n.testBit (7 * ek + i)) h
    rw [Nat.zero_testBit] at hm
    change (m42 &&& 0x7ffffffff).testBit (7 * ek + i) = false at hm
    rw [Nat.testBit_and] at hm
    have hlt35 : 7 * ek + i < 35 := by omega
    have hmask : ∀ k < 35, (0x7ffffffff : Nat).testBit k = true := by decide
    rw [hmask _ hlt35, Bool.and_true] at hm
    rw [hm]; rfl
  · have h127 : (127 : Nat).testBit i = false := Nat.testBit_lt_two_pow (show 127 < 2 ^ i by
      calc 127 < 2 ^ 7 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    rw [h127, Bool.and_false]

private theorem sStepBody_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist s : Nat) (rs : List Nat) (m42 : Nat)
    (h : sStepBody goF goS sst y curY0 curHist hist s rs m42 ≠ SRes.fail) :
    ∀ ek < 6, SafeFwdSlowEk PF PS sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127) := by
  unfold sStepBody at h; dsimp only at h; rw [cond_rec] at h
  cases hz : Nat.beq m42 0 with
  | true =>
    have h0 := Nat.eq_of_beq_eq_true hz; subst h0
    intro ek _; exact Or.inl (by change (0 >>> _) &&& 127 = 0; rw [Nat.zero_shiftRight, Nat.zero_and])
  | false =>
    rw [hz] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases hlo : Nat.beq (Nat.land m42 0x7ffffffff) 0 with
    | true =>
      rw [hlo] at h; dsimp only [Bool.cond_true] at h
      have hlo0 := Nat.eq_of_beq_eq_true hlo
      intro ek hlt
      by_cases h5 : ek = 5
      · subst h5; exact sEkRun_sound hF hS sst y curY0 curHist hist 5 _ s rs h
      · exact Or.inl (m42_lo35_zero m42 hlo0 ek (by omega))
    | false =>
      rw [hlo] at h; dsimp only [Bool.cond_false] at h
      have ⟨hr0, s0, rs0, h1⟩ := sres_bind_ne h
      have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h1
      have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
      have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
      have ⟨hr4, s4, rs4, h5⟩ := sres_bind_ne h4
      have p0 := sres_seq_step (fun x xs hx => sEkRun_sound hF hS sst y curY0 curHist hist 0 _ x xs hx) hr0
      have p1 := sres_seq_step (fun x xs hx => sEkRun_sound hF hS sst y curY0 curHist hist 1 _ x xs hx) hr1
      have p2 := sres_seq_step (fun x xs hx => sEkRun_sound hF hS sst y curY0 curHist hist 2 _ x xs hx) hr2
      have p3 := sres_seq_step (fun x xs hx => sEkRun_sound hF hS sst y curY0 curHist hist 3 _ x xs hx) hr3
      have p4 := sres_seq_step (fun x xs hx => sEkRun_sound hF hS sst y curY0 curHist hist 4 _ x xs hx) hr4
      have p5 := sres_seq_step (fun x xs hx => sEkRun_sound hF hS sst y curY0 curHist hist 5 _ x xs hx) h5
      intro ek hlt
      match ek with
      | 0 => by_cases q : Nat.land m42 127 = 0; exact Or.inl (by simpa using q); exact p0 (beq_false_of_ne q)
      | 1 => by_cases q : Nat.land (Nat.shiftRight m42 7) 127 = 0; exact Or.inl q; exact p1 (beq_false_of_ne q)
      | 2 => by_cases q : Nat.land (Nat.shiftRight m42 14) 127 = 0; exact Or.inl q; exact p2 (beq_false_of_ne q)
      | 3 => by_cases q : Nat.land (Nat.shiftRight m42 21) 127 = 0; exact Or.inl q; exact p3 (beq_false_of_ne q)
      | 4 => by_cases q : Nat.land (Nat.shiftRight m42 28) 127 = 0; exact Or.inl q; exact p4 (beq_false_of_ne q)
      | 5 => by_cases q : Nat.land (Nat.shiftRight m42 35) 127 = 0; exact Or.inl q; exact p5 (beq_false_of_ne q)
      | _ + 6 => omega

private theorem sStep_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist s : Nat) (rs : List Nat) (h : sStep goF goS sst y curY0 curHist hist s rs ≠ SRes.fail) :
    let sc20 := Nat.land sst 127
    let f := Nat.land (Nat.shiftRight sst 16) 3
    let p01 := Nat.land (Nat.shiftRight sst 18) 1
    let zrun := Nat.land (Nat.shiftRight sst 19) 7
    let pz := Nat.land (Nat.shiftRight sst 22) 7
    let pd := Nat.land (Nat.shiftRight sst 25) 7
    let s5z := Nat.land (Nat.shiftRight sst 28) 1
    let started := Nat.land (Nat.shiftRight sst 29) 1
    let curLen := Nat.land (Nat.shiftRight sst 30) 7
    (started = 1 ∧ s5z = 1 ∧ f = 2 ∧ p01 = 0 ∧ zrun = 0 ∧ sc20 ≤ 36 ∧ sc20 < Nat.shiftRight sst 47) ∨
    (((started = 1 ∧ f = 0 ∧ 56 ≤ sc20) → inHits48 y sc20 curLen curHist hist = true) ∧
     let m42 := slowFwdM42 sc20 f p01 zrun pz pd s5z started
     let pzC := sel(Nat.ble pz 4, pz, 4)
     let idx := Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1)
     let doHyb := Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 &&
       Nat.beq zrun 0 && Nat.beq curLen 0 && Nat.ble 1 pd && Nat.ble pd 6 &&
       Nat.blt sc20 (fastZ1Max idx) && !(Nat.beq (Nat.land m42 0x800000000) 0)
     if doHyb = true then
       (∀ ek < 6, SafeFwdSlowEk PF PS sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight (Nat.land m42 0x3f7ffffffff) (Nat.mul 7 ek)) 127)) ∧
       PF (Nat.lor (Nat.shiftLeft (Nat.shiftRight sst 33) 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) y hist
     else
       ∀ ek < 6, SafeFwdSlowEk PF PS sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127)) := by
  unfold sStep at h; dsimp only at h
  rcases sel_split h with ⟨hac, _⟩ | ⟨_, h1⟩
  · simp only [Bool.and_eq_true] at hac
    exact Or.inl ⟨Nat.eq_of_beq_eq_true hac.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hac.1.1.1.1.1.2,
      Nat.eq_of_beq_eq_true hac.1.1.1.1.2, Nat.eq_of_beq_eq_true hac.1.1.1.2,
      Nat.eq_of_beq_eq_true hac.1.1.2, Nat.le_of_ble_eq_true hac.1.2, Nat.le_of_ble_eq_true hac.2⟩
  · right
    have ⟨hok, hbody⟩ := sel_guard_true h1
    refine ⟨fun ⟨h1', h2', h4'⟩ => ?_, ?_⟩
    · rw [cond_rec] at hok
      have hb : (Nat.beq (Nat.land (Nat.shiftRight sst 29) 1) 1 && Nat.beq (Nat.land (Nat.shiftRight sst 16) 3) 0 &&
          Nat.ble 56 (Nat.land sst 127)) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨Nat.beq_eq.mpr h1', Nat.beq_eq.mpr h2'⟩, Nat.ble_eq.mpr h4'⟩
      rw [hb] at hok; exact hok
    · rw [cond_rec] at hbody
      exact bif_imp (fun hhyb => by
        have ⟨hr, s1, rs1, hf⟩ := sres_bind_ne hhyb
        exact ⟨sStepBody_sound hF hS sst y curY0 curHist hist s rs _ hr, hF _ _ _ _ _ hf⟩)
        (fun hno => sStepBody_sound hF hS sst y curY0 curHist hist s rs _ hno) hbody

private theorem fStepBody_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (st y hist s : Nat) (rs : List Nat)
    (h : fStepBody goF goS st y hist s rs ≠ SRes.fail) :
    let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255
    let sc20 := Nat.land st 63
    sc20 < Nat.shiftRight st 25 ∨
    m8 = 0 ∨
    SafeFwdMask PF PS m8 st y hist ∨
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeFwdMask PF PS (Nat.land m8 km) st y hist := by
  unfold fStepBody at h; dsimp only at h ⊢
  rcases sel_split h with ⟨hk, _⟩ | ⟨_, h1⟩
  · exact Or.inl (Nat.le_of_ble_eq_true hk)
  · rcases sel_split h1 with ⟨h0, _⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h0))
    · rcases pullS_sound h2 with ⟨s0, rs0, h2'⟩
      rcases sel_split h2' with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact Or.inr (Or.inr (Or.inl (fChildren_sound hF hS _ st y hist _ _ h3)))
      · exact Or.inr (Or.inr (Or.inr (fColl_sound hF hS _ st y hist s0 rs0 h3)))

theorem chkFwd_sound : ∀ fuel,
    (∀ st y hist s rs, (chkFwd fuel).1 st y hist s rs ≠ SRes.fail → SafeFwdFast fuel st y hist) ∧
    (∀ sst y curY0 curHist hist s rs, (chkFwd fuel).2 sst y curY0 curHist hist s rs ≠ SRes.fail →
      SafeFwdSlow fuel sst y curY0 curHist hist)
  | 0 => ⟨fun _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h⟩
  | fuel + 1 =>
    let ⟨ihF, ihS⟩ := chkFwd_sound fuel
    ⟨fun st y hist s rs h => fStepBody_sound ihF ihS st y hist s rs h,
     fun sst y curY0 curHist hist s rs h => sStep_sound ihF ihS sst y curY0 curHist hist s rs h⟩

/-! ## 5. Cuts & Skeleton Verifier (`checkCut`, `checkSkelRoot`) -/

structure CutRec where
  isFast : Bool
  st : Nat
  y : Nat
  curY0 : Nat
  curHist : Nat
  hist : Nat
  stream : List Nat

def defaultCut : CutRec := { isFast := true, st := 0, y := 0, curY0 := 0, curHist := 0, hist := 0, stream := [] }

noncomputable def checkCut (fuel : Nat) (c : CutRec) : Bool :=
  let chk := chkFwd fuel
  sel(c.isFast,
    (chk.1 c.st c.y c.hist 1 c.stream).isDone,
    (chk.2 c.st c.y c.curY0 c.curHist c.hist 1 c.stream).isDone)

def SafeCut (fuel : Nat) (c : CutRec) : Prop :=
  if c.isFast then SafeFwdFast fuel c.st c.y c.hist
  else SafeFwdSlow fuel c.st c.y c.curY0 c.curHist c.hist

theorem checkCut_sound (fuel : Nat) (c : CutRec) (h : checkCut fuel c = true) : SafeCut fuel c := by
  unfold checkCut at h; unfold SafeCut
  cases hf : c.isFast with
  | true =>
    rw [hf] at h; simp only [↓reduceIte]
    exact (chkFwd_sound fuel).1 _ _ _ _ _ (sres_ne_fail_of_isDone h)
  | false =>
    rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (chkFwd_sound fuel).2 _ _ _ _ _ _ _ (sres_ne_fail_of_isDone h)

abbrev SkelRes := Nat × List CutRec
abbrev SkelFastFn := Nat → Nat → Nat → Nat → List CutRec → SkelRes
abbrev SkelSlowFn := Nat → Nat → Nat → Nat → Nat → Nat → List CutRec → SkelRes

@[inline] def cutMatchesFast (c : CutRec) (st y hist : Nat) : Bool :=
  c.isFast && Nat.beq c.st st && Nat.beq c.y y && Nat.beq c.hist hist

@[inline] def cutMatchesSlow (c : CutRec) (sst y curY0 curHist hist : Nat) : Bool :=
  !c.isFast && Nat.beq c.st sst && Nat.beq c.y y &&
  Nat.beq c.curY0 curY0 && Nat.beq c.curHist curHist && Nat.beq c.hist hist

noncomputable def skelFastDo1 (m8e bit : Nat) (stepF : Nat → List CutRec → SkelRes) (r : SkelRes) : SkelRes :=
  sel(Nat.beq r.1 0, r, sel(Nat.beq (Nat.land m8e bit) 0, r, stepF r.1 r.2))

noncomputable def skelFastGoZD (goF : SkelFastFn) (goS : SkelSlowFn)
    (st y hist z d thr base off ny : Nat) (stepA : Nat → Nat) (s1 : Nat) (cs : List CutRec) : SkelRes :=
  let sc20 := Nat.land st 63
  let q := Nat.land (Nat.shiftRight st 11) 16383
  let invSh := Nat.shiftLeft (inv32 y) 32
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor invSh (Nat.lor off y))
  let e19 := stepA q
  sel(Nat.blt sc20 thr, goF (Nat.lor (Nat.shiftLeft e19 11) (Nat.add base sc20)) ny nh s1 cs,
    let nsc := sel(Nat.beq z 4 && Nat.beq d 2, Nat.add sc20 2, Nat.sub (Nat.add sc20 (Nat.mul 4 z)) (Nat.sub (Nat.mul 9 d) 4))
    goS (packSlowSt nsc 0 2 0 0 z d 1 1 0 e19) ny 0 0 nh s1 cs)

noncomputable def skelFastChildren (goF : SkelFastFn) (goS : SkelSlowFn)
    (m8e st y hist s0 : Nat) (cuts : List CutRec) : SkelRes :=
  let r1 := skelFastDo1 m8e 1 (skelFastGoZD goF goS st y hist 1 2 33 438 0xd000000 (stepZ1D2 y) dfaStep0) (s0, cuts)
  let r2 := skelFastDo1 m8e 16 (skelFastGoZD goF goS st y hist 1 3 42 493 0xc000000 (stepZ1D3 y) dfaStep1) r1
  let r3 := skelFastDo1 m8e 2 (skelFastGoZD goF goS st y hist 2 2 33 826 0x15000000 (stepZ2D2 y) dfaStep2) r2
  let r4 := skelFastDo1 m8e 32 (skelFastGoZD goF goS st y hist 2 3 38 881 0x14000000 (stepZ2D3 y) dfaStep3) r3
  let r5 := skelFastDo1 m8e 4 (skelFastGoZD goF goS st y hist 3 2 29 1214 0x1d000000 (stepZ3D2 y) dfaStep4) r4
  let r6 := skelFastDo1 m8e 64 (skelFastGoZD goF goS st y hist 3 3 34 1269 0x1c000000 (stepZ3D3 y) dfaStep5) r5
  let r7 := skelFastDo1 m8e 8 (skelFastGoZD goF goS st y hist 4 2 25 1602 0x25000000 (stepZ4D2 y) dfaStep6) r6
  skelFastDo1 m8e 128 (skelFastGoZD goF goS st y hist 4 3 30 1657 0x24000000 (stepZ4D3 y) dfaStep7) r7

noncomputable def skelFastCollBody (goF : SkelFastFn) (goS : SkelSlowFn)
    (m8 st y hist s1 mr : Nat) (cuts : List CutRec) : SkelRes :=
  sel(Nat.beq mr 0, (0, cuts),
    let m8' := Nat.land m8 (Nat.pred mr)
    sel(Nat.beq m8' 0, (s1, cuts), skelFastChildren goF goS m8' st y hist s1 cuts))

noncomputable def skelFastCollAt (goF : SkelFastFn) (goS : SkelSlowFn)
    (m8 st y hist s he : Nat) (cuts : List CutRec) : SkelRes :=
  skelFastCollBody goF goS m8 st y hist (Nat.shiftRight s (Nat.land he 15))
    (matchFast (getSlot hist (Nat.shiftRight he 4)) y) cuts

noncomputable def skelStepFastBody (goF : SkelFastFn) (goS : SkelSlowFn)
    (st y hist s : Nat) (cuts : List CutRec) : SkelRes :=
  sel(Nat.blt (Nat.land st 63) (Nat.shiftRight st 25), (s, cuts),
    let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255
    sel(Nat.beq m8 0, (s, cuts),
      sel(Nat.beq (Nat.land s 1) 0,
        skelFastChildren goF goS m8 st y hist (Nat.shiftRight s 1) cuts,
        skelFastCollAt goF goS m8 st y hist s
          (Nat.land (Nat.shiftRight mdFastHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s 1) 1023) 4)) 4095) cuts)))

noncomputable def skelStepFast (goF : SkelFastFn) (goS : SkelSlowFn) : SkelFastFn :=
  fun st y hist s cuts =>
    match cuts with
    | c :: tl =>
      sel(cutMatchesFast c st y hist, (s, tl), skelStepFastBody goF goS st y hist s cuts)
    | [] => skelStepFastBody goF goS st y hist s []

noncomputable def skelSlowStep (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist ek p d : Nat) (s : Nat) (cuts : List CutRec) : SkelRes :=
  let sc20 := Nat.land sst 127
  let f := Nat.land (Nat.shiftRight sst 16) 3
  let zrun := Nat.land (Nat.shiftRight sst 19) 7
  let pz := Nat.land (Nat.shiftRight sst 22) 7
  let pd := Nat.land (Nat.shiftRight sst 25) 7
  let s5z := Nat.land (Nat.shiftRight sst 28) 1
  let started := Nat.land (Nat.shiftRight sst 29) 1
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  sel(Nat.beq d 0,
    let ny0 := sel(Nat.beq curLen 0, y, curY0)
    let nCurH := pushHist (packSlowEnt p 7 (inv32 (unseam5 p))) curHist
    let ns5z := sel(Nat.beq s5z 1 && Nat.beq ek 5, 1, 0)
    goS (packSlowSt (Nat.add sc20 4) 0 0 0 (Nat.add zrun 1) pz pd ns5z 1 (Nat.add curLen 1) (Nat.shiftRight sst 33))
      (excBlk6 p) ny0 nCurH hist s cuts,
    let k := Nat.sub 6 d
    let yExit := match d with
      | 1 => excBlk5 p | 2 => excBlk4 p | 3 => excBlk3 p
      | 4 => excBlk2 p | 5 => excBlk1 p | _ => excBlk0 p
    let isMac := (Nat.beq curLen 0 && Nat.beq ek 5) || (Nat.blt 0 curLen && Nat.beq s5z 1 && Nat.beq ek 5)
    let nh := sel(isMac,
      let my0 := sel(Nat.beq curLen 0, y, curY0)
      pushHist (packMacroEnt my0 curLen (Nat.add k 1) (inv32 my0)) hist,
      pushHist (packSlowEnt p (Nat.add k 1) (inv32 (unseam5 p))) (appendHist curLen curHist hist))
    let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
    let nf := sel(Nat.beq started 0 || Nat.beq f 0, sel(Nat.ble 2 d, 2, 1), sel(Nat.ble 2 d, 2, f))
    let np01 := sel((Nat.beq started 0 || Nat.beq f 0) && Nat.beq d 1, 1, 0)
    let npz := sel(Nat.beq f 0 && Nat.beq ek 5 && (Nat.beq s5z 1 || Nat.beq started 0), zrun, 0)
    let pz2 := sel(Nat.ble npz 4, npz, 4)
    let nidx := Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
    let ne19 := sel(isMac && Nat.ble 1 curLen && Nat.ble curLen 4 && (Nat.beq d 2 || Nat.beq d 3),
      dfaStep (Nat.lor (Nat.shiftLeft (Nat.sub curLen 1) 1) (Nat.sub d 2)) (Nat.land (Nat.shiftRight sst 33) 16383), 0)
    sel(Nat.beq nf 2 && Nat.beq np01 0 && Nat.blt nsc (fastMax nidx),
      goF (Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft nidx 6) nsc)) yExit nh s cuts,
      goS (packSlowSt nsc 0 nf np01 0 pz2 d 1 1 0 ne19) yExit 0 0 nh s cuts))

noncomputable def skelEkDoD (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist ek p wmE d : Nat) (r : SkelRes) : SkelRes :=
  sel(Nat.beq r.1 0, r,
    sel(Nat.beq (Nat.land wmE (Nat.shiftLeft 1 d)) 0, r,
      skelSlowStep goF goS sst y curY0 curHist hist ek p d r.1 r.2))

noncomputable def skelEkRunMask (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist ek p wmE s0 : Nat) (cuts : List CutRec) : SkelRes :=
  let r0 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 0 (s0, cuts)
  let r1 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 1 r0
  let r2 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 2 r1
  let r3 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 3 r2
  let r4 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 4 r3
  let r5 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 5 r4
  skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 6 r5

noncomputable def skelEkCollBody (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist ek p wm s1 mr : Nat) (cuts : List CutRec) : SkelRes :=
  sel(Nat.beq mr 0, (0, cuts),
    let wmE := Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 (Nat.pred mr))))
    sel(Nat.beq wmE 0, (s1, cuts),
      skelEkRunMask goF goS sst y curY0 curHist hist ek p wmE s1 cuts))

noncomputable def skelEkCollAt (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist ek p wm s he : Nat) (cuts : List CutRec) : SkelRes :=
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  skelEkCollBody goF goS sst y curY0 curHist hist ek p wm (Nat.shiftRight s (Nat.land he 15))
    (matchSlow (getSlowSlot curLen curHist hist (Nat.shiftRight he 4)) (unseam5 p)) cuts

noncomputable def skelEkRun (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist ek wm s : Nat) (cuts : List CutRec) : SkelRes :=
  let p := seam8 y ek
  sel(Nat.beq (Nat.land s 1) 0,
    skelEkRunMask goF goS sst y curY0 curHist hist ek p wm (Nat.shiftRight s 1) cuts,
    skelEkCollAt goF goS sst y curY0 curHist hist ek p wm s
      (Nat.land (Nat.shiftRight mdSlowHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s 1) 1023) 4)) 4095) cuts)

noncomputable def skelStepSlowBody (goF : SkelFastFn) (goS : SkelSlowFn)
    (sst y curY0 curHist hist s m42 : Nat) (cs : List CutRec) : SkelRes :=
  let doEk (ek : Nat) (r : SkelRes) : SkelRes :=
    sel(Nat.beq r.1 0, r,
      let wm := Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127
      sel(Nat.beq wm 0, r, skelEkRun goF goS sst y curY0 curHist hist ek wm r.1 r.2))
  doEk 5 (doEk 4 (doEk 3 (doEk 2 (doEk 1 (doEk 0 (s, cs))))))

noncomputable def skelStepSlow (goF : SkelFastFn) (goS : SkelSlowFn) : SkelSlowFn :=
  fun sst y curY0 curHist hist s cuts =>
    let doBody (cs : List CutRec) : SkelRes :=
      let sc20 := Nat.land sst 127
      let f := Nat.land (Nat.shiftRight sst 16) 3
      let p01 := Nat.land (Nat.shiftRight sst 18) 1
      let zrun := Nat.land (Nat.shiftRight sst 19) 7
      let s5z := Nat.land (Nat.shiftRight sst 28) 1
      let started := Nat.land (Nat.shiftRight sst 29) 1
      sel(Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 && Nat.beq zrun 0 &&
          Nat.ble sc20 36 && Nat.blt sc20 (Nat.shiftRight sst 47), (s, cs),
        let curLen := Nat.land (Nat.shiftRight sst 30) 7
        let hitOk := sel(Nat.beq started 1 && Nat.beq f 0 && Nat.ble 56 sc20,
          inHits48 y sc20 curLen curHist hist, true)
        sel(hitOk,
          let pz := Nat.land (Nat.shiftRight sst 22) 7
          let pd := Nat.land (Nat.shiftRight sst 25) 7
          let m42 := slowFwdM42 sc20 f p01 zrun pz pd s5z started
          let pzC := sel(Nat.ble pz 4, pz, 4)
          let idx := Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1)
          let doHyb := Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 &&
            Nat.beq zrun 0 && Nat.beq curLen 0 && Nat.ble 1 pd && Nat.ble pd 6 &&
            Nat.blt sc20 (fastZ1Max idx) && !(Nat.beq (Nat.land m42 0x800000000) 0)
          sel(doHyb,
            let r := skelStepSlowBody goF goS sst y curY0 curHist hist s (Nat.land m42 0x3f7ffffffff) cs
            sel(Nat.beq r.1 0, r,
              goF (Nat.lor (Nat.shiftLeft (Nat.shiftRight sst 33) 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) y hist r.1 r.2),
            skelStepSlowBody goF goS sst y curY0 curHist hist s m42 cs),
          (0, cs)))
    match cuts with
    | c :: tl => sel(cutMatchesSlow c sst y curY0 curHist hist, (s, tl), doBody cuts)
    | [] => doBody []

noncomputable def chkSkel (fuel : Nat) : SkelFastFn × SkelSlowFn :=
  @Nat.rec (fun _ => SkelFastFn × SkelSlowFn)
    (fun _ _ _ _ cs => (0, cs), fun _ _ _ _ _ _ cs => (0, cs))
    (fun _ ih => (skelStepFast ih.1 ih.2, skelStepSlow ih.1 ih.2))
    fuel

noncomputable def checkSkelRoot (fuel s : Nat) (cuts : List CutRec) : Bool :=
  let r := (chkSkel fuel).2 (packSlowSt 28 0 0 0 2 0 0 0 0 0 0) yRoot02 0 0 rootEnt02 s cuts
  Nat.beq r.1 1 && r.2.isEmpty

def SafeRoot02 (fuel : Nat) : Prop :=
  SafeFwdSlow fuel (packSlowSt 28 0 0 0 2 0 0 0 0 0 0) yRoot02 0 0 rootEnt02

/-! ### Soundness of `checkSkelRoot` -/

private theorem skel_sublist_step {f : Nat → List CutRec → SkelRes} {P : Prop} {r : SkelRes} {c : Bool}
    (hsub : ∀ s cs, (f s cs).1 ≠ 0 → ∀ x ∈ (f s cs).2, x ∈ cs)
    (hf : ∀ s cs, (f s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → P)
    (hcs : ∀ x ∈ r.2, SafeCut fuelCut x)
    (h : (sel(Nat.beq r.1 0, r, sel(c, r, f r.1 r.2))).1 ≠ 0) :
    r.1 ≠ 0 ∧ (c = false → P) ∧
    (∀ x ∈ (sel(Nat.beq r.1 0, r, sel(c, r, f r.1 r.2))).2, SafeCut fuelCut x) ∧
    (∀ x ∈ (sel(Nat.beq r.1 0, r, sel(c, r, f r.1 r.2))).2, x ∈ r.2) := by
  rw [cond_rec] at h ⊢
  cases hr0 : Nat.beq r.1 0 with
  | true => rw [hr0] at h; exact absurd (Nat.eq_of_beq_eq_true hr0) h
  | false =>
    rw [hr0] at h; dsimp only [Bool.cond_false] at h ⊢
    rw [cond_rec] at h ⊢
    cases c with
    | true =>
      dsimp only [Bool.cond_true] at h ⊢
      exact ⟨ne_of_beq_false hr0, (fun q => nomatch q), hcs, fun _ hx => hx⟩
    | false =>
      dsimp only [Bool.cond_false] at h ⊢
      exact ⟨ne_of_beq_false hr0, fun _ => hf r.1 r.2 h hcs,
        fun x hx => hcs x (hsub r.1 r.2 h x hx), hsub r.1 r.2 h⟩

private theorem sel_skel_and {c : Bool} {a b : SkelRes} {cs : List CutRec} {Q : Prop}
    (h : (sel(c, a, b)).1 ≠ 0)
    (ht : c = true → a.1 ≠ 0 → (∀ x ∈ a.2, x ∈ cs) ∧ Q)
    (hf : c = false → b.1 ≠ 0 → (∀ x ∈ b.2, x ∈ cs) ∧ Q) :
    (∀ x ∈ (sel(c, a, b)).2, x ∈ cs) ∧ Q := by
  rw [cond_rec] at h ⊢; cases c
  · exact hf rfl h
  · exact ht rfl h

private theorem sel_skel_guard_and {c : Bool} {a : SkelRes} {cs : List CutRec} {Q : Prop}
    (h : (sel(c, a, (0, cs))).1 ≠ 0)
    (ht : c = true → a.1 ≠ 0 → (∀ x ∈ a.2, x ∈ cs) ∧ Q) :
    (∀ x ∈ (sel(c, a, (0, cs))).2, x ∈ cs) ∧ Q := by
  rw [cond_rec] at h ⊢; cases c
  · exact absurd rfl h
  · exact ht rfl h

private theorem sel_skel_elim {c : Bool} {a b : SkelRes} {P : List CutRec → Prop}
    (h : (sel(c, a, b)).1 ≠ 0)
    (ht : c = true → a.1 ≠ 0 → P a.2)
    (hf : c = false → b.1 ≠ 0 → P b.2) : P (sel(c, a, b)).2 := by
  rw [cond_rec] at h ⊢; cases c
  · exact hf rfl h
  · exact ht rfl h

private theorem skelFastDo1_sound {fuelCut : Nat} {P : Prop} {m8e bit : Nat}
    {stepF : Nat → List CutRec → SkelRes} {r : SkelRes}
    (hsub : ∀ s1 cs, (stepF s1 cs).1 ≠ 0 → ∀ x ∈ (stepF s1 cs).2, x ∈ cs)
    (hsf : ∀ s1 cs, (stepF s1 cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → P)
    (hd : (skelFastDo1 m8e bit stepF r).1 ≠ 0) :
    r.1 ≠ 0 ∧ (∀ x ∈ (skelFastDo1 m8e bit stepF r).2, x ∈ r.2) ∧
    ((∀ x ∈ r.2, SafeCut fuelCut x) → Nat.land m8e bit ≠ 0 → P) := by
  unfold skelFastDo1 at hd ⊢
  exact sel_skel_elim (P := fun cs => r.1 ≠ 0 ∧ (∀ x ∈ cs, x ∈ r.2) ∧ ((∀ x ∈ r.2, SafeCut fuelCut x) → Nat.land m8e bit ≠ 0 → P))
    hd (fun hz h0 => absurd (Nat.eq_of_beq_eq_true hz) h0)
    (fun hz hd1 => sel_skel_elim (P := fun cs => r.1 ≠ 0 ∧ (∀ x ∈ cs, x ∈ r.2) ∧ ((∀ x ∈ r.2, SafeCut fuelCut x) → Nat.land m8e bit ≠ 0 → P)) hd1
      (fun hb _ => ⟨ne_of_beq_false hz, fun _ hx => hx, fun _ hne => absurd (Nat.eq_of_beq_eq_true hb) hne⟩)
      (fun _ hd2 => ⟨ne_of_beq_false hz, hsub r.1 r.2 hd2, fun hcs _ => hsf r.1 r.2 hd2 hcs⟩))

private theorem skelFastGoZD_sub {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (st y hist z d thr base off ny : Nat) (stepA : Nat → Nat) (s1 : Nat) (cs : List CutRec)
    (h : (skelFastGoZD goF goS st y hist z d thr base off ny stepA s1 cs).1 ≠ 0) :
    ∀ x ∈ (skelFastGoZD goF goS st y hist z d thr base off ny stepA s1 cs).2, x ∈ cs := by
  unfold skelFastGoZD at h ⊢
  exact sel_skel_elim (P := fun out => ∀ x ∈ out, x ∈ cs) h
    (fun _ ht => hFsub _ _ _ _ _ ht) (fun _ hf => hSsub _ _ _ _ _ _ _ hf)

private theorem skelFastGoZD_safe {fuelCut fuel : Nat} {goF : SkelFastFn} {goS : SkelSlowFn}
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (st y hist z d thr base off ny : Nat) (stepA : Nat → Nat)
    (hcases : (z = 1 ∧ d = 2 ∧ thr = 33 ∧ base = 438 ∧ off = 0xd000000 ∧ ny = stepZ1D2 y ∧ stepA = dfaStep0) ∨
      (z = 1 ∧ d = 3 ∧ thr = 42 ∧ base = 493 ∧ off = 0xc000000 ∧ ny = stepZ1D3 y ∧ stepA = dfaStep1) ∨
      (z = 2 ∧ d = 2 ∧ thr = 33 ∧ base = 826 ∧ off = 0x15000000 ∧ ny = stepZ2D2 y ∧ stepA = dfaStep2) ∨
      (z = 2 ∧ d = 3 ∧ thr = 38 ∧ base = 881 ∧ off = 0x14000000 ∧ ny = stepZ2D3 y ∧ stepA = dfaStep3) ∨
      (z = 3 ∧ d = 2 ∧ thr = 29 ∧ base = 1214 ∧ off = 0x1d000000 ∧ ny = stepZ3D2 y ∧ stepA = dfaStep4) ∨
      (z = 3 ∧ d = 3 ∧ thr = 34 ∧ base = 1269 ∧ off = 0x1c000000 ∧ ny = stepZ3D3 y ∧ stepA = dfaStep5) ∨
      (z = 4 ∧ d = 2 ∧ thr = 25 ∧ base = 1602 ∧ off = 0x25000000 ∧ ny = stepZ4D2 y ∧ stepA = dfaStep6) ∨
      (z = 4 ∧ d = 3 ∧ thr = 30 ∧ base = 1657 ∧ off = 0x24000000 ∧ ny = stepZ4D3 y ∧ stepA = dfaStep7))
    (s1 : Nat) (cs : List CutRec)
    (hres : (skelFastGoZD goF goS st y hist z d thr base off ny stepA s1 cs).1 ≠ 0)
    (hcs : ∀ x ∈ cs, SafeCut fuelCut x) :
    SafeFwdChild (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 st y hist z d := by
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> (
    unfold skelFastGoZD at hres; unfold SafeFwdChild; dsimp only
    exact sel_skel_elim (P := fun _ => _) hres
      (fun hlt ht => by
        have hlt' : Nat.land st 63 < _ := Nat.le_of_ble_eq_true hlt
        simp only [hlt', ↓reduceIte]; exact hF _ _ _ _ _ ht hcs)
      (fun hlt hf => by
        have hnot : ¬ Nat.land st 63 < _ := fun q => by have h' : (Nat.land st 63).blt _ = true := Nat.ble_eq.mpr q; rw [h'] at hlt; cases hlt
        simp only [hnot, ↓reduceIte]
        first
        | (have hn : Nat.sub (Nat.add (Nat.land st 63) _) _ = Nat.sub (Nat.land st 63) _ := by omega; rw [hn] at hf; exact hS _ _ _ _ _ _ _ hf hcs)
        | exact hS _ _ _ _ _ _ _ hf hcs))

private theorem skelFastChildren_sound {fuelCut fuel : Nat} {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (m8e st y hist s0 : Nat) (cuts : List CutRec)
    (hr8 : (skelFastChildren goF goS m8e st y hist s0 cuts).1 ≠ 0) :
    (∀ x ∈ (skelFastChildren goF goS m8e st y hist s0 cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → SafeFwdMask (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 m8e st y hist) := by
  unfold skelFastChildren at hr8 ⊢
  let r1 := skelFastDo1 m8e 1 (skelFastGoZD goF goS st y hist 1 2 33 438 0xd000000 (stepZ1D2 y) dfaStep0) (s0, cuts)
  let r2 := skelFastDo1 m8e 16 (skelFastGoZD goF goS st y hist 1 3 42 493 0xc000000 (stepZ1D3 y) dfaStep1) r1
  let r3 := skelFastDo1 m8e 2 (skelFastGoZD goF goS st y hist 2 2 33 826 0x15000000 (stepZ2D2 y) dfaStep2) r2
  let r4 := skelFastDo1 m8e 32 (skelFastGoZD goF goS st y hist 2 3 38 881 0x14000000 (stepZ2D3 y) dfaStep3) r3
  let r5 := skelFastDo1 m8e 4 (skelFastGoZD goF goS st y hist 3 2 29 1214 0x1d000000 (stepZ3D2 y) dfaStep4) r4
  let r6 := skelFastDo1 m8e 64 (skelFastGoZD goF goS st y hist 3 3 34 1269 0x1c000000 (stepZ3D3 y) dfaStep5) r5
  let r7 := skelFastDo1 m8e 8 (skelFastGoZD goF goS st y hist 4 2 25 1602 0x25000000 (stepZ4D2 y) dfaStep6) r6
  have ⟨hr7, s8, p8⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 4 3 30 1657 0x24000000 (stepZ4D3 y) dfaStep7) (skelFastGoZD_safe hF hS st y hist 4 3 30 1657 0x24000000 (stepZ4D3 y) dfaStep7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))) hr8
  have ⟨hr6, s7, p7⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 4 2 25 1602 0x25000000 (stepZ4D2 y) dfaStep6) (skelFastGoZD_safe hF hS st y hist 4 2 25 1602 0x25000000 (stepZ4D2 y) dfaStep6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))) hr7
  have ⟨hr5, s6, p6⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 3 3 34 1269 0x1c000000 (stepZ3D3 y) dfaStep5) (skelFastGoZD_safe hF hS st y hist 3 3 34 1269 0x1c000000 (stepZ3D3 y) dfaStep5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))))))) hr6
  have ⟨hr4, s5, p5⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 3 2 29 1214 0x1d000000 (stepZ3D2 y) dfaStep4) (skelFastGoZD_safe hF hS st y hist 3 2 29 1214 0x1d000000 (stepZ3D2 y) dfaStep4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))))) hr5
  have ⟨hr3, s4, p4⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 2 3 38 881 0x14000000 (stepZ2D3 y) dfaStep3) (skelFastGoZD_safe hF hS st y hist 2 3 38 881 0x14000000 (stepZ2D3 y) dfaStep3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))))) hr4
  have ⟨hr2, s3, p3⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 2 2 33 826 0x15000000 (stepZ2D2 y) dfaStep2) (skelFastGoZD_safe hF hS st y hist 2 2 33 826 0x15000000 (stepZ2D2 y) dfaStep2 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))) hr3
  have ⟨hr1, s2, p2⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 1 3 42 493 0xc000000 (stepZ1D3 y) dfaStep1) (skelFastGoZD_safe hF hS st y hist 1 3 42 493 0xc000000 (stepZ1D3 y) dfaStep1 (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))) hr2
  have ⟨_, s1, p1⟩ := skelFastDo1_sound (skelFastGoZD_sub hFsub hSsub st y hist 1 2 33 438 0xd000000 (stepZ1D2 y) dfaStep0) (skelFastGoZD_safe hF hS st y hist 1 2 33 438 0xd000000 (stepZ1D2 y) dfaStep0 (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)) hr1
  refine ⟨fun x hx => s1 x (s2 x (s3 x (s4 x (s5 x (s6 x (s7 x (s8 x hx))))))), fun hcs => ?_⟩
  have hcs1 : ∀ x ∈ r1.2, SafeCut fuelCut x := fun x hx => hcs x (s1 x hx)
  have hcs2 : ∀ x ∈ r2.2, SafeCut fuelCut x := fun x hx => hcs1 x (s2 x hx)
  have hcs3 : ∀ x ∈ r3.2, SafeCut fuelCut x := fun x hx => hcs2 x (s3 x hx)
  have hcs4 : ∀ x ∈ r4.2, SafeCut fuelCut x := fun x hx => hcs3 x (s4 x hx)
  have hcs5 : ∀ x ∈ r5.2, SafeCut fuelCut x := fun x hx => hcs4 x (s5 x hx)
  have hcs6 : ∀ x ∈ r6.2, SafeCut fuelCut x := fun x hx => hcs5 x (s6 x hx)
  have hcs7 : ∀ x ∈ r7.2, SafeCut fuelCut x := fun x hx => hcs6 x (s7 x hx)
  exact ⟨p1 hcs, p2 hcs1, p3 hcs2, p4 hcs3, p5 hcs4, p6 hcs5, p7 hcs6, p8 hcs7⟩

private theorem skelFastCollBody_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (m8 st y hist s1 md mr : Nat) (cs : List CutRec)
    (hr : (skelFastCollBody goF goS m8 st y hist s1 mr cs).1 ≠ 0)
    (hmr_eq : matchFast (getSlot hist md) y = mr) :
    (∀ x ∈ (skelFastCollBody goF goS m8 st y hist s1 mr cs).2, x ∈ cs) ∧
    ((∀ x ∈ cs, SafeCut fuelCut x) →
      ∃ md km, EntCollFast (getSlot hist md) y km ∧
        SafeFwdMask (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 (Nat.land m8 km) st y hist) := by
  unfold skelFastCollBody at hr ⊢
  refine sel_skel_and hr (fun _ h0 => absurd rfl h0) ?_
  intro hmr hr1
  have hc := matchFast_sound (getSlot hist md) y (hmr_eq.symm ▸ ne_of_beq_false hmr)
  rw [hmr_eq] at hc
  refine sel_skel_and hr1
    (fun hm0 _ => ⟨fun _ hx => hx, fun _ => ⟨md, Nat.pred mr, hc, by
      rw [Nat.eq_of_beq_eq_true hm0]; exact SafeFwdMask_zero st y hist⟩⟩) ?_
  intro _ hr2
  have ⟨hs, hmk⟩ := skelFastChildren_sound hFsub hSsub hF hS (Nat.land m8 (Nat.pred mr)) st y hist s1 cs hr2
  exact ⟨hs, fun hcs => ⟨md, Nat.pred mr, hc, hmk hcs⟩⟩

private theorem skelFastCollAt_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (m8 st y hist s he : Nat) (cs : List CutRec)
    (hr : (skelFastCollAt goF goS m8 st y hist s he cs).1 ≠ 0) :
    (∀ x ∈ (skelFastCollAt goF goS m8 st y hist s he cs).2, x ∈ cs) ∧
    ((∀ x ∈ cs, SafeCut fuelCut x) →
      ∃ md km, EntCollFast (getSlot hist md) y km ∧
        SafeFwdMask (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 (Nat.land m8 km) st y hist) :=
  skelFastCollBody_sound hFsub hSsub hF hS m8 st y hist (Nat.shiftRight s (Nat.land he 15)) (Nat.shiftRight he 4)
    (matchFast (getSlot hist (Nat.shiftRight he 4)) y) cs hr rfl

private theorem skelStepFastBody_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (st y hist s : Nat) (cs : List CutRec)
    (hres : (skelStepFastBody goF goS st y hist s cs).1 ≠ 0) :
    (∀ x ∈ (skelStepFastBody goF goS st y hist s cs).2, x ∈ cs) ∧
    ((∀ x ∈ cs, SafeCut fuelCut x) →
      let m8 := Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255
      let sc20 := Nat.land st 63
      sc20 < Nat.shiftRight st 25 ∨
      m8 = 0 ∨
      SafeFwdMask (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 m8 st y hist ∨
      ∃ md km, EntCollFast (getSlot hist md) y km ∧
        SafeFwdMask (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 (Nat.land m8 km) st y hist) := by
  unfold skelStepFastBody at hres ⊢
  refine sel_skel_and hres
    (fun hk _ => ⟨fun _ hx => hx, fun _ => Or.inl (Nat.le_of_ble_eq_true hk)⟩) ?_
  intro _ h1
  refine sel_skel_and h1
    (fun h0 _ => ⟨fun _ hx => hx, fun _ => Or.inr (Or.inl (Nat.eq_of_beq_eq_true h0))⟩) ?_
  intro _ h2
  refine sel_skel_and h2
    (fun _ ht => by
      have ⟨hs, hmk⟩ := skelFastChildren_sound hFsub hSsub hF hS _ st y hist (Nat.shiftRight s 1) cs ht
      exact ⟨hs, fun hcs => Or.inr (Or.inr (Or.inl (hmk hcs)))⟩) ?_
  intro _ hf
  have ⟨hs, hmk⟩ := skelFastCollAt_sound hFsub hSsub hF hS _ st y hist s _ cs hf
  exact ⟨hs, fun hcs => Or.inr (Or.inr (Or.inr (hmk hcs)))⟩

private theorem skelStepFast_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (st y hist s : Nat) (cuts : List CutRec)
    (h : (skelStepFast goF goS st y hist s cuts).1 ≠ 0) :
    (∀ x ∈ (skelStepFast goF goS st y hist s cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → SafeFwdFast (fuel + 1 + fuelCut) st y hist) := by
  unfold skelStepFast at h ⊢
  cases cuts with
  | nil =>
    have ⟨hs, hsf⟩ := skelStepFastBody_sound hFsub hSsub hF hS st y hist s [] h
    exact ⟨hs, fun hcs => SafeFwdFast_le (f1 := (fuel + fuelCut) + 1) (by omega) (hsf hcs)⟩
  | cons c tl =>
    dsimp only at h ⊢
    refine sel_skel_and h ?_ ?_
    · intro hm _
      refine ⟨fun x hx => List.mem_cons_of_mem c hx, fun hcs => ?_⟩
      have hsafe := hcs c List.mem_cons_self
      unfold cutMatchesFast at hm; simp only [Bool.and_eq_true] at hm
      unfold SafeCut at hsafe; rw [hm.1.1.1] at hsafe; simp only [↓reduceIte] at hsafe
      rw [Nat.eq_of_beq_eq_true hm.1.1.2, Nat.eq_of_beq_eq_true hm.1.2, Nat.eq_of_beq_eq_true hm.2] at hsafe
      exact SafeFwdFast_le (by omega) hsafe
    · intro _ hbody
      have ⟨hs, hsf⟩ := skelStepFastBody_sound hFsub hSsub hF hS st y hist s (c :: tl) hbody
      exact ⟨hs, fun hcs => SafeFwdFast_le (f1 := (fuel + fuelCut) + 1) (by omega) (hsf hcs)⟩

private theorem skelSlowStep_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p d s : Nat) (cs : List CutRec)
    (h : (skelSlowStep goF goS sst y curY0 curHist hist ek p d s cs).1 ≠ 0) :
    (∀ x ∈ (skelSlowStep goF goS sst y curY0 curHist hist ek p d s cs).2, x ∈ cs) ∧
    ((∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlowStep (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek p d) := by
  unfold skelSlowStep at h ⊢; unfold SafeFwdSlowStep; dsimp only at h ⊢
  simp only [cond_rec] at h ⊢
  cases hd0 : Nat.beq d 0 with
  | true =>
    rw [hd0] at h; have hd := Nat.eq_of_beq_eq_true hd0
    dsimp only [Bool.cond_true] at h ⊢; simp only [hd, ↓reduceIte]
    exact ⟨hSsub _ _ _ _ _ _ _ h, fun hcs => hS _ _ _ _ _ _ _ h hcs⟩
  | false =>
    rw [hd0] at h; have hd := ne_of_beq_false hd0
    simp only [hd, ↓reduceIte]; dsimp only [Bool.cond_false] at h ⊢
    cases hb : (Nat.beq _ 2 && Nat.beq _ 0 && Nat.blt _ _) with
    | true => rw [hb] at h; dsimp only [Bool.cond_true, ↓reduceIte] at h ⊢; exact ⟨hFsub _ _ _ _ _ h, fun hcs => hF _ _ _ _ _ h hcs⟩
    | false => rw [hb] at h; dsimp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨hSsub _ _ _ _ _ _ _ h, fun hcs => hS _ _ _ _ _ _ _ h hcs⟩

private theorem skelEkDoD_sound {fuelCut fuel : Nat} {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p wmE d : Nat) (r : SkelRes)
    (hd : (skelEkDoD goF goS sst y curY0 curHist hist ek p wmE d r).1 ≠ 0) :
    r.1 ≠ 0 ∧ (∀ x ∈ (skelEkDoD goF goS sst y curY0 curHist hist ek p wmE d r).2, x ∈ r.2) ∧
    ((∀ x ∈ r.2, SafeCut fuelCut x) → Nat.land wmE (Nat.shiftLeft 1 d) ≠ 0 →
      SafeFwdSlowStep (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek p d) := by
  unfold skelEkDoD at hd ⊢
  exact sel_skel_elim (P := fun cs => r.1 ≠ 0 ∧ (∀ x ∈ cs, x ∈ r.2) ∧
      ((∀ x ∈ r.2, SafeCut fuelCut x) → Nat.land wmE (Nat.shiftLeft 1 d) ≠ 0 →
        SafeFwdSlowStep (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek p d))
    hd (fun hz h0 => absurd (Nat.eq_of_beq_eq_true hz) h0)
    (fun hz hd1 => sel_skel_elim (P := fun cs => r.1 ≠ 0 ∧ (∀ x ∈ cs, x ∈ r.2) ∧
      ((∀ x ∈ r.2, SafeCut fuelCut x) → Nat.land wmE (Nat.shiftLeft 1 d) ≠ 0 →
        SafeFwdSlowStep (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek p d)) hd1
      (fun hb _ => ⟨ne_of_beq_false hz, fun _ hx => hx, fun _ hne => absurd (Nat.eq_of_beq_eq_true hb) hne⟩)
      (fun _ hd2 =>
        let ⟨hs, hsf⟩ := skelSlowStep_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p d r.1 r.2 hd2
        ⟨ne_of_beq_false hz, hs, fun hcs _ => hsf hcs⟩))

private theorem skelEkRunMask_sound {fuelCut fuel : Nat} {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p wmE s0 : Nat) (cuts : List CutRec)
    (hres : (skelEkRunMask goF goS sst y curY0 curHist hist ek p wmE s0 cuts).1 ≠ 0) :
    (∀ x ∈ (skelEkRunMask goF goS sst y curY0 curHist hist ek p wmE s0 cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → ∀ d ≤ 6, Nat.land wmE (Nat.shiftLeft 1 d) ≠ 0 →
      SafeFwdSlowStep (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek p d) := by
  unfold skelEkRunMask at hres ⊢
  let r0 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 0 (s0, cuts)
  let r1 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 1 r0
  let r2 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 2 r1
  let r3 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 3 r2
  let r4 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 4 r3
  let r5 := skelEkDoD goF goS sst y curY0 curHist hist ek p wmE 5 r4
  have ⟨hr5, s6, p6⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 6 r5 hres
  have ⟨hr4, s5, p5⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 5 r4 hr5
  have ⟨hr3, s4, p4⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 4 r3 hr4
  have ⟨hr2, s3, p3⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 3 r2 hr3
  have ⟨hr1, s2, p2⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 2 r1 hr2
  have ⟨hr0, s1, p1⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 1 r0 hr1
  have ⟨_, s0', p0⟩ := skelEkDoD_sound hFsub hSsub hF hS sst y curY0 curHist hist ek p wmE 0 (s0, cuts) hr0
  refine ⟨fun x hx => s0' x (s1 x (s2 x (s3 x (s4 x (s5 x (s6 x hx)))))), fun hcs d hd hm => ?_⟩
  have hcs0 : ∀ x ∈ r0.2, SafeCut fuelCut x := fun x hx => hcs x (s0' x hx)
  have hcs1 : ∀ x ∈ r1.2, SafeCut fuelCut x := fun x hx => hcs0 x (s1 x hx)
  have hcs2 : ∀ x ∈ r2.2, SafeCut fuelCut x := fun x hx => hcs1 x (s2 x hx)
  have hcs3 : ∀ x ∈ r3.2, SafeCut fuelCut x := fun x hx => hcs2 x (s3 x hx)
  have hcs4 : ∀ x ∈ r4.2, SafeCut fuelCut x := fun x hx => hcs3 x (s4 x hx)
  have hcs5 : ∀ x ∈ r5.2, SafeCut fuelCut x := fun x hx => hcs4 x (s5 x hx)
  match d with
  | 0 => exact p0 hcs hm
  | 1 => exact p1 hcs0 hm
  | 2 => exact p2 hcs1 hm
  | 3 => exact p3 hcs2 hm
  | 4 => exact p4 hcs3 hm
  | 5 => exact p5 hcs4 hm
  | 6 => exact p6 hcs5 hm
  | _ + 7 => omega

private theorem skelEkCollBody_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek wm s1 md mr : Nat) (cuts : List CutRec)
    (hr : (skelEkCollBody goF goS sst y curY0 curHist hist ek (seam8 y ek) wm s1 mr cuts).1 ≠ 0)
    (hmr_eq : matchSlow (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist md) (unseam5 (seam8 y ek)) = mr) :
    (∀ x ∈ (skelEkCollBody goF goS sst y curY0 curHist hist ek (seam8 y ek) wm s1 mr cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → SafeFwdSlowEk (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek wm) := by
  unfold skelEkCollBody at hr ⊢
  refine sel_skel_and hr (fun _ h0 => absurd rfl h0) ?_
  intro hmr hr1
  have hc := matchSlow_sound (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist md) (unseam5 (seam8 y ek)) (hmr_eq.symm ▸ ne_of_beq_false hmr)
  rw [hmr_eq] at hc
  refine sel_skel_and hr1
    (fun h0 _ => ⟨fun _ hx => hx, fun _ => Or.inr (Or.inr ⟨md, Nat.pred mr, hc, fun d _ hm => by
      rw [Nat.eq_of_beq_eq_true h0] at hm; exact absurd (Nat.zero_and _) hm⟩)⟩) ?_
  intro _ hr2
  have ⟨hs, hm⟩ := skelEkRunMask_sound hFsub hSsub hF hS sst y curY0 curHist hist ek (seam8 y ek)
    (Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 (Nat.pred mr))))) s1 cuts hr2
  exact ⟨hs, fun hcs => Or.inr (Or.inr ⟨md, Nat.pred mr, hc, hm hcs⟩)⟩

private theorem skelEkCollAt_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek wm s he : Nat) (cuts : List CutRec)
    (hr : (skelEkCollAt goF goS sst y curY0 curHist hist ek (seam8 y ek) wm s he cuts).1 ≠ 0) :
    (∀ x ∈ (skelEkCollAt goF goS sst y curY0 curHist hist ek (seam8 y ek) wm s he cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → SafeFwdSlowEk (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek wm) :=
  skelEkCollBody_sound hFsub hSsub hF hS sst y curY0 curHist hist ek wm (Nat.shiftRight s (Nat.land he 15)) (Nat.shiftRight he 4)
    (matchSlow (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist (Nat.shiftRight he 4)) (unseam5 (seam8 y ek))) cuts hr rfl

private theorem skelEkRun_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek wm s : Nat) (cuts : List CutRec)
    (h : (skelEkRun goF goS sst y curY0 curHist hist ek wm s cuts).1 ≠ 0) :
    (∀ x ∈ (skelEkRun goF goS sst y curY0 curHist hist ek wm s cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → SafeFwdSlowEk (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2 sst y curY0 curHist hist ek wm) := by
  unfold skelEkRun at h ⊢
  refine sel_skel_and h ?_ ?_
  · intro _ ht
    have ⟨hs, hm⟩ := skelEkRunMask_sound hFsub hSsub hF hS sst y curY0 curHist hist ek (seam8 y ek) wm (Nat.shiftRight s 1) cuts ht
    exact ⟨hs, fun hcs => Or.inr (Or.inl (hm hcs))⟩
  · intro _ hf
    exact skelEkCollAt_sound hFsub hSsub hF hS sst y curY0 curHist hist ek wm s _ cuts hf

private theorem skelStepSlow_sound {fuelCut fuel : Nat}
    {goF : SkelFastFn} {goS : SkelSlowFn}
    (hFsub : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → ∀ x ∈ (goF st y hist s cs).2, x ∈ cs)
    (hSsub : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → ∀ x ∈ (goS sst y curY0 curHist hist s cs).2, x ∈ cs)
    (hF : ∀ st y hist s cs, (goF st y hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)
    (hS : ∀ sst y curY0 curHist hist s cs, (goS sst y curY0 curHist hist s cs).1 ≠ 0 → (∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist)
    (sst y curY0 curHist hist s : Nat) (cuts : List CutRec)
    (h : (skelStepSlow goF goS sst y curY0 curHist hist s cuts).1 ≠ 0) :
    (∀ x ∈ (skelStepSlow goF goS sst y curY0 curHist hist s cuts).2, x ∈ cuts) ∧
    ((∀ x ∈ cuts, SafeCut fuelCut x) → SafeFwdSlow (fuel + 1 + fuelCut) sst y curY0 curHist hist) := by
  have hBodyWith : ∀ (cs : List CutRec) (m42 : Nat),
      (skelStepSlowBody goF goS sst y curY0 curHist hist s m42 cs).1 ≠ 0 →
      (∀ x ∈ (skelStepSlowBody goF goS sst y curY0 curHist hist s m42 cs).2, x ∈ cs) ∧
      ((∀ x ∈ cs, SafeCut fuelCut x) →
        ∀ ek < 6, SafeFwdSlowEk (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2
          sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127)) := by
    intro cs m42 hres
    unfold skelStepSlowBody at hres ⊢; dsimp only at hres ⊢
    let doEk (ek : Nat) (r : SkelRes) : SkelRes :=
      sel(Nat.beq r.1 0, r,
        let wm := Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127
        sel(Nat.beq wm 0, r, skelEkRun goF goS sst y curY0 curHist hist ek wm r.1 r.2))
    have stepE : ∀ ek r, (doEk ek r).1 ≠ 0 →
        r.1 ≠ 0 ∧ (∀ x ∈ (doEk ek r).2, x ∈ r.2) ∧
        ((∀ x ∈ r.2, SafeCut fuelCut x) →
          SafeFwdSlowEk (SafeFwdPair (fuel + fuelCut)).1 (SafeFwdPair (fuel + fuelCut)).2
            sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127)) := by
      intro ek r hd; dsimp only [doEk] at hd ⊢; rw [cond_rec] at hd ⊢
      cases hz : Nat.beq r.1 0 with
      | true => rw [hz] at hd; exact absurd (Nat.eq_of_beq_eq_true hz) hd
      | false =>
        rw [hz] at hd; dsimp only [Bool.cond_false] at hd ⊢; rw [cond_rec] at hd ⊢
        cases hb : Nat.beq (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127) 0 with
        | true =>
          rw [hb] at hd; dsimp only [Bool.cond_true] at hd ⊢
          exact ⟨ne_of_beq_false hz, fun _ hx => hx, fun _ => Or.inl (Nat.eq_of_beq_eq_true hb)⟩
        | false =>
          rw [hb] at hd; dsimp only [Bool.cond_false] at hd ⊢
          have ⟨hs, hsf⟩ := skelEkRun_sound hFsub hSsub hF hS sst y curY0 curHist hist ek _ r.1 r.2 hd
          exact ⟨ne_of_beq_false hz, hs, hsf⟩
    let r0 := doEk 0 (s, cs); let r1 := doEk 1 r0; let r2 := doEk 2 r1
    let r3 := doEk 3 r2; let r4 := doEk 4 r3
    have ⟨hr4, s5, p5⟩ := stepE 5 r4 hres
    have ⟨hr3, s4, p4⟩ := stepE 4 r3 hr4
    have ⟨hr2, s3, p3⟩ := stepE 3 r2 hr3
    have ⟨hr1, s2, p2⟩ := stepE 2 r1 hr2
    have ⟨hr0, s1, p1⟩ := stepE 1 r0 hr1
    have ⟨_, s0, p0⟩ := stepE 0 (s, cs) hr0
    refine ⟨fun x hx => s0 x (s1 x (s2 x (s3 x (s4 x (s5 x hx))))), fun hcs ek hlt => ?_⟩
    have hcs0 : ∀ x ∈ r0.2, SafeCut fuelCut x := fun x hx => hcs x (s0 x hx)
    have hcs1 : ∀ x ∈ r1.2, SafeCut fuelCut x := fun x hx => hcs0 x (s1 x hx)
    have hcs2 : ∀ x ∈ r2.2, SafeCut fuelCut x := fun x hx => hcs1 x (s2 x hx)
    have hcs3 : ∀ x ∈ r3.2, SafeCut fuelCut x := fun x hx => hcs2 x (s3 x hx)
    have hcs4 : ∀ x ∈ r4.2, SafeCut fuelCut x := fun x hx => hcs3 x (s4 x hx)
    match ek with
    | 0 => exact p0 hcs
    | 1 => exact p1 hcs0
    | 2 => exact p2 hcs1
    | 3 => exact p3 hcs2
    | 4 => exact p4 hcs3
    | 5 => exact p5 hcs4
    | _ + 6 => omega
  have hBody : ∀ cs : List CutRec,
      let sc20 := Nat.land sst 127; let f := Nat.land (Nat.shiftRight sst 16) 3
      let p01 := Nat.land (Nat.shiftRight sst 18) 1; let zrun := Nat.land (Nat.shiftRight sst 19) 7
      let s5z := Nat.land (Nat.shiftRight sst 28) 1; let started := Nat.land (Nat.shiftRight sst 29) 1
      let curLen := Nat.land (Nat.shiftRight sst 30) 7
      let hitOk := sel(Nat.beq started 1 && Nat.beq f 0 && Nat.ble 56 sc20,
        inHits48 y sc20 curLen curHist hist, true)
      let pz := Nat.land (Nat.shiftRight sst 22) 7; let pd := Nat.land (Nat.shiftRight sst 25) 7
      let m42 := slowFwdM42 sc20 f p01 zrun pz pd s5z started
      let pzC := sel(Nat.ble pz 4, pz, 4)
      let idx := Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1)
      let doHyb := Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 &&
        Nat.beq zrun 0 && Nat.beq curLen 0 && Nat.ble 1 pd && Nat.ble pd 6 &&
        Nat.blt sc20 (fastZ1Max idx) && !(Nat.beq (Nat.land m42 0x800000000) 0)
      let res := sel(Nat.beq started 1 && Nat.beq s5z 1 && Nat.beq f 2 && Nat.beq p01 0 && Nat.beq zrun 0 &&
        Nat.ble sc20 36 && Nat.blt sc20 (Nat.shiftRight sst 47), (s, cs),
        sel(hitOk,
          sel(doHyb,
            let r := skelStepSlowBody goF goS sst y curY0 curHist hist s (Nat.land m42 0x3f7ffffffff) cs
            sel(Nat.beq r.1 0, r,
              goF (Nat.lor (Nat.shiftLeft (Nat.shiftRight sst 33) 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) y hist r.1 r.2),
            skelStepSlowBody goF goS sst y curY0 curHist hist s m42 cs),
          (0, cs)))
      res.1 ≠ 0 → (∀ x ∈ res.2, x ∈ cs) ∧
        ((∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + 1 + fuelCut) sst y curY0 curHist hist) := by
    intro cs sc20 f p01 zrun s5z started curLen hitOk pz pd m42 pzC idx doHyb res hres
    refine sel_skel_and hres ?_ ?_
    · intro hac _
      simp only [Bool.and_eq_true] at hac
      refine ⟨fun _ hx => hx, fun _ => SafeFwdSlow_le (f1 := (fuel + fuelCut) + 1) (by omega)
        (Or.inl ⟨Nat.eq_of_beq_eq_true hac.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hac.1.1.1.1.1.2,
          Nat.eq_of_beq_eq_true hac.1.1.1.1.2, Nat.eq_of_beq_eq_true hac.1.1.1.2,
          Nat.eq_of_beq_eq_true hac.1.1.2, Nat.le_of_ble_eq_true hac.1.2, Nat.le_of_ble_eq_true hac.2⟩)⟩
    · intro _ h1
      refine sel_skel_guard_and h1 ?_
      intro hok h2
      have hHit : (started = 1 ∧ f = 0 ∧ 56 ≤ sc20) → inHits48 y sc20 curLen curHist hist = true := by
        intro ⟨h1', h2', h4'⟩
        dsimp only [hitOk] at hok; rw [cond_rec] at hok
        have hb : (Nat.beq started 1 && Nat.beq f 0 && Nat.ble 56 sc20) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨⟨Nat.beq_eq.mpr h1', Nat.beq_eq.mpr h2'⟩, Nat.ble_eq.mpr h4'⟩
        rw [hb] at hok; exact hok
      refine sel_skel_and h2 ?_ ?_
      · intro hhyb h3
        let r := skelStepSlowBody goF goS sst y curY0 curHist hist s (Nat.land m42 0x3f7ffffffff) cs
        have h3' : (sel(Nat.beq r.1 0, r,
            goF (Nat.lor (Nat.shiftLeft (Nat.shiftRight sst 33) 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) y hist r.1 r.2)).1 ≠ 0 := h3
        refine sel_skel_and h3' (fun hz h0 => absurd (Nat.eq_of_beq_eq_true hz) h0) ?_
        intro hrne hgf
        have ⟨hsub1, hsf1⟩ := hBodyWith cs (Nat.land m42 0x3f7ffffffff) (ne_of_beq_false hrne)
        refine ⟨fun x hx => hsub1 x (hFsub _ _ _ _ _ hgf x hx), fun hcs =>
          SafeFwdSlow_le (f1 := (fuel + fuelCut) + 1) (by omega)
            (Or.inr ⟨hHit, by change if doHyb = true then _ else _; rw [hhyb]; simp only [↓reduceIte]; exact ⟨hsf1 hcs, hF _ _ _ _ _ hgf (fun x hx => hcs x (hsub1 x hx))⟩⟩)⟩
      · intro hno hbody
        have ⟨hsub, hsf⟩ := hBodyWith cs m42 hbody
        exact ⟨hsub, fun hcs => SafeFwdSlow_le (f1 := (fuel + fuelCut) + 1) (by omega)
          (Or.inr ⟨hHit, by change if doHyb = true then _ else _; rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hsf hcs⟩)⟩
  unfold skelStepSlow at h ⊢
  cases cuts with
  | nil => exact hBody [] h
  | cons c tl =>
    dsimp only at h ⊢
    refine sel_skel_and h ?_ ?_
    · intro hm _
      refine ⟨fun x hx => List.mem_cons_of_mem c hx, fun hcs => ?_⟩
      have hsafe := hcs c List.mem_cons_self
      unfold cutMatchesSlow at hm; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      unfold SafeCut at hsafe; rw [hm.1.1.1.1.1] at hsafe; simp only [Bool.false_eq_true, ↓reduceIte] at hsafe
      rw [Nat.eq_of_beq_eq_true hm.1.1.1.1.2, Nat.eq_of_beq_eq_true hm.1.1.1.2,
          Nat.eq_of_beq_eq_true hm.1.1.2, Nat.eq_of_beq_eq_true hm.1.2, Nat.eq_of_beq_eq_true hm.2] at hsafe
      exact SafeFwdSlow_le (by omega) hsafe
    · intro _ hbody; exact hBody (c :: tl) hbody

private theorem chkSkel_sound (fuelCut : Nat) : ∀ fuel,
    (∀ st y hist s cs, ((chkSkel fuel).1 st y hist s cs).1 ≠ 0 →
      (∀ x ∈ ((chkSkel fuel).1 st y hist s cs).2, x ∈ cs) ∧
      ((∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdFast (fuel + fuelCut) st y hist)) ∧
    (∀ sst y curY0 curHist hist s cs, ((chkSkel fuel).2 sst y curY0 curHist hist s cs).1 ≠ 0 →
      (∀ x ∈ ((chkSkel fuel).2 sst y curY0 curHist hist s cs).2, x ∈ cs) ∧
      ((∀ x ∈ cs, SafeCut fuelCut x) → SafeFwdSlow (fuel + fuelCut) sst y curY0 curHist hist))
  | 0 => ⟨fun _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h⟩
  | fuel + 1 =>
    let ⟨ihF, ihS⟩ := chkSkel_sound fuelCut fuel
    ⟨fun st y hist s cs h => skelStepFast_sound (fun a b c d e q => (ihF a b c d e q).1)
      (fun a b c d e f g q => (ihS a b c d e f g q).1)
      (fun a b c d e q => (ihF a b c d e q).2)
      (fun a b c d e f g q => (ihS a b c d e f g q).2) st y hist s cs h,
     fun sst y curY0 curHist hist s cs h => skelStepSlow_sound (fun a b c d e q => (ihF a b c d e q).1)
      (fun a b c d e f g q => (ihS a b c d e f g q).1)
      (fun a b c d e q => (ihF a b c d e q).2)
      (fun a b c d e f g q => (ihS a b c d e f g q).2) sst y curY0 curHist hist s cs h⟩

theorem checkSkelRoot_sound (fuelSkel fuelCut s : Nat) (cuts : List CutRec)
    (h : checkSkelRoot fuelSkel s cuts = true) (hcuts : ∀ c ∈ cuts, SafeCut fuelCut c) :
    SafeRoot02 (fuelSkel + fuelCut) := by
  unfold checkSkelRoot at h; simp only [Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  exact ((chkSkel_sound fuelCut fuelSkel).2 _ _ _ _ _ s cuts (by omega)).2 hcuts

theorem SafeCut_le {f1 f2 : Nat} (hle : f1 ≤ f2) {c : CutRec} (h : SafeCut f1 c) : SafeCut f2 c := by
  unfold SafeCut at h ⊢
  cases hc : c.isFast <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · exact SafeFwdSlow_le hle h
  · exact SafeFwdFast_le hle h


theorem okC (c : CutRec) (h : checkCut 260 c = true) : SafeCut 420 c :=
  SafeCut_le (by decide) (checkCut_sound 260 c h)

theorem cNil : ∀ x ∈ ([] : List CutRec), SafeCut 420 x := fun _ h => nomatch h
theorem cCons {c : CutRec} {tl : List CutRec}
    (h : SafeCut 420 c) (htl : ∀ x ∈ tl, SafeCut 420 x) :
    ∀ x ∈ c :: tl, SafeCut 420 x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact htl x hx

/-! ## 6. Backward Verifier (`chkBw`) & Soundness -/

noncomputable def bwStepChild (goF : FastFn) (goS : SlowFn) (st y hist z d ny off s : Nat) (rs : List Nat) : SRes :=
  let sc16 := Nat.land st 63
  let sc20 := Nat.add sc16 16
  let dAcc := Nat.shiftRight st 11
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 y) 32) (Nat.lor off y))
  let nsc := Nat.sub (Nat.add sc20 (Nat.mul 4 z)) (Nat.sub (Nat.mul 9 d) 4)
  let nd := Nat.add dAcc d
  let nidx := Nat.add (Nat.mul 6 z) (Nat.sub d 1)
  sel(Nat.ble 18 nsc && Nat.blt (Nat.sub nsc 3) (fastMax nidx),
    goF (Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16))) ny nh s rs,
    goS (packSlowSt nsc nd 2 0 0 z d 1 1 0 0) ny 0 0 nh s rs)

noncomputable def bfChD2 (goF : FastFn) (goS : SlowFn) (m8 st y hist s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land m8 1) 0, SRes.ok s rs, bwStepChild goF goS st y hist 1 2 (stepZ1D2 y) 0xd000000 s rs)).bind fun s1 rs1 =>
  (sel(Nat.beq (Nat.land m8 2) 0, SRes.ok s1 rs1, bwStepChild goF goS st y hist 2 2 (stepZ2D2 y) 0x15000000 s1 rs1)).bind fun s2 rs2 =>
  (sel(Nat.beq (Nat.land m8 4) 0, SRes.ok s2 rs2, bwStepChild goF goS st y hist 3 2 (stepZ3D2 y) 0x1d000000 s2 rs2)).bind fun s3 rs3 =>
    sel(Nat.beq (Nat.land m8 8) 0, SRes.ok s3 rs3, bwStepChild goF goS st y hist 4 2 (stepZ4D2 y) 0x25000000 s3 rs3)

noncomputable def bfCh12 (goF : FastFn) (goS : SlowFn) (m8 st y hist s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land m8 1) 0, SRes.ok s rs, bwStepChild goF goS st y hist 1 2 (stepZ1D2 y) 0xd000000 s rs)).bind fun s1 rs1 =>
  (sel(Nat.beq (Nat.land m8 16) 0, SRes.ok s1 rs1, bwStepChild goF goS st y hist 1 3 (stepZ1D3 y) 0xc000000 s1 rs1)).bind fun s2 rs2 =>
  (sel(Nat.beq (Nat.land m8 2) 0, SRes.ok s2 rs2, bwStepChild goF goS st y hist 2 2 (stepZ2D2 y) 0x15000000 s2 rs2)).bind fun s3 rs3 =>
    sel(Nat.beq (Nat.land m8 32) 0, SRes.ok s3 rs3, bwStepChild goF goS st y hist 2 3 (stepZ2D3 y) 0x14000000 s3 rs3)

noncomputable def bfCh34 (goF : FastFn) (goS : SlowFn) (m8 st y hist s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land m8 4) 0, SRes.ok s rs, bwStepChild goF goS st y hist 3 2 (stepZ3D2 y) 0x1d000000 s rs)).bind fun s5 rs5 =>
  (sel(Nat.beq (Nat.land m8 64) 0, SRes.ok s5 rs5, bwStepChild goF goS st y hist 3 3 (stepZ3D3 y) 0x1c000000 s5 rs5)).bind fun s6 rs6 =>
  (sel(Nat.beq (Nat.land m8 8) 0, SRes.ok s6 rs6, bwStepChild goF goS st y hist 4 2 (stepZ4D2 y) 0x25000000 s6 rs6)).bind fun s7 rs7 =>
    sel(Nat.beq (Nat.land m8 128) 0, SRes.ok s7 rs7, bwStepChild goF goS st y hist 4 3 (stepZ4D3 y) 0x24000000 s7 rs7)

noncomputable def bfChildren (goF : FastFn) (goS : SlowFn) (m8 st y hist s : Nat) (rs : List Nat) : SRes :=
  sel(Nat.beq m8 8, bwStepChild goF goS st y hist 4 2 (stepZ4D2 y) 0x25000000 s rs,
  sel(Nat.blt m8 16,
    sel(Nat.beq m8 12,
      (bwStepChild goF goS st y hist 3 2 (stepZ3D2 y) 0x1d000000 s rs).bind fun s1 rs1 =>
        bwStepChild goF goS st y hist 4 2 (stepZ4D2 y) 0x25000000 s1 rs1,
      bfChD2 goF goS m8 st y hist s rs),
    sel(Nat.beq (Nat.land m8 0x33) 0,
      bfCh34 goF goS m8 st y hist s rs,
      (bfCh12 goF goS m8 st y hist s rs).bind fun s1 rs1 => bfCh34 goF goS m8 st y hist s1 rs1)))

noncomputable def bfCollBody (goF : FastFn) (goS : SlowFn) (m8 st y hist s1 : Nat) (rs : List Nat) (mr : Nat) : SRes :=
  sel(Nat.beq mr 0, SRes.fail,
    let m8' := Nat.land m8 (Nat.pred mr)
    sel(Nat.beq m8' 0, SRes.ok s1 rs, bfChildren goF goS m8' st y hist s1 rs))

noncomputable def bfStepBody (goF : FastFn) (goS : SlowFn) (st y hist s : Nat) (rs : List Nat) (m8 : Nat) : SRes :=
  sel(Nat.beq m8 0, SRes.ok s rs,
    pullS s rs fun s0 rs0 =>
      sel(Nat.beq (Nat.land s0 1) 0,
        bfChildren goF goS m8 st y hist (Nat.shiftRight s0 1) rs0,
        let he := Nat.land (Nat.shiftRight mdFastHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s0 1) 1023) 4)) 4095
        bfCollBody goF goS m8 st y hist (Nat.shiftRight s0 (Nat.land he 15)) rs0
          (matchFast (getSlot hist (Nat.shiftRight he 4)) y)))

noncomputable def bfStep (goF : FastFn) (goS : SlowFn) : FastFn :=
  fun st y hist s rs =>
    bfStepBody goF goS st y hist s rs
      (Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255)

noncomputable def bsDoStep (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p d s : Nat) (rs : List Nat) : SRes :=
  let sc20 := Nat.land sst 127
  let dAcc := Nat.land (Nat.shiftRight sst 7) 511
  let f := Nat.land (Nat.shiftRight sst 16) 3
  let zrun := Nat.land (Nat.shiftRight sst 19) 7
  let pz := Nat.land (Nat.shiftRight sst 22) 7
  let pd := Nat.land (Nat.shiftRight sst 25) 7
  let s5z := Nat.land (Nat.shiftRight sst 28) 1
  let started := Nat.land (Nat.shiftRight sst 29) 1
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  sel(Nat.beq d 0,
    let ny0 := sel(Nat.beq curLen 0, y, curY0)
    let nCurH := pushHist (packSlowEnt p 7 (inv32 (unseam5 p))) curHist
    let ns5z := sel(Nat.beq s5z 1 && Nat.beq ek 5, 1, 0)
    goS (packSlowSt (Nat.add sc20 4) dAcc 0 0 (Nat.add zrun 1) pz pd ns5z started (Nat.add curLen 1) 0)
      (excBlk6 p) ny0 nCurH hist s rs,
    let k := Nat.sub 6 d
    let yExit := match d with
      | 1 => excBlk5 p | 2 => excBlk4 p | 3 => excBlk3 p
      | 4 => excBlk2 p | 5 => excBlk1 p | _ => excBlk0 p
    let isMac := (Nat.beq curLen 0 && Nat.beq ek 5) || (Nat.blt 0 curLen && Nat.beq s5z 1 && Nat.beq ek 5)
    let nh := sel(isMac,
      let my0 := sel(Nat.beq curLen 0, y, curY0)
      pushHist (packMacroEnt my0 curLen (Nat.add k 1) (inv32 my0)) hist,
      pushHist (packSlowEnt p (Nat.add k 1) (inv32 (unseam5 p))) (appendHist curLen curHist hist))
    let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
    let nd := Nat.add dAcc d
    let nf := sel(Nat.beq f 0, sel(Nat.ble 2 d, 2, 1), sel(Nat.ble 2 d, 2, f))
    let npz := sel(Nat.beq f 0 && Nat.beq ek 5 && (Nat.beq s5z 1 || Nat.beq started 0), zrun, 0)
    let pz2 := sel(Nat.ble npz 4, npz, 4)
    let nidx := Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
    sel(Nat.beq nf 2 && Nat.ble 18 nsc && Nat.blt (Nat.sub nsc 3) (fastMax nidx),
      goF (Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16))) yExit nh s rs,
      goS (packSlowSt nsc nd nf 0 0 pz2 d 1 1 0 0) yExit 0 0 nh s rs))

noncomputable def bsKHigh (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p wmE s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land wmE 8) 0, SRes.ok s rs, bsDoStep goF goS sst y curY0 curHist hist ek p 3 s rs)).bind fun s3 rs3 =>
  (sel(Nat.beq (Nat.land wmE 16) 0, SRes.ok s3 rs3, bsDoStep goF goS sst y curY0 curHist hist ek p 4 s3 rs3)).bind fun s4 rs4 =>
  (sel(Nat.beq (Nat.land wmE 32) 0, SRes.ok s4 rs4, bsDoStep goF goS sst y curY0 curHist hist ek p 5 s4 rs4)).bind fun s5 rs5 =>
    sel(Nat.beq (Nat.land wmE 64) 0, SRes.ok s5 rs5, bsDoStep goF goS sst y curY0 curHist hist ek p 6 s5 rs5)

noncomputable def bsKUnroll (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p wmE s : Nat) (rs : List Nat) : SRes :=
  (sel(Nat.beq (Nat.land wmE 1) 0, SRes.ok s rs, bsDoStep goF goS sst y curY0 curHist hist ek p 0 s rs)).bind fun s0 rs0 =>
  (sel(Nat.beq (Nat.land wmE 2) 0, SRes.ok s0 rs0, bsDoStep goF goS sst y curY0 curHist hist ek p 1 s0 rs0)).bind fun s1 rs1 =>
  (sel(Nat.beq (Nat.land wmE 4) 0, SRes.ok s1 rs1, bsDoStep goF goS sst y curY0 curHist hist ek p 2 s1 rs1)).bind fun s2 rs2 =>
    sel(Nat.blt wmE 8, SRes.ok s2 rs2, bsKHigh goF goS sst y curY0 curHist hist ek p wmE s2 rs2)

noncomputable def bsEkCollBody (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek p wm s1 : Nat) (rs : List Nat) (mr : Nat) : SRes :=
  sel(Nat.beq mr 0, SRes.fail,
    let wmE := Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 (Nat.pred mr))))
    sel(Nat.beq wmE 0, SRes.ok s1 rs, bsKUnroll goF goS sst y curY0 curHist hist ek p wmE s1 rs))

noncomputable def bsEkRun (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist ek wm s : Nat) (rs : List Nat) : SRes :=
  let p := seam8 y ek
  pullS s rs fun s0 rs0 =>
    sel(Nat.beq (Nat.land s0 1) 0,
      bsKUnroll goF goS sst y curY0 curHist hist ek p wm (Nat.shiftRight s0 1) rs0,
      let he := Nat.land (Nat.shiftRight mdSlowHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s0 1) 1023) 4)) 4095
      let curLen := Nat.land (Nat.shiftRight sst 30) 7
      bsEkCollBody goF goS sst y curY0 curHist hist ek p wm (Nat.shiftRight s0 (Nat.land he 15)) rs0
        (matchSlow (getSlowSlot curLen curHist hist (Nat.shiftRight he 4)) (unseam5 p)))

@[inline] noncomputable def slowBwM42 (sc20 f zrun pz pd s5z started : Nat) : Nat :=
  let useLoc := Nat.beq started 1 && Nat.beq s5z 1 && Nat.ble 1 pd && Nat.ble pd 6 &&
    Nat.ble zrun 4 && Nat.ble 11 sc20 && Nat.ble sc20 64
  sel(useLoc,
    let pzC := sel(Nat.ble pz 4, pz, 4)
    let fc := sel(Nat.beq zrun 0, sel(Nat.beq f 2, 1, 0), Nat.add zrun 1)
    bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 (Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1))) fc) 6) (Nat.sub sc20 11)),
    let raw := Nat.mul (bwRuleMask sc20 f zrun started) 0x810204081
    sel(Nat.ble 1 zrun, Nat.land raw 0x3ffefdfbf7e, raw))

noncomputable def bsStepBody (goF : FastFn) (goS : SlowFn) (sst y curY0 curHist hist s : Nat) (rs : List Nat) (m42 : Nat) : SRes :=
  sel(Nat.beq m42 0, SRes.ok s rs,
    sel(Nat.beq (Nat.land m42 0x7ffffffff) 0,
      bsEkRun goF goS sst y curY0 curHist hist 5 (Nat.land (Nat.shiftRight m42 35) 127) s rs,
      let w0 := Nat.land m42 127
      (sel(Nat.beq w0 0, SRes.ok s rs, bsEkRun goF goS sst y curY0 curHist hist 0 w0 s rs)).bind fun s0 rs0 =>
      let w1 := Nat.land (Nat.shiftRight m42 7) 127
      (sel(Nat.beq w1 0, SRes.ok s0 rs0, bsEkRun goF goS sst y curY0 curHist hist 1 w1 s0 rs0)).bind fun s1 rs1 =>
      let w2 := Nat.land (Nat.shiftRight m42 14) 127
      (sel(Nat.beq w2 0, SRes.ok s1 rs1, bsEkRun goF goS sst y curY0 curHist hist 2 w2 s1 rs1)).bind fun s2 rs2 =>
      let w3 := Nat.land (Nat.shiftRight m42 21) 127
      (sel(Nat.beq w3 0, SRes.ok s2 rs2, bsEkRun goF goS sst y curY0 curHist hist 3 w3 s2 rs2)).bind fun s3 rs3 =>
      let w4 := Nat.land (Nat.shiftRight m42 28) 127
      (sel(Nat.beq w4 0, SRes.ok s3 rs3, bsEkRun goF goS sst y curY0 curHist hist 4 w4 s3 rs3)).bind fun s4 rs4 =>
      let w5 := Nat.land (Nat.shiftRight m42 35) 127
      sel(Nat.beq w5 0, SRes.ok s4 rs4, bsEkRun goF goS sst y curY0 curHist hist 5 w5 s4 rs4)))

noncomputable def bsStep (goF : FastFn) (goS : SlowFn) : SlowFn :=
  fun sst y curY0 curHist hist s rs =>
    let sc20 := Nat.land sst 127
    let dAcc := Nat.land (Nat.shiftRight sst 7) 511
    let f := Nat.land (Nat.shiftRight sst 16) 3
    let viol := Nat.beq f 0 &&
      (Nat.blt 76 sc20 || (Nat.ble 105 dAcc && Nat.blt 74 sc20) || (Nat.ble 111 dAcc && Nat.blt 73 sc20))
    sel(viol, SRes.fail,
      let zrun := Nat.land (Nat.shiftRight sst 19) 7
      let pz := Nat.land (Nat.shiftRight sst 22) 7
      let pd := Nat.land (Nat.shiftRight sst 25) 7
      let s5z := Nat.land (Nat.shiftRight sst 28) 1
      let started := Nat.land (Nat.shiftRight sst 29) 1
      bsStepBody goF goS sst y curY0 curHist hist s rs (slowBwM42 sc20 f zrun pz pd s5z started))

noncomputable def chkBw (fuel : Nat) : FastFn × SlowFn :=
  @Nat.rec (fun _ => FastFn × SlowFn)
    (fun _ _ _ _ _ => SRes.fail, fun _ _ _ _ _ _ _ => SRes.fail)
    (fun _ ih => (bfStep ih.1 ih.2, bsStep ih.1 ih.2))
    fuel

def SafeBwChild (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (st y hist z d : Nat) : Prop :=
  let sc20 := Nat.add (Nat.land st 63) 16
  let dAcc := Nat.shiftRight st 11
  let ny := match z, d with
    | 1, 2 => stepZ1D2 y | 1, 3 => stepZ1D3 y | 2, 2 => stepZ2D2 y | 2, 3 => stepZ2D3 y
    | 3, 2 => stepZ3D2 y | 3, 3 => stepZ3D3 y | 4, 2 => stepZ4D2 y | _, _ => stepZ4D3 y
  let off := match z, d with
    | 1, 2 => 0xd000000 | 1, 3 => 0xc000000 | 2, 2 => 0x15000000 | 2, 3 => 0x14000000
    | 3, 2 => 0x1d000000 | 3, 3 => 0x1c000000 | 4, 2 => 0x25000000 | _, _ => 0x24000000
  let nh := Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 y) 32) (Nat.lor off y))
  let nsc := Nat.sub (Nat.add sc20 (Nat.mul 4 z)) (Nat.sub (Nat.mul 9 d) 4)
  let nd := Nat.add dAcc d
  let nidx := Nat.add (Nat.mul 6 z) (Nat.sub d 1)
  if (Nat.ble 18 nsc && Nat.blt (Nat.sub nsc 3) (fastMax nidx)) = true then
    PF (Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16))) ny nh
  else
    PS (packSlowSt nsc nd 2 0 0 z d 1 1 0 0) ny 0 0 nh

def SafeBwMask (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (m8 st y hist : Nat) : Prop :=
  (Nat.land m8 1 ≠ 0 → SafeBwChild PF PS st y hist 1 2) ∧
  (Nat.land m8 16 ≠ 0 → SafeBwChild PF PS st y hist 1 3) ∧
  (Nat.land m8 2 ≠ 0 → SafeBwChild PF PS st y hist 2 2) ∧
  (Nat.land m8 32 ≠ 0 → SafeBwChild PF PS st y hist 2 3) ∧
  (Nat.land m8 4 ≠ 0 → SafeBwChild PF PS st y hist 3 2) ∧
  (Nat.land m8 64 ≠ 0 → SafeBwChild PF PS st y hist 3 3) ∧
  (Nat.land m8 8 ≠ 0 → SafeBwChild PF PS st y hist 4 2) ∧
  (Nat.land m8 128 ≠ 0 → SafeBwChild PF PS st y hist 4 3)

def SafeBwSlowStep (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (sst y curY0 curHist hist ek p d : Nat) : Prop :=
  let sc20 := Nat.land sst 127
  let dAcc := Nat.land (Nat.shiftRight sst 7) 511
  let f := Nat.land (Nat.shiftRight sst 16) 3
  let zrun := Nat.land (Nat.shiftRight sst 19) 7
  let pz := Nat.land (Nat.shiftRight sst 22) 7
  let pd := Nat.land (Nat.shiftRight sst 25) 7
  let s5z := Nat.land (Nat.shiftRight sst 28) 1
  let started := Nat.land (Nat.shiftRight sst 29) 1
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  if d = 0 then
    let ny0 := bif Nat.beq curLen 0 then y else curY0
    let nCurH := pushHist (packSlowEnt p 7 (inv32 (unseam5 p))) curHist
    let ns5z := bif (Nat.beq s5z 1 && Nat.beq ek 5) then 1 else 0
    PS (packSlowSt (Nat.add sc20 4) dAcc 0 0 (Nat.add zrun 1) pz pd ns5z started (Nat.add curLen 1) 0)
      (excBlk6 p) ny0 nCurH hist
  else
    let k := Nat.sub 6 d
    let yExit := match d with
      | 1 => excBlk5 p | 2 => excBlk4 p | 3 => excBlk3 p
      | 4 => excBlk2 p | 5 => excBlk1 p | _ => excBlk0 p
    let isMac := (Nat.beq curLen 0 && Nat.beq ek 5) || (Nat.blt 0 curLen && Nat.beq s5z 1 && Nat.beq ek 5)
    let nh := bif isMac then
      let my0 := bif Nat.beq curLen 0 then y else curY0
      pushHist (packMacroEnt my0 curLen (Nat.add k 1) (inv32 my0)) hist
    else
      pushHist (packSlowEnt p (Nat.add k 1) (inv32 (unseam5 p))) (appendHist curLen curHist hist)
    let nsc := Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
    let nd := Nat.add dAcc d
    let nf := bif Nat.beq f 0 then (bif Nat.ble 2 d then 2 else 1) else (bif Nat.ble 2 d then 2 else f)
    let npz := bif (Nat.beq f 0 && Nat.beq ek 5 && (Nat.beq s5z 1 || Nat.beq started 0)) then zrun else 0
    let pz2 := bif Nat.ble npz 4 then npz else 4
    let nidx := Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
    if (Nat.beq nf 2 && Nat.ble 18 nsc && Nat.blt (Nat.sub nsc 3) (fastMax nidx)) = true then
      PF (Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16))) yExit nh
    else
      PS (packSlowSt nsc nd nf 0 0 pz2 d 1 1 0 0) yExit 0 0 nh

def SafeBwSlowEk (PF : Nat → Nat → Nat → Prop) (PS : Nat → Nat → Nat → Nat → Nat → Prop)
    (sst y curY0 curHist hist ek wm : Nat) : Prop :=
  wm = 0 ∨
  let p := seam8 y ek
  let curLen := Nat.land (Nat.shiftRight sst 30) 7
  (∀ d ≤ 6, Nat.land wm (Nat.shiftLeft 1 d) ≠ 0 → SafeBwSlowStep PF PS sst y curY0 curHist hist ek p d) ∨
  ∃ md sCol, EntCollSlow (getSlowSlot curLen curHist hist md) (unseam5 p) sCol ∧
    ∀ d ≤ 6, Nat.land (Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 sCol)))) (Nat.shiftLeft 1 d) ≠ 0 →
      SafeBwSlowStep PF PS sst y curY0 curHist hist ek p d

def SafeBwPair : Nat → (Nat → Nat → Nat → Prop) × (Nat → Nat → Nat → Nat → Nat → Prop)
  | 0 => (fun _ _ _ => False, fun _ _ _ _ _ => False)
  | fuel + 1 =>
    let ih := SafeBwPair fuel
    (fun st y hist =>
      let m8 := Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.land st 2047) 3)) 255
      m8 = 0 ∨
      SafeBwMask ih.1 ih.2 m8 st y hist ∨
      ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeBwMask ih.1 ih.2 (Nat.land m8 km) st y hist,
     fun sst y curY0 curHist hist =>
      let sc20 := Nat.land sst 127
      let dAcc := Nat.land (Nat.shiftRight sst 7) 511
      let f := Nat.land (Nat.shiftRight sst 16) 3
      let zrun := Nat.land (Nat.shiftRight sst 19) 7
      let pz := Nat.land (Nat.shiftRight sst 22) 7
      let pd := Nat.land (Nat.shiftRight sst 25) 7
      let s5z := Nat.land (Nat.shiftRight sst 28) 1
      let started := Nat.land (Nat.shiftRight sst 29) 1
      (f = 0 → sc20 ≤ 76 ∧ (105 ≤ dAcc → sc20 ≤ 74) ∧ (111 ≤ dAcc → sc20 ≤ 73)) ∧
      let m42 := slowBwM42 sc20 f zrun pz pd s5z started
      ∀ ek < 6, SafeBwSlowEk ih.1 ih.2 sst y curY0 curHist hist ek
        (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127))

def SafeBwFast (fuel st y hist : Nat) : Prop := (SafeBwPair fuel).1 st y hist
def SafeBwSlow (fuel sst y curY0 curHist hist : Nat) : Prop := (SafeBwPair fuel).2 sst y curY0 curHist hist

private theorem SafeBwMask_zero {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (st y hist : Nat) : SafeBwMask PF PS 0 st y hist :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
   fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩

private theorem bwStepChild_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (st y hist z d s : Nat) (rs : List Nat)
    (h : bwStepChild goF goS st y hist z d
      (match z, d with
        | 1, 2 => stepZ1D2 y | 1, 3 => stepZ1D3 y | 2, 2 => stepZ2D2 y | 2, 3 => stepZ2D3 y
        | 3, 2 => stepZ3D2 y | 3, 3 => stepZ3D3 y | 4, 2 => stepZ4D2 y | _, _ => stepZ4D3 y)
      (match z, d with
        | 1, 2 => 0xd000000 | 1, 3 => 0xc000000 | 2, 2 => 0x15000000 | 2, 3 => 0x14000000
        | 3, 2 => 0x1d000000 | 3, 3 => 0x1c000000 | 4, 2 => 0x25000000 | _, _ => 0x24000000)
      s rs ≠ SRes.fail) :
    SafeBwChild PF PS st y hist z d := by
  unfold bwStepChild at h; unfold SafeBwChild; dsimp only at h ⊢; rw [cond_rec] at h
  exact bif_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h

private theorem bfChD2_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (hlt : m8 < 16)
    (h : bfChD2 goF goS m8 st y hist s rs ≠ SRes.fail) :
    SafeBwMask PF PS m8 st y hist := by
  have ⟨h16, h32, h64, h128⟩ := m8_lt_16_hi m8 hlt
  unfold bfChD2 at h
  have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h
  have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
  have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
  have p1 := sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 1 2 x xs hx) hr1
  have p2 := sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 2 2 x xs hx) hr2
  have p3 := sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 3 2 x xs hx) hr3
  have p4 := sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 4 2 x xs hx) h4
  exact ⟨fun a => p1 (beq_false_of_ne a), fun a => absurd h16 a,
    fun a => p2 (beq_false_of_ne a), fun a => absurd h32 a,
    fun a => p3 (beq_false_of_ne a), fun a => absurd h64 a,
    fun a => p4 (beq_false_of_ne a), fun a => absurd h128 a⟩

private theorem bfCh12_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (h : bfCh12 goF goS m8 st y hist s rs ≠ SRes.fail) :
    (Nat.land m8 1 ≠ 0 → SafeBwChild PF PS st y hist 1 2) ∧
    (Nat.land m8 16 ≠ 0 → SafeBwChild PF PS st y hist 1 3) ∧
    (Nat.land m8 2 ≠ 0 → SafeBwChild PF PS st y hist 2 2) ∧
    (Nat.land m8 32 ≠ 0 → SafeBwChild PF PS st y hist 2 3) := by
  unfold bfCh12 at h
  have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h
  have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
  have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
  exact ⟨fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 1 2 x xs hx) hr1 (beq_false_of_ne a),
    fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 1 3 x xs hx) hr2 (beq_false_of_ne a),
    fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 2 2 x xs hx) hr3 (beq_false_of_ne a),
    fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 2 3 x xs hx) h4 (beq_false_of_ne a)⟩

private theorem bfCh34_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (h : bfCh34 goF goS m8 st y hist s rs ≠ SRes.fail) :
    (Nat.land m8 4 ≠ 0 → SafeBwChild PF PS st y hist 3 2) ∧
    (Nat.land m8 64 ≠ 0 → SafeBwChild PF PS st y hist 3 3) ∧
    (Nat.land m8 8 ≠ 0 → SafeBwChild PF PS st y hist 4 2) ∧
    (Nat.land m8 128 ≠ 0 → SafeBwChild PF PS st y hist 4 3) := by
  unfold bfCh34 at h
  have ⟨hr5, s5, rs5, h6⟩ := sres_bind_ne h
  have ⟨hr6, s6, rs6, h7⟩ := sres_bind_ne h6
  have ⟨hr7, s7, rs7, h8⟩ := sres_bind_ne h7
  exact ⟨fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 3 2 x xs hx) hr5 (beq_false_of_ne a),
    fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 3 3 x xs hx) hr6 (beq_false_of_ne a),
    fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 4 2 x xs hx) hr7 (beq_false_of_ne a),
    fun a => sres_seq_step (fun x xs hx => bwStepChild_sound hF hS st y hist 4 3 x xs hx) h8 (beq_false_of_ne a)⟩

private theorem bfChildren_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (m8 st y hist s : Nat) (rs : List Nat) (h : bfChildren goF goS m8 st y hist s rs ≠ SRes.fail) :
    SafeBwMask PF PS m8 st y hist := by
  unfold bfChildren at h; rw [cond_rec] at h
  cases h8 : Nat.beq m8 8 with
  | true =>
    rw [h8] at h; have ⟨a, b, c, d, e, f, g⟩ := m8_eq_8_bits m8 (Nat.eq_of_beq_eq_true h8)
    exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q,
      fun q => absurd e q, fun q => absurd f q, fun _ => bwStepChild_sound hF hS st y hist 4 2 s rs h,
      fun q => absurd g q⟩
  | false =>
    rw [h8] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases h16 : Nat.blt m8 16 with
    | true =>
      rw [h16] at h; dsimp only [Bool.cond_true] at h; rw [cond_rec] at h
      cases h12 : Nat.beq m8 12 with
      | true =>
        rw [h12] at h; dsimp only [Bool.cond_true] at h
        have ⟨hr, s1, rs1, hr2⟩ := sres_bind_ne h
        have ⟨a, b, c, d, f, g⟩ := m8_eq_12_bits m8 (Nat.eq_of_beq_eq_true h12)
        exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q,
          fun _ => bwStepChild_sound hF hS st y hist 3 2 s rs hr, fun q => absurd f q,
          fun _ => bwStepChild_sound hF hS st y hist 4 2 s1 rs1 hr2, fun q => absurd g q⟩
      | false =>
        rw [h12] at h; exact bfChD2_sound hF hS m8 st y hist s rs (Nat.le_of_ble_eq_true h16) h
    | false =>
      rw [h16] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
      cases h33 : Nat.beq (Nat.land m8 0x33) 0 with
      | true =>
        rw [h33] at h
        have ⟨a, b, c, d⟩ := m8_land_33_zero m8 (Nat.eq_of_beq_eq_true h33)
        have ⟨p5, p6, p7, p8⟩ := bfCh34_sound hF hS m8 st y hist s rs h
        exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q, p5, p6, p7, p8⟩
      | false =>
        rw [h33] at h; dsimp only [Bool.cond_false] at h
        have ⟨hr, s1, rs1, hr2⟩ := sres_bind_ne h
        have ⟨p1, p2, p3, p4⟩ := bfCh12_sound hF hS m8 st y hist s rs hr
        have ⟨p5, p6, p7, p8⟩ := bfCh34_sound hF hS m8 st y hist s1 rs1 hr2
        exact ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩

private theorem bsDoStep_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p d s : Nat) (rs : List Nat) (h : bsDoStep goF goS sst y curY0 curHist hist ek p d s rs ≠ SRes.fail) :
    SafeBwSlowStep PF PS sst y curY0 curHist hist ek p d := by
  unfold bsDoStep at h; unfold SafeBwSlowStep; dsimp only at h ⊢; simp only [cond_rec] at h
  cases hd0 : Nat.beq d 0 with
  | true => rw [hd0] at h; dsimp only [Bool.cond_true] at h; simp only [Nat.eq_of_beq_eq_true hd0, ↓reduceIte]; exact hS _ _ _ _ _ _ _ h
  | false =>
    rw [hd0] at h; simp only [ne_of_beq_false hd0, ↓reduceIte]; dsimp only [Bool.cond_false] at h
    exact bif_imp (hF _ _ _ _ _) (hS _ _ _ _ _ _ _) h

private theorem bsKUnroll_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek p wmE s : Nat) (rs : List Nat)
    (h : bsKUnroll goF goS sst y curY0 curHist hist ek p wmE s rs ≠ SRes.fail) :
    ∀ d ≤ 6, Nat.land wmE (Nat.shiftLeft 1 d) ≠ 0 → SafeBwSlowStep PF PS sst y curY0 curHist hist ek p d := by
  unfold bsKUnroll at h
  have ⟨hr0, s0, rs0, h1⟩ := sres_bind_ne h
  have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h1
  have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
  have p0 := sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 0 x xs hx) hr0
  have p1 := sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 1 x xs hx) hr1
  have p2 := sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 2 x xs hx) hr2
  rw [cond_rec] at h3
  have pHi : (Nat.land wmE 8 ≠ 0 → SafeBwSlowStep PF PS sst y curY0 curHist hist ek p 3) ∧
      (Nat.land wmE 16 ≠ 0 → SafeBwSlowStep PF PS sst y curY0 curHist hist ek p 4) ∧
      (Nat.land wmE 32 ≠ 0 → SafeBwSlowStep PF PS sst y curY0 curHist hist ek p 5) ∧
      (Nat.land wmE 64 ≠ 0 → SafeBwSlowStep PF PS sst y curY0 curHist hist ek p 6) := by
    cases hlt : Nat.blt wmE 8 with
    | true =>
      have ⟨a, b, c, d⟩ := wm_lt_8_hi wmE (Nat.le_of_ble_eq_true hlt)
      exact ⟨fun q => absurd a q, fun q => absurd b q, fun q => absurd c q, fun q => absurd d q⟩
    | false =>
      rw [hlt] at h3; unfold bsKHigh at h3
      have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
      have ⟨hr4, s4, rs4, h5⟩ := sres_bind_ne h4
      have ⟨hr5, s5, rs5, h6⟩ := sres_bind_ne h5
      exact ⟨fun a => sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 3 x xs hx) hr3 (beq_false_of_ne a),
        fun a => sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 4 x xs hx) hr4 (beq_false_of_ne a),
        fun a => sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 5 x xs hx) hr5 (beq_false_of_ne a),
        fun a => sres_seq_step (fun x xs hx => bsDoStep_sound hF hS sst y curY0 curHist hist ek p 6 x xs hx) h6 (beq_false_of_ne a)⟩
  intro d hd hm
  match d with
  | 0 => exact p0 (beq_false_of_ne hm)
  | 1 => exact p1 (beq_false_of_ne hm)
  | 2 => exact p2 (beq_false_of_ne hm)
  | 3 => exact pHi.1 hm
  | 4 => exact pHi.2.1 hm
  | 5 => exact pHi.2.2.1 hm
  | 6 => exact pHi.2.2.2 hm
  | _ + 7 => omega

private theorem bsEkRun_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist ek wm s : Nat) (rs : List Nat) (h : bsEkRun goF goS sst y curY0 curHist hist ek wm s rs ≠ SRes.fail) :
    SafeBwSlowEk PF PS sst y curY0 curHist hist ek wm := by
  unfold bsEkRun at h; dsimp only at h
  rcases pullS_sound h with ⟨s0, rs0, h0⟩
  rcases sel_split h0 with ⟨_, ht⟩ | ⟨_, hf⟩
  · exact Or.inr (Or.inl (bsKUnroll_sound hF hS sst y curY0 curHist hist ek _ wm _ _ ht))
  · have hColl : ∀ (s1 : Nat) (rs1 : List Nat) (md mr : Nat),
        bsEkCollBody goF goS sst y curY0 curHist hist ek (seam8 y ek) wm s1 rs1 mr ≠ SRes.fail →
        matchSlow (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist md) (unseam5 (seam8 y ek)) = mr →
        SafeBwSlowEk PF PS sst y curY0 curHist hist ek wm := by
      intro s1 rs1 md mr hr hmr_eq; unfold bsEkCollBody at hr; dsimp only at hr
      have ⟨hmr, h2⟩ := sres_guard_nat hr
      have hc := matchSlow_sound (getSlowSlot (Nat.land (Nat.shiftRight sst 30) 7) curHist hist md) (unseam5 (seam8 y ek)) (hmr_eq.symm ▸ hmr)
      rw [hmr_eq] at hc
      refine Or.inr (Or.inr ⟨md, Nat.pred mr, hc, ?_⟩)
      rw [cond_rec] at h2
      cases h0' : Nat.beq (Nat.land wm (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 (Nat.pred mr))))) 0 with
      | true => intro d _ hm; rw [Nat.eq_of_beq_eq_true h0'] at hm; exact absurd (Nat.zero_and _) hm
      | false => rw [h0'] at h2; exact bsKUnroll_sound hF hS sst y curY0 curHist hist ek _ _ _ _ h2
    let he := Nat.land (Nat.shiftRight mdSlowHuffLut (Nat.shiftLeft (Nat.land (Nat.shiftRight s0 1) 1023) 4)) 4095
    let curLen := Nat.land (Nat.shiftRight sst 30) 7
    exact hColl (Nat.shiftRight s0 (Nat.land he 15)) rs0 (Nat.shiftRight he 4)
      (matchSlow (getSlowSlot curLen curHist hist (Nat.shiftRight he 4)) (unseam5 (seam8 y ek))) hf rfl

private theorem bfStepBody_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (st y hist s : Nat) (rs : List Nat) (m8 : Nat) (h : bfStepBody goF goS st y hist s rs m8 ≠ SRes.fail) :
    m8 = 0 ∨ SafeBwMask PF PS m8 st y hist ∨
    ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeBwMask PF PS (Nat.land m8 km) st y hist := by
  unfold bfStepBody at h; dsimp only at h; rw [cond_rec] at h
  cases h0 : Nat.beq m8 0 with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true h0)
  | false =>
    rw [h0] at h; dsimp only [Bool.cond_false] at h
    rcases pullS_sound h with ⟨s0, rs0, h1⟩
    rcases sel_split h1 with ⟨_, ht⟩ | ⟨_, hf⟩
    · exact Or.inr (Or.inl (bfChildren_sound hF hS m8 st y hist _ _ ht))
    · have hColl : ∀ (s1 : Nat) (rs1 : List Nat) (md mr : Nat),
          bfCollBody goF goS m8 st y hist s1 rs1 mr ≠ SRes.fail →
          matchFast (getSlot hist md) y = mr →
          ∃ md km, EntCollFast (getSlot hist md) y km ∧ SafeBwMask PF PS (Nat.land m8 km) st y hist := by
        intro s1 rs1 md mr hr hmr_eq; unfold bfCollBody at hr; dsimp only at hr
        have ⟨hmr, h2⟩ := sres_guard_nat hr
        have hc := matchFast_sound (getSlot hist md) y (hmr_eq.symm ▸ hmr)
        rw [hmr_eq] at hc
        refine ⟨md, Nat.pred mr, hc, ?_⟩
        rw [cond_rec] at h2
        cases hm0 : Nat.beq (Nat.land m8 (Nat.pred mr)) 0 with
        | true => rw [Nat.eq_of_beq_eq_true hm0]; exact SafeBwMask_zero st y hist
        | false => rw [hm0] at h2; exact bfChildren_sound hF hS _ st y hist _ _ h2
      exact Or.inr (Or.inr (hColl _ rs0 _ _ hf rfl))

private theorem bsStepBody_sound {goF : FastFn} {goS : SlowFn}
    {PF : Nat → Nat → Nat → Prop} {PS : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : ∀ st y hist s rs, goF st y hist s rs ≠ SRes.fail → PF st y hist)
    (hS : ∀ sst y curY0 curHist hist s rs, goS sst y curY0 curHist hist s rs ≠ SRes.fail → PS sst y curY0 curHist hist)
    (sst y curY0 curHist hist s : Nat) (rs : List Nat) (m42 : Nat)
    (h : bsStepBody goF goS sst y curY0 curHist hist s rs m42 ≠ SRes.fail) :
    ∀ ek < 6, SafeBwSlowEk PF PS sst y curY0 curHist hist ek (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127) := by
  unfold bsStepBody at h; dsimp only at h; rw [cond_rec] at h
  cases hz : Nat.beq m42 0 with
  | true =>
    have h0 := Nat.eq_of_beq_eq_true hz; subst h0
    intro ek _; exact Or.inl (by change (0 >>> _) &&& 127 = 0; rw [Nat.zero_shiftRight, Nat.zero_and])
  | false =>
    rw [hz] at h; dsimp only [Bool.cond_false] at h; rw [cond_rec] at h
    cases hlo : Nat.beq (Nat.land m42 0x7ffffffff) 0 with
    | true =>
      rw [hlo] at h; dsimp only [Bool.cond_true] at h
      have hlo0 := Nat.eq_of_beq_eq_true hlo
      intro ek hlt
      by_cases h5 : ek = 5
      · subst h5; exact bsEkRun_sound hF hS sst y curY0 curHist hist 5 _ s rs h
      · exact Or.inl (m42_lo35_zero m42 hlo0 ek (by omega))
    | false =>
      rw [hlo] at h; dsimp only [Bool.cond_false] at h
      have ⟨hr0, s0, rs0, h1⟩ := sres_bind_ne h
      have ⟨hr1, s1, rs1, h2⟩ := sres_bind_ne h1
      have ⟨hr2, s2, rs2, h3⟩ := sres_bind_ne h2
      have ⟨hr3, s3, rs3, h4⟩ := sres_bind_ne h3
      have ⟨hr4, s4, rs4, h5⟩ := sres_bind_ne h4
      have p0 := sres_seq_step (fun x xs hx => bsEkRun_sound hF hS sst y curY0 curHist hist 0 _ x xs hx) hr0
      have p1 := sres_seq_step (fun x xs hx => bsEkRun_sound hF hS sst y curY0 curHist hist 1 _ x xs hx) hr1
      have p2 := sres_seq_step (fun x xs hx => bsEkRun_sound hF hS sst y curY0 curHist hist 2 _ x xs hx) hr2
      have p3 := sres_seq_step (fun x xs hx => bsEkRun_sound hF hS sst y curY0 curHist hist 3 _ x xs hx) hr3
      have p4 := sres_seq_step (fun x xs hx => bsEkRun_sound hF hS sst y curY0 curHist hist 4 _ x xs hx) hr4
      have p5 := sres_seq_step (fun x xs hx => bsEkRun_sound hF hS sst y curY0 curHist hist 5 _ x xs hx) h5
      intro ek hlt
      match ek with
      | 0 => by_cases q : Nat.land m42 127 = 0; exact Or.inl (by simpa using q); exact p0 (beq_false_of_ne q)
      | 1 => by_cases q : Nat.land (Nat.shiftRight m42 7) 127 = 0; exact Or.inl q; exact p1 (beq_false_of_ne q)
      | 2 => by_cases q : Nat.land (Nat.shiftRight m42 14) 127 = 0; exact Or.inl q; exact p2 (beq_false_of_ne q)
      | 3 => by_cases q : Nat.land (Nat.shiftRight m42 21) 127 = 0; exact Or.inl q; exact p3 (beq_false_of_ne q)
      | 4 => by_cases q : Nat.land (Nat.shiftRight m42 28) 127 = 0; exact Or.inl q; exact p4 (beq_false_of_ne q)
      | 5 => by_cases q : Nat.land (Nat.shiftRight m42 35) 127 = 0; exact Or.inl q; exact p5 (beq_false_of_ne q)
      | _ + 6 => omega

theorem chkBw_sound : ∀ fuel,
    (∀ st y hist s rs, (chkBw fuel).1 st y hist s rs ≠ SRes.fail → SafeBwFast fuel st y hist) ∧
    (∀ sst y curY0 curHist hist s rs, (chkBw fuel).2 sst y curY0 curHist hist s rs ≠ SRes.fail →
      SafeBwSlow fuel sst y curY0 curHist hist)
  | 0 => ⟨fun _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h⟩
  | fuel + 1 =>
    let ⟨ihF, ihS⟩ := chkBw_sound fuel
    ⟨fun st y hist s rs h => bfStepBody_sound ihF ihS st y hist s rs _ h,
     fun sst y curY0 curHist hist s rs h => by
      unfold chkBw bsStep at h; dsimp only at h
      have ⟨hv, hbody⟩ := sel_guard_false h
      refine ⟨fun hf0 => ?_, bsStepBody_sound ihF ihS sst y curY0 curHist hist s rs _ hbody⟩
      have hf0b : Nat.beq (Nat.land (Nat.shiftRight sst 16) 3) 0 = true := Nat.beq_eq.mpr hf0
      rw [hf0b, Bool.true_and] at hv
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hv
      rcases hv with ⟨⟨h76, h105⟩, h111⟩
      refine ⟨?_, fun hd => ?_, fun hd => ?_⟩
      · exact Nat.le_of_not_lt fun hgt => by
          have h' : Nat.blt 76 (Nat.land sst 127) = true := Nat.ble_eq.mpr hgt; rw [h'] at h76; cases h76
      · exact Nat.le_of_not_lt fun hgt => by
          have h1 : Nat.ble 105 (Nat.land (Nat.shiftRight sst 7) 511) = true := Nat.ble_eq.mpr hd
          have h2 : Nat.blt 74 (Nat.land sst 127) = true := Nat.ble_eq.mpr hgt
          rcases h105 with q | q
          · rw [h1] at q; cases q
          · rw [h2] at q; cases q
      · exact Nat.le_of_not_lt fun hgt => by
          have h1 : Nat.ble 111 (Nat.land (Nat.shiftRight sst 7) 511) = true := Nat.ble_eq.mpr hd
          have h2 : Nat.blt 73 (Nat.land sst 127) = true := Nat.ble_eq.mpr hgt
          rcases h111 with q | q
          · rw [h1] at q; cases q
          · rw [h2] at q; cases q⟩

structure BwItem where
  hitIdx : Nat
  stream : List Nat

noncomputable def checkBwItem (fuel : Nat) (b : BwItem) : Bool :=
  match hits22[b.hitIdx]? with
  | none => false
  | some hr =>
    ((chkBw fuel).2 (packSlowSt hr.sc20 hr.dAcc 0 0 2 0 0 0 0 0 0) hr.revY 0 0 hr.revHist 1 b.stream).isDone

def SafeBwIdx (fuel i : Nat) : Prop :=
  match hits22[i]? with
  | none => False
  | some hr => SafeBwSlow fuel (packSlowSt hr.sc20 hr.dAcc 0 0 2 0 0 0 0 0 0) hr.revY 0 0 hr.revHist

theorem checkBwItem_sound (fuel : Nat) (b : BwItem) (h : checkBwItem fuel b = true) :
    SafeBwIdx fuel b.hitIdx := by
  unfold checkBwItem at h; unfold SafeBwIdx
  cases hh : hits22[b.hitIdx]? with
  | none => rw [hh] at h; cases h
  | some hr =>
    rw [hh] at h
    exact (chkBw_sound fuel).2 _ _ _ _ _ _ _ (sres_ne_fail_of_isDone h)

private theorem SafeBwPair_mono : ∀ fuel,
    (∀ st y hist, (SafeBwPair fuel).1 st y hist → (SafeBwPair (fuel + 1)).1 st y hist) ∧
    (∀ sst y curY0 curHist hist, (SafeBwPair fuel).2 sst y curY0 curHist hist → (SafeBwPair (fuel + 1)).2 sst y curY0 curHist hist)
  | 0 => ⟨fun _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h⟩
  | fuel + 1 =>
    let ⟨ihF, ihS⟩ := SafeBwPair_mono fuel
    have hCh : ∀ st y hist z d, SafeBwChild (SafeBwPair fuel).1 (SafeBwPair fuel).2 st y hist z d →
        SafeBwChild (SafeBwPair (fuel + 1)).1 (SafeBwPair (fuel + 1)).2 st y hist z d := by
      intro st y hist z d h; unfold SafeBwChild at h ⊢
      exact if_imp (ihF _ _ _) (ihS _ _ _ _ _) h
    have hMk : ∀ m8 st y hist, SafeBwMask (SafeBwPair fuel).1 (SafeBwPair fuel).2 m8 st y hist →
        SafeBwMask (SafeBwPair (fuel + 1)).1 (SafeBwPair (fuel + 1)).2 m8 st y hist := by
      intro m8 st y hist ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨fun a => hCh _ _ _ _ _ (h1 a), fun a => hCh _ _ _ _ _ (h2 a),
        fun a => hCh _ _ _ _ _ (h3 a), fun a => hCh _ _ _ _ _ (h4 a),
        fun a => hCh _ _ _ _ _ (h5 a), fun a => hCh _ _ _ _ _ (h6 a),
        fun a => hCh _ _ _ _ _ (h7 a), fun a => hCh _ _ _ _ _ (h8 a)⟩
    have hSt : ∀ sst y curY0 curHist hist ek p d,
        SafeBwSlowStep (SafeBwPair fuel).1 (SafeBwPair fuel).2 sst y curY0 curHist hist ek p d →
        SafeBwSlowStep (SafeBwPair (fuel + 1)).1 (SafeBwPair (fuel + 1)).2 sst y curY0 curHist hist ek p d := by
      intro sst y curY0 curHist hist ek p d h
      unfold SafeBwSlowStep at h ⊢
      exact if_imp (ihS _ _ _ _ _) (if_imp (ihF _ _ _) (ihS _ _ _ _ _)) h
    ⟨fun st y hist h => by
      rcases h with h0 | hm | ⟨md, km, hc, hm⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl (hMk _ _ _ _ hm))
      · exact Or.inr (Or.inr ⟨md, km, hc, hMk _ _ _ _ hm⟩),
     fun sst y curY0 curHist hist ⟨hh, hek⟩ => ⟨hh, fun ek hlt => by
      rcases hek ek hlt with h0 | hno | ⟨md, sCol, hc, hcol⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl (fun d hd hm => hSt _ _ _ _ _ _ _ _ (hno d hd hm)))
      · exact Or.inr (Or.inr ⟨md, sCol, hc, fun d hd hm => hSt _ _ _ _ _ _ _ _ (hcol d hd hm)⟩)⟩⟩

theorem SafeBwFast_le {f1 f2 : Nat} (hle : f1 ≤ f2) {st y hist : Nat}
    (h : SafeBwFast f1 st y hist) : SafeBwFast f2 st y hist := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (SafeBwPair_mono _).1 _ _ _ ih

theorem SafeBwSlow_le {f1 f2 : Nat} (hle : f1 ≤ f2) {sst y curY0 curHist hist : Nat}
    (h : SafeBwSlow f1 sst y curY0 curHist hist) : SafeBwSlow f2 sst y curY0 curHist hist := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (SafeBwPair_mono _).2 _ _ _ _ _ ih

theorem SafeBwIdx_le {f1 f2 : Nat} (hle : f1 ≤ f2) {i : Nat} (h : SafeBwIdx f1 i) : SafeBwIdx f2 i := by
  unfold SafeBwIdx at h ⊢
  cases hh : hits22[i]? with
  | none => rw [hh] at h; exact h
  | some hr => rw [hh] at h; exact SafeBwSlow_le hle h

theorem bNil : ∀ b ∈ ([] : List BwItem), SafeBwIdx 176 b.hitIdx := fun _ h => nomatch h
theorem bCons {b : BwItem} {tl : List BwItem}
    (h : SafeBwIdx 176 b.hitIdx) (htl : ∀ x ∈ tl, SafeBwIdx 176 x.hitIdx) :
    ∀ x ∈ b :: tl, SafeBwIdx 176 x.hitIdx := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact htl x hx

end Superperm.SmallN.N8Line1Core
