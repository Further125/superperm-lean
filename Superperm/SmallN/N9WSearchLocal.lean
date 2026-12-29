import LowerBounds.SSearch

/-!
# Local `n = 9` Dead-Branch Lemmas for the `{M_3, M_4, M_5}` Macro Reduction

Pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero Mathlib, imports only `LowerBounds.SSearch`).

Proves by `decide +kernel` on the normalized exit word `0x912345678` (and root `d = 1, 2`):
1. `runSearch_9_false`: `S.runSearch 9 = false` (19 nodes).
2. `root_d1_false`: the root `d = 1` branch (`s = -35, f = 1`) dies in 4 nodes.
3. `root_d2_only_s5_d0`: from root `d = 2`, only `(seam = 5, d = 0)` can continue.
4. For ANY chain whose last pieces (relabelled to start from `0x912345678`) are `2, 0^k` (`0 ≤ k ≤ 5`),
   ALL `(seam, d)` transitions except those in `{M_3, M_4, M_5}` die within `≤ 13` steps with NO
   older history required (and for `k = 5, s ∈ {52, 54}`, only `(s5, d=2)` and `(s5, d=3)` survive).
-/

namespace Superperm.SmallN.N9WSearchLocal

open SuperpermLowerBounds
open SuperpermLowerBounds.S

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

/-- `9`-symbol constants matching `S.WStatement 9 1 55 9`. -/
abbrev k9 : Nat := 9
abbrev A9 : Nat := 53
abbrev q29 : Nat := 18
abbrev C19 : Nat := 90
abbrev C29 : Nat := 108
abbrev bn9 : Nat := 55

/-- Normalized exit word `9 1 2 3 4 5 6 7 8` before a `d = 2` piece via seam `5`. -/
def yRef9 : Nat := 0x912345678

/-- The `si`-th seam word (`si ∈ {0..5}`) after exit `y`. -/
noncomputable def seamWord9 (y si : Nat) : Nat :=
  let base := Nat.mul (Nat.mod y (pw 6)) 4096
  let a := Nat.div y (pw 8)
  let b := Nat.mod (Nat.div y (pw 7)) 16
  let c := Nat.mod (Nat.div y (pw 6)) 16
  sel(Nat.beq si 0, Nat.add base (Nat.add (Nat.add (Nat.mul a 256) (Nat.mul b 16)) c),
  sel(Nat.beq si 1, Nat.add base (Nat.add (Nat.add (Nat.mul a 256) (Nat.mul c 16)) b),
  sel(Nat.beq si 2, Nat.add base (Nat.add (Nat.add (Nat.mul b 256) (Nat.mul a 16)) c),
  sel(Nat.beq si 3, Nat.add base (Nat.add (Nat.add (Nat.mul b 256) (Nat.mul c 16)) a),
  sel(Nat.beq si 4, Nat.add base (Nat.add (Nat.add (Nat.mul c 256) (Nat.mul a 16)) b),
                    Nat.add base (Nat.add (Nat.add (Nat.mul c 256) (Nat.mul b 16)) a))))))

/-- Add `n` blocks starting at entry `D` into a small list `T`, returning `(exit, T')`. -/
noncomputable def addBlocks (n : Nat) : Nat → List Nat → Nat × List Nat :=
  @Nat.rec (fun _ => Nat → List Nat → Nat × List Nat)
    (fun D T => (D, T))
    (fun m ih D T =>
      let E := exc 9 D
      let T' := canon 9 D :: T
      sel(Nat.beq m 0, (E, T'), ih (doorc 9 E) T'))
    n

/-- Append a piece of seam `si` and deficit `d` (i.e. `8 - d` blocks) to `(y, T)`. -/
noncomputable def addPiece (si d : Nat) (st : Nat × List Nat) : Nat × List Nat :=
  addBlocks (Nat.sub 8 d) (seamWord9 st.1 si) st.2

/-- Fast list membership for small local sets (`≤ 120` blocks). -/
noncomputable def lmem (c : Nat) : List Nat → Bool :=
  @List.rec Nat (fun _ => Bool) false (fun x _ ih => sel(Nat.beq c x, true, ih))

/-- Local `goK` using integer slack `s` shifted by `108` (`sv = s + 108 ∈ [1..250]`):
`sv ≤ 0` dropped, `f = 2 ∧ sv ≥ 74` violates (`s ≥ -34`), `f = 0 ∧ sv ≤ 108` forbids partial. -/
noncomputable def lwalk (sv f : Nat) (n : Nat) (D : Nat) (T : List Nat) (acc : List (Nat × List Nat × Nat × Nat)) :
    List (Nat × List Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → List Nat → List (Nat × List Nat × Nat × Nat) → List (Nat × List Nat × Nat × Nat))
    (fun _ _ a => a)
    (fun m ih D T a =>
      let cn := canon 9 D
      sel(lmem cn T, a,
        let E := exc 9 D
        let T' := cn :: T
        let a' := sel(Nat.beq m 0,
          sel(Nat.beq f 1, a, (E, T', Nat.add sv q29, 0) :: a),
          let cost := Nat.mul A9 m
          sel(Nat.ble (Nat.add sv q29) cost, a,
            let sv' := Nat.sub (Nat.add sv q29) cost
            sel(Nat.beq f 0,
              sel(Nat.ble sv 108, a,
                (E, T', sv', sel(Nat.ble 2 m, 2, 1)) :: a),
              (E, T', sv', sel(Nat.ble 2 m, 2, f)) :: a)))
        ih (doorc 9 E) T' a'))
    n D T acc

noncomputable def lany (f : (Nat × List Nat × Nat × Nat) → Bool) :
    List (Nat × List Nat × Nat × Nat) → Bool :=
  @List.rec (Nat × List Nat × Nat × Nat) (fun _ => Bool) false (fun x _ ih => sel(f x, true, ih))

/-- Returns `true` iff a local violating window (or fuel exhaustion) is found. -/
noncomputable def lgo (fuel : Nat) : Nat → List Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → List Nat → Nat → Nat → Bool)
    (fun _ _ _ _ => true)
    (fun _ ih y T sv f =>
      sel(Nat.beq f 2, sel(Nat.ble 74 sv, true, false), false) ||
      let checkSeam (si : Nat) : Bool :=
        lany (fun c => ih c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y si) T [])
      checkSeam 0 || checkSeam 1 || checkSeam 2 || checkSeam 3 || checkSeam 4 || checkSeam 5)
    fuel

/-- Check that from `(y, T, sv, f)`, ALL `(si, d)` except those allowed by `allowSi` and `allowMask`
(`bit d = 1` means allowed) return `lgo fuel = false`. -/
noncomputable def lcheckExcept (fuel y : Nat) (T : List Nat) (sv f allowSi allowMask : Nat) : Bool :=
  let checkPair (si : Nat) : Bool :=
    let recSkip : Nat → List Nat → Bool :=
      @Nat.rec (fun _ => Nat → List Nat → Bool)
        (fun _ _ => false)
        (fun m ih D T' =>
          let cn := canon 9 D
          sel(lmem cn T', false,
            let E := exc 9 D
            let T'' := cn :: T'
            let skip := sel(Nat.beq si allowSi, Nat.beq (Nat.land (Nat.shiftRight allowMask m) 1) 1, false)
            let bad := sel(skip, false,
              sel(Nat.beq m 0,
                sel(Nat.beq f 1, false, ih_call E T'' (Nat.add sv q29) 0),
                let cost := Nat.mul A9 m
                sel(Nat.ble (Nat.add sv q29) cost, false,
                  let sv' := Nat.sub (Nat.add sv q29) cost
                  sel(Nat.beq f 0,
                    sel(Nat.ble sv 108, false, ih_call E T'' sv' (sel(Nat.ble 2 m, 2, 1))),
                    ih_call E T'' sv' (sel(Nat.ble 2 m, 2, f))))))
            bad || ih (doorc 9 E) T''))
        8
    recSkip (seamWord9 y si) T
  !(checkPair 0 || checkPair 1 || checkPair 2 || checkPair 3 || checkPair 4 || checkPair 5)
where
  ih_call := lgo fuel

/-- Check `lcheckExcept` for every even `sv` in `[lo, hi]` (step 2). -/
noncomputable def lcheckRange (count fuel y : Nat) (T : List Nat) (svLo f allowSi allowMask : Nat) : Bool :=
  @Nat.rec (fun _ => Nat → Bool)
    (fun _ => true)
    (fun _ ih sv => lcheckExcept fuel y T sv f allowSi allowMask && ih (Nat.add sv 2))
    count svLo

/-! ### Verified Local Lemmas (`decide +kernel`, `0 sorry`) -/

/-- `S.runSearch 9 = false`: no block is followed by `7` full pieces (19 nodes). -/
theorem runSearch_9_false : S.runSearch 9 = false := by
  decide +kernel

/-- Root `d = 1` branch (`123456789` … `789123456`, `f = 1`, `s = -35`) dies immediately (4 nodes). -/
noncomputable def rootD1St : Nat × List Nat := addBlocks 7 (idc 9) []

theorem root_d1_false : lgo 4 rootD1St.1 rootD1St.2 73 1 = false := by
  decide +kernel

/-- Root `d = 2` branch (`123456789` … `678123459`, `f = 2`, `s = -88`): only `(s5, d=0)` survives. -/
noncomputable def rootD2St : Nat × List Nat := addBlocks 6 (idc 9) []

theorem root_d2_only_s5_d0 : lcheckExcept 8 rootD2St.1 rootD2St.2 20 2 5 1 = true := by
  decide +kernel

/-- Minimal local histories starting from `yRef9 = 0x912345678`: `[2, 0^k]` for `0 ≤ k ≤ 5`. -/
noncomputable def st2 : Nat × List Nat := addPiece 5 2 (yRef9, [])
noncomputable def st2_0 : Nat × List Nat := addPiece 5 0 st2
noncomputable def st2_00 : Nat × List Nat := addPiece 5 0 st2_0
noncomputable def st2_000 : Nat × List Nat := addPiece 5 0 st2_00
noncomputable def st2_0000 : Nat × List Nat := addPiece 5 0 st2_000
noncomputable def st2_00000 : Nat × List Nat := addPiece 5 0 st2_0000

/-- After `2` (`f = 2, s ∈ [-88, -36]`, `sv ∈ [20, 72]`): only `(s5, d=0)` survives. -/
theorem local_2_ok : lcheckRange 27 8 st2.1 st2.2 20 2 5 1 = true := by
  decide +kernel

/-- After `2, 0` (`f = 0, s ∈ [-70, -18]`, `sv ∈ [38, 90]`): only `(s5, d=0)` survives. -/
theorem local_2_0_ok : lcheckRange 27 8 st2_0.1 st2_0.2 38 0 5 1 = true := by
  decide +kernel

/-- After `2, 0^2` (`f = 0, s ∈ [-52, 0]`, `sv ∈ [56, 108]`): only `(s5, d=0)` survives. -/
theorem local_2_00_ok : lcheckRange 27 8 st2_00.1 st2_00.2 56 0 5 1 = true := by
  decide +kernel

/-- After `2, 0^3` (`f = 0, s ∈ [-34, 18]`, `sv ∈ [74, 126]`): only `(s5, d=0)` and `(s5, d=2)` survive. -/
theorem local_2_000_ok : lcheckRange 27 8 st2_000.1 st2_000.2 74 0 5 5 = true := by
  decide +kernel

/-- After `2, 0^4` (`f = 0, s ∈ [-16, 36]`, `sv ∈ [92, 144]`): only `(s5, d=0)` and `(s5, d=2)` survive. -/
theorem local_2_0000_ok : lcheckRange 27 12 st2_0000.1 st2_0000.2 92 0 5 5 = true := by
  decide +kernel

/-- After `2, 0^5` (`f = 0, s ∈ [2, 50]`, `sv ∈ [110, 158]`): only `(s5, d=2)` survives. -/
theorem local_2_00000_ok : lcheckRange 25 12 st2_00000.1 st2_00000.2 110 0 5 4 = true := by
  decide +kernel

/-- After `2, 0^5` (`f = 0, s ∈ [52, 54]`, `sv ∈ [160, 162]`): only `(s5, d=2)` and `(s5, d=3)` survive. -/
theorem local_2_00000_hi_ok : lcheckRange 2 12 st2_00000.1 st2_00000.2 160 0 5 12 = true := by
  decide +kernel

/-- Append a full macro-step `M_r` (`0^r, 2`, all via seam `5`) to `(y, T)`. -/
noncomputable def addMacro (rz : Nat) (st : Nat × List Nat) : Nat × List Nat :=
  let s1 := @Nat.rec (fun _ => Nat × List Nat) st (fun _ ih => addPiece 5 0 ih) rz
  addPiece 5 2 s1

/-- Append `k` copies of `M_5` to `(y, T)`. -/
noncomputable def addM5Pow (k : Nat) (st : Nat × List Nat) : Nat × List Nat :=
  @Nat.rec (fun _ => Nat × List Nat) st (fun _ ih => addMacro 5 ih) k

/-- Append `0^5` followed by `(s5, d=3)` to `(y, T)`. -/
noncomputable def add05D3 (st : Nat × List Nat) : Nat × List Nat :=
  let s1 := @Nat.rec (fun _ => Nat × List Nat) st (fun _ ih => addPiece 5 0 ih) 5
  addPiece 5 3 s1

noncomputable def stM3_13_d3 : Nat × List Nat := add05D3 (addM5Pow 13 (addMacro 3 (yRef9, [])))
noncomputable def stM4_13_d3 : Nat × List Nat := add05D3 (addM5Pow 13 (addMacro 4 (yRef9, [])))
noncomputable def stM5_13_d3 : Nat × List Nat := add05D3 (addM5Pow 13 (addMacro 5 (yRef9, [])))

/-- At `t = 25` (`s = 52`), `M_r` followed by `M_5^{13}` kills `0^5, (s5, d=3)` (`s' = -89`, `sv = 19`) locally. -/
theorem local_m3_13_d3_ok : lgo 10 stM3_13_d3.1 stM3_13_d3.2 19 2 = false := by
  decide +kernel

theorem local_m4_13_d3_ok : lgo 10 stM4_13_d3.1 stM4_13_d3.2 19 2 = false := by
  decide +kernel

theorem local_m5_13_d3_ok : lgo 10 stM5_13_d3.1 stM5_13_d3.2 19 2 = false := by
  decide +kernel

end Superperm.SmallN.N9WSearchLocal
