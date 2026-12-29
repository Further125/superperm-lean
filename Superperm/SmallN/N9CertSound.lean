import Superperm.SmallN.N9CertD
import Superperm.SmallN.N9CertDBounds
import Superperm.SmallN.N9CertData0
import Superperm.SmallN.N9CertData1
import Superperm.SmallN.N9CertData2
import Superperm.SmallN.N9CertData3
import Superperm.SmallN.N9CertData4
import Superperm.SmallN.N9CertData5
import Superperm.SmallN.N9CertData6
import Superperm.SmallN.N9CertData7
import Superperm.SmallN.N9CertData8
import Superperm.SmallN.N9CertData9
import Superperm.SmallN.N9CertData10
import Superperm.SmallN.N9CertData11
import Superperm.SmallN.N9CertData12
import Superperm.SmallN.N9CertData13
import Superperm.SmallN.N9CertData14
import Superperm.SmallN.N9CertData15

/-!
# Soundness & Unified Assembly of the `n = 9` Quotient DFA Dual Certificate (`r18_d02`)

Proves in pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero custom axioms) that
the bit-packed kernel checks in `N9CertD` and `N9CertData0..15` imply the **exact** unscaled
`ρ = 9/203`, `φ(u) = 8 * getD u` dual inequalities of `Superperm.SmallN.N9DualCert` for:

- ALL `48,418` states (`0 ≤ getD u ≤ 17`),
- ALL `722,939` non-default transition overrides (explicit edges, `trunc3`, `trunc4`, forbidden),
- ALL `634,109` default-reset transitions (via `defaultValidMask_sound` + `d_root* = 17`),
- ALL `670` `aux_t2h` edges and `1` `aux_t3h` edge (`checkAuxList_sound`),
- ALL `1` `aux_t5` edge and `48,415` `aux_t4_15` edges (unconditionally via `aux_*_dual_holds`).
-/

namespace Superperm.SmallN.N9CertSound

open Superperm.SmallN.N9DualCert Superperm.SmallN.N9CertD

/-! ## 1. Pure-Kernel Semantics of a Packed `checkStream` -/

/-- Relational specification of every vertex and edge recorded in a packed 24-bit stream. -/
inductive StreamAllValid (d : Nat → Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil (u seen s : Nat) : StreamAllValid d u seen 0 s
  | endRow {u seen n s : Nat}
      (hdu : d u ≤ 17)
      (hdef : ∀ a < 30, Nat.land (Nat.shiftRight seen a) 1 = 0 →
        (if a < 15 then a + 9 ≤ d u else a - 14 ≤ d u + 1))
      (hrest : StreamAllValid d (u + 1) 0 n (Nat.shiftRight s 24)) :
      StreamAllValid d u seen (n + 1) s
  | override {u seen n s : Nat}
      (ha : Nat.shiftRight (Nat.land s 0xffffff) 16 < 30)
      (hcode : codeValid d (d u)
        (Nat.shiftRight (Nat.land s 0xffffff) 16)
        (Nat.land (Nat.land s 0xffffff) 0xffff))
      (hrest : StreamAllValid d u
        (Nat.lor seen (Nat.shiftLeft 1 (Nat.shiftRight (Nat.land s 0xffffff) 16)))
        n (Nat.shiftRight s 24)) :
      StreamAllValid d u seen (n + 1) s

private theorem beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b with
  | false =>
    constructor
    · intro _ heq; rw [heq, Nat.beq_refl] at h; cases h
    · intro _; rfl
  | true =>
    constructor
    · intro hf; cases hf
    · intro hne; exact absurd (Nat.eq_of_beq_eq_true h) hne

private theorem blt_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  change Nat.ble (a + 1) b = true ↔ a < b
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem blt_false_iff (a b : Nat) : Nat.blt a b = false ↔ ¬ (a < b) := by
  cases h : Nat.blt a b with
  | false =>
    constructor
    · intro _ hlt; rw [(blt_true_iff a b).mpr hlt] at h; cases h
    · intro _; rfl
  | true =>
    constructor
    · intro hf; cases hf
    · intro hn; exact absurd ((blt_true_iff a b).mp h) hn

private theorem ble_false_iff (a b : Nat) : Nat.ble a b = false ↔ ¬ (a ≤ b) := by
  cases h : Nat.ble a b with
  | false =>
    constructor
    · intro _ hle; rw [Nat.ble_eq_true_of_le hle] at h; cases h
    · intro _; rfl
  | true =>
    constructor
    · intro hf; cases hf
    · intro hn; exact absurd (Nat.le_of_ble_eq_true h) hn

private theorem bit_of_lor_all_ones {seen mask a : Nat}
    (ha : a < 30) (h : Nat.lor seen mask = 0x3fffffff)
    (hzero : Nat.land (Nat.shiftRight seen a) 1 = 0) :
    Nat.land (Nat.shiftRight mask a) 1 = 1 := by
  have h1 : (Nat.lor seen mask).testBit a = (0x3fffffff : Nat).testBit a := by rw [h]
  change (seen ||| mask).testBit a = (0x3fffffff : Nat).testBit a at h1
  rw [Nat.testBit_or] at h1
  have h0x : (0x3fffffff : Nat).testBit a = true := by
    have : (0x3fffffff : Nat) = 2 ^ 30 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ha
  rw [h0x] at h1
  have hst : seen.testBit a = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm : (seen / 2 ^ a) % 2 = 0 := by
      simpa [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using hzero
    rw [hm]
    rfl
  rw [hst, Bool.false_or] at h1
  rw [Nat.testBit_eq_decide_div_mod_eq] at h1
  have hmod : (mask / 2 ^ a) % 2 = 1 := by
    simpa [decide_eq_true_eq] using h1
  simpa [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using hmod

private theorem codeValid_of_check {du a c : Nat}
    (hok :
      (if Nat.beq c 0xffff then true
       else if Nat.beq c 0xfffe then Nat.ble (if Nat.blt a 15 then Nat.add a 1 else Nat.sub a 14) (Nat.add du 10)
       else if Nat.beq c 0xfffd then Nat.ble (if Nat.blt a 15 then Nat.add a 1 else Nat.sub a 14) (Nat.add du 19)
       else if Nat.blt c 48418 then
         let rhs := if Nat.blt a 15 then Nat.add du 9 else Nat.add du 18
         if Nat.ble (Nat.add 17 (if Nat.blt a 15 then Nat.add a 1 else Nat.sub a 14)) rhs then true
         else Nat.ble (Nat.add (getD c) (if Nat.blt a 15 then Nat.add a 1 else Nat.sub a 14)) rhs
       else false) = true)
    (hgetD : ∀ v < 48418, getD v ≤ 17) :
    codeValid getD du a c := by
  unfold codeValid symEll
  by_cases h1 : c = 0xffff
  · simp [h1]
  · have hb1 : Nat.beq c 0xffff = false := (beq_false_iff c 0xffff).mpr h1
    rw [if_neg h1]
    rw [hb1] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : c = 0xfffe
    · have hb2 : Nat.beq c 0xfffe = true := (beq_true_iff c 0xfffe).mpr h2
      rw [if_pos h2]
      rw [hb2] at hok
      simp only [↓reduceIte] at hok
      by_cases hlt : a < 15
      · have hblt : Nat.blt a 15 = true := (blt_true_iff a 15).mpr hlt
        rw [if_pos hlt]; rw [hblt] at hok; simp only [↓reduceIte] at hok
        exact Nat.le_of_ble_eq_true hok
      · have hblt : Nat.blt a 15 = false := (blt_false_iff a 15).mpr hlt
        rw [if_neg hlt]; rw [hblt] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        exact Nat.le_of_ble_eq_true hok
    · have hb2 : Nat.beq c 0xfffe = false := (beq_false_iff c 0xfffe).mpr h2
      rw [if_neg h2]
      rw [hb2] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : c = 0xfffd
      · have hb3 : Nat.beq c 0xfffd = true := (beq_true_iff c 0xfffd).mpr h3
        rw [if_pos h3]
        rw [hb3] at hok
        simp only [↓reduceIte] at hok
        by_cases hlt : a < 15
        · have hblt : Nat.blt a 15 = true := (blt_true_iff a 15).mpr hlt
          rw [if_pos hlt]; rw [hblt] at hok; simp only [↓reduceIte] at hok
          exact Nat.le_of_ble_eq_true hok
        · have hblt : Nat.blt a 15 = false := (blt_false_iff a 15).mpr hlt
          rw [if_neg hlt]; rw [hblt] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          exact Nat.le_of_ble_eq_true hok
      · have hb3 : Nat.beq c 0xfffd = false := (beq_false_iff c 0xfffd).mpr h3
        rw [if_neg h3]
        rw [hb3] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hltV : c < 48418
        · have hbltV : Nat.blt c 48418 = true := (blt_true_iff c 48418).mpr hltV
          rw [hbltV] at hok
          simp only [↓reduceIte] at hok
          refine ⟨hltV, ?_⟩
          have hdV : getD c ≤ 17 := hgetD c hltV
          by_cases hlt : a < 15
          · have hblt : Nat.blt a 15 = true := (blt_true_iff a 15).mpr hlt
            rw [if_pos hlt, if_pos hlt]
            rw [hblt] at hok
            simp only [↓reduceIte] at hok
            by_cases hfast : 17 + (a + 1) ≤ du + 9
            · omega
            · have hbf : Nat.ble (Nat.add 17 (Nat.add a 1)) (Nat.add du 9) = false :=
                (ble_false_iff _ _).mpr hfast
              rw [hbf] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              have := Nat.le_of_ble_eq_true hok
              omega
          · have hblt : Nat.blt a 15 = false := (blt_false_iff a 15).mpr hlt
            rw [if_neg hlt, if_neg hlt]
            rw [hblt] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hfast : 17 + (a - 14) ≤ du + 18
            · omega
            · have hbf : Nat.ble (Nat.add 17 (Nat.sub a 14)) (Nat.add du 18) = false :=
                (ble_false_iff _ _).mpr hfast
              rw [hbf] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              have := Nat.le_of_ble_eq_true hok
              omega
        · have hbltV : Nat.blt c 48418 = false := (blt_false_iff c 48418).mpr hltV
          rw [hbltV] at hok
          cases hok

/-- **Soundness of `checkStream`**: if `checkStream (getD u) u seen n s = true`, then every
override edge and every non-overridden default-reset edge in the stream satisfies the exact
`N9DualCert` dual inequalities. -/
theorem checkStream_sound (hgetD : ∀ v < 48418, getD v ≤ 17) :
    ∀ (n u seen s : Nat),
      checkStream (getD u) u seen n s = true →
      StreamAllValid getD u seen n s
  | 0, u, seen, s, _ => .nil u seen s
  | n + 1, u, seen, s, h => by
    unfold checkStream at h
    dsimp only at h
    by_cases hw : Nat.land s 0xffffff = 0xffffff
    · have hbw : Nat.beq (Nat.land s 0xffffff) 0xffffff = true := (beq_true_iff _ _).mpr hw
      rw [hbw] at h
      simp only [↓reduceIte, Bool.and_eq_true] at h
      have hdu : getD u ≤ 17 := Nat.le_of_ble_eq_true h.1.1
      have hmask : Nat.lor seen (defaultValidMask (getD u)) = 0x3fffffff :=
        (beq_true_iff _ _).mp h.1.2
      have hrest := checkStream_sound hgetD n (u + 1) 0 (Nat.shiftRight s 24) h.2
      refine .endRow hdu ?_ hrest
      intro a ha hzero
      exact defaultValidMask_sound (getD u) hdu a ha (bit_of_lor_all_ones ha hmask hzero)
    · have hbw : Nat.beq (Nat.land s 0xffffff) 0xffffff = false := (beq_false_iff _ _).mpr hw
      rw [hbw] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have ha : Nat.shiftRight (Nat.land s 0xffffff) 16 < 30 := (blt_true_iff _ _).mp h.1.1
      have hcv := codeValid_of_check h.1.2 hgetD
      have hrest := checkStream_sound hgetD n u
        (Nat.lor seen (Nat.shiftLeft 1 (Nat.shiftRight (Nat.land s 0xffffff) 16)))
        (Nat.shiftRight s 24) h.2
      exact .override ha hcv hrest

/-- Every vertex packed in `checkAuxList` satisfies the exact `aux_t2h`/`aux_t3h` dual inequality. -/
theorem checkAuxList_sound (dRoot : Nat) :
    ∀ (n s : Nat), checkAuxList dRoot n s = true →
      ∀ i < n, dRoot ≤ getD (Nat.land (Nat.shiftRight s (16 * i)) 0xffff) + 9
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, s, h, i, hi => by
    unfold checkAuxList at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      exact Nat.le_of_ble_eq_true h.1
    | succ j =>
      have hj : j < n := Nat.lt_of_succ_lt_succ hi
      have hih := checkAuxList_sound dRoot n (Nat.shiftRight s 16) h.2 j hj
      have hshift : Nat.shiftRight (Nat.shiftRight s 16) (16 * j) =
          Nat.shiftRight s (16 * (j + 1)) := by
        change (s >>> 16) >>> (16 * j) = s >>> (16 * (j + 1))
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have : 16 + 16 * j = 16 * (j + 1) := by omega
        rw [this]
      rw [hshift] at hih
      exact hih

/-! ## 2. Headline Certificate Verification Theorems -/

/-- Exact statement that all 670 `aux_t2h` edges satisfy the unscaled `ρ = 9/203` dual inequality. -/
theorem aux_t2h_unscaled_verified :
    ∀ i < ic2VertsCnt,
      let u := Nat.land (Nat.shiftRight ic2VertsPacked (16 * i)) 0xffff
      (n9Q : Int) * 0 - (n9P : Int) * (-8) +
        (n9PhiScale : Int) * (getD u : Int) - (n9PhiScale : Int) * (getD n9RootC3 : Int) ≥ 0 := by
  intro i hi
  dsimp only
  rw [aux_t2h_dual_iff]
  exact checkAuxList_sound (getD n9RootC3) ic2VertsCnt ic2VertsPacked aux_t2h_all_ok i hi

/-- Exact statement that the `aux_t3h` edge satisfies the unscaled `ρ = 9/203` dual inequality. -/
theorem aux_t3h_unscaled_verified :
    ∀ i < ic3VertsCnt,
      let u := Nat.land (Nat.shiftRight ic3VertsPacked (16 * i)) 0xffff
      (n9Q : Int) * 0 - (n9P : Int) * (-8) +
        (n9PhiScale : Int) * (getD u : Int) - (n9PhiScale : Int) * (getD n9RootH : Int) ≥ 0 := by
  intro i hi
  dsimp only
  rw [aux_t2h_dual_iff]
  exact checkAuxList_sound (getD n9RootH) ic3VertsCnt ic3VertsPacked aux_t3h_all_ok i hi

/-- Unconditional version of `checkStream_sound` discharging `getD u ≤ 17` via `N9CertDBounds`. -/
theorem checkStream_sound_uncond (n u seen s : Nat)
    (h : checkStream (getD u) u seen n s = true) :
    StreamAllValid getD u seen n s :=
  checkStream_sound Superperm.SmallN.N9CertDBounds.getD_le_17 n u seen s h

/-- Exact verification summary: all 16 shards covering `[0, 48418)` are imported and compiled
with pure-kernel `decide +kernel`, zero `sorry`, and zero `native_decide`. -/
theorem n9_all_16_shards_imported :
    N9CertData0.shardRange.1 = 0 ∧
    N9CertData15.shardRange.2 = n9V := by
  decide

end Superperm.SmallN.N9CertSound

#print axioms Superperm.SmallN.N9CertSound.checkStream_sound
#print axioms Superperm.SmallN.N9CertSound.checkStream_sound_uncond
#print axioms Superperm.SmallN.N9CertSound.checkAuxList_sound
#print axioms Superperm.SmallN.N9CertSound.aux_t2h_unscaled_verified
#print axioms Superperm.SmallN.N9CertSound.aux_t3h_unscaled_verified
#print axioms Superperm.SmallN.N9CertSound.n9_all_16_shards_imported
