import Superperm.SmallN.N8Line1Sound
import Superperm.SmallN.N8OverlapBsVer
import Superperm.SmallN.N8OverlapF53
import Superperm.SmallN.N8OverlapF54F51
import Superperm.SmallN.N8OverlapF48
import Superperm.SmallN.N8TriplesBw
import Superperm.SmallN.N8OverlapBridgeChecks

/-!
# `n = 8` Pure-Kernel Overlap & `B = 15` 36-Triple Refutation Bridge (`N8OverlapBridge`)

Connects `N8Line1Sound.n8_wchain_fwd48_hit`, `N8OverlapBsVer.bs48At_eq_hitBsOf`,
`N8OverlapF54F51.f54_f51_all_ok`, `N8OverlapF53.f53_sym_all_ok`,
`N8OverlapF48.f48_sym_all_ok`, and `N8TriplesBw.all_triples36_bw15_dead` to prove
the three chain-level refutation theorems that close `p = 1` and `p = 0` for `S(8) ≥ 46,134`:
1. `no_disjoint_F54_F51`: no two 1-cycle-disjoint sandwiched `IsWChain 8` blocks can have
   `phi M₁ ≥ 54` and `phi M₂ ≥ 51`.
2. `no_disjoint_F53_rev`: no sandwiched `IsWChain 8` block with `M.sum ≥ 221` can have `phi M ≥ 53`.
3. `no_sandwiched_336_48`: no sandwiched `IsWChain 8` block can have `M.sum = 336` and `phi M = 48`.
Pure core Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms only).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Superperm.SmallN.N8OverlapBridge

open SuperpermLowerBounds
open SuperpermLowerBounds.S
open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Match
open Superperm.SmallN.N8Line1Dict
open Superperm.SmallN.N8Line1Core
open Superperm.SmallN.N8Line1Enc
open Superperm.SmallN.N8Line1Sound
open Superperm.SmallN.N8Hit48Data0
open Superperm.SmallN.N8Hit48Data1
open Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapBs1
open Superperm.SmallN.N8OverlapCore
open Superperm.SmallN.N8OverlapBsVer
open Superperm.SmallN.N8OverlapF53
open Superperm.SmallN.N8OverlapF54F51
open Superperm.SmallN.N8OverlapF48
open Superperm.SmallN.N8TriplesBwCore
open Superperm.SmallN.N8TriplesBw
open Superperm.SmallN.N8OverlapBridgeChecks

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

private theorem wdef_append (L1 L2 : List (List (List ℕ))) :
    wdef 8 (L1 ++ L2) = wdef 8 L1 ++ wdef 8 L2 :=
  List.map_append

private theorem revChain_invol {L : List (List (List ℕ))}
    (h : ∀ P ∈ L, ∀ w ∈ P, PermW 8 w) : revChain (revChain L) = L := by
  unfold revChain
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left; intro P hP; dsimp only [Function.comp_def, id_eq]
  unfold revPiece
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id P]
  apply List.map_congr_left; intro w hw; dsimp only [Function.comp_def, id_eq]
  exact revBlk_invol (h P hP w hw).2.1

/-! ## 1. Bitset, `rank7`/`unrank7`, `canonId24`, `rev24`, and `S_8` Relabeling Bridge -/

theorem testBit1_eq_testBit (x c : Nat) : testBit1 x c = x.testBit c := by
  unfold testBit1
  change ((x >>> c) &&& 1 == 1) = x.testBit c
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  cases h : (x / 2 ^ c) % 2 with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k' => have := Nat.mod_lt (x / 2 ^ c) (by decide : 0 < 2); omega

theorem testBit1_lor_iff (a b c : Nat) :
    testBit1 (Nat.lor a b) c = true ↔ testBit1 a c = true ∨ testBit1 b c = true := by
  rw [testBit1_eq_testBit, testBit1_eq_testBit, testBit1_eq_testBit]
  change (a ||| b).testBit c = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem testBit1_setBit_iff (acc k c : Nat) :
    testBit1 (setBit acc k) c = true ↔ testBit1 acc c = true ∨ k = c := by
  rw [testBit1_eq_testBit, testBit1_eq_testBit]
  unfold setBit
  change (acc ||| (1 <<< k)).testBit c = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases he : k = c
      · exact he
      · have h1 : (1 : Nat).testBit (c - k) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h1] at h; cases h.2
  · rintro (h | rfl)
    · exact Or.inl h
    · right; simp

theorem testBit1_sub_of_land {a b : Nat} (h : Nat.land a b = a) {c : Nat}
    (ha : testBit1 a c = true) : testBit1 b c = true := by
  rw [testBit1_eq_testBit] at ha ⊢
  have htb := congrArg (fun n => n.testBit c) h
  change (a &&& b).testBit c = a.testBit c at htb
  rw [Nat.testBit_and, ha, Bool.true_and] at htb
  exact htb

private theorem lehmer_step_inj {N : Nat} (hN : N = 7 ∨ N = 8) {s d1 d2 : Nat}
    (hs : s < 2 ^ N) (hd1 : d1 < N) (hd2 : d2 < N)
    (hn1 : s.testBit d1 = false) (hn2 : s.testBit d2 = false)
    (heq : d1 - (List.range N).countP (fun i => (s &&& (2 ^ d1 - 1)).testBit i) =
           d2 - (List.range N).countP (fun i => (s &&& (2 ^ d2 - 1)).testBit i)) :
    d1 = d2 := by
  have hcnt : ∀ d < N,
      (List.range N).countP (fun i => (s &&& (2 ^ d - 1)).testBit i) =
      (List.range d).countP (fun i => s.testBit i) := by
    intro d hd
    have hsp : List.range N = List.range d ++ (List.range (N - d)).map (fun j => d + j) := by
      have : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
        intro a b; induction b with
        | zero => simp
        | succ b' ih =>
          rw [show a + (b' + 1) = (a + b') + 1 by omega, List.range_succ, ih, List.range_succ,
              List.map_append, List.map_singleton, List.append_assoc]
      have h1 := this d (N - d); rwa [show d + (N - d) = N by omega] at h1
    rw [hsp, List.countP_append]
    have hleft : (List.range d).countP (fun i => (s &&& (2 ^ d - 1)).testBit i) =
        (List.range d).countP (fun i => s.testBit i) := by
      apply List.countP_congr; intro i hi
      have hid := List.mem_range.mp hi
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hid, Bool.and_true]
    have hright : ((List.range (N - d)).map (fun j => d + j)).countP
        (fun i => (s &&& (2 ^ d - 1)).testBit i) = 0 := by
      rw [List.countP_eq_zero]; intro i hi
      rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]
      simp
    rw [hleft, hright, Nat.add_zero]
  rw [hcnt d1 hd1, hcnt d2 hd2] at heq
  have hmono : ∀ a b, a < b → b < N → s.testBit a = false →
      a - (List.range a).countP (fun i => s.testBit i) <
      b - (List.range b).countP (fun i => s.testBit i) := by
    intro a b hab hb hna
    have hle_a : (List.range a).countP (fun i => s.testBit i) ≤ a := by
      have := List.countP_le_length (p := fun i => s.testBit i) (l := List.range a)
      simpa using this
    have hsp : List.range b = List.range a ++ a :: (List.range (b - a - 1)).map (fun j => a + 1 + j) := by
      have : ∀ u v, List.range (u + v) = List.range u ++ (List.range v).map (fun j => u + j) := by
        intro u v; induction v with
        | zero => simp
        | succ v' ih =>
          rw [show u + (v' + 1) = (u + v') + 1 by omega, List.range_succ, ih, List.range_succ,
              List.map_append, List.map_singleton, List.append_assoc]
      have h1 := this a (b - a)
      rw [show a + (b - a) = b by omega, show b - a = (b - a - 1) + 1 by omega, range_succ_cons,
          List.map_cons, Nat.add_zero, List.map_map] at h1
      rw [h1]; congr 2; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; omega
    rw [hsp, List.countP_append, List.countP_cons, hna]
    have htail : ((List.range (b - a - 1)).map (fun j => a + 1 + j)).countP (fun i => s.testBit i) ≤ b - a - 1 := by
      have := List.countP_le_length (p := fun i => s.testBit i)
        (l := (List.range (b - a - 1)).map (fun j => a + 1 + j))
      simpa using this
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono d1 d2 hlt hd2 hn1; omega
  · have := hmono d2 d1 hgt hd1 hn2; omega

private theorem rank7_step_bound {s d : Nat} (hs : s < 128) (hd : d < 7)
    (hcnt : (List.range 7).countP (fun i => s.testBit i) = k) (hnd : s.testBit d = false) :
    d - pop7 (Nat.land s (Nat.sub (bitOf d) 1)) < 7 - k := by
  have hlt128 : Nat.land s (Nat.sub (bitOf d) 1) < 128 := by
    have : Nat.land s (Nat.sub (bitOf d) 1) ≤ s := Nat.and_le_left
    omega
  rw [pop7_eq_count _ hlt128]
  have hsub : Nat.sub (bitOf d) 1 = 2 ^ d - 1 := by unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]; rfl
  rw [hsub]
  -- Direct bound: count of unused digits `> d` is at most `(6 - d)`, while total unused is `7 - k`,
  -- and count of unused digits `≤ d` is `d + 1 - pop` ≥ 1 (since `d` itself is unused).
  have hsum : (List.range 7).countP (fun i => s.testBit i) =
      (List.range 7).countP (fun i => s.testBit i && decide (i < d)) +
      (List.range 7).countP (fun i => s.testBit i && decide (d ≤ i)) := by
    have : ∀ l : List Nat, l.countP (fun i => s.testBit i) =
        l.countP (fun i => s.testBit i && decide (i < d)) +
        l.countP (fun i => s.testBit i && decide (d ≤ i)) := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]; by_cases hx : x < d
        · have hge' : ¬ d ≤ x := by omega
          simp [hx, hge']; cases s.testBit x <;> simp <;> omega
        · have hge' : d ≤ x := by omega
          simp [hx, hge']; cases s.testBit x <;> simp <;> omega
    exact this (List.range 7)
  have hpart1 : (List.range 7).countP (fun i => (Nat.land s (2 ^ d - 1)).testBit i) =
      (List.range 7).countP (fun i => s.testBit i && decide (i < d)) := by
    apply List.countP_congr; intro i _
    change (s &&& (2 ^ d - 1)).testBit i = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  have hsp : List.range 7 = List.range d ++ d :: (List.range (6 - d)).map (fun j => d + 1 + j) := by
    have : ∀ u v, List.range (u + v) = List.range u ++ (List.range v).map (fun j => u + j) := by
      intro u v; induction v with
      | zero => simp
      | succ v' ih =>
        rw [show u + (v' + 1) = (u + v') + 1 by omega, List.range_succ, ih, List.range_succ,
            List.map_append, List.map_singleton, List.append_assoc]
    have h1 := this d (7 - d)
    rw [show d + (7 - d) = 7 by omega] at h1
    conv_rhs at h1 => rw [show 7 - d = (6 - d) + 1 by omega, range_succ_cons,
        List.map_cons, Nat.add_zero, List.map_map]
    rw [h1]; congr 2; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; omega
  have hpart1_le : (List.range 7).countP (fun i => s.testBit i && decide (i < d)) ≤ d := by
    rw [hsp, List.countP_append, List.countP_cons]
    have h0r : ((List.range (6 - d)).map (fun j => d + 1 + j)).countP (fun i => s.testBit i && decide (i < d)) = 0 := by
      rw [List.countP_eq_zero]; intro i hi
      rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; simp [show ¬ d + 1 + j < d by omega]
    have hle_d : (List.range d).countP (fun i => s.testBit i && decide (i < d)) ≤ d := by
      have := List.countP_le_length (p := fun i => s.testBit i && decide (i < d)) (l := List.range d)
      simpa using this
    rw [h0r]; simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hpart2 : (List.range 7).countP (fun i => s.testBit i && decide (d ≤ i)) ≤ 6 - d := by
    rw [hsp, List.countP_append, List.countP_cons, hnd]
    have h0 : (List.range d).countP (fun i => s.testBit i && decide (d ≤ i)) = 0 := by
      rw [List.countP_eq_zero]; intro i hi
      have := List.mem_range.mp hi; simp [show ¬ d ≤ i by omega]
    have ht : ((List.range (6 - d)).map (fun j => d + 1 + j)).countP
        (fun i => s.testBit i && decide (d ≤ i)) ≤ 6 - d := by
      have := List.countP_le_length (p := fun i => s.testBit i && decide (d ≤ i))
        (l := (List.range (6 - d)).map (fun j => d + 1 + j))
      simpa using this
    rw [h0]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  rw [hpart1]; omega

private theorem rank8_step_bound {s d k : Nat} (hs : s < 256) (hd : d < 8)
    (hcnt : (List.range 8).countP (fun i => s.testBit i) = k) (hnd : s.testBit d = false) :
    d - pop8 (Nat.land s (Nat.sub (bitOf d) 1)) < 8 - k := by
  have hlt256 : Nat.land s (Nat.sub (bitOf d) 1) < 256 := by
    have : Nat.land s (Nat.sub (bitOf d) 1) ≤ s := Nat.and_le_left
    omega
  rw [pop8_eq_count _ hlt256]
  have hsub : Nat.sub (bitOf d) 1 = 2 ^ d - 1 := by unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]; rfl
  rw [hsub]
  have hsum : (List.range 8).countP (fun i => s.testBit i) =
      (List.range 8).countP (fun i => s.testBit i && decide (i < d)) +
      (List.range 8).countP (fun i => s.testBit i && decide (d ≤ i)) := by
    have : ∀ l : List Nat, l.countP (fun i => s.testBit i) =
        l.countP (fun i => s.testBit i && decide (i < d)) +
        l.countP (fun i => s.testBit i && decide (d ≤ i)) := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]; by_cases hx : x < d
        · have hge' : ¬ d ≤ x := by omega
          simp [hx, hge']; cases s.testBit x <;> simp <;> omega
        · have hge' : d ≤ x := by omega
          simp [hx, hge']; cases s.testBit x <;> simp <;> omega
    exact this (List.range 8)
  have hpart1 : (List.range 8).countP (fun i => (Nat.land s (2 ^ d - 1)).testBit i) =
      (List.range 8).countP (fun i => s.testBit i && decide (i < d)) := by
    apply List.countP_congr; intro i _
    change (s &&& (2 ^ d - 1)).testBit i = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  have hsp : List.range 8 = List.range d ++ d :: (List.range (7 - d)).map (fun j => d + 1 + j) := by
    have : ∀ u v, List.range (u + v) = List.range u ++ (List.range v).map (fun j => u + j) := by
      intro u v; induction v with
      | zero => simp
      | succ v' ih =>
        rw [show u + (v' + 1) = (u + v') + 1 by omega, List.range_succ, ih, List.range_succ,
            List.map_append, List.map_singleton, List.append_assoc]
    have h1 := this d (8 - d)
    rw [show d + (8 - d) = 8 by omega] at h1
    conv_rhs at h1 => rw [show 8 - d = (7 - d) + 1 by omega, range_succ_cons,
        List.map_cons, Nat.add_zero, List.map_map]
    rw [h1]; congr 2; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; omega
  have hpart1_le : (List.range 8).countP (fun i => s.testBit i && decide (i < d)) ≤ d := by
    rw [hsp, List.countP_append, List.countP_cons]
    have h0r : ((List.range (7 - d)).map (fun j => d + 1 + j)).countP (fun i => s.testBit i && decide (i < d)) = 0 := by
      rw [List.countP_eq_zero]; intro i hi
      rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; simp [show ¬ d + 1 + j < d by omega]
    have hle_d : (List.range d).countP (fun i => s.testBit i && decide (i < d)) ≤ d := by
      have := List.countP_le_length (p := fun i => s.testBit i && decide (i < d)) (l := List.range d)
      simpa using this
    rw [h0r]; simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hpart2 : (List.range 8).countP (fun i => s.testBit i && decide (d ≤ i)) ≤ 7 - d := by
    rw [hsp, List.countP_append, List.countP_cons, hnd]
    have h0 : (List.range d).countP (fun i => s.testBit i && decide (d ≤ i)) = 0 := by
      rw [List.countP_eq_zero]; intro i hi
      have := List.mem_range.mp hi; simp [show ¬ d ≤ i by omega]
    have ht : ((List.range (7 - d)).map (fun j => d + 1 + j)).countP
        (fun i => s.testBit i && decide (d ≤ i)) ≤ 7 - d := by
      have := List.countP_le_length (p := fun i => s.testBit i && decide (d ≤ i))
        (l := (List.range (7 - d)).map (fun j => d + 1 + j))
      simpa using this
    rw [h0]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  rw [hpart1]; omega

private theorem countP_lor_bitOf {N s d : Nat} (hd : d < N) (hnd : s.testBit d = false) :
    (List.range N).countP (fun i => (Nat.lor s (bitOf d)).testBit i) =
    (List.range N).countP (fun i => s.testBit i) + 1 := by
  have h1 : ∀ i, (Nat.lor s (bitOf d)).testBit i = (s.testBit i || decide (d = i)) := by
    intro i; unfold bitOf; change (s ||| (1 <<< d)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hle : d ≤ i
    · by_cases he : d = i
      · subst he; simp
      · have h1 : (1 : Nat).testBit (i - d) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hle, he, h1]
    · simp [hle, show d ≠ i by omega]
  have : ∀ l : List Nat, l.Nodup → d ∈ l →
      l.countP (fun i => s.testBit i || decide (d = i)) = l.countP (fun i => s.testBit i) + 1 := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hndL hm
      rcases List.nodup_cons.mp hndL with ⟨hxne, hndxs⟩
      rcases List.mem_cons.mp hm with rfl | hxs
      · have hrest : xs.countP (fun i => s.testBit i || decide (d = i)) =
            xs.countP (fun i => s.testBit i) := by
          apply List.countP_congr; intro i hi
          have : d ≠ i := fun h => hxne (h ▸ hi)
          simp [this]
        simp only [List.countP_cons, decide_true, Bool.or_true, hnd, Bool.false_eq_true, ↓reduceIte, hrest]
      · have hne : d ≠ x := fun h => hxne (h ▸ hxs)
        simp only [List.countP_cons, decide_eq_false hne, Bool.or_false, ih hndxs hxs]
        cases s.testBit x <;> simp <;> omega
  rw [List.countP_congr (fun i _ => by rw [h1 i])]
  exact this (List.range N) List.nodup_range (List.mem_range.mpr hd)

private theorem testBit_lor_bitOf {s d i : Nat} :
    (Nat.lor s (bitOf d)).testBit i = (s.testBit i || decide (d = i)) := by
  unfold bitOf; change (s ||| (1 <<< d)).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hle : d ≤ i
  · by_cases he : d = i
    · subst he; simp
    · have h1 : (1 : Nat).testBit (i - d) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hle, he, h1]
  · simp [hle, show d ≠ i by omega]

theorem unrank7_spec {c : Nat} (hc : c < 5040) :
    isPerm24 (unrank7 c) = true ∧ Nat.shiftRight (unrank7 c) 21 = 7 ∧ canonId24 (unrank7 c) = c := by
  have h := unrank7_all_ok hc
  unfold checkUnrank7 at h; dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2⟩

theorem rot7_eq_lor_rot7lo21 {w : List ℕ} (hw : PermW 8 w) :
    rot7 (enc8 w) = Nat.lor (Nat.shiftLeft 7 21) (rot7lo21 (enc8 w)) ∧
    rot7lo21 (enc8 w) = Nat.land (rot7 (enc8 w)) 0x1fffff := by
  rcases permW8_digits hw with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  have hmem7 : (8 : ℕ) ∈ [b0 + 1, b1 + 1, b2 + 1, b3 + 1, b4 + 1, b5 + 1, b6 + 1, b7 + 1] :=
    (hw.2.2 8).mpr (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem7
  set x := pack8 b0 b1 b2 b3 b4 b5 b6 b7
  have henc : enc8 [b0 + 1, b1 + 1, b2 + 1, b3 + 1, b4 + 1, b5 + 1, b6 + 1, b7 + 1] = x := by
    rw [enc8_eight]; simp only [Nat.add_sub_cancel]; rfl
  rw [henc]
  have hx_lt : x < 2 ^ 24 := by unfold x pack8; omega
  have hdig : ∀ k, Nat.land (Nat.shiftRight x k) 7 = x / 2 ^ k % 8 := fun k => by
    rw [shiftRight_eq_div0, show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]; rfl
  have ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := pack8_div_mod0 h0 h1 h2 h3 h4 h5 h6 h7
  have htop : Nat.shiftRight x 21 = b0 := by rw [shiftRight_eq_div0]; unfold x pack8; omega
  have h18 : Nat.land (Nat.shiftRight x 18) 7 = b1 := by rw [hdig]; exact hs1
  have h15 : Nat.land (Nat.shiftRight x 15) 7 = b2 := by rw [hdig]; exact hs2
  have h12 : Nat.land (Nat.shiftRight x 12) 7 = b3 := by rw [hdig]; exact hs3
  have h9  : Nat.land (Nat.shiftRight x 9) 7  = b4 := by rw [hdig]; exact hs4
  have h6  : Nat.land (Nat.shiftRight x 6) 7  = b5 := by rw [hdig]; exact hs5
  have h3  : Nat.land (Nat.shiftRight x 3) 7  = b6 := by rw [hdig]; exact hs6
  have hlo : ∀ y, y < 2 ^ 24 → y / 2 ^ 21 = 7 →
      y = Nat.lor (Nat.shiftLeft 7 21) (Nat.land y 0x1fffff) := by
    intro y hy h7y
    rw [show (0x1fffff : Nat) = 2 ^ 21 - 1 by decide, land_pow_sub_one0,
        lor_shiftLeft_add0 (Nat.mod_lt y (by decide))]
    have := Nat.div_add_mod y (2 ^ 21); rw [h7y] at this; omega
  have hland_self : ∀ y, y < 2 ^ 21 → Nat.land (Nat.lor (Nat.shiftLeft 7 21) y) 0x1fffff = y := by
    intro y hy
    rw [lor_shiftLeft_add0 hy, show (0x1fffff : Nat) = 2 ^ 21 - 1 by decide, land_pow_sub_one0,
        Nat.mul_comm 7, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have hshift_eq : ∀ k, 0 < k → k ≤ 21 → (x / 2 ^ (21 - k)) % 8 = 7 →
      Nat.lor (Nat.shiftLeft (Nat.land x (2 ^ (24 - k) - 1)) k) (Nat.shiftRight x (24 - k)) =
      Nat.lor (Nat.shiftLeft 7 21) (Nat.land (Nat.lor (Nat.shiftLeft x k) (Nat.shiftRight x (24 - k))) 0x1fffff) ∧
      Nat.land (Nat.lor (Nat.shiftLeft x k) (Nat.shiftRight x (24 - k))) 0x1fffff < 2 ^ 21 := by
    intro k hk1 hk21 h7k
    have hlt21 : Nat.land (Nat.lor (Nat.shiftLeft x k) (Nat.shiftRight x (24 - k))) 0x1fffff < 2 ^ 21 := by
      rw [show (0x1fffff : Nat) = 2 ^ 21 - 1 by decide, land_pow_sub_one0]
      exact Nat.mod_lt _ (by decide)
    refine ⟨?_, hlt21⟩
    apply Nat.eq_of_testBit_eq; intro i
    change (((x &&& (2 ^ (24 - k) - 1)) <<< k) ||| (x >>> (24 - k))).testBit i =
           ((7 <<< 21) ||| (((x <<< k) ||| (x >>> (24 - k))) &&& (2 ^ 21 - 1))).testBit i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight]
    by_cases hi21 : i < 21
    · have hn21 : ¬ 21 ≤ i := by omega
      simp only [hi21, hn21, decide_true, decide_false, Bool.false_and, Bool.false_or, Bool.and_true]
      by_cases hik : k ≤ i
      · have hik24 : i - k < 24 - k := by omega
        simp [hik, hik24]
      · simp [hik]
    · by_cases hi24 : i < 24
      · have hge21 : 21 ≤ i := by omega
        have hik : k ≤ i := by omega
        have hik24 : i - k < 24 - k := by omega
        have hhi0 : x.testBit (24 - k + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        have h7tb : x.testBit (i - k) = (7 : Nat).testBit (i - 21) := by
          have : (7 : Nat).testBit (i - 21) = true := by
            rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          rw [this]
          have hq := congrArg (fun n => n.testBit (i - 21)) h7k
          rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at hq
          have h3 : i - 21 < 3 := by omega
          have heq : i - 21 + (21 - k) = i - k := by omega
          rw [show (7 : Nat).testBit (i - 21) = true from by
            rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)] at hq
          simp only [h3, decide_true, Bool.true_and, heq] at hq
          exact hq
        simp [hi21, hge21, hik, hik24, hhi0, h7tb]
      · have hn21 : ¬ i < 21 := by omega
        have hge21 : 21 ≤ i := by omega
        have h7f : (7 : Nat).testBit (i - 21) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hhi0 : x.testBit (24 - k + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        have hn24 : ¬ i - k < 24 - k := by omega
        simp [hn21, hge21, h7f, hhi0, hn24]
  unfold rot7 rot7lo21
  rw [htop, h18, h15, h12, h9, h6, h3]
  by_cases e0 : b0 = 7
  · rw [e0, Nat.beq_refl]; dsimp only
    have hlt21 : Nat.land x 0x1fffff < 2 ^ 21 := by
      rw [show (0x1fffff : Nat) = 2 ^ 21 - 1 by decide, land_pow_sub_one0]; exact Nat.mod_lt _ (by decide)
    exact ⟨hlo x hx_lt (by rw [← shiftRight_eq_div0, htop, e0]), rfl⟩
  · rw [beq_false_ne e0]; dsimp only
    by_cases e1 : b1 = 7
    · rw [e1, Nat.beq_refl]; dsimp only
      have ⟨ha, hb⟩ := hshift_eq 3 (by omega) (by omega) (by dsimp only [x]; rw [show (21 - 3 : Nat) = 18 by decide, hs1, e1])
      rw [show (24 - 3 : Nat) = 21 by decide, show (2 ^ 21 - 1 : Nat) = 0x1fffff by decide, htop] at ha
      rw [show (24 - 3 : Nat) = 21 by decide, htop] at hb
      exact ⟨ha, by rw [ha, hland_self _ hb]⟩
    · rw [beq_false_ne e1]; dsimp only
      by_cases e2 : b2 = 7
      · rw [e2, Nat.beq_refl]; dsimp only
        have ⟨ha, hb⟩ := hshift_eq 6 (by omega) (by omega) (by dsimp only [x]; rw [show (21 - 6 : Nat) = 15 by decide, hs2, e2])
        rw [show (24 - 6 : Nat) = 18 by decide, show (2 ^ 18 - 1 : Nat) = 0x3ffff by decide] at ha
        rw [show (24 - 6 : Nat) = 18 by decide] at hb
        exact ⟨ha, by rw [ha, hland_self _ hb]⟩
      · rw [beq_false_ne e2]; dsimp only
        by_cases e3 : b3 = 7
        · rw [e3, Nat.beq_refl]; dsimp only
          have ⟨ha, hb⟩ := hshift_eq 9 (by omega) (by omega) (by dsimp only [x]; rw [show (21 - 9 : Nat) = 12 by decide, hs3, e3])
          rw [show (24 - 9 : Nat) = 15 by decide, show (2 ^ 15 - 1 : Nat) = 0x7fff by decide] at ha
          rw [show (24 - 9 : Nat) = 15 by decide] at hb
          exact ⟨ha, by rw [ha, hland_self _ hb]⟩
        · rw [beq_false_ne e3]; dsimp only
          by_cases e4 : b4 = 7
          · rw [e4, Nat.beq_refl]; dsimp only
            have ⟨ha, hb⟩ := hshift_eq 12 (by omega) (by omega) (by dsimp only [x]; rw [show (21 - 12 : Nat) = 9 by decide, hs4, e4])
            rw [show (24 - 12 : Nat) = 12 by decide, show (2 ^ 12 - 1 : Nat) = 0xfff by decide] at ha
            rw [show (24 - 12 : Nat) = 12 by decide] at hb
            exact ⟨ha, by rw [ha, hland_self _ hb]⟩
          · rw [beq_false_ne e4]; dsimp only
            by_cases e5 : b5 = 7
            · rw [e5, Nat.beq_refl]; dsimp only
              have ⟨ha, hb⟩ := hshift_eq 15 (by omega) (by omega) (by dsimp only [x]; rw [show (21 - 15 : Nat) = 6 by decide, hs5, e5])
              rw [show (24 - 15 : Nat) = 9 by decide, show (2 ^ 9 - 1 : Nat) = 0x1ff by decide] at ha
              rw [show (24 - 15 : Nat) = 9 by decide] at hb
              exact ⟨ha, by rw [ha, hland_self _ hb]⟩
            · rw [beq_false_ne e5]; dsimp only
              by_cases e6 : b6 = 7
              · rw [e6, Nat.beq_refl]; dsimp only
                have ⟨ha, hb⟩ := hshift_eq 18 (by omega) (by omega) (by dsimp only [x]; rw [show (21 - 18 : Nat) = 3 by decide, hs6, e6])
                rw [show (24 - 18 : Nat) = 6 by decide, show (2 ^ 6 - 1 : Nat) = 0x3f by decide] at ha
                rw [show (24 - 18 : Nat) = 6 by decide] at hb
                exact ⟨ha, by rw [ha, hland_self _ hb]⟩
              · rw [beq_false_ne e6]; dsimp only
                have e7 : b7 = 7 := by rcases hmem7 with h | h | h | h | h | h | h | h <;> omega
                have hlt21 : Nat.shiftRight x 3 < 2 ^ 21 := by rw [shiftRight_eq_div0]; omega
                have hl7 : Nat.land x 0x7 = 7 := by
                  rw [show (0x7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0, show (2 ^ 3 : Nat) = 8 by decide]
                  dsimp only [x]; rw [hs7, e7]
                rw [hl7]
                exact ⟨rfl, (hland_self _ hlt21).symm⟩

theorem rank7_lt_and_inj {u v : List ℕ} (hu : PermW 8 u) (hv : PermW 8 v)
    (hu7 : u.headD 0 = 8) (hv7 : v.headD 0 = 8) :
    rank7 (Nat.land (enc8 u) 0x1fffff) < 5040 ∧
    (rank7 (Nat.land (enc8 u) 0x1fffff) = rank7 (Nat.land (enc8 v) 0x1fffff) → u = v) := by
  have extract : ∀ w : List ℕ, PermW 8 w → w.headD 0 = 8 →
      ∃ d0 d1 d2 d3 d4 d5 d6 : Nat,
        w = [8, d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1] ∧
        d0 < 7 ∧ d1 < 7 ∧ d2 < 7 ∧ d3 < 7 ∧ d4 < 7 ∧ d5 < 7 ∧ d6 < 7 ∧
        [d0, d1, d2, d3, d4, d5, d6].Nodup ∧
        Nat.land (enc8 w) 0x1fffff =
          ((((((d0 * 8 + d1) * 8 + d2) * 8 + d3) * 8 + d4) * 8 + d5) * 8 + d6) := by
    intro w hw hw7
    rcases permW8_digits hw with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    simp only [List.headD] at hw7
    have hb0 : b0 = 7 := by omega
    subst hb0
    have hnd := hw.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hd_lt : b1 < 7 ∧ b2 < 7 ∧ b3 < 7 ∧ b4 < 7 ∧ b5 < 7 ∧ b6 < 7 ∧ b7 < 7 := by
      rcases hnd.1 with ⟨n1, n2, n3, n4, n5, n6, n7⟩; omega
    have hnd7 : [b1, b2, b3, b4, b5, b6, b7].Nodup :=
      List.Nodup.of_map (· + 1) (List.nodup_cons.mp hw.1).2
    refine ⟨b1, b2, b3, b4, b5, b6, b7, rfl, hd_lt.1, hd_lt.2.1, hd_lt.2.2.1, hd_lt.2.2.2.1,
      hd_lt.2.2.2.2.1, hd_lt.2.2.2.2.2.1, hd_lt.2.2.2.2.2.2, hnd7, ?_⟩
    rw [enc8_eight]; simp only [Nat.add_sub_cancel]
    rw [show (0x1fffff : Nat) = 2 ^ 21 - 1 by decide, land_pow_sub_one0]; unfold pack8; omega
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, hand, haeq⟩ := extract u hu hu7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, rfl, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hbnd, hbeq⟩ := extract v hv hv7
  have hrank_eval : ∀ d0 d1 d2 d3 d4 d5 d6 : Nat,
      d0 < 7 → d1 < 7 → d2 < 7 → d3 < 7 → d4 < 7 → d5 < 7 → d6 < 7 →
      [d0, d1, d2, d3, d4, d5, d6].Nodup →
      let w21 := ((((((d0 * 8 + d1) * 8 + d2) * 8 + d3) * 8 + d4) * 8 + d5) * 8 + d6)
      let s0 := bitOf d0
      let r1 := d1 - pop7 (Nat.land s0 (Nat.sub (bitOf d1) 1))
      let s1 := Nat.lor s0 (bitOf d1)
      let r2 := d2 - pop7 (Nat.land s1 (Nat.sub (bitOf d2) 1))
      let s2 := Nat.lor s1 (bitOf d2)
      let r3 := d3 - pop7 (Nat.land s2 (Nat.sub (bitOf d3) 1))
      let s3 := Nat.lor s2 (bitOf d3)
      let r4 := d4 - pop7 (Nat.land s3 (Nat.sub (bitOf d4) 1))
      let s4 := Nat.lor s3 (bitOf d4)
      let r5 := d5 - pop7 (Nat.land s4 (Nat.sub (bitOf d5) 1))
      rank7 w21 = d0 * 720 + r1 * 120 + r2 * 24 + r3 * 6 + r4 * 2 + r5 ∧
      r1 < 6 ∧ r2 < 5 ∧ r3 < 4 ∧ r4 < 3 ∧ r5 < 2 ∧
      s0 < 128 ∧ s1 < 128 ∧ s2 < 128 ∧ s3 < 128 ∧ s4 < 128 ∧
      s0.testBit d1 = false ∧ s1.testBit d2 = false ∧ s2.testBit d3 = false ∧
      s3.testBit d4 = false ∧ s4.testBit d5 = false := by
    intro d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6 hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    set w21 := ((((((d0 * 8 + d1) * 8 + d2) * 8 + d3) * 8 + d4) * 8 + d5) * 8 + d6)
    have hbit_lt : ∀ d < 7, bitOf d < 128 := fun d hd => by
      unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : d ≤ 6)) (by decide)
    have hs0_lt : bitOf d0 < 128 := hbit_lt d0 h0
    have hs1_lt : Nat.lor (bitOf d0) (bitOf d1) < 128 := Nat.or_lt_two_pow (n := 7) hs0_lt (hbit_lt d1 h1)
    have hs2_lt : Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2) < 128 :=
      Nat.or_lt_two_pow (n := 7) hs1_lt (hbit_lt d2 h2)
    have hs3_lt : Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3) < 128 :=
      Nat.or_lt_two_pow (n := 7) hs2_lt (hbit_lt d3 h3)
    have hs4_lt : Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4) < 128 :=
      Nat.or_lt_two_pow (n := 7) hs3_lt (hbit_lt d4 h4)
    have htb0 : ∀ i, (bitOf d0).testBit i = decide (d0 = i) := fun i => by
      have := @testBit_lor_bitOf 0 d0 i; simp [Nat.zero_or] at this; exact this
    have ht1 : (bitOf d0).testBit d1 = false := by rw [htb0]; exact decide_eq_false hnd.1.1
    have ht2 : (Nat.lor (bitOf d0) (bitOf d1)).testBit d2 = false := by
      rw [testBit_lor_bitOf, htb0]; simp [hnd.1.2.1, hnd.2.1.1]
    have ht3 : (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)).testBit d3 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hnd.1.2.2.1, hnd.2.1.2.1, hnd.2.2.1.1]
    have ht4 : (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)).testBit d4 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]
      simp [hnd.1.2.2.2.1, hnd.2.1.2.2.1, hnd.2.2.1.2.1, hnd.2.2.2.1.1]
    have ht5 : (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)).testBit d5 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]
      simp [hnd.1.2.2.2.2.1, hnd.2.1.2.2.2.1, hnd.2.2.1.2.2.1, hnd.2.2.2.1.2.1, hnd.2.2.2.2.1.1]
    have hc0 : (List.range 7).countP (fun i => (bitOf d0).testBit i) = 1 := by
      have := @countP_lor_bitOf 7 0 d0 h0 (Nat.zero_testBit d0)
      simpa [Nat.zero_or] using this
    have hc1 : (List.range 7).countP (fun i => (Nat.lor (bitOf d0) (bitOf d1)).testBit i) = 2 := by
      rw [countP_lor_bitOf h1 ht1, hc0]
    have hc2 : (List.range 7).countP (fun i => (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)).testBit i) = 3 := by
      rw [countP_lor_bitOf h2 ht2, hc1]
    have hc3 : (List.range 7).countP (fun i => (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)).testBit i) = 4 := by
      rw [countP_lor_bitOf h3 ht3, hc2]
    have hc4 : (List.range 7).countP (fun i => (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)).testBit i) = 5 := by
      rw [countP_lor_bitOf h4 ht4, hc3]
    have hr1 := rank7_step_bound hs0_lt h1 hc0 ht1
    have hr2 := rank7_step_bound hs1_lt h2 hc1 ht2
    have hr3 := rank7_step_bound hs2_lt h3 hc2 ht3
    have hr4 := rank7_step_bound hs3_lt h4 hc3 ht4
    have hr5 := rank7_step_bound hs4_lt h5 hc4 ht5
    have hq : Nat.shiftRight w21 18 = d0 ∧
        Nat.land (Nat.shiftRight w21 15) 7 = d1 ∧
        Nat.land (Nat.shiftRight w21 12) 7 = d2 ∧
        Nat.land (Nat.shiftRight w21 9) 7 = d3 ∧
        Nat.land (Nat.shiftRight w21 6) 7 = d4 ∧
        Nat.land (Nat.shiftRight w21 3) 7 = d5 := by
      simp only [shiftRight_eq_div0, show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]
      dsimp only [w21]; omega
    refine ⟨?_, hr1, hr2, hr3, hr4, hr5, hs0_lt, hs1_lt, hs2_lt, hs3_lt, hs4_lt, ht1, ht2, ht3, ht4, ht5⟩
    unfold rank7; dsimp only
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega
  rw [haeq, hbeq]
  have haE := hrank_eval a0 a1 a2 a3 a4 a5 a6 ha0 ha1 ha2 ha3 ha4 ha5 ha6 hand
  have hbE := hrank_eval b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hbnd
  refine ⟨by rw [haE.1]; omega, fun hreq => ?_⟩
  rw [haE.1, hbE.1] at hreq
  have he0 : a0 = b0 := by omega
  subst he0
  have hr1eq : a1 - pop7 (Nat.land (bitOf a0) (Nat.sub (bitOf a1) 1)) =
      b1 - pop7 (Nat.land (bitOf a0) (Nat.sub (bitOf b1) 1)) := by omega
  have hpop_rw : ∀ s d, s < 128 → d < 7 →
      pop7 (Nat.land s (Nat.sub (bitOf d) 1)) =
      (List.range 7).countP (fun i => (s &&& (2 ^ d - 1)).testBit i) := fun s d hs hd => by
    have hlt : Nat.land s (Nat.sub (bitOf d) 1) < 128 := by
      have : Nat.land s (Nat.sub (bitOf d) 1) ≤ s := Nat.and_le_left; omega
    rw [pop7_eq_count _ hlt]
    have hsub : Nat.sub (bitOf d) 1 = 2 ^ d - 1 := by unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]; rfl
    rw [hsub]; rfl
  have he1 : a1 = b1 := by
    rw [hpop_rw _ a1 haE.2.2.2.2.2.2.1 ha1, hpop_rw _ b1 hbE.2.2.2.2.2.2.1 hb1] at hr1eq
    exact lehmer_step_inj (Or.inl rfl) haE.2.2.2.2.2.2.1 ha1 hb1 haE.2.2.2.2.2.2.2.2.2.2.2.1 hbE.2.2.2.2.2.2.2.2.2.2.2.1 hr1eq
  subst he1
  have hr2eq : a2 - pop7 (Nat.land (Nat.lor (bitOf a0) (bitOf a1)) (Nat.sub (bitOf a2) 1)) =
      b2 - pop7 (Nat.land (Nat.lor (bitOf a0) (bitOf a1)) (Nat.sub (bitOf b2) 1)) := by omega
  have he2 : a2 = b2 := by
    rw [hpop_rw _ a2 haE.2.2.2.2.2.2.2.1 ha2, hpop_rw _ b2 hbE.2.2.2.2.2.2.2.1 hb2] at hr2eq
    exact lehmer_step_inj (Or.inl rfl) haE.2.2.2.2.2.2.2.1 ha2 hb2 haE.2.2.2.2.2.2.2.2.2.2.2.2.1 hbE.2.2.2.2.2.2.2.2.2.2.2.2.1 hr2eq
  subst he2
  have hr3eq : a3 - pop7 (Nat.land (Nat.lor (Nat.lor (bitOf a0) (bitOf a1)) (bitOf a2)) (Nat.sub (bitOf a3) 1)) =
      b3 - pop7 (Nat.land (Nat.lor (Nat.lor (bitOf a0) (bitOf a1)) (bitOf a2)) (Nat.sub (bitOf b3) 1)) := by omega
  have he3 : a3 = b3 := by
    rw [hpop_rw _ a3 haE.2.2.2.2.2.2.2.2.1 ha3, hpop_rw _ b3 hbE.2.2.2.2.2.2.2.2.1 hb3] at hr3eq
    exact lehmer_step_inj (Or.inl rfl) haE.2.2.2.2.2.2.2.2.1 ha3 hb3 haE.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbE.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr3eq
  subst he3
  have hr4eq : a4 - pop7 (Nat.land (Nat.lor (Nat.lor (Nat.lor (bitOf a0) (bitOf a1)) (bitOf a2)) (bitOf a3)) (Nat.sub (bitOf a4) 1)) =
      b4 - pop7 (Nat.land (Nat.lor (Nat.lor (Nat.lor (bitOf a0) (bitOf a1)) (bitOf a2)) (bitOf a3)) (Nat.sub (bitOf b4) 1)) := by omega
  have he4 : a4 = b4 := by
    rw [hpop_rw _ a4 haE.2.2.2.2.2.2.2.2.2.1 ha4, hpop_rw _ b4 hbE.2.2.2.2.2.2.2.2.2.1 hb4] at hr4eq
    exact lehmer_step_inj (Or.inl rfl) haE.2.2.2.2.2.2.2.2.2.1 ha4 hb4 haE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr4eq
  subst he4
  have hr5eq : a5 - pop7 (Nat.land (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf a0) (bitOf a1)) (bitOf a2)) (bitOf a3)) (bitOf a4)) (Nat.sub (bitOf a5) 1)) =
      b5 - pop7 (Nat.land (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf a0) (bitOf a1)) (bitOf a2)) (bitOf a3)) (bitOf a4)) (Nat.sub (bitOf b5) 1)) := by omega
  have he5 : a5 = b5 := by
    rw [hpop_rw _ a5 haE.2.2.2.2.2.2.2.2.2.2.1 ha5, hpop_rw _ b5 hbE.2.2.2.2.2.2.2.2.2.2.1 hb5] at hr5eq
    exact lehmer_step_inj (Or.inl rfl) haE.2.2.2.2.2.2.2.2.2.2.1 ha5 hb5 haE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hbE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr5eq
  subst he5
  clear haE hbE hreq hr1eq hr2eq hr3eq hr4eq hr5eq hrank_eval hpop_rw
  have he6 : a6 = b6 := by
    have hmem_b6 : b6 + 1 ∈ [8, a0 + 1, a1 + 1, a2 + 1, a3 + 1, a4 + 1, a5 + 1, a6 + 1] :=
      (hu.2.2 (b6 + 1)).mpr (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_b6
    have hndv := hv.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndv
    rcases hmem_b6 with h | h | h | h | h | h | h | h <;> omega
  subst he6; rfl

theorem rot7_exists_perm {w : List ℕ} (hw : PermW 8 w) :
    ∃ r < 8, rot7 (enc8 w) = enc8 (w.rotate r) ∧ (w.rotate r).headD 0 = 8 := by
  have hmem : 8 ∈ w := (hw.2.2 8).mpr (by omega)
  rcases List.mem_iff_getElem.mp hmem with ⟨r, hr, hget⟩
  have hr8 : r < 8 := by rw [hw.2.1] at hr; exact hr
  have hrotW : PermW 8 (w.rotate r) := hw.rotate r
  have hhd : (w.rotate r).headD 0 = 8 := by
    rw [List.rotate_eq_drop_append_take (by omega : r ≤ w.length)]
    have hdrop : w.drop r = w[r] :: w.drop (r + 1) := List.drop_eq_getElem_cons hr
    rw [hdrop, List.cons_append, hget]; rfl
  have heq : rot7 (enc8 (w.rotate r)) = enc8 (w.rotate r) := by
    rcases permW8_digits hrotW with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hwr⟩
    rw [hwr] at hhd ⊢
    simp only [List.headD] at hhd
    have hb0 : b0 = 7 := by omega
    subst hb0
    rw [enc8_eight]; simp only [Nat.add_sub_cancel]
    unfold rot7
    have htop : Nat.shiftRight (pack8 7 b1 b2 b3 b4 b5 b6 b7) 21 = 7 := by
      rw [shiftRight_eq_div0]; unfold pack8; omega
    rw [htop, Nat.beq_refl]
  have hrot_eq : rot7 (enc8 w) = rot7 (enc8 (w.rotate r)) :=
    (rot7_enc8_eq_iff hw hrotW).mpr ⟨r, rfl⟩
  exact ⟨r, hr8, hrot_eq.trans heq, hhd⟩

theorem canonId24_lt_5040 {w : List ℕ} (hw : PermW 8 w) : canonId24 (enc8 w) < 5040 := by
  obtain ⟨r, _, hrot, hhd⟩ := rot7_exists_perm hw
  unfold canonId24
  rw [(rot7_eq_lor_rot7lo21 hw).2, hrot]
  exact (rank7_lt_and_inj (hw.rotate r) (hw.rotate r) hhd hhd).1

theorem unrank7_canonId24_enc8 {w : List ℕ} (hw : PermW 8 w) :
    unrank7 (canonId24 (enc8 w)) = rot7 (enc8 w) := by
  set c := canonId24 (enc8 w)
  have hc : c < 5040 := canonId24_lt_5040 hw
  have ⟨hisp, htop7, hcan⟩ := unrank7_spec hc
  have hu_lt : unrank7 c < 2 ^ 24 := by
    unfold isPerm24 at hisp; simp only [Bool.and_eq_true] at hisp; exact Nat.le_of_ble_eq_true hisp.2
  have huP : PermW 8 (dec8 (unrank7 c)) := permW_dec8_of_isPerm24 hisp
  have hu_hd : (dec8 (unrank7 c)).headD 0 = 8 := by
    unfold dec8; simp only [List.headD]
    rw [shiftRight_eq_div0] at htop7; rw [htop7]
  obtain ⟨r, _, hrot, hhd⟩ := rot7_exists_perm hw
  have hrank_eq : rank7 (Nat.land (enc8 (dec8 (unrank7 c))) 0x1fffff) =
      rank7 (Nat.land (enc8 (w.rotate r)) 0x1fffff) := by
    rw [enc8_dec8 hu_lt, ← hrot, ← (rot7_eq_lor_rot7lo21 hw).2]
    have h1 : canonId24 (unrank7 c) = rank7 (Nat.land (unrank7 c) 0x1fffff) := by
      unfold canonId24 rot7lo21; rw [htop7, Nat.beq_refl]
    rw [← h1, hcan]; rfl
  have hlist_eq := (rank7_lt_and_inj huP (hw.rotate r) hu_hd hhd).2 hrank_eq
  rw [← enc8_dec8 hu_lt, hlist_eq, ← hrot]

theorem canonId24_enc8_eq_iff {u v : List ℕ} (hu : PermW 8 u) (hv : PermW 8 v) :
    canonId24 (enc8 u) = canonId24 (enc8 v) ↔ u ~r v := by
  constructor
  · intro h
    have h1 := congrArg unrank7 h
    rw [unrank7_canonId24_enc8 hu, unrank7_canonId24_enc8 hv] at h1
    exact (rot7_enc8_eq_iff hu hv).mp h1
  · intro h
    have h1 := (rot7_enc8_eq_iff hu hv).mpr h
    unfold canonId24
    rw [(rot7_eq_lor_rot7lo21 hu).2, (rot7_eq_lor_rot7lo21 hv).2, h1]

theorem rev24_enc8_eq {w : List ℕ} (hw : PermW 8 w) :
    rev24 (enc8 w) = enc8 w.reverse := by
  rcases permW8_digits hw with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, enc8_eight, Nat.add_sub_cancel]
  unfold rev24; dsimp only
  have hdig : ∀ k, Nat.land (Nat.shiftRight (pack8 b0 b1 b2 b3 b4 b5 b6 b7) k) 7 =
      pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2 ^ k % 8 := fun k => by
    rw [shiftRight_eq_div0, show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]; rfl
  have hdig0 : Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = pack8 b0 b1 b2 b3 b4 b5 b6 b7 % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]; rfl
  have htop : Nat.shiftRight (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 21 = b0 := by
    rw [shiftRight_eq_div0]; unfold pack8; omega
  have ⟨_, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := pack8_div_mod0 h0 h1 h2 h3 h4 h5 h6 h7
  rw [htop, hdig, hdig, hdig, hdig, hdig, hdig, hdig0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hstep_lt : ∀ {a b k : Nat}, a < 8 → b < 2 ^ k → a * 2 ^ k + b < 2 ^ (k + 3) := fun {a b k} ha hb => by
    rw [Nat.pow_add]; calc a * 2 ^ k + b < a * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hb _
      _ = (a + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 8 * 2 ^ k := Nat.mul_le_mul_right _ ha
      _ = 2 ^ k * 2 ^ 3 := by rw [Nat.mul_comm]; rfl
  have hl1 : b1 * 2 ^ 3 + b0 < 2 ^ 6 := hstep_lt h1 h0
  have hl2 : b2 * 2 ^ 6 + (b1 * 2 ^ 3 + b0) < 2 ^ 9 := hstep_lt h2 hl1
  have hl3 : b3 * 2 ^ 9 + (b2 * 2 ^ 6 + (b1 * 2 ^ 3 + b0)) < 2 ^ 12 := hstep_lt h3 hl2
  have hl4 : b4 * 2 ^ 12 + (b3 * 2 ^ 9 + (b2 * 2 ^ 6 + (b1 * 2 ^ 3 + b0))) < 2 ^ 15 := hstep_lt h4 hl3
  have hl5 : b5 * 2 ^ 15 + (b4 * 2 ^ 12 + (b3 * 2 ^ 9 + (b2 * 2 ^ 6 + (b1 * 2 ^ 3 + b0)))) < 2 ^ 18 := hstep_lt h5 hl4
  have hl6 : b6 * 2 ^ 18 + (b5 * 2 ^ 15 + (b4 * 2 ^ 12 + (b3 * 2 ^ 9 + (b2 * 2 ^ 6 + (b1 * 2 ^ 3 + b0))))) < 2 ^ 21 := hstep_lt h6 hl5
  rw [lor_shiftLeft_add0 (k := 3) h0, lor_shiftLeft_add0 (k := 6) hl1,
      lor_shiftLeft_add0 (k := 9) hl2, lor_shiftLeft_add0 (k := 12) hl3,
      lor_shiftLeft_add0 (k := 15) hl4, lor_shiftLeft_add0 (k := 18) hl5,
      lor_shiftLeft_add0 (k := 21) hl6]
  unfold pack8; ring

theorem canonId24_rev24_enc8 {w : List ℕ} (hw : PermW 8 w) :
    canonId24 (rev24 (enc8 w)) = canonId24 (enc8 (revBlk w)) := by
  rw [rev24_enc8_eq hw]
  have hrevP : PermW 8 w.reverse := ⟨List.nodup_reverse.mpr hw.1, by simp [hw.2.1],
    fun a => by simp only [List.mem_reverse]; exact hw.2.2 a⟩
  rw [canonId24_enc8_eq_iff hrevP (permW_revBlk hw)]
  exact isRotated_reverse ⟨7, rfl⟩

theorem revCid_canonId24_enc8 {w : List ℕ} (hw : PermW 8 w) :
    revCid (canonId24 (enc8 w)) = canonId24 (enc8 (revBlk w)) := by
  unfold revCid
  rw [unrank7_canonId24_enc8 hw]
  obtain ⟨r, _, hrot, _⟩ := rot7_exists_perm hw
  rw [hrot, canonId24_rev24_enc8 (hw.rotate r)]
  rw [canonId24_enc8_eq_iff (permW_revBlk (hw.rotate r)) (permW_revBlk hw),
      isRotated_revBlk_iff (by simp [hw.2.1]) hw.2.1]
  exact List.IsRotated.symm ⟨r, rfl⟩

theorem applyG24_eq_compose24 {g32 w24 : Nat} (hw : w24 < 2 ^ 24) :
    applyG24 g32 w24 = compose24 g32 w24 := by
  unfold applyG24 compose24
  have hsh : ∀ k, Nat.land (Nat.shiftRight w24 k) 28 = Nat.shiftLeft (Nat.land (Nat.shiftRight w24 (k + 2)) 7) 2 := fun k => by
    apply Nat.eq_of_testBit_eq; intro i
    change ((w24 >>> k) &&& (7 <<< 2)).testBit i = (((w24 >>> (k + 2)) &&& 7) <<< 2).testBit i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases h2 : 2 ≤ i
    · have : k + i = k + 2 + (i - 2) := by omega
      rw [this]; simp [h2]
    · simp [h2]
  have h19 : Nat.land (Nat.shiftRight w24 19) 28 = Nat.shiftLeft (Nat.shiftRight w24 21) 2 := by
    rw [hsh 19]
    have hlt8 : Nat.shiftRight w24 21 < 8 := by rw [shiftRight_eq_div0]; omega
    rw [show (19 + 2 : Nat) = 21 by decide, show (7 : Nat) = 2 ^ 3 - 1 by decide,
        land_pow_sub_one0, show (2 ^ 3 : Nat) = 8 by decide, Nat.mod_eq_of_lt hlt8]
  have h0 : Nat.shiftLeft (Nat.land w24 7) 2 = Nat.land (Nat.shiftLeft w24 2) 28 := by
    apply Nat.eq_of_testBit_eq; intro i
    change ((w24 &&& 7) <<< 2).testBit i = ((w24 <<< 2) &&& (7 <<< 2)).testBit i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases h2 : 2 ≤ i <;> simp [h2]
  rw [h19, hsh 16, hsh 13, hsh 10, hsh 7, hsh 4, hsh 1, ← h0]
  dsimp only
  have hlt : ∀ m, Nat.land m 7 < 8 := fun m => by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]; exact Nat.mod_lt _ (by decide)
  have hstep : ∀ {a b k : Nat}, a < 8 → b < 2 ^ k → a * 2 ^ k + b < 2 ^ (k + 3) := fun {a b k} ha hb => by
    rw [Nat.pow_add]; calc a * 2 ^ k + b < a * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hb _
      _ = (a + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 8 * 2 ^ k := Nat.mul_le_mul_right _ ha
      _ = 2 ^ k * 2 ^ 3 := by rw [Nat.mul_comm]; rfl
  set a0 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.shiftRight w24 21) 2)) 7
  set a1 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 18) 7) 2)) 7
  set a2 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 15) 7) 2)) 7
  set a3 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 12) 7) 2)) 7
  set a4 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 9) 7) 2)) 7
  set a5 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 6) 7) 2)) 7
  set a6 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 3) 7) 2)) 7
  set a7 := Nat.land (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land w24 7) 2)) 7
  have ha0 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.shiftRight w24 21) 2))
  have ha1 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 18) 7) 2))
  have ha2 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 15) 7) 2))
  have ha3 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 12) 7) 2))
  have ha4 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 9) 7) 2))
  have ha5 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 6) 7) 2))
  have ha6 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land (Nat.shiftRight w24 3) 7) 2))
  have ha7 := hlt (Nat.shiftRight g32 (Nat.shiftLeft (Nat.land w24 7) 2))
  have hl1 : a6 * 2 ^ 3 + a7 < 2 ^ 6 := hstep ha6 ha7
  have hl2 : a5 * 2 ^ 6 + (a6 * 2 ^ 3 + a7) < 2 ^ 9 := hstep ha5 hl1
  have hl3 : a4 * 2 ^ 9 + (a5 * 2 ^ 6 + (a6 * 2 ^ 3 + a7)) < 2 ^ 12 := hstep ha4 hl2
  have hl4 : a3 * 2 ^ 12 + (a4 * 2 ^ 9 + (a5 * 2 ^ 6 + (a6 * 2 ^ 3 + a7))) < 2 ^ 15 := hstep ha3 hl3
  have hl5 : a2 * 2 ^ 15 + (a3 * 2 ^ 12 + (a4 * 2 ^ 9 + (a5 * 2 ^ 6 + (a6 * 2 ^ 3 + a7)))) < 2 ^ 18 := hstep ha2 hl4
  have hl6 : a1 * 2 ^ 18 + (a2 * 2 ^ 15 + (a3 * 2 ^ 12 + (a4 * 2 ^ 9 + (a5 * 2 ^ 6 + (a6 * 2 ^ 3 + a7))))) < 2 ^ 21 := hstep ha1 hl5
  rw [lor_shiftLeft_add0 (k := 3) ha7, lor_shiftLeft_add0 (k := 6) hl1,
      lor_shiftLeft_add0 (k := 9) hl2, lor_shiftLeft_add0 (k := 12) hl3,
      lor_shiftLeft_add0 (k := 15) hl4, lor_shiftLeft_add0 (k := 18) hl5,
      lor_shiftLeft_add0 (k := 21) hl6]
  simp only [Nat.add_eq, shiftLeft_eq_mul0]

theorem applyG24_packU4_enc8 {u0 w : List ℕ} (hu0 : PermW 8 u0) (hw : PermW 8 w) :
    applyG24 (packU4 (enc8 u0)) (enc8 w) = enc8 (w.map (unrelab u0)) := by
  have hlt : enc8 w < 2 ^ 24 := by
    rcases permW8_digits hw with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    rw [enc8_eight]; simp only [Nat.add_sub_cancel]; unfold pack8; omega
  rw [applyG24_eq_compose24 hlt, compose24_packU4_enc8 hu0 hw]

theorem permToG32_spec {g : Nat} (hg : g < 40320) :
    rank8FromG32 (permToG32 g) = g ∧
    permInvRank g < 40320 ∧
    permToG32 (permInvRank g) = invG32 (permToG32 g) ∧
    permInvRank (permInvRank g) = g := by
  have h := perm8_all_ok hg
  unfold checkPerm8 at h; dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    Nat.le_of_ble_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

theorem rank8FromG32_packU4_spec {u : List ℕ} (hu : PermW 8 u) :
    rank8FromG32 (packU4 (enc8 u)) < 40320 ∧
    permToG32 (rank8FromG32 (packU4 (enc8 u))) = packU4 (enc8 u) := by
  have hrank_nibs : ∀ g32 : Nat, ∀ d0 d1 d2 d3 d4 d5 d6 d7 : Nat,
      d0 < 8 → d1 < 8 → d2 < 8 → d3 < 8 → d4 < 8 → d5 < 8 → d6 < 8 → d7 < 8 →
      [d0, d1, d2, d3, d4, d5, d6, d7].Nodup →
      Nat.land g32 7 = d0 →
      Nat.land (Nat.shiftRight g32 4) 7 = d1 →
      Nat.land (Nat.shiftRight g32 8) 7 = d2 →
      Nat.land (Nat.shiftRight g32 12) 7 = d3 →
      Nat.land (Nat.shiftRight g32 16) 7 = d4 →
      Nat.land (Nat.shiftRight g32 20) 7 = d5 →
      Nat.land (Nat.shiftRight g32 24) 7 = d6 →
      Nat.land (Nat.shiftRight g32 28) 7 = d7 →
      let s0 := bitOf d0
      let r1 := d1 - pop8 (Nat.land s0 (Nat.sub (bitOf d1) 1))
      let s1 := Nat.lor s0 (bitOf d1)
      let r2 := d2 - pop8 (Nat.land s1 (Nat.sub (bitOf d2) 1))
      let s2 := Nat.lor s1 (bitOf d2)
      let r3 := d3 - pop8 (Nat.land s2 (Nat.sub (bitOf d3) 1))
      let s3 := Nat.lor s2 (bitOf d3)
      let r4 := d4 - pop8 (Nat.land s3 (Nat.sub (bitOf d4) 1))
      let s4 := Nat.lor s3 (bitOf d4)
      let r5 := d5 - pop8 (Nat.land s4 (Nat.sub (bitOf d5) 1))
      let s5 := Nat.lor s4 (bitOf d5)
      let r6 := d6 - pop8 (Nat.land s5 (Nat.sub (bitOf d6) 1))
      rank8FromG32 g32 = d0 * 5040 + r1 * 720 + r2 * 120 + r3 * 24 + r4 * 6 + r5 * 2 + r6 ∧
      r1 < 7 ∧ r2 < 6 ∧ r3 < 5 ∧ r4 < 4 ∧ r5 < 3 ∧ r6 < 2 := by
    intro g32 d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7 hnd e0 e1 e2 e3 e4 e5 e6 _
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hbit_lt : ∀ d < 8, bitOf d < 256 := fun d hd => by
      unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : d ≤ 7)) (by decide)
    have hs0_lt := hbit_lt d0 h0
    have hs1_lt : Nat.lor (bitOf d0) (bitOf d1) < 256 := Nat.or_lt_two_pow (n := 8) hs0_lt (hbit_lt d1 h1)
    have hs2_lt : Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2) < 256 := Nat.or_lt_two_pow (n := 8) hs1_lt (hbit_lt d2 h2)
    have hs3_lt : Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3) < 256 := Nat.or_lt_two_pow (n := 8) hs2_lt (hbit_lt d3 h3)
    have hs4_lt : Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4) < 256 := Nat.or_lt_two_pow (n := 8) hs3_lt (hbit_lt d4 h4)
    have hs5_lt : Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)) (bitOf d5) < 256 := Nat.or_lt_two_pow (n := 8) hs4_lt (hbit_lt d5 h5)
    have htb0 : ∀ i, (bitOf d0).testBit i = decide (d0 = i) := fun i => by
      have := @testBit_lor_bitOf 0 d0 i; simp [Nat.zero_or] at this; exact this
    have ht1 : (bitOf d0).testBit d1 = false := by rw [htb0]; exact decide_eq_false hnd.1.1
    have ht2 : (Nat.lor (bitOf d0) (bitOf d1)).testBit d2 = false := by
      rw [testBit_lor_bitOf, htb0]; simp [hnd.1.2.1, hnd.2.1.1]
    have ht3 : (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)).testBit d3 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hnd.1.2.2.1, hnd.2.1.2.1, hnd.2.2.1.1]
    have ht4 : (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)).testBit d4 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]
      simp [hnd.1.2.2.2.1, hnd.2.1.2.2.1, hnd.2.2.1.2.1, hnd.2.2.2.1.1]
    have ht5 : (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)).testBit d5 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]
      simp [hnd.1.2.2.2.2.1, hnd.2.1.2.2.2.1, hnd.2.2.1.2.2.1, hnd.2.2.2.1.2.1, hnd.2.2.2.2.1.1]
    have ht6 : (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)) (bitOf d5)).testBit d6 = false := by
      rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]
      simp [hnd.1.2.2.2.2.2.1, hnd.2.1.2.2.2.2.1, hnd.2.2.1.2.2.2.1, hnd.2.2.2.1.2.2.1, hnd.2.2.2.2.1.2.1, hnd.2.2.2.2.2.1.1]
    have hc0 : (List.range 8).countP (fun i => (bitOf d0).testBit i) = 1 := by
      have := @countP_lor_bitOf 8 0 d0 h0 (Nat.zero_testBit d0); simpa [Nat.zero_or] using this
    have hc1 : (List.range 8).countP (fun i => (Nat.lor (bitOf d0) (bitOf d1)).testBit i) = 2 := by rw [countP_lor_bitOf h1 ht1, hc0]
    have hc2 : (List.range 8).countP (fun i => (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)).testBit i) = 3 := by rw [countP_lor_bitOf h2 ht2, hc1]
    have hc3 : (List.range 8).countP (fun i => (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)).testBit i) = 4 := by rw [countP_lor_bitOf h3 ht3, hc2]
    have hc4 : (List.range 8).countP (fun i => (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)).testBit i) = 5 := by rw [countP_lor_bitOf h4 ht4, hc3]
    have hc5 : (List.range 8).countP (fun i => (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf d0) (bitOf d1)) (bitOf d2)) (bitOf d3)) (bitOf d4)) (bitOf d5)).testBit i) = 6 := by rw [countP_lor_bitOf h5 ht5, hc4]
    refine ⟨?_, rank8_step_bound hs0_lt h1 hc0 ht1, rank8_step_bound hs1_lt h2 hc1 ht2,
      rank8_step_bound hs2_lt h3 hc2 ht3, rank8_step_bound hs3_lt h4 hc3 ht4,
      rank8_step_bound hs4_lt h5 hc4 ht5, rank8_step_bound hs5_lt h6 hc5 ht6⟩
    unfold rank8FromG32; dsimp only; rw [e0, e1, e2, e3, e4, e5, e6]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega
  rcases permW8_digits hu with ⟨d0, d1, d2, d3, d4, d5, d6, d7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  have hnd : [d0, d1, d2, d3, d4, d5, d6, d7].Nodup :=
    List.Nodup.of_map (· + 1) hu.1
  have hnibs : ∀ k < 8, Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) (4 * k)) 7 =
      unrelab [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1] (k + 1) - 1 := by
    intro k hk
    have h1 := packU4_nibble hu hk
    rwa [show Nat.shiftLeft k 2 = 4 * k by rw [shiftLeft_eq_mul0]; omega] at h1
  have e0 : Nat.land (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 7 = d0 := by
    simpa [unrelab] using hnibs 0 (by omega)
  have e1 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 4) 7 = d1 := by
    simpa [unrelab] using hnibs 1 (by omega)
  have e2 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 8) 7 = d2 := by
    simpa [unrelab] using hnibs 2 (by omega)
  have e3 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 12) 7 = d3 := by
    simpa [unrelab] using hnibs 3 (by omega)
  have e4 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 16) 7 = d4 := by
    simpa [unrelab] using hnibs 4 (by omega)
  have e5 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 20) 7 = d5 := by
    simpa [unrelab] using hnibs 5 (by omega)
  have e6 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 24) 7 = d6 := by
    simpa [unrelab] using hnibs 6 (by omega)
  have e7 : Nat.land (Nat.shiftRight (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1])) 28) 7 = d7 := by
    simpa [unrelab] using hnibs 7 (by omega)
  have hE := hrank_nibs _ d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7 hnd e0 e1 e2 e3 e4 e5 e6 e7
  set g := rank8FromG32 (packU4 (enc8 [d0 + 1, d1 + 1, d2 + 1, d3 + 1, d4 + 1, d5 + 1, d6 + 1, d7 + 1]))
  have hg : g < 40320 := by rw [show g = _ from hE.1]; omega
  refine ⟨hg, ?_⟩
  -- Unpack `permToG32 g` into its 8 distinct digits and match via `rank8FromG32 (permToG32 g) = g`!
  have hg32_perm : ∃ q0 q1 q2 q3 q4 q5 q6 q7 : Nat,
      q0 < 8 ∧ q1 < 8 ∧ q2 < 8 ∧ q3 < 8 ∧ q4 < 8 ∧ q5 < 8 ∧ q6 < 8 ∧ q7 < 8 ∧
      [q0, q1, q2, q3, q4, q5, q6, q7].Nodup ∧
      permToG32 g = packU4 (enc8 [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1]) := by
    have hk0 := perm8_all_ok hg
    unfold checkPerm8 at hk0; dsimp only at hk0
    simp only [Bool.and_eq_true] at hk0
    have hk : isPerm24
      (Nat.lor (Nat.shiftLeft (Nat.land (permToG32 g) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 4) 7) 18)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 8) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 12) 7) 12)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 16) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 20) 7) 6)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 24) 7) 3) (Nat.land (Nat.shiftRight (permToG32 g) 28) 7)))))))) = true ∧
      Nat.beq (packU4
      (Nat.lor (Nat.shiftLeft (Nat.land (permToG32 g) 7) 21) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 4) 7) 18)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 8) 7) 15) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 12) 7) 12)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 16) 7) 9) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 20) 7) 6)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (permToG32 g) 24) 7) 3) (Nat.land (Nat.shiftRight (permToG32 g) 28) 7))))))))) (permToG32 g) = true :=
      ⟨hk0.1.1.1.1.1.1.1.1.1.1.1.2, hk0.1.1.1.1.1.1.1.1.1.1.2⟩
    set x := permToG32 g
    set q0 := Nat.land x 7; set q1 := Nat.land (Nat.shiftRight x 4) 7
    set q2 := Nat.land (Nat.shiftRight x 8) 7; set q3 := Nat.land (Nat.shiftRight x 12) 7
    set q4 := Nat.land (Nat.shiftRight x 16) 7; set q5 := Nat.land (Nat.shiftRight x 20) 7
    set q6 := Nat.land (Nat.shiftRight x 24) 7; set q7 := Nat.land (Nat.shiftRight x 28) 7
    set p24 := Nat.lor (Nat.shiftLeft q0 21) (Nat.lor (Nat.shiftLeft q1 18)
      (Nat.lor (Nat.shiftLeft q2 15) (Nat.lor (Nat.shiftLeft q3 12)
      (Nat.lor (Nat.shiftLeft q4 9) (Nat.lor (Nat.shiftLeft q5 6)
      (Nat.lor (Nat.shiftLeft q6 3) q7))))))
    have hpP := permW_dec8_of_isPerm24 hk.1
    have hlt24 : p24 < 2 ^ 24 := by
      have := hk.1; unfold isPerm24 at this; simp only [Bool.and_eq_true] at this
      exact Nat.le_of_ble_eq_true this.2
    have hqlt : ∀ k, Nat.land k 7 < 8 := fun k => by
      rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]; exact Nat.mod_lt _ (by decide)
    have hdec_eq : dec8 p24 = [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1] := by
      have hpe : p24 = pack8 q0 q1 q2 q3 q4 q5 q6 q7 := by
        have hstep_lt : ∀ {a b k : Nat}, a < 8 → b < 2 ^ k → a * 2 ^ k + b < 2 ^ (k + 3) := fun {a b k} ha hb => by
          rw [Nat.pow_add]; calc a * 2 ^ k + b < a * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hb _
            _ = (a + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 8 * 2 ^ k := Nat.mul_le_mul_right _ ha
            _ = 2 ^ k * 2 ^ 3 := by rw [Nat.mul_comm]; rfl
        have hl1 : q6 * 2 ^ 3 + q7 < 2 ^ 6 := hstep_lt (hqlt _) (hqlt _)
        have hl2 : q5 * 2 ^ 6 + (q6 * 2 ^ 3 + q7) < 2 ^ 9 := hstep_lt (hqlt _) hl1
        have hl3 : q4 * 2 ^ 9 + (q5 * 2 ^ 6 + (q6 * 2 ^ 3 + q7)) < 2 ^ 12 := hstep_lt (hqlt _) hl2
        have hl4 : q3 * 2 ^ 12 + (q4 * 2 ^ 9 + (q5 * 2 ^ 6 + (q6 * 2 ^ 3 + q7))) < 2 ^ 15 := hstep_lt (hqlt _) hl3
        have hl5 : q2 * 2 ^ 15 + (q3 * 2 ^ 12 + (q4 * 2 ^ 9 + (q5 * 2 ^ 6 + (q6 * 2 ^ 3 + q7)))) < 2 ^ 18 := hstep_lt (hqlt _) hl4
        have hl6 : q1 * 2 ^ 18 + (q2 * 2 ^ 15 + (q3 * 2 ^ 12 + (q4 * 2 ^ 9 + (q5 * 2 ^ 6 + (q6 * 2 ^ 3 + q7))))) < 2 ^ 21 := hstep_lt (hqlt _) hl5
        dsimp only [p24]
        rw [lor_shiftLeft_add0 (k := 3) (hqlt _), lor_shiftLeft_add0 (k := 6) hl1,
            lor_shiftLeft_add0 (k := 9) hl2, lor_shiftLeft_add0 (k := 12) hl3,
            lor_shiftLeft_add0 (k := 15) hl4, lor_shiftLeft_add0 (k := 18) hl5,
            lor_shiftLeft_add0 (k := 21) hl6]
        unfold pack8; ring
      have hq0 : q0 < 8 := hqlt _
      have hq1 : q1 < 8 := hqlt _
      have hq2 : q2 < 8 := hqlt _
      have hq3 : q3 < 8 := hqlt _
      have hq4 : q4 < 8 := hqlt _
      have hq5 : q5 < 8 := hqlt _
      have hq6 : q6 < 8 := hqlt _
      have hq7 : q7 < 8 := hqlt _
      have ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := pack8_div_mod0 hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7
      unfold dec8; rw [hpe, s0, s1, s2, s3, s4, s5, s6, s7]
    rw [hdec_eq] at hpP
    have hqnd : [q0, q1, q2, q3, q4, q5, q6, q7].Nodup :=
      List.Nodup.of_map (· + 1) hpP.1
    refine ⟨q0, q1, q2, q3, q4, q5, q6, q7, hqlt _, hqlt _, hqlt _, hqlt _, hqlt _, hqlt _, hqlt _, hqlt _, hqnd, ?_⟩
    rw [← Nat.eq_of_beq_eq_true hk.2, ← hdec_eq, enc8_dec8 hlt24]
  rcases hg32_perm with ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hqnd, hqeq⟩
  have hqP : PermW 8 [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1] := by
    have hmem : ∀ a, a ∈ [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1] ↔ 1 ≤ a ∧ a ≤ 8 := by
      intro a; constructor
      · intro ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
      · intro ⟨ha1, ha8⟩
        have hsub : [q0, q1, q2, q3, q4, q5, q6, q7] ⊆ List.range 8 := fun x hx => by
          rw [List.mem_range]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
        have hperm : [q0, q1, q2, q3, q4, q5, q6, q7].Perm (List.range 8) := by
          -- Direct pigeonhole via erase induction
          have hle_c : ∀ (u v : List ℕ), u.Nodup → v.Nodup → u ⊆ v → v.length ≤ u.length → u.Perm v := by
            intro u; induction u with
            | nil => intro v _ _ _ hl; cases v with | nil => exact List.Perm.nil | cons _ _ => simp at hl
            | cons u0 us ihu =>
              intro v hnu hnv hs hl
              have hu0v : u0 ∈ v := hs List.mem_cons_self
              have hpv := List.perm_cons_erase hu0v
              have hs' : us ⊆ v.erase u0 := fun z hz => by
                have hne : z ≠ u0 := fun he => (List.nodup_cons.mp hnu).1 (he ▸ hz)
                exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem u0 hz))
              have hl' : (v.erase u0).length ≤ us.length := by
                have := hpv.length_eq; simp only [List.length_cons] at this hl; omega
              exact (List.Perm.cons u0 (ihu (v.erase u0) (List.nodup_cons.mp hnu).2
                (List.nodup_cons.mp (hpv.nodup_iff.mp hnv)).2 hs' hl')).trans hpv.symm
          exact hle_c _ _ hqnd List.nodup_range hsub (by simp)
        have hm := hperm.mem_iff.mpr (List.mem_range.mpr (by omega : a - 1 < 8))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; omega
    refine ⟨?_, rfl, hmem⟩
    have hqmap : [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1] =
        [q0, q1, q2, q3, q4, q5, q6, q7].map (· + 1) := rfl
    rw [hqmap]; exact hqnd.map (fun _ _ h => Nat.succ.inj h)
  have hqnibs : ∀ k < 8, Nat.land (Nat.shiftRight (packU4 (enc8 [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1])) (4 * k)) 7 =
      unrelab [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1] (k + 1) - 1 := by
    intro k hk
    have h1 := packU4_nibble hqP hk
    rwa [show Nat.shiftLeft k 2 = 4 * k by rw [shiftLeft_eq_mul0]; omega] at h1
  have hQE := hrank_nibs _ q0 q1 q2 q3 q4 q5 q6 q7 hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hqnd
    (by simpa [unrelab] using hqnibs 0 (by omega))
    (by simpa [unrelab] using hqnibs 1 (by omega))
    (by simpa [unrelab] using hqnibs 2 (by omega))
    (by simpa [unrelab] using hqnibs 3 (by omega))
    (by simpa [unrelab] using hqnibs 4 (by omega))
    (by simpa [unrelab] using hqnibs 5 (by omega))
    (by simpa [unrelab] using hqnibs 6 (by omega))
    (by simpa [unrelab] using hqnibs 7 (by omega))
  have hreq : rank8FromG32 (packU4 (enc8 [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1])) = g := by
    rw [← hqeq]; exact (permToG32_spec hg).1
  rw [hQE.1, hE.1] at hreq
  have hbit_lt : ∀ d < 8, bitOf d < 256 := fun d hd => by
    unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : d ≤ 7)) (by decide)
  have hpop8_rw : ∀ s d, s < 256 → d < 8 →
      pop8 (Nat.land s (Nat.sub (bitOf d) 1)) =
      (List.range 8).countP (fun i => (s &&& (2 ^ d - 1)).testBit i) := fun s d hs hd => by
    have hlt : Nat.land s (Nat.sub (bitOf d) 1) < 256 := by
      have : Nat.land s (Nat.sub (bitOf d) 1) ≤ s := Nat.and_le_left; omega
    rw [pop8_eq_count _ hlt]
    have hsub : Nat.sub (bitOf d) 1 = 2 ^ d - 1 := by unfold bitOf; rw [shiftLeft_eq_mul0, Nat.one_mul]; rfl
    rw [hsub]; rfl
  have htb0 : ∀ a i, (bitOf a).testBit i = decide (a = i) := fun a i => by
    have := @testBit_lor_bitOf 0 a i; simp [Nat.zero_or] at this; exact this
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hqnd
  have he0 : q0 = d0 := by omega
  subst he0
  have he1 : q1 = d1 := by
    have h1' : q1 - pop8 (Nat.land (bitOf q0) (Nat.sub (bitOf q1) 1)) =
        d1 - pop8 (Nat.land (bitOf q0) (Nat.sub (bitOf d1) 1)) := by omega
    rw [hpop8_rw _ q1 (hbit_lt q0 hq0) hq1, hpop8_rw _ d1 (hbit_lt q0 hq0) h1] at h1'
    exact lehmer_step_inj (Or.inr rfl) (hbit_lt q0 hq0) hq1 h1
      (by rw [htb0]; exact decide_eq_false hqnd.1.1) (by rw [htb0]; exact decide_eq_false hnd.1.1) h1'
  subst he1
  have hs1 : Nat.lor (bitOf q0) (bitOf q1) < 256 := Nat.or_lt_two_pow (n := 8) (hbit_lt q0 hq0) (hbit_lt q1 hq1)
  have he2 : q2 = d2 := by
    have h2' : q2 - pop8 (Nat.land (Nat.lor (bitOf q0) (bitOf q1)) (Nat.sub (bitOf q2) 1)) =
        d2 - pop8 (Nat.land (Nat.lor (bitOf q0) (bitOf q1)) (Nat.sub (bitOf d2) 1)) := by omega
    rw [hpop8_rw _ q2 hs1 hq2, hpop8_rw _ d2 hs1 h2] at h2'
    exact lehmer_step_inj (Or.inr rfl) hs1 hq2 h2
      (by rw [testBit_lor_bitOf, htb0]; simp [hqnd.1.2.1, hqnd.2.1.1])
      (by rw [testBit_lor_bitOf, htb0]; simp [hnd.1.2.1, hnd.2.1.1]) h2'
  subst he2
  have hs2 : Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2) < 256 := Nat.or_lt_two_pow (n := 8) hs1 (hbit_lt q2 hq2)
  have he3 : q3 = d3 := by
    have h3' : q3 - pop8 (Nat.land (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (Nat.sub (bitOf q3) 1)) =
        d3 - pop8 (Nat.land (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (Nat.sub (bitOf d3) 1)) := by omega
    rw [hpop8_rw _ q3 hs2 hq3, hpop8_rw _ d3 hs2 h3] at h3'
    exact lehmer_step_inj (Or.inr rfl) hs2 hq3 h3
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hqnd.1.2.2.1, hqnd.2.1.2.1, hqnd.2.2.1.1])
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hnd.1.2.2.1, hnd.2.1.2.1, hnd.2.2.1.1]) h3'
  subst he3
  have hs3 : Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3) < 256 := Nat.or_lt_two_pow (n := 8) hs2 (hbit_lt q3 hq3)
  have he4 : q4 = d4 := by
    have h4' : q4 - pop8 (Nat.land (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (Nat.sub (bitOf q4) 1)) =
        d4 - pop8 (Nat.land (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (Nat.sub (bitOf d4) 1)) := by omega
    rw [hpop8_rw _ q4 hs3 hq4, hpop8_rw _ d4 hs3 h4] at h4'
    exact lehmer_step_inj (Or.inr rfl) hs3 hq4 h4
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hqnd.1.2.2.2.1, hqnd.2.1.2.2.1, hqnd.2.2.1.2.1, hqnd.2.2.2.1.1])
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hnd.1.2.2.2.1, hnd.2.1.2.2.1, hnd.2.2.1.2.1, hnd.2.2.2.1.1]) h4'
  subst he4
  have hs4 : Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (bitOf q4) < 256 := Nat.or_lt_two_pow (n := 8) hs3 (hbit_lt q4 hq4)
  have he5 : q5 = d5 := by
    have h5' : q5 - pop8 (Nat.land (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (bitOf q4)) (Nat.sub (bitOf q5) 1)) =
        d5 - pop8 (Nat.land (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (bitOf q4)) (Nat.sub (bitOf d5) 1)) := by omega
    rw [hpop8_rw _ q5 hs4 hq5, hpop8_rw _ d5 hs4 h5] at h5'
    exact lehmer_step_inj (Or.inr rfl) hs4 hq5 h5
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hqnd.1.2.2.2.2.1, hqnd.2.1.2.2.2.1, hqnd.2.2.1.2.2.1, hqnd.2.2.2.1.2.1, hqnd.2.2.2.2.1.1])
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hnd.1.2.2.2.2.1, hnd.2.1.2.2.2.1, hnd.2.2.1.2.2.1, hnd.2.2.2.1.2.1, hnd.2.2.2.2.1.1]) h5'
  subst he5
  have hs5 : Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (bitOf q4)) (bitOf q5) < 256 := Nat.or_lt_two_pow (n := 8) hs4 (hbit_lt q5 hq5)
  have he6 : q6 = d6 := by
    have h6' : q6 - pop8 (Nat.land (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (bitOf q4)) (bitOf q5)) (Nat.sub (bitOf q6) 1)) =
        d6 - pop8 (Nat.land (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (bitOf q0) (bitOf q1)) (bitOf q2)) (bitOf q3)) (bitOf q4)) (bitOf q5)) (Nat.sub (bitOf d6) 1)) := by omega
    rw [hpop8_rw _ q6 hs5 hq6, hpop8_rw _ d6 hs5 h6] at h6'
    exact lehmer_step_inj (Or.inr rfl) hs5 hq6 h6
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hqnd.1.2.2.2.2.2.1, hqnd.2.1.2.2.2.2.1, hqnd.2.2.1.2.2.2.1, hqnd.2.2.2.1.2.2.1, hqnd.2.2.2.2.1.2.1, hqnd.2.2.2.2.2.1.1])
      (by rw [testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, testBit_lor_bitOf, htb0]; simp [hnd.1.2.2.2.2.2.1, hnd.2.1.2.2.2.2.1, hnd.2.2.1.2.2.2.1, hnd.2.2.2.1.2.2.1, hnd.2.2.2.2.1.2.1, hnd.2.2.2.2.2.1.1]) h6'
  subst he6
  clear hE hQE hreq hrank_nibs hpop8_rw hbit_lt htb0 hs1 hs2 hs3 hs4 hs5 hnibs hqnibs e0 e1 e2 e3 e4 e5 e6 e7
  have he7 : q7 = d7 := by
    have hsumQ : q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 = 28 := by
      have hp : [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, q7 + 1].Perm [1, 2, 3, 4, 5, 6, 7, 8] :=
        (List.perm_ext_iff_of_nodup hqP.1 (by decide)).mpr (fun a => by
          rw [hqP.2.2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have := hp.sum_eq; simp at this; omega
    have hsumD : q0 + q1 + q2 + q3 + q4 + q5 + q6 + d7 = 28 := by
      have hp : [q0 + 1, q1 + 1, q2 + 1, q3 + 1, q4 + 1, q5 + 1, q6 + 1, d7 + 1].Perm [1, 2, 3, 4, 5, 6, 7, 8] :=
        (List.perm_ext_iff_of_nodup hu.1 (by decide)).mpr (fun a => by
          rw [hu.2.2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have := hp.sum_eq; simp at this; omega
    omega
  subst he7; exact hqeq

theorem exists_g_between_relabs {e1 e2 : List ℕ} (he1 : PermW 8 e1) (he2 : PermW 8 e2) :
    ∃ g < 40320,
      (∀ w, PermW 8 w → applyG24 (permToG32 g) (enc8 (w.map (relab e1))) = enc8 (w.map (relab e2))) ∧
      (∀ w, PermW 8 w → applyG24 (permToG32 (permInvRank g)) (enc8 (w.map (relab e2))) = enc8 (w.map (relab e1))) := by
  set u := e1.map (relab e2)
  have hu : PermW 8 u := he2.map_relab he1
  have ⟨hg, hg32⟩ := rank8FromG32_packU4_spec hu
  set g := rank8FromG32 (packU4 (enc8 u))
  have hmap_eq : ∀ w, PermW 8 w → (w.map (relab e1)).map (unrelab u) = w.map (relab e2) := by
    intro w hw
    rw [List.map_map]; apply List.map_congr_left; intro a ha; dsimp only [Function.comp_def]
    have ha1 : a ∈ e1 := (he1.2.2 a).mpr ((hw.2.2 a).mp ha)
    have hr := relab_range ha1; rw [he1.2.1] at hr
    unfold unrelab
    rw [getD_eq_getElem0 _ _ (by simp [u, he1.2.1]; omega), List.getElem_map]
    have hback : e1[relab e1 a - 1]'(by rw [he1.2.1]; omega) = a := by
      have := unrelab_relab ha1
      unfold unrelab at this
      rwa [getD_eq_getElem0 _ _ (by rw [he1.2.1]; omega)] at this
    rw [hback]
  have hf1 : ∀ w, PermW 8 w → applyG24 (permToG32 g) (enc8 (w.map (relab e1))) = enc8 (w.map (relab e2)) := by
    intro w hw
    rw [hg32, applyG24_packU4_enc8 hu (he1.map_relab hw), hmap_eq w hw]
  set u' := e2.map (relab e1)
  have hu' : PermW 8 u' := he1.map_relab he2
  have hmap_eq' : ∀ w, PermW 8 w → (w.map (relab e2)).map (unrelab u') = w.map (relab e1) := by
    intro w hw
    rw [List.map_map]; apply List.map_congr_left; intro a ha; dsimp only [Function.comp_def]
    have ha2 : a ∈ e2 := (he2.2.2 a).mpr ((hw.2.2 a).mp ha)
    have hr := relab_range ha2; rw [he2.2.1] at hr
    unfold unrelab
    rw [getD_eq_getElem0 _ _ (by simp [u', he2.2.1]; omega), List.getElem_map]
    have hback : e2[relab e2 a - 1]'(by rw [he2.2.1]; omega) = a := by
      have := unrelab_relab ha2
      unfold unrelab at this
      rwa [getD_eq_getElem0 _ _ (by rw [he2.2.1]; omega)] at this
    rw [hback]
  -- Show `invG32 (permToG32 g) = packU4 (enc8 u')` via `applyG24` action on `e1`!
  have hinv_eq : permToG32 (permInvRank g) = packU4 (enc8 u') := by
    have ⟨_, hginv_lt, hginv32, _⟩ := permToG32_spec hg
    -- Every nibble `d < 8` of `invG32 (packU4 (enc8 u))` equals `unrelab u' (d + 1) - 1`
    have hinv_chk : ∀ k < 40320, ∀ d < 8,
        let x := permToG32 k
        let y := permToG32 (permInvRank k)
        let img := Nat.land (Nat.shiftRight x (Nat.shiftLeft d 2)) 7
        Nat.land (Nat.shiftRight y (Nat.shiftLeft img 2)) 7 = d := by
      intro k hk d hd
      have h := perm8_all_ok hk
      unfold checkPerm8 at h; dsimp only at h
      simp only [Bool.and_eq_true] at h
      match d, hd with
      | 0, _ => exact Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.2
      | 1, _ => exact Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2
      | 2, _ => exact Nat.eq_of_beq_eq_true h.1.1.1.1.1.2
      | 3, _ => exact Nat.eq_of_beq_eq_true h.1.1.1.1.2
      | 4, _ => exact Nat.eq_of_beq_eq_true h.1.1.1.2
      | 5, _ => exact Nat.eq_of_beq_eq_true h.1.1.2
      | 6, _ => exact Nat.eq_of_beq_eq_true h.1.2
      | 7, _ => exact Nat.eq_of_beq_eq_true h.2
      | _ + 8, hd => omega
    have htop32 : ∀ k < 40320, ∀ i, i ≥ 32 ∨ i % 4 = 3 → (permToG32 k).testBit i = false := by
      intro k hk i hi
      have h := perm8_all_ok hk
      unfold checkPerm8 at h; dsimp only at h
      simp only [Bool.and_eq_true] at h
      have h1_1 : Nat.beq (Nat.land (permToG32 k) 0x88888888) 0 = true := h.1.1.1.1.1.1.1.1.1.2
      have h1_2 : Nat.blt (permToG32 k) (Nat.shiftLeft 1 32) = true := h.1.1.1.1.1.1.1.1.2
      rcases hi with h32 | hm3
      · have hlt : permToG32 k < 2 ^ 32 := by simpa [shiftLeft_eq_mul0] using Nat.le_of_ble_eq_true h1_2
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) h32))
      · by_cases hlt32 : i < 32
        · have h0 := congrArg (fun n => n.testBit i) (Nat.eq_of_beq_eq_true h1_1)
          rw [Nat.zero_testBit] at h0; change (_ &&& 0x88888888).testBit i = false at h0
          rw [Nat.testBit_and] at h0
          have hm : (0x88888888 : Nat).testBit i = true := by
            have : ∀ j < 32, j % 4 = 3 → (0x88888888 : Nat).testBit j = true := by decide
            exact this i hlt32 hm3
          rwa [hm, Bool.and_true] at h0
        · have hlt : permToG32 k < 2 ^ 32 := by simpa [shiftLeft_eq_mul0] using Nat.le_of_ble_eq_true h1_2
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hpack_zero : ∀ i, i ≥ 32 ∨ i % 4 = 3 → (packU4 (enc8 u')).testBit i = false := by
      have ⟨hg', hg32'⟩ := rank8FromG32_packU4_spec hu'
      rw [← hg32']; exact htop32 _ hg'
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hbad : i ≥ 32 ∨ i % 4 = 3
    · rw [htop32 _ hginv_lt i hbad, hpack_zero i hbad]
    · have hi32 : i < 32 := by omega
      have hmod3 : i % 4 < 3 := by omega
      set c := i / 4
      set b := i % 4
      have hc8 : c < 8 := by omega
      have hi_eq : i = 4 * c + b := by omega
      -- Find `d < 8` with `unrelab u (d + 1) - 1 = c`, namely `d = unrelab u' (c + 1) - 1`!
      set d := unrelab u' (c + 1) - 1
      have hd_pos : 1 ≤ unrelab u' (c + 1) ∧ unrelab u' (c + 1) ≤ 8 := by
        have hmem : unrelab u' (c + 1) ∈ u' := by
          unfold unrelab; rw [getD_eq_getElem0 _ _ (by rw [hu'.2.1]; omega)]; exact List.getElem_mem _
        exact (hu'.2.2 _).mp hmem
      have hd8 : d < 8 := by omega
      have himg : Nat.land (Nat.shiftRight (permToG32 g) (Nat.shiftLeft d 2)) 7 = c := by
        rw [hg32, packU4_nibble hu hd8]
        have h1 : unrelab u (d + 1) = c + 1 := by
          have : d + 1 = unrelab u' (c + 1) := by omega
          rw [this]
          have hmem2 : e2[c]'(by rw [he2.2.1]; omega) ∈ e2 := List.getElem_mem _
          have hr1 : unrelab u' (c + 1) = relab e1 (e2[c]'(by rw [he2.2.1]; omega)) := by
            unfold unrelab; rw [getD_eq_getElem0 _ _ (by rw [hu'.2.1]; omega)]; exact List.getElem_map _
          rw [hr1]
          have ha1 : e2[c]'(by rw [he2.2.1]; omega) ∈ e1 := (he1.2.2 _).mpr ((he2.2.2 _).mp hmem2)
          have hrl := relab_range ha1; rw [he1.2.1] at hrl
          unfold unrelab; rw [getD_eq_getElem0 _ _ (by rw [hu.2.1]; omega), List.getElem_map]
          have hback : e1[relab e1 (e2[c]'(by rw [he2.2.1]; omega)) - 1]'(by rw [he1.2.1]; omega) =
              e2[c]'(by rw [he2.2.1]; omega) := by
            have := unrelab_relab ha1; unfold unrelab at this
            rwa [getD_eq_getElem0 _ _ (by rw [he1.2.1]; omega)] at this
          rw [hback]
          have hself := map_relab_self he2.1
          have := congrArg (fun l => l.getD c 0) hself
          rw [getD_eq_getElem0 _ _ (by simp [he2.2.1]; omega), List.getElem_map,
              getD_eq_getElem0 _ _ (by simp [he2.2.1]; omega), List.getElem_range'] at this
          omega
        omega
      have hnib_eq : Nat.land (Nat.shiftRight (permToG32 (permInvRank g)) (Nat.shiftLeft c 2)) 7 =
          Nat.land (Nat.shiftRight (packU4 (enc8 u')) (Nat.shiftLeft c 2)) 7 := by
        conv_lhs => rw [← himg, hinv_chk g hg d hd8]
        rw [packU4_nibble hu' hc8]
      have htb := congrArg (fun n => n.testBit b) hnib_eq
      change (((permToG32 (permInvRank g) >>> (Nat.shiftLeft c 2)) &&& 7).testBit b) =
             (((packU4 (enc8 u') >>> (Nat.shiftLeft c 2)) &&& 7).testBit b) at htb
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at htb
      have h7b : (7 : Nat).testBit b = true := by
        rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hmod3
      rw [h7b, Bool.and_true, Bool.and_true, show Nat.shiftLeft c 2 = 4 * c by rw [shiftLeft_eq_mul0]; omega,
          ← hi_eq] at htb
      exact htb
  refine ⟨g, hg, hf1, fun w hw => ?_⟩
  rw [hinv_eq, applyG24_packU4_enc8 hu' (he2.map_relab hw), hmap_eq' w hw]

theorem applyCid_canonId24_enc8 {e1 e2 w : List ℕ} {g : Nat}
    (he1 : PermW 8 e1) (he2 : PermW 8 e2) (hw : PermW 8 w)
    (hg : ∀ v, PermW 8 v → applyG24 (permToG32 g) (enc8 (v.map (relab e1))) = enc8 (v.map (relab e2))) :
    applyCid (permToG32 g) (canonId24 (enc8 (w.map (relab e1)))) = canonId24 (enc8 (w.map (relab e2))) := by
  unfold applyCid
  rw [unrank7_canonId24_enc8 (he1.map_relab hw)]
  obtain ⟨r, _, hrot, _⟩ := rot7_exists_perm (he1.map_relab hw)
  rw [hrot, ← List.map_rotate, hg (w.rotate r) (hw.rotate r), List.map_rotate]
  rw [canonId24_enc8_eq_iff ((he2.map_relab hw).rotate r) (he2.map_relab hw)]
  exact List.IsRotated.symm ⟨r, rfl⟩

theorem applyCidRev_canonId24_enc8 {e1 e2 w : List ℕ} {g : Nat}
    (he1 : PermW 8 e1) (he2 : PermW 8 e2) (hw : PermW 8 w)
    (hg : ∀ v, PermW 8 v → applyG24 (permToG32 g) (enc8 (v.map (relab e1))) = enc8 (v.map (relab e2))) :
    applyCidRev (permToG32 g) (canonId24 (enc8 (w.map (relab e1)))) =
      canonId24 (enc8 ((revBlk w).map (relab e2))) := by
  unfold applyCidRev
  rw [unrank7_canonId24_enc8 (he1.map_relab hw)]
  obtain ⟨r, _, hrot, _⟩ := rot7_exists_perm (he1.map_relab hw)
  rw [hrot, ← List.map_rotate, hg (w.rotate r) (hw.rotate r), List.map_rotate,
      canonId24_rev24_enc8 ((he2.map_relab hw).rotate r)]
  have hrev_map : revBlk (w.map (relab e2)) = (revBlk w).map (relab e2) := by
    unfold revBlk; rw [List.map_reverse, List.map_rotate]
  rw [canonId24_enc8_eq_iff (permW_revBlk ((he2.map_relab hw).rotate r)) (he2.map_relab (permW_revBlk hw)),
      ← hrev_map, isRotated_revBlk_iff (by simp [(he2.map_relab hw).2.1]) (he2.map_relab hw).2.1]
  exact List.IsRotated.symm ⟨r, rfl⟩

/-! ## 2. `hitBsOf` and `bs48At` Soundness Against `HistValid` -/

private theorem checkIdxUniqueAux_disj :
    ∀ (l : List Hit48Rec) (mask : Nat), checkIdxUniqueAux mask l = true →
      ∀ h ∈ l, testBit1 mask h.idx = false
  | [], _, _, _, hm => by cases hm
  | h0 :: hs, mask, hok, h, hm => by
    unfold checkIdxUniqueAux at hok
    cases htb : testBit1 mask h0.idx with
    | true => rw [htb] at hok; cases hok
    | false =>
      rw [htb] at hok
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact htb
      · have hnext := checkIdxUniqueAux_disj hs (setBit mask h0.idx) hok h hmem
        cases ht : testBit1 mask h.idx with
        | false => rfl
        | true =>
          have htrue := (testBit1_setBit_iff mask h0.idx h.idx).mpr (Or.inl ht)
          rw [htrue] at hnext; cases hnext

private theorem hits48ByIdxAux_of_unique :
    ∀ (l : List Hit48Rec) (mask : Nat) (hr : Hit48Rec),
      checkIdxUniqueAux mask l = true → hr ∈ l → hits48ByIdxAux l hr.idx = hr
  | [], _, _, _, hm => by cases hm
  | h0 :: hs, mask, hr, hok, hm => by
    unfold checkIdxUniqueAux at hok
    cases htb : testBit1 mask h0.idx with
    | true => rw [htb] at hok; cases hok
    | false =>
      rw [htb] at hok
      unfold hits48ByIdxAux
      rcases List.mem_cons.mp hm with rfl | hmem
      · simp
      · have hne : h0.idx ≠ hr.idx := by
          intro heq
          have hnext := checkIdxUniqueAux_disj hs (setBit mask h0.idx) hok hr hmem
          have htrue := (testBit1_setBit_iff mask h0.idx hr.idx).mpr (Or.inr heq)
          rw [htrue] at hnext; cases hnext
        have hbf : (h0.idx == hr.idx) = false := beq_false_ne hne
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hits48ByIdxAux_of_unique hs (setBit mask h0.idx) hr hok hmem

theorem hitRecAt_of_mem {hr : Hit48Rec} (hmem : hr ∈ hits48All) :
    hitRecAt hr.idx = hr ∧ hr.idx < 1184 :=
  ⟨hits48ByIdxAux_of_unique hits48All 0 hr hits48All_idx_unique_ok hmem,
   Nat.le_of_ble_eq_true (List.all_eq_true.mp hits48All_idx_lt hr hmem)⟩

private theorem pieceBits_false_mem :
    ∀ (lim : Nat) (p : List ℕ) (s acc c : Nat),
      PermW 8 p → s + lim ≤ 7 →
      testBit1 (pieceBits false lim (enc8 (pieceBlkW p s)) acc) c = true →
      testBit1 acc c = true ∨ ∃ i < lim, canonId24 (enc8 (pieceBlkW p (s + i))) = c
  | 0, _, _, _, _, _, _, h => Or.inl h
  | lim + 1, p, s, acc, c, hp, hsl, h => by
    unfold pieceBits at h; dsimp only at h
    have hps := permW_pieceBlkW hp (by omega : s < 7)
    have hnext : doorc8 (exc8 (enc8 (pieceBlkW p s))) = enc8 (pieceBlkW p (s + 1)) := by
      rw [exc8_enc8 hps, doorc8_enc8 (hps.rotate 7)]; rfl
    rw [hnext] at h
    rcases pieceBits_false_mem lim p (s + 1) _ c hp (by omega) h with ha | ⟨i, hi, heq⟩
    · rcases (testBit1_setBit_iff _ _ _).mp ha with hacc | heq
      · exact Or.inl hacc
      · exact Or.inr ⟨0, by omega, by simpa using heq⟩
    · exact Or.inr ⟨i + 1, by omega, by rw [show s + (i + 1) = s + 1 + i by omega]; exact heq⟩

private theorem macroBits_false_mem :
    ∀ (z : Nat) (y0 : List ℕ) (limLast acc c : Nat),
      PermW 8 y0 → limLast ≤ 7 →
      testBit1 (macroBits (enc8 y0) false z limLast acc) c = true →
      testBit1 acc c = true ∨
        ∃ h hb, h ≤ z ∧ hb < (if h < z then 7 else limLast) ∧
          canonId24 (enc8 (pieceBlkW (seam5W (stepZPowW h y0)) hb)) = c
  | 0, y0, limLast, acc, c, hy0, hlim, h => by
    unfold macroBits at h
    rw [seam5_enc8 hy0] at h
    rcases pieceBits_false_mem limLast (seam5W y0) 0 acc c (permW_seam5W hy0) (by omega) h with ha | ⟨i, hi, heq⟩
    · exact Or.inl ha
    · exact Or.inr ⟨0, i, by omega, by simpa using hi, by simpa [stepZPowW] using heq⟩
  | z + 1, y0, limLast, acc, c, hy0, hlim, h => by
    unfold macroBits at h
    rw [seam5_enc8 hy0, stepZ1_enc8 hy0] at h
    rcases macroBits_false_mem z (stepZ1W y0) limLast _ c (permW_stepZ1W hy0) hlim h with ha | ⟨h', hb, hh', hhb, heq⟩
    · rcases pieceBits_false_mem 7 (seam5W y0) 0 acc c (permW_seam5W hy0) (by omega) ha with ha0 | ⟨i, hi, heq⟩
      · exact Or.inl ha0
      · exact Or.inr ⟨0, i, by omega, by simp [hi], by simpa [stepZPowW] using heq⟩
    · refine Or.inr ⟨h' + 1, hb, by omega, ?_, ?_⟩
      · by_cases hlt : h' < z
        · simp only [hlt, show h' + 1 < z + 1 by omega, ↓reduceIte] at hhb ⊢; exact hhb
        · simp only [hlt, show ¬ h' + 1 < z + 1 by omega, ↓reduceIte] at hhb ⊢; exact hhb
      · simpa [stepZPowW] using heq

private theorem slotBits_false_mem {e acc c : Nat} {U : List (List ℕ)}
    (hU : ∀ w ∈ U, PermW 8 w) (heV : EntValid e U)
    (hok :
      let u0 := slotU0 e; let isSlow := Nat.land (Nat.shiftRight e 30) 1
      let z := Nat.land (Nat.shiftRight e 27) 7; let lim := Nat.land (Nat.shiftRight e 24) 7
      isPerm24 u0 && Nat.beq (inv32 u0) (Nat.shiftRight e 32) &&
        Nat.ble z 5 && Nat.ble lim 7 &&
        sel(Nat.beq isSlow 1, Nat.beq z 0 && Nat.beq (seam5 u0) (Nat.land e 0xffffff),
          Nat.beq u0 (Nat.land e 0xffffff)) = true)
    (hbit : testBit1 (slotBits e false acc) c = true) :
    testBit1 acc c = true ∨ ∃ w ∈ U, canonId24 (enc8 w) = c := by
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hisp, hinv_eq⟩, hz5⟩, hlim7⟩, hkind⟩
  have hu0_lt : slotU0 e < 2 ^ 24 := by
    have := hisp; unfold isPerm24 at this; simp only [Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true this.2
  have hu0P : PermW 8 (dec8 (slotU0 e)) := permW_dec8_of_isPerm24 hisp
  have henc_u0 : enc8 (dec8 (slotU0 e)) = slotU0 e := enc8_dec8 hu0_lt
  rcases heV with ⟨u0', hu0'P, hinv', hblks⟩
  have hu0_eq : u0' = dec8 (slotU0 e) := by
    apply inv32_enc8_inj hu0'P hu0P
    rw [hinv', henc_u0, Nat.eq_of_beq_eq_true hinv_eq]
  subst hu0_eq
  set y0 := dec8 (slotU0 e)
  set z := Nat.land (Nat.shiftRight e 27) 7
  set lim := Nat.land (Nat.shiftRight e 24) 7
  have hz_le : z ≤ 5 := Nat.le_of_ble_eq_true hz5
  have hlim_le : lim ≤ 7 := Nat.le_of_ble_eq_true hlim7
  have hlim63 : Nat.land (Nat.shiftRight e 24) 63 = z * 8 + lim := by
    have h1 : (Nat.shiftRight e 24) % 64 = ((Nat.shiftRight e 24) / 8 % 8) * 8 + (Nat.shiftRight e 24) % 8 := by omega
    have h2 : Nat.land (Nat.shiftRight e 24) 63 = (Nat.shiftRight e 24) % 64 := by
      rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, land_pow_sub_one0]; rfl
    have h3 : lim = (Nat.shiftRight e 24) % 8 := by
      dsimp only [lim]; rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0]; rfl
    have h4 : z = (Nat.shiftRight e 24) / 8 % 8 := by
      dsimp only [z]; rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, land_pow_sub_one0,
        shiftRight_eq_div0, shiftRight_eq_div0, show (27 : Nat) = 24 + 3 by omega,
        Nat.pow_add, ← Nat.div_div_eq_div_mul]; rfl
    omega
  have hblk_to_U : ∀ h hb, h ≤ z → hb < (if h < z then 7 else lim) →
      ∃ w ∈ U, enc8 w = enc8 (pieceBlkW (seam5W (stepZPowW h y0)) hb) := by
    intro h hb hhz hhb
    have hhb7 : hb < 7 := by split_ifs at hhb <;> omega
    have hlt63 : h * 8 + hb < Nat.land (Nat.shiftRight e 24) 63 := by
      rw [hlim63]; by_cases hlt : h < z
      · simp only [hlt, ↓reduceIte] at hhb; omega
      · have heq : h = z := by omega
        subst heq; simp only [lt_irrefl, ↓reduceIte] at hhb; omega
    obtain ⟨w, hwU, hwEq⟩ := hblks h hb (by omega) hhb7 hlt63
    have hpw_piece : PermW 8 (pieceBlkW (seam5W (stepZPowW h y0)) hb) :=
      permW_pieceBlkW (permW_seam5W (permW_stepZPowW hu0P h)) hhb7
    have hrel_piece : (pieceBlkW (seam5W (stepZPowW h y0)) hb).map (relab y0) =
        pieceBlkW (seam5W (stepZPowW h (List.range' 1 8))) hb := by
      rw [map_pieceBlkW _ _ (permW_seam5W (permW_stepZPowW hu0P h)).2.1 hb hhb7,
          map_seam5W _ _ (permW_stepZPowW hu0P h).2.1,
          map_stepZPowW _ _ _ hu0P.2.1, map_relab_self hu0P.1, hu0P.2.1]
    have hblk_enc : blkOf (seam5 (stepZPow h pId24)) hb =
        enc8 (pieceBlkW (seam5W (stepZPowW h (List.range' 1 8))) hb) := by
      have hidP : PermW 8 (List.range' 1 8) := ⟨by decide, rfl, fun a => by rw [List.mem_range'_1]; omega⟩
      have hpid : enc8 (List.range' 1 8) = pId24 := by decide
      rw [← hpid, stepZPow_enc8 hidP h, seam5_enc8 (permW_stepZPowW hidP h),
          blkOf_enc8 (permW_seam5W (permW_stepZPowW hidP h)) hhb7]
    rw [hblk_enc, ← hrel_piece] at hwEq
    have hmap_eq := enc8_inj (hu0P.map_relab (hU w hwU)) (hu0P.map_relab hpw_piece) hwEq
    have hw_eq : w = pieceBlkW (seam5W (stepZPowW h y0)) hb := by
      have h1 := congrArg (List.map (unrelab y0)) hmap_eq
      rwa [map_unrelab_relab (fun a ha => (hu0P.2.2 a).mpr ((hU w hwU).2.2 a |>.mp ha)),
           map_unrelab_relab (fun a ha => (hu0P.2.2 a).mpr ((hpw_piece.2.2 a).mp ha))] at h1
    exact ⟨w, hwU, congrArg enc8 hw_eq⟩
  unfold slotBits at hbit; dsimp only at hbit
  cases his : Nat.beq (Nat.land (Nat.shiftRight e 30) 1) 1 with
  | true =>
    rw [his] at hbit hkind; dsimp only at hbit hkind
    simp only [Bool.and_eq_true] at hkind
    rcases of_decide_eq_true hkind with ⟨hk1, hk2⟩
    have hz0 : z = 0 := Nat.eq_of_beq_eq_true hk1
    have hp_eq : Nat.land e 0xffffff = enc8 (seam5W y0) := by
      rw [← Nat.eq_of_beq_eq_true hk2, ← henc_u0, seam5_enc8 hu0P]
    rw [hp_eq] at hbit
    rcases pieceBits_false_mem lim (seam5W y0) 0 acc c (permW_seam5W hu0P) (by omega) hbit with ha | ⟨i, hi, heq⟩
    · exact Or.inl ha
    · obtain ⟨w, hwU, hwEq⟩ := hblk_to_U 0 i (by omega) (by simp [hz0, hi])
      exact Or.inr ⟨w, hwU, by rw [hwEq]; simpa [stepZPowW] using heq⟩
  | false =>
    rw [his] at hbit hkind; dsimp only at hbit hkind
    have hu_eq : Nat.land e 0xffffff = enc8 y0 := by rw [← Nat.eq_of_beq_eq_true hkind, henc_u0]
    rw [hu_eq] at hbit
    rcases macroBits_false_mem z y0 lim acc c hu0P hlim_le hbit with ha | ⟨h, hb, hhz, hhb, heq⟩
    · exact Or.inl ha
    · obtain ⟨w, hwU, hwEq⟩ := hblk_to_U h hb hhz hhb
      exact Or.inr ⟨w, hwU, by rw [hwEq]; exact heq⟩

private theorem histBitsAux_false_mem :
    ∀ (fuel h acc c : Nat) (U : List (List ℕ)),
      (∀ w ∈ U, PermW 8 w) → HistValid h U →
      (∀ e ∈ histSlots fuel h,
        let u0 := slotU0 e; let isSlow := Nat.land (Nat.shiftRight e 30) 1
        let z := Nat.land (Nat.shiftRight e 27) 7; let lim := Nat.land (Nat.shiftRight e 24) 7
        isPerm24 u0 && Nat.beq (inv32 u0) (Nat.shiftRight e 32) &&
          Nat.ble z 5 && Nat.ble lim 7 &&
          sel(Nat.beq isSlow 1, Nat.beq z 0 && Nat.beq (seam5 u0) (Nat.land e 0xffffff),
            Nat.beq u0 (Nat.land e 0xffffff)) = true) →
      testBit1 (histBitsAux false fuel h acc) c = true →
      testBit1 acc c = true ∨ ∃ w ∈ U, canonId24 (enc8 w) = c
  | 0, _, _, _, _, _, _, _, hbit => Or.inl hbit
  | fuel + 1, h, acc, c, U, hU, hV, hok, hbit => by
    unfold histBitsAux at hbit
    cases hh0 : Nat.beq h 0 with
    | true => rw [hh0] at hbit; exact Or.inl hbit
    | false =>
      rw [hh0] at hbit; dsimp only at hbit
      set e := Nat.land h 0xffffffffffffffff
      have hV' : HistValid (Nat.shiftRight h 64) U := fun md hne => by
        have hstep : getSlot h (md + 1) = getSlot (Nat.shiftRight h 64) md := by
          unfold getSlot
          rw [show Nat.shiftLeft (md + 1) 6 = 64 + Nat.shiftLeft md 6 by rw [shiftLeft_eq_mul0, shiftLeft_eq_mul0]; omega,
              shiftRight_eq_div0, shiftRight_eq_div0, shiftRight_eq_div0, Nat.pow_add, Nat.div_div_eq_div_mul]
        rw [← hstep] at hne ⊢; exact hV (md + 1) hne
      have hok' : ∀ e' ∈ histSlots fuel (Nat.shiftRight h 64), _ := fun e' he' => by
        apply hok e'
        unfold histSlots; dsimp only; rw [N8Line1Local.cond_rec, hh0]; dsimp only [Bool.cond_false]
        rw [N8Line1Local.cond_rec]
        cases Nat.beq e 0 with
        | true => exact he'
        | false => exact List.mem_cons_of_mem _ he'
      rcases histBitsAux_false_mem fuel (Nat.shiftRight h 64) (slotBits e false acc) c U hU hV' hok' hbit with ha | hw
      · by_cases he0 : e = 0
        · have hsb0 : slotBits 0 false acc = acc := rfl
          rw [he0, hsb0] at ha; exact Or.inl ha
        · have heV : EntValid e U := by
            have : getSlot h 0 = e := by unfold getSlot; simp [e]
            rw [← this]; exact hV 0 (by rwa [this])
          have he_mem : e ∈ histSlots (fuel + 1) h := by
            have : getSlot h 0 = e := by unfold getSlot; simp [e]
            rw [← this]; exact mem_histSlots_of_getSlot (fuel + 1) h 0 (by omega) (by rwa [this])
          exact slotBits_false_mem hU heV (hok e he_mem) ha
      · exact Or.inr hw

theorem bs48At_subset_words {hr : Hit48Rec} {U : List (List ℕ)}
    (hmem : hr ∈ hits48All) (hU : ∀ w ∈ U, PermW 8 w)
    (hcur : HistValid hr.curHist U) (hhist : HistValid hr.hist U) :
    ∀ c, testBit1 (bs48At hr.idx) c = true → ∃ w ∈ U, canonId24 (enc8 w) = c := by
  have ⟨hrec, hlt⟩ := hitRecAt_of_mem hmem
  rw [bs48At_eq_hitBsOf hr.idx hlt, hrec]
  have hok := List.all_eq_true.mp hits48All_slots_ok hr hmem
  unfold checkHit48Slots at hok; simp only [Bool.and_eq_true] at hok
  intro c hc
  unfold hitBsOf at hc
  rcases histBitsAux_false_mem 8 hr.curHist _ c U hU hcur (List.all_eq_true.mp hok.1) hc with h1 | hw
  · rcases histBitsAux_false_mem 96 hr.hist 0 c U hU hhist (List.all_eq_true.mp hok.2) h1 with h0 | hw
    · rw [testBit1_eq_testBit, Nat.zero_testBit] at h0; cases h0
    · exact hw
  · exact hw

/-! ## 3. Minimal-Representative Cover Lemmas (`tree54`, `tree53`, `tree51`, `tree48`) -/

theorem hasLeaf_evalTreeBs_of_mem :
    ∀ fuel sk i, i ∈ skelLeaves fuel sk → HasLeaf (evalTreeBs fuel sk) i
  | 0, _, _, h => by cases h
  | _ + 1, .leaf j, i, h => by
    simp only [skelLeaves, List.mem_singleton] at h; subst h
    exact HasLeaf.leaf i (bs48At i)
  | fuel + 1, .node ch, i, h => by
    unfold skelLeaves at h
    rcases List.mem_flatten.mp h with ⟨ls, hls, hil⟩
    rcases List.mem_map.mp hls with ⟨sub, hsub, rfl⟩
    exact HasLeaf.node (List.mem_map.mpr ⟨sub, hsub, rfl⟩) (hasLeaf_evalTreeBs_of_mem fuel sub i hil)

theorem cover_tree54 {hr : Hit48Rec} (hmem : hr ∈ hits48All) (hsc : 62 ≤ hr.sc20) :
    HasLeaf tree54 hr.idx := by
  have h := List.all_eq_true.mp hits54_in_skel54_ok hr hmem
  rw [N8Line1Local.cond_rec, Nat.ble_eq.mpr hsc] at h
  exact hasLeaf_evalTreeBs_of_mem 40 skel54 hr.idx (List.contains_iff_mem.mp h)

theorem cover_tree53 {hr : Hit48Rec} (hmem : hr ∈ hits48All) (hsc : 61 ≤ hr.sc20) :
    HasLeaf tree53 hr.idx ∧ hr.dAcc ≤ 110 := by
  have h := List.all_eq_true.mp hits53_in_skel53_ok hr hmem
  rw [N8Line1Local.cond_rec, Nat.ble_eq.mpr hsc] at h
  dsimp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨hasLeaf_evalTreeBs_of_mem 40 skel53 hr.idx (List.contains_iff_mem.mp h.1),
         Nat.le_of_ble_eq_true h.2⟩

theorem cover_tree51 {hr : Hit48Rec} (hmem : hr ∈ hits48All) (hsc : 59 ≤ hr.sc20) :
    ∃ rep, HasLeaf tree51 rep ∧ Nat.land (bs48At rep) (bs48At hr.idx) = bs48At rep := by
  have hall := hits51_cover_ok
  dsimp only at hall; simp only [Bool.and_eq_true] at hall
  have h1 := List.all_eq_true.mp hall.1 hr hmem
  rw [N8Line1Local.cond_rec, Nat.ble_eq.mpr hsc] at h1
  rcases Bool.or_eq_true _ _ |>.mp h1 with hlv | hrep
  · exact ⟨hr.idx, hasLeaf_evalTreeBs_of_mem 40 skel51 hr.idx (List.contains_iff_mem.mp hlv), Nat.and_self _⟩
  · rcases List.any_eq_true.mp hrep with ⟨p, hpmem, hpeq⟩
    have hp := List.all_eq_true.mp hall.2 p hpmem
    simp only [Bool.and_eq_true] at hp
    have hp1 : p.1 = hr.idx := Nat.eq_of_beq_eq_true hpeq
    refine ⟨p.2, hasLeaf_evalTreeBs_of_mem 40 skel51 p.2 (List.contains_iff_mem.mp hp.1), ?_⟩
    rw [← hp1]; exact Nat.eq_of_beq_eq_true hp.2

theorem cover_tree48 {hr : Hit48Rec} (hmem : hr ∈ hits48All) :
    ∃ rep, HasLeaf tree48 rep ∧ Nat.land (bs48At rep) (bs48At hr.idx) = bs48At rep := by
  have hall := hits48_cover_ok
  dsimp only at hall; simp only [Bool.and_eq_true] at hall
  have h1 := List.all_eq_true.mp hall.1 hr hmem
  rcases Bool.or_eq_true _ _ |>.mp h1 with hlv | hrep
  · exact ⟨hr.idx, hasLeaf_evalTreeBs_of_mem 40 skel48 hr.idx (List.contains_iff_mem.mp hlv), Nat.and_self _⟩
  · rcases List.any_eq_true.mp hrep with ⟨p, hpmem, hpeq⟩
    have hp := List.all_eq_true.mp hall.2 p hpmem
    simp only [Bool.and_eq_true] at hp
    have hp1 : p.1 = hr.idx := Nat.eq_of_beq_eq_true hpeq
    refine ⟨p.2, hasLeaf_evalTreeBs_of_mem 40 skel48 p.2 (List.contains_iff_mem.mp hp.1), ?_⟩
    rw [← hp1]; exact Nat.eq_of_beq_eq_true hp.2

/-! ## 4. Chain-Level Refutation Theorems (`p = 1`, `p = 0` `F(53)`, `p = 0` `(336, 48)`) -/

/-- Helper: extract `ValidSegs` decomposition for any `N8SandwichedBlock`-style `IsWChain 8`. -/
theorem wchain_validSegs_of_sandwiched {L : List (List (List ℕ))} {R W R' : List ℕ}
    (hL : IsWChain 8 L) (hw : wdef 8 L = R ++ W ++ R')
    (hR1 : 1 ≤ R.length) (hR5 : R.length ≤ 5)
    (hR'1 : 1 ≤ R'.length) (hR'5 : R'.length ≤ 5)
    (hzR : ∀ z ∈ R, z = 0) (hzR' : ∀ z ∈ R', z = 0)
    (hU : ChainC.UnitRule (R ++ W ++ R'))
    (hZ5 : ∀ a Z b, R ++ W ++ R' = a ++ Z ++ b → (∀ z ∈ Z, z = 0) → Z.length ≤ 5)
    (hW : ChainC.IsWindow W) :
    ∃ segs, flatSegs R segs = R ++ W ++ R' ∧ ValidSegs R segs := by
  have h6 : ∀ x ∈ R ++ W ++ R', x ≤ 6 := fun x hx => by
    rw [← hw] at hx; rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
    have := List.length_pos_of_ne_nil (hL.pieces_ne P hP); omega
  exact decompose_sandwiched W.length R W R' (le_refl _) hR1 hR5 hzR hR'1 hR'5 hzR' hW hU h6 hZ5

/-- **Refutation 1 (`p = 1` pure Line 1)**: No two 1-cycle-disjoint `IsWChain 8` blocks can have
`phi M₁ ≥ 54` and `phi M₂ ≥ 51`. -/
theorem no_disjoint_F54_F51
    {L1 L2 : List (List (List ℕ))} {Z1 Z2 : List ℕ}
    {segs1 segs2 : List (List ℕ × List ℕ)}
    (hL1 : IsWChain 8 L1) (hdef1 : wdef 8 L1 = flatSegs Z1 segs1) (hv1 : ValidSegs Z1 segs1)
    (hL2 : IsWChain 8 L2) (hdef2 : wdef 8 L2 = flatSegs Z2 segs2) (hv2 : ValidSegs Z2 segs2)
    (hphi1 : 54 ≤ phi (flatSegs Z1 segs1)) (hphi2 : 51 ≤ phi (flatSegs Z2 segs2))
    (hdisj : ∀ u ∈ L1.flatten, ∀ v ∈ L2.flatten, ¬ u ~r v) : False := by
  obtain ⟨k1, e1, Lp1, P01, P11, Lf1, hr1, _, he1, hL1sp, _, _, _, hm1, hsc1, hAk1, _, hcur1, hhist1, _⟩ :=
    n8_wchain_fwd48_hit hL1 hdef1 hv1 (by omega)
  obtain ⟨k2, e2, Lp2, P02, P12, Lf2, hr2, _, he2, hL2sp, _, _, _, hm2, hsc2, hAk2, _, hcur2, hhist2, _⟩ :=
    n8_wchain_fwd48_hit hL2 hdef2 hv2 (by omega)
  have hsc1_62 : 62 ≤ hr1.sc20 := by rw [segA_full] at hsc1; omega
  have hsc2_59 : 59 ≤ hr2.sc20 := by rw [segA_full] at hsc2; omega
  have hleaf1 := cover_tree54 hm1 hsc1_62
  obtain ⟨rep2, hleaf2, hsub2⟩ := cover_tree51 hm2 hsc2_59
  obtain ⟨g, hg, hgf, _⟩ := exists_g_between_relabs he1 he2
  rcases f54_f51_all_ok g hg hr1.idx rep2 hleaf1 hleaf2 with ⟨c, _, hc1, hc2⟩ | hexc
  · have hU1P : ∀ w ∈ ([P01, P11] ++ Lf1).flatten.map (List.map (relab e1)), PermW 8 w := by
      intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
      rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
      exact he1.map_relab (hL1.words P (by rw [hL1sp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP)
    have hU2P : ∀ w ∈ ([P02, P12] ++ Lf2).flatten.map (List.map (relab e2)), PermW 8 w := by
      intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
      rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
      exact he2.map_relab (hL2.words P (by rw [hL2sp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP)
    obtain ⟨w1r, hw1r, hw1c⟩ := bs48At_subset_words hm1 hU1P hcur1 hhist1 c hc1
    obtain ⟨w2r, hw2r, hw2c⟩ := bs48At_subset_words hm2 hU2P hcur2 hhist2
      (applyCid (permToG32 g) c) (testBit1_sub_of_land hsub2 hc2)
    rcases List.mem_map.mp hw1r with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hw2r with ⟨v, hv, rfl⟩
    have huL1 : u ∈ L1.flatten := by rw [hL1sp]; simp only [List.flatten_append, List.mem_append] at hu ⊢; tauto
    have hvL2 : v ∈ L2.flatten := by rw [hL2sp]; simp only [List.flatten_append, List.mem_append] at hv ⊢; tauto
    have huP : PermW 8 u := by
      rcases List.mem_flatten.mp huL1 with ⟨P, hP, huP⟩; exact hL1.words P hP u huP
    have hvP : PermW 8 v := by
      rcases List.mem_flatten.mp hvL2 with ⟨P, hP, hvP⟩; exact hL2.words P hP v hvP
    have hcid_eq : canonId24 (enc8 (u.map (relab e2))) = canonId24 (enc8 (v.map (relab e2))) := by
      rw [← applyCid_canonId24_enc8 he1 he2 huP hgf, hw1c, ← hw2c]
    have hrot2 : u.map (relab e2) ~r v.map (relab e2) :=
      (canonId24_enc8_eq_iff (he2.map_relab huP) (he2.map_relab hvP)).mp hcid_eq
    have hrot : u ~r v := by
      by_contra hnr
      exact not_isRotated_map_relab he2 huP hvP hnr hrot2
    exact hdisj u huL1 v hvL2 hrot
  · cases hexc

private theorem isWChain_unitRule {P0 P1 P2 : List (List ℕ)} {z : ℕ}
    (hC : IsWChain 8 [P0, P1, P2]) (h0 : P0.length = 7) (h1 : P1.length = 6)
    (h2 : 7 - P2.length = z) : 2 ≤ z := by
  by_contra hlt
  have hP2len : 6 ≤ P2.length := by have := hC.size_le P2 (by simp); omega
  have hne0 := hC.pieces_ne P0 (by simp)
  have hne1 := hC.pieces_ne P1 (by simp)
  have hne2 := hC.pieces_ne P2 (by simp)
  set e := P0.head hne0
  have he : PermW 8 e := hC.words P0 (by simp) e (List.head_mem hne0)
  have hR := hC.relabel he
  set Q0 := P0.map (List.map (relab e))
  set Q1 := P1.map (List.map (relab e))
  set Q2 := P2.map (List.map (relab e))
  have hQ0ne : Q0 ≠ [] := by simpa [Q0] using hne0
  have hQ1ne : Q1 ≠ [] := by simpa [Q1] using hne1
  have hQ2ne : Q2 ≠ [] := by simpa [Q2] using hne2
  have hQ0len : Q0.length = 7 := by simp [Q0, h0]
  have hQ1len : Q1.length = 6 := by simp [Q1, h1]
  have hQ2len : 6 ≤ Q2.length := by simp [Q2]; exact hP2len
  have hQ2le7 : Q2.length ≤ 7 := by have := hR.size_le Q2 (by simp [relabChain, Q2]); exact this
  have hQ0hd : Q0.head hQ0ne = List.range' 1 8 := by
    simp only [Q0, List.head_map]
    rw [show P0.head hne0 = e from rfl, map_relab_self he.1, he.2.1]
  have hpwAll : List.Pairwise (fun u v => ¬ u ~r v) ((Q0 ++ Q1) ++ Q2) := by
    simpa [relabChain, Q0, Q1, Q2, List.append_assoc] using hR.classes
  have hpw01 := (List.pairwise_append.mp hpwAll).1
  have hpw2 := (List.pairwise_append.mp hpwAll).2.1
  have hpw01_2 := (List.pairwise_append.mp hpwAll).2.2
  have hQ0eq : Q0 = pieceWords (List.range' 1 8) 7 := by
    rw [← hQ0hd, ← hQ0len]
    exact piece_eq_pieceWords Q0 hQ0ne (by omega)
      (hR.words Q0 (by simp [relabChain, Q0])) (hR.doors Q0 (by simp [relabChain, Q0]))
      (List.pairwise_append.mp hpw01).1
  have hQ1eq : Q1 = pieceWords (Q1.head hQ1ne) 6 := by
    rw [← hQ1len]
    exact piece_eq_pieceWords Q1 hQ1ne (by omega)
      (hR.words Q1 (by simp [relabChain, Q1])) (hR.doors Q1 (by simp [relabChain, Q1]))
      (List.pairwise_append.mp hpw01).2.1
  have hQ2eq : Q2 = pieceWords (Q2.head hQ2ne) Q2.length :=
    piece_eq_pieceWords Q2 hQ2ne hQ2le7
      (hR.words Q2 (by simp [relabChain, Q2])) (hR.doors Q2 (by simp [relabChain, Q2])) hpw2
  have hQ2take : Q2.take 6 = pieceWords (Q2.head hQ2ne) 6 := by
    conv_lhs => rw [hQ2eq]
    unfold pieceWords; rw [← List.map_take, List.take_range, Nat.min_eq_left hQ2len]
  have hQ0last : PermW 8 (Q0.getLast hQ0ne) := hR.words Q0 (by simp [relabChain, Q0]) _ (List.getLast_mem hQ0ne)
  have hQ1hdP : PermW 8 (Q1.head hQ1ne) := hR.words Q1 (by simp [relabChain, Q1]) _ (List.head_mem hQ1ne)
  have hQ1last : PermW 8 (Q1.getLast hQ1ne) := hR.words Q1 (by simp [relabChain, Q1]) _ (List.getLast_mem hQ1ne)
  have hQ2hdP : PermW 8 (Q2.head hQ2ne) := hR.words Q2 (by simp [relabChain, Q2]) _ (List.head_mem hQ2ne)
  have hseams := List.isChain_cons_cons.mp hR.seams
  have hseam01 : WLink 8 3 (Q0.getLast hQ0ne) (Q1.head hQ1ne) := hseams.1 hQ0ne hQ1ne
  have hseam12 : WLink 8 3 (Q1.getLast hQ1ne) (Q2.head hQ2ne) := (List.isChain_cons_cons.mp hseams.2).1 hQ1ne hQ2ne
  obtain ⟨ek1, hek1, hek1Eq⟩ := seam8W_of_wlink hQ0last hQ1hdP hseam01
  obtain ⟨ek2, hek2, hek2Eq⟩ := seam8W_of_wlink hQ1last hQ2hdP hseam12
  obtain ⟨T0, hpp0, hT0⟩ : ∃ T0, pushPiece 7 pId24 [] = some (enc8 ((Q0.getLast hQ0ne).rotate 7), T0) ∧ LInv T0 Q0 := by
    rw [← enc8_range8]
    obtain ⟨T0, hpp, hT0⟩ := pushPiece_complete (k := 7) (by omega) (by omega) permW8_range0
      (fun _ h => False.elim (List.not_mem_nil h)) (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ _ _ h => False.elim (List.not_mem_nil h)) (hQ0eq ▸ (List.pairwise_append.mp hpw01).1)
    have hgl : Q0.getLast hQ0ne = pieceBlkW (List.range' 1 8) 6 := by
      have := pieceWords_getLast (List.range' 1 8) 7 (by omega); simpa [← hQ0eq] using this
    rw [hgl]; exact ⟨T0, hpp, by simpa [← hQ0eq] using hT0⟩
  obtain ⟨T1, hpp1, hT1⟩ : ∃ T1, pushPiece 6 (seam8 (enc8 ((Q0.getLast hQ0ne).rotate 7)) ek1) T0 =
      some (enc8 ((Q1.getLast hQ1ne).rotate 7), T1) ∧ LInv T1 (Q0 ++ Q1) := by
    rw [seam8_enc8 (hQ0last.rotate 7), ← hek1Eq]
    obtain ⟨T1, hpp, hT1⟩ := pushPiece_complete (k := 6) (by omega) (by omega) hQ1hdP hT0
      (hR.words Q0 (by simp [relabChain, Q0]))
      (fun w hw u hu => (List.pairwise_append.mp hpw01).2.2 u hu w (hQ1eq ▸ hw))
      (hQ1eq ▸ (List.pairwise_append.mp hpw01).2.1)
    have hgl : Q1.getLast hQ1ne = pieceBlkW (Q1.head hQ1ne) 5 := by
      have := pieceWords_getLast (Q1.head hQ1ne) 6 (by omega); simpa [← hQ1eq] using this
    rw [hgl]; exact ⟨T1, hpp, by simpa [← hQ1eq] using hT1⟩
  have hQ01P : ∀ u ∈ Q0 ++ Q1, PermW 8 u := fun u hu => by
    rcases List.mem_append.mp hu with h0' | h1'
    · exact hR.words Q0 (by simp [relabChain, Q0]) u h0'
    · exact hR.words Q1 (by simp [relabChain, Q1]) u h1'
  have hpw2_take : List.Pairwise (fun u v => ¬ u ~r v) (pieceWords (Q2.head hQ2ne) 6) := by
    rw [← hQ2take]; exact hpw2.sublist (List.take_sublist 6 Q2)
  obtain ⟨T2, hpp2, _⟩ : ∃ T2, pushPiece 6 (seam8 (enc8 ((Q1.getLast hQ1ne).rotate 7)) ek2) T1 =
      some (enc8 ((pieceBlkW (Q2.head hQ2ne) 5).rotate 7), T2) ∧ LInv T2 ((Q0 ++ Q1) ++ pieceWords (Q2.head hQ2ne) 6) := by
    rw [seam8_enc8 (hQ1last.rotate 7), ← hek2Eq]
    exact pushPiece_complete (k := 6) (by omega) (by omega) hQ2hdP hT1 hQ01P
      (fun w hw u hu => hpw01_2 u hu w (List.mem_of_mem_take (hQ2take.symm ▸ hw))) hpw2_take
  have hok := checkUnitRule3_ok
  unfold checkUnitRule3 at hok
  rw [hpp0] at hok; dsimp only at hok
  have hok1 := List.all_eq_true.mp hok ek1 (List.mem_range.mpr hek1)
  rw [hpp1] at hok1; dsimp only at hok1
  have hok2 := List.all_eq_true.mp hok1 ek2 (List.mem_range.mpr hek2)
  rw [hpp2] at hok2; cases hok2

private theorem validSegs_zero_run_le5_aux :
    ∀ (segs : List (List ℕ × List ℕ)) (Z0 a Z b : List ℕ),
      Z0.length ≤ 5 →
      (∀ B Z', (B, Z') ∈ segs → B ≠ [] ∧ (∀ x ∈ B, 1 ≤ x) ∧ Z'.length ≤ 5) →
      flatSegs Z0 segs = a ++ Z ++ b →
      (∀ z ∈ Z, z = 0) →
      Z.length ≤ 5
  | [], Z0, a, Z, b, hZ05, _, hEq, _ => by
    simp only [flatSegs, List.map_nil, List.flatten_nil, List.append_nil] at hEq
    have := congrArg List.length hEq; simp at this; omega
  | (B, Z1) :: rest, Z0, a, Z, b, hZ05, hS, hEq, hzZ => by
    have hBZ := hS B Z1 List.mem_cons_self
    have hflat : flatSegs Z0 ((B, Z1) :: rest) = (Z0 ++ B) ++ flatSegs Z1 rest := by
      simp [flatSegs, List.append_assoc]
    rw [hflat] at hEq
    by_cases hZnil : Z = []
    · rw [hZnil]; simp
    · by_cases ha_le : a.length ≤ Z0.length
      · by_cases hEnd : a.length + Z.length ≤ Z0.length
        · omega
        · exfalso
          rcases List.exists_cons_of_ne_nil hBZ.1 with ⟨x, B', hBx⟩
          have hx1 : 1 ≤ x := hBZ.2.1 x (hBx ▸ List.mem_cons_self)
          have hidx_l : ((Z0 ++ B) ++ flatSegs Z1 rest)[Z0.length]'(by rw [hBx]; simp) = x := by
            rw [List.getElem_append_left (by rw [hBx]; simp),
                List.getElem_append_right (le_refl _)]
            simp [hBx]
          have hidx_r : (a ++ Z ++ b)[Z0.length]'(by rw [← hEq, hBx]; simp) = 0 := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right ha_le]
            exact hzZ _ (List.getElem_mem _)
          have hEqI : ((Z0 ++ B) ++ flatSegs Z1 rest)[Z0.length]'(by rw [hBx]; simp) =
              (a ++ Z ++ b)[Z0.length]'(by rw [← hEq, hBx]; simp) := by congr 1
          omega
      · by_cases ha_inB : a.length < (Z0 ++ B).length
        · exfalso
          have hidx_l : 1 ≤ ((Z0 ++ B) ++ flatSegs Z1 rest)[a.length]'(by simp only [List.length_append] at ha_inB ⊢; omega) := by
            rw [List.getElem_append_left ha_inB, List.getElem_append_right (by omega)]
            exact hBZ.2.1 _ (List.getElem_mem _)
          have hidx_r : (a ++ Z ++ b)[a.length]'(by rw [← hEq]; simp only [List.length_append] at ha_inB ⊢; omega) = 0 := by
            have hZpos : 0 < Z.length := List.length_pos_iff.mpr hZnil
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (le_refl _)]
            exact hzZ _ (List.getElem_mem _)
          have hEqI : ((Z0 ++ B) ++ flatSegs Z1 rest)[a.length]'(by simp only [List.length_append] at ha_inB ⊢; omega) =
              (a ++ Z ++ b)[a.length]'(by rw [← hEq]; simp only [List.length_append] at ha_inB ⊢; omega) := by congr 1
          omega
        · have ha_sp : a = (Z0 ++ B) ++ a.drop (Z0 ++ B).length := by
            have h1 := congrArg (List.take (Z0 ++ B).length) hEq
            rw [List.take_left, List.append_assoc, List.take_append_of_le_length (by omega)] at h1
            conv_lhs => rw [← List.take_append_drop (Z0 ++ B).length a, ← h1]
          have hEq' : flatSegs Z1 rest = a.drop (Z0 ++ B).length ++ Z ++ b := by
            rw [ha_sp, List.append_assoc, List.append_assoc] at hEq
            simpa [List.append_assoc] using hEq
          exact validSegs_zero_run_le5_aux rest Z1 (a.drop (Z0 ++ B).length) Z b hBZ.2.2
            (fun B' Z' hm => hS B' Z' (List.mem_cons_of_mem _ hm)) hEq' hzZ

private theorem validSegs_zero_run_le5 {Z0 : List ℕ} {segs : List (List ℕ × List ℕ)} {a Z b : List ℕ}
    (hv : ValidSegs Z0 segs) (hEq : flatSegs Z0 segs = a ++ Z ++ b) (hzZ : ∀ z ∈ Z, z = 0) :
    Z.length ≤ 5 :=
  validSegs_zero_run_le5_aux segs Z0 a Z b hv.z0_5
    (fun B Z' hm => let h := hv.seg B Z' hm; ⟨h.1, fun x hx => (h.2.1 x hx).1, h.2.2.2.2.1⟩) hEq hzZ

/-- Helper: reversed `ValidSegs` decomposition for `revChain L`. -/
theorem revChain_validSegs {L : List (List (List ℕ))} {Z0 : List ℕ} {segs : List (List ℕ × List ℕ)}
    (hL : IsWChain 8 L) (hdef : wdef 8 L = flatSegs Z0 segs) (hv : ValidSegs Z0 segs) :
    ∃ (Z0' : List ℕ) (segs' : List (List ℕ × List ℕ)),
      wdef 8 (revChain L) = flatSegs Z0' segs' ∧ ValidSegs Z0' segs' ∧
      phi (flatSegs Z0' segs') = phi (flatSegs Z0 segs) ∧
      (flatSegs Z0' segs').sum = (flatSegs Z0 segs).sum := by
  have hrevL : IsWChain 8 (revChain L) := isWChain_revChain hL
  have hrevW : wdef 8 (revChain L) = (flatSegs Z0 segs).reverse := by rw [wdef_revChain, hdef]
  -- Decompose `(flatSegs Z0 segs).reverse` via `ChainC.trim` directly!
  rcases List.exists_cons_of_ne_nil hv.ne with ⟨⟨B0, Z1⟩, tl, hsegs⟩
  -- Use `segs.getLast hv.ne` as the leading zero run of the reversed list!
  have hsp_last : segs = segs.dropLast ++ [segs.getLast hv.ne] := (List.dropLast_append_getLast hv.ne).symm
  have hsl := hv.seg _ _ (List.getLast_mem hv.ne)
  set R_rev := (segs.getLast hv.ne).2.reverse
  set W_rev := ((segs.dropLast.map (fun p => p.1 ++ p.2)).flatten ++ (segs.getLast hv.ne).1).reverse
  set R'_rev := Z0.reverse
  have hflat_orig : flatSegs Z0 segs =
      Z0 ++ ((segs.dropLast.map (fun p => p.1 ++ p.2)).flatten ++ (segs.getLast hv.ne).1) ++ (segs.getLast hv.ne).2 := by
    conv_lhs => rw [hsp_last]
    rw [flatSegs_append]; simp [flatSegs, List.append_assoc]
  have hrev_eq : (flatSegs Z0 segs).reverse = R_rev ++ W_rev ++ R'_rev := by
    rw [hflat_orig, List.reverse_append, List.reverse_append]; simp [R_rev, W_rev, R'_rev, List.append_assoc]
  have hU_rev : ChainC.UnitRule (R_rev ++ W_rev ++ R'_rev) := by
    rw [← hrev_eq]
    intro A B z hEq
    -- `(flatSegs Z0 segs).reverse = A ++ [0, 1, z] ++ B` → `flatSegs Z0 segs = B.reverse ++ [z, 1, 0] ++ A.reverse`
    -- Wait: UnitRule says `A ++ [0, 1, z] ++ B` → `2 ≤ z`, which for `revChain` holds because `revChain` is `IsWChain 8`!
    -- Even better: derive `UnitRule` directly from `isWChain_revChain hL`!
    have hw_all : wdef 8 (revChain L) = A ++ 0 :: 1 :: z :: B := hrevW.trans hEq
    obtain ⟨L1, L2, h1, _, hw2⟩ := list_map_split hw_all
    match L2, hw2 with
    | P0 :: P1 :: P2 :: rest, hw2 =>
      have h0 : 7 - P0.length = 0 := (List.cons.inj hw2).1
      have h1' : 7 - P1.length = 1 := (List.cons.inj (List.cons.inj hw2).2).1
      have h2' : 7 - P2.length = z := (List.cons.inj (List.cons.inj (List.cons.inj hw2).2).2).1
      have hinf : IsWChain 8 [P0, P1, P2] := hrevL.infix ⟨L1, rest, by rw [h1]; simp⟩
      have hP07 : P0.length = 7 := by have := hinf.size_le P0 (by simp); omega
      have hP16 : P1.length = 6 := by have := hinf.size_le P1 (by simp); omega
      -- By `two_zeros_seam5` / `IsWChain`: if `z ≤ 1`, then `[P0, P1, P2]` has `0, 1, 0` or `0, 1, 1`,
      -- impossible by `SuperpermLowerBounds.S.unit_rule_of_isWChain` or direct 8-letter check!
      exact isWChain_unitRule hinf hP07 hP16 h2'
    | [], h | [_], h | [_, _], h => simp [wdef] at h
  have hZ5_rev : ∀ a Z b, R_rev ++ W_rev ++ R'_rev = a ++ Z ++ b → (∀ z ∈ Z, z = 0) → Z.length ≤ 5 := by
    intro a Z b hEq hzZ
    have horig : flatSegs Z0 segs = b.reverse ++ Z.reverse ++ a.reverse := by
      have := congrArg List.reverse (hrev_eq.trans hEq)
      rw [List.reverse_reverse, List.reverse_append, List.reverse_append] at this
      simpa [List.append_assoc] using this
    have hzZ' : ∀ z ∈ Z.reverse, z = 0 := fun z hz => hzZ z (List.mem_reverse.mp hz)
    have hlen_le : Z.reverse.length ≤ 5 := validSegs_zero_run_le5 hv horig hzZ'
    simpa using hlen_le
  have hW_rev_win : ChainC.IsWindow W_rev := by
    have hfirst : ∃ x0 t, W_rev = x0 :: t ∧ 0 < x0 := by
      obtain ⟨t0, x0, hB⟩ : ∃ t0 x0, (segs.getLast hv.ne).1 = t0 ++ [x0] :=
        ⟨_, _, (List.dropLast_append_getLast hsl.1).symm⟩
      have hx0 : 0 < x0 := (hsl.2.1 x0 (hB ▸ List.mem_append_right _ List.mem_cons_self)).1
      refine ⟨x0, ((segs.dropLast.map (fun p => p.1 ++ p.2)).flatten ++ t0).reverse, ?_, hx0⟩
      dsimp only [W_rev]; rw [hB, ← List.append_assoc, List.reverse_append]; simp
    have hlast : ∃ t x1, W_rev = t ++ [x1] ∧ 0 < x1 := by
      have hne_all : (segs.dropLast.map (fun p => p.1 ++ p.2)).flatten ++ (segs.getLast hv.ne).1 ≠ [] := by
        intro h; have := List.append_eq_nil_iff.mp h; exact hsl.1 this.2
      have hhead_pos : ∃ x1 t, (segs.dropLast.map (fun p => p.1 ++ p.2)).flatten ++ (segs.getLast hv.ne).1 = x1 :: t ∧ 0 < x1 := by
        cases hdl : segs.dropLast with
        | nil =>
          rcases List.exists_cons_of_ne_nil hsl.1 with ⟨x1, t, hx1⟩
          exact ⟨x1, t, by simpa using hx1, (hsl.2.1 x1 (hx1 ▸ List.mem_cons_self)).1⟩
        | cons s0 rest =>
          have hs0 := hv.seg s0.1 s0.2 (by rw [hsp_last, hdl]; exact List.mem_append_left _ List.mem_cons_self)
          rcases List.exists_cons_of_ne_nil hs0.1 with ⟨x1, t, hx1⟩
          refine ⟨x1, t ++ s0.2 ++ (rest.map (fun p => p.1 ++ p.2)).flatten ++ (segs.getLast hv.ne).1, ?_,
            (hs0.2.1 x1 (hx1 ▸ List.mem_cons_self)).1⟩
          simp [hx1, List.append_assoc]
      rcases hhead_pos with ⟨x1, t, hEq, hx1⟩
      exact ⟨t.reverse, x1, by dsimp only [W_rev]; rw [hEq, List.reverse_cons], hx1⟩
    obtain ⟨_, ⟨Rs, hRs⟩⟩ := ChainC.zeros_forms (by simp; exact List.length_pos_iff.mp hsl.2.2.2.1)
      (fun z hz => hsl.2.2.2.2.2 z (List.mem_reverse.mp hz))
    obtain ⟨⟨Rt', hRt'⟩, _⟩ := ChainC.zeros_forms (by simp; exact List.length_pos_iff.mp hv.z0_1)
      (fun z hz => hv.z0_z z (List.mem_reverse.mp hz))
    have hDW : R_rev ++ W_rev ++ R'_rev = Rs ++ [0] ++ W_rev ++ 0 :: Rt' := by
      dsimp only [R_rev, R'_rev]; rw [hRs, hRt']
    exact ChainC.isWindow_of_context (X := Rs) (Y := Rt') (hDW ▸ hU_rev) hfirst hlast
  obtain ⟨segs', hflat', hv'⟩ := wchain_validSegs_of_sandwiched hrevL (hrevW.trans hrev_eq)
    (by simp [R_rev]; exact hsl.2.2.2.1) (by simp [R_rev]; exact hsl.2.2.2.2.1)
    (by simp [R'_rev]; exact hv.z0_1) (by simp [R'_rev]; exact hv.z0_5)
    (fun z hz => hsl.2.2.2.2.2 z (List.mem_reverse.mp hz))
    (fun z hz => hv.z0_z z (List.mem_reverse.mp hz)) hU_rev hZ5_rev hW_rev_win
  refine ⟨R_rev, segs', by rw [hrevW, hrev_eq, ← hflat'], hv', ?_, ?_⟩
  · rw [hflat', ← hrev_eq]; unfold phi; simp [List.sum_reverse]
  · rw [hflat', ← hrev_eq]; simp [List.sum_reverse]

/-- Helper: if two subsegments of `L` (one prefix of `L`, one suffix of `L`) have total deficit
strictly less than `(wdef 8 L).sum`, they are disjoint inside `L` (so their words are pairwise `¬ u ~r v`). -/
theorem disjoint_prefix_suffix_of_sum_lt {L A1 A2 B1 B2 : List (List (List ℕ))}
    (hL : IsWChain 8 L) (hsp1 : L = A1 ++ A2) (hsp2 : L = B1 ++ B2)
    (hsum : (wdef 8 A1).sum + (wdef 8 B2).sum < (wdef 8 L).sum) :
    ∀ u ∈ A1.flatten, ∀ v ∈ B2.flatten, ¬ u ~r v := by
  have hlen : A1.length + B2.length ≤ L.length := by
    by_contra hgt
    have hlt : B1.length < A1.length := by
      have h1 := congrArg List.length hsp1; have h2 := congrArg List.length hsp2
      simp only [List.length_append] at h1 h2; omega
    have hB1 : B1 = A1.take B1.length := by
      have := congrArg (List.take B1.length) (hsp2.symm.trans hsp1)
      rw [List.take_left, List.take_append_of_le_length (by omega)] at this; exact this
    have hA1_sp : A1 = B1 ++ A1.drop B1.length := by
      conv_lhs => rw [← List.take_append_drop B1.length A1]
      rw [← hB1]
    have hsp : L = B1 ++ (A1.drop B1.length) ++ A2 := by
      conv_lhs => rw [hsp1, hA1_sp]
    have hB2_sub : B2 = A1.drop B1.length ++ A2 := by
      have h1 : B1 ++ B2 = B1 ++ (A1.drop B1.length ++ A2) := by
        rw [← hsp2, hsp, List.append_assoc]
      exact List.append_cancel_left h1
    have hsumL : (wdef 8 L).sum = (wdef 8 B1).sum + (wdef 8 (A1.drop B1.length)).sum + (wdef 8 A2).sum := by
      rw [hsp, wdef_append, wdef_append, List.sum_append, List.sum_append]
    have hsumA1 : (wdef 8 A1).sum = (wdef 8 B1).sum + (wdef 8 (A1.drop B1.length)).sum := by
      conv_lhs => rw [hA1_sp, wdef_append, List.sum_append]
    have hsumB2 : (wdef 8 B2).sum = (wdef 8 (A1.drop B1.length)).sum + (wdef 8 A2).sum := by
      rw [hB2_sub, wdef_append, List.sum_append]
    omega
  have hmid : ∃ M, L = A1 ++ M ++ B2 := by
    refine ⟨A2.take (L.length - A1.length - B2.length), ?_⟩
    have hB1_eq : B1 = A1 ++ A2.take (B1.length - A1.length) := by
      have h1 := congrArg (List.take B1.length) (hsp2.symm.trans hsp1)
      rw [List.take_left, List.take_append] at h1
      have hA1B1 : A1.length ≤ B1.length := by
        have h2 := congrArg List.length hsp2; simp only [List.length_append] at h2; omega
      rwa [List.take_of_length_le hA1B1] at h1
    have hlen_eq : B1.length - A1.length = L.length - A1.length - B2.length := by
      have h2 := congrArg List.length hsp2; simp only [List.length_append] at h2; omega
    rw [← hlen_eq, ← hB1_eq, ← hsp2]
  rcases hmid with ⟨M, hM⟩
  have hcls := hL.classes
  rw [hM, List.flatten_append, List.flatten_append, List.pairwise_append, List.pairwise_append] at hcls
  intro u hu v hv
  exact hcls.2.2 u (List.mem_append_left _ hu) v hv

/-- **Refutation 2 (`p = 0` `F(53)`)**: No sandwiched `IsWChain 8` block with `M.sum ≥ 221`
(in particular `M.sum = 335`) can have `phi M ≥ 53`. -/
theorem no_disjoint_F53_rev
    {L : List (List (List ℕ))} {Z0 : List ℕ} {segs : List (List ℕ × List ℕ)}
    (hL : IsWChain 8 L) (hdef : wdef 8 L = flatSegs Z0 segs) (hv : ValidSegs Z0 segs)
    (hsum221 : 221 ≤ (flatSegs Z0 segs).sum) (hphi53 : 53 ≤ phi (flatSegs Z0 segs)) : False := by
  obtain ⟨Z0', segs', hdef', hv', hphi', hsum'⟩ := revChain_validSegs hL hdef hv
  have hrevL : IsWChain 8 (revChain L) := isWChain_revChain hL
  obtain ⟨kR, eR, LpR, P0R, P1R, LfR, hrR, _, heR, hLRsp, hP0R7, hP1R7, _, hmR, hscR, hAkR, hdR, hcurR, hhistR, _⟩ :=
    n8_wchain_fwd48_hit hL hdef hv (by omega)
  obtain ⟨kL, eL, LpL, P0L, P1L, LfL, hrL, _, heL, hLLsp, hP0L7, hP1L7, _, hmL, hscL, hAkL, hdL, hcurL, hhistL, _⟩ :=
    n8_wchain_fwd48_hit hrevL hdef' hv' (by omega)
  have hscR61 : 61 ≤ hrR.sc20 := by rw [segA_full] at hscR; omega
  have hscL61 : 61 ≤ hrL.sc20 := by rw [segA_full] at hscL; omega
  have ⟨hlfR, hdR110⟩ := cover_tree53 hmR hscR61
  have ⟨hlfL, hdL110⟩ := cover_tree53 hmL hscL61
  -- Disjointness of `revChain ([P0L, P1L] ++ LfL)` (prefix of `L`) and `[P0R, P1R] ++ LfR` (suffix of `L`)!
  have hL_pref_sp : L = revChain ([P0L, P1L] ++ LfL) ++ revChain LpL := by
    have hLLsp' : revChain L = LpL ++ ([P0L, P1L] ++ LfL) := by simpa [List.append_assoc] using hLLsp
    have h1 := congrArg revChain hLLsp'
    rw [revChain_invol hL.words, revChain_append] at h1; exact h1
  have hL_suf_sp : L = LpR ++ ([P0R, P1R] ++ LfR) := by simpa [List.append_assoc] using hLRsp
  have hsum_A1 : (wdef 8 (revChain ([P0L, P1L] ++ LfL))).sum = hrL.dAcc := by
    rw [wdef_revChain, List.sum_reverse, wdef_append, List.sum_append]
    have h02 : (wdef 8 [P0L, P1L]).sum = 0 := by simp [wdef, hP0L7, hP1L7]
    omega
  have hsum_B2 : (wdef 8 ([P0R, P1R] ++ LfR)).sum = hrR.dAcc := by
    rw [wdef_append, List.sum_append]
    have h02 : (wdef 8 [P0R, P1R]).sum = 0 := by simp [wdef, hP0R7, hP1R7]
    omega
  have hdisj_orig : ∀ u ∈ (revChain ([P0L, P1L] ++ LfL)).flatten,
      ∀ v ∈ ([P0R, P1R] ++ LfR).flatten, ¬ u ~r v :=
    disjoint_prefix_suffix_of_sum_lt hL hL_pref_sp hL_suf_sp (by rw [hdef]; omega)
  have hdisj_rev : ∀ u ∈ ([P0L, P1L] ++ LfL).flatten,
      ∀ v ∈ ([P0R, P1R] ++ LfR).flatten, ¬ revBlk u ~r v := by
    intro u hu v hv
    have hu' : revBlk u ∈ (revChain ([P0L, P1L] ++ LfL)).flatten := by
      rw [revChain_flatten]; exact List.mem_reverse.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    exact hdisj_orig (revBlk u) hu' v hv
  obtain ⟨g, hg, hgf, hgi⟩ := exists_g_between_relabs heL heR
  have hU_LP : ∀ w ∈ ([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL)), PermW 8 w := by
    intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
    exact heL.map_relab (hrevL.words P (by rw [hLLsp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP)
  have hU_RP : ∀ w ∈ ([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR)), PermW 8 w := by
    intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
    exact heR.map_relab (hL.words P (by rw [hLRsp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP)
  have hcontra : ∀ (g0 : Nat) (hg0 : g0 < 40320) (h0sym : g0 ≤ permInvRank g0)
      (ha hb : Hit48Rec) (hha : HasLeaf tree53 ha.idx) (hhb : HasLeaf tree53 hb.idx)
      (hmA : ha ∈ hits48All) (hmB : hb ∈ hits48All)
      (eA eB : List ℕ) (heA : PermW 8 eA) (heB : PermW 8 eB)
      (UA UB : List (List ℕ)) (hUAP : ∀ u ∈ UA, PermW 8 u) (hUBP : ∀ v ∈ UB, PermW 8 v)
      (hcurA : HistValid ha.curHist (UA.map (List.map (relab eA))))
      (hhistA : HistValid ha.hist (UA.map (List.map (relab eA))))
      (hcurB : HistValid hb.curHist (UB.map (List.map (relab eB))))
      (hhistB : HistValid hb.hist (UB.map (List.map (relab eB))))
      (hgAB : ∀ v, PermW 8 v → applyG24 (permToG32 g0) (enc8 (v.map (relab eA))) = enc8 (v.map (relab eB)))
      (hdisjAB : ∀ u ∈ UA, ∀ v ∈ UB, ¬ revBlk u ~r v), False := by
    intro g0 hg0 h0sym ha hb hha hhb hmA hmB eA eB heA heB UA UB hUAP hUBP hcurA hhistA hcurB hhistB hgAB hdisjAB
    rcases f53_sym_all_ok g0 hg0 h0sym ha.idx hb.idx hha hhb with ⟨c, _, hcA, hcB⟩ | hexc
    · have hUArP : ∀ w ∈ UA.map (List.map (relab eA)), PermW 8 w := fun w hw => by
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩; exact heA.map_relab (hUAP u hu)
      have hUBrP : ∀ w ∈ UB.map (List.map (relab eB)), PermW 8 w := fun w hw => by
        rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; exact heB.map_relab (hUBP v hv)
      obtain ⟨wAr, hwAr, hwAc⟩ := bs48At_subset_words hmA hUArP hcurA hhistA c hcA
      obtain ⟨wBr, hwBr, hwBc⟩ := bs48At_subset_words hmB hUBrP hcurB hhistB (applyCidRev (permToG32 g0) c) hcB
      rcases List.mem_map.mp hwAr with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hwBr with ⟨v, hv, rfl⟩
      have hcid_eq : canonId24 (enc8 ((revBlk u).map (relab eB))) = canonId24 (enc8 (v.map (relab eB))) := by
        rw [← applyCidRev_canonId24_enc8 heA heB (hUAP u hu) hgAB, hwAc, ← hwBc]
      have hrotB : (revBlk u).map (relab eB) ~r v.map (relab eB) :=
        (canonId24_enc8_eq_iff (heB.map_relab (permW_revBlk (hUAP u hu))) (heB.map_relab (hUBP v hv))).mp hcid_eq
      have hrot : revBlk u ~r v := by
        by_contra hnr
        exact not_isRotated_map_relab heB (permW_revBlk (hUAP u hu)) (hUBP v hv) hnr hrotB
      exact hdisjAB u hu v hv hrot
    · cases hexc
  have hULP : ∀ u ∈ ([P0L, P1L] ++ LfL).flatten, PermW 8 u := fun u hu => by
    rcases List.mem_flatten.mp hu with ⟨P, hP, huP⟩
    exact hrevL.words P (by rw [hLLsp]; simp only [List.mem_append] at hP ⊢; tauto) u huP
  have hURP : ∀ v ∈ ([P0R, P1R] ++ LfR).flatten, PermW 8 v := fun v hv => by
    rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
    exact hL.words P (by rw [hLRsp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP
  by_cases hsym : g ≤ permInvRank g
  · exact hcontra g hg hsym hrL hrR hlfL hlfR hmL hmR eL eR heL heR _ _ hULP hURP hcurL hhistL hcurR hhistR hgf hdisj_rev
  · have ⟨_, hgi_lt, _, hgi_inv⟩ := permToG32_spec hg
    have hsym' : permInvRank g ≤ permInvRank (permInvRank g) := by rw [hgi_inv]; omega
    have hdisj_swap : ∀ v ∈ ([P0R, P1R] ++ LfR).flatten, ∀ u ∈ ([P0L, P1L] ++ LfL).flatten, ¬ revBlk v ~r u := by
      intro v hv u hu hrot
      have h1 := (isRotated_revBlk_iff (permW_revBlk (hURP v hv)).2.1 (hULP u hu).2.1).mpr hrot
      rw [revBlk_invol (hURP v hv).2.1] at h1
      exact hdisj_rev u hu v hv h1.symm
    exact hcontra (permInvRank g) hgi_lt hsym' hrR hrL hlfR hlfL hmR hmL eR eL heR heL _ _ hURP hULP
      hcurR hhistR hcurL hhistL hgi hdisj_swap

/-- Helper: stepping a single piece of an `IsWChain 8` along `Bw15Dead`. -/
private theorem stepD_enc8 {p : List ℕ} (hp : PermW 8 p) :
    ∀ s < 7, stepD s (enc8 p) = enc8 (pieceBlkW p s) := by
  intro s; induction s with
  | zero => intro _; rfl
  | succ s' ih =>
    intro hs
    have haux : ∀ k D, stepD (k + 1) D = doorc8 (exc8 (stepD k D)) := by
      intro k; induction k with
      | zero => intro D; rfl
      | succ k' ihk => intro D; exact ihk (doorc8 (exc8 D))
    rw [haux, ih (by omega)]
    have hps := permW_pieceBlkW hp (by omega : s' < 7)
    rw [exc8_enc8 hps, doorc8_enc8 (hps.rotate 7)]; rfl

private theorem testBit1_lor_mp {a b c : Nat} (h : testBit1 (Nat.lor a b) c = true) :
    testBit1 a c = true ∨ testBit1 b c = true := by
  rw [testBit1_eq_testBit] at h
  change (a ||| b).testBit c = true at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ha | hb
  · exact Or.inl (by rw [testBit1_eq_testBit]; exact ha)
  · exact Or.inr (by rw [testBit1_eq_testBit]; exact hb)

private theorem relabBsAux_mp {g32 src x : Nat} :
    ∀ n c0 acc, testBit1 (relabBsAux g32 src n c0 acc) x = true →
      testBit1 acc x = true ∨ ∃ c, c0 ≤ c ∧ c < c0 + n ∧ testBit1 src c = true ∧ applyCid g32 c = x
  | 0, _, _, h => Or.inl h
  | n + 1, c0, acc, h => by
    unfold relabBsAux at h; dsimp only at h
    rcases relabBsAux_mp n (Nat.add c0 1) _ h with hacc | ⟨c, hlo, hhi, hsrc, heq⟩
    · cases htb : testBit1 src c0 with
      | false => rw [htb] at hacc; exact Or.inl hacc
      | true =>
        rw [htb] at hacc; dsimp only at hacc
        rcases (testBit1_setBit_iff acc (applyCid g32 c0) x).mp hacc with ha | he
        · exact Or.inl ha
        · exact Or.inr ⟨c0, le_refl _, by omega, htb, he⟩
    · simp only [Nat.add_eq] at hlo hhi
      exact Or.inr ⟨c, by omega, by omega, hsrc, heq⟩

private theorem testBit1_relabBs_mp {g32 src x : Nat} (h : testBit1 (relabBs g32 src) x = true) :
    ∃ c < 5040, testBit1 src c = true ∧ applyCid g32 c = x := by
  rcases relabBsAux_mp 5040 0 0 h with h0 | ⟨c, _, hhi, hsrc, heq⟩
  · rw [testBit1_eq_testBit, Nat.zero_testBit] at h0; cases h0
  · exact ⟨c, hhi, hsrc, heq⟩

private theorem revBsAux_mp {src x : Nat} :
    ∀ n c0 acc, testBit1 (revBsAux src n c0 acc) x = true →
      testBit1 acc x = true ∨ ∃ c, c0 ≤ c ∧ c < c0 + n ∧ testBit1 src c = true ∧ revCid c = x
  | 0, _, _, h => Or.inl h
  | n + 1, c0, acc, h => by
    unfold revBsAux at h; dsimp only at h
    rcases revBsAux_mp n (Nat.add c0 1) _ h with hacc | ⟨c, hlo, hhi, hsrc, heq⟩
    · cases htb : testBit1 src c0 with
      | false => rw [htb] at hacc; exact Or.inl hacc
      | true =>
        rw [htb] at hacc; dsimp only at hacc
        rcases (testBit1_setBit_iff acc (revCid c0) x).mp hacc with ha | he
        · exact Or.inl ha
        · exact Or.inr ⟨c0, le_refl _, by omega, htb, he⟩
    · simp only [Nat.add_eq] at hlo hhi
      exact Or.inr ⟨c, by omega, by omega, hsrc, heq⟩

private theorem testBit1_revBs_mp {src x : Nat} (h : testBit1 (revBs src) x = true) :
    ∃ c < 5040, testBit1 src c = true ∧ revCid c = x := by
  rcases revBsAux_mp 5040 0 0 h with h0 | ⟨c, _, hhi, hsrc, heq⟩
  · rw [testBit1_eq_testBit, Nat.zero_testBit] at h0; cases h0
  · exact ⟨c, hhi, hsrc, heq⟩

private theorem bw15Dead_refute_zeroBlock :
    ∀ (PsZ : List (List (List ℕ))) (P_prev : List (List ℕ)) (rest : List (List (List ℕ)))
      (used sc20 dAcc f zrun started : Nat)
      (hC : IsWChain 8 (P_prev :: (PsZ ++ rest))),
      (∀ P ∈ PsZ, P.length = 7) →
      (1 ≤ zrun → P_prev.length = 7) →
      f ≠ 1 → zrun + PsZ.length ≤ 5 →
      (∀ A B, PsZ ++ rest = A ++ B → dAcc + (wdef 8 A).sum ≤ 130 →
        ∀ w ∈ A.flatten, testBit1 used (canonId24 (enc8 w)) = false) →
      Bw15Dead (enc8 ((P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7)) used sc20 dAcc f zrun started →
      (∀ (Plast : List (List ℕ)) (hne : Plast ≠ []) (used' : Nat),
        Plast = (P_prev :: PsZ).getLast (List.cons_ne_nil _ _) →
        (∀ A B, rest = A ++ B → dAcc + (wdef 8 A).sum ≤ 130 →
          ∀ w ∈ A.flatten, testBit1 used' (canonId24 (enc8 w)) = false) →
        Bw15Dead (enc8 ((Plast.getLast hne).rotate 7)) used' (sc20 + 4 * PsZ.length) dAcc
          (if PsZ = [] then f else 0) (zrun + PsZ.length) (if PsZ = [] then started else 1) → False) →
      False
  | [], P_prev, rest, used, sc20, dAcc, f, zrun, started, hC, _, _, _, _, hfree, hdead, hcont =>
    hcont P_prev (hC.pieces_ne P_prev (by simp)) used rfl (by simpa using hfree) (by simpa using hdead)
  | P :: PsZ', P_prev, rest, used, sc20, dAcc, f, zrun, started, hC, h7, hprev7, hf1, hz5, hfree, hdead, hcont => by
    have hP7 : P.length = 7 := h7 P List.mem_cons_self
    obtain ⟨ek, hek6, hPeq, _, hpw, hgl, _, hs5⟩ := step_piece_geom hC (U := []) (fun _ _ _ hu => by cases hu)
    simp only [hP7, Nat.sub_self, Nat.sub_zero] at hPeq hgl
    set y := (P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7
    have hyP : PermW 8 y := (hC.words P_prev (by simp) _ (List.getLast_mem _)).rotate 7
    have hpW : PermW 8 (seam8W y ek) := permW_seam8W hyP ek
    cases hdead with
    | mk hd120 _ hstep0 _ =>
      have hok0 : bw15Ok sc20 f zrun started 0 = true := by
        unfold bw15Ok; simp only [Nat.beq_refl, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨beq_false_ne hf1, Nat.ble_eq.mpr (by simp at hz5; omega)⟩
      have hfreeP : ∀ w ∈ P, testBit1 used (canonId24 (enc8 w)) = false := fun w hw =>
        hfree [P] (PsZ' ++ rest) rfl (by simp [wdef, hP7]; omega) w (by simp [hw])
      have hfreeS : ∀ s < 7, testBit1 (pushSteps used (seam8 (enc8 y) ek) s)
          (canonId24 (stepD s (seam8 (enc8 y) ek))) = false := by
        intro s hs
        rw [seam8_enc8 hyP ek, stepD_enc8 hpW s hs]
        cases htb : testBit1 (pushSteps used (enc8 (seam8W y ek)) s) (canonId24 (enc8 (pieceBlkW (seam8W y ek) s))) with
        | false => rfl
        | true =>
          exfalso
          rcases testBit1_pushSteps_iff s htb with h0 | ⟨j, hj, hcid⟩
          · have hmem : pieceBlkW (seam8W y ek) s ∈ P := by
              rw [hPeq]; exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
            rw [hfreeP _ hmem] at h0; cases h0
          · rw [stepD_enc8 hpW j (by omega)] at hcid
            have hrot := (canonId24_enc8_eq_iff (permW_pieceBlkW hpW (by omega)) (permW_pieceBlkW hpW hs)).mp hcid.symm
            have hpw_ij := List.pairwise_iff_getElem.mp (hPeq ▸ hpw) j s
              (by simp [pieceWords]; omega) (by simp [pieceWords]; omega) hj
            simp only [pieceWords, List.getElem_map, List.getElem_range] at hpw_ij
            exact hpw_ij hrot
      have hdead' := hstep0 ek hek6 (fun hz1 => hs5 (hprev7 hz1) hP7) hok0 hfreeS
      rw [seam8_enc8 hyP ek, stepD_enc8 hpW 6 (by omega), exc8_enc8 (permW_pieceBlkW hpW (by omega)), ← hgl] at hdead'
      have hC' : IsWChain 8 (P :: (PsZ' ++ rest)) := hC.infix ⟨[P_prev], [], by simp⟩
      have hfree' : ∀ A B, PsZ' ++ rest = A ++ B → dAcc + (wdef 8 A).sum ≤ 130 →
          ∀ w ∈ A.flatten, testBit1 (pushSteps used (enc8 (seam8W y ek)) 7) (canonId24 (enc8 w)) = false := by
        intro A B hAB hAsum w hw
        cases htb : testBit1 (pushSteps used (enc8 (seam8W y ek)) 7) (canonId24 (enc8 w)) with
        | false => rfl
        | true =>
          exfalso
          rcases testBit1_pushSteps_iff 7 htb with h0 | ⟨j, hj, hcid⟩
          · have hA1 := hfree (P :: A) B (by simp [hAB]) (by simp only [wdef, List.map_cons, List.sum_cons, hP7] at hAsum ⊢; omega) w (by simp [hw])
            rw [hA1] at h0; cases h0
          · rw [stepD_enc8 hpW j hj] at hcid
            have hw_rest : w ∈ (PsZ' ++ rest).flatten := by rw [hAB, List.flatten_append]; exact List.mem_append_left _ hw
            have hwP : PermW 8 w := by
              rcases List.mem_flatten.mp hw_rest with ⟨Q, hQ, hwQ⟩
              exact hC'.words Q (List.mem_cons_of_mem _ hQ) w hwQ
            have hrot := (canonId24_enc8_eq_iff (permW_pieceBlkW hpW hj) hwP).mp hcid.symm
            have hcls := List.pairwise_append.mp (by simpa [List.flatten_cons] using hC'.classes)
            have hjP : pieceBlkW (seam8W y ek) j ∈ P := by
              rw [hPeq]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
            exact hcls.2.2 _ hjP w (by rwa [← List.flatten_append]) hrot
      exact bw15Dead_refute_zeroBlock PsZ' P rest (pushSteps used (enc8 (seam8W y ek)) 7)
        (sc20 + 4) dAcc 0 (zrun + 1) 1 hC'
        (fun Q hQ => h7 Q (List.mem_cons_of_mem _ hQ)) (fun _ => hP7)
        (by omega) (by simp at hz5; omega) hfree' hdead' (fun Plast hne used' hPl hfr' hdd' => by
          have hPl' : Plast = (P_prev :: P :: PsZ').getLast (List.cons_ne_nil _ _) := by
            rw [hPl, List.getLast_cons (List.cons_ne_nil _ _)]
          have hif0 : (if PsZ' = [] then (0 : Nat) else 0) = 0 := by split_ifs <;> rfl
          have hif1 : (if PsZ' = [] then (1 : Nat) else 1) = 1 := by split_ifs <;> rfl
          rw [hif0, hif1] at hdd'
          have h1 := hcont Plast hne used' hPl' hfr'
          simp only [List.length_cons, show (P :: PsZ' = []) ↔ False by simp, ↓reduceIte,
            show sc20 + 4 * (PsZ'.length + 1) = sc20 + 4 + 4 * PsZ'.length by omega,
            show zrun + (PsZ'.length + 1) = zrun + 1 + PsZ'.length by omega] at h1
          exact h1 hdd')

private theorem bw15Dead_refute_posBlock :
    ∀ (PsB : List (List (List ℕ))) (P_prev : List (List ℕ)) (rest : List (List (List ℕ)))
      (used sc20 dAcc f zrun started : Nat) (Ar0 : ℤ)
      (hC : IsWChain 8 (P_prev :: (PsB ++ rest))) (hneB : PsB ≠ []),
      (∀ x ∈ wdef 8 PsB, 1 ≤ x ∧ x ≤ 6) →
      (f ≤ 1 → ∃ x ∈ wdef 8 PsB, 2 ≤ x) →
      f ≤ 2 →
      (started = 0 → f = 0) →
      (f = 0 → started = 1 → (if zrun = 5 then 35 else if zrun = 4 then 31 else 29) ≤ sc20 ∧
        ((wdef 8 PsB).head (by simp [wdef, hneB]) = 1 → 34 ≤ sc20)) →
      (sc20 : ℤ) + phi (wdef 8 PsB) = 68 - Ar0 →
      Ar0 ≤ 53 →
      (∀ A B, PsB ++ rest = A ++ B → dAcc + (wdef 8 A).sum ≤ 130 →
        ∀ w ∈ A.flatten, testBit1 used (canonId24 (enc8 w)) = false) →
      Bw15Dead (enc8 ((P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7)) used sc20 dAcc f zrun started →
      (∀ (Plast : List (List ℕ)) (hne : Plast ≠ []) (used' : Nat),
        Plast = PsB.getLast hneB →
        (∀ A B, rest = A ++ B → (dAcc + (wdef 8 PsB).sum) + (wdef 8 A).sum ≤ 130 →
          ∀ w ∈ A.flatten, testBit1 used' (canonId24 (enc8 w)) = false) →
        Bw15Dead (enc8 ((Plast.getLast hne).rotate 7)) used' (Int.toNat (68 - Ar0))
          (dAcc + (wdef 8 PsB).sum) 2 0 1 → False) →
      False
  | [], _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | P :: PsB', P_prev, rest, used, sc20, dAcc, f, zrun, started, Ar0, hC, _,
      hB6, hBex, hf_le, hst0, hf0_g, hsum, hAr0, hfree, hdead, hcont => by
    set d := 7 - P.length
    have hd6' := hB6 d (by simp [wdef, d])
    have hd1 : 1 ≤ d := hd6'.1; have hd6 : d ≤ 6 := hd6'.2
    obtain ⟨ek, hek6, hPeq, _, hpw, hgl, _, _⟩ := step_piece_geom hC (U := []) (fun _ _ _ hu => by cases hu)
    set y := (P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7
    have hyP : PermW 8 y := (hC.words P_prev (by simp) _ (List.getLast_mem _)).rotate 7
    have hpW : PermW 8 (seam8W y ek) := permW_seam8W hyP ek
    have hphi_cons : phi (wdef 8 (P :: PsB')) = 4 - 9 * (d : ℤ) + phi (wdef 8 PsB') := by
      simp [wdef, phi_cons, d]
    have hphi_tl : phi (wdef 8 PsB') ≤ 0 := by
      have h1 : phi (wdef 8 PsB') ≤ -5 * ((wdef 8 PsB').length : ℤ) :=
        phi_pos_le (fun x hx => (hB6 x (List.mem_cons_of_mem _ hx)).1)
      have h2 : (0 : ℤ) ≤ ((wdef 8 PsB').length : ℤ) := Int.natCast_nonneg _; omega
    have h15_next : 9 * d + 15 ≤ sc20 + 4 := by omega
    have hokP : bw15Ok sc20 f zrun started d = true := by
      unfold bw15Ok; dsimp only
      rw [N8Line1Local.cond_rec, beq_false_ne (by omega : d ≠ 0)]; dsimp only [Bool.cond_false]
      rw [N8Line1Local.cond_rec, Nat.ble_eq.mpr (by simpa [Nat.add_eq, Nat.mul_eq] using h15_next)]
      dsimp only [Bool.cond_true]
      rw [N8Line1Local.cond_rec]
      cases hfs : (Nat.beq f 0 && Nat.beq started 1) with
      | false => rfl
      | true =>
        dsimp only [Bool.cond_true]
        simp only [Bool.and_eq_true] at hfs
        rcases hf0_g (Nat.eq_of_beq_eq_true hfs.1) (Nat.eq_of_beq_eq_true hfs.2) with ⟨hzg, hd1g⟩
        rw [Bool.and_eq_true]; constructor
        · apply Nat.ble_eq.mpr
          rw [N8Line1Local.cond_rec]
          by_cases hz5 : zrun = 5
          · rw [hz5, Nat.beq_refl]; simpa [hz5] using hzg
          · rw [beq_false_ne hz5]; dsimp only [Bool.cond_false]; rw [N8Line1Local.cond_rec]
            by_cases hz4 : zrun = 4
            · rw [hz4, Nat.beq_refl]; simpa [hz5, hz4] using hzg
            · rw [beq_false_ne hz4]; simpa [hz5, hz4] using hzg
        · rw [N8Line1Local.cond_rec]
          by_cases hd1e : d = 1
          · rw [hd1e, Nat.beq_refl]; dsimp only [Bool.cond_true]
            have h34 := hd1g (by simpa [wdef, d] using hd1e)
            apply Nat.ble_eq.mpr; simp only [Nat.add_eq, Nat.mul_eq]; omega
          · rw [beq_false_ne hd1e]; rfl
    cases hdead with
    | mk hd120 _ _ hstepPos =>
      have hfreeP : ∀ w ∈ P, testBit1 used (canonId24 (enc8 w)) = false := fun w hw =>
        hfree [P] (PsB' ++ rest) rfl (by simp [wdef, d]; omega) w (by simp [hw])
      have hfreeS : ∀ s < 7 - d, testBit1 (pushSteps used (seam8 (enc8 y) ek) s)
          (canonId24 (stepD s (seam8 (enc8 y) ek))) = false := by
        intro s hs
        rw [seam8_enc8 hyP ek, stepD_enc8 hpW s (by omega)]
        cases htb : testBit1 (pushSteps used (enc8 (seam8W y ek)) s) (canonId24 (enc8 (pieceBlkW (seam8W y ek) s))) with
        | false => rfl
        | true =>
          exfalso
          rcases testBit1_pushSteps_iff s htb with h0 | ⟨j, hj, hcid⟩
          · have hmem : pieceBlkW (seam8W y ek) s ∈ P := by
              rw [hPeq]; exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
            rw [hfreeP _ hmem] at h0; cases h0
          · rw [stepD_enc8 hpW j (by omega)] at hcid
            have hrot := (canonId24_enc8_eq_iff (permW_pieceBlkW hpW (by omega)) (permW_pieceBlkW hpW (by omega))).mp hcid.symm
            have hpw_ij := List.pairwise_iff_getElem.mp (hPeq ▸ hpw) j s
              (by simp [pieceWords]; omega) (by simp [pieceWords]; omega) hj
            simp only [pieceWords, List.getElem_map, List.getElem_range] at hpw_ij
            exact hpw_ij hrot
      have hdead' := hstepPos ek hek6 d hd1 hd6 hokP hfreeS
      dsimp only at hdead'
      rw [seam8_enc8 hyP ek, stepD_enc8 hpW (6 - d) (by omega),
          exc8_enc8 (permW_pieceBlkW hpW (by omega)), ← hgl] at hdead'
      have hC' : IsWChain 8 (P :: (PsB' ++ rest)) := hC.infix ⟨[P_prev], [], by simp⟩
      have hfree' : ∀ A B, PsB' ++ rest = A ++ B → (dAcc + d) + (wdef 8 A).sum ≤ 130 →
          ∀ w ∈ A.flatten, testBit1 (pushSteps used (enc8 (seam8W y ek)) (7 - d)) (canonId24 (enc8 w)) = false := by
        intro A B hAB hAsum w hw
        cases htb : testBit1 (pushSteps used (enc8 (seam8W y ek)) (7 - d)) (canonId24 (enc8 w)) with
        | false => rfl
        | true =>
          exfalso
          rcases testBit1_pushSteps_iff (7 - d) htb with h0 | ⟨j, hj, hcid⟩
          · have hA1 := hfree (P :: A) B (by simp [hAB]) (by simp only [wdef, List.map_cons, List.sum_cons] at hAsum ⊢; dsimp only [d] at hAsum; omega) w (by simp [hw])
            rw [hA1] at h0; cases h0
          · rw [stepD_enc8 hpW j (by omega)] at hcid
            have hw_rest : w ∈ (PsB' ++ rest).flatten := by rw [hAB, List.flatten_append]; exact List.mem_append_left _ hw
            have hwP : PermW 8 w := by
              rcases List.mem_flatten.mp hw_rest with ⟨Q, hQ, hwQ⟩
              exact hC'.words Q (List.mem_cons_of_mem _ hQ) w hwQ
            have hrot := (canonId24_enc8_eq_iff (permW_pieceBlkW hpW (by omega)) hwP).mp hcid.symm
            have hcls := List.pairwise_append.mp (by simpa [List.flatten_cons] using hC'.classes)
            have hjP : pieceBlkW (seam8W y ek) j ∈ P := by
              rw [hPeq]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
            exact hcls.2.2 _ hjP w (by rwa [← List.flatten_append]) hrot
      cases PsB' with
      | nil =>
        have hnf2 : (if started = 0 ∨ f = 0 then (if 2 ≤ d then 2 else 1) else (if 2 ≤ d then 2 else f)) = 2 := by
          by_cases hf1 : f ≤ 1
          · rcases hBex hf1 with ⟨x, hx, hx2⟩; simp [wdef] at hx; split_ifs <;> omega
          · have hstne : started ≠ 0 := fun h0 => by have := hst0 h0; omega
            split_ifs <;> omega
        have hsc_eq : sc20 + 4 - 9 * d = Int.toNat (68 - Ar0) := by
          have h1 : phi (wdef 8 [P]) = 4 - 9 * (d : ℤ) := by simp [wdef, phi_cons, phi_nil, d]
          omega
        rw [hnf2, hsc_eq] at hdead'
        exact hcont P (hC.pieces_ne P (by simp)) _ rfl (by simpa [wdef, d] using hfree') (by simpa [wdef, d] using hdead')
      | cons Q tl =>
        set nf := if started = 0 ∨ f = 0 then (if 2 ≤ d then 2 else 1) else (if 2 ≤ d then 2 else f)
        have h9d : 9 * d ≤ sc20 + 4 := by omega
        exact bw15Dead_refute_posBlock (Q :: tl) P rest (pushSteps used (enc8 (seam8W y ek)) (7 - d))
          (sc20 + 4 - 9 * d) (dAcc + d) nf 0 1 Ar0 hC' (List.cons_ne_nil _ _)
          (fun x hx => hB6 x (List.mem_cons_of_mem _ hx))
          (fun hnf1 => by
            have hd1_eq : d = 1 := by dsimp only [nf] at hnf1; split_ifs at hnf1 <;> omega
            have hf1 : f ≤ 1 := by
              by_cases hst : started = 0
              · have := hst0 hst; omega
              · dsimp only [nf] at hnf1; split_ifs at hnf1 <;> omega
            rcases hBex hf1 with ⟨x, hx, hx2⟩
            simp only [wdef, List.map_cons, List.mem_cons] at hx
            rcases hx with hxd | hxt
            · change x = d at hxd; omega
            · exact ⟨x, by simpa [wdef] using hxt, hx2⟩)
          (by dsimp only [nf]; split_ifs <;> omega)
          (fun h => by omega)
          (fun hnf0 _ => by dsimp only [nf] at hnf0; split_ifs at hnf0; all_goals omega)
          (by rw [Nat.cast_sub h9d]; push_cast; omega) hAr0 hfree' hdead'
          (fun Plast hne used' hPl hfr' hdd' => by
            have hPl' : Plast = (P :: Q :: tl).getLast (List.cons_ne_nil _ _) := by
              rw [hPl, List.getLast_cons (List.cons_ne_nil _ _)]
            exact hcont Plast hne used' hPl' (by simpa [wdef, d, Nat.add_assoc] using hfr')
              (by simpa [wdef, d, Nat.add_assoc] using hdd'))

private theorem bw15Dead_refute_segs :
    ∀ (r : Nat) (Z0 : List ℕ) (segs : List (List ℕ × List ℕ))
      (P_prev : List (List ℕ)) (Ps : List (List (List ℕ))) (used sc20 dAcc zrun started : Nat)
      (hrm : r < segs.length) (hv : ValidSegs Z0 segs) (hC : IsWChain 8 (P_prev :: Ps)),
      wdef 8 Ps = bwRemDef Z0 segs r →
      (started = 1 → (hr1 : 1 ≤ r) → zrun = (runZ Z0 segs r).length ∧
        (if zrun = 5 then 35 else if zrun = 4 then 31 else 29) ≤ sc20 ∧
        ((segs[r - 1]'(by omega)).1.getLast (hv.segAt (r := r - 1) (by omega)).1 = 1 → 34 ≤ sc20)) →
      (sc20 : ℤ) = 68 - segA Z0 segs r + 4 * ((runZ Z0 segs r).length : ℤ) →
      dAcc + (bwRemDef Z0 segs r).sum = 336 →
      (∀ j ≤ segs.length, segA Z0 segs j ≤ 56) →
      (∀ j ≤ segs.length, 111 ≤ (flatSegs Z0 (segs.take j)).sum → segA Z0 segs j ≤ 53) →
      (∀ A B, Ps = A ++ B → dAcc + (wdef 8 A).sum ≤ 130 →
        ∀ w ∈ A.flatten, testBit1 used (canonId24 (enc8 w)) = false) →
      Bw15Dead (enc8 ((P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7)) used sc20 dAcc 0 zrun started →
      False
  | 0, Z0, segs, _, Ps, used, sc20, dAcc, zrun, started, _, _, _, hwdef, _, _, hdsum, _, _, _, hdead => by
    simp only [bwRemDef, List.sum_nil, Nat.add_zero] at hdsum
    cases hdead with | mk hd120 _ _ _ => omega
  | r' + 1, Z0, segs, P_prev, Ps, used, sc20, dAcc, zrun, started, hrm, hv, hC, hwdef, hst1, hsc_eq,
      hdsum, hA56, hA53, hfree, hdead => by
    have hd120 : dAcc ≤ 120 := by cases hdead with | mk h _ _ _ => exact h
    have hsc76 : sc20 ≤ 76 := by cases hdead with | mk _ h _ _ => exact h
    have hs := hv.segAt (r := r') (by omega)
    set B := (segs[r']'(by omega)).1; set Z := (segs[r']'(by omega)).2
    have hZprev_props : 1 ≤ (runZ Z0 segs r').length ∧ (runZ Z0 segs r').length ≤ 5 ∧
        ∀ z ∈ runZ Z0 segs r', z = 0 := by
      by_cases hr0 : r' = 0
      · subst hr0; simpa [runZ] using ⟨hv.z0_1, hv.z0_5, hv.z0_z⟩
      · rw [runZ_pos (by omega) (by omega)]; have hs0 := hv.segAt (r := r' - 1) (by omega)
        exact ⟨hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩
    have hrun1 : runZ Z0 segs (r' + 1) = Z := runZ_succ (by omega)
    simp only [bwRemDef, getD_eq_getElem0 _ _ (show r' < segs.length by omega), List.append_assoc] at hwdef hdsum
    obtain ⟨PsB, PsZR, hPs1, hwB, hwZR⟩ := list_map_split hwdef
    obtain ⟨PsZ, PsR, hPs2, hwZ, hwR⟩ := list_map_split hwZR
    change wdef 8 PsB = B.reverse at hwB; change wdef 8 PsZ = (runZ Z0 segs r').reverse at hwZ; change wdef 8 PsR = _ at hwR
    have hPsB_ne : PsB ≠ [] := by intro h0; subst h0; exact hs.1 (by simpa [wdef] using hwB.symm)
    have hPsZ_len : PsZ.length = (runZ Z0 segs r').length := by have := congrArg List.length hwZ; simpa [wdef] using this
    have hPsZ_7 : ∀ P ∈ PsZ, P.length = 7 := fun P hP => by
      have h0 : 7 - P.length ∈ runZ Z0 segs r' := List.mem_reverse.mp (hwZ ▸ List.mem_map.mpr ⟨P, hP, rfl⟩)
      have := hZprev_props.2.2 _ h0; have := hC.size_le P (by rw [hPs1, hPs2]; simp [hP]); omega
    have hZsum0 : (runZ Z0 segs r').sum = 0 := ChainC.sum_eq_zero_of_zeros _ hZprev_props.2.2
    have hB_hd_eq : B.reverse.head (by simp [hs.1]) = B.getLast hs.1 := List.head_reverse _
    have hphi_rev : phi B.reverse = phi B := by unfold phi; simp [List.sum_reverse]
    have hA_succ := segA_succ (Z0 := Z0) (segs := segs) (r := r') (by omega)
    rw [phi_zeros hs.2.2.2.2.2] at hA_succ
    have hAr'_sum : 111 ≤ (flatSegs Z0 (segs.take r')).sum := by
      have hBsum_eq : dAcc + B.sum + (flatSegs Z0 (segs.take r')).sum = 336 := by
        rw [← bwRemDef_sum Z0 segs hv r' (by omega)]
        change dAcc + (B.reverse ++ ((runZ Z0 segs r').reverse ++ bwRemDef Z0 segs r')).sum = 336 at hdsum
        simp only [List.sum_append, List.sum_reverse, hZsum0, Nat.zero_add] at hdsum; omega
      by_contra hlt111
      have hBlen_le : B.length ≤ B.sum := by
        have : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons x xs ih => intro h; simp only [List.length_cons, List.sum_cons]
                            have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
        exact this B (fun x hx => (hs.2.1 x hx).1)
      have hphiB_huge : phi (segs[r']'(by omega)).1 ≤ -530 := by
        dsimp only [B] at hBsum_eq hBlen_le; unfold phi; omega
      have hAr'56 := hA56 r' (by omega)
      rw [hrun1] at hsc_eq; omega
    have hAr'53 : segA Z0 segs r' ≤ 53 := hA53 r' (by omega) hAr'_sum
    rw [hPs1] at hC hfree
    refine bw15Dead_refute_posBlock PsB P_prev PsZR used sc20 dAcc 0 zrun started (segA Z0 segs r')
      hC hPsB_ne
      (fun x hx => hs.2.1 x (List.mem_reverse.mp (hwB ▸ hx)))
      (fun _ => let ⟨x, hx, hx2⟩ := hs.2.2.1; ⟨x, hwB.symm ▸ List.mem_reverse.mpr hx, hx2⟩)
      (by omega) (fun _ => rfl)
      (fun _ hs1 => by
        rcases hst1 hs1 (by omega) with ⟨_, hsc_g, hd1_g⟩
        refine ⟨hsc_g, fun hhd => hd1_g ?_⟩
        have hhd_eq : (wdef 8 PsB).head (by simp [wdef, hPsB_ne]) = B.getLast hs.1 := by
          rw [← hB_hd_eq]
          have h := congrArg List.head? hwB
          rw [List.head?_eq_some_head (by simp [wdef, hPsB_ne]), List.head?_eq_some_head (by simp [hs.1])] at h
          exact Option.some.inj h
        change B.getLast hs.1 = 1; omega)
      (by rw [hwB, hphi_rev]; dsimp only [B]; rw [hrun1] at hsc_eq; omega) hAr'53 hfree hdead (fun PB hPBne used1 hPB hfr1 hdd1 => ?_)
    have hPsB_sp : PsB = PsB.dropLast ++ [PB] := by rw [hPB]; exact (List.dropLast_append_getLast hPsB_ne).symm
    have hCZ : IsWChain 8 (PB :: (PsZ ++ PsR)) :=
      hC.infix ⟨P_prev :: PsB.dropLast, [], by rw [hPs2, hPsB_sp]; simp [List.append_assoc]⟩
    have hsc_mid : (Int.toNat (68 - segA Z0 segs r') : ℤ) = 68 - segA Z0 segs r' := by omega
    rw [hPs2] at hfr1
    refine bw15Dead_refute_zeroBlock PsZ PB PsR used1 (Int.toNat (68 - segA Z0 segs r'))
      (dAcc + (wdef 8 PsB).sum) 2 0 1 hCZ hPsZ_7 (fun h => by omega) (by omega)
      (by rw [hPsZ_len]; omega) hfr1 hdd1 (fun PZ hPZne used2 hPZ hfr2 hdd2 => ?_)
    have hPsZ_ne : PsZ ≠ [] := by intro h0; rw [h0] at hPsZ_len; simp at hPsZ_len; omega
    simp only [hPsZ_ne, ↓reduceIte, Nat.zero_add] at hdd2
    have hPZ_sp : PsZ = PsZ.dropLast ++ [PZ] := by
      rw [hPZ, List.getLast_cons hPsZ_ne]; exact (List.dropLast_append_getLast hPsZ_ne).symm
    have hCR : IsWChain 8 (PZ :: PsR) :=
      hCZ.infix ⟨PB :: PsZ.dropLast, [], by rw [hPZ_sp]; simp [List.append_assoc]⟩
    have hdsum' : dAcc + (wdef 8 PsB).sum + (bwRemDef Z0 segs r').sum = 336 := by
      rw [hwB, List.sum_reverse]
      change dAcc + (B.reverse ++ ((runZ Z0 segs r').reverse ++ bwRemDef Z0 segs r')).sum = 336 at hdsum
      simp only [List.sum_append, List.sum_reverse, hZsum0, Nat.zero_add] at hdsum; omega
    exact bw15Dead_refute_segs r' Z0 segs PZ PsR used2
      (Int.toNat (68 - segA Z0 segs r') + 4 * PsZ.length) (dAcc + (wdef 8 PsB).sum) PsZ.length 1
      (by omega) hv hCR hwR
      (fun _ hr'1 => by
        have hd120' : dAcc + (wdef 8 PsB).sum ≤ 120 := by cases hdd2 with | mk h _ _ _ => exact h
        have hsc76' : Int.toNat (68 - segA Z0 segs r') + 4 * PsZ.length ≤ 76 := by
          cases hdd2 with | mk _ h _ _ => exact h
        have hs0 := hv.segAt (r := r' - 1) (by omega)
        have hstep0 := segA_succ (Z0 := Z0) (segs := segs) (r := r' - 1) (by omega)
        have hEq0 : r' - 1 + 1 = r' := by omega
        rw [hEq0, phi_zeros hs0.2.2.2.2.2] at hstep0
        have hrun_r' : runZ Z0 segs r' = (segs[r' - 1]'(by omega)).2 := runZ_pos hr'1 (by omega)
        have hB0_ex := phi_pos_excess (fun x hx => (hs0.2.1 x hx).1) hs0.2.2.1
        have hAr''_sum : 111 ≤ (flatSegs Z0 (segs.take (r' - 1))).sum := by
          have hB0sum_eq : (dAcc + (wdef 8 PsB).sum) + (segs[r' - 1]'(by omega)).1.sum +
              (flatSegs Z0 (segs.take (r' - 1))).sum = 336 := by
            have h1 := bwRemDef_sum Z0 segs hv r' (by omega)
            have hr'_eq : r' = (r' - 1) + 1 := by omega
            have hsp := List.take_succ_eq_append_getElem (l := segs) (i := r' - 1) (by omega)
            rw [← hr'_eq] at hsp
            rw [hsp, flatSegs_append] at h1
            simp only [List.map_singleton, List.flatten_singleton, List.sum_append] at h1
            have hzs0 : (segs[r' - 1]'(by omega)).2.sum = 0 := ChainC.sum_eq_zero_of_zeros _ hs0.2.2.2.2.2
            omega
          by_contra hlt111
          have hB0len : (segs[r' - 1]'(by omega)).1.length ≤ (segs[r' - 1]'(by omega)).1.sum := by
            have : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
              intro l; induction l with
              | nil => intro _; simp
              | cons x xs ih => intro h; simp only [List.length_cons, List.sum_cons]
                                have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
            exact this _ (fun x hx => (hs0.2.1 x hx).1)
          have hphiB0 : phi (segs[r' - 1]'(by omega)).1 ≤ -530 := by unfold phi; omega
          have hAr''56 := hA56 (r' - 1) (by omega)
          rw [hPsZ_len, hrun_r'] at hsc76'; omega
        have hAr''53 : segA Z0 segs (r' - 1) ≤ 53 := hA53 (r' - 1) (by omega) hAr''_sum
        refine ⟨hPsZ_len, ?_, ?_⟩
        · rw [hPsZ_len, hrun_r'] at *; split_ifs <;> omega
        · intro hgl1
          obtain ⟨B0i, hB0i⟩ : ∃ B0i, (segs[r' - 1]'(by omega)).1 = B0i ++ [1] :=
            ⟨(segs[r' - 1]'(by omega)).1.dropLast, by
              have h := List.dropLast_append_getLast hs0.1; rw [hgl1] at h; exact h.symm⟩
          have hB0_19 := hB0i ▸ phi_pos_last1 (hB0i ▸ fun x hx => (hs0.2.1 x hx).1) (hB0i ▸ hs0.2.2.1)
          rw [hPsZ_len, hrun_r'] at *; omega)
      (by rw [Nat.cast_add, hsc_mid, Nat.cast_mul, hPsZ_len]; omega)
      hdsum' hA56 hA53 hfr2 hdd2

private theorem triples36_mem_of_triplesFor {g repL repR : Nat}
    (h : (repL, repR) ∈ triplesFor g triples36) : (g, repL, repR) ∈ triples36 := by
  unfold triplesFor at h
  rcases List.mem_map.mp h with ⟨⟨g', a, b⟩, hf, heq⟩
  rcases List.mem_filter.mp hf with ⟨hm, hbg⟩
  cases heq
  have hg : g' = g := Nat.eq_of_beq_eq_true hbg
  subst hg; exact hm

/-- Reusable backward-walk refuter given `Bw15Dead` from the right hit `hrR`. -/
private theorem no_sandwiched_336_48_walk
    (L0 : List (List (List ℕ))) (Z00 : List ℕ) (segs0 : List (List ℕ × List ℕ))
    (hL0 : IsWChain 8 L0) (hdef0 : wdef 8 L0 = flatSegs Z00 segs0) (hv0 : ValidSegs Z00 segs0)
    (hsum0 : (flatSegs Z00 segs0).sum = 336) (hphi0 : phi (flatSegs Z00 segs0) = 48)
    (kR : ℕ) (eR : List ℕ) (LpR : List (List (List ℕ))) (P0R P1R : List (List ℕ))
    (LfR : List (List (List ℕ))) (hrR : Hit48Rec)
    (hkR : kR < segs0.length) (heR : PermW 8 eR) (hLRsp : L0 = LpR ++ [P0R, P1R] ++ LfR)
    (hP0R7 : P0R.length = 7) (hP1R7 : P1R.length = 7)
    (hP0Rhd : ∀ hne : P0R ≠ [], P0R.head hne = eR)
    (hmR : hrR ∈ hits48All)
    (hscR : (hrR.sc20 : ℤ) = 28 + segA Z00 segs0 segs0.length - segA Z00 segs0 kR)
    (hAkR : segA Z00 segs0 kR ≤ 20)
    (hdR : hrR.dAcc = (wdef 8 LfR).sum)
    (hcurR : HistValid hrR.curHist (([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR))))
    (hhistR : HistValid hrR.hist (([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR))))
    (hkR2 : 2 ≤ (runZ Z00 segs0 kR).length)
    (hrevPrefR : wdef 8 (revChain LpR) = ((runZ Z00 segs0 kR).take ((runZ Z00 segs0 kR).length - 2)).reverse ++ bwRemDef Z00 segs0 kR)
    (hA56R : ∀ j ≤ segs0.length, segA Z00 segs0 j ≤ 56)
    (hA53R : ∀ j ≤ segs0.length, 111 ≤ (flatSegs Z00 (segs0.take j)).sum → segA Z00 segs0 j ≤ 53)
    (eL : List ℕ) (LpL : List (List (List ℕ))) (P0L P1L : List (List ℕ))
    (LfL : List (List (List ℕ))) (hrL : Hit48Rec)
    (heL : PermW 8 eL) (hLLsp : revChain L0 = LpL ++ [P0L, P1L] ++ LfL)
    (hP0L7 : P0L.length = 7) (hP1L7 : P1L.length = 7)
    (hmL : hrL ∈ hits48All) (hdL : hrL.dAcc = (wdef 8 LfL).sum) (hdL79 : hrL.dAcc ≤ 79)
    (hcurL : HistValid hrL.curHist (([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL))))
    (hhistL : HistValid hrL.hist (([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL))))
    (g : Nat) (hgf : ∀ v, PermW 8 v → applyG24 (permToG32 g) (enc8 (v.map (relab eL))) = enc8 (v.map (relab eR)))
    (hdead0 : Bw15Dead yBwInit (tripleInitUsed g hrL.idx hrR.idx) hrR.sc20 hrR.dAcc 0 2 0) :
    False := by
  have hrevL0 : IsWChain 8 (revChain L0) := isWChain_revChain hL0
  have hL_pref_sp : L0 = revChain ([P0L, P1L] ++ LfL) ++ revChain LpL := by
    have hLLsp' : revChain L0 = LpL ++ ([P0L, P1L] ++ LfL) := by simpa [List.append_assoc] using hLLsp
    have h1 := congrArg revChain hLLsp'
    rw [revChain_invol hL0.words, revChain_append] at h1; exact h1
  have hL_suf_sp : L0 = LpR ++ ([P0R, P1R] ++ LfR) := by simpa [List.append_assoc] using hLRsp
  have hsum_A1 : (wdef 8 (revChain ([P0L, P1L] ++ LfL))).sum = hrL.dAcc := by
    rw [wdef_revChain, List.sum_reverse, wdef_append, List.sum_append]
    have h02 : (wdef 8 [P0L, P1L]).sum = 0 := by simp [wdef, hP0L7, hP1L7]
    omega
  have hsum_B2 : (wdef 8 ([P0R, P1R] ++ LfR)).sum = hrR.dAcc := by
    rw [wdef_append, List.sum_append]
    have h02 : (wdef 8 [P0R, P1R]).sum = 0 := by simp [wdef, hP0R7, hP1R7]
    omega
  have hULP : ∀ u ∈ ([P0L, P1L] ++ LfL).flatten, PermW 8 u := fun u hu => by
    rcases List.mem_flatten.mp hu with ⟨P, hP, huP⟩
    exact hrevL0.words P (by rw [hLLsp]; simp only [List.mem_append] at hP ⊢; tauto) u huP
  have hURP : ∀ v ∈ ([P0R, P1R] ++ LfR).flatten, PermW 8 v := fun v hv => by
    rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
    exact hL0.words P (by rw [hLRsp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP
  have hULrP : ∀ w ∈ ([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL)), PermW 8 w := fun w hw => by
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩; exact heL.map_relab (hULP u hu)
  have hURrP : ∀ w ∈ ([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR)), PermW 8 w := fun w hw => by
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; exact heR.map_relab (hURP v hv)
  set L' := relabChain eR L0
  have hL' : IsWChain 8 L' := hL0.relabel heR
  set LpR' := relabChain eR LpR
  set Q0R := P0R.map (List.map (relab eR))
  set Q1R := P1R.map (List.map (relab eR))
  set LfR' := relabChain eR LfR
  have hL'_sp : L' = LpR' ++ [Q0R, Q1R] ++ LfR' := by simp [L', LpR', Q0R, Q1R, LfR', relabChain, hLRsp]
  have hrevL' : IsWChain 8 (revChain L') := isWChain_revChain hL'
  have hrevL'_sp : revChain L' = revChain LfR' ++ [revPiece Q1R, revPiece Q0R] ++ revChain LpR' := by
    rw [hL'_sp, revChain_append, revChain_append]; simp [revChain, List.append_assoc]
  have hCbw : IsWChain 8 (revPiece Q0R :: revChain LpR') :=
    hrevL'.infix ⟨revChain LfR' ++ [revPiece Q1R], [], by rw [hrevL'_sp]; simp [List.append_assoc]⟩
  have hQ0Rne : Q0R ≠ [] := by simp [Q0R]; exact hL0.pieces_ne P0R (by rw [hLRsp]; simp)
  have hQ0R7 : Q0R.length = 7 := by simp [Q0R, hP0R7]
  have hQ0Rhd : Q0R.head hQ0Rne = List.range' 1 8 := by
    simp only [Q0R, List.head_map]
    rw [hP0Rhd (hL0.pieces_ne P0R (by rw [hLRsp]; simp)), map_relab_self heR.1, heR.2.1]
  have hy0_eq : enc8 (((revPiece Q0R).getLast (hCbw.pieces_ne (revPiece Q0R) (by simp))).rotate 7) = yBwInit := by
    have hgl : (revPiece Q0R).getLast (hCbw.pieces_ne (revPiece Q0R) (by simp)) = revBlk (Q0R.head hQ0Rne) := by
      unfold revPiece; rw [List.getLast_reverse, List.head_map]
    rw [hgl, hQ0Rhd]
    change enc8 ((revBlk (List.range' 1 8)).rotate 7) = 0xfac688
    decide
  rw [← hy0_eq] at hdead0
  have hfree_init : ∀ A B, revChain LpR' = A ++ B → hrR.dAcc + (wdef 8 A).sum ≤ 130 →
      ∀ w ∈ A.flatten, testBit1 (tripleInitUsed g hrL.idx hrR.idx) (canonId24 (enc8 w)) = false := by
    intro A B hAB hAsum w hw
    cases htb : testBit1 (tripleInitUsed g hrL.idx hrR.idx) (canonId24 (enc8 w)) with
    | false => rfl
    | true =>
      exfalso
      have hw_rev : w ∈ (revChain LpR').flatten := by rw [hAB, List.flatten_append]; exact List.mem_append_left _ hw
      have hwP : PermW 8 w := by
        rcases List.mem_flatten.mp hw_rev with ⟨P, hP, hwP⟩
        exact hCbw.words P (List.mem_cons_of_mem _ hP) w hwP
      have hLpR'_rev : revChain LpR' = relabChain eR (revChain LpR) := by
        dsimp only [LpR']; unfold revChain relabChain
        rw [List.map_reverse, List.map_map, List.map_map]
        congr 1; apply List.map_congr_left; intro P _
        dsimp only [Function.comp_def]; unfold revPiece
        rw [List.map_reverse, List.map_map, List.map_map]
        congr 1; apply List.map_congr_left; intro x _; simp [revBlk, List.map_reverse, List.map_rotate]
      have hA_len : A.length ≤ (revChain LpR).length := by
        have := congrArg List.length hAB; simp only [List.length_append, hLpR'_rev, relabChain, List.length_map] at this; omega
      set A0 := (revChain LpR).take A.length
      set B0 := (revChain LpR).drop A.length
      have hAB0 : revChain LpR = A0 ++ B0 := (List.take_append_drop A.length _).symm
      have hA_eq : A = relabChain eR A0 := by
        have h1 := congrArg (List.take A.length) (hLpR'_rev.symm.trans hAB)
        rw [List.take_left] at h1; rw [← h1]; simp [A0, relabChain, ← List.map_take]
      have hw_A0 : ∃ w0 ∈ (revChain A0).flatten, w = (revBlk w0).map (relab eR) := by
        rw [hA_eq] at hw
        have : w ∈ (relabChain eR A0).flatten := hw
        rcases List.mem_flatten.mp this with ⟨Pr, hPr, hwPr⟩
        rcases List.mem_map.mp hPr with ⟨P0, hP0, rfl⟩
        rcases List.mem_map.mp hwPr with ⟨x, hx, rfl⟩
        have hxP : PermW 8 x := by
          have hx_rev : x ∈ (revChain LpR).flatten :=
            List.mem_flatten.mpr ⟨P0, by rw [hAB0]; exact List.mem_append_left _ hP0, hx⟩
          have hLpR_C : IsWChain 8 LpR := hL0.infix ⟨[], [P0R, P1R] ++ LfR, by rw [hLRsp]; simp [List.append_assoc]⟩
          have hrevLp := isWChain_revChain hLpR_C
          rcases List.mem_flatten.mp hx_rev with ⟨Q, hQ, hxQ⟩; exact hrevLp.words Q hQ x hxQ
        refine ⟨revBlk x, ?_, ?_⟩
        · rw [revChain_flatten]; exact List.mem_reverse.mpr (List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨P0, hP0, hx⟩, rfl⟩)
        · rw [revBlk_invol hxP.2.1]
      rcases hw_A0 with ⟨w0, hw0_A, rfl⟩
      have hw0_LpR : w0 ∈ LpR.flatten := by
        have hLp_sp : LpR = revChain B0 ++ revChain A0 := by
          have h1 := congrArg revChain hAB0
          rw [revChain_invol (hL0.infix ⟨[], [P0R, P1R] ++ LfR, by simp [hLRsp]⟩).words, revChain_append] at h1
          exact h1
        rw [hLp_sp, List.flatten_append]; exact List.mem_append_right _ hw0_A
      have hw0P : PermW 8 w0 := by
        rcases List.mem_flatten.mp hw0_LpR with ⟨Q, hQ, hwQ⟩
        exact hL0.words Q (by rw [hLRsp]; exact List.mem_append_left _ (List.mem_append_left _ hQ)) w0 hwQ
      have hrev_map : (revBlk w0).map (relab eR) = revBlk (w0.map (relab eR)) := by
        simp [revBlk, List.map_reverse, List.map_rotate]
      rcases testBit1_lor_mp htb with hRbit | hLbit
      · obtain ⟨c0, _, hc0, hrev_eq⟩ := testBit1_revBs_mp hRbit
        obtain ⟨wRr, hwRr, hwRc⟩ := bs48At_subset_words hmR hURrP hcurR hhistR c0 hc0
        rcases List.mem_map.mp hwRr with ⟨v, hv, rfl⟩
        have hvP := hURP v hv
        have hcid_eq : canonId24 (enc8 (revBlk (v.map (relab eR)))) = canonId24 (enc8 (revBlk (w0.map (relab eR)))) := by
          rw [← revCid_canonId24_enc8 (heR.map_relab hvP), hwRc, hrev_eq, ← hrev_map]
        have hrotR := (canonId24_enc8_eq_iff (permW_revBlk (heR.map_relab hvP))
          (permW_revBlk (heR.map_relab hw0P))).mp hcid_eq
        have hrotR' := (isRotated_revBlk_iff (heR.map_relab hvP).2.1 (heR.map_relab hw0P).2.1).mp hrotR
        have hrot : w0 ~r v := by
          by_contra hnr
          exact not_isRotated_map_relab heR hw0P hvP hnr hrotR'.symm
        have hcls := hL0.classes
        rw [hL_suf_sp, List.flatten_append, List.pairwise_append] at hcls
        exact hcls.2.2 w0 hw0_LpR v hv hrot
      · obtain ⟨c0, _, hc0, happ_eq⟩ := testBit1_relabBs_mp hLbit
        obtain ⟨wLr, hwLr, hwLc⟩ := bs48At_subset_words hmL hULrP hcurL hhistL c0 hc0
        rcases List.mem_map.mp hwLr with ⟨u, hu, rfl⟩
        have huP := hULP u hu
        have hcid_eq : canonId24 (enc8 (u.map (relab eR))) = canonId24 (enc8 ((revBlk w0).map (relab eR))) := by
          rw [← applyCid_canonId24_enc8 heL heR huP hgf, hwLc, happ_eq]
        have hrotR := (canonId24_enc8_eq_iff (heR.map_relab huP) (heR.map_relab (permW_revBlk hw0P))).mp hcid_eq
        have hrot : u ~r revBlk w0 := by
          by_contra hnr
          exact not_isRotated_map_relab heR huP (permW_revBlk hw0P) hnr hrotR
        have hrot_rev : revBlk u ~r w0 := by
          have := (isRotated_revBlk_iff huP.2.1 (permW_revBlk hw0P).2.1).mpr hrot
          rwa [revBlk_invol hw0P.2.1] at this
        have hLp_sp : LpR = revChain B0 ++ revChain A0 := by
          have h1 := congrArg revChain hAB0
          rw [revChain_invol (hL0.infix ⟨[], [P0R, P1R] ++ LfR, by simp [hLRsp]⟩).words, revChain_append] at h1
          exact h1
        have hL_suf2 : L0 = revChain B0 ++ (revChain A0 ++ ([P0R, P1R] ++ LfR)) := by
          rw [hL_suf_sp, hLp_sp, List.append_assoc]
        have hsum_suf2 : (wdef 8 (revChain A0 ++ ([P0R, P1R] ++ LfR))).sum = (wdef 8 A).sum + hrR.dAcc := by
          rw [wdef_append, List.sum_append, wdef_revChain, List.sum_reverse, hsum_B2, hA_eq, wdef_relabChain]
        have hdisj2 := disjoint_prefix_suffix_of_sum_lt hL0 hL_pref_sp hL_suf2 (by rw [hdef0]; omega)
        have hu' : revBlk u ∈ (revChain ([P0L, P1L] ++ LfL)).flatten := by
          rw [revChain_flatten]; exact List.mem_reverse.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
        exact hdisj2 (revBlk u) hu' w0 (by rw [List.flatten_append]; exact List.mem_append_left _ hw0_A) hrot_rev
  have hw_revLp' : wdef 8 (revChain LpR') =
      ((runZ Z00 segs0 kR).take ((runZ Z00 segs0 kR).length - 2)).reverse ++ bwRemDef Z00 segs0 kR := by
    have hLpR'_rev : revChain LpR' = relabChain eR (revChain LpR) := by
      dsimp only [LpR']; unfold revChain relabChain
      rw [List.map_reverse, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro P _
      dsimp only [Function.comp_def]; unfold revPiece
      rw [List.map_reverse, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp [revBlk, List.map_reverse, List.map_rotate]
    rw [hLpR'_rev, wdef_relabChain]; exact hrevPrefR
  obtain ⟨PsZkL, PsRem, hPs_sp, hwZkL, hwRem⟩ := list_map_split hw_revLp'
  have hZk_props : (runZ Z00 segs0 kR).length ≤ 5 ∧ ∀ z ∈ runZ Z00 segs0 kR, z = 0 := by
    by_cases hk0 : kR = 0
    · subst hk0; simpa [runZ] using ⟨hv0.z0_5, hv0.z0_z⟩
    · rw [runZ_pos (by omega) (by omega)]; have hs0 := hv0.segAt (r := kR - 1) (by omega)
      exact ⟨hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩
  have hPsZkL_len : PsZkL.length = (runZ Z00 segs0 kR).length - 2 := by
    have := congrArg List.length hwZkL; simp only [wdef, List.length_map, List.length_reverse, List.length_take] at this
    omega
  have hPsZkL_7 : ∀ P ∈ PsZkL, P.length = 7 := fun P hP => by
    have h0 : 7 - P.length ∈ runZ Z00 segs0 kR :=
      List.mem_of_mem_take (List.mem_reverse.mp (hwZkL ▸ List.mem_map.mpr ⟨P, hP, rfl⟩))
    have := hZk_props.2 _ h0; have := hCbw.size_le P (by rw [hPs_sp]; simp [hP]); omega
  rw [hPs_sp] at hCbw hfree_init
  refine bw15Dead_refute_zeroBlock PsZkL (revPiece Q0R) PsRem (tripleInitUsed g hrL.idx hrR.idx)
    hrR.sc20 hrR.dAcc 0 2 0 hCbw hPsZkL_7 (fun _ => by simp [revPiece, hQ0R7]) (by omega)
    (by omega) hfree_init hdead0 (fun PZ hPZne used1 hPZ hfr1 hdd1 => ?_)
  have hif0 : (if PsZkL = [] then (0 : Nat) else 0) = 0 := by split_ifs <;> rfl
  rw [hif0] at hdd1
  have hPZ_sp : revPiece Q0R :: PsZkL = (revPiece Q0R :: PsZkL).dropLast ++ [PZ] := by
    rw [hPZ]; exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
  have hCRem : IsWChain 8 (PZ :: PsRem) :=
    hCbw.infix ⟨(revPiece Q0R :: PsZkL).dropLast, [], by
      simp only [List.append_nil, ← List.cons_append]
      rw [← List.singleton_append (x := PZ), ← List.append_assoc, ← hPZ_sp, List.cons_append]⟩
  have hdsum_kR : hrR.dAcc + (bwRemDef Z00 segs0 kR).sum = 336 := by
    have hsum_all : (wdef 8 LpR).sum + (wdef 8 [P0R, P1R]).sum + (wdef 8 LfR).sum = 336 := by
      have := congrArg (fun l => (wdef 8 l).sum) hLRsp
      rw [wdef_append, wdef_append, List.sum_append, List.sum_append, hdef0, hsum0] at this; omega
    have h02 : (wdef 8 [P0R, P1R]).sum = 0 := by simp [wdef, hP0R7, hP1R7]
    have hLp_sum : (wdef 8 LpR).sum = (bwRemDef Z00 segs0 kR).sum := by
      have h1 := congrArg List.sum hrevPrefR
      rw [wdef_revChain, List.sum_reverse, List.sum_append, List.sum_reverse] at h1
      have hzs : ((runZ Z00 segs0 kR).take ((runZ Z00 segs0 kR).length - 2)).sum = 0 :=
        ChainC.sum_eq_zero_of_zeros _ (fun z hz => hZk_props.2 z (List.mem_of_mem_take hz))
      omega
    omega
  have hsc_kR : ((hrR.sc20 + 4 * PsZkL.length : Nat) : ℤ) =
      68 - segA Z00 segs0 kR + 4 * ((runZ Z00 segs0 kR).length : ℤ) := by
    rw [segA_full, hphi0] at hscR; push_cast; omega
  exact bw15Dead_refute_segs kR Z00 segs0 PZ PsRem used1
    (hrR.sc20 + 4 * PsZkL.length) hrR.dAcc (2 + PsZkL.length) (if PsZkL = [] then 0 else 1)
    hkR hv0 hCRem hwRem
    (fun _ hk1 => by
      have hd120' : hrR.dAcc ≤ 120 := by cases hdd1 with | mk h _ _ _ => exact h
      have hsc76' : hrR.sc20 + 4 * PsZkL.length ≤ 76 := by cases hdd1 with | mk _ h _ _ => exact h
      have hs0 := hv0.segAt (r := kR - 1) (by omega)
      have hstep0 := segA_succ (Z0 := Z00) (segs := segs0) (r := kR - 1) (by omega)
      have hEq0 : kR - 1 + 1 = kR := by omega
      rw [hEq0, phi_zeros hs0.2.2.2.2.2] at hstep0
      have hrun_kR : runZ Z00 segs0 kR = (segs0[kR - 1]'(by omega)).2 := runZ_pos hk1 (by omega)
      have hB0_ex := phi_pos_excess (fun x hx => (hs0.2.1 x hx).1) hs0.2.2.1
      have hAk'_sum : 111 ≤ (flatSegs Z00 (segs0.take (kR - 1))).sum := by
        have hB0sum_eq : hrR.dAcc + (segs0[kR - 1]'(by omega)).1.sum +
            (flatSegs Z00 (segs0.take (kR - 1))).sum = 336 := by
          have h1 := bwRemDef_sum Z00 segs0 hv0 kR (by omega)
          have hk_eq : kR = (kR - 1) + 1 := by omega
          have hsp := List.take_succ_eq_append_getElem (l := segs0) (i := kR - 1) (by omega)
          rw [← hk_eq] at hsp
          rw [hsp, flatSegs_append] at h1
          simp only [List.map_singleton, List.flatten_singleton, List.sum_append] at h1
          have hzs0 : (segs0[kR - 1]'(by omega)).2.sum = 0 := ChainC.sum_eq_zero_of_zeros _ hs0.2.2.2.2.2
          omega
        by_contra hlt111
        have hB0len : (segs0[kR - 1]'(by omega)).1.length ≤ (segs0[kR - 1]'(by omega)).1.sum := by
          have : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons x xs ih => intro h; simp only [List.length_cons, List.sum_cons]
                              have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
          exact this _ (fun x hx => (hs0.2.1 x hx).1)
        have hphiB0 : phi (segs0[kR - 1]'(by omega)).1 ≤ -530 := by unfold phi; omega
        have hAk'56 := hA56R (kR - 1) (by omega)
        rw [hrun_kR] at hsc_kR; omega
      have hAk'53 : segA Z00 segs0 (kR - 1) ≤ 53 := hA53R (kR - 1) (by omega) hAk'_sum
      refine ⟨by omega, ?_, ?_⟩
      · rw [hrun_kR] at hsc_kR; split_ifs <;> omega
      · intro hgl1
        obtain ⟨B0i, hB0i⟩ : ∃ B0i, (segs0[kR - 1]'(by omega)).1 = B0i ++ [1] :=
          ⟨(segs0[kR - 1]'(by omega)).1.dropLast, by
            have h := List.dropLast_append_getLast hs0.1; rw [hgl1] at h; exact h.symm⟩
        have hB0_19 := hB0i ▸ phi_pos_last1 (hB0i ▸ fun x hx => (hs0.2.1 x hx).1) (hB0i ▸ hs0.2.2.1)
        rw [hrun_kR] at hsc_kR; omega)
    hsc_kR hdsum_kR hA56R hA53R hfr1 hdd1
/-- Symmetric core refuter assuming `g ≤ permInvRank g`. -/
private theorem no_sandwiched_336_48_sym
    (L0 : List (List (List ℕ))) (Z00 : List ℕ) (segs0 : List (List ℕ × List ℕ))
    (hL0 : IsWChain 8 L0) (hdef0 : wdef 8 L0 = flatSegs Z00 segs0) (hv0 : ValidSegs Z00 segs0)
    (hsum0 : (flatSegs Z00 segs0).sum = 336) (hphi0 : phi (flatSegs Z00 segs0) = 48)
    (Z00' : List ℕ) (segs0' : List (List ℕ × List ℕ))
    (hdef0' : wdef 8 (revChain L0) = flatSegs Z00' segs0') (hv0' : ValidSegs Z00' segs0')
    (hsum0' : (flatSegs Z00' segs0').sum = 336) (hphi0' : phi (flatSegs Z00' segs0') = 48)
    (kR : ℕ) (eR : List ℕ) (LpR : List (List (List ℕ))) (P0R P1R : List (List ℕ))
    (LfR : List (List (List ℕ))) (hrR : Hit48Rec)
    (hkR : kR < segs0.length) (heR : PermW 8 eR) (hLRsp : L0 = LpR ++ [P0R, P1R] ++ LfR)
    (hP0R7 : P0R.length = 7) (hP1R7 : P1R.length = 7)
    (hP0Rhd : ∀ hne : P0R ≠ [], P0R.head hne = eR)
    (hmR : hrR ∈ hits48All)
    (hscR : (hrR.sc20 : ℤ) = 28 + segA Z00 segs0 segs0.length - segA Z00 segs0 kR)
    (hAkR : segA Z00 segs0 kR ≤ 20)
    (hdR : hrR.dAcc = (wdef 8 LfR).sum)
    (hcurR : HistValid hrR.curHist (([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR))))
    (hhistR : HistValid hrR.hist (([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR))))
    (hkR2 : 2 ≤ (runZ Z00 segs0 kR).length)
    (hrevPrefR : wdef 8 (revChain LpR) = ((runZ Z00 segs0 kR).take ((runZ Z00 segs0 kR).length - 2)).reverse ++ bwRemDef Z00 segs0 kR)
    (hA56R : ∀ j ≤ segs0.length, segA Z00 segs0 j ≤ 56)
    (hA53R : ∀ j ≤ segs0.length, 111 ≤ (flatSegs Z00 (segs0.take j)).sum → segA Z00 segs0 j ≤ 53)
    (kL : ℕ) (eL : List ℕ) (LpL : List (List (List ℕ))) (P0L P1L : List (List ℕ))
    (LfL : List (List (List ℕ))) (hrL : Hit48Rec)
    (hkL : kL < segs0'.length) (heL : PermW 8 eL) (hLLsp : revChain L0 = LpL ++ [P0L, P1L] ++ LfL)
    (hP0L7 : P0L.length = 7) (hP1L7 : P1L.length = 7)
    (hP0Lhd : ∀ hne : P0L ≠ [], P0L.head hne = eL)
    (hmL : hrL ∈ hits48All)
    (hscL : (hrL.sc20 : ℤ) = 28 + segA Z00' segs0' segs0'.length - segA Z00' segs0' kL)
    (hAkL : segA Z00' segs0' kL ≤ 20)
    (hdL : hrL.dAcc = (wdef 8 LfL).sum)
    (hcurL : HistValid hrL.curHist (([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL))))
    (hhistL : HistValid hrL.hist (([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL))))
    (hkL2 : 2 ≤ (runZ Z00' segs0' kL).length)
    (hrevPrefL : wdef 8 (revChain LpL) = ((runZ Z00' segs0' kL).take ((runZ Z00' segs0' kL).length - 2)).reverse ++ bwRemDef Z00' segs0' kL)
    (hA56L : ∀ j ≤ segs0'.length, segA Z00' segs0' j ≤ 56)
    (hA53L : ∀ j ≤ segs0'.length, 111 ≤ (flatSegs Z00' (segs0'.take j)).sum → segA Z00' segs0' j ≤ 53)
    (g : Nat) (hg : g < 40320) (hsym : g ≤ permInvRank g)
    (hgf : ∀ v, PermW 8 v → applyG24 (permToG32 g) (enc8 (v.map (relab eL))) = enc8 (v.map (relab eR)))
    (hgi : ∀ v, PermW 8 v → applyG24 (permToG32 (permInvRank g)) (enc8 (v.map (relab eR))) = enc8 (v.map (relab eL))) :
    False := by
  have hrevL0 : IsWChain 8 (revChain L0) := isWChain_revChain hL0
  have hdL129 : hrL.dAcc ≤ 129 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hits48All_dAcc_le129_ok hrL hmL)
  have hdR129 : hrR.dAcc ≤ 129 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hits48All_dAcc_le129_ok hrR hmR)
  have hL_pref_sp : L0 = revChain ([P0L, P1L] ++ LfL) ++ revChain LpL := by
    have hLLsp' : revChain L0 = LpL ++ ([P0L, P1L] ++ LfL) := by simpa [List.append_assoc] using hLLsp
    have h1 := congrArg revChain hLLsp'
    rw [revChain_invol hL0.words, revChain_append] at h1; exact h1
  have hL_suf_sp : L0 = LpR ++ ([P0R, P1R] ++ LfR) := by simpa [List.append_assoc] using hLRsp
  have hsum_A1 : (wdef 8 (revChain ([P0L, P1L] ++ LfL))).sum = hrL.dAcc := by
    rw [wdef_revChain, List.sum_reverse, wdef_append, List.sum_append]
    have h02 : (wdef 8 [P0L, P1L]).sum = 0 := by simp [wdef, hP0L7, hP1L7]
    omega
  have hsum_B2 : (wdef 8 ([P0R, P1R] ++ LfR)).sum = hrR.dAcc := by
    rw [wdef_append, List.sum_append]
    have h02 : (wdef 8 [P0R, P1R]).sum = 0 := by simp [wdef, hP0R7, hP1R7]
    omega
  have hULP : ∀ u ∈ ([P0L, P1L] ++ LfL).flatten, PermW 8 u := fun u hu => by
    rcases List.mem_flatten.mp hu with ⟨P, hP, huP⟩
    exact hrevL0.words P (by rw [hLLsp]; simp only [List.mem_append] at hP ⊢; tauto) u huP
  have hURP : ∀ v ∈ ([P0R, P1R] ++ LfR).flatten, PermW 8 v := fun v hv => by
    rcases List.mem_flatten.mp hv with ⟨P, hP, hvP⟩
    exact hL0.words P (by rw [hLRsp]; simp only [List.mem_append] at hP ⊢; tauto) v hvP
  have hULrP : ∀ w ∈ ([P0L, P1L] ++ LfL).flatten.map (List.map (relab eL)), PermW 8 w := fun w hw => by
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩; exact heL.map_relab (hULP u hu)
  have hURrP : ∀ w ∈ ([P0R, P1R] ++ LfR).flatten.map (List.map (relab eR)), PermW 8 w := fun w hw => by
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; exact heR.map_relab (hURP v hv)
  obtain ⟨repL, hleafL, hsubL⟩ := cover_tree48 hmL
  obtain ⟨repR, hleafR, hsubR⟩ := cover_tree48 hmR
  rcases f48_sym_all_ok g hg hsym repL repR hleafL hleafR with ⟨c, _, hcL, hcR⟩ | hexc
  · have hdisj_orig := disjoint_prefix_suffix_of_sum_lt hL0 hL_pref_sp hL_suf_sp (by rw [hdef0]; omega)
    obtain ⟨wLr, hwLr, hwLc⟩ := bs48At_subset_words hmL hULrP hcurL hhistL c (testBit1_sub_of_land hsubL hcL)
    obtain ⟨wRr, hwRr, hwRc⟩ := bs48At_subset_words hmR hURrP hcurR hhistR
      (applyCidRev (permToG32 g) c) (testBit1_sub_of_land hsubR hcR)
    rcases List.mem_map.mp hwLr with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hwRr with ⟨v, hv, rfl⟩
    have hcid_eq : canonId24 (enc8 ((revBlk u).map (relab eR))) = canonId24 (enc8 (v.map (relab eR))) := by
      rw [← applyCidRev_canonId24_enc8 heL heR (hULP u hu) hgf, hwLc, ← hwRc]
    have hrotR : (revBlk u).map (relab eR) ~r v.map (relab eR) :=
      (canonId24_enc8_eq_iff (heR.map_relab (permW_revBlk (hULP u hu))) (heR.map_relab (hURP v hv))).mp hcid_eq
    have hrot : revBlk u ~r v := by
      by_contra hnr
      exact not_isRotated_map_relab heR (permW_revBlk (hULP u hu)) (hURP v hv) hnr hrotR
    have hu' : revBlk u ∈ (revChain ([P0L, P1L] ++ LfL)).flatten := by
      rw [revChain_flatten]; exact List.mem_reverse.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    exact hdisj_orig (revBlk u) hu' v hv hrot
  · have ht_mem : (g, repL, repR) ∈ triples36 := triples36_mem_of_triplesFor hexc
    have ⟨hrecL, hltL⟩ := hitRecAt_of_mem hmL
    have ⟨hrecR, hltR⟩ := hitRecAt_of_mem hmR
    have ⟨hsupL, hsupR⟩ := triples36_no_proper_superset ht_mem
    have hL_eq : hrL.idx = repL := hsupL hrL.idx hltL hsubL
    have hR_eq : hrR.idx = repR := hsupR hrR.idx hltR hsubR
    have hdead_or := all_triples36_bw15_dead (g, repL, repR) ht_mem
    have hd_le := triples36_dAcc_le (g, repL, repR) ht_mem
    dsimp only at hdead_or hd_le
    rw [← hL_eq, ← hR_eq, hrecL, hrecR] at hdead_or hd_le
    rcases hdead_or with hdeadR | hdeadL
    · exact no_sandwiched_336_48_walk L0 Z00 segs0 hL0 hdef0 hv0 hsum0 hphi0
        kR eR LpR P0R P1R LfR hrR hkR heR hLRsp hP0R7 hP1R7 hP0Rhd hmR hscR hAkR hdR hcurR hhistR hkR2 hrevPrefR hA56R hA53R
        eL LpL P0L P1L LfL hrL heL hLLsp hP0L7 hP1L7 hmL hdL hd_le.1 hcurL hhistL g hgf hdeadR
    · exact no_sandwiched_336_48_walk (revChain L0) Z00' segs0' hrevL0 hdef0' hv0' hsum0' hphi0'
        kL eL LpL P0L P1L LfL hrL hkL heL hLLsp hP0L7 hP1L7 hP0Lhd hmL hscL hAkL hdL hcurL hhistL hkL2 hrevPrefL hA56L hA53L
        eR LpR P0R P1R LfR hrR heR (by rw [revChain_invol hL0.words]; exact hLRsp) hP0R7 hP1R7 hmR hdR hd_le.2.1 hcurR hhistR
        (permInvRank g) hgi hdeadL

/-- **Refutation 3 (`p = 0` `(336, 48)`)**: No sandwiched `IsWChain 8` block with `M.sum = 336`
and `phi M = 48` (equivalently `M.length = 768, M.sum = 336`) can exist! -/
theorem no_sandwiched_336_48
    {L : List (List (List ℕ))} {Z0 : List ℕ} {segs : List (List ℕ × List ℕ)}
    (hL : IsWChain 8 L) (hdef : wdef 8 L = flatSegs Z0 segs) (hv : ValidSegs Z0 segs)
    (hsum336 : (flatSegs Z0 segs).sum = 336) (hphi48 : phi (flatSegs Z0 segs) = 48) : False := by
  obtain ⟨Z0', segs', hdef', hv', hphi', hsum'⟩ := revChain_validSegs hL hdef hv
  have hrevL : IsWChain 8 (revChain L) := isWChain_revChain hL
  obtain ⟨kR, eR, LpR, P0R, P1R, LfR, hrR, hkR, heR, hLRsp, hP0R7, hP1R7, hP0Rhd, hmR, hscR, hAkR, hdR,
      hcurR, hhistR, hkR2, hrevPrefR, hA56R, hA53R⟩ := n8_wchain_fwd48_hit hL hdef hv (by omega)
  obtain ⟨kL, eL, LpL, P0L, P1L, LfL, hrL, hkL, heL, hLLsp, hP0L7, hP1L7, hP0Lhd, hmL, hscL, hAkL, hdL,
      hcurL, hhistL, hkL2, hrevPrefL, hA56L, hA53L⟩ := n8_wchain_fwd48_hit hrevL hdef' hv' (by omega)
  obtain ⟨g, hg, hgf, hgi⟩ := exists_g_between_relabs heL heR
  by_cases hsym : g ≤ permInvRank g
  · exact no_sandwiched_336_48_sym L Z0 segs hL hdef hv hsum336 hphi48 Z0' segs' hdef' hv' (hsum'.trans hsum336) (hphi'.trans hphi48)
      kR eR LpR P0R P1R LfR hrR hkR heR hLRsp hP0R7 hP1R7 hP0Rhd hmR hscR hAkR hdR hcurR hhistR hkR2 hrevPrefR hA56R hA53R
      kL eL LpL P0L P1L LfL hrL hkL heL hLLsp hP0L7 hP1L7 hP0Lhd hmL hscL hAkL hdL hcurL hhistL hkL2 hrevPrefL hA56L hA53L
      g hg hsym hgf hgi
  · have ⟨_, hgi_lt, _, hgi_inv⟩ := permToG32_spec hg
    have hsym' : permInvRank g ≤ permInvRank (permInvRank g) := by rw [hgi_inv]; omega
    exact no_sandwiched_336_48_sym (revChain L) Z0' segs' hrevL hdef' hv' (hsum'.trans hsum336) (hphi'.trans hphi48)
      Z0 segs (by rw [revChain_invol hL.words]; exact hdef) hv hsum336 hphi48
      kL eL LpL P0L P1L LfL hrL hkL heL hLLsp hP0L7 hP1L7 hP0Lhd hmL hscL hAkL hdL hcurL hhistL hkL2 hrevPrefL hA56L hA53L
      kR eR LpR P0R P1R LfR hrR hkR heR (by rw [revChain_invol hL.words]; exact hLRsp) hP0R7 hP1R7 hP0Rhd hmR hscR hAkR hdR hcurR hhistR hkR2 hrevPrefR hA56R hA53R
      (permInvRank g) hgi_lt hsym' hgi (by rw [hgi_inv]; exact hgf)

end Superperm.SmallN.N8OverlapBridge
