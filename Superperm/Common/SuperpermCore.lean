import Superperm.Common.Cert5
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# R9-D01 Module 1: SuperpermCore

First-principles definition of `IsSuperperm`, universal trivial lower bound
`n! + (n - 1) ≤ w.length`, occurrence multiplicity bounds, a kernel-verified
sound `O(n! * n)` positional witness checker (zero `native_decide`), and
exact upper-bound certificate theorems for `n = 1, 2, 3, 4, 5`
(`1, 3, 9, 33, 153`).
-/

namespace Superperm.Common

/-- Canonical list representation of a permutation `σ : Equiv.Perm (Fin n)`. -/
def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  List.ofFn σ

@[simp]
theorem permList_length {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permList σ).length = n := by
  simp [permList]

theorem permList_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permList σ).Nodup := by
  exact List.nodup_ofFn.mpr σ.injective

theorem permList_injective {n : ℕ} :
    Function.Injective (@permList n) := by
  intro σ τ h
  ext i
  have hi := congrArg (fun l => l[i.val]?) h
  have hfin : σ i = τ i := by simpa [permList, List.getElem?_ofFn, i.isLt] using hi
  exact congrArg Fin.val hfin

/-- The length-`n` contiguous window of `w` starting at position `i`. -/
def windowAt (n : ℕ) (w : List (Fin n)) (i : ℕ) : List (Fin n) :=
  (w.drop i).take n

theorem windowAt_length {n : ℕ} {w : List (Fin n)} {i : ℕ} (hi : i + n ≤ w.length) :
    (windowAt n w i).length = n := by
  simp [windowAt, List.length_take, List.length_drop]
  omega

/-- First-principles definition of an `n`-superpermutation: every permutation
`σ : Equiv.Perm (Fin n)` appears as a contiguous length-`n` infix of `w`. -/
def IsSuperperm (n : ℕ) (w : List (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permList σ <:+: w

theorem isInfix_iff_exists_window {α : Type*} {u w : List α} :
    u <:+: w ↔ ∃ i : ℕ, i + u.length ≤ w.length ∧ (w.drop i).take u.length = u := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, ?_, ?_⟩
    · simp
    · simp
  · rintro ⟨i, hlen, hwin⟩
    refine ⟨w.take i, w.drop (i + u.length), ?_⟩
    have h1 : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
    have h2 : w.drop i = (w.drop i).take u.length ++ (w.drop i).drop u.length :=
      (List.take_append_drop u.length (w.drop i)).symm
    rw [hwin, List.drop_drop] at h2
    calc
      w.take i ++ u ++ w.drop (i + u.length)
          = w.take i ++ (u ++ w.drop (i + u.length)) := List.append_assoc _ _ _
      _ = w.take i ++ w.drop i := by rw [← h2]
      _ = w := h1.symm

theorem isSuperperm_iff_exists_window {n : ℕ} {w : List (Fin n)} :
    IsSuperperm n w ↔
      ∀ σ : Equiv.Perm (Fin n), ∃ i : ℕ, i + n ≤ w.length ∧ windowAt n w i = permList σ := by
  constructor
  · intro hw σ
    rcases isInfix_iff_exists_window.mp (hw σ) with ⟨i, hlen, hwin⟩
    exact ⟨i, by simpa using hlen, by simpa [windowAt] using hwin⟩
  · intro h σ
    rcases h σ with ⟨i, hlen, hwin⟩
    exact isInfix_iff_exists_window.mpr ⟨i, by simpa using hlen, by simpa [windowAt] using hwin⟩

theorem length_ge_n_of_isSuperperm {n : ℕ} {w : List (Fin n)} (hw : IsSuperperm n w) :
    n ≤ w.length := by
  have h := (hw 1).length_le
  simpa using h

/-- Finite set of starting positions where `permList σ` occurs as a window of `w`. -/
def occPositions {n : ℕ} (w : List (Fin n)) (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range (w.length - n + 1)).filter (fun i => windowAt n w i = permList σ)

/-- Exact occurrence multiplicity of permutation `σ` in word `w`. -/
def permMult {n : ℕ} (w : List (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (occPositions w σ).card

theorem mem_occPositions_iff {n : ℕ} {w : List (Fin n)} (hnw : n ≤ w.length)
    {σ : Equiv.Perm (Fin n)} {i : ℕ} :
    i ∈ occPositions w σ ↔ i + n ≤ w.length ∧ windowAt n w i = permList σ := by
  simp only [occPositions, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem isSuperperm_iff_pos_mult {n : ℕ} {w : List (Fin n)} (hnw : n ≤ w.length) :
    IsSuperperm n w ↔ ∀ σ : Equiv.Perm (Fin n), 1 ≤ permMult w σ := by
  rw [isSuperperm_iff_exists_window]
  constructor
  · intro h σ
    rcases h σ with ⟨i, hlen, hwin⟩
    have hi : i ∈ occPositions w σ := (mem_occPositions_iff hnw).mpr ⟨hlen, hwin⟩
    exact Finset.card_pos.mpr ⟨i, hi⟩
  · intro h σ
    have hpos : 0 < (occPositions w σ).card := by
      have := h σ; unfold permMult at this; omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    exact ⟨i, (mem_occPositions_iff hnw).mp hi⟩

theorem occPositions_pairwiseDisjoint {n : ℕ} (w : List (Fin n)) :
    (Set.univ : Set (Equiv.Perm (Fin n))).PairwiseDisjoint (occPositions w) := by
  intro σ _ τ _ hne
  refine Finset.disjoint_left.mpr ?_
  intro i hiσ hiτ
  simp only [occPositions, Finset.mem_filter] at hiσ hiτ
  exact hne (permList_injective (hiσ.2.symm.trans hiτ.2))

/-- Total multiplicity of all permutations is bounded by the number of length-`n` windows. -/
theorem sum_permMult_le {n : ℕ} {w : List (Fin n)} :
    ∑ σ : Equiv.Perm (Fin n), permMult w σ ≤ w.length - n + 1 := by
  classical
  have hsub :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion (occPositions w) ⊆
        Finset.range (w.length - n + 1) := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨σ, _, hiσ⟩
    exact (Finset.mem_filter.mp hiσ).1
  have hcard :
      ∑ σ : Equiv.Perm (Fin n), permMult w σ =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion (occPositions w)).card := by
    symm
    exact Finset.card_biUnion (fun σ _ τ _ hne =>
      occPositions_pairwiseDisjoint w (Set.mem_univ σ) (Set.mem_univ τ) hne)
  calc
    ∑ σ : Equiv.Perm (Fin n), permMult w σ
        = ((Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion (occPositions w)).card := hcard
    _ ≤ (Finset.range (w.length - n + 1)).card := Finset.card_le_card hsub
    _ = w.length - n + 1 := Finset.card_range _

/-- Multiplicity lower bound: if every permutation occurs at least `k ≥ 1` times,
then `k * n! + (n - 1) ≤ w.length`. -/
theorem multiplicity_lb_length {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {w : List (Fin n)}
    (hmult : ∀ σ : Equiv.Perm (Fin n), k ≤ permMult w σ) :
    k * n.factorial + (n - 1) ≤ w.length := by
  have hnw : n ≤ w.length := by
    have h1 : 0 < (occPositions w 1).card := by
      have := le_trans hk (hmult 1); unfold permMult at this; omega
    rcases Finset.card_pos.mp h1 with ⟨i, hi⟩
    have hwin : windowAt n w i = permList (1 : Equiv.Perm (Fin n)) := (Finset.mem_filter.mp hi).2
    have hlen : (windowAt n w i).length = n := by rw [hwin, permList_length]
    simp only [windowAt, List.length_take, List.length_drop] at hlen
    omega
  have hsum :
      k * n.factorial ≤ ∑ σ : Equiv.Perm (Fin n), permMult w σ := by
    calc
      k * n.factorial = ∑ _σ : Equiv.Perm (Fin n), k := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, Nat.mul_comm]
      _ ≤ ∑ σ : Equiv.Perm (Fin n), permMult w σ :=
        Finset.sum_le_sum (fun σ _ => hmult σ)
  have hbound : k * n.factorial ≤ w.length - n + 1 := le_trans hsum sum_permMult_le
  omega

/-- Universal trivial lower bound: every `n`-superpermutation (`n ≥ 1`) has length
at least `n! + (n - 1)`. -/
theorem trivial_lb (n : ℕ) (hn : 1 ≤ n) (w : List (Fin n)) (hw : IsSuperperm n w) :
    n.factorial + (n - 1) ≤ w.length := by
  have hnw : n ≤ w.length := length_ge_n_of_isSuperperm hw
  have h := multiplicity_lb_length hn (le_refl 1) ((isSuperperm_iff_pos_mult hnw).mp hw)
  simpa using h

/-- Exact lower bound for `n = 1`: `S(1) ≥ 1`. -/
theorem exact_lb_n1 (w : List (Fin 1)) (hw : IsSuperperm 1 w) : 1 ≤ w.length := by
  have h := trivial_lb 1 (by omega) w hw
  simpa using h

/-- Exact lower bound for `n = 2`: `S(2) ≥ 3`. -/
theorem exact_lb_n2 (w : List (Fin 2)) (hw : IsSuperperm 2 w) : 3 ≤ w.length := by
  have h := trivial_lb 2 (by omega) w hw
  simpa using h

/-!
## Kernel-checked sound `O(n! * n)` positional witness checker

To prove `IsSuperperm n w` inside the Lean 4 kernel without `native_decide` and
without enumerating `Fintype.elems (Equiv.Perm (Fin n))`, we supply a list of
`n!` window starting positions whose base-`n` encoded windows are strictly
increasing. Since each valid `Nodup` length-`n` window gives a unique
`Equiv.Perm (Fin n)`, strict monotonicity gives injectivity, and matching
cardinality `n! = Fintype.card (Equiv.Perm (Fin n))` gives surjectivity.
-/

/-- Base-`n` encoding of a list of `Fin n` digits (injective on fixed-length lists). -/
def encodeListAcc (n : ℕ) (acc : ℕ) : List (Fin n) → ℕ
  | [] => acc
  | a :: rest => encodeListAcc n (acc * n + a.val) rest

def encodeList (n : ℕ) (l : List (Fin n)) : ℕ :=
  encodeListAcc n 0 l

private theorem encodeListAcc_lt_bound (n : ℕ) :
    ∀ (l : List (Fin n)) (acc : ℕ),
      encodeListAcc n acc l < (acc + 1) * n ^ l.length
  | [], acc => by simp [encodeListAcc]
  | a :: rest, acc => by
    have hstep : encodeListAcc n (acc * n + a.val) rest < (acc * n + a.val + 1) * n ^ rest.length :=
      encodeListAcc_lt_bound n rest (acc * n + a.val)
    have hle : acc * n + a.val + 1 ≤ (acc + 1) * n := by
      have ha : a.val < n := a.isLt
      calc
        acc * n + a.val + 1 ≤ acc * n + n := by omega
        _ = (acc + 1) * n := by ring
    calc
      encodeListAcc n (acc * n + a.val) rest
          < (acc * n + a.val + 1) * n ^ rest.length := hstep
      _ ≤ ((acc + 1) * n) * n ^ rest.length := Nat.mul_le_mul_right _ hle
      _ = (acc + 1) * n ^ (a :: rest).length := by simp [pow_succ]; ring

private theorem encodeListAcc_eq_linear (n : ℕ) :
    ∀ (l : List (Fin n)) (acc : ℕ),
      encodeListAcc n acc l = acc * n ^ l.length + encodeListAcc n 0 l
  | [], acc => by simp [encodeListAcc]
  | a :: rest, acc => by
    have ih1 := encodeListAcc_eq_linear n rest (acc * n + a.val)
    have ih2 := encodeListAcc_eq_linear n rest a.val
    simp only [encodeListAcc, List.length_cons, pow_succ]
    rw [ih1, Nat.zero_mul, Nat.zero_add, ih2]
    ring

theorem encodeList_injective_of_length (n : ℕ) :
    ∀ {l1 l2 : List (Fin n)}, l1.length = l2.length → encodeList n l1 = encodeList n l2 → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: r1, b :: r2, hlen, heq => by
    have hrlen : r1.length = r2.length := Nat.succ.inj hlen
    unfold encodeList encodeListAcc at heq
    rw [encodeListAcc_eq_linear n r1 (0 * n + a.val),
        encodeListAcc_eq_linear n r2 (0 * n + b.val)] at heq
    simp only [Nat.zero_mul, Nat.zero_add] at heq
    rw [hrlen] at heq
    have hlt1 : encodeListAcc n 0 r1 < n ^ r2.length := by
      have := encodeListAcc_lt_bound n r1 0
      simpa [hrlen] using this
    have hlt2 : encodeListAcc n 0 r2 < n ^ r2.length := by
      have := encodeListAcc_lt_bound n r2 0
      simpa using this
    have hab : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (a.val + 1) * n ^ r2.length ≤ b.val * n ^ r2.length :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
        have : a.val * n ^ r2.length + encodeListAcc n 0 r1 < b.val * n ^ r2.length := by
          calc
            a.val * n ^ r2.length + encodeListAcc n 0 r1
                < a.val * n ^ r2.length + n ^ r2.length := Nat.add_lt_add_left hlt1 _
            _ = (a.val + 1) * n ^ r2.length := by ring
            _ ≤ b.val * n ^ r2.length := hmul
        omega
      · have hmul : (b.val + 1) * n ^ r2.length ≤ a.val * n ^ r2.length :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
        have : b.val * n ^ r2.length + encodeListAcc n 0 r2 < a.val * n ^ r2.length := by
          calc
            b.val * n ^ r2.length + encodeListAcc n 0 r2
                < b.val * n ^ r2.length + n ^ r2.length := Nat.add_lt_add_left hlt2 _
            _ = (b.val + 1) * n ^ r2.length := by ring
            _ ≤ a.val * n ^ r2.length := hmul
        omega
    have hrem : encodeList n r1 = encodeList n r2 := by
      unfold encodeList
      rw [hab] at heq
      omega
    have hfin : a = b := Fin.ext hab
    have hrest : r1 = r2 := encodeList_injective_of_length n hrlen hrem
    rw [hfin, hrest]

/-- Fast boolean duplicate-freeness test using `Nat.beq` on `Fin.val`. -/
def nodupBool {n : ℕ} : List (Fin n) → Bool
  | [] => true
  | a :: rest => !(rest.any (fun b => Nat.beq a.val b.val)) && nodupBool rest

theorem nodup_of_nodupBool {n : ℕ} :
    ∀ {l : List (Fin n)}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro ha
    have := h.1 a ha
    simp at this

/-- Fast boolean strict-increasing check on `List ℕ`. -/
def strictlyIncBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && strictlyIncBool (b :: rest)

theorem pairwise_lt_of_strictlyIncBool :
    ∀ {l : List ℕ}, strictlyIncBool l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [strictlyIncBool, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_strictlyIncBool h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcrest
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hcrest)

/-- Boolean check that a position `i` yields a valid `Nodup` length-`n` window of `w`. -/
def validWindowPosBool (n : ℕ) (w : List (Fin n)) (i : ℕ) : Bool :=
  decide (i + n ≤ w.length) && nodupBool (windowAt n w i)

/-- Complete sound checker for a sorted positional witness list of size `n!`. -/
def checkPosWitness (n : ℕ) (w : List (Fin n)) (pos : List ℕ) : Bool :=
  (pos.length == n.factorial) &&
  pos.all (validWindowPosBool n w) &&
  strictlyIncBool (pos.map (fun i => encodeList n (windowAt n w i)))

/-- Convert a `Nodup` list of length `n` over `Fin n` into an `Equiv.Perm (Fin n)`. -/
noncomputable def permOfNodupList {n : ℕ} (l : List (Fin n)) (hlen : l.length = n)
    (hnodup : l.Nodup) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun k => l[k.val]'(by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    have heq := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) (by simpa [f] using hij)
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

theorem permList_permOfNodupList {n : ℕ} (l : List (Fin n)) (hlen : l.length = n)
    (hnodup : l.Nodup) :
    permList (permOfNodupList l hlen hnodup) = l := by
  apply List.ext_getElem
  · simp [permList, hlen]
  · intro i hi1 hi2
    simp [permList, permOfNodupList]

/-- Soundness of the kernel-checked positional witness checker:
zero `native_decide`, zero enumeration of `Fintype.elems (Equiv.Perm (Fin n))`. -/
theorem isSuperperm_of_checkPosWitness {n : ℕ} {w : List (Fin n)} {pos : List ℕ}
    (hchk : checkPosWitness n w pos = true) :
    IsSuperperm n w := by
  classical
  simp only [checkPosWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen, hall⟩, hinc⟩
  have hpw : (pos.map (fun i => encodeList n (windowAt n w i))).Pairwise (· < ·) :=
    pairwise_lt_of_strictlyIncBool hinc
  have hmap_nodup : (pos.map (fun i => encodeList n (windowAt n w i))).Nodup :=
    hpw.imp (fun h => ne_of_lt h)
  have hpos_nodup : pos.Nodup := List.Nodup.of_map _ hmap_nodup
  have hvalid : ∀ i ∈ pos, i + n ≤ w.length ∧ (windowAt n w i).Nodup := by
    intro i hi
    have hv := hall i hi
    simp only [validWindowPosBool, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.1, nodup_of_nodupBool hv.2⟩
  let g : pos.toFinset → Equiv.Perm (Fin n) := fun x =>
    let hv := hvalid x.val (List.mem_toFinset.mp x.property)
    permOfNodupList (windowAt n w x.val) (windowAt_length hv.1) hv.2
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hwin : windowAt n w x.val = windowAt n w y.val := by
      have hx := hvalid x.val (List.mem_toFinset.mp x.property)
      have hy := hvalid y.val (List.mem_toFinset.mp y.property)
      have := congrArg permList hxy
      simpa [g, permList_permOfNodupList] using this
    have henc : encodeList n (windowAt n w x.val) = encodeList n (windowAt n w y.val) :=
      congrArg (encodeList n) hwin
    have hxin : x.val ∈ pos := List.mem_toFinset.mp x.property
    have hyin : y.val ∈ pos := List.mem_toFinset.mp y.property
    have hval : x.val = y.val := by
      have hpw_idx : List.Pairwise (fun i j =>
          encodeList n (windowAt n w i) ≠ encodeList n (windowAt n w j)) pos := by
        exact (List.pairwise_map.mp hpw).imp (fun h => ne_of_lt h)
      by_contra hne
      rcases List.getElem_of_mem hxin with ⟨ix, hix, hixeq⟩
      rcases List.getElem_of_mem hyin with ⟨iy, hiy, hiyeq⟩
      have hixne : ix ≠ iy := fun he => hne (by subst he; rw [← hixeq, ← hiyeq])
      rcases lt_or_gt_of_ne hixne with hlt | hgt
      · have := List.pairwise_iff_getElem.mp hpw_idx ix iy hix hiy hlt
        rw [hixeq, hiyeq] at this
        exact this henc
      · have := List.pairwise_iff_getElem.mp hpw_idx iy ix hiy hix hgt
        rw [hixeq, hiyeq] at this
        exact this henc.symm
    exact Subtype.ext hval
  have hcard : Fintype.card pos.toFinset = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hpos_nodup, hlen,
        Fintype.card_perm, Fintype.card_fin]
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩ |>.2
  rw [isSuperperm_iff_exists_window]
  intro σ
  rcases hg_surj σ with ⟨x, hx⟩
  have hxv := hvalid x.val (List.mem_toFinset.mp x.property)
  refine ⟨x.val, hxv.1, ?_⟩
  rw [← hx]
  simpa [g] using (permList_permOfNodupList (windowAt n w x.val) (windowAt_length hxv.1) hxv.2).symm

/-- Linear-time single-pass collector of base-`n` codes of all `Nodup` length-`n` windows of `w`. -/
def scanValidCodes (n : ℕ) : List (Fin n) → List ℕ
  | [] => []
  | a :: rest =>
    let win := (a :: rest).take n
    let tail := scanValidCodes n rest
    if Nat.beq win.length n && nodupBool win then encodeList n win :: tail
    else tail

theorem mem_scanValidCodes_iff {n : ℕ} :
    ∀ {w : List (Fin n)} {c : ℕ},
      c ∈ scanValidCodes n w →
      ∃ i : ℕ, i + n ≤ w.length ∧ (windowAt n w i).Nodup ∧ encodeList n (windowAt n w i) = c
  | [], _, hc => by simp [scanValidCodes] at hc
  | a :: rest, c, hc => by
    simp only [scanValidCodes] at hc
    split_ifs at hc with hcond
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      rcases List.mem_cons.mp hc with rfl | htail
      · refine ⟨0, ?_, nodup_of_nodupBool hcond.2, rfl⟩
        have : ((a :: rest).take n).length ≤ (a :: rest).length := List.length_take_le' _ _
        omega
      · rcases mem_scanValidCodes_iff htail with ⟨i, hlen, hnd, henc⟩
        exact ⟨i + 1, by simp at hlen ⊢; omega, by simpa [windowAt] using hnd,
          by simpa [windowAt] using henc⟩
    · rcases mem_scanValidCodes_iff hc with ⟨i, hlen, hnd, henc⟩
      exact ⟨i + 1, by simp at hlen ⊢; omega, by simpa [windowAt] using hnd,
        by simpa [windowAt] using henc⟩

private theorem nodup_of_checkNodupNat_aux :
    ∀ (l acc : List ℕ), checkNodupNat l acc = true → l.Nodup ∧ ∀ x ∈ l, x ∉ acc
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | x :: r, acc, h => by
    simp only [checkNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    rcases nodup_of_checkNodupNat_aux r (x :: acc) h.2 with ⟨hr_nd, hr_disj⟩
    refine ⟨List.nodup_cons.mpr ⟨?_, hr_nd⟩, ?_⟩
    · intro hx; exact hr_disj x hx List.mem_cons_self
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzr
      · intro hacc
        have := h.1 z hacc
        simp at this
      · intro hacc
        exact hr_disj z hzr (List.mem_cons_of_mem _ hacc)

theorem nodup_of_checkNodupNat {l : List ℕ} (h : checkNodupNat l [] = true) : l.Nodup :=
  (nodup_of_checkNodupNat_aux l [] h).1

/-- Single-pass kernel-friendly checker: collects all `Nodup` length-`n` window codes
and checks there are `n!` distinct codes (zero `native_decide`, zero `List.drop`). -/
def checkScanWitness (n : ℕ) (w : List (Fin n)) : Bool :=
  let cs := scanValidCodes n w
  Nat.beq cs.length n.factorial && checkNodupNat cs []

/-- Soundness of `checkScanWitness`: pure kernel `decide` proves `IsSuperperm n w`
with zero `native_decide` and zero `Fintype.elems (Equiv.Perm (Fin n))`. -/
theorem isSuperperm_of_checkScanWitness {n : ℕ} {w : List (Fin n)}
    (hchk : checkScanWitness n w = true) :
    IsSuperperm n w := by
  classical
  simp only [checkScanWitness, Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨hlen, hnd_b⟩
  set cs := scanValidCodes n w
  have hnd : cs.Nodup := nodup_of_checkNodupNat hnd_b
  let idxOf (c : cs.toFinset) : ℕ :=
    Classical.choose (mem_scanValidCodes_iff (List.mem_toFinset.mp c.property))
  have hidx_spec : ∀ c : cs.toFinset,
      idxOf c + n ≤ w.length ∧
      (windowAt n w (idxOf c)).Nodup ∧
      encodeList n (windowAt n w (idxOf c)) = c.val :=
    fun c => Classical.choose_spec (mem_scanValidCodes_iff (List.mem_toFinset.mp c.property))
  let g : cs.toFinset → Equiv.Perm (Fin n) := fun c =>
    let hs := hidx_spec c
    permOfNodupList (windowAt n w (idxOf c)) (windowAt_length hs.1) hs.2.1
  have hg_inj : Function.Injective g := by
    intro c1 c2 h12
    have hw : windowAt n w (idxOf c1) = windowAt n w (idxOf c2) := by
      have := congrArg permList h12
      simpa [g, permList_permOfNodupList] using this
    exact Subtype.ext (by rw [← (hidx_spec c1).2.2, ← (hidx_spec c2).2.2, hw])
  have hcard : Fintype.card cs.toFinset = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hnd, hlen,
        Fintype.card_perm, Fintype.card_fin]
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩ |>.2
  rw [isSuperperm_iff_exists_window]
  intro σ
  rcases hg_surj σ with ⟨c, hc⟩
  have hs := hidx_spec c
  refine ⟨idxOf c, hs.1, ?_⟩
  rw [← hc]
  simpa [g] using (permList_permOfNodupList (windowAt n w (idxOf c)) (windowAt_length hs.1) hs.2.1).symm

/-- Kernel-verified superpermutation certificates for `n = 1, 2, 3, 4, 5`
(all checked by pure kernel reduction, zero `native_decide`, zero `sorry`). -/
def certWord1 : List (Fin 1) := [0]

theorem cert_n1_1 : IsSuperperm 1 certWord1 ∧ certWord1.length = 1 :=
  ⟨isSuperperm_of_checkScanWitness (by decide), rfl⟩

def certWord2 : List (Fin 2) := [0, 1, 0]

theorem cert_n2_3 : IsSuperperm 2 certWord2 ∧ certWord2.length = 3 :=
  ⟨isSuperperm_of_checkScanWitness (by decide), rfl⟩

def certWord3 : List (Fin 3) := [0, 1, 2, 0, 1, 0, 2, 1, 0]

theorem cert_n3_9 : IsSuperperm 3 certWord3 ∧ certWord3.length = 9 :=
  ⟨isSuperperm_of_checkScanWitness (by decide), rfl⟩

theorem scan4_eq_scanValidCodes_4 :
    ∀ w : List (Fin 4), scan4 w = scanValidCodes 4 w
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | a :: b :: c :: d :: rest => by
    have ih := scan4_eq_scanValidCodes_4 (b :: c :: d :: rest)
    have hnd :
        (!(Nat.beq a.val b.val) && !(Nat.beq a.val c.val) && !(Nat.beq a.val d.val) &&
          !(Nat.beq b.val c.val) && !(Nat.beq b.val d.val) && !(Nat.beq c.val d.val)) =
        nodupBool [a, b, c, d] := by
      simp only [nodupBool, List.any_cons, List.any_nil, Bool.or_false, Bool.not_false,
        Bool.and_true, Bool.not_or, Bool.and_assoc]
    have henc :
        (((a.val * 4 + b.val) * 4 + c.val) * 4 + d.val) =
        encodeList 4 [a, b, c, d] := by
      simp [encodeList, encodeListAcc]
    simp only [scan4, scanValidCodes, List.take_succ_cons, List.take_zero, List.length_cons,
      List.length_nil, show Nat.beq 4 4 = true from rfl, Bool.true_and, hnd, henc, ih]

private theorem checkScanWitness4_eq (w : List (Fin 4)) :
    checkScanWitness 4 w = checkScan4 w := by
  unfold checkScanWitness checkScan4
  rw [scan4_eq_scanValidCodes_4, show Nat.factorial 4 = 24 from rfl]

theorem cert_n4_33 : IsSuperperm 4 certWord4 ∧ certWord4.length = 33 :=
  ⟨isSuperperm_of_checkScanWitness ((checkScanWitness4_eq certWord4).trans checkScan4_certWord4), rfl⟩

theorem scan5_eq_scanValidCodes_5 :
    ∀ w : List (Fin 5), scan5 w = scanValidCodes 5 w
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | a :: b :: c :: d :: e :: rest => by
    have ih := scan5_eq_scanValidCodes_5 (b :: c :: d :: e :: rest)
    have hnd :
        (!(Nat.beq a.val b.val) && !(Nat.beq a.val c.val) && !(Nat.beq a.val d.val) && !(Nat.beq a.val e.val) &&
          !(Nat.beq b.val c.val) && !(Nat.beq b.val d.val) && !(Nat.beq b.val e.val) &&
          !(Nat.beq c.val d.val) && !(Nat.beq c.val e.val) && !(Nat.beq d.val e.val)) =
        nodupBool [a, b, c, d, e] := by
      simp only [nodupBool, List.any_cons, List.any_nil, Bool.or_false, Bool.not_false,
        Bool.and_true, Bool.not_or, Bool.and_assoc]
    have henc :
        ((((a.val * 5 + b.val) * 5 + c.val) * 5 + d.val) * 5 + e.val) =
        encodeList 5 [a, b, c, d, e] := by
      simp [encodeList, encodeListAcc]
    simp only [scan5, scanValidCodes, List.take_succ_cons, List.take_zero, List.length_cons,
      List.length_nil, show Nat.beq 5 5 = true from rfl, Bool.true_and, hnd, henc, ih]

private theorem checkScanWitness5_eq (w : List (Fin 5)) :
    checkScanWitness 5 w = checkScan5 w := by
  unfold checkScanWitness checkScan5
  rw [scan5_eq_scanValidCodes_5, show Nat.factorial 5 = 120 from rfl]

theorem cert_n5_153 : IsSuperperm 5 certWord5 ∧ certWord5.length = 153 :=
  ⟨isSuperperm_of_checkScanWitness ((checkScanWitness5_eq certWord5).trans checkScan5_certWord5), rfl⟩

end Superperm.Common
