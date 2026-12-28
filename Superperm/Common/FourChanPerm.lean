import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Basic

/-!
# R9-D01 Module 2c-i: FourChanPerm

Graph connectivity lemma (`|V| ≤ |seeds| + |E|`), cyclic shifts `finRot` / `rot1Perm` /
`rotEndPerm` / `rot2Perm` / `w2Perm`, the `T`-orbit map `tStepPerm`, canonical 1-cycle
representatives `c1Rep`, exact 1-cycle count `(n - 1)!`, and the intersection bound
`|c1Rep '' Orb_T(τ)| ≤ n - 1` powering the universal 4chan (2011) lower bound.
-/

namespace Superperm.Common

theorem reachable_card_le {α : Type*} [DecidableEq α]
    (V : Finset α) (seeds : List α) (E : List (α × α))
    (hreach : ∀ v ∈ V, ∃ s ∈ seeds,
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) s v) :
    V.card ≤ seeds.length + E.length := by
  have hgrow : ∀ (k : ℕ) (R : Finset α) (rem : List (α × α)),
      rem.length = k →
      (∀ v ∈ V, ∃ s ∈ R,
        Relation.ReflTransGen (fun a b => (a, b) ∈ rem ∨ (b, a) ∈ rem) s v) →
      V.card ≤ R.card + rem.length := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R rem hlen hr
      by_cases hcross : ∃ e ∈ rem, (e.1 ∈ R ∧ e.2 ∉ R) ∨ (e.2 ∈ R ∧ e.1 ∉ R)
      · rcases hcross with ⟨e, he, hdir⟩
        let newV := if e.1 ∈ R then e.2 else e.1
        have hnew_not : newV ∉ R := by
          dsimp [newV]
          rcases hdir with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]
        let R' := insert newV R
        let rem' := rem.erase e
        have hlen' : rem'.length < k := by
          dsimp [rem']
          rw [List.length_erase_of_mem he]
          have hp := List.length_pos_of_mem he
          omega
        have hcard' : R'.card = R.card + 1 := Finset.card_insert_of_notMem hnew_not
        have hr' : ∀ v ∈ V, ∃ s ∈ R',
            Relation.ReflTransGen (fun a b => (a, b) ∈ rem' ∨ (b, a) ∈ rem') s v := by
          intro v hv
          rcases hr v hv with ⟨s, hs, hpath⟩
          have he1 : e.1 ∈ R' := by
            dsimp [R', newV]
            by_cases h1 : e.1 ∈ R <;> simp [h1]
          have he2 : e.2 ∈ R' := by
            dsimp [R', newV]
            by_cases h1 : e.1 ∈ R
            · simp [h1]
            · rcases hdir with ⟨hl, _⟩ | ⟨hr2, _⟩
              · exact absurd hl h1
              · simp [h1, hr2]
          have htransfer : ∀ {x y : α},
              Relation.ReflTransGen (fun a b => (a, b) ∈ rem ∨ (b, a) ∈ rem) x y →
              x ∈ R' →
              ∃ s' ∈ R', Relation.ReflTransGen (fun a b => (a, b) ∈ rem' ∨ (b, a) ∈ rem') s' y := by
            intro x y hp hx
            induction hp with
            | refl => exact ⟨x, hx, Relation.ReflTransGen.refl⟩
            | @tail b c _ hbc ihp =>
              by_cases hbe : (b, c) = e ∨ (c, b) = e
              · have hc : c ∈ R' := by
                  rcases hbe with h1 | h2
                  · have : c = e.2 := congrArg Prod.snd h1; rw [this]; exact he2
                  · have : c = e.1 := congrArg Prod.fst h2; rw [this]; exact he1
                exact ⟨c, hc, Relation.ReflTransGen.refl⟩
              · rcases ihp with ⟨s0, hs0, hsp⟩
                have hrem' : (b, c) ∈ rem' ∨ (c, b) ∈ rem' := by
                  rcases hbc with h1 | h2
                  · left; exact (List.mem_erase_of_ne (fun heq => hbe (Or.inl heq))).mpr h1
                  · right; exact (List.mem_erase_of_ne (fun heq => hbe (Or.inr heq))).mpr h2
                exact ⟨s0, hs0, hsp.tail hrem'⟩
          exact htransfer hpath (Finset.mem_insert_of_mem hs)
        have hres := ih rem'.length hlen' R' rem' rfl hr'
        have : rem'.length + 1 = rem.length := by
          dsimp [rem']
          rw [List.length_erase_of_mem he]
          have := List.length_pos_of_mem he
          omega
        omega
      · have hsub : V ⊆ R := by
          intro v hv
          rcases hr v hv with ⟨s, hs, hp⟩
          have hcl : ∀ x, Relation.ReflTransGen (fun a b => (a, b) ∈ rem ∨ (b, a) ∈ rem) s x →
              x ∈ R := by
            intro x hpx
            induction hpx with
            | refl => exact hs
            | @tail b c _ hbc ihp =>
              by_contra hc
              apply hcross
              rcases hbc with h1 | h2
              · exact ⟨(b, c), h1, Or.inl ⟨ihp, hc⟩⟩
              · exact ⟨(c, b), h2, Or.inr ⟨ihp, hc⟩⟩
          exact hcl v hp
        exact le_trans (Finset.card_le_card hsub) (Nat.le_add_right _ _)
  exact le_trans (hgrow E.length seeds.toFinset E rfl
    (fun v hv => let ⟨s, hs, hp⟩ := hreach v hv; ⟨s, List.mem_toFinset.mpr hs, hp⟩))
    (Nat.add_le_add_right (List.toFinset_card_le seeds) _)

/-- Self-contained cyclic rotation `i ↦ i + 1 mod n` on `Fin n`. -/
def finRot (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · rw [show i.val + 1 = n by omega, Nat.mod_self,
          show 0 + n - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; dsimp only
    by_cases h : i.val = 0
    · rw [h, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n),
          show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
          show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

theorem finRot_apply_val {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (finRot n hn i).val = (i.val + 1) % n := rfl

theorem finRot_symm_apply_val {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((finRot n hn).symm i).val = (i.val + n - 1) % n := rfl

theorem finRot_pow_apply_val {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ((finRot n hn ^ k) i).val = (i.val + k) % n
  | 0, i => by simp [Nat.mod_eq_of_lt i.isLt]
  | k + 1, i => by
    rw [pow_succ', Equiv.Perm.mul_apply, finRot_apply_val, finRot_pow_apply_val hn k i]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + k + 1 = i.val + (k + 1) by omega]

/-- Left cyclic shift by 1 on `Equiv.Perm (Fin n)`: `(rot1 σ) i = σ (i + 1 mod n)`. -/
def rot1Perm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (finRot n hn).trans σ

theorem rot1Perm_apply {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rot1Perm hn σ i = σ (finRot n hn i) := rfl

theorem rot1Perm_apply_val {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rot1Perm hn σ i = σ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Right cyclic shift by 1 (exact inverse of `rot1Perm`). -/
def rotEndPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (finRot n hn).symm.trans σ

theorem rotEndPerm_rot1Perm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    rotEndPerm hn (rot1Perm hn σ) = σ := by
  ext i; simp [rotEndPerm, rot1Perm]

theorem rot1Perm_rotEndPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    rot1Perm hn (rotEndPerm hn σ) = σ := by
  ext i; simp [rotEndPerm, rot1Perm]

/-- `w = 2` cyclic rotation by 2 positions (`rot1 ∘ rot1`). -/
def rot2Perm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  rot1Perm hn (rot1Perm hn σ)

/-- `w = 2` swap transition: shift left by 2 and put `σ 1, σ 0` at the last two slots. -/
def w2Perm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (((finRot n (by omega)).trans (finRot n (by omega))).trans
    (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)).trans σ

/-- The `T` map on `Equiv.Perm (Fin n)`: fixes `σ (n - 1)` and shifts `σ 0 .. σ (n - 2)` left by 1. -/
def tStepPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  w2Perm hn (rotEndPerm (by omega) σ)

theorem tStepPerm_apply_last {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    tStepPerm hn σ ⟨n - 1, by omega⟩ = σ ⟨n - 1, by omega⟩ := by
  unfold tStepPerm w2Perm rotEndPerm
  simp only [Equiv.trans_apply]
  have h1 : finRot n (by omega) (finRot n (by omega) ⟨n - 1, by omega⟩) = ⟨1, by omega⟩ := by
    ext; simp [finRot_apply_val]
    rw [show n - 1 + 1 + 1 = 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [h1, Equiv.swap_apply_right]
  congr 1; ext; simp [finRot_symm_apply_val, Nat.mod_eq_of_lt (by omega : n - 1 < n)]

theorem tStepPerm_apply_lt {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val < n - 1) :
    tStepPerm hn σ i = σ ⟨(i.val + 1) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
  unfold tStepPerm w2Perm rotEndPerm
  simp only [Equiv.trans_apply]
  have hrot2 : finRot n (by omega) (finRot n (by omega) i) =
      ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
    ext; simp [finRot_apply_val]
  rw [hrot2]
  by_cases hlast : i.val = n - 2
  · have hmod : (i.val + 2) % n = 0 := by rw [hlast, show n - 2 + 2 = n by omega, Nat.mod_self]
    have hmod' : (i.val + 1) % (n - 1) = 0 := by
      rw [hlast, show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
    have hf0 : (⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hmod
    rw [hf0, Equiv.swap_apply_left]
    congr 1; ext; simp [finRot_symm_apply_val, hmod']
  · have hmod : (i.val + 2) % n = i.val + 2 := Nat.mod_eq_of_lt (by omega)
    have hne0 : (⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro he; have := congrArg Fin.val he; simp [hmod] at this
    have hne1 : (⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro he; have := congrArg Fin.val he; simp [hmod] at this
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    congr 1; ext
    have hmod' : (i.val + 1) % (n - 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [finRot_symm_apply_val, hmod, hmod']
    rw [show i.val + 2 + n - 1 = (i.val + 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]

/-- Canonical 1-cycle representative: rotate `σ` so that symbol `0` is at position `0`. -/
def c1Rep {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (finRot n hn ^ (σ.symm ⟨0, by omega⟩).val).trans σ

theorem c1Rep_apply_zero {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    c1Rep hn σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  unfold c1Rep
  simp only [Equiv.trans_apply]
  have harg : (finRot n hn ^ (σ.symm ⟨0, by omega⟩).val) ⟨0, by omega⟩ = σ.symm ⟨0, by omega⟩ := by
    ext
    rw [finRot_pow_apply_val hn, Nat.zero_add, Nat.mod_eq_of_lt (σ.symm ⟨0, by omega⟩).isLt]
  rw [harg, Equiv.apply_symm_apply]

theorem c1Rep_rot1Perm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    c1Rep hn (rot1Perm hn σ) = c1Rep hn σ := by
  ext i
  simp only [c1Rep, rot1Perm, Equiv.trans_apply]
  apply congrArg (fun x => (σ x).val)
  apply Fin.ext
  have hsymm : ((finRot n hn).trans σ).symm ⟨0, by omega⟩ =
      (finRot n hn).symm (σ.symm ⟨0, by omega⟩) := rfl
  rw [hsymm]
  have h1 : (((finRot n hn).symm (σ.symm ⟨0, by omega⟩)).val + 1) % n =
      (σ.symm ⟨0, by omega⟩).val := by
    have hinv : finRot n hn ((finRot n hn).symm (σ.symm ⟨0, by omega⟩)) = σ.symm ⟨0, by omega⟩ :=
      Equiv.apply_symm_apply _ _
    exact congrArg Fin.val hinv
  rw [finRot_apply_val, finRot_pow_apply_val hn, finRot_pow_apply_val hn]
  rw [Nat.mod_add_mod,
      show i.val + ((finRot n hn).symm (σ.symm ⟨0, by omega⟩)).val + 1 =
        i.val + (((finRot n hn).symm (σ.symm ⟨0, by omega⟩)).val + 1) by omega,
      Nat.add_mod i.val, h1, Nat.mod_add_mod]

theorem c1Rep_rot2Perm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    c1Rep hn (rot2Perm hn σ) = c1Rep hn σ := by
  unfold rot2Perm; rw [c1Rep_rot1Perm, c1Rep_rot1Perm]

theorem c1Rep_eq_of_self {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ k : ℕ, (rot1Perm hn)^[k] σ = c1Rep hn σ := by
  refine ⟨(σ.symm ⟨0, by omega⟩).val, ?_⟩
  have hiter : ∀ (k : ℕ) (τ : Equiv.Perm (Fin n)),
      (rot1Perm hn)^[k] τ = (finRot n hn ^ k).trans τ := by
    intro k
    induction k with
    | zero => intro τ; ext i; simp
    | succ k ih =>
      intro τ
      rw [Function.iterate_succ_apply, ih, rot1Perm]
      ext i; simp [pow_succ']
  exact hiter _ _

/-- Number of 1-cycles on `Fin n` (`n ≥ 1`) equals `(n - 1)!`. -/
theorem card_c1Rep_image {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.image (c1Rep hn)).card = (n - 1).factorial := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    let S := (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).filter (fun τ => τ 0 = 0)
    have himg : Finset.univ.image (c1Rep (by omega : 1 ≤ m + 1)) = S := by
      ext τ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, S]
      constructor
      · rintro ⟨σ, rfl⟩; exact c1Rep_apply_zero _ σ
      · intro h0
        refine ⟨τ, ?_⟩
        have hsym : τ.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          apply τ.injective; simpa using h0.symm
        ext i
        unfold c1Rep
        change (τ ((finRot (m + 1) (by omega) ^ (τ.symm ⟨0, by omega⟩).val) i)).val = (τ i).val
        rw [hsym]; simp
    rw [himg]
    let toPerm : S → Equiv.Perm (Fin m) := fun τ =>
      { toFun := fun j =>
          Fin.pred (τ.val j.succ) (by
            intro he
            have h0 : τ.val 0 = 0 := (Finset.mem_filter.mp τ.property).2
            have := τ.val.injective (he.trans h0.symm)
            exact Fin.succ_ne_zero j this)
        invFun := fun j =>
          Fin.pred (τ.val.symm j.succ) (by
            intro he
            have h0 : τ.val 0 = 0 := (Finset.mem_filter.mp τ.property).2
            have := congrArg τ.val he
            simp [h0] at this)
        left_inv := fun j => by
          ext; simp [Fin.succ_pred, Fin.pred_succ]
        right_inv := fun j => by
          ext; simp [Fin.succ_pred, Fin.pred_succ] }
    let fromPerm : Equiv.Perm (Fin m) → S := fun π =>
      ⟨{ toFun := Fin.cases 0 (fun j => (π j).succ)
         invFun := Fin.cases 0 (fun j => (π.symm j).succ)
         left_inv := fun i => by cases i using Fin.cases <;> simp
         right_inv := fun i => by cases i using Fin.cases <;> simp },
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hbij : Fintype.card S = Fintype.card (Equiv.Perm (Fin m)) := by
      refine Fintype.card_congr
        { toFun := toPerm
          invFun := fromPerm
          left_inv := fun τ => by
            apply Subtype.ext; ext i
            cases i using Fin.cases with
            | zero =>
              have h0 : τ.val 0 = 0 := (Finset.mem_filter.mp τ.property).2
              simp [fromPerm, toPerm, h0]
            | succ j => simp [fromPerm, toPerm]
          right_inv := fun π => by
            ext j; simp [fromPerm, toPerm] }
    rw [← Fintype.card_coe, hbij, Fintype.card_perm, Fintype.card_fin]
    rfl

theorem tStepPerm_iter_apply_lt {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), i.val < n - 1 →
      (tStepPerm hn)^[k] σ i = σ ⟨(i.val + k) % (n - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
  | 0, σ, i, hi => by simp [Nat.mod_eq_of_lt hi]
  | k + 1, σ, i, hi => by
    rw [Function.iterate_succ_apply, tStepPerm_iter_apply_lt hn k _ i hi,
        tStepPerm_apply_lt hn _ _ (Nat.mod_lt _ (by omega))]
    apply congrArg σ; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show i.val + k + 1 = i.val + (k + 1) by omega]

theorem tStepPerm_iter_apply_last {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)),
      (tStepPerm hn)^[k] σ ⟨n - 1, by omega⟩ = σ ⟨n - 1, by omega⟩
  | 0, _ => rfl
  | k + 1, σ => by
    rw [Function.iterate_succ_apply, tStepPerm_iter_apply_last hn k, tStepPerm_apply_last]

noncomputable def tOrbRep {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let target : Fin n := if σ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  (tStepPerm hn)^[(σ.symm target).val] σ

theorem tOrbRep_tStepPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    tOrbRep hn (tStepPerm hn σ) = tOrbRep hn σ := by
  let target : Fin n := if σ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have htarget_eq :
      (if (tStepPerm hn σ) ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ then (⟨1, by omega⟩ : Fin n)
       else ⟨0, by omega⟩) = target := by
    rw [tStepPerm_apply_last]
  have hpos_lt : (σ.symm target).val < n - 1 := by
    have hne : σ.symm target ≠ ⟨n - 1, by omega⟩ := by
      intro he
      have := congrArg σ he
      simp only [Equiv.apply_symm_apply] at this
      dsimp [target] at this
      split_ifs at this with h0
      · have := congrArg Fin.val (this.trans h0); simp at this
      · exact h0 this.symm
    have := (σ.symm target).isLt
    have hval_ne : (σ.symm target).val ≠ n - 1 := fun h => hne (Fin.ext h)
    omega
  have hpos_next : ((tStepPerm hn σ).symm target).val =
      ((σ.symm target).val + (n - 2)) % (n - 1) := by
    have happ : tStepPerm hn σ ⟨((σ.symm target).val + (n - 2)) % (n - 1),
        lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ = target := by
      rw [tStepPerm_apply_lt hn σ _ (Nat.mod_lt _ (by omega))]
      have hmod : (((σ.symm target).val + (n - 2)) % (n - 1) + 1) % (n - 1) =
          (σ.symm target).val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show (σ.symm target).val + (n - 2) + 1 = (σ.symm target).val + (n - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hpos_lt]
      have : (⟨(((σ.symm target).val + (n - 2)) % (n - 1) + 1) % (n - 1),
          lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = σ.symm target := Fin.ext hmod
      rw [this, Equiv.apply_symm_apply]
    have := (tStepPerm hn σ).injective (by simpa using happ.symm :
      tStepPerm hn σ ((tStepPerm hn σ).symm target) =
        tStepPerm hn σ ⟨((σ.symm target).val + (n - 2)) % (n - 1),
          lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩)
    exact congrArg Fin.val this
  ext i
  unfold tOrbRep
  dsimp only
  rw [htarget_eq, hpos_next]
  by_cases hi : i.val < n - 1
  · rw [tStepPerm_iter_apply_lt hn _ _ i hi, tStepPerm_apply_lt hn _ _ (Nat.mod_lt _ (by omega)),
        tStepPerm_iter_apply_lt hn _ _ i hi]
    apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show i.val + ((σ.symm target).val + (n - 2)) % (n - 1) + 1 =
          i.val + 1 + ((σ.symm target).val + (n - 2)) % (n - 1) by omega,
        Nat.add_mod_mod, show i.val + 1 + ((σ.symm target).val + (n - 2)) =
          i.val + (σ.symm target).val + (n - 1) by omega,
        Nat.add_mod_right]
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
    rw [hi_eq, tStepPerm_iter_apply_last, tStepPerm_apply_last, tStepPerm_iter_apply_last]

theorem tOrbRep_w2Perm_eq_rot1 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    tOrbRep hn (w2Perm hn σ) = tOrbRep hn (rot1Perm (by omega) σ) := by
  have h := tOrbRep_tStepPerm hn (rot1Perm (by omega) σ)
  unfold tStepPerm at h
  rw [rotEndPerm_rot1Perm] at h
  exact h

/-- Each `T`-orbit hits at most `n - 1` distinct `1`-cycles. -/
theorem card_c1Rep_in_tOrb_le {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => tOrbRep hn σ = τ)).image
      (c1Rep (by omega))).card ≤ n - 1 := by
  classical
  have hsub :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => tOrbRep hn σ = τ)).image
        (c1Rep (by omega)) ⊆
      (Finset.range (n - 1)).image (fun k => c1Rep (by omega) ((tStepPerm hn)^[k] τ)) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨σ, hσ, rfl⟩
    have hrep : tOrbRep hn σ = τ := (Finset.mem_filter.mp hσ).2
    let a := (σ.symm (if σ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩)).val
    let k := (n - 1 - a % (n - 1)) % (n - 1)
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    have hperm : (tStepPerm hn)^[k] τ = σ := by
      rw [← hrep]
      change (tStepPerm hn)^[k] ((tStepPerm hn)^[a] σ) = σ
      rw [← Function.iterate_add_apply]
      ext i
      by_cases hi : i.val < n - 1
      · rw [tStepPerm_iter_apply_lt hn _ _ i hi]
        apply congrArg (fun z => (σ z).val); apply Fin.ext; dsimp only
        have hsum : (a + k) % (n - 1) = 0 := by
          have ha : a % (n - 1) < n - 1 := Nat.mod_lt a (by omega)
          dsimp [k]
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
              show a % (n - 1) + (n - 1 - a % (n - 1)) = n - 1 by omega,
              Nat.mod_self]
        rw [show k + a = a + k by omega, Nat.add_mod i.val, hsum, Nat.add_zero,
            Nat.mod_mod, Nat.mod_eq_of_lt hi]
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
        rw [hi_eq, tStepPerm_iter_apply_last]
    rw [hperm]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by rw [Finset.card_range]))

end Superperm.Common
