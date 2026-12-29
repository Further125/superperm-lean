import AlmanacDefs
import LowerBounds.SModel
import LowerBounds.SBridgeTheoremC
import Superperm.SmallN.N9WSearchCore
import Superperm.SmallN.N9WSearchCidSound
import Superperm.SmallN.N9WSearchLocal
import Superperm.SmallN.N9WSearchTop

/-!
# Unconditional Pure-Kernel Proof of `S.WStatement 9 1 55 9` & `Almanac.LowerBoundAt 9 408470`

Connects:
- `Superperm.SmallN.N9WSearchTop.safe_root` (`2,778,446` macro nodes, `904,643` collisions,
  verified with `decide +kernel` across `N9WSearchData0..15` + `run5Ge13` guard at `t = 25`),
- `Superperm.SmallN.N9WSearchCidSound` (symbolic verification of all `114` collision entries),
- `Superperm.SmallN.N9WSearchLocal` (`13` pure local dead-branch lemmas),
- `LowerBounds.SModel.modelStatement_of_wstatement`,
- `LowerBounds.SBridgeTheoremC.covers_length_ge_boundC_of_model`,

to prove unconditionally in pure core Lean 4.35.0 (`0 sorry`, `0 native_decide`, zero custom axioms):
1. `wstatement_9_1_55_9 : S.WStatement 9 1 55 9`
2. `lower_nine_408470 : Almanac.LowerBoundAt 9 408470`
-/

namespace Superperm.SmallN.N9WSearchSound

open SuperpermLowerBounds
open SuperpermLowerBounds.S
open Superperm.SmallN.N9WSearchCore
open Superperm.SmallN.N9WSearchCidSound
open Superperm.SmallN.N9WSearchLocal
open Superperm.SmallN.N9WSearchTop

local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)

/-! ## 1. Soundness of `N9WSearchLocal` -/

private theorem lmem_spec (c : Nat) : ∀ (T : List Nat), lmem c T = true → c ∈ T
  | [], h => by cases h
  | x :: xs, h => by
    change @Bool.rec (fun _ => Bool) (lmem c xs) true (Nat.beq c x) = true at h
    rw [N9WSearchCore.cond_rec] at h
    cases hb : Nat.beq c x with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact List.mem_cons_self
    | false => rw [hb] at h; exact List.mem_cons_of_mem x (lmem_spec c xs h)

/-- Every code in `T` is the class name of a word in `used`. -/
def LInv (T : List Nat) (used : List (List Nat)) : Prop :=
  ∀ x ∈ T, ∃ u ∈ used, x = canon 9 (code u)

private theorem linv_cons {T : List Nat} {used : List (List Nat)} (h : LInv T used) (v : List Nat) :
    LInv (canon 9 (code v) :: T) (used ++ [v]) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h1
  · exact ⟨v, by simp, rfl⟩
  · obtain ⟨u, hu, he⟩ := h x h1; exact ⟨u, List.mem_append_left _ hu, he⟩

private theorem linv_nil (used : List (List Nat)) : LInv [] used := fun _ h => nomatch h

private theorem linv_mono {T : List Nat} {u1 u2 : List (List Nat)} (h : LInv T u1)
    (hsub : ∀ u ∈ u1, u ∈ u2) : LInv T u2 := by
  intro x hx; obtain ⟨u, hu, he⟩ := h x hx; exact ⟨u, hsub u hu, he⟩

private theorem lmem_false_of_new {T : List Nat} {used : List (List Nat)}
    (hT : LInv T used) (hused : ∀ u ∈ used, PermW 9 u) {v : List Nat} (hv : PermW 9 v)
    (hnew : ∀ u ∈ used, ¬ u ~r v) : lmem (canon 9 (code v)) T = false := by
  rw [← Bool.not_eq_true]
  intro hm
  obtain ⟨u, hu, he⟩ := hT _ (lmem_spec _ T hm)
  exact hnew u hu (isRotated_of_canon_eq (hused u hu).2.1 hv.2.1
    ((hused u hu).lt16 (by omega)) (hv.lt16 (by omega)) he.symm)

private theorem lany_of_mem {f : (Nat × List Nat × Nat × Nat) → Bool} {c : Nat × List Nat × Nat × Nat}
    (hf : f c = true) : ∀ l, c ∈ l → lany f l = true
  | [], h => by cases h
  | x :: xs, h => by
    change @Bool.rec (fun _ => Bool) (lany f xs) true (f x) = true
    rw [N9WSearchCore.cond_rec]
    rcases List.mem_cons.mp h with rfl | h1
    · rw [hf]; rfl
    · rw [lany_of_mem hf xs h1]; cases f x <;> rfl

/-- Push the `canon 9 (code w)` of every block in `bs` onto `T`. -/
noncomputable def pushCanons (bs : List (List Nat)) (T : List Nat) : List Nat :=
  bs.foldl (fun acc w => canon 9 (code w) :: acc) T

private theorem pushCanons_nil (T : List Nat) : pushCanons [] T = T := rfl
private theorem pushCanons_cons (w : List Nat) (bs : List (List Nat)) (T : List Nat) :
    pushCanons (w :: bs) T = pushCanons bs (canon 9 (code w) :: T) := rfl

private theorem linv_pushCanons : ∀ (bs : List (List Nat)) (T : List Nat) (used : List (List Nat)),
    LInv T used → LInv (pushCanons bs T) (used ++ bs)
  | [], T, used, h => by simpa [pushCanons_nil] using h
  | w :: bs, T, used, h => by
    rw [pushCanons_cons]
    have := linv_pushCanons bs (canon 9 (code w) :: T) (used ++ [w]) (linv_cons h w)
    simpa [List.append_assoc] using this

private noncomputable def lwalkAcc (sv f m E : Nat) (T' : List Nat)
    (acc : List (Nat × List Nat × Nat × Nat)) : List (Nat × List Nat × Nat × Nat) :=
  sel(Nat.beq m 0,
    sel(Nat.beq f 1, acc, (E, T', Nat.add sv q29, 0) :: acc),
    let cost := Nat.mul A9 m
    sel(Nat.ble (Nat.add sv q29) cost, acc,
      let sv' := Nat.sub (Nat.add sv q29) cost
      sel(Nat.beq f 0,
        sel(Nat.ble sv 108, acc, (E, T', sv', sel(Nat.ble 2 m, 2, 1)) :: acc),
        (E, T', sv', sel(Nat.ble 2 m, 2, f)) :: acc)))

private theorem lwalk_succ_false (sv f m D : Nat) (T : List Nat) (acc : List (Nat × List Nat × Nat × Nat))
    (hm : lmem (canon 9 D) T = false) :
    lwalk sv f (m + 1) D T acc =
      lwalk sv f m (doorc 9 (exc 9 D)) (canon 9 D :: T) (lwalkAcc sv f m (exc 9 D) (canon 9 D :: T) acc) := by
  change sel(lmem (canon 9 D) T, acc, _) = _
  rw [N9WSearchCore.cond_rec, hm]
  rfl

private theorem lwalkAcc_mem_of_mem (sv f m E : Nat) (T' : List Nat)
    {c : Nat × List Nat × Nat × Nat} {acc : List (Nat × List Nat × Nat × Nat)}
    (h : c ∈ acc) : c ∈ lwalkAcc sv f m E T' acc := by
  unfold lwalkAcc
  repeat rw [N9WSearchCore.cond_rec]
  cases Nat.beq m 0 <;> cases Nat.beq f 1 <;> cases Nat.ble (sv.add q29) (A9.mul m) <;>
    cases Nat.beq f 0 <;> cases Nat.ble sv 108 <;> cases Nat.ble 2 m <;> simp [h]

private theorem lwalk_acc (sv f : Nat) {c : Nat × List Nat × Nat × Nat} :
    ∀ (n D : Nat) (T : List Nat) (acc : List (Nat × List Nat × Nat × Nat)),
      c ∈ acc → c ∈ lwalk sv f n D T acc
  | 0, _, _, _, h => h
  | m + 1, D, T, acc, h => by
    cases hm : lmem (canon 9 D) T with
    | true =>
      change c ∈ sel(lmem (canon 9 D) T, acc, _)
      rw [N9WSearchCore.cond_rec, hm]; exact h
    | false =>
      rw [lwalk_succ_false sv f m D T acc hm]
      exact lwalk_acc sv f m _ _ _ (lwalkAcc_mem_of_mem sv f m _ _ h)

private theorem lwalk_complete_zero (sv f : Nat) (hf1 : f ≠ 1) :
    ∀ (R : List (List Nat)) (n : Nat) (v : List Nat) (T : List Nat) (used : List (List Nat)),
      R.length ≤ n → n - R.length = 0 → (∀ w ∈ v :: R, PermW 9 w) → List.IsChain (DoorEq 9) (v :: R) →
      LInv T used → (∀ u ∈ used, PermW 9 u) →
      (∀ u ∈ used, ∀ w ∈ v :: R, ¬ u ~r w) → List.Pairwise (fun a b => ¬ a ~r b) (v :: R) →
      ∀ (acc : List (Nat × List Nat × Nat × Nat)),
        (exc 9 (code ((v :: R).getLast (List.cons_ne_nil v R))), pushCanons (v :: R) T, sv + q29, 0) ∈
          lwalk sv f (n + 1) (code v) T acc
  | [], n, v, T, used, _, hnd, hperm, _, hT, hused, hnew, _, acc => by
    have hv := hperm v List.mem_cons_self
    have hm := lmem_false_of_new hT hused hv (fun u hu => hnew u hu v List.mem_cons_self)
    have hn0 : n = 0 := by simpa using hnd
    subst hn0
    rw [lwalk_succ_false sv f 0 (code v) T acc hm]
    apply lwalk_acc
    unfold lwalkAcc
    rw [N9WSearchCore.cond_rec, show Nat.beq 0 0 = true from rfl]; dsimp only [Bool.cond_true]
    rw [N9WSearchCore.cond_rec, S.beq_false_of_ne hf1]; dsimp only [Bool.cond_false]
    rw [List.getLast_singleton, pushCanons_cons, pushCanons_nil]
    exact List.mem_cons_self
  | v' :: R', n, v, T, used, hn, hnd, hperm, hdoor, hT, hused, hnew, hpw, acc => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hv := hperm v List.mem_cons_self
    have hm := lmem_false_of_new hT hused hv (fun u hu => hnew u hu v List.mem_cons_self)
    have hdc := List.isChain_cons_cons.mp hdoor
    have hpc := List.pairwise_cons.mp hpw
    have hused' : ∀ u ∈ used ++ [v], PermW 9 u := fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hused u h
      · rw [List.mem_singleton.mp h]; exact hv
    rw [lwalk_succ_false sv f (m + 1) (code v) T acc hm,
      code_door (by omega) (by omega) hv hdc.1, List.getLast_cons (List.cons_ne_nil v' R'), pushCanons_cons]
    exact lwalk_complete_zero sv f hf1 R' m v' (canon 9 (code v) :: T) (used ++ [v])
      (by simp only [List.length_cons] at hn; omega)
      (by simp only [List.length_cons] at hnd; omega)
      (fun w hw => hperm w (List.mem_cons_of_mem _ hw)) hdc.2 (linv_cons hT v) hused'
      (fun u hu w hw => by
        rcases List.mem_append.mp hu with h | h
        · exact hnew u h w (List.mem_cons_of_mem _ hw)
        · rw [List.mem_singleton.mp h]; exact hpc.1 w hw)
      hpc.2 _

private theorem lwalk_complete_pos (sv f d : Nat) (hd : d ≠ 0) (hcost : A9 * d < sv + q29)
    (hf0 : f = 0 → 108 < sv) :
    ∀ (R : List (List Nat)) (n : Nat) (v : List Nat) (T : List Nat) (used : List (List Nat)),
      R.length ≤ n → n - R.length = d → (∀ w ∈ v :: R, PermW 9 w) → List.IsChain (DoorEq 9) (v :: R) →
      LInv T used → (∀ u ∈ used, PermW 9 u) →
      (∀ u ∈ used, ∀ w ∈ v :: R, ¬ u ~r w) → List.Pairwise (fun a b => ¬ a ~r b) (v :: R) →
      ∀ (acc : List (Nat × List Nat × Nat × Nat)),
        (exc 9 (code ((v :: R).getLast (List.cons_ne_nil v R))), pushCanons (v :: R) T,
          sv + q29 - A9 * d, flagStep f d) ∈
          lwalk sv f (n + 1) (code v) T acc
  | [], n, v, T, used, _, hnd, hperm, _, hT, hused, hnew, _, acc => by
    have hv := hperm v List.mem_cons_self
    have hm := lmem_false_of_new hT hused hv (fun u hu => hnew u hu v List.mem_cons_self)
    have hn : n = d := by simpa using hnd
    subst hn
    rw [lwalk_succ_false sv f n (code v) T acc hm]
    apply lwalk_acc
    unfold lwalkAcc
    rw [N9WSearchCore.cond_rec, S.beq_false_of_ne hd]; dsimp only [Bool.cond_false]
    rw [N9WSearchCore.cond_rec, show (sv.add q29).ble (A9.mul n) = false from ble_false_of_lt hcost]
    dsimp only [Bool.cond_false]
    rw [List.getLast_singleton, pushCanons_cons, pushCanons_nil]
    by_cases hf : f = 0
    · have hsv : 108 < sv := hf0 hf
      rw [N9WSearchCore.cond_rec, show Nat.beq f 0 = true by rw [hf]; rfl]; dsimp only [Bool.cond_true]
      rw [N9WSearchCore.cond_rec, ble_false_of_lt hsv]; dsimp only [Bool.cond_false]
      have hfl : flagStep f n = bif Nat.ble 2 n then 2 else 1 := by
        unfold flagStep
        rw [ite_eq_right_iff.mpr (fun h => absurd h hd), hf]
        cases h2 : Nat.ble 2 n with
        | true => rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.le_of_ble_eq_true h2) h)]; rfl
        | false =>
          rw [ite_eq_right_iff.mpr (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h2; cases h2)]; rfl
      rw [hfl, N9WSearchCore.cond_rec]
      exact List.mem_cons_self
    · rw [N9WSearchCore.cond_rec, S.beq_false_of_ne hf]; dsimp only [Bool.cond_false]
      have hfl : flagStep f n = bif Nat.ble 2 n then 2 else f := by
        unfold flagStep
        rw [ite_eq_right_iff.mpr (fun h => absurd h hd)]
        cases h2 : Nat.ble 2 n with
        | true => rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.le_of_ble_eq_true h2) h)]; rfl
        | false =>
          rw [ite_eq_right_iff.mpr (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h2; cases h2),
            ite_eq_right_iff.mpr (fun h => absurd h hf)]; rfl
      rw [hfl, N9WSearchCore.cond_rec]
      exact List.mem_cons_self
  | v' :: R', n, v, T, used, hn, hnd, hperm, hdoor, hT, hused, hnew, hpw, acc => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hv := hperm v List.mem_cons_self
    have hm := lmem_false_of_new hT hused hv (fun u hu => hnew u hu v List.mem_cons_self)
    have hdc := List.isChain_cons_cons.mp hdoor
    have hpc := List.pairwise_cons.mp hpw
    have hused' : ∀ u ∈ used ++ [v], PermW 9 u := fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hused u h
      · rw [List.mem_singleton.mp h]; exact hv
    rw [lwalk_succ_false sv f (m + 1) (code v) T acc hm,
      code_door (by omega) (by omega) hv hdc.1, List.getLast_cons (List.cons_ne_nil v' R'), pushCanons_cons]
    exact lwalk_complete_pos sv f d hd hcost hf0 R' m v' (canon 9 (code v) :: T) (used ++ [v])
      (by simp only [List.length_cons] at hn; omega)
      (by simp only [List.length_cons] at hnd; omega)
      (fun w hw => hperm w (List.mem_cons_of_mem _ hw)) hdc.2 (linv_cons hT v) hused'
      (fun u hu w hw => by
        rcases List.mem_append.mp hu with h | h
        · exact hnew u h w (List.mem_cons_of_mem _ hw)
        · rw [List.mem_singleton.mp h]; exact hpc.1 w hw)
      hpc.2 _

private theorem seamWord9_eq_formula (y a b c0 : Nat) (Y : List Nat)
    (hp0 : y % pw 6 = code Y) (hp1 : y / pw 8 = a)
    (hp2 : y / pw 7 % 16 = b) (hp3 : y / pw 6 % 16 = c0) :
    seamWord9 y 0 = code Y * 4096 + (a * 256 + b * 16 + c0) ∧
    seamWord9 y 1 = code Y * 4096 + (a * 256 + c0 * 16 + b) ∧
    seamWord9 y 2 = code Y * 4096 + (b * 256 + a * 16 + c0) ∧
    seamWord9 y 3 = code Y * 4096 + (b * 256 + c0 * 16 + a) ∧
    seamWord9 y 4 = code Y * 4096 + (c0 * 256 + a * 16 + b) ∧
    seamWord9 y 5 = code Y * 4096 + (c0 * 256 + b * 16 + a) := by
  have m0 : Nat.mod y (pw 6) = code Y := hp0
  have m1 : Nat.div y (pw 8) = a := hp1
  have m2 : Nat.mod (Nat.div y (pw 7)) 16 = b := hp2
  have m3 : Nat.mod (Nat.div y (pw 6)) 16 = c0 := hp3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [seamWord9, N9WSearchCore.cond_rec]; rw [m0, m1, m2, m3]; rfl)

private theorem seam_index_exists {last v : List Nat} (hlast : PermW 9 last) (hv : PermW 9 v)
    (hseam : WLink 9 3 last v) :
    ∃ si < 6, seamWord9 (exc 9 (code last)) si = code v := by
  have hx : PermW 9 (last.rotate 8) := hlast.rotate 8
  obtain ⟨a, b, c0, Y, t0, t1, t2, hxe, hYl, hve, ht0, ht1, ht2, h01, h02, h12⟩ :=
    seam_cases (k := 9) (by omega) hx hv hseam
  have hy' : exc 9 (code last) = code (a :: b :: c0 :: Y) := by
    rw [exc_code 9 last hlast.2.1 (hlast.lt16 (by omega)) (by omega), hxe]
  have hd : ∀ z ∈ a :: b :: c0 :: Y, z < 16 := by rw [← hxe]; exact hx.lt16 (by omega)
  obtain ⟨hp0, hp1, hp2, hp3⟩ := six_parts 9 a b c0 Y hYl hd (by omega)
  have hfs := seamWord9_eq_formula (code (a :: b :: c0 :: Y)) a b c0 Y hp0 hp1 hp2 hp3
  have hcv : code v = code Y * 4096 + (t0 * 256 + t1 * 16 + t2) := by rw [hve, code_append3]
  rw [hy', hcv]
  rcases ht0 with h0 | h0 | h0
  · rcases ht1 with h1 | h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rcases ht2 with h2 | h2 | h2
      · exact absurd (h0.trans h2.symm) h02
      · exact absurd (h1.trans h2.symm) h12
      · exact ⟨0, by decide, by rw [h0, h1, h2]; exact hfs.1⟩
    · rcases ht2 with h2 | h2 | h2
      · exact absurd (h0.trans h2.symm) h02
      · exact ⟨1, by decide, by rw [h0, h1, h2]; exact hfs.2.1⟩
      · exact absurd (h1.trans h2.symm) h12
  · rcases ht1 with h1 | h1 | h1
    · rcases ht2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) h12
      · exact absurd (h0.trans h2.symm) h02
      · exact ⟨2, by decide, by rw [h0, h1, h2]; exact hfs.2.2.1⟩
    · exact absurd (h0.trans h1.symm) h01
    · rcases ht2 with h2 | h2 | h2
      · exact ⟨3, by decide, by rw [h0, h1, h2]; exact hfs.2.2.2.1⟩
      · exact absurd (h0.trans h2.symm) h02
      · exact absurd (h1.trans h2.symm) h12
  · rcases ht1 with h1 | h1 | h1
    · rcases ht2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) h12
      · exact ⟨4, by decide, by rw [h0, h1, h2]; exact hfs.2.2.2.2.1⟩
      · exact absurd (h0.trans h2.symm) h02
    · rcases ht2 with h2 | h2 | h2
      · exact ⟨5, by decide, by rw [h0, h1, h2]; exact hfs.2.2.2.2.2⟩
      · exact absurd (h1.trans h2.symm) h12
      · exact absurd (h0.trans h2.symm) h02
    · exact absurd (h0.trans h1.symm) h01

private theorem lgo_succ (fuel y : Nat) (T : List Nat) (sv f : Nat) :
    lgo (fuel + 1) y T sv f =
      (sel(Nat.beq f 2, sel(Nat.ble 74 sv, true, false), false) ||
      (lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y 0) T []) ||
       lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y 1) T []) ||
       lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y 2) T []) ||
       lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y 3) T []) ||
       lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y 4) T []) ||
       lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) (lwalk sv f 8 (seamWord9 y 5) T []))) := rfl

/-- Key local soundness theorem: if `lgo fuel y T (N + 108 - P) f = false`, NO violating window
can continue from `(last, used, pre)`. -/
theorem lgo_sound :
    ∀ (fuel : Nat) (rest : List (List (List Nat))) (last : List Nat) (used : List (List Nat))
      (T : List Nat) (pre : List Nat),
      PermW 9 last → (∀ u ∈ used, PermW 9 u) → LInv T used →
      A9 * pre.sum < q29 * pre.length + C29 →
      Cont 9 last used rest →
      Viol 9 A9 q29 C19 bn9 (pre ++ rest.map (fun Q => 9 - 1 - Q.length)) →
      lgo fuel (exc 9 (code last)) T (q29 * pre.length + C29 - A9 * pre.sum) (flagOf pre) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, rest, last, used, T, pre, hlast, hused, hT, hsc, hcont, hviol => by
    rw [lgo_succ]
    cases rest with
    | nil =>
      simp only [List.map_nil, List.append_nil] at hviol
      have hf2 := flag_window hviol.win
      have hv := hviol.viol
      have hsv : 74 ≤ q29 * pre.length + C29 - A9 * pre.sum := by
        show 74 ≤ 18 * pre.length + 108 - 53 * pre.sum
        have : 53 * pre.sum + 55 < 18 * pre.length + 90 := hv
        omega
      rw [N9WSearchCore.cond_rec, show Nat.beq (flagOf pre) 2 = true by rw [hf2]; rfl]
      dsimp only [Bool.cond_true]
      rw [N9WSearchCore.cond_rec, Nat.ble_eq_true_of_le hsv]; rfl
    | cons Q rest' =>
      cases Q with
      | nil => exact hcont.elim
      | cons v R =>
        obtain ⟨hR, hperm, hseam, hdoor, hnew, hpw, hcont'⟩ := hcont
        obtain ⟨si, hsi, hsw⟩ := seam_index_exists hlast (hperm v List.mem_cons_self) hseam
        let d := 7 - R.length
        have hde : 9 - 1 - (v :: R).length = d := by simp only [List.length_cons, d]; omega
        have hpre'' : pre ++ ((v :: R) :: rest').map (fun Q => 9 - 1 - Q.length) =
            (pre ++ [d]) ++ rest'.map (fun Q => 9 - 1 - Q.length) := by simp only [List.map_cons, hde, List.append_assoc, List.singleton_append]
        have hlastQ : PermW 9 ((v :: R).getLast (List.cons_ne_nil v R)) := hperm _ (List.getLast_mem _)
        have hused' : ∀ u ∈ used ++ v :: R, PermW 9 u := by
          intro u hu
          rcases List.mem_append.mp hu with h | h
          · exact hused u h
          · exact hperm u h
        have hsc' : A9 * (pre ++ [d]).sum < q29 * (pre ++ [d]).length + C29 := by
          by_cases hd0 : d = 0
          · rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
              Nat.mul_add, Nat.mul_add, Nat.mul_one, hd0, Nat.mul_zero, Nat.add_zero]; omega
          · exact score_lt (by decide : q29 ≤ A9) (by decide : C19 ≤ C29) (by rfl : C29 = q29 * (9 - 3))
              hviol (rest'.map (fun Q => 9 - 1 - Q.length)) (pre ++ [d])
              (by rw [← hpre'']) ⟨pre, d, rfl, by omega⟩
        have hsv_eq : q29 * (pre ++ [d]).length + C29 - A9 * (pre ++ [d]).sum =
            (q29 * pre.length + C29 - A9 * pre.sum) + q29 - A9 * d := by
          rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
            Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        have hih := lgo_sound fuel rest' ((v :: R).getLast (List.cons_ne_nil v R))
          (used ++ v :: R) (pushCanons (v :: R) T) (pre ++ [d]) hlastQ hused'
          (linv_pushCanons (v :: R) T used hT) hsc' hcont' (by rwa [← hpre''])
        rw [hsv_eq, flagOf_concat] at hih
        have hmem : (exc 9 (code ((v :: R).getLast (List.cons_ne_nil v R))), pushCanons (v :: R) T,
            (q29 * pre.length + C29 - A9 * pre.sum) + q29 - A9 * d, flagStep (flagOf pre) d) ∈
            lwalk (q29 * pre.length + C29 - A9 * pre.sum) (flagOf pre) 8 (seamWord9 (exc 9 (code last)) si) T [] := by
          rw [hsw]
          by_cases hd0 : d = 0
          · have hf1 : flagOf pre ≠ 1 := flag_before_full (by
              have hw := hviol.win; rw [hpre'', hd0, List.append_assoc, List.singleton_append] at hw; exact hw)
            have h0 := lwalk_complete_zero (q29 * pre.length + C29 - A9 * pre.sum) (flagOf pre) hf1
              R 7 v T used hR hd0 hperm hdoor hT hused hnew hpw []
            rw [hd0, Nat.mul_zero, Nat.sub_zero, flagStep_zero]
            exact h0
          · have hcost : A9 * d < (q29 * pre.length + C29 - A9 * pre.sum) + q29 := by
              rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
                Nat.mul_add, Nat.mul_add, Nat.mul_one] at hsc'; omega
            have hf0 : flagOf pre = 0 → 108 < q29 * pre.length + C29 - A9 * pre.sum := by
              intro h0
              obtain ⟨p, hp⟩ := flag_zero h0
              have hn := hviol.neg pre (d :: rest'.map (fun Q => 9 - 1 - Q.length))
                (by simp only [List.map_cons, hde]) ⟨p, hp⟩ ⟨d, _, rfl, by omega⟩
              change 53 * pre.sum < 18 * pre.length at hn
              show 108 < 18 * pre.length + 108 - 53 * pre.sum; omega
            exact lwalk_complete_pos (q29 * pre.length + C29 - A9 * pre.sum) (flagOf pre) d hd0 hcost hf0
              R 7 v T used hR rfl hperm hdoor hT hused hnew hpw []
        have hany : lany (fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2)
            (lwalk (q29 * pre.length + C29 - A9 * pre.sum) (flagOf pre) 8 (seamWord9 (exc 9 (code last)) si) T []) = true :=
          lany_of_mem (f := fun c => lgo fuel c.1 c.2.1 c.2.2.1 c.2.2.2) hih _ hmem
        have hsi6 : si = 0 ∨ si = 1 ∨ si = 2 ∨ si = 3 ∨ si = 4 ∨ si = 5 := by omega
        rcases hsi6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hany]; simp only [Bool.or_true, Bool.true_or])

private noncomputable def skipWalk (fuel sv f si allowSi allowMask : Nat) :
    Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → List Nat → Bool)
    (fun _ _ => false)
    (fun m ih D T' =>
      let cn := canon 9 D
      sel(lmem cn T', false,
        let E := exc 9 D; let T'' := cn :: T'
        let skip := sel(Nat.beq si allowSi, Nat.beq (Nat.land (Nat.shiftRight allowMask m) 1) 1, false)
        let bad := sel(skip, false,
          sel(Nat.beq m 0, sel(Nat.beq f 1, false, lcheckExcept.ih_call fuel E T'' (Nat.add sv q29) 0),
            let cost := Nat.mul A9 m
            sel(Nat.ble (Nat.add sv q29) cost, false,
              let sv' := Nat.sub (Nat.add sv q29) cost
              sel(Nat.beq f 0, sel(Nat.ble sv 108, false, lcheckExcept.ih_call fuel E T'' sv' (sel(Nat.ble 2 m, 2, 1))),
                lcheckExcept.ih_call fuel E T'' sv' (sel(Nat.ble 2 m, 2, f))))))
        bad || ih (doorc 9 E) T''))

private theorem lcheckExcept_eq_skip (fuel y : Nat) (T : List Nat) (sv f allowSi allowMask : Nat) :
    lcheckExcept fuel y T sv f allowSi allowMask =
      !((((((skipWalk fuel sv f 0 allowSi allowMask 8 (seamWord9 y 0) T ||
        skipWalk fuel sv f 1 allowSi allowMask 8 (seamWord9 y 1) T) ||
        skipWalk fuel sv f 2 allowSi allowMask 8 (seamWord9 y 2) T) ||
        skipWalk fuel sv f 3 allowSi allowMask 8 (seamWord9 y 3) T) ||
        skipWalk fuel sv f 4 allowSi allowMask 8 (seamWord9 y 4) T) ||
        skipWalk fuel sv f 5 allowSi allowMask 8 (seamWord9 y 5) T)) := rfl

private theorem skipWalk_succ (fuel sv f si allowSi allowMask m D : Nat) (T : List Nat) :
    skipWalk fuel sv f si allowSi allowMask (m + 1) D T =
      sel(lmem (canon 9 D) T, false,
        let E := exc 9 D; let T'' := canon 9 D :: T
        let skip := sel(Nat.beq si allowSi, Nat.beq (Nat.land (Nat.shiftRight allowMask m) 1) 1, false)
        let bad := sel(skip, false,
          sel(Nat.beq m 0, sel(Nat.beq f 1, false, lcheckExcept.ih_call fuel E T'' (Nat.add sv q29) 0),
            let cost := Nat.mul A9 m
            sel(Nat.ble (Nat.add sv q29) cost, false,
              let sv' := Nat.sub (Nat.add sv q29) cost
              sel(Nat.beq f 0, sel(Nat.ble sv 108, false, lcheckExcept.ih_call fuel E T'' sv' (sel(Nat.ble 2 m, 2, 1))),
                lcheckExcept.ih_call fuel E T'' sv' (sel(Nat.ble 2 m, 2, f))))))
        bad || skipWalk fuel sv f si allowSi allowMask m (doorc 9 E) T'') := rfl

private theorem skipWalk_true (fuel sv f si allowSi allowMask d : Nat)
    (hskip : sel(Nat.beq si allowSi, Nat.beq (Nat.land (Nat.shiftRight allowMask d) 1) 1, false) = false)
    (hf1 : d = 0 → f ≠ 1) (hcost : d ≠ 0 → A9 * d < sv + q29) (hf0 : d ≠ 0 → f = 0 → 108 < sv) :
    ∀ (R : List (List Nat)) (n : Nat) (v : List Nat) (T : List Nat) (used : List (List Nat)),
      R.length ≤ n → n - R.length = d → (∀ w ∈ v :: R, PermW 9 w) →
      List.IsChain (DoorEq 9) (v :: R) → LInv T used → (∀ u ∈ used, PermW 9 u) →
      (∀ u ∈ used, ∀ w ∈ v :: R, ¬ u ~r w) → List.Pairwise (fun a b => ¬ a ~r b) (v :: R) →
      lgo fuel (exc 9 (code ((v :: R).getLast (List.cons_ne_nil v R)))) (pushCanons (v :: R) T)
        (sv + q29 - A9 * d) (flagStep f d) = true →
      skipWalk fuel sv f si allowSi allowMask (n + 1) (code v) T = true
  | [], n, v, T, used, _, hnd, hperm, _, hT, hused, hnew, _, hgo => by
    have hv := hperm v List.mem_cons_self
    have hm := lmem_false_of_new hT hused hv (fun u hu => hnew u hu v List.mem_cons_self)
    have hn : n = d := by simpa using hnd
    subst hn
    simp only [List.getLast_singleton, pushCanons_cons, pushCanons_nil] at hgo
    rw [skipWalk_succ, N9WSearchCore.cond_rec, hm]; dsimp only [Bool.cond_false]
    rw [N9WSearchCore.cond_rec, hskip]; dsimp only [Bool.cond_false]
    have hbad : sel(Nat.beq n 0, sel(Nat.beq f 1, false, lcheckExcept.ih_call fuel (exc 9 (code v)) (canon 9 (code v) :: T) (Nat.add sv q29) 0),
        let cost := Nat.mul A9 n
        sel(Nat.ble (Nat.add sv q29) cost, false,
          let sv' := Nat.sub (Nat.add sv q29) cost
          sel(Nat.beq f 0, sel(Nat.ble sv 108, false, lcheckExcept.ih_call fuel (exc 9 (code v)) (canon 9 (code v) :: T) sv' (sel(Nat.ble 2 n, 2, 1))),
            lcheckExcept.ih_call fuel (exc 9 (code v)) (canon 9 (code v) :: T) sv' (sel(Nat.ble 2 n, 2, f))))) = true := by
      by_cases hn0 : n = 0
      · subst hn0
        simp only [N9WSearchCore.cond_rec, show Nat.beq 0 0 = true from rfl, S.beq_false_of_ne (hf1 rfl)]
        dsimp only [Bool.cond_true, Bool.cond_false, lcheckExcept.ih_call]
        rw [Nat.mul_zero, Nat.sub_zero, flagStep_zero] at hgo
        exact hgo
      · simp only [N9WSearchCore.cond_rec, S.beq_false_of_ne hn0]
        rw [show (sv.add q29).ble (A9.mul n) = false from ble_false_of_lt (hcost hn0)]
        dsimp only [Bool.cond_false]
        by_cases hf : f = 0
        · rw [show Nat.beq f 0 = true by rw [hf]; rfl]; dsimp only [Bool.cond_true]
          rw [ble_false_of_lt (hf0 hn0 hf)]; dsimp only [Bool.cond_false]
          have hfl : flagStep f n = bif Nat.ble 2 n then 2 else 1 := by
            unfold flagStep
            rw [if_neg hn0, hf]
            cases h2 : Nat.ble 2 n with
            | true => rw [if_pos (Nat.le_of_ble_eq_true h2)]; rfl
            | false =>
              rw [if_neg (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h2; cases h2)]; rfl
          rw [lcheckExcept.ih_call]
          rwa [hfl] at hgo
        · rw [S.beq_false_of_ne hf]; dsimp only [Bool.cond_false]
          have hfl : flagStep f n = bif Nat.ble 2 n then 2 else f := by
            unfold flagStep
            rw [if_neg hn0]
            cases h2 : Nat.ble 2 n with
            | true => rw [if_pos (Nat.le_of_ble_eq_true h2)]; rfl
            | false =>
              rw [if_neg (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h2; cases h2), if_neg hf]; rfl
          rw [lcheckExcept.ih_call]
          rwa [hfl] at hgo
    exact (Bool.or_eq_true _ _).mpr (Or.inl hbad)
  | v' :: R', n, v, T, used, hn, hnd, hperm, hdoor, hT, hused, hnew, hpw, hgo => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hv := hperm v List.mem_cons_self
    have hm := lmem_false_of_new hT hused hv (fun u hu => hnew u hu v List.mem_cons_self)
    have hdc := List.isChain_cons_cons.mp hdoor
    have hpc := List.pairwise_cons.mp hpw
    have hused' : ∀ u ∈ used ++ [v], PermW 9 u := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact hused u h
      · rw [List.mem_singleton.mp h]; exact hv
    rw [List.getLast_cons (List.cons_ne_nil v' R'), pushCanons_cons] at hgo
    have hih := skipWalk_true fuel sv f si allowSi allowMask d hskip hf1 hcost hf0
      R' m v' (canon 9 (code v) :: T) (used ++ [v])
      (by simp only [List.length_cons] at hn; omega)
      (by simp only [List.length_cons] at hnd; omega)
      (fun w hw => hperm w (List.mem_cons_of_mem _ hw)) hdc.2 (linv_cons hT v) hused'
      (fun u hu w hw => by
        rcases List.mem_append.mp hu with h | h
        · exact hnew u h w (List.mem_cons_of_mem _ hw)
        · rw [List.mem_singleton.mp h]; exact hpc.1 w hw)
      hpc.2 hgo
    rw [skipWalk_succ, N9WSearchCore.cond_rec, hm]; dsimp only [Bool.cond_false]
    rw [code_door (by omega) (by omega) hv hdc.1]
    exact (Bool.or_eq_true _ _).mpr (Or.inr hih)

/-- Soundness of `lcheckExcept`: any valid piece `(v :: R)` MUST match `allowSi` and `allowMask`. -/
theorem lcheckExcept_sound (fuel : Nat) (last : List Nat) (used : List (List Nat))
    (T : List Nat) (pre : List Nat) (allowSi allowMask : Nat)
    (v : List Nat) (R : List (List Nat)) (rest' : List (List (List Nat)))
    (hlast : PermW 9 last) (hused : ∀ u ∈ used, PermW 9 u) (hT : LInv T used)
    (hsc : A9 * pre.sum < q29 * pre.length + C29)
    (hcont : Cont 9 last used ((v :: R) :: rest'))
    (hviol : Viol 9 A9 q29 C19 bn9 (pre ++ ((v :: R) :: rest').map (fun Q => 9 - 1 - Q.length)))
    (hchk : lcheckExcept fuel (exc 9 (code last)) T (q29 * pre.length + C29 - A9 * pre.sum)
      (flagOf pre) allowSi allowMask = true) :
    ∃ si < 6, seamWord9 (exc 9 (code last)) si = code v ∧
      si = allowSi ∧ Nat.land (Nat.shiftRight allowMask (7 - R.length)) 1 = 1 := by
  obtain ⟨hR, hperm, hseam, hdoor, hnew, hpw, hcont'⟩ := hcont
  obtain ⟨si, hsi, hsw⟩ := seam_index_exists hlast (hperm v List.mem_cons_self) hseam
  refine ⟨si, hsi, hsw, ?_⟩
  by_contra hnot
  let d := 7 - R.length
  have hde : 9 - 1 - (v :: R).length = d := by simp only [List.length_cons, d]; omega
  have hpre'' : pre ++ ((v :: R) :: rest').map (fun Q => 9 - 1 - Q.length) =
      (pre ++ [d]) ++ rest'.map (fun Q => 9 - 1 - Q.length) := by
    simp only [List.map_cons, hde, List.append_assoc, List.singleton_append]
  have hskip : sel(Nat.beq si allowSi, Nat.beq (Nat.land (Nat.shiftRight allowMask d) 1) 1, false) = false := by
    rw [N9WSearchCore.cond_rec]
    cases hs : Nat.beq si allowSi with
    | false => rfl
    | true =>
      dsimp only [Bool.cond_true]
      exact S.beq_false_of_ne (fun h1 => hnot ⟨Nat.eq_of_beq_eq_true hs, h1⟩)
  have hsc' : A9 * (pre ++ [d]).sum < q29 * (pre ++ [d]).length + C29 := by
    by_cases hd0 : d = 0
    · rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
        Nat.mul_add, Nat.mul_add, Nat.mul_one, hd0, Nat.mul_zero, Nat.add_zero]; omega
    · exact score_lt (by decide : q29 ≤ A9) (by decide : C19 ≤ C29) (by rfl : C29 = q29 * (9 - 3))
        hviol (rest'.map (fun Q => 9 - 1 - Q.length)) (pre ++ [d])
        (by rw [← hpre'']) ⟨pre, d, rfl, by omega⟩
  have hsv_eq : q29 * (pre ++ [d]).length + C29 - A9 * (pre ++ [d]).sum =
      (q29 * pre.length + C29 - A9 * pre.sum) + q29 - A9 * d := by
    rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
      Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have hgo := lgo_sound fuel rest' ((v :: R).getLast (List.cons_ne_nil v R))
    (used ++ v :: R) (pushCanons (v :: R) T) (pre ++ [d])
    (hperm _ (List.getLast_mem _))
    (fun u hu => by rcases List.mem_append.mp hu with h | h; exact hused u h; exact hperm u h)
    (linv_pushCanons (v :: R) T used hT) hsc' hcont' (by rwa [← hpre''])
  rw [hsv_eq, flagOf_concat] at hgo
  have hf1 : d = 0 → flagOf pre ≠ 1 := fun hd0 => flag_before_full (by
    have hw := hviol.win; rw [hpre'', hd0, List.append_assoc, List.singleton_append] at hw; exact hw)
  have hcost : d ≠ 0 → A9 * d < (q29 * pre.length + C29 - A9 * pre.sum) + q29 := by
    intro _
    rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
      Nat.mul_add, Nat.mul_add, Nat.mul_one] at hsc'; omega
  have hf0 : d ≠ 0 → flagOf pre = 0 → 108 < q29 * pre.length + C29 - A9 * pre.sum := by
    intro _ h0
    obtain ⟨p, hp⟩ := flag_zero h0
    have hn := hviol.neg pre (d :: rest'.map (fun Q => 9 - 1 - Q.length))
      (by simp only [List.map_cons, hde]) ⟨p, hp⟩ ⟨d, _, rfl, by omega⟩
    change 53 * pre.sum < 18 * pre.length at hn
    show 108 < 18 * pre.length + 108 - 53 * pre.sum; omega
  have hsw_true := skipWalk_true fuel (q29 * pre.length + C29 - A9 * pre.sum) (flagOf pre)
    si allowSi allowMask d hskip hf1 hcost hf0 R 7 v T used hR rfl hperm hdoor hT hused hnew hpw hgo
  rw [← hsw] at hsw_true
  rw [lcheckExcept_eq_skip] at hchk
  have hsi6 : si = 0 ∨ si = 1 ∨ si = 2 ∨ si = 3 ∨ si = 4 ∨ si = 5 := by omega
  rcases hsi6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hsw_true] at hchk; simp only [Bool.or_true, Bool.true_or, Bool.not_true] at hchk; cases hchk)

theorem lcheckRange_get : ∀ (count fuel y : Nat) (T : List Nat) (svLo f allowSi allowMask sv : Nat),
    lcheckRange count fuel y T svLo f allowSi allowMask = true →
    svLo ≤ sv → sv < svLo + 2 * count → (sv - svLo) % 2 = 0 →
    lcheckExcept fuel y T sv f allowSi allowMask = true
  | 0, _, _, _, _, _, _, _, _, _, hlo, hhi, _ => by omega
  | count + 1, fuel, y, T, svLo, f, allowSi, allowMask, sv, h, hlo, hhi, hpar => by
    change (lcheckExcept fuel y T svLo f allowSi allowMask &&
      lcheckRange count fuel y T (Nat.add svLo 2) f allowSi allowMask) = true at h
    have h' := (Bool.and_eq_true _ _).mp h
    by_cases he : sv = svLo
    · rw [he]; exact h'.1
    · exact lcheckRange_get count fuel y T (svLo + 2) f allowSi allowMask sv h'.2
        (by omega) (by omega) (by omega)

/-! ## 2. Exact `9`-Symbol Representation & Fast Pure-`Nat` Arithmetic -/

/-- Unpack a `24`-bit tail (`8 × 3`-bit digits `0..7`) into `[9, d0+1, …, d7+1]`. -/
def unpack9 (y24 : Nat) : List Nat :=
  [9,
   Nat.succ (Nat.land (Nat.shiftRight y24 21) 7),
   Nat.succ (Nat.land (Nat.shiftRight y24 18) 7),
   Nat.succ (Nat.land (Nat.shiftRight y24 15) 7),
   Nat.succ (Nat.land (Nat.shiftRight y24 12) 7),
   Nat.succ (Nat.land (Nat.shiftRight y24 9) 7),
   Nat.succ (Nat.land (Nat.shiftRight y24 6) 7),
   Nat.succ (Nat.land (Nat.shiftRight y24 3) 7),
   Nat.succ (Nat.land y24 7)]

/-- Permute a `9`-symbol word `w` by index list `q`. -/
def permIdx (q w : List Nat) : List Nat := q.map (fun i => w.getD i 0)

private theorem lor_shiftLeft_eq_add (a b s : Nat) (hb : b < 2 ^ s) :
    Nat.lor (Nat.shiftLeft a s) b = a * 2 ^ s + b := by
  change (a <<< s) ||| b = a * 2 ^ s + b
  rw [Nat.shiftLeft_eq]
  induction s generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp
  | succ s ih =>
    have hdiv : b / 2 < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hb; exact hb
    have he1 : a * 2 ^ (s + 1) = 2 * (a * 2 ^ s) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    have he2 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      rw [he1, he2, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h0 : (2 * (a * 2 ^ s)) % 2 = 0 := Nat.mul_mod_right 2 _
      have h1 : (2 * (b / 2) + b % 2) % 2 = b % 2 := by rw [Nat.mul_add_mod]; exact Nat.mod_mod b 2
      have h2 : (2 * (a * 2 ^ s) + (2 * (b / 2) + b % 2)) % 2 = b % 2 := by
        rw [Nat.mul_add_mod]; exact h1
      rw [h0, h1, h2]; simp
    | succ j =>
      rw [he1, he2, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hL : (2 * (a * 2 ^ s)) / 2 = a * 2 ^ s := Nat.mul_div_cancel_left _ (by omega)
      have hR : (2 * (b / 2) + b % 2) / 2 = b / 2 := by
        rw [Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt (Nat.mod_lt b (by omega)), Nat.add_zero]
      have hS : (2 * (a * 2 ^ s) + (2 * (b / 2) + b % 2)) / 2 = a * 2 ^ s + b / 2 := by
        rw [Nat.mul_add_div (by omega : 0 < 2), hR]
      rw [hL, hR, hS, ← Nat.testBit_or, ih (b / 2) hdiv]

private theorem land_pow2_sub_one (x s : Nat) : Nat.land x (2 ^ s - 1) = x % 2 ^ s := by
  change x &&& (2 ^ s - 1) = x % 2 ^ s
  exact Nat.and_two_pow_sub_one_eq_mod x s

private theorem shr_eq_div (x s : Nat) : Nat.shiftRight x s = x / 2 ^ s :=
  Nat.shiftRight_eq_div_pow x s

private theorem land3_lt_8 (x : Nat) : Nat.land x 7 < 8 := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, land_pow2_sub_one]
  exact Nat.mod_lt x (by omega)

private theorem unpack9_len (y : Nat) : (unpack9 y).length = 9 := rfl

private theorem unpack9_lt16 (y : Nat) : ∀ a ∈ unpack9 y, a < 16 := by
  intro a ha
  unfold unpack9 at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · have := land3_lt_8 (Nat.shiftRight y 21); omega
  · have := land3_lt_8 (Nat.shiftRight y 18); omega
  · have := land3_lt_8 (Nat.shiftRight y 15); omega
  · have := land3_lt_8 (Nat.shiftRight y 12); omega
  · have := land3_lt_8 (Nat.shiftRight y 9); omega
  · have := land3_lt_8 (Nat.shiftRight y 6); omega
  · have := land3_lt_8 (Nat.shiftRight y 3); omega
  · have := land3_lt_8 y; omega

private theorem unpack9_ne_zero_of_perm {y : Nat} (hp : PermW 9 (unpack9 y)) : y ≠ 0 := by
  intro h0; subst h0
  have h2 : 2 ∈ unpack9 0 := (hp.2.2 2).mpr ⟨by omega, by omega⟩
  have hn : 2 ∉ unpack9 0 := by decide
  exact hn h2

private def p8 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  ((((((a0 * 8 + a1) * 8 + a2) * 8 + a3) * 8 + a4) * 8 + a5) * 8 + a6) * 8 + a7

private theorem eq_pack8 (y : Nat) (hy : y < 2 ^ 24) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 : Nat,
      d0 < 8 ∧ d1 < 8 ∧ d2 < 8 ∧ d3 < 8 ∧ d4 < 8 ∧ d5 < 8 ∧ d6 < 8 ∧ d7 < 8 ∧
      y = p8 d0 d1 d2 d3 d4 d5 d6 d7 := by
  have step : ∀ x n : Nat, x < 8 ^ (n + 1) → x / 8 < 8 ^ n ∧ x % 8 < 8 ∧ (x / 8) * 8 + x % 8 = x := by
    intro x n hx; refine ⟨by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hx; exact hx,
      Nat.mod_lt x (by omega), by have := Nat.div_add_mod x 8; omega⟩
  obtain ⟨q6, h7, e6⟩ := step y 7 (by change y < 16777216 at hy ⊢; exact hy)
  obtain ⟨q5, h6, e5⟩ := step (y / 8) 6 q6
  obtain ⟨q4, h5, e4⟩ := step (y / 8 / 8) 5 q5
  obtain ⟨q3, h4, e3⟩ := step (y / 8 / 8 / 8) 4 q4
  obtain ⟨q2, h3, e2⟩ := step (y / 8 / 8 / 8 / 8) 3 q3
  obtain ⟨q1, h2, e1⟩ := step (y / 8 / 8 / 8 / 8 / 8) 2 q2
  obtain ⟨q0, h1, e0⟩ := step (y / 8 / 8 / 8 / 8 / 8 / 8) 1 q1
  have h0 : y / 8 / 8 / 8 / 8 / 8 / 8 / 8 < 8 := by simpa using q0
  refine ⟨y/8/8/8/8/8/8/8, (y/8/8/8/8/8/8)%8, (y/8/8/8/8/8)%8, (y/8/8/8/8)%8,
    (y/8/8/8)%8, (y/8/8)%8, (y/8)%8, y%8, h0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  unfold p8; rw [e0, e1, e2, e3, e4, e5, e6]

private theorem p8_div8_mod (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (_h0 : a0 < 8) (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8)
    (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8) (h7 : a7 < 8) :
    p8 a0 a1 a2 a3 a4 a5 a6 a7 / 2097152 = a0 ∧
    (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 262144) % 8 = a1 ∧
    (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 32768) % 8 = a2 ∧
    (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 4096) % 8 = a3 ∧
    (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 512) % 8 = a4 ∧
    (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 64) % 8 = a5 ∧
    (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 8) % 8 = a6 ∧
    p8 a0 a1 a2 a3 a4 a5 a6 a7 % 8 = a7 := by
  have sp : ∀ x r : Nat, r < 8 → (x * 8 + r) / 8 = x ∧ (x * 8 + r) % 8 = r :=
    fun _ _ hr => ⟨mul_add_div' hr, mul_add_mod' hr⟩
  have hdiv : ∀ k x : Nat, x / (k * 8) = x / k / 8 := fun k x => (Nat.div_div_eq_div_mul x k 8).symm
  unfold p8
  rw [show (2097152 : Nat) = 262144 * 8 from rfl, hdiv,
      show (262144 : Nat) = 32768 * 8 from rfl, hdiv,
      show (32768 : Nat) = 4096 * 8 from rfl, hdiv,
      show (4096 : Nat) = 512 * 8 from rfl, hdiv,
      show (512 : Nat) = 64 * 8 from rfl, hdiv,
      show (64 : Nat) = 8 * 8 from rfl, hdiv]
  simp only [(sp _ _ h7).1, (sp _ _ h6).1, (sp _ _ h5).1, (sp _ _ h4).1,
    (sp _ _ h3).1, (sp _ _ h2).1, (sp _ _ h1).1,
    (sp _ _ h7).2, (sp _ _ h6).2, (sp _ _ h5).2, (sp _ _ h4).2,
    (sp _ _ h3).2, (sp _ _ h2).2, (sp _ _ h1).2, and_self]

private theorem pack8_unpack (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 8) (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8)
    (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8) (h7 : a7 < 8) :
    unpack9 (p8 a0 a1 a2 a3 a4 a5 a6 a7) =
      [9, a0.succ, a1.succ, a2.succ, a3.succ, a4.succ, a5.succ, a6.succ, a7.succ] := by
  have hd := p8_div8_mod a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
  unfold unpack9
  simp only [shr_eq_div, show (7 : Nat) = 2 ^ 3 - 1 by rfl, land_pow2_sub_one,
    List.cons.injEq, Nat.succ.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 2097152 % 8 = a0; rw [hd.1, Nat.mod_eq_of_lt h0]
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 262144 % 8 = a1; exact hd.2.1
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 32768 % 8 = a2; exact hd.2.2.1
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 4096 % 8 = a3; exact hd.2.2.2.1
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 512 % 8 = a4; exact hd.2.2.2.2.1
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 64 % 8 = a5; exact hd.2.2.2.2.2.1
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 / 8 % 8 = a6; exact hd.2.2.2.2.2.2.1
  · change p8 a0 a1 a2 a3 a4 a5 a6 a7 % 8 = a7; exact hd.2.2.2.2.2.2.2

private theorem pack8_eq (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (_h0 : a0 < 8) (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8)
    (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8) (h7 : a7 < 8) :
    Nat.lor (Nat.shiftLeft a0 21) (Nat.lor (Nat.shiftLeft a1 18)
      (Nat.lor (Nat.shiftLeft a2 15) (Nat.lor (Nat.shiftLeft a3 12)
        (Nat.lor (Nat.shiftLeft a4 9) (Nat.lor (Nat.shiftLeft a5 6)
          (Nat.lor (Nat.shiftLeft a6 3) a7)))))) =
    p8 a0 a1 a2 a3 a4 a5 a6 a7 := by
  rw [lor_shiftLeft_eq_add a6 a7 3 (by change a7 < 8; omega)]
  rw [lor_shiftLeft_eq_add a5 _ 6 (by change _ < 64; omega)]
  rw [lor_shiftLeft_eq_add a4 _ 9 (by change _ < 512; omega)]
  rw [lor_shiftLeft_eq_add a3 _ 12 (by change _ < 4096; omega)]
  rw [lor_shiftLeft_eq_add a2 _ 15 (by change _ < 32768; omega)]
  rw [lor_shiftLeft_eq_add a1 _ 18 (by change _ < 262144; omega)]
  rw [lor_shiftLeft_eq_add a0 _ 21 (by change _ < 2097152; omega)]
  unfold p8; omega

private theorem unpack9_applyPerm24 (p y : Nat) :
    unpack9 (applyPerm24 p y) = permIdx (unpackPerm9 p) (unpack9 y) := by
  have hL : ∀ s : Nat, Nat.land (Nat.shiftRight y s) 7 < 8 := fun _ => land3_lt_8 _
  have hP := pack8_eq
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 21) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 18) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 15) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 12) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 9) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 6) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land (Nat.shiftRight p 3) 7)))) 7)
    (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 (Nat.land p 7)))) 7)
    (hL _) (hL _) (hL _) (hL _) (hL _) (hL _) (hL _) (hL _)
  have hdig : ∀ k : Nat, k < 8 →
      (unpack9 y).getD (Nat.succ k) 0 = Nat.succ (Nat.land (Nat.shiftRight y (Nat.mul 3 (Nat.sub 7 k))) 7) := by
    intro k hk
    match k with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | k + 8 => omega
  unfold applyPerm24 permIdx unpackPerm9
  rw [hP, pack8_unpack _ _ _ _ _ _ _ _ (hL _) (hL _) (hL _) (hL _) (hL _) (hL _) (hL _) (hL _)]
  simp only [List.map_cons, List.map_nil, show (unpack9 y).getD 0 0 = 9 from rfl,
    hdig _ (land3_lt_8 _)]

private theorem p8_mod_helpers :
    (∀ x r0 r1 : Nat, r0 < 8 → r1 < 8 → ((x * 8 + r0) * 8 + r1) % 64 = r0 * 8 + r1) ∧
    (∀ x r0 r1 r2 : Nat, r0 < 8 → r1 < 8 → r2 < 8 →
      (((x * 8 + r0) * 8 + r1) * 8 + r2) % 512 = (r0 * 8 + r1) * 8 + r2) ∧
    (∀ x r0 r1 r2 r3 : Nat, r0 < 8 → r1 < 8 → r2 < 8 → r3 < 8 →
      ((((x * 8 + r0) * 8 + r1) * 8 + r2) * 8 + r3) % 4096 = ((r0 * 8 + r1) * 8 + r2) * 8 + r3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x r0 r1 h0 h1
    rw [show (x * 8 + r0) * 8 + r1 = x * 64 + (r0 * 8 + r1) by omega]; exact mul_add_mod' (by omega)
  · intro x r0 r1 r2 h0 h1 h2
    rw [show (((x * 8 + r0) * 8 + r1) * 8 + r2) = x * 512 + ((r0 * 8 + r1) * 8 + r2) by omega]
    exact mul_add_mod' (by omega)
  · intro x r0 r1 r2 r3 h0 h1 h2 h3
    rw [show ((((x * 8 + r0) * 8 + r1) * 8 + r2) * 8 + r3) = x * 4096 + (((r0 * 8 + r1) * 8 + r2) * 8 + r3) by omega]
    exact mul_add_mod' (by omega)

private theorem pack8_stepM5 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 8) (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8)
    (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8) (h7 : a7 < 8) :
    stepM5 (p8 a0 a1 a2 a3 a4 a5 a6 a7) = p8 a5 a6 a0 a7 a1 a2 a3 a4 := by
  have hdiv : ∀ k x : Nat, x / (k * 8) = x / k / 8 := fun k x => (Nat.div_div_eq_div_mul x k 8).symm
  have hd := p8_div8_mod a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
  have c56 : (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 8) % 64 = a5 * 8 + a6 := by
    unfold p8; rw [mul_add_div' h7]; exact p8_mod_helpers.1 _ _ _ h5 h6
  have c14 : (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 512) % 4096 = ((a1 * 8 + a2) * 8 + a3) * 8 + a4 := by
    unfold p8; rw [show (512 : Nat) = 64 * 8 from rfl, hdiv, show (64 : Nat) = 8 * 8 from rfl, hdiv,
      mul_add_div' h7, mul_add_div' h6, mul_add_div' h5]
    exact p8_mod_helpers.2.2 _ _ _ _ _ h1 h2 h3 h4
  unfold stepM5
  rw [shr_eq_div _ 3, shr_eq_div _ 21, shr_eq_div _ 9,
    show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, show (0x7 : Nat) = 2 ^ 3 - 1 by rfl,
    show (0xfff : Nat) = 2 ^ 12 - 1 by rfl, land_pow2_sub_one, land_pow2_sub_one, land_pow2_sub_one]
  change Nat.lor (Nat.shiftLeft ((p8 a0 a1 a2 a3 a4 a5 a6 a7 / 8) % 64) 18)
    (Nat.lor (Nat.shiftLeft (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 2097152) 15)
      (Nat.lor (Nat.shiftLeft (p8 a0 a1 a2 a3 a4 a5 a6 a7 % 8) 12)
        ((p8 a0 a1 a2 a3 a4 a5 a6 a7 / 512) % 4096))) = _
  rw [c56, hd.1, hd.2.2.2.2.2.2.2, c14,
    lor_shiftLeft_eq_add _ _ 12 (by change _ < 4096; omega),
    lor_shiftLeft_eq_add _ _ 15 (by change _ < 32768; omega),
    lor_shiftLeft_eq_add _ _ 18 (by change _ < 262144; omega)]
  unfold p8; omega

private theorem pack8_stepM4 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 8) (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8)
    (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8) (h7 : a7 < 8) :
    stepM4 (p8 a0 a1 a2 a3 a4 a5 a6 a7) = p8 a4 a5 a0 a6 a7 a1 a2 a3 := by
  have hdiv : ∀ k x : Nat, x / (k * 8) = x / k / 8 := fun k x => (Nat.div_div_eq_div_mul x k 8).symm
  have hd := p8_div8_mod a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
  have c45 : (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 64) % 64 = a4 * 8 + a5 := by
    unfold p8; rw [show (64 : Nat) = 8 * 8 from rfl, hdiv, mul_add_div' h7, mul_add_div' h6]
    exact p8_mod_helpers.1 _ _ _ h4 h5
  have c67 : p8 a0 a1 a2 a3 a4 a5 a6 a7 % 64 = a6 * 8 + a7 := by
    unfold p8; exact p8_mod_helpers.1 _ _ _ h6 h7
  have c13 : (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 4096) % 512 = (a1 * 8 + a2) * 8 + a3 := by
    unfold p8
    rw [show (4096 : Nat) = 512 * 8 from rfl, hdiv, show (512 : Nat) = 64 * 8 from rfl, hdiv,
      show (64 : Nat) = 8 * 8 from rfl, hdiv, mul_add_div' h7, mul_add_div' h6, mul_add_div' h5, mul_add_div' h4]
    exact p8_mod_helpers.2.1 _ _ _ _ h1 h2 h3
  unfold stepM4
  rw [shr_eq_div _ 6, shr_eq_div _ 21, shr_eq_div _ 12,
    show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, show (0x1ff : Nat) = 2 ^ 9 - 1 by rfl,
    land_pow2_sub_one, land_pow2_sub_one, land_pow2_sub_one]
  change Nat.lor (Nat.shiftLeft ((p8 a0 a1 a2 a3 a4 a5 a6 a7 / 64) % 64) 18)
    (Nat.lor (Nat.shiftLeft (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 2097152) 15)
      (Nat.lor (Nat.shiftLeft (p8 a0 a1 a2 a3 a4 a5 a6 a7 % 64) 9)
        ((p8 a0 a1 a2 a3 a4 a5 a6 a7 / 4096) % 512))) = _
  rw [c45, hd.1, c67, c13,
    lor_shiftLeft_eq_add _ _ 9 (by change _ < 512; omega),
    lor_shiftLeft_eq_add _ _ 15 (by change _ < 32768; omega),
    lor_shiftLeft_eq_add _ _ 18 (by change _ < 262144; omega)]
  unfold p8; omega

private theorem pack8_stepM3 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 8) (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8)
    (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8) (h7 : a7 < 8) :
    stepM3 (p8 a0 a1 a2 a3 a4 a5 a6 a7) = p8 a3 a4 a0 a5 a6 a7 a1 a2 := by
  have hdiv : ∀ k x : Nat, x / (k * 8) = x / k / 8 := fun k x => (Nat.div_div_eq_div_mul x k 8).symm
  have hd := p8_div8_mod a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
  have c34 : (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 512) % 64 = a3 * 8 + a4 := by
    unfold p8; rw [show (512 : Nat) = 64 * 8 from rfl, hdiv, show (64 : Nat) = 8 * 8 from rfl, hdiv,
      mul_add_div' h7, mul_add_div' h6, mul_add_div' h5]
    exact p8_mod_helpers.1 _ _ _ h3 h4
  have c57 : p8 a0 a1 a2 a3 a4 a5 a6 a7 % 512 = (a5 * 8 + a6) * 8 + a7 := by
    unfold p8; exact p8_mod_helpers.2.1 _ _ _ _ h5 h6 h7
  have c12 : (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 32768) % 64 = a1 * 8 + a2 := by
    unfold p8
    rw [show (32768 : Nat) = 4096 * 8 from rfl, hdiv, show (4096 : Nat) = 512 * 8 from rfl, hdiv,
      show (512 : Nat) = 64 * 8 from rfl, hdiv, show (64 : Nat) = 8 * 8 from rfl, hdiv,
      mul_add_div' h7, mul_add_div' h6, mul_add_div' h5, mul_add_div' h4, mul_add_div' h3]
    exact p8_mod_helpers.1 _ _ _ h1 h2
  unfold stepM3
  rw [shr_eq_div _ 9, shr_eq_div _ 21, shr_eq_div _ 15,
    show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, show (0x1ff : Nat) = 2 ^ 9 - 1 by rfl,
    land_pow2_sub_one, land_pow2_sub_one, land_pow2_sub_one]
  change Nat.lor (Nat.shiftLeft ((p8 a0 a1 a2 a3 a4 a5 a6 a7 / 512) % 64) 18)
    (Nat.lor (Nat.shiftLeft (p8 a0 a1 a2 a3 a4 a5 a6 a7 / 2097152) 15)
      (Nat.lor (Nat.shiftLeft (p8 a0 a1 a2 a3 a4 a5 a6 a7 % 512) 6)
        ((p8 a0 a1 a2 a3 a4 a5 a6 a7 / 32768) % 64))) = _
  rw [c34, hd.1, c57, c12,
    lor_shiftLeft_eq_add _ _ 6 (by change _ < 64; omega),
    lor_shiftLeft_eq_add _ _ 15 (by change _ < 32768; omega),
    lor_shiftLeft_eq_add _ _ 18 (by change _ < 262144; omega)]
  unfold p8; omega

private theorem stepM5_lt (y : Nat) (hy : y < 2 ^ 24) : stepM5 y < 2 ^ 24 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := eq_pack8 y hy
  rw [pack8_stepM5 _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7]; unfold p8; change _ < 16777216; omega

private theorem stepM4_lt (y : Nat) (hy : y < 2 ^ 24) : stepM4 y < 2 ^ 24 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := eq_pack8 y hy
  rw [pack8_stepM4 _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7]; unfold p8; change _ < 16777216; omega

private theorem stepM3_lt (y : Nat) (hy : y < 2 ^ 24) : stepM3 y < 2 ^ 24 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := eq_pack8 y hy
  rw [pack8_stepM3 _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7]; unfold p8; change _ < 16777216; omega

private theorem unpack9_stepM5 (y : Nat) (hy : y < 2 ^ 24) :
    unpack9 (stepM5 y) = permIdx [0, 6, 7, 1, 8, 2, 3, 4, 5] (unpack9 y) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := eq_pack8 y hy
  rw [pack8_stepM5 _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7,
    pack8_unpack _ _ _ _ _ _ _ _ h5 h6 h0 h7 h1 h2 h3 h4,
    pack8_unpack _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7]
  rfl

private theorem unpack9_stepM4 (y : Nat) (hy : y < 2 ^ 24) :
    unpack9 (stepM4 y) = permIdx [0, 5, 6, 1, 7, 8, 2, 3, 4] (unpack9 y) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := eq_pack8 y hy
  rw [pack8_stepM4 _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7,
    pack8_unpack _ _ _ _ _ _ _ _ h4 h5 h0 h6 h7 h1 h2 h3,
    pack8_unpack _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7]
  rfl

private theorem unpack9_stepM3 (y : Nat) (hy : y < 2 ^ 24) :
    unpack9 (stepM3 y) = permIdx [0, 4, 5, 1, 6, 7, 8, 2, 3] (unpack9 y) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := eq_pack8 y hy
  rw [pack8_stepM3 _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7,
    pack8_unpack _ _ _ _ _ _ _ _ h3 h4 h0 h5 h6 h7 h1 h2,
    pack8_unpack _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7]
  rfl

private theorem permIdx_exc {q w : List Nat} (hq : q.length = 9) :
    (permIdx q w).rotate 8 = permIdx (excIdx q) w := by
  have hr : (permIdx q w).rotate 8 = permIdx (q.rotate 8) w := by
    unfold permIdx; rw [← List.map_rotate]
  rw [hr]; congr 1
  rw [List.rotate_eq_drop_append_take (by omega)]
  unfold excIdx
  apply List.ext_getElem
  · simp [hq]
  · intro i h1 h2; have hi : i < 9 := by simp [hq] at h1; omega
    interval_cases i <;> simp [List.getD_eq_getElem?_getD, hq]

private theorem permIdx_door {q w : List Nat} (hq : q.length = 9) :
    doorW (permIdx q w) = permIdx (doorIdx q) w := by
  unfold doorW permIdx doorIdx
  rw [List.map_append, List.map_drop]
  simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
  have h0 : 0 < q.length := by omega
  have h1 : 1 < q.length := by omega
  simp [h0, h1]

private theorem seamWord9_5_eq {x v : List Nat} (hx : PermW 9 x) (hv : PermW 9 v)
    (hsw : seamWord9 (code x) 5 = code v) :
    v = x.drop 3 ++ [x.getD 2 0, x.getD 1 0, x.getD 0 0] := by
  obtain ⟨a, b, c0, Y, hxe, hYl⟩ := exists_cons3 hx.2.1 (by omega)
  have hd : ∀ z ∈ a :: b :: c0 :: Y, z < 16 := by rw [← hxe]; exact hx.lt16 (by omega)
  obtain ⟨hp0, hp1, hp2, hp3⟩ := six_parts 9 a b c0 Y hYl hd (by omega)
  have hfs := seamWord9_eq_formula (code (a :: b :: c0 :: Y)) a b c0 Y hp0 hp1 hp2 hp3
  have hcv : seamWord9 (code x) 5 = code (Y ++ [c0, b, a]) := by
    rw [hxe, hfs.2.2.2.2.2, code_append3]
  rw [hcv] at hsw
  have hlen : (Y ++ [c0, b, a]).length = v.length := by simp [hYl, hv.2.1]
  have hlt : ∀ z ∈ Y ++ [c0, b, a], z < 16 := by
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl | rfl
    · exact hd z (by simp [hz])
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
  have veq := (code_inj _ _ hlen hlt (hv.lt16 (by omega)) hsw).symm
  rw [veq, hxe]
  rfl

private theorem permIdx_seam5 {q w : List Nat} (hq : q.length = 9)
    (hx : PermW 9 (permIdx q w)) {v : List Nat} (hv : PermW 9 v)
    (hsw : seamWord9 (code (permIdx q w)) 5 = code v) :
    v = permIdx (seam5Idx q) w := by
  rw [seamWord9_5_eq hx hv hsw]
  unfold permIdx seam5Idx
  rw [List.map_append, List.map_drop]
  simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
  have h0 : 0 < q.length := by omega
  have h1 : 1 < q.length := by omega
  have h2 : 2 < q.length := by omega
  simp [h0, h1, h2]

private theorem permIdx_compose9 {a b w : List Nat} (ha : a.length = 9)
    (hb : ∀ i ∈ b, i < 9) :
    permIdx b (permIdx a w) = permIdx (compose9 a b) w := by
  unfold permIdx compose9
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt : i < a.length := by rw [ha]; exact hb i hi
  simp [List.getD_eq_getElem?_getD, hlt]

private theorem permIdx_id {w : List Nat} (hw : w.length = 9) :
    permIdx [0, 1, 2, 3, 4, 5, 6, 7, 8] w = w := by
  apply List.ext_getElem
  · simp [permIdx, hw]
  · intro i h1 h2; have hi : i < 9 := by omega
    interval_cases i <;> simp [permIdx, List.getD_eq_getElem?_getD, hw]

private theorem permIdx_map (f : Nat → Nat) {q w : List Nat} (hq : ∀ i ∈ q, i < w.length) :
    (permIdx q w).map f = permIdx q (w.map f) := by
  unfold permIdx
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [List.getD_eq_getElem?_getD, hq i hi]

private theorem rot0_mem {q : List Nat} {i : Nat} (hi : i ∈ rot0 q) : i ∈ q := by
  unfold rot0 at hi
  rcases List.mem_append.mp hi with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

private theorem permIdx_isRotated_rot0 (q w : List Nat) : permIdx q w ~r permIdx (rot0 q) w := by
  unfold rot0
  by_cases h0 : 0 ∈ q
  · have hlt : idxOfAux 0 q 0 < q.length := by
      have haux : ∀ (l : List Nat) (i : Nat), 0 ∈ l → idxOfAux 0 l i < i + l.length := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons x xs ih =>
          intro i hm
          simp only [idxOfAux]
          cases hb : (x == 0) with
          | true => simp
          | false =>
            have hne : x ≠ 0 := by intro e; subst e; simp at hb
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact absurd rfl hne
            · have := ih (i + 1) hm'; simp; omega
      simpa using haux q 0 h0
    refine ⟨idxOfAux 0 q 0, ?_⟩
    unfold permIdx
    rw [← List.map_rotate, List.rotate_eq_drop_append_take (by omega)]
  · have hge : idxOfAux 0 q 0 = q.length := by
      have haux : ∀ (l : List Nat) (i : Nat), 0 ∉ l → idxOfAux 0 l i = i + l.length := by
        intro l
        induction l with
        | nil => intro i _; simp [idxOfAux]
        | cons x xs ih =>
          intro i hm
          simp only [List.mem_cons, not_or] at hm
          have hne : (x == 0) = false := by
            cases hb : (x == 0) with
            | false => rfl
            | true => exact absurd (eq_of_beq hb).symm hm.1
          simp only [idxOfAux, hne, Bool.false_eq_true, ↓reduceIte]
          have := ih (i + 1) hm.2; simp; omega
      simpa using haux q 0 h0
    rw [hge]; simp only [List.drop_length, List.nil_append, List.take_length]
    exact List.IsRotated.refl _

/-! ## 3. Symbolic Block Tracking & Collision Contradiction -/

def goBIdx : Nat → List Nat → List Nat
  | 0, d => d
  | k + 1, d => goBIdx k (doorIdx (excIdx d))

def goPIdx : Nat → List Nat → Nat → List Nat
  | 0, q, b => goBIdx b (seam5Idx q)
  | p + 1, q, b => goPIdx p (excIdx (goBIdx 7 (seam5Idx q))) b

private theorem goPIdx_eq_walkBlkIdx : ∀ p ∈ List.range 6, ∀ b ∈ List.range 8,
    goPIdx p [0, 1, 2, 3, 4, 5, 6, 7, 8] b = walkBlkIdx p b := by decide +kernel

private theorem rootBlkIdx_eq_goB : ∀ b ∈ List.range 8,
    rootBlkIdx b = goBIdx b [4, 5, 6, 7, 8, 1, 2, 3, 0] := by decide +kernel

private theorem goBIdx_len : ∀ (b : Nat) (q : List Nat), q.length = 9 → (goBIdx b q).length = 9
  | 0, _, hq => hq
  | b + 1, q, hq => goBIdx_len b (doorIdx (excIdx q)) (by simp [doorIdx, excIdx, hq])

private theorem excIdx_perm9 {q : List Nat} (h : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) :
    (excIdx q).Nodup ∧ (excIdx q).length = 9 ∧ ∀ i ∈ excIdx q, i < 9 := by
  have he : excIdx q = q.rotate 8 := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    unfold excIdx; apply List.ext_getElem
    · simp [h.2.1]
    · intro i h1 h2; have hi : i < 9 := by simp [h.2.1] at h1; omega
      interval_cases i <;> simp [List.getD_eq_getElem?_getD, h.2.1]
  rw [he]
  exact ⟨List.nodup_rotate.mpr h.1, by rw [List.length_rotate, h.2.1],
    fun i hi => h.2.2 i (List.mem_rotate.mp hi)⟩

private theorem doorIdx_perm9 {q : List Nat} (h : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) :
    (doorIdx q).Nodup ∧ (doorIdx q).length = 9 ∧ ∀ i ∈ doorIdx q, i < 9 := by
  have hd : doorIdx q = q.drop 2 ++ (q.take 2).reverse := by
    unfold doorIdx; congr 1
    apply List.ext_getElem
    · simp [h.2.1]
    · intro i h1 h2; have hi : i < 2 := by simp at h1; omega
      interval_cases i <;> simp [List.getD_eq_getElem?_getD, h.2.1]
  rw [hd]
  have hnd : (q.take 2 ++ q.drop 2).Nodup := by rw [List.take_append_drop]; exact h.1
  rw [List.nodup_append] at hnd
  refine ⟨List.nodup_append.mpr ⟨hnd.2.1, List.nodup_reverse.mpr hnd.1,
    fun x hx y hy heq => hnd.2.2 y (List.mem_reverse.mp hy) x hx heq.symm⟩,
    by simp [h.2.1], ?_⟩
  intro i hi
  rcases List.mem_append.mp hi with hi' | hi'
  · exact h.2.2 i (List.mem_of_mem_drop hi')
  · exact h.2.2 i (List.mem_of_mem_take (List.mem_reverse.mp hi'))

private theorem seam5Idx_perm9 {q : List Nat} (h : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) :
    (seam5Idx q).Nodup ∧ (seam5Idx q).length = 9 ∧ ∀ i ∈ seam5Idx q, i < 9 := by
  have hs : seam5Idx q = q.drop 3 ++ (q.take 3).reverse := by
    unfold seam5Idx; congr 1
    apply List.ext_getElem
    · simp [h.2.1]
    · intro i h1 h2; have hi : i < 3 := by simp at h1; omega
      interval_cases i <;> simp [List.getD_eq_getElem?_getD, h.2.1]
  rw [hs]
  have hnd : (q.take 3 ++ q.drop 3).Nodup := by rw [List.take_append_drop]; exact h.1
  rw [List.nodup_append] at hnd
  refine ⟨List.nodup_append.mpr ⟨hnd.2.1, List.nodup_reverse.mpr hnd.1,
    fun x hx y hy heq => hnd.2.2 y (List.mem_reverse.mp hy) x hx heq.symm⟩,
    by simp [h.2.1], ?_⟩
  intro i hi
  rcases List.mem_append.mp hi with hi' | hi'
  · exact h.2.2 i (List.mem_of_mem_drop hi')
  · exact h.2.2 i (List.mem_of_mem_take (List.mem_reverse.mp hi'))

private theorem goBIdx_perm9 : ∀ (b : Nat) (q : List Nat),
    (q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) →
    (goBIdx b q).Nodup ∧ (goBIdx b q).length = 9 ∧ ∀ i ∈ goBIdx b q, i < 9
  | 0, _, h => h
  | b + 1, q, h => goBIdx_perm9 b _ (doorIdx_perm9 (excIdx_perm9 h))

private theorem goPIdx_perm9 : ∀ (p : Nat) (q : List Nat),
    (q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) →
    ∀ b, (goPIdx p q b).Nodup ∧ (goPIdx p q b).length = 9 ∧ ∀ i ∈ goPIdx p q b, i < 9
  | 0, q, h, b => goBIdx_perm9 b _ (seam5Idx_perm9 h)
  | p + 1, q, h, b => goPIdx_perm9 p _ (excIdx_perm9 (goBIdx_perm9 7 _ (seam5Idx_perm9 h))) b

private theorem walkBlkIdx_perm9 (p b : Nat) (hp : p < 6) (hb : b < 8) :
    (walkBlkIdx p b).Nodup ∧ (walkBlkIdx p b).length = 9 ∧ ∀ i ∈ walkBlkIdx p b, i < 9 := by
  rw [← goPIdx_eq_walkBlkIdx p (List.mem_range.mpr hp) b (List.mem_range.mpr hb)]
  exact goPIdx_perm9 p [0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide) b

private theorem rootBlkIdx_perm9 (b : Nat) (hb : b < 8) :
    (rootBlkIdx b).Nodup ∧ (rootBlkIdx b).length = 9 ∧ ∀ i ∈ rootBlkIdx b, i < 9 := by
  rw [rootBlkIdx_eq_goB b (List.mem_range.mpr hb)]
  exact goBIdx_perm9 b [4, 5, 6, 7, 8, 1, 2, 3, 0] (by decide)

private theorem exc_walkBlk_3_5 : excIdx (walkBlkIdx 3 5) = [0, 4, 5, 1, 6, 7, 8, 2, 3] := by decide +kernel
private theorem exc_walkBlk_4_5 : excIdx (walkBlkIdx 4 5) = [0, 5, 6, 1, 7, 8, 2, 3, 4] := by decide +kernel
private theorem exc_walkBlk_5_5 : excIdx (walkBlkIdx 5 5) = [0, 6, 7, 1, 8, 2, 3, 4, 5] := by decide +kernel

private theorem rootBlk_compose_3 : ∀ b ∈ List.range 6,
    compose9 (excIdx (walkBlkIdx 3 5)) (rootBlkIdx b) = walkBlkIdx 3 b := by decide +kernel
private theorem rootBlk_compose_4 : ∀ b ∈ List.range 6,
    compose9 (excIdx (walkBlkIdx 4 5)) (rootBlkIdx b) = walkBlkIdx 4 b := by decide +kernel
private theorem rootBlk_compose_5 : ∀ b ∈ List.range 6,
    compose9 (excIdx (walkBlkIdx 5 5)) (rootBlkIdx b) = walkBlkIdx 5 b := by decide +kernel

private theorem exc_walkBlk_0_5 : excIdx (walkBlkIdx 0 5) = [0, 8, 2, 1, 3, 4, 5, 6, 7] := by decide +kernel
private theorem rootBlk_compose_0 : ∀ k ∈ List.range 6,
    compose9 [0, 8, 2, 1, 3, 4, 5, 6, 7] (rootBlkIdx k) = walkBlkIdx 0 k := by decide +kernel

private theorem getEntry_pushHist_zero' (tag y hist : Nat) (htag : tag < 4) (hy : y < 2 ^ 24) :
    getEntry (pushHist tag y hist) 0 = Nat.lor (Nat.shiftLeft tag 24) y := by
  unfold getEntry pushHist
  rw [show Nat.mul 26 0 = 0 from rfl, shr_eq_div, Nat.pow_zero, Nat.div_one,
    show (0x3ffffff : Nat) = 2 ^ 26 - 1 by rfl, land_pow2_sub_one,
    lor_shiftLeft_eq_add hist _ 26 (by
      rw [lor_shiftLeft_eq_add tag y 24 hy]; change tag * 16777216 + y < 67108864
      change y < 16777216 at hy; omega),
    lor_shiftLeft_eq_add tag y 24 hy]
  change (hist * 67108864 + (tag * 16777216 + y)) % 67108864 = tag * 16777216 + y
  change y < 16777216 at hy
  exact mul_add_mod' (by omega)

private theorem getEntry_pushHist_succ' (tag y hist k : Nat) (htag : tag < 4) (hy : y < 2 ^ 24) :
    getEntry (pushHist tag y hist) (k + 1) = getEntry hist k := by
  unfold getEntry pushHist
  have hlt : Nat.lor (Nat.shiftLeft tag 24) y < 2 ^ 26 := by
    rw [lor_shiftLeft_eq_add tag y 24 hy]; change tag * 16777216 + y < 67108864
    change y < 16777216 at hy; omega
  rw [lor_shiftLeft_eq_add hist _ 26 hlt, shr_eq_div, shr_eq_div,
    show Nat.mul 26 (k + 1) = 26 + Nat.mul 26 k by change 26 * (k + 1) = 26 + 26 * k; omega,
    pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm hist (2 ^ 26), Nat.mul_add_div (by decide : 0 < 2 ^ 26),
    Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem entry_tag_y (tag y : Nat) (hy : y < 2 ^ 24) :
    Nat.shiftRight (Nat.lor (Nat.shiftLeft tag 24) y) 24 = tag ∧
    Nat.land (Nat.lor (Nat.shiftLeft tag 24) y) 0xffffff = y := by
  rw [lor_shiftLeft_eq_add tag y 24 hy, shr_eq_div,
    show (0xffffff : Nat) = 2 ^ 24 - 1 by rfl, land_pow2_sub_one]
  exact ⟨mul_add_div' hy, mul_add_mod' hy⟩

private theorem yRoot24_lt : yRoot24 < 2 ^ 24 := by decide

/-- Helper: step a `24`-bit word `y` by macro tag `tag ∈ {1, 2, 3}`. -/
def stepByTag (tag y : Nat) : Nat :=
  if tag = 1 then stepM3 y else if tag = 2 then stepM4 y else stepM5 y

private theorem stepByTag_lt {tag y : Nat} (hy : y < 2 ^ 24) : stepByTag tag y < 2 ^ 24 := by
  unfold stepByTag; split; exact stepM3_lt y hy; split; exact stepM4_lt y hy; exact stepM5_lt y hy

private theorem unpack9_stepByTag {tag y : Nat} (htag : tag = 1 ∨ tag = 2 ∨ tag = 3) (hy : y < 2 ^ 24) :
    unpack9 (stepByTag tag y) = permIdx (excIdx (walkBlkIdx (tag + 2) 5)) (unpack9 y) := by
  unfold stepByTag
  rcases htag with rfl | rfl | rfl
  · simp [unpack9_stepM3 y hy, exc_walkBlk_3_5]
  · simp [unpack9_stepM4 y hy, exc_walkBlk_4_5]
  · simp [unpack9_stepM5 y hy, exc_walkBlk_5_5]

/-- Invariant tying `(mdepth, y, hist)` to the real chain state `used`. -/
def HistInv : Nat → Nat → Nat → List (List Nat) → Prop
  | 0, y, hist, used =>
      y = yRoot24 ∧ hist = pushHist 0 yRoot24 0 ∧
      (∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 yRoot24) ∈ used)
  | m + 1, y, hist, used =>
      ∃ tag yPrev hPrev,
        (tag = 1 ∨ tag = 2 ∨ tag = 3) ∧
        yPrev < 2 ^ 24 ∧
        y = stepByTag tag yPrev ∧
        hist = pushHist tag yPrev hPrev ∧
        HistInv m yPrev hPrev used ∧
        (∀ p ≤ tag + 2, ∀ b < (if p < tag + 2 then 8 else 6),
          permIdx (walkBlkIdx p b) (unpack9 yPrev) ∈ used)

private theorem histInv_y_lt : ∀ {m y hist used}, HistInv m y hist used → y < 2 ^ 24
  | 0, _, _, _, ⟨hy, _, _⟩ => hy ▸ yRoot24_lt
  | _ + 1, _, _, _, ⟨_, _, _, _, hyp, hy, _, _, _⟩ => hy ▸ stepByTag_lt hyp

private theorem histInv_slot : ∀ {m y hist used k}, HistInv m y hist used → k ≤ m →
    ∃ tag yh,
      getEntry hist k = Nat.lor (Nat.shiftLeft tag 24) yh ∧
      yh < 2 ^ 24 ∧
      (if k = m then
        tag = 0 ∧ yh = yRoot24 ∧
        (∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 yh) ∈ used)
      else
        (tag = 1 ∨ tag = 2 ∨ tag = 3) ∧
        (∀ p ≤ tag + 2, ∀ b < (if p < tag + 2 then 8 else 6),
          permIdx (walkBlkIdx p b) (unpack9 yh) ∈ used))
  | 0, _, _, _, k, ⟨_, hh, hblk⟩, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨0, yRoot24, ?_, yRoot24_lt, by rw [if_pos rfl]; exact ⟨rfl, rfl, hblk⟩⟩
    rw [hh, getEntry_pushHist_zero' 0 yRoot24 0 (by omega) yRoot24_lt]
  | m + 1, _, _, _, k, ⟨tag, yPrev, hPrev, htag, hyp, _, hh, hprev, hblk⟩, hk => by
    have ht4 : tag < 4 := by rcases htag with rfl | rfl | rfl <;> omega
    cases k with
    | zero =>
      refine ⟨tag, yPrev, ?_, hyp, by rw [if_neg (by omega)]; exact ⟨htag, hblk⟩⟩
      rw [hh, getEntry_pushHist_zero' tag yPrev hPrev ht4 hyp]
    | succ k' =>
      obtain ⟨tag', yh', hg, hyh, hinfo⟩ := histInv_slot (k := k') hprev (by omega)
      refine ⟨tag', yh', ?_, hyh, ?_⟩
      · rw [hh, getEntry_pushHist_succ' tag yPrev hPrev k' ht4 hyp, hg]
      · by_cases he : k' = m
        · rw [if_pos (congrArg Nat.succ he)]; rw [if_pos he] at hinfo; exact hinfo
        · rw [if_neg (fun h => he (Nat.succ.inj h))]; rw [if_neg he] at hinfo; exact hinfo

private theorem histInv_mono {m y hist used used'} (h : HistInv m y hist used)
    (hsub : ∀ u ∈ used, u ∈ used') : HistInv m y hist used' := by
  induction m generalizing y hist with
  | zero => exact ⟨h.1, h.2.1, fun hb hhb => hsub _ (h.2.2 hb hhb)⟩
  | succ m ih =>
    obtain ⟨tag, yPrev, hPrev, htag, hyp, hy, hh, hp, hblk⟩ := h
    exact ⟨tag, yPrev, hPrev, htag, hyp, hy, hh, ih hp, fun p hp' b hb => hsub _ (hblk p hp' b hb)⟩

private theorem histInv_get_gt : ∀ {m y hist used k}, HistInv m y hist used → m < k →
    getEntry hist k = 0
  | 0, _, _, _, k, ⟨_, hh, _⟩, hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hh, getEntry_pushHist_succ' 0 yRoot24 0 j (by omega) yRoot24_lt]
    unfold getEntry; simp
  | m + 1, _, _, _, k, ⟨tag, yPrev, hPrev, htag, hyp, _, hh, hprev, _⟩, hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have ht4 : tag < 4 := by rcases htag with rfl | rfl | rfl <;> omega
    rw [hh, getEntry_pushHist_succ' tag yPrev hPrev j ht4 hyp]
    exact histInv_get_gt hprev (by omega)

/-- Any `checkColl rz dist cid y (pushHist (rz - 2) y hist) = true` yields a rotation collision
between one of the blocks `(cp ≤ rz, cb < 5)` of macro-step `M_{rz}` from `unpack9 y` and a block
already in `used`. -/
private theorem checkColl_hit {m y hist rz dist cid : Nat} {used : List (List Nat)}
    (hinv : HistInv m y hist used) (hpy : PermW 9 (unpack9 y))
    (hrz : rz = 3 ∨ rz = 4 ∨ rz = 5)
    (hc : checkColl rz dist cid y (pushHist (rz - 2) y hist) = true) :
    ∃ cp ≤ rz, ∃ cb < 5,
      ∃ u ∈ used, u ~r permIdx (walkBlkIdx cp cb) (unpack9 y) := by
  unfold checkColl at hc
  rw [N9WSearchCore.cond_rec] at hc
  cases hd0 : Nat.beq dist 0 with
  | true => rw [hd0] at hc; cases hc
  | false =>
    rw [hd0] at hc; dsimp only [Bool.cond_false] at hc
    have hd_pos : 0 < dist := by
      cases Nat.eq_zero_or_pos dist with
      | inl h0 => rw [h0] at hd0; cases hd0
      | inr hp => exact hp
    obtain ⟨c, hc_lt, hspec, htag_ge1⟩ :=
      checkCidFast_sound cid rz _ _ _ (by rcases hrz with rfl | rfl | rfl <;> omega) hc
    have hy_lt : y < 2 ^ 24 := histInv_y_lt hinv
    have hrz_t : rz - 2 < 4 := by rcases hrz with rfl | rfl | rfl <;> omega
    obtain ⟨d', rfl⟩ : ∃ d', dist = d' + 1 := ⟨dist - 1, by omega⟩
    rw [getEntry_pushHist_succ' (rz - 2) y hist d' hrz_t hy_lt] at hspec htag_ge1
    have hmeta_b : (let mm := cidMeta c
      match cidMetaList[c]? with
      | none => false
      | some (ir, cp, cb, hp, hb, pm) =>
        (mm.isRoot == ir) && (mm.cp == cp) && (mm.cb == cb) &&
        (mm.hp == hp) && (mm.hb == hb) && (mm.perm == pm)) = true :=
      List.all_eq_true.mp cidMeta_matches_list c (List.mem_range.mpr hc_lt)
    have hlen_l : c < cidMetaList.length := by rw [cidMetaList_length]; exact hc_lt
    rw [List.getElem?_eq_getElem hlen_l] at hmeta_b
    have hsym := List.all_eq_true.mp all_114_entries_sym_ok _ (List.getElem_mem hlen_l)
    set ir := cidMetaList[c].1
    set cp := cidMetaList[c].2.1
    set cb := cidMetaList[c].2.2.1
    set hp := cidMetaList[c].2.2.2.1
    set hb := cidMetaList[c].2.2.2.2.1
    set pm := cidMetaList[c].2.2.2.2.2
    dsimp only at hmeta_b
    simp only [Bool.and_eq_true, beq_iff_eq] at hmeta_b
    obtain ⟨⟨⟨⟨⟨hm_ir, hm_cp⟩, hm_cb⟩, hm_hp⟩, hm_hb⟩, hm_pm⟩ := hmeta_b
    have hsym' : (compose9 (unpackPerm9 pm) (rot0 (walkBlkIdx cp cb)) ==
        rot0 (if ir then rootBlkIdx hb else walkBlkIdx hp hb)) &&
        (if ir then hb < 5 else (hp ≤ 5 && hb < 7)) && (cp ≤ 5 && cb < 5) = true := hsym
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsym'
    obtain ⟨⟨hcomp, hhb_ok⟩, hcp_ok, hcb_ok⟩ := hsym'
    unfold checkCidSpec at hspec
    dsimp only at hspec
    rw [hm_ir, hm_cp, hm_hp, hm_hb, hm_pm] at hspec
    simp only [Bool.and_eq_true] at hspec
    obtain ⟨⟨htag_ok, hcur_ok⟩, hperm_ok⟩ := hspec
    have hcp_le : cp ≤ rz := Nat.le_of_ble_eq_true hcur_ok
    have hperm_eq : applyPerm24 pm (Nat.land (getEntry hist d') 0xffffff) = y :=
      Nat.eq_of_beq_eq_true hperm_ok
    have hd_le : d' ≤ m := by
      by_contra hgt
      have h0 : getEntry hist d' = 0 := histInv_get_gt hinv (by omega)
      rw [h0] at hperm_eq
      have hz : applyPerm24 pm 0 = 0 := by unfold applyPerm24; simp
      change applyPerm24 pm (Nat.land 0 0xffffff) = y at hperm_eq
      rw [show Nat.land 0 0xffffff = 0 from rfl, hz] at hperm_eq
      exact unpack9_ne_zero_of_perm hpy hperm_eq.symm
    obtain ⟨tag, yh, hg, hyh, hinfo⟩ := histInv_slot hinv hd_le
    obtain ⟨htag_eq, hyh_eq⟩ := entry_tag_y tag yh hyh
    rw [hg, hyh_eq] at hperm_eq
    rw [hg, htag_eq] at htag_ok htag_ge1
    have hqc_lt9 : ∀ i ∈ rot0 (walkBlkIdx cp cb), i < 9 :=
      fun i hi => (walkBlkIdx_perm9 cp cb (by omega) (by omega)).2.2 i (rot0_mem hi)
    have hrot_eq : permIdx (rot0 (walkBlkIdx cp cb)) (unpack9 y) =
        permIdx (rot0 (if ir then rootBlkIdx hb else walkBlkIdx hp hb)) (unpack9 yh) := by
      rw [← hperm_eq, unpack9_applyPerm24, permIdx_compose9 rfl hqc_lt9, hcomp]
    refine ⟨cp, hcp_le, cb, hcb_ok,
      permIdx (if ir then rootBlkIdx hb else walkBlkIdx hp hb) (unpack9 yh), ?_, ?_⟩
    · cases hir : ir with
      | true =>
        change (bif ir then tag.beq 0 else _) = true at htag_ok
        change (if ir = true then decide (hb < 5) else _) = true at hhb_ok
        rw [hir] at htag_ok hhb_ok
        simp only [Bool.cond_true, ↓reduceIte, decide_eq_true_eq] at htag_ok hhb_ok ⊢
        have ht0 : tag = 0 := Nat.eq_of_beq_eq_true htag_ok
        by_cases hdm : d' = m
        · rw [if_pos hdm] at hinfo; exact hinfo.2.2 hb (by omega)
        · rw [if_neg hdm] at hinfo; rcases hinfo.1 with rfl | rfl | rfl <;> omega
      | false =>
        change (bif ir then tag.beq 0 else (if hb < 6 then hp else hp + 1).ble (tag + 2)) = true at htag_ok
        change (if ir = true then decide (hb < 5) else decide (hp ≤ 5) && decide (hb < 7)) = true at hhb_ok
        rw [hir] at htag_ok hhb_ok
        simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htag_ok hhb_ok ⊢
        have hdm : d' ≠ m := by
          intro he; rw [if_pos he] at hinfo
          have h1 : 1 ≤ tag := htag_ge1 (by rw [hm_ir]; exact hir)
          omega
        rw [if_neg hdm] at hinfo
        have hle := Nat.le_of_ble_eq_true htag_ok
        have hbp : hb < if hp < tag + 2 then 8 else 6 := by
          by_cases h6 : hb < 6
          · by_cases hlt : hp < tag + 2
            · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]; omega
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]; exact h6
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h6)] at hle
            rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : hp < tag + 2) h)]; omega
        exact hinfo.2 hp (by by_cases h6 : hb < 6 <;> (simp only [h6, ↓reduceIte] at hle; omega)) hb hbp
    · exact (permIdx_isRotated_rot0 _ _).trans (hrot_eq ▸ (permIdx_isRotated_rot0 _ _).symm)

private theorem hist_root_tag_zero : Nat.land (Nat.shiftRight (pushHist 0 yRoot24 0) 24) 3 = 0 := by
  decide +kernel

private theorem tagsAllM5_spec : ∀ (n : Nat) {m y hist used},
    HistInv m y hist used → tagsAllM5 n hist = true →
    ∃ yN r, (r = 3 ∨ r = 4 ∨ r = 5) ∧ yN < 2 ^ 24 ∧
      y = Nat.iterate stepM5 n (stepByTag (r - 2) yN) ∧
      (∀ p ≤ r, ∀ b < (if p < r then 8 else 6), permIdx (walkBlkIdx p b) (unpack9 yN) ∈ used) ∧
      (∀ j < n, ∀ p ≤ 5, ∀ b < (if p < 5 then 8 else 6),
        permIdx (walkBlkIdx p b) (unpack9 (Nat.iterate stepM5 j (stepByTag (r - 2) yN))) ∈ used)
  | 0, m, y, hist, used, hinv, htag => by
    change Nat.ble 1 (Nat.land (Nat.shiftRight hist 24) 3) = true at htag
    cases m with
    | zero =>
      rw [hinv.2.1, hist_root_tag_zero] at htag; cases htag
    | succ m' =>
      obtain ⟨tag, yPrev, hPrev, ht, hyp, hy, _, _, hblk⟩ := hinv
      refine ⟨yPrev, tag + 2, by rcases ht with rfl | rfl | rfl <;> omega, hyp, hy, hblk,
        fun j hj => by omega⟩
  | n + 1, m, y, hist, used, hinv, htag => by
    change sel(Nat.beq (Nat.land (Nat.shiftRight hist 24) 3) 3, tagsAllM5 n (Nat.shiftRight hist 26), false) = true at htag
    rw [N9WSearchCore.cond_rec] at htag
    cases hb3 : Nat.beq (Nat.land (Nat.shiftRight hist 24) 3) 3 with
    | false => rw [hb3] at htag; cases htag
    | true =>
      rw [hb3] at htag; dsimp only [Bool.cond_true] at htag
      cases m with
      | zero =>
        rw [hinv.2.1, hist_root_tag_zero] at hb3; cases hb3
      | succ m' =>
        obtain ⟨tag, yPrev, hPrev, ht, hyp, hy, hh, hprev, hblk⟩ := hinv
        have ht4 : tag < 4 := by rcases ht with rfl | rfl | rfl <;> omega
        have hlt26 : Nat.lor (Nat.shiftLeft tag 24) yPrev < 2 ^ 26 := by
          rw [lor_shiftLeft_eq_add tag yPrev 24 hyp]
          change tag * 16777216 + yPrev < 67108864; change yPrev < 16777216 at hyp; omega
        have hent : Nat.land (Nat.shiftRight hist 24) 3 = tag := by
          rw [hh]; unfold pushHist
          rw [lor_shiftLeft_eq_add hPrev _ 26 hlt26, lor_shiftLeft_eq_add tag yPrev 24 hyp,
            shr_eq_div, show (3 : Nat) = 2 ^ 2 - 1 from rfl, land_pow2_sub_one]
          change ((hPrev * 67108864 + (tag * 16777216 + yPrev)) / 16777216) % 4 = tag
          rw [show hPrev * 67108864 + (tag * 16777216 + yPrev) = (hPrev * 4 + tag) * 16777216 + yPrev by omega,
            mul_add_div' (by change yPrev < 16777216; exact hyp),
            mul_add_mod' (by omega : tag < 4)]
        have ht_eq : tag = 3 := by rw [hent] at hb3; exact Nat.eq_of_beq_eq_true hb3
        subst ht_eq
        have hshr : Nat.shiftRight hist 26 = hPrev := by
          rw [hh]; unfold pushHist
          rw [lor_shiftLeft_eq_add hPrev _ 26 hlt26, shr_eq_div,
            Nat.mul_comm hPrev (2 ^ 26), Nat.mul_add_div (by decide : 0 < 2 ^ 26),
            Nat.div_eq_of_lt hlt26, Nat.add_zero]
        rw [hshr] at htag
        obtain ⟨yN, r, hr, hyN, hyP, hblkN, hblkM5⟩ := tagsAllM5_spec n hprev htag
        refine ⟨yN, r, hr, hyN, ?_, hblkN, ?_⟩
        · rw [hy, show stepByTag 3 yPrev = stepM5 yPrev from rfl, hyP,
            Function.iterate_succ_apply']
        · intro j hj p hp b hb
          by_cases hjn : j = n
          · subst hjn; rw [← hyP]; exact hblk p hp b hb
          · exact hblkM5 j (by omega) p hp b hb

/-! ## 4. Fast `addBlocks` / `addPiece` Bridges & Relabelling -/

private theorem addBlocks_succ (m D : Nat) (T : List Nat) :
    addBlocks (m + 1) D T =
      sel(Nat.beq m 0, (exc 9 D, canon 9 D :: T), addBlocks m (doorc 9 (exc 9 D)) (canon 9 D :: T)) := rfl

private theorem addBlocks_step : ∀ (R : List (List Nat)) (v : List Nat) (T : List Nat) (used : List (List Nat)),
    (∀ w ∈ v :: R, PermW 9 w) → List.IsChain (DoorEq 9) (v :: R) → LInv T used →
    let st' := addBlocks (v :: R).length (code v) T
    st'.1 = exc 9 (code ((v :: R).getLast (List.cons_ne_nil v R))) ∧ LInv st'.2 (used ++ v :: R)
  | [], v, T, used, _, _, hT => by
    simp only [List.length_singleton, addBlocks_succ, show Nat.beq 0 0 = true from rfl,
      List.getLast_singleton]
    refine ⟨trivial, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1
    · exact ⟨v, by simp, rfl⟩
    · obtain ⟨u, hu, he⟩ := hT x h1; exact ⟨u, List.mem_append_left _ hu, he⟩
  | v' :: R', v, T, used, hperm, hdoor, hT => by
    have hv := hperm v List.mem_cons_self
    have hdc := List.isChain_cons_cons.mp hdoor
    have ih := addBlocks_step R' v' (canon 9 (code v) :: T) (used ++ [v])
      (fun w hw => hperm w (List.mem_cons_of_mem _ hw)) hdc.2 (linv_cons hT v)
    simp only [List.length_cons, addBlocks_succ, S.beq_false_of_ne (Nat.succ_ne_zero R'.length)]
    rw [code_door (by omega) (by omega) hv hdc.1, List.getLast_cons (List.cons_ne_nil v' R')]
    exact ⟨ih.1, linv_mono ih.2 (fun u hu => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with (h | rfl) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h))⟩

private theorem addBlocks_mem_goB : ∀ (n : Nat) (q w : List Nat) (T : List Nat) (used : List (List Nat)),
    1 ≤ n → q.length = 9 →
    (∀ k < n, PermW 9 (permIdx (goBIdx k q) w)) →
    (∀ k < n, permIdx (goBIdx k q) w ∈ used) →
    LInv T used →
    let st' := addBlocks n (code (permIdx q w)) T
    st'.1 = exc 9 (code (permIdx (goBIdx (n - 1) q) w)) ∧ LInv st'.2 used
  | 0, _, _, _, _, h1, _, _, _, _ => by omega
  | 1, q, w, T, used, _, _, _, hm, hT => by
    rw [addBlocks_succ]; dsimp only
    exact ⟨rfl, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h1
      · exact ⟨permIdx q w, hm 0 (by omega), rfl⟩
      · exact hT x h1⟩
  | m + 2, q, w, T, used, _, hq, hperm, hm, hT => by
    have h0 : PermW 9 (permIdx q w) := hperm 0 (by omega)
    have hnext : doorc 9 (exc 9 (code (permIdx q w))) = code (permIdx (doorIdx (excIdx q)) w) := by
      rw [exc_code 9 _ h0.2.1 (h0.lt16 (by omega)) (by omega),
        doorc_code 9 _ (by rw [List.length_rotate]; exact h0.2.1)
          (fun a ha => h0.lt16 (by omega) a (List.mem_rotate.mp ha)) (by omega),
        permIdx_exc hq, permIdx_door (by simp [excIdx, hq])]
    have hT' : LInv (canon 9 (code (permIdx q w)) :: T) used := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h1
      · exact ⟨permIdx q w, hm 0 (by omega), rfl⟩
      · exact hT x h1
    have ih := addBlocks_mem_goB (m + 1) (doorIdx (excIdx q)) w (canon 9 (code (permIdx q w)) :: T) used
      (by omega) (by simp [doorIdx, excIdx, hq])
      (fun k hk => hperm (k + 1) (by omega)) (fun k hk => hm (k + 1) (by omega)) hT'
    rw [addBlocks_succ, S.beq_false_of_ne (Nat.succ_ne_zero m)]; dsimp only [Bool.cond_false]
    rw [hnext]; exact ih

private theorem permW_permIdx_of_relab {q w : List Nat} (hw : PermW 9 w)
    (hq : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) : PermW 9 (permIdx q w) := by
  have hget : ∀ i (hi : i < 9), w.getD i 0 = w[i]'(by rw [hw.2.1]; exact hi) := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hw.2.1, hi]
  refine ⟨?_, by simp [permIdx, hq.2.1], ?_⟩
  · apply List.Nodup.map_on _ hq.1
    intro i hi j hj hij
    rw [hget i (hq.2.2 i hi), hget j (hq.2.2 j hj)] at hij
    exact (List.Nodup.getElem_inj_iff hw.1).mp hij
  · intro a
    rw [permIdx, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hget i (hq.2.2 i hi)]
      exact (hw.2.2 _).mp (List.getElem_mem _)
    · intro ha
      have hmem := (hw.2.2 a).mpr ha
      have hidx := List.idxOf_lt_length_of_mem hmem
      have hlt9 : w.idxOf a < 9 := by rw [← hw.2.1]; exact hidx
      have hsub : q.toFinset = Finset.range 9 := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact Finset.mem_range.mpr (hq.2.2 x (List.mem_toFinset.mp hx))
        · rw [List.toFinset_card_of_nodup hq.1, hq.2.1, Finset.card_range]
      have hqmem : w.idxOf a ∈ q := List.mem_toFinset.mp (hsub ▸ Finset.mem_range.mpr hlt9)
      exact ⟨w.idxOf a, hqmem, by rw [hget _ hlt9, List.getElem_idxOf hidx]⟩

private theorem seamWord9_5_permIdx {q w : List Nat} (hw : PermW 9 w)
    (hq : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) :
    seamWord9 (code (permIdx q w)) 5 = code (permIdx (seam5Idx q) w) := by
  have hpx := permW_permIdx_of_relab hw hq
  obtain ⟨a, b, c0, Y, hxe, hYl⟩ := exists_cons3 hpx.2.1 (by omega)
  have hd : ∀ z ∈ a :: b :: c0 :: Y, z < 16 := by rw [← hxe]; exact hpx.lt16 (by omega)
  obtain ⟨hp0, hp1, hp2, hp3⟩ := six_parts 9 a b c0 Y hYl hd (by omega)
  have hfs := seamWord9_eq_formula (code (a :: b :: c0 :: Y)) a b c0 Y hp0 hp1 hp2 hp3
  rw [hxe, hfs.2.2.2.2.2, ← code_append3]
  congr 1
  have : Y ++ [c0, b, a] = (permIdx q w).drop 3 ++ [(permIdx q w).getD 2 0, (permIdx q w).getD 1 0, (permIdx q w).getD 0 0] := by
    rw [hxe]; rfl
  rw [this]
  unfold permIdx seam5Idx
  rw [List.map_append, List.map_drop]
  simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map, hq.2.1]
  have h0 : 0 < q.length := by omega
  have h1 : 1 < q.length := by omega
  have h2 : 2 < q.length := by omega
  simp [h0, h1, h2]

private theorem addPiece0_pow_mem (r y : Nat) (hr : r ≤ 5)
    (hpy : PermW 9 (unpack9 y)) (used : List (List Nat))
    (hmem : ∀ p ≤ r, ∀ b < (if p < r then 8 else 6), permIdx (walkBlkIdx p b) (unpack9 y) ∈ used) :
    ∀ (n k : Nat) (q : List Nat) (T0 : List Nat),
      (q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) →
      (∀ p b, goPIdx p q b = goPIdx (k + p) [0, 1, 2, 3, 4, 5, 6, 7, 8] b) →
      k + n ≤ r → LInv T0 used →
      let s1 := @Nat.rec (fun _ => Nat × List Nat) (code (permIdx q (unpack9 y)), T0)
        (fun _ ih => addPiece 5 0 ih) n
      ∃ q', (q'.Nodup ∧ q'.length = 9 ∧ ∀ i ∈ q', i < 9) ∧
        (∀ p b, goPIdx p q' b = goPIdx (k + n + p) [0, 1, 2, 3, 4, 5, 6, 7, 8] b) ∧
        s1.1 = code (permIdx q' (unpack9 y)) ∧ LInv s1.2 used
  | 0, k, q, T0, hqp, hqe, _, hT0 => ⟨q, hqp, by simpa using hqe, rfl, hT0⟩
  | n + 1, k, q, T0, hqp, hqe, hkn, hT0 => by
    obtain ⟨q1, hq1p, hq1e, hs1, hT1⟩ := addPiece0_pow_mem r y hr hpy used hmem n k q T0 hqp hqe (by omega) hT0
    have hsm := seam5Idx_perm9 hq1p
    have hsw := seamWord9_5_permIdx hpy hq1p
    let s_prev := @Nat.rec (fun _ => Nat × List Nat) (code (permIdx q (unpack9 y)), T0)
      (fun _ ih => addPiece 5 0 ih) n
    have hap := addBlocks_mem_goB 8 (seam5Idx q1) (unpack9 y) s_prev.2 used (by omega) hsm.2.1
      (fun j _ => permW_permIdx_of_relab hpy (goBIdx_perm9 j _ hsm))
      (fun j hj => by
        have e : goBIdx j (seam5Idx q1) = walkBlkIdx (k + n) j := by
          rw [← goPIdx_eq_walkBlkIdx (k + n) (List.mem_range.mpr (by omega))
            j (List.mem_range.mpr hj)]
          exact hq1e 0 j
        rw [e]; exact hmem (k + n) (by omega) j (by rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : k + n < r) h)]; exact hj))
      hT1
    have hpx7 := permW_permIdx_of_relab hpy (goBIdx_perm9 7 _ hsm)
    have hstep_eq : addPiece 5 0 s_prev = addBlocks 8 (code (permIdx (seam5Idx q1) (unpack9 y))) s_prev.2 := by
      show addBlocks 8 (seamWord9 s_prev.1 5) s_prev.2 = _
      rw [hs1, hsw]
    refine ⟨excIdx (goBIdx 7 (seam5Idx q1)), excIdx_perm9 (goBIdx_perm9 7 _ hsm), ?_, ?_, ?_⟩
    · intro p b
      have e : goPIdx p (excIdx (goBIdx 7 (seam5Idx q1))) b = goPIdx (p + 1) q1 b := rfl
      rw [e, hq1e (p + 1) b, show k + n + (p + 1) = k + (n + 1) + p by omega]
    · show (addPiece 5 0 s_prev).1 = _
      rw [hstep_eq, hap.1, exc_code 9 _ hpx7.2.1 (hpx7.lt16 (by omega)) (by omega),
        permIdx_exc (goBIdx_perm9 7 _ hsm).2.1]
    · show LInv (addPiece 5 0 s_prev).2 used
      rw [hstep_eq]; exact hap.2

private theorem addPiece_mem_macro (r y : Nat) (hr : r = 3 ∨ r = 4 ∨ r = 5)
    (hpy : PermW 9 (unpack9 y)) (hy : y < 2 ^ 24) (T : List Nat) (used : List (List Nat))
    (hmem : ∀ p ≤ r, ∀ b < (if p < r then 8 else 6), permIdx (walkBlkIdx p b) (unpack9 y) ∈ used)
    (hT : LInv T used) :
    let st' := addMacro r (code (unpack9 y), T)
    st'.1 = code (unpack9 (stepByTag (r - 2) y)) ∧ LInv st'.2 used := by
  have hr5 : r ≤ 5 := by rcases hr with rfl | rfl | rfl <;> omega
  let w0 := unpack9 y
  let q0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  have hid_eq : code w0 = code (permIdx q0 w0) := by
    rw [permIdx_id (unpack9_len y)]
  obtain ⟨qr, hqrp, hqre, hs1, hT1⟩ := addPiece0_pow_mem r y hr5 hpy used hmem r 0 q0 T
    (by decide) (fun p b => by rw [Nat.zero_add]) (by omega) hT
  have hsm := seam5Idx_perm9 hqrp
  have hsw := seamWord9_5_permIdx hpy hqrp
  let sr := @Nat.rec (fun _ => Nat × List Nat) (code (permIdx q0 w0), T)
    (fun _ ih => addPiece 5 0 ih) r
  have hsr_eq : @Nat.rec (fun _ => Nat × List Nat) (code w0, T) (fun _ ih => addPiece 5 0 ih) r = sr :=
    congrArg (fun x => @Nat.rec (fun _ => Nat × List Nat) (x, T) (fun _ ih => addPiece 5 0 ih) r) hid_eq
  have hap := addBlocks_mem_goB 6 (seam5Idx qr) w0 sr.2 used (by omega) hsm.2.1
    (fun j _ => permW_permIdx_of_relab hpy (goBIdx_perm9 j _ hsm))
    (fun j hj => by
      have e : goBIdx j (seam5Idx qr) = walkBlkIdx r j := by
        rw [← goPIdx_eq_walkBlkIdx r (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))]
        have hq0 := hqre 0 j
        rw [Nat.zero_add, Nat.add_zero] at hq0
        exact hq0
      rw [e]; exact hmem r (by omega) j (by rw [ite_eq_right_iff.mpr (fun h => by omega)]; exact hj))
    hT1
  have hpx5 := permW_permIdx_of_relab hpy (goBIdx_perm9 5 _ hsm)
  have h5_eq : excIdx (goBIdx 5 (seam5Idx qr)) = excIdx (walkBlkIdx r 5) :=
    congrArg excIdx <| by
      rw [← goPIdx_eq_walkBlkIdx r (List.mem_range.mpr (by omega)) 5 (List.mem_range.mpr (by omega))]
      have hq0 := hqre 0 5
      rw [Nat.zero_add, Nat.add_zero] at hq0
      exact hq0
  have hmacro_eq : addMacro r (code w0, T) = addBlocks 6 (code (permIdx (seam5Idx qr) w0)) sr.2 := by
    change addBlocks 6 (seamWord9 (@Nat.rec (fun _ => Nat × List Nat) (code w0, T)
      (fun _ ih => addPiece 5 0 ih) r).1 5) (@Nat.rec (fun _ => Nat × List Nat) (code w0, T)
      (fun _ ih => addPiece 5 0 ih) r).2 = _
    rw [hsr_eq]
    have hhs1 : sr.1 = code (permIdx qr w0) := hs1
    rw [hhs1, hsw]
  refine ⟨?_, ?_⟩
  · change (addMacro r (code w0, T)).1 = _
    rw [hmacro_eq, hap.1, exc_code 9 _ hpx5.2.1 (hpx5.lt16 (by omega)) (by omega),
      permIdx_exc (goBIdx_perm9 5 _ hsm).2.1, h5_eq]
    have hstep_u := unpack9_stepByTag (tag := r - 2) (by rcases hr with rfl | rfl | rfl <;> omega) hy
    rw [show r - 2 + 2 = r by rcases hr with rfl | rfl | rfl <;> rfl] at hstep_u
    exact congrArg code hstep_u.symm
  · change LInv (addMacro r (code w0, T)).2 used
    rw [hmacro_eq]; exact hap.2

private theorem map_relab_permIdx_getElem {y : Nat} (hpy : PermW 9 (unpack9 y))
    (pi : List Nat) (hpi : pi.Nodup ∧ pi.length = 9 ∧ ∀ i ∈ pi, i < 9)
    (j : Nat) (hj : j < 9) :
    relab (permIdx pi (unpack9 y))
      ((unpack9 y)[pi[j]'(by rw [hpi.2.1]; exact hj)]'(by rw [unpack9_len]; exact hpi.2.2 _ (List.getElem_mem _))) = j + 1 := by
  have he := permW_permIdx_of_relab hpy hpi
  have hj' : j < (permIdx pi (unpack9 y)).length := by simp [permIdx, hpi.2.1, hj]
  have hval : (permIdx pi (unpack9 y))[j]'hj' =
      (unpack9 y)[pi[j]'(by rw [hpi.2.1]; exact hj)]'(by rw [unpack9_len]; exact hpi.2.2 _ (List.getElem_mem _)) := by
    simp only [permIdx, List.getElem_map, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by rw [unpack9_len]; exact hpi.2.2 _ (List.getElem_mem _))]
    rfl
  rw [← hval]; unfold relab; rw [he.1.idxOf_getElem j hj']

private theorem relab_unpack9_to_st2 (y : Nat) (hpy : PermW 9 (unpack9 y)) :
    let e := permIdx [3, 2, 4, 5, 6, 7, 8, 1, 0] (unpack9 y)
    PermW 9 e ∧ (unpack9 y).map (relab e) = [9, 8, 2, 1, 3, 4, 5, 6, 7] := by
  have hpi : [3, 2, 4, 5, 6, 7, 8, 1, 0].Nodup ∧ [3, 2, 4, 5, 6, 7, 8, 1, 0].length = 9 ∧
      ∀ i ∈ [3, 2, 4, 5, 6, 7, 8, 1, 0], i < 9 := by decide
  refine ⟨permW_permIdx_of_relab hpy hpi, ?_⟩
  apply List.ext_getElem
  · simp [unpack9_len]
  · intro i h1 h2
    have hi : i < 9 := by simp [unpack9_len] at h1; omega
    simp only [List.getElem_map]
    match i with
    | 0 => exact map_relab_permIdx_getElem hpy _ hpi 8 (by decide)
    | 1 => exact map_relab_permIdx_getElem hpy _ hpi 7 (by decide)
    | 2 => exact map_relab_permIdx_getElem hpy _ hpi 1 (by decide)
    | 3 => exact map_relab_permIdx_getElem hpy _ hpi 0 (by decide)
    | 4 => exact map_relab_permIdx_getElem hpy _ hpi 2 (by decide)
    | 5 => exact map_relab_permIdx_getElem hpy _ hpi 3 (by decide)
    | 6 => exact map_relab_permIdx_getElem hpy _ hpi 4 (by decide)
    | 7 => exact map_relab_permIdx_getElem hpy _ hpi 5 (by decide)
    | 8 => exact map_relab_permIdx_getElem hpy _ hpi 6 (by decide)
    | i + 9 => omega

private theorem relab_unpack9_to_yRef9 (y : Nat) (hpy : PermW 9 (unpack9 y)) :
    let e := permIdx [1, 2, 3, 4, 5, 6, 7, 8, 0] (unpack9 y)
    PermW 9 e ∧ (unpack9 y).map (relab e) = [9, 1, 2, 3, 4, 5, 6, 7, 8] := by
  have hpi : [1, 2, 3, 4, 5, 6, 7, 8, 0].Nodup ∧ [1, 2, 3, 4, 5, 6, 7, 8, 0].length = 9 ∧
      ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 0], i < 9 := by decide
  refine ⟨permW_permIdx_of_relab hpy hpi, ?_⟩
  apply List.ext_getElem
  · simp [unpack9_len]
  · intro i h1 h2
    have hi : i < 9 := by simp [unpack9_len] at h1; omega
    simp only [List.getElem_map]
    match i with
    | 0 => exact map_relab_permIdx_getElem hpy _ hpi 8 (by decide)
    | 1 => exact map_relab_permIdx_getElem hpy _ hpi 0 (by decide)
    | 2 => exact map_relab_permIdx_getElem hpy _ hpi 1 (by decide)
    | 3 => exact map_relab_permIdx_getElem hpy _ hpi 2 (by decide)
    | 4 => exact map_relab_permIdx_getElem hpy _ hpi 3 (by decide)
    | 5 => exact map_relab_permIdx_getElem hpy _ hpi 4 (by decide)
    | 6 => exact map_relab_permIdx_getElem hpy _ hpi 5 (by decide)
    | 7 => exact map_relab_permIdx_getElem hpy _ hpi 6 (by decide)
    | 8 => exact map_relab_permIdx_getElem hpy _ hpi 7 (by decide)
    | i + 9 => omega

private theorem st2_eq :
    st2.1 = code [9, 8, 2, 1, 3, 4, 5, 6, 7] ∧
    st2.2 = pushCanons ((List.range 6).map (fun k => permIdx (rootBlkIdx k) [9, 8, 2, 1, 3, 4, 5, 6, 7])) [] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private theorem cont_relabel {e last : List Nat} {used : List (List Nat)}
    {rest : List (List (List Nat))} (he : PermW 9 e)
    (hlast : PermW 9 last) (hused : ∀ u ∈ used, PermW 9 u)
    (h : Cont 9 last used rest) :
    Cont 9 (last.map (relab e)) (used.map (List.map (relab e))) (relabChain e rest) := by
  induction rest generalizing last used with
  | nil => trivial
  | cons Q rest' ih =>
    cases Q with
    | nil => exact h.elim
    | cons v R =>
      obtain ⟨hR, hperm, hseam, hdoor, hnew, hpw, hcont'⟩ := h
      refine ⟨by simpa using hR, ?_, hseam.map _, ?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.map_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact he.map_relab (hperm v List.mem_cons_self)
        · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw'
          exact he.map_relab (hperm w0 (List.mem_cons_of_mem _ hw0))
      · rw [show (v.map (relab e) :: R.map (List.map (relab e))) = (v :: R).map (List.map (relab e)) from rfl,
          List.isChain_map]
        exact hdoor.imp_of_mem_imp (fun a b ha hb hab => by
          unfold DoorEq at hab ⊢
          have hlen : (a.rotate (9 - 1)).length = 9 := by
            rw [List.length_rotate]; exact (hperm a ha).2.1
          rw [hab, ← List.map_rotate]
          unfold doorW
          simp only [List.map_append, List.map_drop, List.map_cons, List.map_nil,
            List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : 1 < (a.rotate (9 - 1)).length),
            List.getElem?_eq_getElem (by omega : 0 < (a.rotate (9 - 1)).length)]
          rfl)
      · intro u hu w hw
        obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
        have hw' : w ∈ (v :: R).map (List.map (relab e)) := hw
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw'
        exact not_isRotated_map_relab he (hused u0 hu0) (hperm w0 hw0) (hnew u0 hu0 w0 hw0)
      · rw [show (v.map (relab e) :: R.map (List.map (relab e))) = (v :: R).map (List.map (relab e)) from rfl,
          List.pairwise_map]
        exact hpw.imp_of_mem (fun ha hb hab => not_isRotated_map_relab he (hperm _ ha) (hperm _ hb) hab)
      · have hlastQ := hperm _ (List.getLast_mem (List.cons_ne_nil v R))
        have hused' : ∀ u ∈ used ++ v :: R, PermW 9 u := fun u hu => by
          rcases List.mem_append.mp hu with h' | h'; exact hused u h'; exact hperm u h'
        have ih' := ih hlastQ hused' hcont'
        have hgl : (v.map (relab e) :: R.map (List.map (relab e))).getLast (List.cons_ne_nil _ _) =
            ((v :: R).getLast (List.cons_ne_nil v R)).map (relab e) := by
          have hne : (v :: R).map (List.map (relab e)) ≠ [] := by simp
          change ((v :: R).map (List.map (relab e))).getLast hne = _
          exact List.getLast_map hne
        have hmap : used.map (List.map (relab e)) ++ v.map (relab e) :: R.map (List.map (relab e)) =
            (used ++ v :: R).map (List.map (relab e)) := by
          rw [← List.map_cons, ← List.map_append]
        rw [hgl, hmap]
        exact ih'

/-! ## 5. `ConditionsC 9 1 55 9` & `boundC 9 1 55 9 = 408470` -/

theorem conditionsC_9_1_55_9 : ConditionsC 9 1 55 9 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem boundC_9_1_55_9 : boundC 9 1 55 9 = 408470 := by
  decide +kernel

theorem covers_of_almanac9 {w : Almanac.Word 9} (hw : Almanac.IsSuperpermutation 9 w) :
    SuperpermutationBounds.Covers w := by
  intro p hlen hnd
  obtain ⟨u, v, huv⟩ := hw p hnd hlen
  exact ⟨u, v, huv.symm⟩

/-! ## 6. Macro Soundness, `S.WStatement 9 1 55 9`, & `Almanac.LowerBoundAt 9 408470` -/

private theorem code_lt16_inj : ∀ {w1 w2 : List Nat},
    w1.length = w2.length → (∀ a ∈ w1, a < 16) → (∀ a ∈ w2, a < 16) →
    code w1 = code w2 → w1 = w2
  | [], [], _, _, _, _ => rfl
  | a :: t1, b :: t2, hlen, h1, h2, he => by
    have htlen : t1.length = t2.length := Nat.succ.inj hlen
    have ha : a < 16 := h1 a List.mem_cons_self
    have hb : b < 16 := h2 b List.mem_cons_self
    have ht1 : ∀ x ∈ t1, x < 16 := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    have ht2 : ∀ x ∈ t2, x < 16 := fun x hx => h2 x (List.mem_cons_of_mem _ hx)
    have hct1 : code t1 < pw t1.length := code_lt t1 ht1
    have hct2 : code t2 < pw t2.length := code_lt t2 ht2
    have he' : a * pw t1.length + code t1 = b * pw t1.length + code t2 := by
      rw [code_cons, code_cons, ← htlen] at he; exact he
    have hpw : 0 < pw t1.length := Nat.pow_pos (by decide : 0 < 16)
    have hdiv : a = b := by
      have d1 := congrArg (· / pw t1.length) he'
      rw [Nat.mul_comm a _, Nat.mul_add_div hpw, Nat.div_eq_of_lt hct1, Nat.add_zero,
        Nat.mul_comm b _, Nat.mul_add_div hpw, Nat.div_eq_of_lt (htlen ▸ hct2), Nat.add_zero] at d1
      exact d1
    have hmod : code t1 = code t2 := by
      have m1 := congrArg (· % pw t1.length) he'
      rw [Nat.mul_comm a _, Nat.mul_add_mod, Nat.mod_eq_of_lt hct1,
        Nat.mul_comm b _, Nat.mul_add_mod, Nat.mod_eq_of_lt (htlen ▸ hct2)] at m1
      exact m1
    rw [hdiv, code_lt16_inj htlen ht1 ht2 hmod]

private theorem door_chain_permIdx {w : List Nat} (hw : PermW 9 w) :
    ∀ (R : List (List Nat)) (q : List Nat) (v : List Nat),
      (q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9) →
      v = permIdx q w →
      (∀ u ∈ v :: R, PermW 9 u) →
      List.IsChain (DoorEq 9) (v :: R) →
      (∀ j (hj : j < (v :: R).length), (v :: R)[j]'hj = permIdx (goBIdx j q) w) ∧
      exc 9 (code ((v :: R).getLast (List.cons_ne_nil v R))) =
        code (permIdx (excIdx (goBIdx R.length q)) w)
  | [], q, v, hq, hv, _, _ => by
    subst hv
    have hp := permW_permIdx_of_relab hw hq
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; rfl
    · rw [List.getLast_singleton, exc_code 9 _ hp.2.1 (hp.lt16 (by omega)) (by omega),
        permIdx_exc hq.2.1]
      rfl
  | v' :: R', q, v, hq, hv, hperm, hdoor => by
    subst hv
    have hdc := List.isChain_cons_cons.mp hdoor
    have hp := permW_permIdx_of_relab hw hq
    have hv' : v' = permIdx (doorIdx (excIdx q)) w := by
      unfold DoorEq at hdc
      rw [hdc.1, permIdx_exc hq.2.1, permIdx_door (excIdx_perm9 hq).2.1]
    have ih := door_chain_permIdx hw R' (doorIdx (excIdx q)) v'
      (doorIdx_perm9 (excIdx_perm9 hq)) hv'
      (fun u hu => hperm u (List.mem_cons_of_mem _ hu)) hdc.2
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero => rfl
      | succ j' => exact ih.1 j' (by simp only [List.length_cons] at hj ⊢; omega)
    · rw [List.getLast_cons (List.cons_ne_nil v' R')]; exact ih.2

private theorem relab_inj_permW9 {e : List Nat} (he : PermW 9 e) {a b : Nat}
    (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) (h : relab e a = relab e b) : a = b := by
  have ham : a ∈ e := (he.2.2 a).mpr ha
  have hbm : b ∈ e := (he.2.2 b).mpr hb
  unfold relab at h
  have hidx : e.idxOf a = e.idxOf b := Nat.succ.inj h
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ham)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hbm)
  rw [← h1, ← h2]; simp [hidx]

private theorem map_relab_inj_permW9 {e w1 w2 : List Nat} (he : PermW 9 e)
    (h1 : ∀ a ∈ w1, 1 ≤ a ∧ a ≤ 9) (h2 : ∀ a ∈ w2, 1 ≤ a ∧ a ≤ 9)
    (hm : w1.map (relab e) = w2.map (relab e)) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have := congrArg List.length hm; simpa using this
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hg := congrArg (fun l => l[i]?) hm
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq] at hg
  exact relab_inj_permW9 he (h1 _ (List.getElem_mem hi1)) (h2 _ (List.getElem_mem hi2)) hg

private theorem mem_of_map_relab_mem {e w : List Nat} {used : List (List Nat)}
    (he : PermW 9 e) (hw : PermW 9 w) (hused : ∀ u ∈ used, PermW 9 u)
    (hm : w.map (relab e) ∈ used.map (List.map (relab e))) : w ∈ used := by
  obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
  have hwu : u = w := map_relab_inj_permW9 he (fun a ha => ((hused u hu).2.2 a).mp ha) (fun a ha => (hw.2.2 a).mp ha) heq
  rwa [← hwu]

private theorem permIdx_mem_of_relab {e : List Nat} {q w : List Nat} {used : List (List Nat)}
    (he : PermW 9 e) (hw : PermW 9 w) (hused : ∀ u ∈ used, PermW 9 u)
    (hq : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9)
    (hm : permIdx q (w.map (relab e)) ∈ used.map (List.map (relab e))) :
    permIdx q w ∈ used := by
  rw [← permIdx_map (relab e) (fun i hi => by rw [hw.2.1]; exact hq.2.2 i hi)] at hm
  exact mem_of_map_relab_mem he (permW_permIdx_of_relab hw hq) hused hm

private theorem linv_st2 {e w : List Nat} {used : List (List Nat)}
    (hw : w.map (relab e) = [9, 8, 2, 1, 3, 4, 5, 6, 7]) (hwl : w.length = 9)
    (hroot : ∀ hb < 6, permIdx (rootBlkIdx hb) w ∈ used) :
    LInv st2.2 (used.map (List.map (relab e))) := by
  rw [st2_eq.2]
  apply linv_mono (linv_pushCanons _ [] [] (linv_nil []))
  intro u hu
  simp only [List.nil_append, List.mem_map, List.mem_range] at hu
  obtain ⟨k, hk, rfl⟩ := hu
  refine List.mem_map.mpr ⟨permIdx (rootBlkIdx k) w, hroot k hk, ?_⟩
  rw [permIdx_map (relab e) (fun i hi => by rw [hwl]; exact (rootBlkIdx_perm9 k (by omega)).2.2 i hi), hw]

private theorem yRef24_def_unpack :
    unpack9 0x053977 = [9, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

private theorem code_unpack9_yRef24 : code (unpack9 0x053977) = yRef9 := by decide +kernel

private theorem unpack9_yRoot24_eq : unpack9 yRoot24 = [9, 6, 7, 8, 1, 2, 3, 4, 5] := by decide +kernel

private theorem rootD2St_eq :
    rootD2St.1 = code (unpack9 yRoot24) ∧
    rootD2St.2 = pushCanons ((List.range 6).map (fun k => permIdx (rootBlkIdx k) (unpack9 yRoot24))) [] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private theorem yRef24_lt : (0x053977 : Nat) < 2 ^ 24 := by decide

private theorem relab_stepByTag_eq {e : List Nat} {y yr tag : Nat}
    (htag : tag = 1 ∨ tag = 2 ∨ tag = 3) (hy : y < 2 ^ 24) (hyr : yr < 2 ^ 24)
    (hpy : PermW 9 (unpack9 y))
    (hm : (unpack9 y).map (relab e) = unpack9 yr) :
    (unpack9 (stepByTag tag y)).map (relab e) = unpack9 (stepByTag tag yr) := by
  rw [unpack9_stepByTag htag hy, unpack9_stepByTag htag hyr,
    permIdx_map (relab e) (fun i hi => by
      rw [unpack9_len]
      have h5 : tag + 2 < 6 := by rcases htag with rfl | rfl | rfl <;> omega
      exact (excIdx_perm9 (walkBlkIdx_perm9 (tag + 2) 5 h5 (by omega))).2.2 i hi),
    hm]

private theorem relab_iterM5_eq {e : List Nat} : ∀ (k : Nat) {y yr : Nat},
    y < 2 ^ 24 → yr < 2 ^ 24 → PermW 9 (unpack9 y) →
    (unpack9 y).map (relab e) = unpack9 yr →
    (unpack9 (Nat.iterate stepM5 k y)).map (relab e) = unpack9 (Nat.iterate stepM5 k yr)
  | 0, _, _, _, _, _, hm => hm
  | k + 1, y, yr, hy, hyr, hpy, hm => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hp1 : PermW 9 (unpack9 (stepM5 y)) := by
      have := unpack9_stepByTag (tag := 3) (Or.inr (Or.inr rfl)) hy
      show PermW 9 (unpack9 (stepByTag 3 y))
      rw [this]
      exact permW_permIdx_of_relab hpy (excIdx_perm9 (walkBlkIdx_perm9 5 5 (by omega) (by omega)))
    exact relab_iterM5_eq k (stepM5_lt y hy) (stepM5_lt yr hyr) hp1
      (relab_stepByTag_eq (tag := 3) (Or.inr (Or.inr rfl)) hy hyr hpy hm)

private theorem permW_unpack9_stepByTag {tag y : Nat} (htag : tag = 1 ∨ tag = 2 ∨ tag = 3)
    (hy : y < 2 ^ 24) (hpy : PermW 9 (unpack9 y)) : PermW 9 (unpack9 (stepByTag tag y)) := by
  rw [unpack9_stepByTag htag hy]
  exact permW_permIdx_of_relab hpy (excIdx_perm9 (walkBlkIdx_perm9 (tag + 2) 5
    (by rcases htag with rfl | rfl | rfl <;> omega) (by omega)))

private theorem permW_unpack9_iterM5 : ∀ (k y : Nat), y < 2 ^ 24 → PermW 9 (unpack9 y) →
    Nat.iterate stepM5 k y < 2 ^ 24 ∧ PermW 9 (unpack9 (Nat.iterate stepM5 k y))
  | 0, _, hy, hpy => ⟨hy, hpy⟩
  | k + 1, y, hy, hpy => by
    rw [Function.iterate_succ_apply]
    exact permW_unpack9_iterM5 k (stepM5 y) (stepM5_lt y hy)
      (permW_unpack9_stepByTag (tag := 3) (Or.inr (Or.inr rfl)) hy hpy)

private theorem addM5Pow_mem : ∀ (n y : Nat) (T : List Nat) (used : List (List Nat)),
    y < 2 ^ 24 → PermW 9 (unpack9 y) → LInv T used →
    (∀ j < n, ∀ p ≤ 5, ∀ b < (if p < 5 then 8 else 6),
      permIdx (walkBlkIdx p b) (unpack9 (Nat.iterate stepM5 j y)) ∈ used) →
    let st' := addM5Pow n (code (unpack9 y), T)
    st'.1 = code (unpack9 (Nat.iterate stepM5 n y)) ∧ LInv st'.2 used
  | 0, _, _, _, _, _, hT, _ => ⟨rfl, hT⟩
  | n + 1, y, T, used, hy, hpy, hT, hmem => by
    obtain ⟨hs1, hT1⟩ := addM5Pow_mem n y T used hy hpy hT
      (fun j hj p hp b hb => hmem j (by omega) p hp b hb)
    obtain ⟨hyN, hpyN⟩ := permW_unpack9_iterM5 n y hy hpy
    let sp := addM5Pow n (code (unpack9 y), T)
    have hsp : addM5Pow (n + 1) (code (unpack9 y), T) = addMacro 5 (code (unpack9 (Nat.iterate stepM5 n y)), sp.2) := by
      show addMacro 5 sp = _
      have : sp = (sp.1, sp.2) := rfl
      rw [this, hs1]
    have hm := addPiece_mem_macro 5 (Nat.iterate stepM5 n y) (Or.inr (Or.inr rfl)) hpyN hyN sp.2 used
      (fun p hp b hb => hmem n (by omega) p hp b hb) hT1
    refine ⟨?_, ?_⟩
    · show (addM5Pow (n + 1) (code (unpack9 y), T)).1 = _
      rw [hsp, hm.1, Function.iterate_succ_apply']; rfl
    · show LInv (addM5Pow (n + 1) (code (unpack9 y), T)).2 used
      rw [hsp]; exact hm.2

private theorem add05D3_step (y0 : Nat) (T0 : List Nat) (used0 : List (List Nat))
    (last : List Nat) (rest : List (List (List Nat))) (pre : List Nat)
    (hlast : PermW 9 last) (hused0 : ∀ u ∈ used0, PermW 9 u) (hT0 : LInv T0 used0)
    (hy0 : PermW 9 (unpack9 y0)) (hlast_eq : exc 9 (code last) = code (unpack9 y0))
    (Q0 Q1 Q2 Q3 Q4 Q5 : List (List Nat)) (rest' : List (List (List Nat)))
    (hrest : rest = Q0 :: Q1 :: Q2 :: Q3 :: Q4 :: Q5 :: rest')
    (hd0 : Q0.length = 8) (hd1 : Q1.length = 8) (hd2 : Q2.length = 8)
    (hd3 : Q3.length = 8) (hd4 : Q4.length = 8) (hd5 : Q5.length = 5)
    (hs0 : seamWord9 (code (unpack9 y0)) 5 = code (Q0.head (by intro h; rw [h] at hd0; cases hd0)))
    (hs1 : ∀ (ne0 : Q0 ≠ []) (ne1 : Q1 ≠ []), seamWord9 (exc 9 (code (Q0.getLast ne0))) 5 = code (Q1.head ne1))
    (hs2 : ∀ (ne1 : Q1 ≠ []) (ne2 : Q2 ≠ []), seamWord9 (exc 9 (code (Q1.getLast ne1))) 5 = code (Q2.head ne2))
    (hs3 : ∀ (ne2 : Q2 ≠ []) (ne3 : Q3 ≠ []), seamWord9 (exc 9 (code (Q2.getLast ne2))) 5 = code (Q3.head ne3))
    (hs4 : ∀ (ne3 : Q3 ≠ []) (ne4 : Q4 ≠ []), seamWord9 (exc 9 (code (Q3.getLast ne3))) 5 = code (Q4.head ne4))
    (hs5 : ∀ (ne4 : Q4 ≠ []) (ne5 : Q5 ≠ []), seamWord9 (exc 9 (code (Q4.getLast ne4))) 5 = code (Q5.head ne5))
    (hcont : Cont 9 last used0 rest) :
    let st' := add05D3 (code (unpack9 y0), T0)
    ∃ (ne5 : Q5 ≠ []),
      st'.1 = exc 9 (code (Q5.getLast ne5)) ∧
      LInv st'.2 (used0 ++ Q0 ++ Q1 ++ Q2 ++ Q3 ++ Q4 ++ Q5) := by
  subst hrest
  cases Q0 with | nil => cases hd0 | cons v0 R0 =>
  cases Q1 with | nil => cases hd1 | cons v1 R1 =>
  cases Q2 with | nil => cases hd2 | cons v2 R2 =>
  cases Q3 with | nil => cases hd3 | cons v3 R3 =>
  cases Q4 with | nil => cases hd4 | cons v4 R4 =>
  cases Q5 with | nil => cases hd5 | cons v5 R5 =>
  obtain ⟨_, hp0, _, hd_0, _, _, hcont1⟩ := hcont
  obtain ⟨_, hp1, _, hd_1, _, _, hcont2⟩ := hcont1
  obtain ⟨_, hp2, _, hd_2, _, _, hcont3⟩ := hcont2
  obtain ⟨_, hp3, _, hd_3, _, _, hcont4⟩ := hcont3
  obtain ⟨_, hp4, _, hd_4, _, _, hcont5⟩ := hcont4
  obtain ⟨_, hp5, _, hd_5, _, _, _⟩ := hcont5
  have a0 := addBlocks_step R0 v0 T0 used0 hp0 hd_0 hT0
  let s0 := addBlocks (v0 :: R0).length (code v0) T0
  have ha0 : addPiece 5 0 (code (unpack9 y0), T0) = s0 := by
    change addBlocks 8 (seamWord9 (code (unpack9 y0)) 5) T0 = addBlocks (v0 :: R0).length (code v0) T0
    rw [hd0, hs0]; rfl
  have a1 := addBlocks_step R1 v1 s0.2 (used0 ++ v0 :: R0) hp1 hd_1 a0.2
  let s1 := addBlocks (v1 :: R1).length (code v1) s0.2
  have ha1 : addPiece 5 0 s0 = s1 := by
    change addBlocks 8 (seamWord9 s0.1 5) s0.2 = addBlocks (v1 :: R1).length (code v1) s0.2
    rw [hd1, a0.1, hs1 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]; rfl
  have a2 := addBlocks_step R2 v2 s1.2 (used0 ++ v0 :: R0 ++ v1 :: R1) hp2 hd_2 a1.2
  let s2 := addBlocks (v2 :: R2).length (code v2) s1.2
  have ha2 : addPiece 5 0 s1 = s2 := by
    change addBlocks 8 (seamWord9 s1.1 5) s1.2 = addBlocks (v2 :: R2).length (code v2) s1.2
    rw [hd2, a1.1, hs2 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]; rfl
  have a3 := addBlocks_step R3 v3 s2.2 (used0 ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2) hp3 hd_3 a2.2
  let s3 := addBlocks (v3 :: R3).length (code v3) s2.2
  have ha3 : addPiece 5 0 s2 = s3 := by
    change addBlocks 8 (seamWord9 s2.1 5) s2.2 = addBlocks (v3 :: R3).length (code v3) s2.2
    rw [hd3, a2.1, hs3 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]; rfl
  have a4 := addBlocks_step R4 v4 s3.2 (used0 ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3) hp4 hd_4 a3.2
  let s4 := addBlocks (v4 :: R4).length (code v4) s3.2
  have ha4 : addPiece 5 0 s3 = s4 := by
    change addBlocks 8 (seamWord9 s3.1 5) s3.2 = addBlocks (v4 :: R4).length (code v4) s3.2
    rw [hd4, a3.1, hs4 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]; rfl
  have a5 := addBlocks_step R5 v5 s4.2 (used0 ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3 ++ v4 :: R4) hp5 hd_5 a4.2
  let s5 := addBlocks (v5 :: R5).length (code v5) s4.2
  have ha5 : addPiece 5 3 s4 = s5 := by
    change addBlocks 5 (seamWord9 s4.1 5) s4.2 = addBlocks (v5 :: R5).length (code v5) s4.2
    rw [hd5, a4.1, hs5 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]; rfl
  have htot : add05D3 (code (unpack9 y0), T0) = s5 := by
    show addPiece 5 3 (addPiece 5 0 (addPiece 5 0 (addPiece 5 0 (addPiece 5 0 (addPiece 5 0 (code (unpack9 y0), T0)))))) = s5
    rw [ha0, ha1, ha2, ha3, ha4, ha5]
  refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
  · rw [htot]; exact a5.1
  · rw [htot]; exact a5.2

private theorem run5Ge13_inv {m y hist : Nat} {last : List Nat} {used : List (List Nat)}
    {pre : List Nat} {Q0 Q1 Q2 Q3 Q4 Q5 : List (List Nat)} {rest' : List (List (List Nat))}
    (hinv : HistInv m y hist used) (hrun : run5Ge13 hist = true)
    (hlast : PermW 9 last) (hused : ∀ u ∈ used, PermW 9 u)
    (hlast_eq : exc 9 (code last) = code (unpack9 y))
    (hpy : PermW 9 (unpack9 y))
    (hpre_len : q29 * pre.length + C29 - A9 * pre.sum = 70)
    (hpre_sc : A9 * pre.sum < q29 * pre.length + C29)
    (hpre_f : flagOf pre = 2)
    (hQ0 : ∀ j (hj : j < Q0.length), Q0[j]'hj = permIdx (walkBlkIdx 0 j) (unpack9 y))
    (hQ1 : ∀ j (hj : j < Q1.length), Q1[j]'hj = permIdx (walkBlkIdx 1 j) (unpack9 y))
    (hQ2 : ∀ j (hj : j < Q2.length), Q2[j]'hj = permIdx (walkBlkIdx 2 j) (unpack9 y))
    (hQ3 : ∀ j (hj : j < Q3.length), Q3[j]'hj = permIdx (walkBlkIdx 3 j) (unpack9 y))
    (hQ4 : ∀ j (hj : j < Q4.length), Q4[j]'hj = permIdx (walkBlkIdx 4 j) (unpack9 y))
    (hQ5 : ∀ j (hj : j < Q5.length), Q5[j]'hj = permIdx (walkBlkIdx 5 j) (unpack9 y))
    (hd0 : Q0.length = 8) (hd1 : Q1.length = 8) (hd2 : Q2.length = 8)
    (hd3 : Q3.length = 8) (hd4 : Q4.length = 8) (hd5 : Q5.length = 5)
    (hcont : Cont 9 last used (Q0 :: Q1 :: Q2 :: Q3 :: Q4 :: Q5 :: rest'))
    (hviol : Viol 9 A9 q29 C19 bn9 (pre ++ (Q0 :: Q1 :: Q2 :: Q3 :: Q4 :: Q5 :: rest').map (fun Q => 9 - 1 - Q.length))) :
    False := by
  obtain ⟨yN, r, hr, hyN, hyEq, hblkN, hblkM5⟩ := tagsAllM5_spec 13 hinv hrun
  have hpyN : PermW 9 (unpack9 yN) := by
    have h0 := hblkN 0 (by rcases hr with rfl | rfl | rfl <;> omega) 0 (by rcases hr with rfl | rfl | rfl <;> decide)
    have h0p := hused _ h0
    have hq0 := walkBlkIdx_perm9 0 0 (by omega) (by omega)
    have hid : ∀ i ∈ walkBlkIdx 0 0, i < 9 := hq0.2.2
    refine ⟨?_, unpack9_len yN, fun a => ?_⟩
    · by_contra hnd
      have hlen : (unpack9 yN).length = 9 := unpack9_len yN
      have hperm := h0p.1
      have hsub : (walkBlkIdx 0 0).toFinset = Finset.range 9 :=
        Finset.eq_of_subset_of_card_le
          (fun x hx => Finset.mem_range.mpr (hid x (List.mem_toFinset.mp hx)))
          (by rw [List.toFinset_card_of_nodup hq0.1, hq0.2.1, Finset.card_range])
      have hinj : ∀ i j (hi : i < 9) (hj : j < 9), (unpack9 yN)[i]'(hlen ▸ hi) = (unpack9 yN)[j]'(hlen ▸ hj) → i = j := by
        intro i j hi hj heq
        have him : i ∈ walkBlkIdx 0 0 := List.mem_toFinset.mp (hsub ▸ Finset.mem_range.mpr hi)
        have hjm : j ∈ walkBlkIdx 0 0 := List.mem_toFinset.mp (hsub ▸ Finset.mem_range.mpr hj)
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem him)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hjm)
        have hm1 : (permIdx (walkBlkIdx 0 0) (unpack9 yN))[(walkBlkIdx 0 0).idxOf i]'(by simp [permIdx, List.idxOf_lt_length_of_mem him]) =
            (permIdx (walkBlkIdx 0 0) (unpack9 yN))[(walkBlkIdx 0 0).idxOf j]'(by simp [permIdx, List.idxOf_lt_length_of_mem hjm]) := by
          simp only [permIdx, List.getElem_map, h1, h2, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (hlen ▸ hi), List.getElem?_eq_getElem (hlen ▸ hj), Option.getD_some, heq]
        have he := (List.Nodup.getElem_inj_iff hperm).mp hm1
        have h12 : (walkBlkIdx 0 0)[(walkBlkIdx 0 0).idxOf i]'(List.idxOf_lt_length_of_mem him) =
            (walkBlkIdx 0 0)[(walkBlkIdx 0 0).idxOf j]'(List.idxOf_lt_length_of_mem hjm) := by simp only [he]
        rw [h1, h2] at h12; exact h12
      exact hnd (List.nodup_iff_injective_getElem.mpr (fun ⟨i, hi⟩ ⟨j, hj⟩ he =>
        Fin.ext (hinj i j (hlen ▸ hi) (hlen ▸ hj) he)))
    · constructor
      · intro ha
        have hidx := List.idxOf_lt_length_of_mem ha
        have hlt9 : (unpack9 yN).idxOf a < 9 := by rw [← unpack9_len yN]; exact hidx
        have hsub : (walkBlkIdx 0 0).toFinset = Finset.range 9 :=
          Finset.eq_of_subset_of_card_le
            (fun x hx => Finset.mem_range.mpr (hid x (List.mem_toFinset.mp hx)))
            (by rw [List.toFinset_card_of_nodup hq0.1, hq0.2.1, Finset.card_range])
        have hqm : (unpack9 yN).idxOf a ∈ walkBlkIdx 0 0 := List.mem_toFinset.mp (hsub ▸ Finset.mem_range.mpr hlt9)
        have hmem_p : a ∈ permIdx (walkBlkIdx 0 0) (unpack9 yN) := by
          rw [permIdx, List.mem_map]
          exact ⟨_, hqm, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]⟩
        exact (h0p.2.2 a).mp hmem_p
      · intro ha
        have hmem_p : a ∈ permIdx (walkBlkIdx 0 0) (unpack9 yN) := (h0p.2.2 a).mpr ha
        rw [permIdx, List.mem_map] at hmem_p
        obtain ⟨i, hi, rfl⟩ := hmem_p
        have hi_lt : i < (unpack9 yN).length := by rw [unpack9_len]; exact hid i hi
        change (unpack9 yN)[i]?.getD 0 ∈ unpack9 yN
        rw [List.getElem?_eq_getElem hi_lt]; exact List.getElem_mem hi_lt
  obtain ⟨he, hyN_map⟩ := relab_unpack9_to_yRef9 yN hpyN
  set e := permIdx [1, 2, 3, 4, 5, 6, 7, 8, 0] (unpack9 yN)
  have hyN_map' : (unpack9 yN).map (relab e) = unpack9 0x053977 := by
    rw [yRef24_def_unpack]; exact hyN_map
  have hcont_e := cont_relabel he hlast hused hcont
  set used_e := used.map (List.map (relab e))
  have hused_e : ∀ u ∈ used_e, PermW 9 u := fun u hu => by
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; exact he.map_relab (hused u0 hu0)
  have hmemN_e : ∀ p ≤ r, ∀ b < (if p < r then 8 else 6),
      permIdx (walkBlkIdx p b) (unpack9 0x053977) ∈ used_e := fun p hp b hb => by
    have hq := walkBlkIdx_perm9 p b (by rcases hr with rfl | rfl | rfl <;> omega) (by split at hb <;> omega)
    rw [← hyN_map', ← permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hq.2.2 i hi)]
    exact List.mem_map.mpr ⟨_, hblkN p hp b hb, rfl⟩
  have hpyRef : PermW 9 (unpack9 0x053977) := by
    rw [← hyN_map']; exact he.map_relab hpyN
  have hmacro_r := addPiece_mem_macro r 0x053977 hr hpyRef yRef24_lt [] used_e hmemN_e (linv_nil used_e)
  set y1r := stepByTag (r - 2) 0x053977
  set y1 := stepByTag (r - 2) yN
  have hy1_lt : y1 < 2 ^ 24 := stepByTag_lt hyN
  have hy1r_lt : y1r < 2 ^ 24 := stepByTag_lt yRef24_lt
  have hpy1 : PermW 9 (unpack9 y1) := permW_unpack9_stepByTag (by rcases hr with rfl | rfl | rfl <;> omega) hyN hpyN
  have hpy1r : PermW 9 (unpack9 y1r) := permW_unpack9_stepByTag (by rcases hr with rfl | rfl | rfl <;> omega) yRef24_lt hpyRef
  have hy1_map : (unpack9 y1).map (relab e) = unpack9 y1r :=
    relab_stepByTag_eq (by rcases hr with rfl | rfl | rfl <;> omega) hyN yRef24_lt hpyN hyN_map'
  have hmemM5_e : ∀ j < 13, ∀ p ≤ 5, ∀ b < (if p < 5 then 8 else 6),
      permIdx (walkBlkIdx p b) (unpack9 (Nat.iterate stepM5 j y1r)) ∈ used_e := fun j hj p hp b hb => by
    have hq := walkBlkIdx_perm9 p b (by omega) (by split at hb <;> omega)
    obtain ⟨hyj, hpyj⟩ := permW_unpack9_iterM5 j y1 hy1_lt hpy1
    rw [← relab_iterM5_eq j hy1_lt hy1r_lt hpy1 hy1_map,
      ← permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hq.2.2 i hi)]
    exact List.mem_map.mpr ⟨_, hblkM5 j hj p hp b hb, rfl⟩
  have hpow := addM5Pow_mem 13 y1r (addMacro r (code (unpack9 0x053977), [])).2 used_e hy1r_lt hpy1r
    hmacro_r.2 hmemM5_e
  set y0r := Nat.iterate stepM5 13 y1r
  have hy0_map : (unpack9 y).map (relab e) = unpack9 y0r := by
    rw [hyEq]; exact relab_iterM5_eq 13 hy1_lt hy1r_lt hpy1 hy1_map
  have hpow_eq : addM5Pow 13 (addMacro r (yRef9, [])) =
      addM5Pow 13 (code (unpack9 y1r), (addMacro r (code (unpack9 0x053977), [])).2) := by
    rw [← code_unpack9_yRef24]
    have hmr : addMacro r (code (unpack9 0x053977), []) =
        (code (unpack9 y1r), (addMacro r (code (unpack9 0x053977), [])).2) :=
      Prod.ext hmacro_r.1 rfl
    rw [hmr]
  have hlast_e : exc 9 (code (last.map (relab e))) = code (unpack9 y0r) := by
    rw [exc_code 9 _ (he.map_relab hlast).2.1 ((he.map_relab hlast).lt16 (by omega)) (by omega),
      ← List.map_rotate, ← hy0_map]
    have hrot_e : exc 9 (code last) = code (last.rotate 8) :=
      exc_code 9 last hlast.2.1 (hlast.lt16 (by omega)) (by omega)
    rw [hlast_eq] at hrot_e
    have heq_w : last.rotate 8 = unpack9 y :=
      code_lt16_inj (by rw [List.length_rotate, hlast.2.1, unpack9_len])
        (fun a ha => hlast.lt16 (by omega) a (List.mem_rotate.mp ha)) (hpy.lt16 (by omega)) hrot_e.symm
    rw [heq_w]
  have hseam_map : ∀ (p q : Nat) (Qa Qb : List (List Nat)) (hQb : Qb ≠ []) (hQa : Qa.length = 8),
      (∀ j (hj : j < Qa.length), Qa[j]'hj = permIdx (walkBlkIdx p j) (unpack9 y)) →
      Qb[0]'(List.length_pos_of_ne_nil hQb) = permIdx (walkBlkIdx (p + 1) 0) (unpack9 y) →
      p < 5 →
      seamWord9 (exc 9 (code ((Qa.map (List.map (relab e))).getLast
        (by intro h; simp at h; rw [h] at hQa; cases hQa)))) 5 =
        code ((Qb.map (List.map (relab e))).head (by intro h; simp at h; exact hQb h)) := by
    intro p _ Qa Qb hQb hQa hQaE hQb0 hp5
    have hgl : Qa.getLast (by intro h; rw [h] at hQa; cases hQa) = permIdx (walkBlkIdx p 7) (unpack9 y) := by
      rw [List.getLast_eq_getElem]
      have := hQaE 7 (by omega); simpa [hQa] using this
    have hne_a : Qa.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hQa; cases hQa
    have hgl_e : (Qa.map (List.map (relab e))).getLast hne_a = permIdx (walkBlkIdx p 7) (unpack9 y0r) := by
      rw [List.getLast_map hne_a, hgl,
        permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact (walkBlkIdx_perm9 p 7 (by omega) (by omega)).2.2 i hi),
        hy0_map]
    have hp7 := walkBlkIdx_perm9 p 7 (by omega) (by omega)
    have hpy0r : PermW 9 (unpack9 y0r) := by rw [← hy0_map]; exact he.map_relab hpy
    have hpw7 := permW_permIdx_of_relab hpy0r hp7
    have hhd_e : (Qb.map (List.map (relab e))).head (by simp [hQb]) = permIdx (walkBlkIdx (p + 1) 0) (unpack9 y0r) := by
      rw [List.head_map, List.head_eq_getElem_zero, hQb0,
        permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact (walkBlkIdx_perm9 (p + 1) 0 (by omega) (by omega)).2.2 i hi),
        hy0_map]
    rw [hgl_e, exc_code 9 _ hpw7.2.1 (hpw7.lt16 (by omega)) (by omega),
      permIdx_exc hp7.2.1, seamWord9_5_permIdx hpy0r (excIdx_perm9 hp7), hhd_e]
    congr 1; congr 1
    have hcomp : ∀ pp ∈ List.range 5, seam5Idx (excIdx (walkBlkIdx pp 7)) = walkBlkIdx (pp + 1) 0 := by decide +kernel
    exact hcomp p (List.mem_range.mpr hp5)
  have hQ0_0 : Q0[0]'(by omega) = permIdx (walkBlkIdx 0 0) (unpack9 y) := hQ0 0 (by omega)
  have hQ1_0 : Q1[0]'(by omega) = permIdx (walkBlkIdx 1 0) (unpack9 y) := hQ1 0 (by omega)
  have hQ2_0 : Q2[0]'(by omega) = permIdx (walkBlkIdx 2 0) (unpack9 y) := hQ2 0 (by omega)
  have hQ3_0 : Q3[0]'(by omega) = permIdx (walkBlkIdx 3 0) (unpack9 y) := hQ3 0 (by omega)
  have hQ4_0 : Q4[0]'(by omega) = permIdx (walkBlkIdx 4 0) (unpack9 y) := hQ4 0 (by omega)
  have hQ5_0 : Q5[0]'(by omega) = permIdx (walkBlkIdx 5 0) (unpack9 y) := hQ5 0 (by omega)
  have hpy0r : PermW 9 (unpack9 y0r) := by rw [← hy0_map]; exact he.map_relab hpy
  have hs0_e : seamWord9 (code (unpack9 y0r)) 5 = code ((Q0.map (List.map (relab e))).head (by intro h; simp at h; rw [h] at hd0; cases hd0)) := by
    rw [← permIdx_id (unpack9_len y0r), seamWord9_5_permIdx hpy0r (by decide),
      List.head_map, List.head_eq_getElem_zero, hQ0_0,
      permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact (walkBlkIdx_perm9 0 0 (by omega) (by omega)).2.2 i hi),
      hy0_map]
    have h0e : seam5Idx [0, 1, 2, 3, 4, 5, 6, 7, 8] = walkBlkIdx 0 0 := by decide +kernel
    rw [h0e]
  have hstep := add05D3_step y0r (addM5Pow 13 (code (unpack9 y1r), (addMacro r (code (unpack9 0x053977), [])).2)).2
    used_e (last.map (relab e)) (relabChain e (Q0 :: Q1 :: Q2 :: Q3 :: Q4 :: Q5 :: rest')) pre
    (he.map_relab hlast) hused_e hpow.2 hpy0r hlast_e
    (Q0.map (List.map (relab e))) (Q1.map (List.map (relab e))) (Q2.map (List.map (relab e)))
    (Q3.map (List.map (relab e))) (Q4.map (List.map (relab e))) (Q5.map (List.map (relab e)))
    (relabChain e rest') rfl
    (by simp [hd0]) (by simp [hd1]) (by simp [hd2]) (by simp [hd3]) (by simp [hd4]) (by simp [hd5])
    hs0_e
    (fun _ _ => hseam_map 0 1 Q0 Q1 (by intro h; rw [h] at hd1; cases hd1) hd0 hQ0 hQ1_0 (by omega))
    (fun _ _ => hseam_map 1 2 Q1 Q2 (by intro h; rw [h] at hd2; cases hd2) hd1 hQ1 hQ2_0 (by omega))
    (fun _ _ => hseam_map 2 3 Q2 Q3 (by intro h; rw [h] at hd3; cases hd3) hd2 hQ2 hQ3_0 (by omega))
    (fun _ _ => hseam_map 3 4 Q3 Q4 (by intro h; rw [h] at hd4; cases hd4) hd3 hQ3 hQ4_0 (by omega))
    (fun _ _ => hseam_map 4 5 Q4 Q5 (by intro h; rw [h] at hd5; cases hd5) hd4 hQ4 hQ5_0 (by omega))
    hcont_e
  obtain ⟨ne5, hst_e, hlinv_e⟩ := hstep
  have hst_eq : add05D3 (addM5Pow 13 (addMacro r (yRef9, []))) =
      add05D3 (code (unpack9 y0r), (addM5Pow 13 (code (unpack9 y1r), (addMacro r (code (unpack9 0x053977), [])).2)).2) := by
    rw [hpow_eq]; exact congrArg add05D3 (Prod.ext hpow.1 rfl)
  have hloc : lgo 10 (add05D3 (addM5Pow 13 (addMacro r (yRef9, [])))).1
      (add05D3 (addM5Pow 13 (addMacro r (yRef9, [])))).2 19 2 = false := by
    rcases hr with rfl | rfl | rfl
    · exact local_m3_13_d3_ok
    · exact local_m4_13_d3_ok
    · exact local_m5_13_d3_ok
  rw [hst_eq, hst_e] at hloc
  let pre' := pre ++ [0, 0, 0, 0, 0, 3]
  have hmap_len : (Q0.map (List.map (relab e)) :: Q1.map (List.map (relab e)) :: Q2.map (List.map (relab e)) ::
      Q3.map (List.map (relab e)) :: Q4.map (List.map (relab e)) :: Q5.map (List.map (relab e)) ::
      relabChain e rest').map (fun Q => 9 - 1 - Q.length) =
      [0, 0, 0, 0, 0, 3] ++ rest'.map (fun Q => 9 - 1 - Q.length) := by
    simp [hd0, hd1, hd2, hd3, hd4, hd5, relabChain]
  have hviol_e : Viol 9 A9 q29 C19 bn9 (pre' ++ (relabChain e rest').map (fun Q => 9 - 1 - Q.length)) := by
    have h1 : (Q0 :: Q1 :: Q2 :: Q3 :: Q4 :: Q5 :: rest').map (fun Q => 9 - 1 - Q.length) =
        [0, 0, 0, 0, 0, 3] ++ rest'.map (fun Q => 9 - 1 - Q.length) := by
      simp [hd0, hd1, hd2, hd3, hd4, hd5]
    rw [h1, ← List.append_assoc] at hviol
    have h2 : (relabChain e rest').map (fun Q => 9 - 1 - Q.length) = rest'.map (fun Q => 9 - 1 - Q.length) := by
      simp [relabChain]
    rwa [h2]
  have hcont_e0 : Cont 9 (last.map (relab e)) used_e
      ((Q0.map (List.map (relab e))) :: (Q1.map (List.map (relab e))) :: (Q2.map (List.map (relab e))) ::
        (Q3.map (List.map (relab e))) :: (Q4.map (List.map (relab e))) :: (Q5.map (List.map (relab e))) ::
        relabChain e rest') := hcont_e
  have hneQ0 : Q0.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hd0; cases hd0
  have hneQ1 : Q1.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hd1; cases hd1
  have hneQ2 : Q2.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hd2; cases hd2
  have hneQ3 : Q3.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hd3; cases hd3
  have hneQ4 : Q4.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hd4; cases hd4
  have hneQ5 : Q5.map (List.map (relab e)) ≠ [] := by intro h; simp at h; rw [h] at hd5; cases hd5
  have extract_c : ∀ {la : List Nat} {us : List (List Nat)} {Q : List (List Nat)} {rs : List (List (List Nat))}
      (hne : Q ≠ []), Cont 9 la us (Q :: rs) →
      (∀ w ∈ Q, PermW 9 w) ∧ Cont 9 (Q.getLast hne) (us ++ Q) rs := by
    intro la us Q rs hne hc
    cases Q with
    | nil => exact absurd rfl hne
    | cons v R => exact ⟨hc.2.1, hc.2.2.2.2.2.2⟩
  obtain ⟨hp0_e, c1⟩ := extract_c hneQ0 hcont_e0
  obtain ⟨hp1_e, c2⟩ := extract_c hneQ1 c1
  obtain ⟨hp2_e, c3⟩ := extract_c hneQ2 c2
  obtain ⟨hp3_e, c4⟩ := extract_c hneQ3 c3
  obtain ⟨hp4_e, c5⟩ := extract_c hneQ4 c4
  obtain ⟨hp5_e, c6⟩ := extract_c hneQ5 c5
  have hcont_tail : Cont 9 ((Q5.map (List.map (relab e))).getLast ne5)
      (used_e ++ Q0.map (List.map (relab e)) ++ Q1.map (List.map (relab e)) ++
        Q2.map (List.map (relab e)) ++ Q3.map (List.map (relab e)) ++
        Q4.map (List.map (relab e)) ++ Q5.map (List.map (relab e))) (relabChain e rest') := c6
  have hsv' : q29 * pre'.length + C29 - A9 * pre'.sum = 19 := by
    change q29 * (pre ++ [0, 0, 0, 0, 0, 3]).length + C29 - A9 * (pre ++ [0, 0, 0, 0, 0, 3]).sum = 19
    rw [List.length_append, List.sum_append]
    change 18 * (pre.length + 6) + 108 - 53 * (pre.sum + 3) = 19
    change 18 * pre.length + 108 - 53 * pre.sum = 70 at hpre_len
    change 53 * pre.sum < 18 * pre.length + 108 at hpre_sc
    omega
  have hsc' : A9 * pre'.sum < q29 * pre'.length + C29 := by
    change 53 * (pre ++ [0, 0, 0, 0, 0, 3]).sum < 18 * (pre ++ [0, 0, 0, 0, 0, 3]).length + 108
    rw [List.length_append, List.sum_append]
    change 53 * (pre.sum + 3) < 18 * (pre.length + 6) + 108
    change 18 * pre.length + 108 - 53 * pre.sum = 70 at hpre_len
    change 53 * pre.sum < 18 * pre.length + 108 at hpre_sc
    omega
  have hf' : flagOf pre' = 2 := by
    rw [show pre' = (pre ++ [0, 0, 0, 0, 0]) ++ [3] by simp [pre'], flagOf_concat]
    unfold flagStep; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have hlast5 : PermW 9 ((Q5.map (List.map (relab e))).getLast ne5) :=
    hp5_e _ (List.getLast_mem ne5)
  have hused5 : ∀ u ∈ used_e ++ Q0.map (List.map (relab e)) ++ Q1.map (List.map (relab e)) ++
      Q2.map (List.map (relab e)) ++ Q3.map (List.map (relab e)) ++
      Q4.map (List.map (relab e)) ++ Q5.map (List.map (relab e)), PermW 9 u := by
    intro u hu
    simp only [List.mem_append] at hu
    rcases hu with (((((h | h) | h) | h) | h) | h) | h
    · exact hused_e u h
    · exact hp0_e u h
    · exact hp1_e u h
    · exact hp2_e u h
    · exact hp3_e u h
    · exact hp4_e u h
    · exact hp5_e u h
  have htrue := lgo_sound 10 (relabChain e rest') _ _ _ pre' hlast5 hused5 hlinv_e hsc' hcont_tail hviol_e
  rw [hsv', hf', hloc] at htrue
  cases htrue

private theorem local_piece_step {y : Nat} {e last : List Nat} {used : List (List Nat)}
    {T pre : List Nat} {q : List Nat} {v : List Nat} {R : List (List Nat)}
    {rest' : List (List (List Nat))} {fuel allowMask sv : Nat}
    (he : PermW 9 e) (hlast : PermW 9 last) (hused : ∀ u ∈ used, PermW 9 u)
    (hT : LInv T (used.map (List.map (relab e))))
    (hpy : PermW 9 (unpack9 y))
    (hq : q.Nodup ∧ q.length = 9 ∧ ∀ i ∈ q, i < 9)
    (hlast_eq : exc 9 (code (last.map (relab e))) = code (permIdx q ((unpack9 y).map (relab e))))
    (hsv : q29 * pre.length + C29 - A9 * pre.sum = sv)
    (hsc : A9 * pre.sum < q29 * pre.length + C29)
    (hcont : Cont 9 last used ((v :: R) :: rest'))
    (hviol : Viol 9 A9 q29 C19 bn9 (pre ++ ((v :: R) :: rest').map (fun Q => 9 - 1 - Q.length)))
    (hchk : lcheckExcept fuel (code (permIdx q ((unpack9 y).map (relab e)))) T sv (flagOf pre) 5 allowMask = true) :
    let d := 7 - R.length
    Nat.land (Nat.shiftRight allowMask d) 1 = 1 ∧
    (∀ j (hj : j < (v :: R).length), (v :: R)[j]'hj = permIdx (goBIdx j (seam5Idx q)) (unpack9 y)) ∧
    let st' := addPiece 5 d (code (permIdx q ((unpack9 y).map (relab e))), T)
    st'.1 = code (permIdx (excIdx (goBIdx R.length (seam5Idx q))) ((unpack9 y).map (relab e))) ∧
    LInv st'.2 ((used ++ v :: R).map (List.map (relab e))) := by
  have hcont_e := cont_relabel he hlast hused hcont
  have hused_e : ∀ u ∈ used.map (List.map (relab e)), PermW 9 u := fun u hu => by
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; exact he.map_relab (hused u0 hu0)
  have hviol_e : Viol 9 A9 q29 C19 bn9 (pre ++ ((v.map (relab e) :: R.map (List.map (relab e))) ::
      relabChain e rest').map (fun Q => 9 - 1 - Q.length)) := by
    have : ((v.map (relab e) :: R.map (List.map (relab e))) :: relabChain e rest').map (fun Q => 9 - 1 - Q.length) =
        ((v :: R) :: rest').map (fun Q => 9 - 1 - Q.length) := by simp [relabChain]
    rwa [this]
  rw [← hlast_eq, ← hsv] at hchk
  obtain ⟨si, _, hsw, rfl, hbit⟩ := lcheckExcept_sound fuel (last.map (relab e)) (used.map (List.map (relab e)))
    T pre 5 allowMask (v.map (relab e)) (R.map (List.map (relab e))) (relabChain e rest')
    (he.map_relab hlast) hused_e hT hsc hcont_e hviol_e hchk
  rw [hlast_eq] at hsw
  have hpye : PermW 9 ((unpack9 y).map (relab e)) := he.map_relab hpy
  rw [seamWord9_5_permIdx hpye hq] at hsw
  have hsm := seam5Idx_perm9 hq
  have hv_e : v.map (relab e) = permIdx (seam5Idx q) ((unpack9 y).map (relab e)) :=
    code_lt16_inj (by rw [(permW_permIdx_of_relab hpye hsm).2.1, (he.map_relab (hcont.2.1 v List.mem_cons_self)).2.1])
      ((permW_permIdx_of_relab hpye hsm).lt16 (by omega))
      ((he.map_relab (hcont.2.1 v List.mem_cons_self)).lt16 (by omega)) hsw
    |>.symm
  have hdc := door_chain_permIdx hpye (R.map (List.map (relab e))) (seam5Idx q) (v.map (relab e))
    hsm hv_e hcont_e.2.1 hcont_e.2.2.2.1
  have hab := addBlocks_step (R.map (List.map (relab e))) (v.map (relab e)) T
    (used.map (List.map (relab e))) hcont_e.2.1 hcont_e.2.2.2.1 hT
  have hap_eq : addPiece 5 (7 - R.length) (code (permIdx q ((unpack9 y).map (relab e))), T) =
      addBlocks (v.map (relab e) :: R.map (List.map (relab e))).length (code (v.map (relab e))) T := by
    show addBlocks (8 - (7 - R.length)) (seamWord9 (code (permIdx q ((unpack9 y).map (relab e)))) 5) T = _
    have hR := hcont.1
    rw [show 8 - (7 - R.length) = (v.map (relab e) :: R.map (List.map (relab e))).length by simp; omega,
      seamWord9_5_permIdx hpye hq, hsw]
  rw [List.length_map] at hbit
  refine ⟨hbit, ?_, ?_, ?_⟩
  · intro j hj
    have hmap_j : ((v :: R)[j]'hj).map (relab e) = (permIdx (goBIdx j (seam5Idx q)) (unpack9 y)).map (relab e) := by
      rw [permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact (goBIdx_perm9 j _ hsm).2.2 i hi)]
      have h1 := hdc.1 j (by simpa using hj)
      have h2 : ((v :: R).map (List.map (relab e)))[j]'(by simpa using hj) = ((v :: R)[j]'hj).map (relab e) :=
        List.getElem_map _
      rw [← h2]; exact h1
    exact map_relab_inj_permW9 he (fun a ha => ((hcont.2.1 _ (List.getElem_mem hj)).2.2 a).mp ha)
      (fun a ha => ((permW_permIdx_of_relab hpy (goBIdx_perm9 j _ hsm)).2.2 a).mp ha) hmap_j
  · show (addPiece 5 (7 - R.length) _).1 = _
    rw [hap_eq, hab.1, hdc.2, List.length_map]
  · show LInv (addPiece 5 (7 - R.length) _).2 _
    rw [hap_eq]
    have hmap_u : used.map (List.map (relab e)) ++ v.map (relab e) :: R.map (List.map (relab e)) =
        (used ++ v :: R).map (List.map (relab e)) := by rw [← List.map_cons, ← List.map_append]
    rw [← hmap_u]; exact hab.2

private theorem st2_next_state (p : Nat) (hp : p < 5) :
    excIdx (goBIdx 7 (seam5Idx (if p = 0 then [0, 1, 2, 3, 4, 5, 6, 7, 8] else excIdx (walkBlkIdx (p - 1) 7)))) =
      excIdx (walkBlkIdx p 7) := by
  have h1 : ∀ k ∈ List.range 5, excIdx (goBIdx 7 (seam5Idx (if k = 0 then [0, 1, 2, 3, 4, 5, 6, 7, 8] else excIdx (walkBlkIdx (k - 1) 7)))) =
      excIdx (walkBlkIdx k 7) := by decide +kernel
  exact h1 p (List.mem_range.mpr hp)

private theorem macro_step_sound {m t y hist : Nat} {last : List Nat} {used : List (List Nat)}
    {pre : List Nat} {rest : List (List (List Nat))} {fuel : Nat}
    (hsafe : Safe (fuel + 1) t y hist)
    (hinv : HistInv m y hist used)
    (hroot : ∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 y) ∈ used)
    (hlast : PermW 9 last) (hused : ∀ u ∈ used, PermW 9 u)
    (hpy : PermW 9 (unpack9 y))
    (hlast_eq : exc 9 (code last) = code (unpack9 y))
    (hsv : q29 * pre.length + C29 - A9 * pre.sum = 20 + 2 * t)
    (hsc : A9 * pre.sum < q29 * pre.length + C29)
    (hf : flagOf pre = 2)
    (hcont : Cont 9 last used rest)
    (hviol : Viol 9 A9 q29 C19 bn9 (pre ++ rest.map (fun Q => 9 - 1 - Q.length))) :
    ∃ r tNext rest' last' used' pre',
      (r = 3 ∨ r = 4 ∨ r = 5) ∧
      (r = 3 → 18 ≤ t ∧ tNext = t - 17) ∧
      (r = 4 → 9 ≤ t ∧ tNext = t - 8) ∧
      (r = 5 → tNext = t + 1) ∧
      Safe fuel tNext (stepByTag (r - 2) y) (pushHist (r - 2) y hist) ∧
      HistInv (m + 1) (stepByTag (r - 2) y) (pushHist (r - 2) y hist) used' ∧
      (∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 (stepByTag (r - 2) y)) ∈ used') ∧
      PermW 9 last' ∧ (∀ u ∈ used', PermW 9 u) ∧
      PermW 9 (unpack9 (stepByTag (r - 2) y)) ∧
      exc 9 (code last') = code (unpack9 (stepByTag (r - 2) y)) ∧
      q29 * pre'.length + C29 - A9 * pre'.sum = 20 + 2 * tNext ∧
      A9 * pre'.sum < q29 * pre'.length + C29 ∧
      flagOf pre' = 2 ∧
      Cont 9 last' used' rest' ∧
      Viol 9 A9 q29 C19 bn9 (pre' ++ rest'.map (fun Q => 9 - 1 - Q.length)) := by
  obtain ⟨ht, hM3, hM4, hM5⟩ := hsafe
  have hy_lt : y < 2 ^ 24 := histInv_y_lt hinv
  obtain ⟨he, hmap_st2⟩ := relab_unpack9_to_st2 y hpy
  set e := permIdx [3, 2, 4, 5, 6, 7, 8, 1, 0] (unpack9 y)
  have hT0 := linv_st2 hmap_st2 (unpack9_len y) hroot
  have hlast_st2 : exc 9 (code (last.map (relab e))) = code (permIdx [0, 1, 2, 3, 4, 5, 6, 7, 8] ((unpack9 y).map (relab e))) := by
    rw [exc_code 9 _ (he.map_relab hlast).2.1 ((he.map_relab hlast).lt16 (by omega)) (by omega),
      ← List.map_rotate, permIdx_id (by rw [List.length_map, unpack9_len])]
    have hre := exc_code 9 last hlast.2.1 (hlast.lt16 (by omega)) (by omega)
    rw [hlast_eq] at hre
    rw [code_lt16_inj (by rw [List.length_rotate, hlast.2.1, unpack9_len])
      (fun a ha => hlast.lt16 (by omega) a (List.mem_rotate.mp ha)) (hpy.lt16 (by omega)) hre.symm]
  have hst2_1 : code (permIdx [0, 1, 2, 3, 4, 5, 6, 7, 8] ((unpack9 y).map (relab e))) = st2.1 := by
    rw [permIdx_id (by rw [List.length_map, unpack9_len]), hmap_st2, st2_eq.1]
  have hsc_pos : ∀ {pr : List Nat} {dd : Nat} {rs : List (List (List Nat))},
      A9 * pr.sum < q29 * pr.length + C29 →
      Viol 9 A9 q29 C19 bn9 ((pr ++ [dd]) ++ rs.map (fun Q => 9 - 1 - Q.length)) →
      A9 * (pr ++ [dd]).sum < q29 * (pr ++ [dd]).length + C29 := fun {pr dd rs} hsp hv' => by
    by_cases h0 : dd = 0
    · rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton,
        Nat.mul_add, Nat.mul_add, Nat.mul_one, h0, Nat.mul_zero, Nat.add_zero]; omega
    · exact score_lt (by decide : q29 ≤ A9) (by decide : C19 ≤ C29) (by rfl : C29 = q29 * (9 - 3))
        hv' (rs.map (fun Q => 9 - 1 - Q.length)) (pr ++ [dd]) rfl ⟨pr, dd, rfl, by omega⟩
  have no_nil_piece : ∀ {la : List Nat} {us : List (List Nat)} {Q : List (List Nat)} {rs' : List (List (List Nat))},
      Cont 9 la us (Q :: rs') → ∃ v R, Q = v :: R := fun {la us Q rs'} hc => by
    cases Q with | nil => exact hc.elim | cons v R => exact ⟨v, R, rfl⟩
  have no_end_lt74 : ∀ {pr : List Nat}, Viol 9 A9 q29 C19 bn9 (pr ++ []) →
      74 ≤ q29 * pr.length + C29 - A9 * pr.sum := fun {pr} hv' => by
    simp only [List.append_nil] at hv'
    have hvv := hv'.viol
    change 53 * pr.sum + 55 < 18 * pr.length + 90 at hvv
    change 74 ≤ 18 * pr.length + 108 - 53 * pr.sum; omega
  -- Step 0 (after root / previous d=2): only (s5, d=0)
  cases rest with
  | nil =>
    have h74 := no_end_lt74 hviol; omega
  | cons Q0 rest1 =>
  obtain ⟨v0, R0, rfl⟩ := no_nil_piece hcont
  have hchk0 := lcheckRange_get 27 8 st2.1 st2.2 20 2 5 1 (20 + 2 * t) local_2_ok (by omega) (by omega) (by omega)
  have hq0_perm : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).Nodup ∧
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).length = 9 ∧
      ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat), i < 9 := by decide
  have hchk0' : lcheckExcept 8 (code (permIdx [0, 1, 2, 3, 4, 5, 6, 7, 8] ((unpack9 y).map (relab e)))) st2.2 (20 + 2 * t) (flagOf pre) 5 1 = true := by
    rw [hst2_1, hf]; exact hchk0
  have hs0 := @local_piece_step y e last used st2.2 pre [0, 1, 2, 3, 4, 5, 6, 7, 8] v0 R0 rest1 8 1 (20 + 2 * t)
    he hlast hused hT0 hpy hq0_perm hlast_st2 hsv hsc hcont hviol hchk0'
  have hd0_z : 7 - R0.length = 0 := by
    have hb := hs0.1; change Nat.land (Nat.shiftRight 1 (7 - R0.length)) 1 = 1 at hb
    have hle := hcont.1; have h7 : 7 - R0.length ≤ 7 := by omega
    interval_cases (7 - R0.length) <;> first | rfl | (simp at hb)
  have hR0_len : R0.length = 7 := by have := hcont.1; omega
  have hv0_p : ∀ j (hj : j < (v0 :: R0).length), (v0 :: R0)[j]'hj = permIdx (walkBlkIdx 0 j) (unpack9 y) := fun j hj => by
    have := hs0.2.1 j hj
    have heq : goBIdx j (seam5Idx [0, 1, 2, 3, 4, 5, 6, 7, 8]) = walkBlkIdx 0 j := by
      have h0 := goPIdx_eq_walkBlkIdx 0 (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by simp [hR0_len] at hj; omega))
      exact h0
    rwa [heq] at this
  have hst0_eq : addPiece 5 0 (code (permIdx [0, 1, 2, 3, 4, 5, 6, 7, 8] ((unpack9 y).map (relab e))), st2.2) = st2_0 := by
    show addPiece 5 0 _ = addPiece 5 0 st2; rw [hst2_1]
  have hlast1_eq : exc 9 (code (((v0 :: R0).getLast (List.cons_ne_nil _ _)).map (relab e))) =
      code (permIdx (excIdx (walkBlkIdx 0 7)) ((unpack9 y).map (relab e))) := by
    have hgl : (v0 :: R0).getLast (List.cons_ne_nil _ _) = permIdx (walkBlkIdx 0 7) (unpack9 y) := by
      rw [List.getLast_eq_getElem]; simpa [hR0_len] using hv0_p 7 (by simp [hR0_len])
    have hp7 := walkBlkIdx_perm9 0 7 (by omega) (by omega)
    have hpw := he.map_relab (permW_permIdx_of_relab hpy hp7)
    rw [hgl, exc_code 9 _ hpw.2.1 (hpw.lt16 (by omega)) (by omega),
      permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hp7.2.2 i hi),
      permIdx_exc hp7.2.1]
  have hT1 : LInv st2_0.2 ((used ++ v0 :: R0).map (List.map (relab e))) := by
    have := hs0.2.2.2; rw [hd0_z, hst0_eq] at this; exact this
  have hlast1_p := hcont.2.1 _ (List.getLast_mem (List.cons_ne_nil v0 R0))
  have hused1 : ∀ u ∈ used ++ v0 :: R0, PermW 9 u := fun u hu => by
    rcases List.mem_append.mp hu with h | h; exact hused u h; exact hcont.2.1 u h
  have hviol1 : Viol 9 A9 q29 C19 bn9 ((pre ++ [0]) ++ rest1.map (fun Q => 9 - 1 - Q.length)) := by
    simpa [List.length_cons, hR0_len, List.append_assoc] using hviol
  have hsc1 := hsc_pos hsc hviol1
  have hsv1 : q29 * (pre ++ [0]).length + C29 - A9 * (pre ++ [0]).sum = 38 + 2 * t := by
    rw [List.length_append, List.sum_append, List.length_singleton, List.sum_singleton]
    change 18 * (pre.length + 1) + 108 - 53 * (pre.sum + 0) = 38 + 2 * t
    change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
    change 53 * pre.sum < 18 * pre.length + 108 at hsc
    omega
  have hf1 : flagOf (pre ++ [0]) = 0 := by rw [flagOf_concat, flagStep_zero]
  have hcont1 := hcont.2.2.2.2.2.2
  have hnew0 := hcont.2.2.2.2.1
  -- Step 1 (after 2, 0): only (s5, d=0)
  cases rest1 with
  | nil =>
    simp only [List.map_nil, List.append_nil] at hviol1
    have hfw := flag_window hviol1.win; rw [hf1] at hfw; cases hfw
  | cons Q1 rest2 =>
  obtain ⟨v1, R1, rfl⟩ := no_nil_piece hcont1
  have hst2_0_1 : code (permIdx (excIdx (walkBlkIdx 0 7)) ((unpack9 y).map (relab e))) = st2_0.1 := by
    rw [hmap_st2]; decide +kernel
  have hchk1 := lcheckRange_get 27 8 st2_0.1 st2_0.2 38 0 5 1 (38 + 2 * t) local_2_0_ok (by omega) (by omega) (by omega)
  have hchk1' : lcheckExcept 8 (code (permIdx (excIdx (walkBlkIdx 0 7)) ((unpack9 y).map (relab e)))) st2_0.2 (38 + 2 * t) (flagOf (pre ++ [0])) 5 1 = true := by
    rw [hst2_0_1, hf1]; exact hchk1
  have hs1 := @local_piece_step y e _ _ st2_0.2 (pre ++ [0]) (excIdx (walkBlkIdx 0 7)) v1 R1 rest2 8 1 (38 + 2 * t)
    he hlast1_p hused1 hT1 hpy (excIdx_perm9 (walkBlkIdx_perm9 0 7 (by omega) (by omega))) hlast1_eq hsv1 hsc1 hcont1 hviol1 hchk1'
  have hd1_z : 7 - R1.length = 0 := by
    have hb := hs1.1; change Nat.land (Nat.shiftRight 1 (7 - R1.length)) 1 = 1 at hb
    have hle := hcont1.1; have h7 : 7 - R1.length ≤ 7 := by omega
    interval_cases (7 - R1.length) <;> first | rfl | (simp at hb)
  have hR1_len : R1.length = 7 := by have := hcont1.1; omega
  have hv1_p : ∀ j (hj : j < (v1 :: R1).length), (v1 :: R1)[j]'hj = permIdx (walkBlkIdx 1 j) (unpack9 y) := fun j hj => by
    have := hs1.2.1 j hj
    have hcmp : ∀ jj ∈ List.range 8, goBIdx jj (seam5Idx (excIdx (walkBlkIdx 0 7))) = walkBlkIdx 1 jj := by decide +kernel
    rwa [hcmp j (List.mem_range.mpr (by simp [hR1_len] at hj; omega))] at this
  have hst1_eq : addPiece 5 0 (code (permIdx (excIdx (walkBlkIdx 0 7)) ((unpack9 y).map (relab e))), st2_0.2) = st2_00 := by
    show addPiece 5 0 _ = addPiece 5 0 st2_0; rw [hst2_0_1]
  have hlast2_eq : exc 9 (code (((v1 :: R1).getLast (List.cons_ne_nil _ _)).map (relab e))) =
      code (permIdx (excIdx (walkBlkIdx 1 7)) ((unpack9 y).map (relab e))) := by
    have hgl : (v1 :: R1).getLast (List.cons_ne_nil _ _) = permIdx (walkBlkIdx 1 7) (unpack9 y) := by
      rw [List.getLast_eq_getElem]; simpa [hR1_len] using hv1_p 7 (by simp [hR1_len])
    have hp7 := walkBlkIdx_perm9 1 7 (by omega) (by omega)
    have hpw := he.map_relab (permW_permIdx_of_relab hpy hp7)
    rw [hgl, exc_code 9 _ hpw.2.1 (hpw.lt16 (by omega)) (by omega),
      permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hp7.2.2 i hi),
      permIdx_exc hp7.2.1]
  have hT2 : LInv st2_00.2 ((used ++ v0 :: R0 ++ v1 :: R1).map (List.map (relab e))) := by
    have := hs1.2.2.2; rw [hd1_z, hst1_eq] at this; exact this
  have hlast2_p := hcont1.2.1 _ (List.getLast_mem (List.cons_ne_nil v1 R1))
  have hused2 : ∀ u ∈ used ++ v0 :: R0 ++ v1 :: R1, PermW 9 u := fun u hu => by
    rcases List.mem_append.mp hu with h | h; exact hused1 u h; exact hcont1.2.1 u h
  have hviol2 : Viol 9 A9 q29 C19 bn9 ((pre ++ [0, 0]) ++ rest2.map (fun Q => 9 - 1 - Q.length)) := by
    have : (pre ++ [0]) ++ ((v1 :: R1) :: rest2).map (fun Q => 9 - 1 - Q.length) =
        (pre ++ [0, 0]) ++ rest2.map (fun Q => 9 - 1 - Q.length) := by simp [List.length_cons, hR1_len, List.append_assoc]
    exact this ▸ hviol1
  have hsc2 : A9 * (pre ++ [0, 0]).sum < q29 * (pre ++ [0, 0]).length + C29 := by
    have := hsc_pos hsc1 (by simpa [List.append_assoc] using hviol2 : Viol 9 A9 q29 C19 bn9 (((pre ++ [0]) ++ [0]) ++ rest2.map _))
    simpa [List.append_assoc] using this
  have hsv2 : q29 * (pre ++ [0, 0]).length + C29 - A9 * (pre ++ [0, 0]).sum = 56 + 2 * t := by
    rw [List.length_append, List.sum_append]
    change 18 * (pre.length + 2) + 108 - 53 * (pre.sum + 0) = 56 + 2 * t
    change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
    change 53 * pre.sum < 18 * pre.length + 108 at hsc
    omega
  have hf2 : flagOf (pre ++ [0, 0]) = 0 := by
    rw [show pre ++ [0, 0] = (pre ++ [0]) ++ [0] by simp, flagOf_concat, flagStep_zero]
  have hcont2 := hcont1.2.2.2.2.2.2
  have hnew1 := hcont1.2.2.2.2.1
  -- Step 2 (after 2, 0^2): only (s5, d=0)
  cases rest2 with
  | nil =>
    simp only [List.map_nil, List.append_nil] at hviol2
    have hfw := flag_window hviol2.win; rw [hf2] at hfw; cases hfw
  | cons Q2 rest3 =>
  obtain ⟨v2, R2, rfl⟩ := no_nil_piece hcont2
  have hst2_00_1 : code (permIdx (excIdx (walkBlkIdx 1 7)) ((unpack9 y).map (relab e))) = st2_00.1 := by
    rw [hmap_st2]; decide +kernel
  have hchk2 := lcheckRange_get 27 8 st2_00.1 st2_00.2 56 0 5 1 (56 + 2 * t) local_2_00_ok (by omega) (by omega) (by omega)
  have hchk2' : lcheckExcept 8 (code (permIdx (excIdx (walkBlkIdx 1 7)) ((unpack9 y).map (relab e)))) st2_00.2 (56 + 2 * t) (flagOf (pre ++ [0, 0])) 5 1 = true := by
    rw [hst2_00_1, hf2]; exact hchk2
  have hs2 := @local_piece_step y e _ _ st2_00.2 (pre ++ [0, 0]) (excIdx (walkBlkIdx 1 7)) v2 R2 rest3 8 1 (56 + 2 * t)
    he hlast2_p hused2 hT2 hpy (excIdx_perm9 (walkBlkIdx_perm9 1 7 (by omega) (by omega))) hlast2_eq hsv2 hsc2 hcont2 hviol2 hchk2'
  have hd2_z : 7 - R2.length = 0 := by
    have hb := hs2.1; change Nat.land (Nat.shiftRight 1 (7 - R2.length)) 1 = 1 at hb
    have hle := hcont2.1; have h7 : 7 - R2.length ≤ 7 := by omega
    interval_cases (7 - R2.length) <;> first | rfl | (simp at hb)
  have hR2_len : R2.length = 7 := by have := hcont2.1; omega
  have hv2_p : ∀ j (hj : j < (v2 :: R2).length), (v2 :: R2)[j]'hj = permIdx (walkBlkIdx 2 j) (unpack9 y) := fun j hj => by
    have := hs2.2.1 j hj
    have hcmp : ∀ jj ∈ List.range 8, goBIdx jj (seam5Idx (excIdx (walkBlkIdx 1 7))) = walkBlkIdx 2 jj := by decide +kernel
    rwa [hcmp j (List.mem_range.mpr (by simp [hR2_len] at hj; omega))] at this
  have hst2_eq : addPiece 5 0 (code (permIdx (excIdx (walkBlkIdx 1 7)) ((unpack9 y).map (relab e))), st2_00.2) = st2_000 := by
    show addPiece 5 0 _ = addPiece 5 0 st2_00; rw [hst2_00_1]
  have hlast3_eq : exc 9 (code (((v2 :: R2).getLast (List.cons_ne_nil _ _)).map (relab e))) =
      code (permIdx (excIdx (walkBlkIdx 2 7)) ((unpack9 y).map (relab e))) := by
    have hgl : (v2 :: R2).getLast (List.cons_ne_nil _ _) = permIdx (walkBlkIdx 2 7) (unpack9 y) := by
      rw [List.getLast_eq_getElem]; simpa [hR2_len] using hv2_p 7 (by simp [hR2_len])
    have hp7 := walkBlkIdx_perm9 2 7 (by omega) (by omega)
    have hpw := he.map_relab (permW_permIdx_of_relab hpy hp7)
    rw [hgl, exc_code 9 _ hpw.2.1 (hpw.lt16 (by omega)) (by omega),
      permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hp7.2.2 i hi),
      permIdx_exc hp7.2.1]
  have hT3 : LInv st2_000.2 ((used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2).map (List.map (relab e))) := by
    have := hs2.2.2.2; rw [hd2_z, hst2_eq] at this; exact this
  have hlast3_p := hcont2.2.1 _ (List.getLast_mem (List.cons_ne_nil v2 R2))
  have hused3 : ∀ u ∈ used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2, PermW 9 u := fun u hu => by
    rcases List.mem_append.mp hu with h | h; exact hused2 u h; exact hcont2.2.1 u h
  have hviol3 : Viol 9 A9 q29 C19 bn9 ((pre ++ [0, 0, 0]) ++ rest3.map (fun Q => 9 - 1 - Q.length)) := by
    have : (pre ++ [0, 0]) ++ ((v2 :: R2) :: rest3).map (fun Q => 9 - 1 - Q.length) =
        (pre ++ [0, 0, 0]) ++ rest3.map (fun Q => 9 - 1 - Q.length) := by simp [List.length_cons, hR2_len, List.append_assoc]
    exact this ▸ hviol2
  have hsc3 : A9 * (pre ++ [0, 0, 0]).sum < q29 * (pre ++ [0, 0, 0]).length + C29 := by
    have := hsc_pos hsc2 (by simpa [List.append_assoc] using hviol3 : Viol 9 A9 q29 C19 bn9 (((pre ++ [0, 0]) ++ [0]) ++ rest3.map _))
    simpa [List.append_assoc] using this
  have hsv3 : q29 * (pre ++ [0, 0, 0]).length + C29 - A9 * (pre ++ [0, 0, 0]).sum = 74 + 2 * t := by
    rw [List.length_append, List.sum_append]
    change 18 * (pre.length + 3) + 108 - 53 * (pre.sum + 0) = 74 + 2 * t
    change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
    change 53 * pre.sum < 18 * pre.length + 108 at hsc
    omega
  have hf3 : flagOf (pre ++ [0, 0, 0]) = 0 := by
    rw [show pre ++ [0, 0, 0] = (pre ++ [0, 0]) ++ [0] by simp, flagOf_concat, flagStep_zero]
  have hcont3 := hcont2.2.2.2.2.2.2
  have hnew2 := hcont2.2.2.2.2.1
  -- Step 3 (after 2, 0^3): (s5, d=0) or (s5, d=2) [needs 18 ≤ t]
  cases rest3 with
  | nil =>
    simp only [List.map_nil, List.append_nil] at hviol3
    have hfw := flag_window hviol3.win; rw [hf3] at hfw; cases hfw
  | cons Q3 rest4 =>
  obtain ⟨v3, R3, rfl⟩ := no_nil_piece hcont3
  have hst2_000_1 : code (permIdx (excIdx (walkBlkIdx 2 7)) ((unpack9 y).map (relab e))) = st2_000.1 := by
    rw [hmap_st2]; decide +kernel
  have hchk3 := lcheckRange_get 27 8 st2_000.1 st2_000.2 74 0 5 5 (74 + 2 * t) local_2_000_ok (by omega) (by omega) (by omega)
  have hchk3' : lcheckExcept 8 (code (permIdx (excIdx (walkBlkIdx 2 7)) ((unpack9 y).map (relab e)))) st2_000.2 (74 + 2 * t) (flagOf (pre ++ [0, 0, 0])) 5 5 = true := by
    rw [hst2_000_1, hf3]; exact hchk3
  have hs3 := @local_piece_step y e _ _ st2_000.2 (pre ++ [0, 0, 0]) (excIdx (walkBlkIdx 2 7)) v3 R3 rest4 8 5 (74 + 2 * t)
    he hlast3_p hused3 hT3 hpy (excIdx_perm9 (walkBlkIdx_perm9 2 7 (by omega) (by omega))) hlast3_eq hsv3 hsc3 hcont3 hviol3 hchk3'
  have hd3_c : 7 - R3.length = 0 ∨ 7 - R3.length = 2 := by
    have hb := hs3.1; change Nat.land (Nat.shiftRight 5 (7 - R3.length)) 1 = 1 at hb
    have hle := hcont3.1
    have h8 : 7 - R3.length ≤ 7 := by omega
    interval_cases (7 - R3.length) <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp at hb)
  have hv3_p : ∀ j (hj : j < (v3 :: R3).length), (v3 :: R3)[j]'hj = permIdx (walkBlkIdx 3 j) (unpack9 y) := fun j hj => by
    have := hs3.2.1 j hj
    have hcmp : ∀ jj ∈ List.range 8, goBIdx jj (seam5Idx (excIdx (walkBlkIdx 2 7))) = walkBlkIdx 3 jj := by decide +kernel
    rwa [hcmp j (List.mem_range.mpr (by have := hcont3.1; simp at hj; omega))] at this
  have hnew3 := hcont3.2.2.2.2.1
  rcases hd3_c with hd3_z | hd3_2
  · -- d3 = 0: continue to Step 4
    have hR3_len : R3.length = 7 := by have := hcont3.1; omega
    have hst3_eq : addPiece 5 0 (code (permIdx (excIdx (walkBlkIdx 2 7)) ((unpack9 y).map (relab e))), st2_000.2) = st2_0000 := by
      show addPiece 5 0 _ = addPiece 5 0 st2_000; rw [hst2_000_1]
    have hlast4_eq : exc 9 (code (((v3 :: R3).getLast (List.cons_ne_nil _ _)).map (relab e))) =
        code (permIdx (excIdx (walkBlkIdx 3 7)) ((unpack9 y).map (relab e))) := by
      have hgl : (v3 :: R3).getLast (List.cons_ne_nil _ _) = permIdx (walkBlkIdx 3 7) (unpack9 y) := by
        rw [List.getLast_eq_getElem]; simpa [hR3_len] using hv3_p 7 (by simp [hR3_len])
      have hp7 := walkBlkIdx_perm9 3 7 (by omega) (by omega)
      have hpw := he.map_relab (permW_permIdx_of_relab hpy hp7)
      rw [hgl, exc_code 9 _ hpw.2.1 (hpw.lt16 (by omega)) (by omega),
        permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hp7.2.2 i hi),
        permIdx_exc hp7.2.1]
    have hT4 : LInv st2_0000.2 ((used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3).map (List.map (relab e))) := by
      have := hs3.2.2.2; rw [hd3_z, hst3_eq] at this; exact this
    have hlast4_p := hcont3.2.1 _ (List.getLast_mem (List.cons_ne_nil v3 R3))
    have hused4 : ∀ u ∈ used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3, PermW 9 u := fun u hu => by
      rcases List.mem_append.mp hu with h | h; exact hused3 u h; exact hcont3.2.1 u h
    have hviol4 : Viol 9 A9 q29 C19 bn9 ((pre ++ [0, 0, 0, 0]) ++ rest4.map (fun Q => 9 - 1 - Q.length)) := by
      have : (pre ++ [0, 0, 0]) ++ ((v3 :: R3) :: rest4).map (fun Q => 9 - 1 - Q.length) =
          (pre ++ [0, 0, 0, 0]) ++ rest4.map (fun Q => 9 - 1 - Q.length) := by simp [List.length_cons, hR3_len, List.append_assoc]
      exact this ▸ hviol3
    have hsc4 : A9 * (pre ++ [0, 0, 0, 0]).sum < q29 * (pre ++ [0, 0, 0, 0]).length + C29 := by
      have := hsc_pos hsc3 (by simpa [List.append_assoc] using hviol4 : Viol 9 A9 q29 C19 bn9 (((pre ++ [0, 0, 0]) ++ [0]) ++ rest4.map _))
      simpa [List.append_assoc] using this
    have hsv4 : q29 * (pre ++ [0, 0, 0, 0]).length + C29 - A9 * (pre ++ [0, 0, 0, 0]).sum = 92 + 2 * t := by
      rw [List.length_append, List.sum_append]
      change 18 * (pre.length + 4) + 108 - 53 * (pre.sum + 0) = 92 + 2 * t
      change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
      change 53 * pre.sum < 18 * pre.length + 108 at hsc
      omega
    have hf4 : flagOf (pre ++ [0, 0, 0, 0]) = 0 := by
      rw [show pre ++ [0, 0, 0, 0] = (pre ++ [0, 0, 0]) ++ [0] by simp, flagOf_concat, flagStep_zero]
    have hcont4 := hcont3.2.2.2.2.2.2
    -- Step 4 (after 2, 0^4): (s5, d=0) or (s5, d=2) [needs 9 ≤ t]
    cases rest4 with
    | nil =>
      simp only [List.map_nil, List.append_nil] at hviol4
      have hfw := flag_window hviol4.win; rw [hf4] at hfw; cases hfw
    | cons Q4 rest5 =>
    obtain ⟨v4, R4, rfl⟩ := no_nil_piece hcont4
    have hst2_0000_1 : code (permIdx (excIdx (walkBlkIdx 3 7)) ((unpack9 y).map (relab e))) = st2_0000.1 := by
      rw [hmap_st2]; decide +kernel
    have hchk4 := lcheckRange_get 27 12 st2_0000.1 st2_0000.2 92 0 5 5 (92 + 2 * t) local_2_0000_ok (by omega) (by omega) (by omega)
    have hchk4' : lcheckExcept 12 (code (permIdx (excIdx (walkBlkIdx 3 7)) ((unpack9 y).map (relab e)))) st2_0000.2 (92 + 2 * t) (flagOf (pre ++ [0, 0, 0, 0])) 5 5 = true := by
      rw [hst2_0000_1, hf4]; exact hchk4
    have hs4 := @local_piece_step y e _ _ st2_0000.2 (pre ++ [0, 0, 0, 0]) (excIdx (walkBlkIdx 3 7)) v4 R4 rest5 12 5 (92 + 2 * t)
      he hlast4_p hused4 hT4 hpy (excIdx_perm9 (walkBlkIdx_perm9 3 7 (by omega) (by omega))) hlast4_eq hsv4 hsc4 hcont4 hviol4 hchk4'
    have hd4_c : 7 - R4.length = 0 ∨ 7 - R4.length = 2 := by
      have hb := hs4.1; change Nat.land (Nat.shiftRight 5 (7 - R4.length)) 1 = 1 at hb
      have hle := hcont4.1
      have h8 : 7 - R4.length ≤ 7 := by omega
      interval_cases (7 - R4.length) <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp at hb)
    have hv4_p : ∀ j (hj : j < (v4 :: R4).length), (v4 :: R4)[j]'hj = permIdx (walkBlkIdx 4 j) (unpack9 y) := fun j hj => by
      have := hs4.2.1 j hj
      have hcmp : ∀ jj ∈ List.range 8, goBIdx jj (seam5Idx (excIdx (walkBlkIdx 3 7))) = walkBlkIdx 4 jj := by decide +kernel
      rwa [hcmp j (List.mem_range.mpr (by have := hcont4.1; simp at hj; omega))] at this
    have hnew4 := hcont4.2.2.2.2.1
    rcases hd4_c with hd4_z | hd4_2
    · -- d4 = 0: continue to Step 5
      have hR4_len : R4.length = 7 := by have := hcont4.1; omega
      have hst4_eq : addPiece 5 0 (code (permIdx (excIdx (walkBlkIdx 3 7)) ((unpack9 y).map (relab e))), st2_0000.2) = st2_00000 := by
        show addPiece 5 0 _ = addPiece 5 0 st2_0000; rw [hst2_0000_1]
      have hlast5_eq : exc 9 (code (((v4 :: R4).getLast (List.cons_ne_nil _ _)).map (relab e))) =
          code (permIdx (excIdx (walkBlkIdx 4 7)) ((unpack9 y).map (relab e))) := by
        have hgl : (v4 :: R4).getLast (List.cons_ne_nil _ _) = permIdx (walkBlkIdx 4 7) (unpack9 y) := by
          rw [List.getLast_eq_getElem]; simpa [hR4_len] using hv4_p 7 (by simp [hR4_len])
        have hp7 := walkBlkIdx_perm9 4 7 (by omega) (by omega)
        have hpw := he.map_relab (permW_permIdx_of_relab hpy hp7)
        rw [hgl, exc_code 9 _ hpw.2.1 (hpw.lt16 (by omega)) (by omega),
          permIdx_map (relab e) (fun i hi => by rw [unpack9_len]; exact hp7.2.2 i hi),
          permIdx_exc hp7.2.1]
      have hT5 : LInv st2_00000.2 ((used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3 ++ v4 :: R4).map (List.map (relab e))) := by
        have := hs4.2.2.2; rw [hd4_z, hst4_eq] at this; exact this
      have hlast5_p := hcont4.2.1 _ (List.getLast_mem (List.cons_ne_nil v4 R4))
      have hused5 : ∀ u ∈ used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3 ++ v4 :: R4, PermW 9 u := fun u hu => by
        rcases List.mem_append.mp hu with h | h; exact hused4 u h; exact hcont4.2.1 u h
      have hviol5 : Viol 9 A9 q29 C19 bn9 ((pre ++ [0, 0, 0, 0, 0]) ++ rest5.map (fun Q => 9 - 1 - Q.length)) := by
        have : (pre ++ [0, 0, 0, 0]) ++ ((v4 :: R4) :: rest5).map (fun Q => 9 - 1 - Q.length) =
            (pre ++ [0, 0, 0, 0, 0]) ++ rest5.map (fun Q => 9 - 1 - Q.length) := by simp [List.length_cons, hR4_len, List.append_assoc]
        exact this ▸ hviol4
      have hsc5 : A9 * (pre ++ [0, 0, 0, 0, 0]).sum < q29 * (pre ++ [0, 0, 0, 0, 0]).length + C29 := by
        have := hsc_pos hsc4 (by simpa [List.append_assoc] using hviol5 : Viol 9 A9 q29 C19 bn9 (((pre ++ [0, 0, 0, 0]) ++ [0]) ++ rest5.map _))
        simpa [List.append_assoc] using this
      have hsv5 : q29 * (pre ++ [0, 0, 0, 0, 0]).length + C29 - A9 * (pre ++ [0, 0, 0, 0, 0]).sum = 110 + 2 * t := by
        rw [List.length_append, List.sum_append]
        change 18 * (pre.length + 5) + 108 - 53 * (pre.sum + 0) = 110 + 2 * t
        change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
        change 53 * pre.sum < 18 * pre.length + 108 at hsc
        omega
      have hf5 : flagOf (pre ++ [0, 0, 0, 0, 0]) = 0 := by
        rw [show pre ++ [0, 0, 0, 0, 0] = (pre ++ [0, 0, 0, 0]) ++ [0] by simp, flagOf_concat, flagStep_zero]
      have hcont5 := hcont4.2.2.2.2.2.2
      -- Step 5 (after 2, 0^5): (s5, d=2) if t ≤ 24, or (s5, d=2/3) if t ∈ {25, 26}
      cases rest5 with
      | nil =>
        simp only [List.map_nil, List.append_nil] at hviol5
        have hfw := flag_window hviol5.win; rw [hf5] at hfw; cases hfw
      | cons Q5 rest6 =>
      obtain ⟨v5, R5, rfl⟩ := no_nil_piece hcont5
      have hst2_00000_1 : code (permIdx (excIdx (walkBlkIdx 4 7)) ((unpack9 y).map (relab e))) = st2_00000.1 := by
        rw [hmap_st2]; decide +kernel
      have hd5_c : 7 - R5.length = 2 ∨ (25 ≤ t ∧ 7 - R5.length = 3) := by
        by_cases ht24 : t ≤ 24
        · have hchk5 := lcheckRange_get 25 12 st2_00000.1 st2_00000.2 110 0 5 4 (110 + 2 * t)
            local_2_00000_ok (by omega) (by omega) (by omega)
          have hchk5' : lcheckExcept 12 (code (permIdx (excIdx (walkBlkIdx 4 7)) ((unpack9 y).map (relab e)))) st2_00000.2 (110 + 2 * t) (flagOf (pre ++ [0, 0, 0, 0, 0])) 5 4 = true := by
            rw [hst2_00000_1, hf5]; exact hchk5
          have hs5 := @local_piece_step y e _ _ st2_00000.2 (pre ++ [0, 0, 0, 0, 0]) (excIdx (walkBlkIdx 4 7)) v5 R5 rest6 12 4 (110 + 2 * t)
            he hlast5_p hused5 hT5 hpy (excIdx_perm9 (walkBlkIdx_perm9 4 7 (by omega) (by omega))) hlast5_eq hsv5 hsc5 hcont5 hviol5 hchk5'
          have hb := hs5.1; change Nat.land (Nat.shiftRight 4 (7 - R5.length)) 1 = 1 at hb
          have hle := hcont5.1; have h7 : 7 - R5.length ≤ 7 := by omega
          interval_cases (7 - R5.length) <;> first | exact Or.inl rfl | (simp at hb)
        · have hchk5 := lcheckRange_get 2 12 st2_00000.1 st2_00000.2 160 0 5 12 (110 + 2 * t)
            local_2_00000_hi_ok (by omega) (by omega) (by omega)
          have hchk5' : lcheckExcept 12 (code (permIdx (excIdx (walkBlkIdx 4 7)) ((unpack9 y).map (relab e)))) st2_00000.2 (110 + 2 * t) (flagOf (pre ++ [0, 0, 0, 0, 0])) 5 12 = true := by
            rw [hst2_00000_1, hf5]; exact hchk5
          have hs5 := @local_piece_step y e _ _ st2_00000.2 (pre ++ [0, 0, 0, 0, 0]) (excIdx (walkBlkIdx 4 7)) v5 R5 rest6 12 12 (110 + 2 * t)
            he hlast5_p hused5 hT5 hpy (excIdx_perm9 (walkBlkIdx_perm9 4 7 (by omega) (by omega))) hlast5_eq hsv5 hsc5 hcont5 hviol5 hchk5'
          have hb := hs5.1; change Nat.land (Nat.shiftRight 12 (7 - R5.length)) 1 = 1 at hb
          have hle := hcont5.1; have h7 : 7 - R5.length ≤ 7 := by omega
          interval_cases (7 - R5.length) <;> first | exact Or.inl rfl | exact Or.inr ⟨by omega, rfl⟩ | (simp at hb)
      have hv5_p : ∀ j (hj : j < (v5 :: R5).length), (v5 :: R5)[j]'hj = permIdx (walkBlkIdx 5 j) (unpack9 y) := by
        by_cases ht24 : t ≤ 24
        · have hchk5 := lcheckRange_get 25 12 st2_00000.1 st2_00000.2 110 0 5 4 (110 + 2 * t)
            local_2_00000_ok (by omega) (by omega) (by omega)
          have hchk5' : lcheckExcept 12 (code (permIdx (excIdx (walkBlkIdx 4 7)) ((unpack9 y).map (relab e)))) st2_00000.2 (110 + 2 * t) (flagOf (pre ++ [0, 0, 0, 0, 0])) 5 4 = true := by
            rw [hst2_00000_1, hf5]; exact hchk5
          have hs5 := @local_piece_step y e _ _ st2_00000.2 (pre ++ [0, 0, 0, 0, 0]) (excIdx (walkBlkIdx 4 7)) v5 R5 rest6 12 4 (110 + 2 * t)
            he hlast5_p hused5 hT5 hpy (excIdx_perm9 (walkBlkIdx_perm9 4 7 (by omega) (by omega))) hlast5_eq hsv5 hsc5 hcont5 hviol5 hchk5'
          intro j hj
          have := hs5.2.1 j hj
          have hcmp : ∀ jj ∈ List.range 8, goBIdx jj (seam5Idx (excIdx (walkBlkIdx 4 7))) = walkBlkIdx 5 jj := by decide +kernel
          rwa [hcmp j (List.mem_range.mpr (by have := hcont5.1; simp at hj; omega))] at this
        · have hchk5 := lcheckRange_get 2 12 st2_00000.1 st2_00000.2 160 0 5 12 (110 + 2 * t)
            local_2_00000_hi_ok (by omega) (by omega) (by omega)
          have hchk5' : lcheckExcept 12 (code (permIdx (excIdx (walkBlkIdx 4 7)) ((unpack9 y).map (relab e)))) st2_00000.2 (110 + 2 * t) (flagOf (pre ++ [0, 0, 0, 0, 0])) 5 12 = true := by
            rw [hst2_00000_1, hf5]; exact hchk5
          have hs5 := @local_piece_step y e _ _ st2_00000.2 (pre ++ [0, 0, 0, 0, 0]) (excIdx (walkBlkIdx 4 7)) v5 R5 rest6 12 12 (110 + 2 * t)
            he hlast5_p hused5 hT5 hpy (excIdx_perm9 (walkBlkIdx_perm9 4 7 (by omega) (by omega))) hlast5_eq hsv5 hsc5 hcont5 hviol5 hchk5'
          intro j hj
          have := hs5.2.1 j hj
          have hcmp : ∀ jj ∈ List.range 8, goBIdx jj (seam5Idx (excIdx (walkBlkIdx 4 7))) = walkBlkIdx 5 jj := by decide +kernel
          rwa [hcmp j (List.mem_range.mpr (by have := hcont5.1; simp at hj; omega))] at this
      have hnew5 := hcont5.2.2.2.2.1
      have hcoll5_kill : (∃ dist cid, checkColl 5 dist cid y (pushHist 3 y hist) = true) → False := by
        rintro ⟨dist, cid, hcc⟩
        obtain ⟨cp, hcp, cb, hcb, u, hu, hrot⟩ := checkColl_hit hinv hpy (Or.inr (Or.inr rfl)) hcc
        have hlen5 : 5 ≤ (v5 :: R5).length := by rcases hd5_c with h | ⟨_, h⟩ <;> (have := hcont5.1; simp; omega)
        interval_cases cp
        · have hw : permIdx (walkBlkIdx 0 cb) (unpack9 y) ∈ v0 :: R0 := by
            rw [← hv0_p cb (by simp [hR0_len]; omega)]; exact List.getElem_mem _
          exact hnew0 u hu _ hw hrot
        · have hw : permIdx (walkBlkIdx 1 cb) (unpack9 y) ∈ v1 :: R1 := by
            rw [← hv1_p cb (by simp [hR1_len]; omega)]; exact List.getElem_mem _
          exact hnew1 u (by simp [hu]) _ hw hrot
        · have hw : permIdx (walkBlkIdx 2 cb) (unpack9 y) ∈ v2 :: R2 := by
            rw [← hv2_p cb (by simp [hR2_len]; omega)]; exact List.getElem_mem _
          exact hnew2 u (by simp [hu]) _ hw hrot
        · have hw : permIdx (walkBlkIdx 3 cb) (unpack9 y) ∈ v3 :: R3 := by
            rw [← hv3_p cb (by simp [hR3_len]; omega)]; exact List.getElem_mem _
          exact hnew3 u (by simp [hu]) _ hw hrot
        · have hw : permIdx (walkBlkIdx 4 cb) (unpack9 y) ∈ v4 :: R4 := by
            rw [← hv4_p cb (by simp [hR4_len]; omega)]; exact List.getElem_mem _
          exact hnew4 u (by simp [hu]) _ hw hrot
        · have hw : permIdx (walkBlkIdx 5 cb) (unpack9 y) ∈ v5 :: R5 := by
            rw [← hv5_p cb (by omega)]; exact List.getElem_mem _
          exact hnew5 u (by simp [hu]) _ hw hrot
      rcases hM5 with hcoll | ⟨hr13, hsafe'⟩
      · exact (hcoll5_kill hcoll).elim
      · rcases hd5_c with hd5_2 | ⟨ht25, hd5_3⟩
        · -- Surviving M_5 with d = 2!
          have hR5_len : R5.length = 5 := by have := hcont5.1; omega
          let used' := used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3 ++ v4 :: R4 ++ v5 :: R5
          let pre' := pre ++ [0, 0, 0, 0, 0, 2]
          have hlast'_p := hcont5.2.1 _ (List.getLast_mem (List.cons_ne_nil v5 R5))
          have hused' : ∀ u ∈ used', PermW 9 u := fun u hu => by
            rcases List.mem_append.mp hu with h | h; exact hused5 u h; exact hcont5.2.1 u h
          have hgl5 : (v5 :: R5).getLast (List.cons_ne_nil v5 R5) = permIdx (walkBlkIdx 5 5) (unpack9 y) := by
            rw [List.getLast_eq_getElem]; simpa [hR5_len] using hv5_p 5 (by simp [hR5_len])
          have hlast'_eq : exc 9 (code ((v5 :: R5).getLast (List.cons_ne_nil v5 R5))) = code (unpack9 (stepByTag 3 y)) := by
            have hp5 := walkBlkIdx_perm9 5 5 (by omega) (by omega)
            have hpw5 := permW_permIdx_of_relab hpy hp5
            rw [hgl5, exc_code 9 _ hpw5.2.1 (hpw5.lt16 (by omega)) (by omega),
              permIdx_exc hp5.2.1, unpack9_stepByTag (Or.inr (Or.inr rfl)) hy_lt]
          have hblk_all : ∀ p ≤ 5, ∀ b < (if p < 5 then 8 else 6), permIdx (walkBlkIdx p b) (unpack9 y) ∈ used' := by
            intro p hp b hb
            interval_cases p
            · have hm : permIdx (walkBlkIdx 0 b) (unpack9 y) ∈ v0 :: R0 := by
                rw [← hv0_p b (by simp [hR0_len]; simp at hb; omega)]; exact List.getElem_mem _
              simp only [used', List.mem_append, hm, or_true, true_or]
            · have hm : permIdx (walkBlkIdx 1 b) (unpack9 y) ∈ v1 :: R1 := by
                rw [← hv1_p b (by simp [hR1_len]; simp at hb; omega)]; exact List.getElem_mem _
              simp only [used', List.mem_append, hm, or_true, true_or]
            · have hm : permIdx (walkBlkIdx 2 b) (unpack9 y) ∈ v2 :: R2 := by
                rw [← hv2_p b (by simp [hR2_len]; simp at hb; omega)]; exact List.getElem_mem _
              simp only [used', List.mem_append, hm, or_true, true_or]
            · have hm : permIdx (walkBlkIdx 3 b) (unpack9 y) ∈ v3 :: R3 := by
                rw [← hv3_p b (by simp [hR3_len]; simp at hb; omega)]; exact List.getElem_mem _
              simp only [used', List.mem_append, hm, or_true, true_or]
            · have hm : permIdx (walkBlkIdx 4 b) (unpack9 y) ∈ v4 :: R4 := by
                rw [← hv4_p b (by simp [hR4_len]; simp at hb; omega)]; exact List.getElem_mem _
              simp only [used', List.mem_append, hm, or_true, true_or]
            · have hm : permIdx (walkBlkIdx 5 b) (unpack9 y) ∈ v5 :: R5 := by
                rw [← hv5_p b (by simp [hR5_len]; simp at hb; omega)]; exact List.getElem_mem _
              simp only [used', List.mem_append, hm, or_true, true_or]
          have hroot' : ∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 (stepByTag 3 y)) ∈ used' := by
            intro hb hhb
            rw [unpack9_stepByTag (Or.inr (Or.inr rfl)) hy_lt,
              permIdx_compose9 (excIdx_perm9 (walkBlkIdx_perm9 5 5 (by omega) (by omega))).2.1
                (rootBlkIdx_perm9 hb (by omega)).2.2,
              exc_walkBlk_5_5, ← exc_walkBlk_5_5,
              rootBlk_compose_5 hb (List.mem_range.mpr hhb)]
            exact hblk_all 5 (by omega) hb (by simp [hhb])
          have hviol' : Viol 9 A9 q29 C19 bn9 (pre' ++ rest6.map (fun Q => 9 - 1 - Q.length)) := by
            have : (pre ++ [0, 0, 0, 0, 0]) ++ ((v5 :: R5) :: rest6).map (fun Q => 9 - 1 - Q.length) =
                pre' ++ rest6.map (fun Q => 9 - 1 - Q.length) := by simp [pre', List.length_cons, hR5_len, List.append_assoc]
            exact this ▸ hviol5
          have hsc' : A9 * pre'.sum < q29 * pre'.length + C29 := by
            have := hsc_pos hsc5 (by simpa [pre', List.append_assoc] using hviol' :
              Viol 9 A9 q29 C19 bn9 (((pre ++ [0, 0, 0, 0, 0]) ++ [2]) ++ rest6.map _))
            simpa [pre', List.append_assoc] using this
          have hsv' : q29 * pre'.length + C29 - A9 * pre'.sum = 20 + 2 * (t + 1) := by
            change 18 * (pre ++ [0, 0, 0, 0, 0, 2]).length + 108 - 53 * (pre ++ [0, 0, 0, 0, 0, 2]).sum = 20 + 2 * (t + 1)
            rw [List.length_append, List.sum_append]
            change 18 * (pre.length + 6) + 108 - 53 * (pre.sum + 2) = 20 + 2 * (t + 1)
            change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
            change 53 * pre.sum < 18 * pre.length + 108 at hsc
            omega
          have hf' : flagOf pre' = 2 := by
            rw [show pre' = (pre ++ [0, 0, 0, 0, 0]) ++ [2] by simp [pre'], flagOf_concat]
            unfold flagStep; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          exact ⟨5, t + 1, rest6, (v5 :: R5).getLast (List.cons_ne_nil v5 R5), used', pre',
            Or.inr (Or.inr rfl), (fun h => by cases h), (fun h => by cases h), (fun _ => rfl),
            hsafe', ⟨3, y, hist, Or.inr (Or.inr rfl), hy_lt, rfl, rfl,
              histInv_mono hinv (fun u hu => by simp [used', hu]), hblk_all⟩,
            hroot', hlast'_p, hused',
            permW_unpack9_stepByTag (Or.inr (Or.inr rfl)) hy_lt hpy,
            hlast'_eq, hsv', hsc', hf', hcont5.2.2.2.2.2.2, hviol'⟩
        · -- d = 3 at t ∈ {25, 26}: t = 26 dies by Safe.t ≤ 26; t = 25 dies by run5Ge13_inv!
          have ht25_eq : t = 25 := by
            have ht' : t + 1 ≤ 26 := by cases fuel with | zero => exact hsafe'.elim | succ _ => exact hsafe'.1
            omega
          subst ht25_eq
          have hR5_len : R5.length = 4 := by have := hcont5.1; omega
          exact (run5Ge13_inv hinv (hr13 rfl) hlast hused hlast_eq hpy
            (by rw [hsv]) hsc hf hv0_p hv1_p hv2_p hv3_p hv4_p hv5_p
            (by simp [hR0_len]) (by simp [hR1_len]) (by simp [hR2_len]) (by simp [hR3_len]) (by simp [hR4_len]) (by simp [hR5_len])
            hcont hviol).elim
    · -- d4 = 2 → M_4!
      have ht9 : 9 ≤ t := by
        obtain ⟨p, hp⟩ := flag_zero hf4
        have hn := hviol4.neg (pre ++ [0, 0, 0, 0]) (2 :: rest5.map (fun Q => 9 - 1 - Q.length))
          (by simp [List.length_cons, hcont4.1]; omega) ⟨p, hp⟩ ⟨2, _, rfl, by omega⟩
        change 53 * (pre ++ [0, 0, 0, 0]).sum < 18 * (pre ++ [0, 0, 0, 0]).length at hn
        rw [List.length_append, List.sum_append] at hn
        change 53 * pre.sum < 18 * (pre.length + 4) at hn
        change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
        change 53 * pre.sum < 18 * pre.length + 108 at hsc
        omega
      have hcoll4_kill : (∃ dist cid, checkColl 4 dist cid y (pushHist 2 y hist) = true) → False := by
        rintro ⟨dist, cid, hcc⟩
        obtain ⟨cp, hcp, cb, hcb, u, hu, hrot⟩ := checkColl_hit hinv hpy (Or.inr (Or.inl rfl)) hcc
        have hR4_len : R4.length = 5 := by have := hcont4.1; omega
        interval_cases cp
        · exact hnew0 u hu _ (by rw [← hv0_p cb (by simp [hR0_len]; omega)]; exact List.getElem_mem _) hrot
        · exact hnew1 u (by simp [hu]) _ (by rw [← hv1_p cb (by simp [hR1_len]; omega)]; exact List.getElem_mem _) hrot
        · exact hnew2 u (by simp [hu]) _ (by rw [← hv2_p cb (by simp [hR2_len]; omega)]; exact List.getElem_mem _) hrot
        · exact hnew3 u (by simp [hu]) _ (by rw [← hv3_p cb (by simp [hR3_len]; omega)]; exact List.getElem_mem _) hrot
        · exact hnew4 u (by simp [hu]) _ (by rw [← hv4_p cb (by simp [hR4_len]; omega)]; exact List.getElem_mem _) hrot
      rcases hM4 ht9 with hcoll | hsafe'
      · exact (hcoll4_kill hcoll).elim
      · have hR4_len : R4.length = 5 := by have := hcont4.1; omega
        let used' := used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3 ++ v4 :: R4
        let pre' := pre ++ [0, 0, 0, 0, 2]
        have hlast'_p := hcont4.2.1 _ (List.getLast_mem (List.cons_ne_nil v4 R4))
        have hused' : ∀ u ∈ used', PermW 9 u := fun u hu => by
          rcases List.mem_append.mp hu with h | h; exact hused4 u h; exact hcont4.2.1 u h
        have hgl4 : (v4 :: R4).getLast (List.cons_ne_nil v4 R4) = permIdx (walkBlkIdx 4 5) (unpack9 y) := by
          rw [List.getLast_eq_getElem]; simpa [hR4_len] using hv4_p 5 (by simp [hR4_len])
        have hlast'_eq : exc 9 (code ((v4 :: R4).getLast (List.cons_ne_nil v4 R4))) = code (unpack9 (stepByTag 2 y)) := by
          have hp4 := walkBlkIdx_perm9 4 5 (by omega) (by omega)
          have hpw4 := permW_permIdx_of_relab hpy hp4
          rw [hgl4, exc_code 9 _ hpw4.2.1 (hpw4.lt16 (by omega)) (by omega),
            permIdx_exc hp4.2.1, unpack9_stepByTag (Or.inr (Or.inl rfl)) hy_lt]
        have hblk_all : ∀ p ≤ 4, ∀ b < (if p < 4 then 8 else 6), permIdx (walkBlkIdx p b) (unpack9 y) ∈ used' := by
          intro p hp b hb
          interval_cases p
          · have hm : permIdx (walkBlkIdx 0 b) (unpack9 y) ∈ v0 :: R0 := by
              rw [← hv0_p b (by simp [hR0_len]; simp at hb; omega)]; exact List.getElem_mem _
            simp only [used', List.mem_append, hm, or_true, true_or]
          · have hm : permIdx (walkBlkIdx 1 b) (unpack9 y) ∈ v1 :: R1 := by
              rw [← hv1_p b (by simp [hR1_len]; simp at hb; omega)]; exact List.getElem_mem _
            simp only [used', List.mem_append, hm, or_true, true_or]
          · have hm : permIdx (walkBlkIdx 2 b) (unpack9 y) ∈ v2 :: R2 := by
              rw [← hv2_p b (by simp [hR2_len]; simp at hb; omega)]; exact List.getElem_mem _
            simp only [used', List.mem_append, hm, or_true, true_or]
          · have hm : permIdx (walkBlkIdx 3 b) (unpack9 y) ∈ v3 :: R3 := by
              rw [← hv3_p b (by simp [hR3_len]; simp at hb; omega)]; exact List.getElem_mem _
            simp only [used', List.mem_append, hm, or_true, true_or]
          · have hm : permIdx (walkBlkIdx 4 b) (unpack9 y) ∈ v4 :: R4 := by
              rw [← hv4_p b (by simp [hR4_len]; simp at hb; omega)]; exact List.getElem_mem _
            simp only [used', List.mem_append, hm, or_true, true_or]
        have hroot' : ∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 (stepByTag 2 y)) ∈ used' := by
          intro hb hhb
          rw [unpack9_stepByTag (Or.inr (Or.inl rfl)) hy_lt,
            permIdx_compose9 (excIdx_perm9 (walkBlkIdx_perm9 4 5 (by omega) (by omega))).2.1
              (rootBlkIdx_perm9 hb (by omega)).2.2,
            rootBlk_compose_4 hb (List.mem_range.mpr hhb)]
          exact hblk_all 4 (by omega) hb (by simp [hhb])
        have hviol' : Viol 9 A9 q29 C19 bn9 (pre' ++ rest5.map (fun Q => 9 - 1 - Q.length)) := by
          have : (pre ++ [0, 0, 0, 0]) ++ ((v4 :: R4) :: rest5).map (fun Q => 9 - 1 - Q.length) =
              pre' ++ rest5.map (fun Q => 9 - 1 - Q.length) := by simp [pre', List.length_cons, hR4_len, List.append_assoc]
          exact this ▸ hviol4
        have hsc' : A9 * pre'.sum < q29 * pre'.length + C29 := by
          have := hsc_pos hsc4 (by simpa [pre', List.append_assoc] using hviol' :
            Viol 9 A9 q29 C19 bn9 (((pre ++ [0, 0, 0, 0]) ++ [2]) ++ rest5.map _))
          simpa [pre', List.append_assoc] using this
        have hsv' : q29 * pre'.length + C29 - A9 * pre'.sum = 20 + 2 * (t - 8) := by
          change 18 * (pre ++ [0, 0, 0, 0, 2]).length + 108 - 53 * (pre ++ [0, 0, 0, 0, 2]).sum = 20 + 2 * (t - 8)
          rw [List.length_append, List.sum_append]
          change 18 * (pre.length + 5) + 108 - 53 * (pre.sum + 2) = 20 + 2 * (t - 8)
          change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
          change 53 * pre.sum < 18 * pre.length + 108 at hsc
          omega
        have hf' : flagOf pre' = 2 := by
          rw [show pre' = (pre ++ [0, 0, 0, 0]) ++ [2] by simp [pre'], flagOf_concat]
          unfold flagStep; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        exact ⟨4, t - 8, rest5, (v4 :: R4).getLast (List.cons_ne_nil v4 R4), used', pre',
          Or.inr (Or.inl rfl), (fun h => by cases h), (fun _ => ⟨ht9, rfl⟩), (fun h => by cases h),
          hsafe', ⟨2, y, hist, Or.inr (Or.inl rfl), hy_lt, rfl, rfl,
            histInv_mono hinv (fun u hu => by simp [used', hu]), hblk_all⟩,
          hroot', hlast'_p, hused',
          permW_unpack9_stepByTag (Or.inr (Or.inl rfl)) hy_lt hpy,
          hlast'_eq, hsv', hsc', hf', hcont4.2.2.2.2.2.2, hviol'⟩
  · -- d3 = 2 → M_3!
    have ht18 : 18 ≤ t := by
      obtain ⟨p, hp⟩ := flag_zero hf3
      have hn := hviol3.neg (pre ++ [0, 0, 0]) (2 :: rest4.map (fun Q => 9 - 1 - Q.length))
        (by simp [List.length_cons, hcont3.1]; omega) ⟨p, hp⟩ ⟨2, _, rfl, by omega⟩
      change 53 * (pre ++ [0, 0, 0]).sum < 18 * (pre ++ [0, 0, 0]).length at hn
      rw [List.length_append, List.sum_append] at hn
      change 53 * pre.sum < 18 * (pre.length + 3) at hn
      change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
      change 53 * pre.sum < 18 * pre.length + 108 at hsc
      omega
    have hcoll3_kill : (∃ dist cid, checkColl 3 dist cid y (pushHist 1 y hist) = true) → False := by
      rintro ⟨dist, cid, hcc⟩
      obtain ⟨cp, hcp, cb, hcb, u, hu, hrot⟩ := checkColl_hit hinv hpy (Or.inl rfl) hcc
      have hR3_len : R3.length = 5 := by have := hcont3.1; omega
      interval_cases cp
      · exact hnew0 u hu _ (by rw [← hv0_p cb (by simp [hR0_len]; omega)]; exact List.getElem_mem _) hrot
      · exact hnew1 u (by simp [hu]) _ (by rw [← hv1_p cb (by simp [hR1_len]; omega)]; exact List.getElem_mem _) hrot
      · exact hnew2 u (by simp [hu]) _ (by rw [← hv2_p cb (by simp [hR2_len]; omega)]; exact List.getElem_mem _) hrot
      · exact hnew3 u (by simp [hu]) _ (by rw [← hv3_p cb (by simp [hR3_len]; omega)]; exact List.getElem_mem _) hrot
    rcases hM3 ht18 with hcoll | hsafe'
    · exact (hcoll3_kill hcoll).elim
    · have hR3_len : R3.length = 5 := by have := hcont3.1; omega
      let used' := used ++ v0 :: R0 ++ v1 :: R1 ++ v2 :: R2 ++ v3 :: R3
      let pre' := pre ++ [0, 0, 0, 2]
      have hlast'_p := hcont3.2.1 _ (List.getLast_mem (List.cons_ne_nil v3 R3))
      have hused' : ∀ u ∈ used', PermW 9 u := fun u hu => by
        rcases List.mem_append.mp hu with h | h; exact hused3 u h; exact hcont3.2.1 u h
      have hgl3 : (v3 :: R3).getLast (List.cons_ne_nil v3 R3) = permIdx (walkBlkIdx 3 5) (unpack9 y) := by
        rw [List.getLast_eq_getElem]; simpa [hR3_len] using hv3_p 5 (by simp [hR3_len])
      have hlast'_eq : exc 9 (code ((v3 :: R3).getLast (List.cons_ne_nil v3 R3))) = code (unpack9 (stepByTag 1 y)) := by
        have hp3 := walkBlkIdx_perm9 3 5 (by omega) (by omega)
        have hpw3 := permW_permIdx_of_relab hpy hp3
        rw [hgl3, exc_code 9 _ hpw3.2.1 (hpw3.lt16 (by omega)) (by omega),
          permIdx_exc hp3.2.1, unpack9_stepByTag (Or.inl rfl) hy_lt]
      have hblk_all : ∀ p ≤ 3, ∀ b < (if p < 3 then 8 else 6), permIdx (walkBlkIdx p b) (unpack9 y) ∈ used' := by
        intro p hp b hb
        interval_cases p
        · have hm : permIdx (walkBlkIdx 0 b) (unpack9 y) ∈ v0 :: R0 := by
            rw [← hv0_p b (by simp [hR0_len]; simp at hb; omega)]; exact List.getElem_mem _
          simp only [used', List.mem_append, hm, or_true, true_or]
        · have hm : permIdx (walkBlkIdx 1 b) (unpack9 y) ∈ v1 :: R1 := by
            rw [← hv1_p b (by simp [hR1_len]; simp at hb; omega)]; exact List.getElem_mem _
          simp only [used', List.mem_append, hm, or_true, true_or]
        · have hm : permIdx (walkBlkIdx 2 b) (unpack9 y) ∈ v2 :: R2 := by
            rw [← hv2_p b (by simp [hR2_len]; simp at hb; omega)]; exact List.getElem_mem _
          simp only [used', List.mem_append, hm, or_true, true_or]
        · have hm : permIdx (walkBlkIdx 3 b) (unpack9 y) ∈ v3 :: R3 := by
            rw [← hv3_p b (by simp [hR3_len]; simp at hb; omega)]; exact List.getElem_mem _
          simp only [used', List.mem_append, hm, or_true, true_or]
      have hroot' : ∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 (stepByTag 1 y)) ∈ used' := by
        intro hb hhb
        rw [unpack9_stepByTag (Or.inl rfl) hy_lt,
          permIdx_compose9 (excIdx_perm9 (walkBlkIdx_perm9 3 5 (by omega) (by omega))).2.1
            (rootBlkIdx_perm9 hb (by omega)).2.2,
          rootBlk_compose_3 hb (List.mem_range.mpr hhb)]
        exact hblk_all 3 (by omega) hb (by simp [hhb])
      have hviol' : Viol 9 A9 q29 C19 bn9 (pre' ++ rest4.map (fun Q => 9 - 1 - Q.length)) := by
        have : (pre ++ [0, 0, 0]) ++ ((v3 :: R3) :: rest4).map (fun Q => 9 - 1 - Q.length) =
            pre' ++ rest4.map (fun Q => 9 - 1 - Q.length) := by simp [pre', List.length_cons, hR3_len, List.append_assoc]
        exact this ▸ hviol3
      have hsc' : A9 * pre'.sum < q29 * pre'.length + C29 := by
        have := hsc_pos hsc3 (by simpa [pre', List.append_assoc] using hviol' :
          Viol 9 A9 q29 C19 bn9 (((pre ++ [0, 0, 0]) ++ [2]) ++ rest4.map _))
        simpa [pre', List.append_assoc] using this
      have hsv' : q29 * pre'.length + C29 - A9 * pre'.sum = 20 + 2 * (t - 17) := by
        change 18 * (pre ++ [0, 0, 0, 2]).length + 108 - 53 * (pre ++ [0, 0, 0, 2]).sum = 20 + 2 * (t - 17)
        rw [List.length_append, List.sum_append]
        change 18 * (pre.length + 4) + 108 - 53 * (pre.sum + 2) = 20 + 2 * (t - 17)
        change 18 * pre.length + 108 - 53 * pre.sum = 20 + 2 * t at hsv
        change 53 * pre.sum < 18 * pre.length + 108 at hsc
        omega
      have hf' : flagOf pre' = 2 := by
        rw [show pre' = (pre ++ [0, 0, 0]) ++ [2] by simp [pre'], flagOf_concat]
        unfold flagStep; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      exact ⟨3, t - 17, rest4, (v3 :: R3).getLast (List.cons_ne_nil v3 R3), used', pre',
        Or.inl rfl, (fun _ => ⟨ht18, rfl⟩), (fun h => by cases h), (fun h => by cases h),
        hsafe', ⟨1, y, hist, Or.inl rfl, hy_lt, rfl, rfl,
          histInv_mono hinv (fun u hu => by simp [used', hu]), hblk_all⟩,
        hroot', hlast'_p, hused',
        permW_unpack9_stepByTag (Or.inl rfl) hy_lt hpy,
        hlast'_eq, hsv', hsc', hf', hcont3.2.2.2.2.2.2, hviol'⟩

private theorem macro_sound : ∀ (fuel m t y hist : Nat) (last : List Nat) (used : List (List Nat))
    (pre : List Nat) (rest : List (List (List Nat))),
    Safe fuel t y hist →
    HistInv m y hist used →
    (∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 y) ∈ used) →
    PermW 9 last → (∀ u ∈ used, PermW 9 u) → PermW 9 (unpack9 y) →
    exc 9 (code last) = code (unpack9 y) →
    q29 * pre.length + C29 - A9 * pre.sum = 20 + 2 * t →
    A9 * pre.sum < q29 * pre.length + C29 →
    flagOf pre = 2 →
    Cont 9 last used rest →
    Viol 9 A9 q29 C19 bn9 (pre ++ rest.map (fun Q => 9 - 1 - Q.length)) →
    False
  | 0, _, _, _, _, _, _, _, _, hs, _, _, _, _, _, _, _, _, _, _, _ => hs
  | fuel + 1, _, _, _, _, _, _, _, _, hs, hinv, hroot, hlast, hused, hpy, hle, hsv, hsc, hf, hcont, hviol => by
    obtain ⟨r, tN, rest', last', used', pre', _, _, _, _, hsafe', hinv', hroot', hlast', hused', hpy', hle', hsv', hsc', hf', hcont', hviol'⟩ :=
      macro_step_sound hs hinv hroot hlast hused hpy hle hsv hsc hf hcont hviol
    exact macro_sound fuel _ tN _ _ last' used' pre' rest'
      hsafe' hinv' hroot' hlast' hused' hpy' hle' hsv' hsc' hf' hcont' hviol'

/-- Unconditional pure-kernel proof of `S.WStatement 9 1 55 9` via the `2.78M`-node macro tree. -/
theorem wstatement_9_1_55_9 : S.WStatement 9 1 55 9 := by
  intro L hL hwin
  by_contra hnb
  have hnb' : 53 * (wdef 9 L).sum + 55 < 18 * (wdef 9 L).length + 90 := by
    unfold ChainC.WindowBound at hnb
    omega
  induction hn : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    have hviol : Viol 9 A9 q29 C19 bn9 (wdef 9 L) := by
      refine ⟨hwin, hnb', ?_, ?_⟩
      · intro u v hds hu hv
        have hds' : List.map (fun P : List (List Nat) => 9 - 1 - P.length) L = u ++ v := hds
        obtain ⟨Lu, Lv, rfl, hLu, hLv⟩ := List.map_eq_append_iff.mp hds'
        have hwv : ChainC.IsWindow (wdef 9 Lv) := by
          show ChainC.IsWindow (List.map _ Lv); rw [hLv]; rw [hds] at hwin; exact isWindow_suffix hwin hu hv
        have hlt : Lv.length < n := by
          obtain ⟨p, hp⟩ := hu
          have h1 : Lu.length = u.length := by rw [← hLu, List.length_map]
          rw [← hn, List.length_append, h1, hp, List.length_append, List.length_singleton]; omega
        have hbv : ChainC.WindowBound 9 1 55 9 (wdef 9 Lv) := by
          by_contra hb
          exact ih Lv.length hlt Lv (hL.infix ⟨Lu, [], by simp⟩) hwv hb
            (by unfold ChainC.WindowBound at hb; omega) rfl
        have hbv' : ChainC.WindowBound 9 1 55 9 v := by rw [← hLv]; exact hbv
        rw [hds] at hnb'
        exact neg_of_bounds (k := 9) (by decide : 1 ≤ 9 * (9 - 3)) hbv' (by rw [← hds]; exact hnb)
      · intro u f v hds hune
        by_contra hf
        have hds' : List.map (fun P : List (List Nat) => 9 - 1 - P.length) L =
            u ++ List.replicate f 0 ++ v := hds
        obtain ⟨Luf, Lv, rfl, hLuf, hLv⟩ := List.map_eq_append_iff.mp hds'
        obtain ⟨Lu, Lf, rfl, hLu, hLf⟩ := List.map_eq_append_iff.mp hLuf
        have hLune : Lu ≠ [] := by rintro rfl; exact hune (by simpa using hLu.symm)
        obtain ⟨Lu', Pp, hLu'⟩ := (List.eq_nil_or_concat Lu).resolve_left hLune
        rw [List.concat_eq_append] at hLu'; subst hLu'
        have hLflen : Lf.length = f := by have := congrArg List.length hLf; simpa using this
        have hfull : ∀ Q ∈ Lf, Q.length = 8 := by
          intro Q hQ
          have h0 : 8 - Q.length ∈ List.replicate f 0 := by rw [← hLf]; exact List.mem_map.mpr ⟨Q, hQ, rfl⟩
          have h1 := (List.mem_replicate.mp h0).2
          have h2 := hL.size_le Q (by simp [hQ]); omega
        have hinf : (Pp :: Lf.take 7) <:+: (Lu' ++ [Pp] ++ Lf ++ Lv) := by
          have e : Lu' ++ [Pp] ++ Lf ++ Lv =
              Lu' ++ (Pp :: Lf.take 7) ++ (Lf.drop 7 ++ Lv) := by
            conv_lhs => rw [← List.take_append_drop 7 Lf]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact ⟨Lu', Lf.drop 7 ++ Lv, e.symm⟩
        have hc0 := hL.infix hinf
        have hPp : Pp ≠ [] := hc0.pieces_ne Pp List.mem_cons_self
        have hc1 := hc0.trim (by omega) hPp
        have hep : PermW 9 (Pp.getLast hPp) := hc1.words _ List.mem_cons_self _ List.mem_cons_self
        have hc2 := hc1.relabel hep
        have hid : (Pp.getLast hPp).map (relab (Pp.getLast hPp)) = List.range' 1 9 := by
          rw [map_relab_self hep.1, hep.2.1]
        have hshape : relabChain (Pp.getLast hPp) ([Pp.getLast hPp] :: Lf.take 7) =
            [List.range' 1 9] :: relabChain (Pp.getLast hPp) (Lf.take 7) := by
          simp [relabChain, hid]
        rw [hshape] at hc2
        have hidp : PermW 9 (List.range' 1 9) := hc2.words _ List.mem_cons_self _ List.mem_cons_self
        have hcl := List.pairwise_cons.mp (show List.Pairwise (fun a b => ¬ a ~r b)
          (List.range' 1 9 :: (relabChain (Pp.getLast hPp) (Lf.take 7)).flatten) from by
            have := hc2.classes; rw [List.flatten_cons] at this; exact this)
        have hcont := cont_of_chain (by omega) (relabChain (Pp.getLast hPp) (Lf.take 7))
          [List.range' 1 9] [List.range' 1 9] (List.cons_ne_nil _ _) hc2
          (fun u hu w hw => by rw [List.mem_singleton.mp hu]; exact hcl.1 w hw)
        have htrue := run_complete 9 (by omega) (by omega) 7
          (relabChain (Pp.getLast hPp) (Lf.take 7)) (runStart 9) [] (List.range' 1 9)
          [List.range' 1 9]
          (by simp only [relabChain, List.length_map, List.length_take, hLflen]; omega)
          (by intro Q hQ; obtain ⟨Q0, hQ0, rfl⟩ := List.mem_map.mp hQ; rw [List.length_map]; exact hfull Q0 (List.mem_of_mem_take hQ0))
          hidp (fun u hu => by rw [List.mem_singleton.mp hu]; exact hidp)
          (by show exc 9 (idc 9) = _; rw [idc_code])
          (by show TInv 9 (Tr.ins Tr.leaf (canon 9 (idc 9))) [List.range' 1 9]; rw [idc_code]; exact tinv_ins (tinv_leaf 9 []) (List.range' 1 9))
          rfl rfl rfl hcont
        have hrun' : goK 9 0 0 0 0 0 (fun _ _ => true) 7 (runStart 9) [] = false := runSearch_9_false
        rw [hrun'] at htrue; cases htrue
    obtain ⟨x, restd, hx, hxpos⟩ := hwin.first_partial
    cases L with
    | nil => cases hx
    | cons Q0 rest =>
      have hQ0 : Q0 ≠ [] := hL.pieces_ne Q0 List.mem_cons_self
      obtain ⟨v0, R0, rfl⟩ := List.exists_cons_of_ne_nil hQ0
      have hv0 : PermW 9 v0 := hL.words _ List.mem_cons_self v0 List.mem_cons_self
      have hL' := hL.relabel hv0
      have hviol' : Viol 9 A9 q29 C19 bn9 (wdef 9 (relabChain v0 ((v0 :: R0) :: rest))) := by
        rw [wdef_relabChain]; exact hviol
      have hshape : relabChain v0 ((v0 :: R0) :: rest) =
          (List.range' 1 9 :: R0.map (List.map (relab v0))) :: relabChain v0 rest := by
        simp [relabChain, map_relab_self hv0.1, hv0.2.1]
      rw [hshape] at hL' hviol'
      generalize R0.map (List.map (relab v0)) = R1 at hL' hviol'
      generalize relabChain v0 rest = rest1 at hL' hviol'
      have hperm : ∀ w ∈ List.range' 1 9 :: R1, PermW 9 w := hL'.words _ List.mem_cons_self
      have hcl : List.Pairwise (fun a b => ¬ a ~r b)
          ((List.range' 1 9 :: R1) ++ rest1.flatten) := by
        have := hL'.classes; rw [List.flatten_cons] at this; exact this
      have hcl' := List.pairwise_append.mp hcl
      have hsz := hL'.size_le _ List.mem_cons_self
      have hdoor := door_chain (by omega) _ hperm (hL'.doors _ List.mem_cons_self) hcl'.1
      have hcont := cont_of_chain (by omega) rest1 (List.range' 1 9 :: R1)
        (List.range' 1 9 :: R1) (List.cons_ne_nil _ _) hL' hcl'.2.2
      have hd : 9 - 1 - (List.range' 1 9 :: R1).length = 7 - R1.length := by
        simp only [List.length_cons]; omega
      simp only [wdef, List.map_cons, hd] at hviol'
      have hdpos : 0 < 7 - R1.length := by
        obtain ⟨x', r', hx', hpos'⟩ := hviol'.win.first_partial
        cases hx'; exact hpos'
      have hsc := score_lt (by decide : q29 ≤ A9) (by decide : C19 ≤ C29) (by rfl : C29 = q29 * (9 - 3))
        hviol' (rest1.map (fun P => 9 - 1 - P.length)) [7 - R1.length] rfl ⟨[], 7 - R1.length, rfl, hdpos⟩
      simp only [List.sum_singleton, List.length_singleton, Nat.mul_one] at hsc
      have hd_le2 : 7 - R1.length ≤ 2 := by
        change 53 * (7 - R1.length) < 18 + 108 at hsc; omega
      have hdc : 7 - R1.length = 1 ∨ 7 - R1.length = 2 := by omega
      have hlast_p : PermW 9 ((List.range' 1 9 :: R1).getLast (List.cons_ne_nil _ _)) :=
        hperm _ (List.getLast_mem _)
      have hused0 : ∀ u ∈ List.range' 1 9 :: R1, PermW 9 u := hperm
      rcases hdc with hd1 | hd2
      · -- Root d = 1 dies immediately via `root_d1_false`!
        have hR1_len : R1.length = 6 := by simp only [List.length_cons] at hsz; omega
        have hab := addBlocks_step R1 (List.range' 1 9) [] [] hperm hdoor (linv_nil [])
        have hap : rootD1St = addBlocks (List.range' 1 9 :: R1).length (code (List.range' 1 9)) [] := by
          show addBlocks 7 (idc 9) [] = _
          rw [idc_code, show (List.range' 1 9 :: R1).length = 7 by simp [hR1_len]]
        have htrue := lgo_sound 4 rest1 _ _ rootD1St.2 [1] hlast_p hused0
          (by rw [hap]; simpa using hab.2)
          (by change 53 * 1 < 18 * 1 + 108; decide)
          hcont (by simpa [hd1] using hviol')
        rw [show exc 9 (code ((List.range' 1 9 :: R1).getLast (List.cons_ne_nil _ _))) = rootD1St.1 by rw [hap]; exact hab.1.symm,
          show q29 * [1].length + C29 - A9 * [1].sum = 73 by decide,
          show flagOf [1] = 1 by decide,
          root_d1_false] at htrue
        cases htrue
      · -- Root d = 2 enters `macro_sound` via `N9WSearchTop.safe_root`!
        have hR1_len : R1.length = 5 := by simp only [List.length_cons] at hsz; omega
        have hp_r9 : PermW 9 (List.range' 1 9) := ⟨by decide, by decide, fun a => by
          rw [List.mem_range']; exact ⟨fun ⟨i, hi, he⟩ => by omega, fun ⟨h1, h9⟩ => ⟨a - 1, by omega, by omega⟩⟩⟩
        have hdp := door_chain_permIdx hp_r9 R1 [0, 1, 2, 3, 4, 5, 6, 7, 8]
          (List.range' 1 9) (by decide) (permIdx_id (by decide)).symm hperm hdoor
        have hpy0 : PermW 9 (unpack9 yRoot24) := by
          rw [unpack9_yRoot24_eq]; exact ⟨by decide, by decide, fun a => by simp; omega⟩
        have hlast_y0 : exc 9 (code ((List.range' 1 9 :: R1).getLast (List.cons_ne_nil _ _))) = code (unpack9 yRoot24) := by
          rw [hdp.2, hR1_len, unpack9_yRoot24_eq]
          decide +kernel
        have hroot0 : ∀ hb < 6, permIdx (rootBlkIdx hb) (unpack9 yRoot24) ∈ List.range' 1 9 :: R1 := by
          intro hb hhb
          have heq : permIdx (rootBlkIdx hb) (unpack9 yRoot24) = permIdx (goBIdx hb [0, 1, 2, 3, 4, 5, 6, 7, 8]) (List.range' 1 9) := by
            rw [unpack9_yRoot24_eq]; exact (by decide +kernel : ∀ k ∈ List.range 6,
              permIdx (rootBlkIdx k) [9, 6, 7, 8, 1, 2, 3, 4, 5] = permIdx (goBIdx k [0, 1, 2, 3, 4, 5, 6, 7, 8]) (List.range' 1 9)) hb (List.mem_range.mpr hhb)
          rw [heq, ← hdp.1 hb (by simp [hR1_len]; omega)]
          exact List.getElem_mem _
        exact macro_sound 200 0 0 yRoot24 (pushHist 0 yRoot24 0) _ (List.range' 1 9 :: R1) [2] rest1
          safe_root ⟨rfl, rfl, hroot0⟩ hroot0 hlast_p hused0 hpy0 hlast_y0
          (by decide) (by decide) (by decide) hcont (by simpa [hd2] using hviol')

/-- Unconditional pure-kernel lower bound `Almanac.LowerBoundAt 9 408470`. -/
theorem lower_nine_408470 : Almanac.LowerBoundAt 9 408470 := by
  intro w hw
  have hcov : SuperpermutationBounds.Covers w := covers_of_almanac9 hw
  have hM : ModelStatement 9 1 55 9 := modelStatement_of_wstatement wstatement_9_1_55_9
  have hge := covers_length_ge_boundC_of_model (by omega) conditionsC_9_1_55_9 hM w hcov
  rwa [boundC_9_1_55_9] at hge

end Superperm.SmallN.N9WSearchSound
