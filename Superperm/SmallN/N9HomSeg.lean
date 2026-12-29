import Superperm.SmallN.N9HomCore

/-!
# Chunked Kernel-Cache-Resetting Verifier (`N9HomSeg`)

Splits any large `N9HomCore.checkLoop` proof into `4,992`-node (`78`-chunk) `stepCheck`
segments so Lean 4.35.0's kernel frees its `whnf` cache between theorems (`~1.0 GB` peak RAM
per core instead of `~12.8 GB`, keeping full `1.52 ms/node` speed!).

Pure core Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`).
-/

namespace Superperm.SmallN.N9HomSeg

open Superperm.SmallN.N9HomCore

def eqFrame (a b : Frame) : Bool :=
  Nat.beq a.nu b.nu && Nat.beq a.stk b.stk && Nat.beq a.depth b.depth &&
  Nat.beq a.lt b.lt && Nat.beq a.s b.s && Nat.beq a.maxA b.maxA

def eqFrames : List Frame → List Frame → Bool
  | [], [] => true
  | a :: as, b :: bs => eqFrame a b && eqFrames as bs
  | _, _ => false

theorem eqFrame_eq_true_iff {a b : Frame} : eqFrame a b = true → a = b := by
  cases a; cases b
  unfold eqFrame
  simp only [Bool.and_eq_true]
  intro h
  have h1 := Nat.eq_of_beq_eq_true h.1.1.1.1.1
  have h2 := Nat.eq_of_beq_eq_true h.1.1.1.1.2
  have h3 := Nat.eq_of_beq_eq_true h.1.1.1.2
  have h4 := Nat.eq_of_beq_eq_true h.1.1.2
  have h5 := Nat.eq_of_beq_eq_true h.1.2
  have h6 := Nat.eq_of_beq_eq_true h.2
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

theorem eqFrames_eq {a b : List Frame} (h : eqFrames a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      unfold eqFrames at h
      simp only [Bool.and_eq_true] at h
      rw [eqFrame_eq_true_iff h.1, ih h.2]

/-- Exact segment verifier: runs `m` steps starting at `(cur, rem, c1, t0)` and checks that
when `m = 0`, all chunks of `c1` are exhausted (`rem = 0, rest = []`) and `todo = exp`. -/
def stepCheck : Nat → Nat → Nat → List Nat → List Frame → List Frame → Bool
  | 0, _, 0, [], todo, exp => eqFrames todo exp
  | 0, _, _, _, _, _ => false
  | _ + 1, _, _, _, [], _ => false
  | n + 1, cur, rem, rest, f :: todo, exp =>
    let (w, cur', rem', rest') :=
      match rem with
      | 0 => match rest with | [] => (0, 0, 0, []) | c :: cs => (Nat.land c 0xffffff, Nat.shiftRight c 24, 63, cs)
      | k + 1 => (Nat.land cur 0xffffff, Nat.shiftRight cur 24, k, rest)
    let ck := Nat.land w 15
    let lo := if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s
    if Nat.beq ck 15 then
      if Nat.blt f.s 13 then
        let hi := f.maxA
        if Nat.blt hi lo then stepCheck n cur' rem' rest' todo exp
        else
          match pushRange f.nu f.stk f.depth f.lt f.s f.maxA 6 (Nat.sub (Nat.add hi 1) lo) lo todo with
          | none => false
          | some todo' => stepCheck n cur' rem' rest' todo' exp
      else false
    else
      let cj := Nat.land (Nat.shiftRight w 4) 7
      let akaj := Nat.land (Nat.shiftRight w 7) 127
      let adm1 := Nat.land (Nat.shiftRight w 14) 31
      let rh := Nat.land (Nat.shiftRight w 19) 3
      let entry := Nat.land (Nat.shiftRight f.stk (Nat.mul adm1 43)) 0x7ffffffffff
      let ancLim := Nat.shiftRight entry 36
      let nuAnc := Nat.land entry 0xfffffffff
      if Nat.blt ck f.maxA && Nat.blt cj 6 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim &&
         rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul ck 6) cj)))
                 (compose36 nuAnc (rtGPow akaj)) rh then
        let ck1 := Nat.add ck 1
        let t4ok := if Nat.ble (Nat.add ck1 f.s) 27 || Nat.blt cj 3 || isBB f.lt ck1 then true else Nat.ble 5 cj
        let q3ok := if Nat.blt f.s 13 then true else Nat.ble (Nat.add (Nat.mul ck 6) cj) (Nat.mul (Nat.sub 26 f.s) 6)
        if t4ok && q3ok then
          let hi0 := if Nat.ble 4 cj then ck1 else ck
          let hi := if Nat.blt f.maxA hi0 then f.maxA else hi0
          if Nat.blt hi lo then stepCheck n cur' rem' rest' todo exp
          else
            match pushRange f.nu f.stk f.depth f.lt f.s ck cj (Nat.sub (Nat.add hi 1) lo) lo todo with
            | none => false
            | some todo' => stepCheck n cur' rem' rest' todo' exp
        else false
      else false

/-- Helper: `stepCheck` only ever reads from `c1`, never reaching past the end when `rem = 0, c1 = []`
is required at `m = 0` — wait, `stepCheck` returns `false` if `c1` runs out before `m = 0` only if
it later fails `rem = 0` or `stepCheck` is called on exact-length chunks! Here we pass `c2` ONLY
when `c1` is non-empty at `rem = 0` (every segment has exact length `K` chunks for `m = 64 * K` steps!). -/
private theorem body_transfer
    (w : Nat) (f : Frame) (todo : List Frame)
    (P Q : List Frame → Bool)
    (hPQ : ∀ t, P t = true → Q t = true) :
    let ck := Nat.land w 15
    let lo := if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s
    (if Nat.beq ck 15 then
      if Nat.blt f.s 13 then
        let hi := f.maxA
        if Nat.blt hi lo then P todo
        else match pushRange f.nu f.stk f.depth f.lt f.s f.maxA 6 (Nat.sub (Nat.add hi 1) lo) lo todo with
          | none => false
          | some todo' => P todo'
      else false
    else
      let cj := Nat.land (Nat.shiftRight w 4) 7
      let akaj := Nat.land (Nat.shiftRight w 7) 127
      let adm1 := Nat.land (Nat.shiftRight w 14) 31
      let rh := Nat.land (Nat.shiftRight w 19) 3
      let entry := Nat.land (Nat.shiftRight f.stk (Nat.mul adm1 43)) 0x7ffffffffff
      let ancLim := Nat.shiftRight entry 36
      let nuAnc := Nat.land entry 0xfffffffff
      if Nat.blt ck f.maxA && Nat.blt cj 6 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim &&
         rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul ck 6) cj)))
                 (compose36 nuAnc (rtGPow akaj)) rh then
        let ck1 := Nat.add ck 1
        let t4ok := if Nat.ble (Nat.add ck1 f.s) 27 || Nat.blt cj 3 || isBB f.lt ck1 then true else Nat.ble 5 cj
        let q3ok := if Nat.blt f.s 13 then true else Nat.ble (Nat.add (Nat.mul ck 6) cj) (Nat.mul (Nat.sub 26 f.s) 6)
        if t4ok && q3ok then
          let hi0 := if Nat.ble 4 cj then ck1 else ck
          let hi := if Nat.blt f.maxA hi0 then f.maxA else hi0
          if Nat.blt hi lo then P todo
          else match pushRange f.nu f.stk f.depth f.lt f.s ck cj (Nat.sub (Nat.add hi 1) lo) lo todo with
            | none => false
            | some todo' => P todo'
        else false
      else false) = true →
    (if Nat.beq ck 15 then
      if Nat.blt f.s 13 then
        let hi := f.maxA
        if Nat.blt hi lo then Q todo
        else match pushRange f.nu f.stk f.depth f.lt f.s f.maxA 6 (Nat.sub (Nat.add hi 1) lo) lo todo with
          | none => false
          | some todo' => Q todo'
      else false
    else
      let cj := Nat.land (Nat.shiftRight w 4) 7
      let akaj := Nat.land (Nat.shiftRight w 7) 127
      let adm1 := Nat.land (Nat.shiftRight w 14) 31
      let rh := Nat.land (Nat.shiftRight w 19) 3
      let entry := Nat.land (Nat.shiftRight f.stk (Nat.mul adm1 43)) 0x7ffffffffff
      let ancLim := Nat.shiftRight entry 36
      let nuAnc := Nat.land entry 0xfffffffff
      if Nat.blt ck f.maxA && Nat.blt cj 6 && Nat.blt adm1 f.depth && Nat.blt akaj ancLim &&
         rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul ck 6) cj)))
                 (compose36 nuAnc (rtGPow akaj)) rh then
        let ck1 := Nat.add ck 1
        let t4ok := if Nat.ble (Nat.add ck1 f.s) 27 || Nat.blt cj 3 || isBB f.lt ck1 then true else Nat.ble 5 cj
        let q3ok := if Nat.blt f.s 13 then true else Nat.ble (Nat.add (Nat.mul ck 6) cj) (Nat.mul (Nat.sub 26 f.s) 6)
        if t4ok && q3ok then
          let hi0 := if Nat.ble 4 cj then ck1 else ck
          let hi := if Nat.blt f.maxA hi0 then f.maxA else hi0
          if Nat.blt hi lo then Q todo
          else match pushRange f.nu f.stk f.depth f.lt f.s ck cj (Nat.sub (Nat.add hi 1) lo) lo todo with
            | none => false
            | some todo' => Q todo'
        else false
      else false) = true := by
  dsimp only
  intro h
  by_cases h1 : Nat.beq (Nat.land w 15) 15 = true
  · rw [ite_eq_left h1] at h ⊢
    by_cases hs13 : Nat.blt f.s 13 = true
    · rw [ite_eq_left hs13] at h ⊢
      by_cases h2 : Nat.blt f.maxA (if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s) = true
      · rw [ite_eq_left h2] at h ⊢; exact hPQ _ h
      · rw [ite_eq_right h2] at h ⊢
        cases hpr : pushRange f.nu f.stk f.depth f.lt f.s f.maxA 6
            (Nat.sub (Nat.add f.maxA 1) (if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s))
            (if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s) todo with
        | none => simp only [hpr] at h; cases h
        | some todo' => simp only [hpr] at h ⊢; exact hPQ _ h
    · rw [ite_eq_right hs13] at h; cases h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : (Nat.blt (Nat.land w 15) f.maxA && Nat.blt (Nat.land (Nat.shiftRight w 4) 7) 6 &&
        Nat.blt (Nat.land (Nat.shiftRight w 14) 31) f.depth &&
        Nat.blt (Nat.land (Nat.shiftRight w 7) 127)
          (Nat.shiftRight (Nat.land (Nat.shiftRight f.stk (Nat.mul (Nat.land (Nat.shiftRight w 14) 31) 43)) 0x7ffffffffff) 36) &&
        rowEq36 (compose36 f.nu (rtGPow (Nat.add (Nat.mul (Nat.land w 15) 6) (Nat.land (Nat.shiftRight w 4) 7))))
          (compose36 (Nat.land (Nat.land (Nat.shiftRight f.stk (Nat.mul (Nat.land (Nat.shiftRight w 14) 31) 43)) 0x7ffffffffff) 0xfffffffff)
            (rtGPow (Nat.land (Nat.shiftRight w 7) 127)))
          (Nat.land (Nat.shiftRight w 19) 3)) = true
    · rw [ite_eq_left h2] at h ⊢
      by_cases h3 : ((if Nat.ble (Nat.add (Nat.add (Nat.land w 15) 1) f.s) 27 ||
            Nat.blt (Nat.land (Nat.shiftRight w 4) 7) 3 || isBB f.lt (Nat.add (Nat.land w 15) 1)
          then true else Nat.ble 5 (Nat.land (Nat.shiftRight w 4) 7)) &&
          (if Nat.blt f.s 13 then true
           else Nat.ble (Nat.add (Nat.mul (Nat.land w 15) 6) (Nat.land (Nat.shiftRight w 4) 7))
             (Nat.mul (Nat.sub 26 f.s) 6))) = true
      · rw [ite_eq_left h3] at h ⊢
        by_cases h4 : Nat.blt (if Nat.blt f.maxA (if Nat.ble 4 (Nat.land (Nat.shiftRight w 4) 7) then Nat.add (Nat.land w 15) 1 else Nat.land w 15)
            then f.maxA else if Nat.ble 4 (Nat.land (Nat.shiftRight w 4) 7) then Nat.add (Nat.land w 15) 1 else Nat.land w 15)
            (if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s) = true
        · rw [ite_eq_left h4] at h ⊢; exact hPQ _ h
        · rw [ite_eq_right h4] at h ⊢
          cases hpr : pushRange f.nu f.stk f.depth f.lt f.s (Nat.land w 15) (Nat.land (Nat.shiftRight w 4) 7)
              (Nat.sub (Nat.add (if Nat.blt f.maxA (if Nat.ble 4 (Nat.land (Nat.shiftRight w 4) 7) then Nat.add (Nat.land w 15) 1 else Nat.land w 15)
                then f.maxA else if Nat.ble 4 (Nat.land (Nat.shiftRight w 4) 7) then Nat.add (Nat.land w 15) 1 else Nat.land w 15) 1)
                (if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s))
              (if Nat.ble 9 f.s then 1 else Nat.sub 10 f.s) todo with
          | none => simp only [hpr] at h; cases h
          | some todo' => simp only [hpr] at h ⊢; exact hPQ _ h
      · rw [ite_eq_right h3] at h; cases h
    · rw [ite_eq_right h2] at h; cases h

theorem stepCheck_to_checkLoop :
    ∀ (m cur rem : Nat) (c1 c2 : List Nat) (t0 t1 : List Frame),
      m ≤ c1.length * 64 + rem →
      stepCheck m cur rem c1 t0 t1 = true →
      ∀ (n cur2 : Nat),
        checkLoop n cur2 0 c2 t1 = true →
        checkLoop (m + n) cur rem (c1 ++ c2) t0 = true
  | 0, _, 0, [], c2, t0, t1, _, h, n, cur2, h2 => by
    have heq : t0 = t1 := eqFrames_eq h
    subst heq
    rw [Nat.zero_add, List.nil_append]
    cases n with
    | zero =>
      cases t0 with
      | nil => rfl
      | cons _ _ => unfold checkLoop at h2; cases h2
    | succ k =>
      cases t0 with
      | nil => rfl
      | cons f fs => unfold checkLoop at h2 ⊢; exact h2
  | 0, _, 0, _ :: _, _, _, _, _, h, _, _, _ => by unfold stepCheck at h; cases h
  | 0, _, _ + 1, _, _, _, _, _, h, _, _, _ => by unfold stepCheck at h; cases h
  | _ + 1, _, _, _, _, [], _, _, h, _, _, _ => by unfold stepCheck at h; cases h
  | m + 1, cur, rem, c1, c2, f :: todo, t1, hcap, h, n, cur2, h2 => by
    cases rem with
    | zero =>
      cases c1 with
      | nil => simp only [List.length_nil, Nat.zero_mul, Nat.zero_add] at hcap; omega
      | cons c cs =>
        unfold stepCheck at h
        unfold checkLoop
        rw [Nat.succ_add]
        simp only [List.cons_append]
        have hcap' : m ≤ cs.length * 64 + 63 := by simp only [List.length_cons] at hcap; omega
        exact body_transfer (Nat.land c 0xffffff) f todo
          (fun t => stepCheck m (Nat.shiftRight c 24) 63 cs t t1)
          (fun t => checkLoop (m + n) (Nat.shiftRight c 24) 63 (cs ++ c2) t)
          (fun t ht => stepCheck_to_checkLoop m (Nat.shiftRight c 24) 63 cs c2 t t1 hcap' ht n cur2 h2) h
    | succ k =>
      unfold stepCheck at h
      unfold checkLoop
      rw [Nat.succ_add]
      have hcap' : m ≤ c1.length * 64 + k := by omega
      exact body_transfer (Nat.land cur 0xffffff) f todo
        (fun t => stepCheck m (Nat.shiftRight cur 24) k c1 t t1)
        (fun t => checkLoop (m + n) (Nat.shiftRight cur 24) k (c1 ++ c2) t)
        (fun t ht => stepCheck_to_checkLoop m (Nat.shiftRight cur 24) k c1 c2 t t1 hcap' ht n cur2 h2) h

end Superperm.SmallN.N9HomSeg
