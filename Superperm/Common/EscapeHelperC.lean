import Mathlib.Data.List.FinRange

/-!
# R9-D01 Module 3c: EscapeHelperC

Zero-heavy-import standalone proof of **Helper (c)** for ALL `s ≥ 6`:
both `(2, SWAP01, 0^2)` and `(2, ROT201, 0^2)` collide with `(row 0, t = 0)`
(`s :: List.range s`) after cyclic shifts `t = s - 2` and `t = s - 3`.
-/

namespace Superperm.Common

private theorem hc_range'_add_split (a m k : ℕ) :
    List.range' a (m + k) = List.range' a m ++ List.range' (a + m) k := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega, List.range'_succ, List.range'_succ,
        ih (a + 1), show a + 1 + m = a + (m + 1) by omega, List.cons_append]

private def hcRotW2 (s : ℕ) (l : List ℕ) (t : ℕ) : List ℕ :=
  let body := l.take s
  let marker := l.drop s
  body.drop t ++ body.take t ++ marker

private def hcW3Exit (s : ℕ) (l : List ℕ) (q : ℕ) (kind : String) : List ℕ :=
  let lastP := hcRotW2 s l (s - q - 1)
  let r := lastP.drop s ++ lastP.take s
  let rest := r.drop 3
  match r.take 3 with
  | [a, b, c] =>
    if kind == "SIG3" then rest ++ [c, b, a]
    else if kind == "SWAP12" then rest ++ [a, c, b]
    else if kind == "SWAP01" then rest ++ [b, a, c]
    else if kind == "ROT201" then rest ++ [c, a, b]
    else if kind == "ID" then rest ++ [a, b, c]
    else rest ++ [b, c, a]
  | _ => r

private theorem hc_w3Exit_SIG3_eq {s q a b c : ℕ} {l rest : List ℕ}
    (h : (hcRotW2 s l (s - q - 1)).drop s ++ (hcRotW2 s l (s - q - 1)).take s = a :: b :: c :: rest) :
    hcW3Exit s l q "SIG3" = rest ++ [c, b, a] := by
  unfold hcW3Exit; dsimp only; rw [h]; rfl

private theorem hc_w3Exit_SWAP01_eq {s q a b c : ℕ} {l rest : List ℕ}
    (h : (hcRotW2 s l (s - q - 1)).drop s ++ (hcRotW2 s l (s - q - 1)).take s = a :: b :: c :: rest) :
    hcW3Exit s l q "SWAP01" = rest ++ [b, a, c] := by
  unfold hcW3Exit; dsimp only; rw [h]; rfl

private theorem hc_w3Exit_ROT201_eq {s q a b c : ℕ} {l rest : List ℕ}
    (h : (hcRotW2 s l (s - q - 1)).drop s ++ (hcRotW2 s l (s - q - 1)).take s = a :: b :: c :: rest) :
    hcW3Exit s l q "ROT201" = rest ++ [c, a, b] := by
  unfold hcW3Exit; dsimp only; rw [h]; rfl

private theorem hc_rotW2_split {s t : ℕ} {pref suf : List ℕ} {m : ℕ}
    (h1 : pref.length = t) (h2 : pref.length + suf.length = s) :
    hcRotW2 s (pref ++ suf ++ [m]) t = suf ++ pref ++ [m] := by
  have hlen : (pref ++ suf).length = s := by simp [List.length_append, h2]
  unfold hcRotW2; dsimp only
  rw [List.take_left' hlen, List.drop_left' hlen, List.drop_left' h1, List.take_left' h1]

/-- **Helper (c) — ALL `s ≥ 6`**: `(2, SWAP01, 0^2)` collides with `(row 0, t = 0)` at `t = s - 2`
(cyclic shift of `[s, 0, 1, ..., s - 1]` by `1`), and `(2, ROT201, 0^2)` collides at `t = s - 3`
(cyclic shift by `2`). -/
theorem helper_c_q2_exit_00_all_s (s : ℕ) (hs : 6 ≤ s) :
    let p0 := List.range (s + 1)
    let p1_sw := hcW3Exit s p0 2 "SWAP01"
    let p2_sw := hcW3Exit s p1_sw 0 "SIG3"
    let p1_rt := hcW3Exit s p0 2 "ROT201"
    let p2_rt := hcW3Exit s p1_rt 0 "SIG3"
    let r_sw := hcRotW2 s p2_sw (s - 2)
    let r_rt := hcRotW2 s p2_rt (s - 3)
    r_sw.drop 1 ++ r_sw.take 1 = s :: List.range s ∧
    r_rt.drop 2 ++ r_rt.take 2 = s :: List.range s ∧
    p0.drop s ++ p0.take s = s :: List.range s := by
  set r := List.range (s - 3)
  set m := List.range' 2 (s - 5)
  have hrlen : r.length = s - 3 := by simp [r]
  have hmlen : m.length = s - 5 := by simp [m]
  have hp0 : List.range (s + 1) = r ++ [s - 3, s - 2, s - 1] ++ [s] := by
    dsimp [r]
    calc
      List.range (s + 1) = List.range' 0 ((s - 3) + 4) := by
          rw [List.range_eq_range']; exact congrArg (List.range' 0) (by omega)
      _ = List.range' 0 (s - 3) ++ List.range' (0 + (s - 3)) 4 := hc_range'_add_split 0 (s - 3) 4
      _ = List.range (s - 3) ++ [s - 3, s - 2, s - 1] ++ [s] := by
          rw [← List.range_eq_range', Nat.zero_add, List.append_assoc]
          congr 1
          simp only [List.range'_succ, List.range'_zero]
          have h1 : s - 3 + 1 = s - 2 := by omega
          have h2 : s - 2 + 1 = s - 1 := by omega
          have h3 : s - 1 + 1 = s := by omega
          rw [h1, h2, h3]
          rfl
  have hr_two : r = [0, 1] ++ m := by
    dsimp [r, m]; rw [List.range_eq_range', show s - 3 = 2 + (s - 5) by omega, hc_range'_add_split]
    simp only [List.range'_succ, List.range'_zero, Nat.zero_add, List.nil_append, List.cons_append]
  have hp0_eq_sm : [0, 1] ++ m ++ [s - 3, s - 2, s - 1] = List.range s := by
    rw [← hr_two]
    dsimp [r]
    calc
      List.range (s - 3) ++ [s - 3, s - 2, s - 1]
          = List.range' 0 (s - 3) ++ List.range' (0 + (s - 3)) 3 := by
              rw [List.range_eq_range', Nat.zero_add]
              congr 1
              simp only [List.range'_succ, List.range'_zero]
              have h1 : s - 3 + 1 = s - 2 := by omega
              have h2 : s - 2 + 1 = s - 1 := by omega
              rw [h1, h2]
      _ = List.range' 0 ((s - 3) + 3) := (hc_range'_add_split 0 (s - 3) 3).symm
      _ = List.range s := by rw [← List.range_eq_range', show s - 3 + 3 = s by omega]
  have hlen_r3 : r.length + ([s - 3, s - 2, s - 1] : List ℕ).length = s := by
    rw [hrlen]; dsimp [List.length]; omega
  have hp1_sw : hcW3Exit s (List.range (s + 1)) 2 "SWAP01" =
      ([s - 1, 0, 1] ++ m ++ [s - 3]) ++ [s] ++ [s - 2] := by
    rw [hp0]
    rw [show ([s - 1, 0, 1] ++ m ++ [s - 3]) ++ [s] ++ [s - 2] =
        ([s - 1, 0, 1] ++ m) ++ [s - 3, s, s - 2] by
          simp only [List.append_assoc, List.cons_append, List.nil_append]]
    apply hc_w3Exit_SWAP01_eq (a := s) (b := s - 3) (c := s - 2)
    rw [show s - 2 - 1 = s - 3 by omega,
        hc_rotW2_split (pref := r) (suf := [s - 3, s - 2, s - 1]) (m := s) hrlen hlen_r3]
    rw [List.drop_left' (by simp only [List.length_cons, List.length_nil, List.length_append, hrlen]; omega),
        List.take_left' (by simp only [List.length_cons, List.length_nil, List.length_append, hrlen]; omega),
        hr_two]
    simp only [List.cons_append, List.nil_append]
  have hp1_rt : hcW3Exit s (List.range (s + 1)) 2 "ROT201" =
      ([s - 1, 0, 1] ++ m ++ [s - 2]) ++ [s] ++ [s - 3] := by
    rw [hp0]
    rw [show ([s - 1, 0, 1] ++ m ++ [s - 2]) ++ [s] ++ [s - 3] =
        ([s - 1, 0, 1] ++ m) ++ [s - 2, s, s - 3] by
          simp only [List.append_assoc, List.cons_append, List.nil_append]]
    apply hc_w3Exit_ROT201_eq (a := s) (b := s - 3) (c := s - 2)
    rw [show s - 2 - 1 = s - 3 by omega,
        hc_rotW2_split (pref := r) (suf := [s - 3, s - 2, s - 1]) (m := s) hrlen hlen_r3]
    rw [List.drop_left' (by simp only [List.length_cons, List.length_nil, List.length_append, hrlen]; omega),
        List.take_left' (by simp only [List.length_cons, List.length_nil, List.length_append, hrlen]; omega),
        hr_two]
    simp only [List.cons_append, List.nil_append]
  have hp2_sw : hcW3Exit s (([s - 1, 0, 1] ++ m ++ [s - 3]) ++ [s] ++ [s - 2]) 0 "SIG3" =
      ([0, 1] ++ m ++ [s - 3]) ++ [s - 1, s] ++ [s - 2] := by
    rw [show ([0, 1] ++ m ++ [s - 3]) ++ [s - 1, s] ++ [s - 2] =
        ([0, 1] ++ m ++ [s - 3]) ++ [s - 1, s, s - 2] by
          simp only [List.append_assoc, List.cons_append, List.nil_append]]
    apply hc_w3Exit_SIG3_eq (a := s - 2) (b := s) (c := s - 1)
    rw [Nat.sub_zero,
        hc_rotW2_split (pref := [s - 1, 0, 1] ++ m ++ [s - 3]) (suf := [s]) (m := s - 2)
          (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)]
    have hls : ([s] ++ ([s - 1, 0, 1] ++ m ++ [s - 3])).length = s := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega
    rw [List.drop_left' hls, List.take_left' hls]
    simp only [List.cons_append, List.nil_append]
  have hp2_rt : hcW3Exit s (([s - 1, 0, 1] ++ m ++ [s - 2]) ++ [s] ++ [s - 3]) 0 "SIG3" =
      ([0, 1] ++ m) ++ [s - 2, s - 1, s] ++ [s - 3] := by
    rw [show ([0, 1] ++ m) ++ [s - 2, s - 1, s] ++ [s - 3] =
        ([0, 1] ++ m ++ [s - 2]) ++ [s - 1, s, s - 3] by
          simp only [List.append_assoc, List.cons_append, List.nil_append]]
    apply hc_w3Exit_SIG3_eq (a := s - 3) (b := s) (c := s - 1) (rest := [0, 1] ++ m ++ [s - 2])
    rw [Nat.sub_zero,
        hc_rotW2_split (pref := [s - 1, 0, 1] ++ m ++ [s - 2]) (suf := [s]) (m := s - 3)
          (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)]
    have hls : ([s] ++ ([s - 1, 0, 1] ++ m ++ [s - 2])).length = s := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega
    rw [List.drop_left' hls, List.take_left' hls]
    simp only [List.cons_append, List.nil_append]
  have hsw_full :
      hcRotW2 s (hcW3Exit s (hcW3Exit s (List.range (s + 1)) 2 "SWAP01") 0 "SIG3") (s - 2) =
      [s - 1, s] ++ ([0, 1] ++ m ++ [s - 3]) ++ [s - 2] := by
    rw [hp1_sw, hp2_sw]
    exact hc_rotW2_split (pref := [0, 1] ++ m ++ [s - 3]) (suf := [s - 1, s]) (m := s - 2)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)
  have hrt_full :
      hcRotW2 s (hcW3Exit s (hcW3Exit s (List.range (s + 1)) 2 "ROT201") 0 "SIG3") (s - 3) =
      [s - 2, s - 1, s] ++ ([0, 1] ++ m) ++ [s - 3] := by
    rw [hp1_rt, hp2_rt]
    exact hc_rotW2_split (pref := [0, 1] ++ m) (suf := [s - 2, s - 1, s]) (m := s - 3)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hmlen]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsw_full]
    rw [show [s - 1, s] ++ ([0, 1] ++ m ++ [s - 3]) ++ [s - 2] =
          [s - 1] ++ (s :: ([0, 1] ++ m ++ [s - 3, s - 2])) by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
    rw [List.drop_left' (by rfl : ([s - 1] : List ℕ).length = 1),
        List.take_left' (by rfl : ([s - 1] : List ℕ).length = 1)]
    rw [List.cons_append, show ([0, 1] ++ m ++ [s - 3, s - 2]) ++ [s - 1] =
          [0, 1] ++ m ++ [s - 3, s - 2, s - 1] by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
    rw [hp0_eq_sm]
  · rw [hrt_full]
    rw [show [s - 2, s - 1, s] ++ ([0, 1] ++ m) ++ [s - 3] =
          [s - 2, s - 1] ++ (s :: ([0, 1] ++ m ++ [s - 3])) by
            simp only [List.cons_append, List.nil_append]]
    rw [List.drop_left' (by rfl : ([s - 2, s - 1] : List ℕ).length = 2),
        List.take_left' (by rfl : ([s - 2, s - 1] : List ℕ).length = 2)]
    rw [List.cons_append, show ([0, 1] ++ m ++ [s - 3]) ++ [s - 2, s - 1] =
          [0, 1] ++ m ++ [s - 3, s - 2, s - 1] by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
    rw [hp0_eq_sm]
  · rw [show List.range (s + 1) = List.range s ++ [s] by rw [List.range_succ]]
    rw [List.drop_left' (List.length_range (n := s)), List.take_left' (List.length_range (n := s))]
    simp only [List.cons_append, List.nil_append]

end Superperm.Common
