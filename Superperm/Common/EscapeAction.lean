import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.FinRange

/-!
# R9-D01 Module 3b: EscapeAction

Lightweight all-`s` permutation-action formalization directly on
`Equiv.Perm (Fin (s + 1))` and `List Nat`:
- Jung generators `gEquiv s` (`s ≥ 6`) and `hEquiv s` (`s ≥ 3`) with exact bijectivity;
- Exact order `(gEquiv (3 * m)) ^ (2 * m) = 1` for ALL `m ≥ 2`;
- Exact pure-walk `SIG3` induction for `(0, 0^k)` (`s ≥ 4`, `1 ≤ k ≤ s - 3`);
- **`WALK_START` Helper (d)** (`a ≤ s - 2` leading full rows before a `0-cell`/`1-cell`)
  for ALL `s ≥ 4`;
- Pure-walk gauge identities `0-cell = g` and `1-cell = gh` for ALL `s ≥ 6`;
- **Helper (c)** lives in `Superperm.Common.EscapeHelperC`.
-/

namespace Superperm.Common

/-- Helper: split `List.range' a (m + k)` into two contiguous blocks. -/
private theorem range'_add_split (a m k : ℕ) :
    List.range' a (m + k) = List.range' a m ++ List.range' (a + m) k := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega, List.range'_succ, List.range'_succ,
        ih (a + 1), show a + 1 + m = a + (m + 1) by omega, List.cons_append]

private theorem map_sub_range' (c : ℕ) :
    ∀ (k a : ℕ), c ≤ a → (List.range' a k).map (· - c) = List.range' (a - c) k
  | 0, _, _ => rfl
  | k + 1, a, ha => by
    simp [List.range'_succ, map_sub_range' c k (a + 1) (by omega),
      show a + 1 - c = a - c + 1 by omega]

/-- Jung generator `g` on `Fin (s + 1)` (valid bijection for all `s ≥ 6`). -/
def gFun (s : ℕ) (hs : 6 ≤ s) (x : Fin (s + 1)) : Fin (s + 1) :=
  if h0 : x.val = 0 then ⟨0, by omega⟩
  else if h1 : x.val = 1 then ⟨s, by omega⟩
  else if h2 : x.val = 2 then ⟨s - 2, by omega⟩
  else if h3 : x.val = 3 then ⟨s - 1, by omega⟩
  else if h4 : x.val = 4 then ⟨2, by omega⟩
  else if h5 : x.val = 5 then ⟨1, by omega⟩
  else ⟨x.val - 3, by omega⟩

/-- Exact inverse `g⁻¹` on `Fin (s + 1)` for all `s ≥ 6`. -/
def gInvFun (s : ℕ) (hs : 6 ≤ s) (x : Fin (s + 1)) : Fin (s + 1) :=
  if h0 : x.val = 0 then ⟨0, by omega⟩
  else if h1 : x.val = s then ⟨1, by omega⟩
  else if h2 : x.val = s - 2 then ⟨2, by omega⟩
  else if h3 : x.val = s - 1 then ⟨3, by omega⟩
  else if h4 : x.val = 2 then ⟨4, by omega⟩
  else if h5 : x.val = 1 then ⟨5, by omega⟩
  else ⟨x.val + 3, by omega⟩

theorem gInvFun_gFun (s : ℕ) (hs : 6 ≤ s) (x : Fin (s + 1)) :
    gInvFun s hs (gFun s hs x) = x := by
  ext
  by_cases h0 : x.val = 0
  · simp [gFun, gInvFun, h0]
  by_cases h1 : x.val = 1
  · simp [gFun, gInvFun, h1, show s ≠ 0 by omega]
  by_cases h2 : x.val = 2
  · simp [gFun, gInvFun, h2, show s - 2 ≠ 0 by omega, show s - 2 ≠ s by omega]
  by_cases h3 : x.val = 3
  · simp [gFun, gInvFun, h3, show s - 1 ≠ 0 by omega, show s - 1 ≠ s by omega,
      show s - 1 ≠ s - 2 by omega]
  by_cases h4 : x.val = 4
  · simp [gFun, gInvFun, h4, show (2 : ℕ) ≠ s by omega, show (2 : ℕ) ≠ s - 2 by omega,
      show (2 : ℕ) ≠ s - 1 by omega]
  by_cases h5 : x.val = 5
  · simp [gFun, gInvFun, h5, show (1 : ℕ) ≠ s by omega, show (1 : ℕ) ≠ s - 2 by omega,
      show (1 : ℕ) ≠ s - 1 by omega]
  have hge6 : 6 ≤ x.val := by omega
  have hlt : x.val ≤ s := by omega
  have hg : (gFun s hs x).val = x.val - 3 := by simp [gFun, h0, h1, h2, h3, h4, h5]
  have hgi : (gInvFun s hs (gFun s hs x)).val = (gFun s hs x).val + 3 := by
    unfold gInvFun
    simp only [hg, show x.val - 3 ≠ 0 by omega, show x.val - 3 ≠ s by omega,
      show x.val - 3 ≠ s - 2 by omega, show x.val - 3 ≠ s - 1 by omega,
      show x.val - 3 ≠ 2 by omega, show x.val - 3 ≠ 1 by omega, dite_false]
  rw [hgi, hg]; omega

theorem gFun_gInvFun (s : ℕ) (hs : 6 ≤ s) (x : Fin (s + 1)) :
    gFun s hs (gInvFun s hs x) = x := by
  ext
  by_cases h0 : x.val = 0
  · simp [gFun, gInvFun, h0]
  by_cases h1 : x.val = s
  · simp [gFun, gInvFun, h1, show s ≠ 0 by omega]
  by_cases h2 : x.val = s - 2
  · simp [gFun, gInvFun, h2, show s - 2 ≠ 0 by omega, show s - 2 ≠ s by omega]
  by_cases h3 : x.val = s - 1
  · simp [gFun, gInvFun, h3, show s - 1 ≠ 0 by omega, show s - 1 ≠ s by omega,
      show s - 1 ≠ s - 2 by omega]
  by_cases h4 : x.val = 2
  · simp [gFun, gInvFun, h4, show (2 : ℕ) ≠ s by omega, show (2 : ℕ) ≠ s - 2 by omega,
      show (2 : ℕ) ≠ s - 1 by omega]
  by_cases h5 : x.val = 1
  · simp [gFun, gInvFun, h5, show (1 : ℕ) ≠ s by omega, show (1 : ℕ) ≠ s - 2 by omega,
      show (1 : ℕ) ≠ s - 1 by omega]
  have hge3 : 3 ≤ x.val := by omega
  have hle : x.val ≤ s - 3 := by omega
  have hgi : (gInvFun s hs x).val = x.val + 3 := by simp [gInvFun, h0, h1, h2, h3, h4, h5]
  have hg : (gFun s hs (gInvFun s hs x)).val = (gInvFun s hs x).val - 3 := by
    unfold gFun
    simp only [hgi, show x.val + 3 ≠ 0 by omega, show x.val + 3 ≠ 1 by omega,
      show x.val + 3 ≠ 2 by omega, show x.val + 3 ≠ 3 by omega,
      show x.val + 3 ≠ 4 by omega, show x.val + 3 ≠ 5 by omega, dite_false]
  rw [hg, hgi]; omega

/-- Jung generator `g` as an `Equiv.Perm (Fin (s + 1))` for ALL `s ≥ 6`. -/
def gEquiv (s : ℕ) (hs : 6 ≤ s) : Equiv.Perm (Fin (s + 1)) where
  toFun := gFun s hs
  invFun := gInvFun s hs
  left_inv := gInvFun_gFun s hs
  right_inv := gFun_gInvFun s hs

/-- Jung generator `h` on `Fin (s + 1)` (valid bijection for all `s ≥ 3`). -/
def hFun (s : ℕ) (hs : 3 ≤ s) (x : Fin (s + 1)) : Fin (s + 1) :=
  if h0 : x.val = 0 then ⟨0, by omega⟩
  else if h1 : x.val = 1 then ⟨1, by omega⟩
  else if h2 : x.val = 2 then ⟨s, by omega⟩
  else ⟨x.val - 1, by omega⟩

/-- Exact inverse `h⁻¹` on `Fin (s + 1)` for all `s ≥ 3`. -/
def hInvFun (s : ℕ) (hs : 3 ≤ s) (x : Fin (s + 1)) : Fin (s + 1) :=
  if h0 : x.val = 0 then ⟨0, by omega⟩
  else if h1 : x.val = 1 then ⟨1, by omega⟩
  else if h2 : x.val = s then ⟨2, by omega⟩
  else ⟨x.val + 1, by omega⟩

theorem hInvFun_hFun (s : ℕ) (hs : 3 ≤ s) (x : Fin (s + 1)) :
    hInvFun s hs (hFun s hs x) = x := by
  ext
  by_cases h0 : x.val = 0
  · simp [hFun, hInvFun, h0]
  by_cases h1 : x.val = 1
  · simp [hFun, hInvFun, h1]
  by_cases h2 : x.val = 2
  · simp [hFun, hInvFun, h2, show s ≠ 0 by omega, show s ≠ 1 by omega]
  have hh : (hFun s hs x).val = x.val - 1 := by simp [hFun, h0, h1, h2]
  have hhi : (hInvFun s hs (hFun s hs x)).val = (hFun s hs x).val + 1 := by
    unfold hInvFun
    simp only [hh, show x.val - 1 ≠ 0 by omega, show x.val - 1 ≠ 1 by omega,
      show x.val - 1 ≠ s by omega, dite_false]
  rw [hhi, hh]; omega

theorem hFun_hInvFun (s : ℕ) (hs : 3 ≤ s) (x : Fin (s + 1)) :
    hFun s hs (hInvFun s hs x) = x := by
  ext
  by_cases h0 : x.val = 0
  · simp [hFun, hInvFun, h0]
  by_cases h1 : x.val = 1
  · simp [hFun, hInvFun, h1]
  by_cases h2 : x.val = s
  · simp [hFun, hInvFun, h2, show s ≠ 0 by omega, show s ≠ 1 by omega]
  have hhi : (hInvFun s hs x).val = x.val + 1 := by simp [hInvFun, h0, h1, h2]
  have hh : (hFun s hs (hInvFun s hs x)).val = (hInvFun s hs x).val - 1 := by
    unfold hFun
    simp only [hhi, show x.val + 1 ≠ 0 by omega, show x.val + 1 ≠ 1 by omega,
      show x.val + 1 ≠ 2 by omega, dite_false]
  rw [hh, hhi]; omega

/-- Jung generator `h` as an `Equiv.Perm (Fin (s + 1))` for ALL `s ≥ 3`. -/
def hEquiv (s : ℕ) (hs : 3 ≤ s) : Equiv.Perm (Fin (s + 1)) where
  toFun := hFun s hs
  invFun := hInvFun s hs
  left_inv := hInvFun_hFun s hs
  right_inv := hFun_hInvFun s hs

/-- Exact `k`-step iteration of `g` on the interior `{6..s}` decrements by `3k`. -/
theorem gFun_pow_step_sub3 (s : ℕ) (hs : 6 ≤ s) :
    ∀ (k v : ℕ) (hv_lo : 3 * k + 3 ≤ v) (hv_hi : v ≤ s),
      ((gEquiv s hs)^[k]) ⟨v, by omega⟩ = ⟨v - 3 * k, by omega⟩
  | 0, v, _, hv_hi => by simp
  | k + 1, v, hv_lo, hv_hi => by
    rw [Function.iterate_succ_apply]
    have hstep : gEquiv s hs ⟨v, by omega⟩ = ⟨v - 3, by omega⟩ := by
      ext
      simp only [gEquiv, Equiv.coe_fn_mk, gFun, show v ≠ 0 by omega, show v ≠ 1 by omega,
        show v ≠ 2 by omega, show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega,
        dite_false]
    rw [hstep]
    have ih := gFun_pow_step_sub3 s hs k (v - 3) (by omega) (by omega)
    convert ih using 2; omega

/-- Exact order identity for `mod 0`: for ALL `m ≥ 2` (`s = 3m ≥ 6`), `(gEquiv (3m))^(2m) = 1`. -/
theorem gEquiv_pow_2m_mod0 (m : ℕ) (hm : 2 ≤ m) :
    let s := 3 * m
    let g := gEquiv s (by omega)
    g ^ (2 * m) = 1 := by
  intro s g
  have hpow : ∀ k (x : Fin (s + 1)), (g ^ k) x = g^[k] x := fun k x =>
    congrFun (Equiv.Perm.coe_pow g k) x
  have hchain0 : g^[m - 1] ⟨s, by omega⟩ = ⟨3, by omega⟩ := by
    simpa [show s - 3 * (m - 1) = 3 by omega] using
      gFun_pow_step_sub3 s (by omega) (m - 1) s (by omega) (by omega)
  have hchain1 : g^[m - 2] ⟨s - 1, by omega⟩ = ⟨5, by omega⟩ := by
    simpa [show s - 1 - 3 * (m - 2) = 5 by omega] using
      gFun_pow_step_sub3 s (by omega) (m - 2) (s - 1) (by omega) (by omega)
  have hchain2 : g^[m - 2] ⟨s - 2, by omega⟩ = ⟨4, by omega⟩ := by
    simpa [show s - 2 - 3 * (m - 2) = 4 by omega] using
      gFun_pow_step_sub3 s (by omega) (m - 2) (s - 2) (by omega) (by omega)
  have hg1 : g ⟨1, by omega⟩ = ⟨s, by omega⟩ := by ext; simp [g, gEquiv, gFun]
  have hg3 : g ⟨3, by omega⟩ = ⟨s - 1, by omega⟩ := by ext; simp [g, gEquiv, gFun]
  have hg5 : g ⟨5, by omega⟩ = ⟨1, by omega⟩ := by ext; simp [g, gEquiv, gFun]
  have hg2 : g ⟨2, by omega⟩ = ⟨s - 2, by omega⟩ := by ext; simp [g, gEquiv, gFun]
  have hg4 : g ⟨4, by omega⟩ = ⟨2, by omega⟩ := by ext; simp [g, gEquiv, gFun]
  have hg0 : g ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [g, gEquiv, gFun]
  have h1_per : g^[2 * m] ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    have heq : 2 * m = 1 + ((m - 2) + (1 + ((m - 1) + 1))) := by omega
    rw [heq]
    simp only [Function.iterate_add_apply, Function.iterate_one, hg1, hchain0, hg3, hchain1, hg5]
  have h2_per : g^[m] ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    have heq : m = 1 + ((m - 2) + 1) := by omega
    calc
      g^[m] ⟨2, by omega⟩ = g^[1 + ((m - 2) + 1)] ⟨2, by omega⟩ :=
          congrArg (fun k => g^[k] ⟨2, by omega⟩) heq
      _ = ⟨2, by omega⟩ := by
          simp only [Function.iterate_add_apply, Function.iterate_one, hg2, hchain2, hg4]
  have h2_2m : g^[2 * m] ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    have heq : 2 * m = m + m := by omega
    calc
      g^[2 * m] ⟨2, by omega⟩ = g^[m + m] ⟨2, by omega⟩ :=
          congrArg (fun k => g^[k] ⟨2, by omega⟩) heq
      _ = ⟨2, by omega⟩ := by rw [Function.iterate_add_apply, h2_per, h2_per]
  have hcomm : ∀ (p j : ℕ) (b : Fin (s + 1)), g^[p] b = b → g^[p] (g^[j] b) = g^[j] b := by
    intro p j b hb
    calc
      g^[p] (g^[j] b) = g^[p + j] b := (Function.iterate_add_apply g p j b).symm
      _ = g^[j + p] b := by rw [Nat.add_comm p j]
      _ = g^[j] (g^[p] b) := Function.iterate_add_apply g j p b
      _ = g^[j] b := by rw [hb]
  ext x
  rw [hpow]
  change (g^[2 * m] x).val = x.val
  by_cases hx0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx]
    have h0 : ∀ k, g^[k] ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hg0]
    rw [h0]
  · have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · have hreach : g^[(m - x.val / 3) + 1] ⟨1, by omega⟩ = x := by
        rw [Function.iterate_add_apply, Function.iterate_one, hg1]
        have := gFun_pow_step_sub3 s (by omega) (m - x.val / 3) s (by omega) (by omega)
        convert this using 2; omega
      rw [← hreach, hcomm (2 * m) _ _ h1_per]
    · by_cases h1 : x.val = 1
      · have hx : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hx, h1_per]
      · have hreach : g^[(m - 1 - x.val / 3) + 1] ⟨2, by omega⟩ = x := by
          rw [Function.iterate_add_apply, Function.iterate_one, hg2]
          have := gFun_pow_step_sub3 s (by omega) (m - 1 - x.val / 3) (s - 2) (by omega) (by omega)
          convert this using 2; omega
        rw [← hreach, hcomm (2 * m) _ _ h2_2m]
    · by_cases h2 : x.val = 2
      · have hx : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hx, h2_2m]
      · have hreach : g^[(m - 1 - x.val / 3) + (1 + ((m - 1) + 1))] ⟨1, by omega⟩ = x := by
          simp only [Function.iterate_add_apply, Function.iterate_one, hg1, hchain0, hg3]
          have := gFun_pow_step_sub3 s (by omega) (m - 1 - x.val / 3) (s - 1) (by omega) (by omega)
          convert this using 2; omega
        rw [← hreach, hcomm (2 * m) _ _ h1_per]

/-- Exact entry permutation after `(q₀, 0^{k-1})` in a pure `SIG3` walk on `List Nat`. -/
def stateAfterQ0_0k (s q0 k : ℕ) : List ℕ :=
  if k = 0 then List.range (s + 1)
  else if q0 = 0 then
    let ring := List.range' 1 (s - 2) ++ [0]
    let d := k - 1
    ring.drop d ++ ring.take d ++ [s - 1, s]
  else
    let ring := List.range' (s - q0 + 1) (q0 - 1) ++ List.range (s - q0 - 1) ++ [s - q0]
    let d := k - 1
    ring.drop d ++ ring.take d ++ [s - q0 - 1, s]

/-- Pure-walk `w = 2` cyclic shift by `t` steps (keeps marker `l[s]` fixed). -/
def rotW2 (s : ℕ) (l : List ℕ) (t : ℕ) : List ℕ :=
  let body := l.take s
  let marker := l.drop s
  body.drop t ++ body.take t ++ marker

/-- Pure-walk `w = 3` exit of kind `kind` after `q` skipped positions. -/
def w3ExitList (s : ℕ) (l : List ℕ) (q : ℕ) (kind : String) : List ℕ :=
  let lastP := rotW2 s l (s - q - 1)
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

private theorem w3Exit_SIG3_eq {s q a b c : ℕ} {l rest : List ℕ}
    (h : (rotW2 s l (s - q - 1)).drop s ++ (rotW2 s l (s - q - 1)).take s = a :: b :: c :: rest) :
    w3ExitList s l q "SIG3" = rest ++ [c, b, a] := by
  unfold w3ExitList; dsimp only; rw [h]; rfl

private theorem w3Exit_SWAP01_eq {s q a b c : ℕ} {l rest : List ℕ}
    (h : (rotW2 s l (s - q - 1)).drop s ++ (rotW2 s l (s - q - 1)).take s = a :: b :: c :: rest) :
    w3ExitList s l q "SWAP01" = rest ++ [b, a, c] := by
  unfold w3ExitList; dsimp only; rw [h]; rfl

private theorem w3Exit_ROT201_eq {s q a b c : ℕ} {l rest : List ℕ}
    (h : (rotW2 s l (s - q - 1)).drop s ++ (rotW2 s l (s - q - 1)).take s = a :: b :: c :: rest) :
    w3ExitList s l q "ROT201" = rest ++ [c, a, b] := by
  unfold w3ExitList; dsimp only; rw [h]; rfl

private theorem rotW2_split {s t : ℕ} {pref suf : List ℕ} {m : ℕ}
    (h1 : pref.length = t) (h2 : pref.length + suf.length = s) :
    rotW2 s (pref ++ suf ++ [m]) t = suf ++ pref ++ [m] := by
  have hlen : (pref ++ suf).length = s := by simp [List.length_append, h2]
  unfold rotW2; dsimp only
  rw [List.take_left' hlen, List.drop_left' hlen, List.drop_left' h1, List.take_left' h1]

/-- Pure-walk `SIG3` step on `stateAfterQ0_0k s 0 k` advances `k` to `k + 1` (`s ≥ 4`, `1 ≤ k ≤ s - 3`). -/
theorem sig3_step_q0_0_all_s (s k : ℕ) (hs : 4 ≤ s) (hk1 : 1 ≤ k) (hk2 : k ≤ s - 3) :
    w3ExitList s (stateAfterQ0_0k s 0 k) 0 "SIG3" = stateAfterQ0_0k s 0 (k + 1) := by
  have hk_ne : k ≠ 0 := by omega
  have hkp1_ne : k + 1 ≠ 0 := by omega
  set mid := List.range' (k + 1) (s - 2 - k) ++ [0] ++ List.range' 1 (k - 1)
  have hmid_len : mid.length = s - 2 := by simp [mid]; omega
  have hring_eq :
      (List.range' 1 (s - 2) ++ [0]).drop (k - 1) ++
      (List.range' 1 (s - 2) ++ [0]).take (k - 1) = k :: mid := by
    have hsplit : List.range' 1 (s - 2) =
        List.range' 1 (k - 1) ++ ([k] ++ List.range' (k + 1) (s - 2 - k)) := by
      have h1 : s - 2 = (k - 1) + (1 + (s - 2 - k)) := by omega
      calc
        List.range' 1 (s - 2) = List.range' 1 ((k - 1) + (1 + (s - 2 - k))) :=
            congrArg (List.range' 1) h1
        _ = List.range' 1 (k - 1) ++ List.range' (1 + (k - 1)) (1 + (s - 2 - k)) :=
              range'_add_split 1 (k - 1) (1 + (s - 2 - k))
        _ = List.range' 1 (k - 1) ++ ([k] ++ List.range' (k + 1) (s - 2 - k)) := by
              congr 1
              rw [show 1 + (k - 1) = k by omega,
                  show 1 + (s - 2 - k) = (s - 2 - k) + 1 by omega, List.range'_succ]
              simp
    have hlen1 : (List.range' 1 (k - 1)).length = k - 1 := by simp
    rw [hsplit]
    have heq : List.range' 1 (k - 1) ++ ([k] ++ List.range' (k + 1) (s - 2 - k)) ++ [0] =
        List.range' 1 (k - 1) ++ (k :: (List.range' (k + 1) (s - 2 - k) ++ [0])) := by
      simp [List.append_assoc]
    rw [heq, List.drop_left' hlen1, List.take_left' hlen1]
    simp [mid, List.append_assoc]
  have hring_next :
      (List.range' 1 (s - 2) ++ [0]).drop k ++
      (List.range' 1 (s - 2) ++ [0]).take k = mid ++ [k] := by
    have hsplit : List.range' 1 (s - 2) =
        List.range' 1 k ++ List.range' (k + 1) (s - 2 - k) := by
      have h1 : s - 2 = k + (s - 2 - k) := by omega
      calc
        List.range' 1 (s - 2) = List.range' 1 (k + (s - 2 - k)) :=
            congrArg (List.range' 1) h1
        _ = List.range' 1 k ++ List.range' (1 + k) (s - 2 - k) :=
              range'_add_split 1 k (s - 2 - k)
        _ = List.range' 1 k ++ List.range' (k + 1) (s - 2 - k) := by
              rw [show 1 + k = k + 1 by omega]
    have hsplit2 : List.range' 1 k = List.range' 1 (k - 1) ++ [k] := by
      have h1 : k = (k - 1) + 1 := by omega
      calc
        List.range' 1 k = List.range' 1 ((k - 1) + 1) := congrArg (List.range' 1) h1
        _ = List.range' 1 (k - 1) ++ List.range' (1 + (k - 1)) 1 :=
              range'_add_split 1 (k - 1) 1
        _ = List.range' 1 (k - 1) ++ [k] := by
              rw [show 1 + (k - 1) = k by omega]; simp
    have hlenk : (List.range' 1 k).length = k := by simp
    rw [hsplit, List.append_assoc, List.drop_left' hlenk, List.take_left' hlenk, hsplit2]
    simp [mid, List.append_assoc]
  have hst1 : stateAfterQ0_0k s 0 k = (k :: mid) ++ [s - 1] ++ [s] := by
    unfold stateAfterQ0_0k
    simp only [hk_ne, ite_false, ite_true, hring_eq]
    simp [List.append_assoc]
  have hst2 : stateAfterQ0_0k s 0 (k + 1) = mid ++ [k, s - 1, s] := by
    unfold stateAfterQ0_0k
    simp only [hkp1_ne, ite_false, ite_true, Nat.add_sub_cancel, hring_next]
    simp [List.append_assoc]
  rw [hst1, hst2]
  apply w3Exit_SIG3_eq (a := s) (b := s - 1) (c := k)
  rw [Nat.sub_zero, rotW2_split (by simp [hmid_len]; omega) (by simp [hmid_len]; omega)]
  have hlen_s : ([s - 1] ++ (k :: mid)).length = s := by simp [hmid_len]; omega
  rw [List.drop_left' hlen_s, List.take_left' hlen_s]
  rfl

/-- **`WALK_START` Helper (d) — Part 1 (ALL `s ≥ 4`)**: pin `s - 1` stays fixed at index `s - 1`. -/
theorem walk_start_helper_d_pin_fixed (s a : ℕ) (hs : 4 ≤ s) (ha : a ≤ s - 2) :
    (stateAfterQ0_0k s 0 a)[s - 1]? = some (s - 1) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [stateAfterQ0_0k, List.getElem?_range (by omega : s - 1 < s + 1)]
  · unfold stateAfterQ0_0k
    simp only [ha0, ite_false, ite_true]
    set ring := List.range' 1 (s - 2) ++ [0]
    have hring_len : ring.length = s - 1 := by simp [ring]; omega
    have hrot_len : (ring.drop (a - 1) ++ ring.take (a - 1)).length = s - 1 := by
      simp [List.length_drop, List.length_take, hring_len]; omega
    rw [List.getElem?_append_right (by omega : (ring.drop (a - 1) ++ ring.take (a - 1)).length ≤ s - 1)]
    simp [hrot_len]

/-- **`WALK_START` Helper (d) — Part 2 (ALL `s ≥ 4`)**: cyclic successor of pin `s - 1` is `a`,
so all `s - 1` rows `a = 0..s-2` belong to pairwise distinct 1-cycles. -/
theorem walk_start_helper_d_distinct_rows (s a : ℕ) (hs : 4 ≤ s) (ha : a ≤ s - 2) :
    (stateAfterQ0_0k s 0 a)[0]? = some a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [stateAfterQ0_0k]
  · unfold stateAfterQ0_0k
    simp only [ha0, ite_false, ite_true]
    have hsplit : List.range' 1 (s - 2) =
        List.range' 1 (a - 1) ++ ([a] ++ List.range' (a + 1) (s - 2 - a)) := by
      calc
        List.range' 1 (s - 2) = List.range' 1 ((a - 1) + (1 + (s - 2 - a))) :=
            congrArg (List.range' 1) (by omega)
        _ = List.range' 1 (a - 1) ++ List.range' (1 + (a - 1)) (1 + (s - 2 - a)) :=
              range'_add_split 1 (a - 1) (1 + (s - 2 - a))
        _ = List.range' 1 (a - 1) ++ ([a] ++ List.range' (a + 1) (s - 2 - a)) := by
              congr 1
              rw [show 1 + (a - 1) = a by omega,
                  show 1 + (s - 2 - a) = (s - 2 - a) + 1 by omega, List.range'_succ]
              simp
    have hlen1 : (List.range' 1 (a - 1)).length = a - 1 := by simp
    rw [hsplit]
    have heq : List.range' 1 (a - 1) ++ ([a] ++ List.range' (a + 1) (s - 2 - a)) ++ [0] =
        List.range' 1 (a - 1) ++ (a :: (List.range' (a + 1) (s - 2 - a) ++ [0])) := by
      simp [List.append_assoc]
    rw [heq, List.drop_left' hlen1]
    simp

/-- **`WALK_START` Helper (d) — Part 3 (ALL `s ≥ 4`)**: after `s - 1` full rows, `SIG3` returns
identically to `p₀ = [0, 1, ..., s]`, colliding immediately at `(row 0, t = 0)`. -/
theorem walk_start_helper_d_collision_at_sm1 (s : ℕ) (hs : 4 ≤ s) :
    w3ExitList s (stateAfterQ0_0k s 0 (s - 2)) 0 "SIG3" = List.range (s + 1) := by
  set r := List.range' 1 (s - 3)
  have hrlen : r.length = s - 3 := by simp [r]
  have hsplit : List.range' 1 (s - 2) = r ++ [s - 2] := by
    calc
      List.range' 1 (s - 2) = List.range' 1 ((s - 3) + 1) := congrArg (List.range' 1) (by omega)
      _ = r ++ List.range' (1 + (s - 3)) 1 := range'_add_split 1 (s - 3) 1
      _ = r ++ [s - 2] := by rw [show 1 + (s - 3) = s - 2 by omega]; simp
  have hst : stateAfterQ0_0k s 0 (s - 2) = ([s - 2, 0] ++ r) ++ [s - 1] ++ [s] := by
    unfold stateAfterQ0_0k
    simp only [show s - 2 ≠ 0 by omega, ite_false, ite_true, show s - 2 - 1 = s - 3 by omega,
      hsplit, List.append_assoc, List.drop_left' (by simp [hrlen] : r.length = s - 3),
      List.take_left' (by simp [hrlen] : r.length = s - 3)]
    simp
  have hp0 : List.range (s + 1) = (0 :: r) ++ [s - 2, s - 1, s] := by
    calc
      List.range (s + 1) = List.range' 0 (1 + ((s - 3) + 3)) := by
          rw [List.range_eq_range']; exact congrArg (List.range' 0) (by omega)
      _ = [0] ++ (r ++ List.range' (1 + (s - 3)) 3) := by
          rw [range'_add_split, range'_add_split]; simp [r]
      _ = (0 :: r) ++ [s - 2, s - 1, s] := by
          rw [show 1 + (s - 3) = s - 2 by omega]
          simp only [List.range'_succ]
          have hs1 : s - 2 + 1 = s - 1 := by omega
          have hs2 : s - 1 + 1 = s := by omega
          simp only [hs1, hs2, List.range'_zero]
          rfl
  rw [hst, hp0]
  apply w3Exit_SIG3_eq (a := s) (b := s - 1) (c := s - 2)
  rw [Nat.sub_zero, rotW2_split (by simp [hrlen]; omega) (by simp [hrlen]; omega)]
  have hlen_s : ([s - 1] ++ ([s - 2, 0] ++ r)).length = s := by simp [hrlen]; omega
  rw [List.drop_left' hlen_s, List.take_left' hlen_s]
  rfl

/-- Pure-walk Jung gauge word `t₀ = [3, 4, ..., s, 2, 1, 0]`. -/
def t0Word (s : ℕ) : List ℕ :=
  List.range' 3 (s - 2) ++ [2, 1, 0]

def relabelT0ToS (s : ℕ) (l : List ℕ) : List ℕ :=
  l.map (fun v =>
    if v ≤ s - 3 then v + 3
    else if v = s - 2 then 2
    else if v = s - 1 then 1
    else 0)

def mapGFun (s : ℕ) (hs : 6 ≤ s) (l : List ℕ) : List ℕ :=
  l.map (fun v => (gFun s hs ⟨v % (s + 1), Nat.mod_lt _ (by omega)⟩).val)

def mapHFun (s : ℕ) (hs : 3 ≤ s) (l : List ℕ) : List ℕ :=
  l.map (fun v => (hFun s hs ⟨v % (s + 1), Nat.mod_lt _ (by omega)⟩).val)

private theorem map_add_range' (c : ℕ) :
    ∀ (k a : ℕ), (List.range' a k).map (· + c) = List.range' (a + c) k
  | 0, _ => rfl
  | k + 1, a => by
    simp [List.range'_succ, map_add_range' c k (a + 1), show a + 1 + c = a + c + 1 by omega]

/-- For ALL `s ≥ 6`, the `0-cell` entry permutation (relabeled) equals `g(t₀)` identically. -/
theorem pure_walk_gauge_0cell_eq_g (s : ℕ) (hs : 6 ≤ s) :
    relabelT0ToS s (stateAfterQ0_0k s 2 (s - 2)) = mapGFun s hs (t0Word s) := by
  have hL : relabelT0ToS s (stateAfterQ0_0k s 2 (s - 2)) =
      [s - 1, 2, 1] ++ List.range' 3 (s - 4) ++ [s, 0] := by
    unfold stateAfterQ0_0k relabelT0ToS
    simp only [show s - 2 ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, ite_false,
      show s - 2 + 1 = s - 1 by omega, show s - 2 - 1 = s - 3 by omega,
      show (2 : ℕ) - 1 = 1 by omega]
    have hr : List.range (s - 3) = List.range (s - 4) ++ [s - 4] := by
      rw [show s - 3 = (s - 4) + 1 by omega, List.range_succ]
    have hsplit : List.range' (s - 1) 1 ++ (List.range (s - 4) ++ [s - 4]) ++ [s - 2] =
        ([s - 1] ++ List.range (s - 4)) ++ [s - 4, s - 2] := by simp [List.append_assoc]
    rw [hr, hsplit]
    have hlen : ([s - 1] ++ List.range (s - 4)).length = s - 3 := by simp; omega
    rw [List.drop_left' hlen, List.take_left' hlen]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hmap_r : (List.range (s - 4)).map (fun v =>
        if v ≤ s - 3 then v + 3 else if v = s - 2 then 2 else if v = s - 1 then 1 else 0) =
        List.range' 3 (s - 4) := by
      have hconv : List.range' 3 (s - 4) = (List.range (s - 4)).map (· + 3) := by
        rw [List.range_eq_range', map_add_range']
      rw [hconv]
      apply List.map_congr_left
      intro v hv
      have : v < s - 4 := List.mem_range.mp hv
      simp [show v ≤ s - 3 by omega]
    rw [hmap_r]
    simp only [show s - 4 ≤ s - 3 by omega, show ¬(s - 2 ≤ s - 3) by omega,
      show ¬(s - 1 ≤ s - 3) by omega, show ¬(s ≤ s - 3) by omega,
      show s - 3 ≤ s - 3 by omega, show s - 1 ≠ s - 2 by omega,
      show s ≠ s - 2 by omega, show s ≠ s - 1 by omega, ite_true, ite_false,
      show s - 4 + 3 = s - 1 by omega, show s - 3 + 3 = s by omega]
    simp
  have hR : mapGFun s hs (t0Word s) =
      [s - 1, 2, 1] ++ List.range' 3 (s - 4) ++ [s, 0] := by
    unfold t0Word mapGFun
    have ht : List.range' 3 (s - 2) = [3, 4, 5] ++ List.range' 6 (s - 5) := by
      calc
        List.range' 3 (s - 2) = List.range' 3 (3 + (s - 5)) := congrArg (List.range' 3) (by omega)
        _ = [3, 4, 5] ++ List.range' 6 (s - 5) := by
            rw [range'_add_split]; simp [List.range'_succ]
    rw [ht]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hmap_6 : (List.range' 6 (s - 5)).map
        (fun v => (gFun s hs ⟨v % (s + 1), Nat.mod_lt _ (by omega)⟩).val) =
        List.range' 3 (s - 5) := by
      rw [← map_sub_range' 3 (s - 5) 6 (by omega)]
      apply List.map_congr_left
      intro v hv
      simp only [List.mem_range'] at hv
      have hvm : v % (s + 1) = v := Nat.mod_eq_of_lt (by omega)
      unfold gFun
      simp only [hvm, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
        show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega, dite_false]
    have hr3 : List.range' 3 (s - 5) ++ [s - 2] = List.range' 3 (s - 4) := by
      calc
        List.range' 3 (s - 5) ++ [s - 2]
            = List.range' 3 (s - 5) ++ List.range' (3 + (s - 5)) 1 := by
                rw [show 3 + (s - 5) = s - 2 by omega]; simp
        _ = List.range' 3 ((s - 5) + 1) := (range'_add_split 3 (s - 5) 1).symm
        _ = List.range' 3 (s - 4) := congrArg (List.range' 3) (by omega)
    have hg_vals :
        (gFun s hs ⟨3 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s - 1 ∧
        (gFun s hs ⟨4 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 2 ∧
        (gFun s hs ⟨5 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 1 ∧
        (gFun s hs ⟨2 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s - 2 ∧
        (gFun s hs ⟨1 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s ∧
        (gFun s hs ⟨0 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 0 := by
      refine ⟨by simp [gFun, Nat.mod_eq_of_lt (by omega : 3 < s + 1)],
              by simp [gFun, Nat.mod_eq_of_lt (by omega : 4 < s + 1)],
              by simp [gFun, Nat.mod_eq_of_lt (by omega : 5 < s + 1)],
              by simp [gFun, Nat.mod_eq_of_lt (by omega : 2 < s + 1)],
              by simp [gFun, Nat.mod_eq_of_lt (by omega : 1 < s + 1)],
              by simp [gFun]⟩
    rw [hmap_6, hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2.1,
        hg_vals.2.2.2.2.1, hg_vals.2.2.2.2.2]
    rw [show [s - 1, 2, 1] ++ (List.range' 3 (s - 5) ++ [s - 2, s, 0]) =
        [s - 1, 2, 1] ++ ((List.range' 3 (s - 5) ++ [s - 2]) ++ [s, 0]) by simp [List.append_assoc],
        hr3]
  rw [hL, hR]

/-- For ALL `s ≥ 6`, the `1-cell` entry permutation (relabeled) equals `gh(t₀)` identically. -/
theorem pure_walk_gauge_1cell_eq_gh (s : ℕ) (hs : 6 ≤ s) :
    relabelT0ToS s (stateAfterQ0_0k s 2 (s - 3)) =
      mapGFun s hs (mapHFun s (by omega) (t0Word s)) := by
  have hL : relabelT0ToS s (stateAfterQ0_0k s 2 (s - 3)) =
      [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 5) ++ [s, 0] := by
    unfold stateAfterQ0_0k relabelT0ToS
    simp only [show s - 3 ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, ite_false,
      show s - 2 + 1 = s - 1 by omega, show s - 2 - 1 = s - 3 by omega,
      show (2 : ℕ) - 1 = 1 by omega, show s - 3 - 1 = s - 4 by omega]
    have hr : List.range (s - 3) = List.range (s - 5) ++ [s - 5, s - 4] := by
      rw [show s - 3 = (s - 5) + 2 by omega, List.range_eq_range', range'_add_split]
      simp [List.range'_succ, List.range_eq_range', show (s - 5) + 1 = s - 4 by omega]
    have hsplit : List.range' (s - 1) 1 ++ (List.range (s - 5) ++ [s - 5, s - 4]) ++ [s - 2] =
        ([s - 1] ++ List.range (s - 5)) ++ [s - 5, s - 4, s - 2] := by simp [List.append_assoc]
    rw [hr, hsplit]
    have hlen : ([s - 1] ++ List.range (s - 5)).length = s - 4 := by simp; omega
    rw [List.drop_left' hlen, List.take_left' hlen]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hmap_r : (List.range (s - 5)).map (fun v =>
        if v ≤ s - 3 then v + 3 else if v = s - 2 then 2 else if v = s - 1 then 1 else 0) =
        List.range' 3 (s - 5) := by
      have hconv : List.range' 3 (s - 5) = (List.range (s - 5)).map (· + 3) := by
        rw [List.range_eq_range', map_add_range']
      rw [hconv]
      apply List.map_congr_left
      intro v hv
      have : v < s - 5 := List.mem_range.mp hv
      simp [show v ≤ s - 3 by omega]
    rw [hmap_r]
    simp only [show s - 5 ≤ s - 3 by omega, show s - 4 ≤ s - 3 by omega,
      show ¬(s - 2 ≤ s - 3) by omega, show ¬(s - 1 ≤ s - 3) by omega,
      show ¬(s ≤ s - 3) by omega, show s - 3 ≤ s - 3 by omega,
      show s - 1 ≠ s - 2 by omega, show s ≠ s - 2 by omega, show s ≠ s - 1 by omega,
      ite_true, ite_false, show s - 5 + 3 = s - 2 by omega,
      show s - 4 + 3 = s - 1 by omega, show s - 3 + 3 = s by omega]
    simp
  have hR : mapGFun s hs (mapHFun s (by omega) (t0Word s)) =
      [s - 2, s - 1, 2, 1] ++ List.range' 3 (s - 5) ++ [s, 0] := by
    unfold t0Word mapHFun mapGFun
    have ht : List.range' 3 (s - 2) = [3, 4, 5, 6] ++ List.range' 7 (s - 6) := by
      rw [show s - 2 = 4 + (s - 6) by omega, range'_add_split]
      simp [List.range'_succ]
    rw [ht]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hmap_h : (List.range' 7 (s - 6)).map
        (fun v => (hFun s (by omega) ⟨v % (s + 1), Nat.mod_lt _ (by omega)⟩).val) =
        List.range' 6 (s - 6) := by
      rw [← map_sub_range' 1 (s - 6) 7 (by omega)]
      apply List.map_congr_left
      intro v hv
      simp only [List.mem_range'] at hv
      have hvm : v % (s + 1) = v := Nat.mod_eq_of_lt (by omega)
      unfold hFun
      simp only [hvm, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega, dite_false]
    have hh3 : (hFun s (by omega) ⟨3 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 2 := by
      simp [hFun, Nat.mod_eq_of_lt (by omega : 3 < s + 1)]
    have hh4 : (hFun s (by omega) ⟨4 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 3 := by
      simp [hFun, Nat.mod_eq_of_lt (by omega : 4 < s + 1)]
    have hh5 : (hFun s (by omega) ⟨5 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 4 := by
      simp [hFun, Nat.mod_eq_of_lt (by omega : 5 < s + 1)]
    have hh6 : (hFun s (by omega) ⟨6 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 5 := by
      simp [hFun, Nat.mod_eq_of_lt (by omega : 6 < s + 1)]
    have hh2 : (hFun s (by omega) ⟨2 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s := by
      simp [hFun, Nat.mod_eq_of_lt (by omega : 2 < s + 1)]
    have hh1 : (hFun s (by omega) ⟨1 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 1 := by
      simp [hFun, Nat.mod_eq_of_lt (by omega : 1 < s + 1)]
    have hh0 : (hFun s (by omega) ⟨0 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 0 := by
      simp [hFun]
    rw [hmap_h, hh3, hh4, hh5, hh6, hh2, hh1, hh0]
    have hmap_g : (List.range' 6 (s - 6)).map
        (fun v => (gFun s hs ⟨v % (s + 1), Nat.mod_lt _ (by omega)⟩).val) =
        List.range' 3 (s - 6) := by
      rw [← map_sub_range' 3 (s - 6) 6 (by omega)]
      apply List.map_congr_left
      intro v hv
      simp only [List.mem_range'] at hv
      have hvm : v % (s + 1) = v := Nat.mod_eq_of_lt (by omega)
      unfold gFun
      simp only [hvm, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
        show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega, dite_false]
    have hg2 : (gFun s hs ⟨2 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s - 2 := by
      simp [gFun, Nat.mod_eq_of_lt (by omega : 2 < s + 1)]
    have hg3 : (gFun s hs ⟨3 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s - 1 := by
      simp [gFun, Nat.mod_eq_of_lt (by omega : 3 < s + 1)]
    have hg4 : (gFun s hs ⟨4 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 2 := by
      simp [gFun, Nat.mod_eq_of_lt (by omega : 4 < s + 1)]
    have hg5 : (gFun s hs ⟨5 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 1 := by
      simp [gFun, Nat.mod_eq_of_lt (by omega : 5 < s + 1)]
    have hgs : (gFun s hs ⟨s % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s - 3 := by
      unfold gFun
      simp only [Nat.mod_eq_of_lt (by omega : s < s + 1), show s ≠ 0 by omega,
        show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega,
        show s ≠ 4 by omega, show s ≠ 5 by omega, dite_false]
    have hg1 : (gFun s hs ⟨1 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = s := by
      simp [gFun, Nat.mod_eq_of_lt (by omega : 1 < s + 1)]
    have hg0 : (gFun s hs ⟨0 % (s + 1), Nat.mod_lt _ (by omega)⟩).val = 0 := by
      simp [gFun]
    rw [hmap_g, hg2, hg3, hg4, hg5, hgs, hg1, hg0]
    have hr3 : List.range' 3 (s - 6) ++ [s - 3] = List.range' 3 (s - 5) := by
      rw [show s - 5 = (s - 6) + 1 by omega, range'_add_split]
      simp [show 3 + (s - 6) = s - 3 by omega]
    simp only [List.append_assoc, ← hr3]
    rfl
  rw [hL, hR]


end Superperm.Common
