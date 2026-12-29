import Superperm.SmallN.N9CertD

/-! Pure-kernel proof of `∀ v < 48418, getD v ≤ 17` across all 190 chunks of `N9CertD`. -/

namespace Superperm.SmallN.N9CertDBounds

open Superperm.SmallN.N9CertD

def checkChunkLe17 : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => Nat.ble (Nat.land x 31) 17 && checkChunkLe17 n (Nat.shiftRight x 5)

theorem checkChunkLe17_sound : ∀ (n x i : Nat),
    checkChunkLe17 n x = true → i < n →
    Nat.land (Nat.shiftRight x (Nat.mul i 5)) 31 ≤ 17
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, i, h, hi => by
    unfold checkChunkLe17 at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      change Nat.land x 31 ≤ 17
      exact Nat.le_of_ble_eq_true h.1
    | succ j =>
      have hj : j < n := Nat.lt_of_succ_lt_succ hi
      have hih := checkChunkLe17_sound n (Nat.shiftRight x 5) j h.2 hj
      have hsh : Nat.shiftRight (Nat.shiftRight x 5) (Nat.mul j 5) =
          Nat.shiftRight x (Nat.mul (j + 1) 5) := by
        change (x >>> 5) >>> (j * 5) = x >>> ((j + 1) * 5)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have : 5 + j * 5 = (j + 1) * 5 := by omega
        rw [this]
      rw [hsh] at hih
      exact hih



/-- Soundness helper: returns the chunk check for any `c < 190`. -/
private def getDChunk_check (c : Nat) : Bool := checkChunkLe17 256 (getDChunk c)
theorem getDChunk_ok_all : ∀ c : Fin 190, checkChunkLe17 256 (getDChunk c.val) = true := by
  decide +kernel

/-- **Unconditional pure-kernel bound**: every state `u < 48,418` satisfies `getD u ≤ 17`. -/
theorem getD_le_17 : ∀ u < 48418, getD u ≤ 17 := by
  intro u hu
  have hc : Nat.shiftRight u 8 < 190 := by
    change u >>> 8 < 190
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hr : Nat.land u 255 < 256 := by
    change u &&& 255 < 256
    have : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt u (by decide)
  have hok : checkChunkLe17 256 (getDChunk (Nat.shiftRight u 8)) = true :=
    getDChunk_ok_all ⟨Nat.shiftRight u 8, hc⟩
  exact checkChunkLe17_sound 256 (getDChunk (Nat.shiftRight u 8)) (Nat.land u 255) hok hr

end Superperm.SmallN.N9CertDBounds

#print axioms Superperm.SmallN.N9CertDBounds.getD_le_17
