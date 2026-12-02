import OMAStatements.S_oeis_a072251
import Mathlib

open OMA.S_oeis_a072251

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  have h : (3 : ℤ) ∣ (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) - 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_succ, pow_mul, show ((2 : ZMod 3)) ^ 2 = 1 by decide, one_pow,
      show (6 : ZMod 3) = 0 by decide, show (23 : ZMod 3) = 2 by decide]
    simp only [zero_mul, sub_zero, one_mul]
    decide
  unfold a
  rw [Int.mul_ediv_cancel' h]
  ring
