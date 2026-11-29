import OMAStatements.S_oeis_a307182
import Mathlib

open OMA.S_oeis_a307182

theorem OMA.a307182_even (m : ℕ) :
    a (2 * m) = (m : ℤ) * ((m : ℤ) - 1) ^ 2 * ((m : ℤ) - 2) := by
  have hs : ((-1 : ℤ)) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  unfold a
  apply Int.ediv_eq_of_eq_mul_right (by norm_num)
  rw [hs]
  push_cast
  ring

theorem OMA.a307182_odd (m : ℕ) :
    a (2 * m + 1) = (m : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 2 := by
  have hs : ((-1 : ℤ)) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  unfold a
  apply Int.ediv_eq_of_eq_mul_right (by norm_num)
  rw [hs]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a307182.main := by
  intro n hn
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨fun _ => ?_, fun h => ?_, ?_⟩
    · rw [OMA.a307182_even]
      symm
      apply Int.ediv_eq_of_eq_mul_right (by norm_num)
      push_cast
      ring
    · exact absurd h (by simp)
    · rw [OMA.a307182_even]
      unfold Z
      have e1 : (((2 * m : ℕ) : ℤ) - 2) / 2 = (m : ℤ) - 1 := by omega
      have e2 : (((2 * m : ℕ) : ℤ) - 2 - 1) / 2 = (m : ℤ) - 2 := by omega
      have e3 : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
      have e4 : (((2 * m : ℕ) : ℤ) - 1) / 2 = (m : ℤ) - 1 := by omega
      rw [e1, e2, e3, e4]
      ring
  · refine ⟨fun h => ?_, fun _ => ?_, ?_⟩
    · exact absurd h (by simp)
    · rw [OMA.a307182_odd]
      symm
      apply Int.ediv_eq_of_eq_mul_right (by norm_num)
      push_cast
      ring
    · rw [OMA.a307182_odd]
      unfold Z
      have e1 : (((2 * m + 1 : ℕ) : ℤ) - 2) / 2 = (m : ℤ) - 1 := by omega
      have e2 : (((2 * m + 1 : ℕ) : ℤ) - 2 - 1) / 2 = (m : ℤ) - 1 := by omega
      have e3 : ((2 * m + 1 : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
      have e4 : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by omega
      rw [e1, e2, e3, e4]
      ring
