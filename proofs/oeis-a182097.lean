import OMAStatements.S_oeis_a182097
import Mathlib

open OMA.S_oeis_a182097 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a182097.main := by
  have e : PowerSeries.mk d * (1 - (X : PowerSeries ℤ) ^ 2 - X ^ 3) =
      PowerSeries.mk d - PowerSeries.mk d * X ^ 2 - PowerSeries.mk d * X ^ 3 := by ring
  rw [e]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 =>
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
    show d (m + 1) + d m - d (m + 1) - d m = 0
    ring
