import OMAStatements.S_oeis_a230267
import Mathlib

open OMA.S_oeis_a230267 PowerSeries

theorem OMA.a230267_d2 (m : ℕ) : d2 m =
    if m % 6 = 3 then -3 else if m % 6 = 4 then 5 else if m % 6 = 5 then -3 else 1 := by
  unfold d2
  rcases (by omega : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5) with h | h | h | h | h | h
  · have h3 : m % 3 = 0 := by omega
    have h2 : m % 2 = 0 := by omega
    rw [h, h3, h2]
    norm_num <;> omega
  · have h3 : m % 3 = 1 := by omega
    have h2 : m % 2 = 1 := by omega
    rw [h, h3, h2]
    norm_num <;> omega
  · have h3 : m % 3 = 2 := by omega
    have h2 : m % 2 = 0 := by omega
    rw [h, h3, h2]
    norm_num <;> omega
  · have h3 : m % 3 = 0 := by omega
    have h2 : m % 2 = 1 := by omega
    rw [h, h3, h2]
    norm_num <;> omega
  · have h3 : m % 3 = 1 := by omega
    have h2 : m % 2 = 0 := by omega
    rw [h, h3, h2]
    norm_num <;> omega
  · have h3 : m % 3 = 2 := by omega
    have h2 : m % 2 = 1 := by omega
    rw [h, h3, h2]
    norm_num <;> omega

theorem OMA.a230267_pair (m : ℕ) : d2 (m + 3) + d2 (m + 4) = d2 m + d2 (m + 1) := by
  rw [OMA.a230267_d2, OMA.a230267_d2, OMA.a230267_d2, OMA.a230267_d2]
  rcases (by omega : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5) with h | h | h | h | h | h
  · have h1 : (m + 1) % 6 = 1 := by omega
    have h3 : (m + 3) % 6 = 3 := by omega
    have h4 : (m + 4) % 6 = 4 := by omega
    rw [h, h1, h3, h4]
    norm_num
  · have h1 : (m + 1) % 6 = 2 := by omega
    have h3 : (m + 3) % 6 = 4 := by omega
    have h4 : (m + 4) % 6 = 5 := by omega
    rw [h, h1, h3, h4]
    norm_num
  · have h1 : (m + 1) % 6 = 3 := by omega
    have h3 : (m + 3) % 6 = 5 := by omega
    have h4 : (m + 4) % 6 = 0 := by omega
    rw [h, h1, h3, h4]
    norm_num
  · have h1 : (m + 1) % 6 = 4 := by omega
    have h3 : (m + 3) % 6 = 0 := by omega
    have h4 : (m + 4) % 6 = 1 := by omega
    rw [h, h1, h3, h4]
    norm_num
  · have h1 : (m + 1) % 6 = 5 := by omega
    have h3 : (m + 3) % 6 = 1 := by omega
    have h4 : (m + 4) % 6 = 2 := by omega
    rw [h, h1, h3, h4]
    norm_num
  · have h1 : (m + 1) % 6 = 0 := by omega
    have h3 : (m + 3) % 6 = 2 := by omega
    have h4 : (m + 4) % 6 = 3 := by omega
    rw [h, h1, h3, h4]
    norm_num

theorem OMA.a230267_rec (n : ℕ) :
    a (n + 7) = a (n + 6) + a (n + 5) - a (n + 3) - a (n + 2) + a (n + 1) := by
  have e7 : a (n + 7) = a (n + 6) + d (n + 7) := rfl
  have e5 : a (n + 5) = a (n + 4) + d (n + 5) := rfl
  have e4 : a (n + 4) = a (n + 3) + d (n + 4) := rfl
  have e2 : a (n + 2) = a (n + 1) + d (n + 2) := rfl
  have d7 : d (n + 7) = d (n + 6) + d2 (n + 7) := rfl
  have d6 : d (n + 6) = d (n + 5) + d2 (n + 6) := rfl
  have d4 : d (n + 4) = d (n + 3) + d2 (n + 4) := rfl
  have d3 : d (n + 3) = d (n + 2) + d2 (n + 3) := rfl
  have hp := OMA.a230267_pair (n + 3)
  rw [show n + 3 + 3 = n + 6 from rfl, show n + 3 + 4 = n + 7 from rfl, show n + 3 + 1 = n + 4 from rfl] at hp
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a230267.main := by
  have e1 : PowerSeries.mk (fun n => a n) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
      PowerSeries.mk (fun n => a n) - PowerSeries.mk (fun n => a n) * X ^ 1
        - PowerSeries.mk (fun n => a n) * X ^ 2 + PowerSeries.mk (fun n => a n) * X ^ 4
        + PowerSeries.mk (fun n => a n) * X ^ 5 - PowerSeries.mk (fun n => a n) * X ^ 6 := by ring
  have e2 : (X * (X ^ 3 - 2 * X ^ 2 + 2 * X + 1) : ℤ⟦X⟧) =
      1 * X ^ 1 + C (2 : ℤ) * (1 * X ^ 2) - C (2 : ℤ) * (1 * X ^ 3) + 1 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
  have v0 : a 0 = 0 := rfl
  have v1 : a 1 = 1 := rfl
  have v2 : a 2 = 3 := by decide
  have v3 : a 3 = 2 := by decide
  have v4 : a 4 = 6 := by decide
  have v5 : a 5 = 7 := by decide
  have v6 : a 6 = 9 := by decide
  match n with
  | 0 => simp [v0]
  | 1 => simp [v0, v1]
  | 2 => simp [v0, v1, v2]
  | 3 => simp [v0, v1, v2, v3]
  | 4 => simp [v0, v1, v2, v3, v4]
  | 5 => simp [v0, v1, v2, v3, v4, v5]
  | 6 => simp [v0, v1, v2, v3, v4, v5, v6]
  | (m + 7) =>
    have h := OMA.a230267_rec m
    have c1 : (1 : ℕ) ≤ m + 7 := by omega
    have s1 : m + 7 - 1 = m + 6 := by omega
    have c2 : (2 : ℕ) ≤ m + 7 := by omega
    have s2 : m + 7 - 2 = m + 5 := by omega
    have c4 : (4 : ℕ) ≤ m + 7 := by omega
    have s4 : m + 7 - 4 = m + 3 := by omega
    have c5 : (5 : ℕ) ≤ m + 7 := by omega
    have s5 : m + 7 - 5 = m + 2 := by omega
    have c6 : (6 : ℕ) ≤ m + 7 := by omega
    have s6 : m + 7 - 6 = m + 1 := by omega
    have c3 : (3 : ℕ) ≤ m + 7 := by omega
    have t1 : ¬ (m + 6 = 0) := by omega
    have t2 : ¬ (m + 5 = 0) := by omega
    have t3 : ¬ (m + 7 - 3 = 0) := by omega
    have t4 : ¬ (m + 3 = 0) := by omega
    simp only [c1, c2, c3, c4, c5, c6, s1, s2, s4, s5, s6, t1, t2, t3, t4, if_true, if_false]
    linarith
