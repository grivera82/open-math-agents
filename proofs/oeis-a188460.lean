import OMAStatements.S_oeis_a188460
import Mathlib

open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a188460_ode (S G : ℚ⟦X⟧)
    (r_S_0 : -1 + S ^ 2 + 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 = 0)
    (r_G_0 : -1 + 2 * G + S + 2 * X - X * S + X ^ 3 = 0)
    (hM : (64 * S ^ 3 : ℚ⟦X⟧) ≠ 0) :
    -3 * X * ((d⁄dX ℚ) G) - 6 * X * G + X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 5 * X ^ 2 * ((d⁄dX ℚ) G) - 2 * X ^ 2 * G - 2 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2 * X ^ 3 * ((d⁄dX ℚ) G) - 3 * X ^ 3 * G - X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 3 * X ^ 4 * ((d⁄dX ℚ) G) - 3 * X ^ 4 * G - 5 * X ^ 5 - 2 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - X ^ 5 * ((d⁄dX ℚ) G) - 3 * X ^ 6 + X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d3 : (d⁄dX ℚ) (3 : ℚ⟦X⟧) = 0 := by
    rw [show (3 : ℚ⟦X⟧) = C (3 : ℚ) from (map_ofNat C 3).symm]; exact derivative_C
  have d4 : (d⁄dX ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C
  have d6 : (d⁄dX ℚ) (6 : ℚ⟦X⟧) = 0 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm]; exact derivative_C
  have d12 : (d⁄dX ℚ) (12 : ℚ⟦X⟧) = 0 := by
    rw [show (12 : ℚ⟦X⟧) = C (12 : ℚ) from (map_ofNat C 12).symm]; exact derivative_C
  have r_S_1 : 2 + 2 * S * ((d⁄dX ℚ) S) + 2 * X + 6 * X ^ 2 - 4 * X ^ 3 = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6, d12] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : 2 + 2 * ((d⁄dX ℚ) G) + ((d⁄dX ℚ) S) - S - X * ((d⁄dX ℚ) S) + 3 * X ^ 2 = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6, d12] at h'
    push_cast at h'
    linear_combination h'
  have r_S_2 : 2 + 2 * ((d⁄dX ℚ) S) ^ 2 + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 12 * X - 12 * X ^ 2 = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6, d12] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 2 * ((d⁄dX ℚ) S) + 6 * X - X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6, d12] at h'
    push_cast at h'
    linear_combination h'
  have key : (64 * S ^ 3) * (-3 * X * ((d⁄dX ℚ) G) - 6 * X * G + X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 5 * X ^ 2 * ((d⁄dX ℚ) G) - 2 * X ^ 2 * G - 2 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2 * X ^ 3 * ((d⁄dX ℚ) G) - 3 * X ^ 3 * G - X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 3 * X ^ 4 * ((d⁄dX ℚ) G) - 3 * X ^ 4 * G - 5 * X ^ 5 - 2 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - X ^ 5 * ((d⁄dX ℚ) G) - 3 * X ^ 6 + X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
    linear_combination (32 * X ^ 2 * S ^ 3 - 64 * X ^ 3 * S ^ 3 - 32 * X ^ 4 * S ^ 3 - 64 * X ^ 5 * S ^ 3 + 32 * X ^ 6 * S ^ 3) * r_G_2 + (-16 * X ^ 2 * S ^ 2 + 48 * X ^ 3 * S ^ 2 - 16 * X ^ 4 * S ^ 2 + 16 * X ^ 5 * S ^ 2 - 48 * X ^ 6 * S ^ 2 + 16 * X ^ 7 * S ^ 2) * r_S_2 + (-96 * X * S ^ 3 + 160 * X ^ 2 * S ^ 3 + 64 * X ^ 3 * S ^ 3 + 96 * X ^ 4 * S ^ 3 - 32 * X ^ 5 * S ^ 3) * r_G_1 + (48 * X * S ^ 2 - 16 * X ^ 2 + 16 * X ^ 2 * S * ((d⁄dX ℚ) S) - 96 * X ^ 2 * S ^ 2 + 32 * X ^ 3 - 48 * X ^ 3 * S * ((d⁄dX ℚ) S) - 16 * X ^ 3 * S ^ 2 - 16 * X ^ 4 + 16 * X ^ 4 * S * ((d⁄dX ℚ) S) - 48 * X ^ 4 * S ^ 2 + 176 * X ^ 5 - 16 * X ^ 5 * S * ((d⁄dX ℚ) S) - 176 * X ^ 6 + 48 * X ^ 6 * S * ((d⁄dX ℚ) S) + 16 * X ^ 6 * S ^ 2 + 48 * X ^ 7 - 16 * X ^ 7 * S * ((d⁄dX ℚ) S) - 160 * X ^ 8 + 144 * X ^ 9 - 32 * X ^ 10) * r_S_1 + (-192 * X * S ^ 3 - 64 * X ^ 2 * S ^ 3 - 96 * X ^ 3 * S ^ 3 - 96 * X ^ 4 * S ^ 3) * r_G_0 + (96 * X * S ^ 2 - 32 * X ^ 2 + 32 * X ^ 2 * S ^ 2 - 32 * X ^ 3 + 96 * X ^ 3 * S ^ 2 - 160 * X ^ 4 + 96 * X ^ 4 * S ^ 2 + 160 * X ^ 5 - 128 * X ^ 5 * S ^ 2 - 96 * X ^ 6 + 544 * X ^ 7 - 512 * X ^ 8 + 128 * X ^ 9) * r_S_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a188460_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a188460_crec (G : ℚ⟦X⟧)
    (ode : -3 * X * ((d⁄dX ℚ) G) - 6 * X * G + X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 5 * X ^ 2 * ((d⁄dX ℚ) G) - 2 * X ^ 2 * G - 2 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2 * X ^ 3 * ((d⁄dX ℚ) G) - 3 * X ^ 3 * G - X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 3 * X ^ 4 * ((d⁄dX ℚ) G) - 3 * X ^ 4 * G - 5 * X ^ 5 - 2 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - X ^ 5 * ((d⁄dX ℚ) G) - 3 * X ^ 6 + X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0) (k : ℕ) :
    ((k : ℚ) ^ 2 + 14*(k : ℚ) + 45) * coeff (k + 9) G + (-2*(k : ℚ) ^ 2 - 25*(k : ℚ) - 78) * coeff (k + 8) G + (-(k : ℚ) ^ 2 - 11*(k : ℚ) - 30) * coeff (k + 7) G + (-2*(k : ℚ) ^ 2 - 19*(k : ℚ) - 45) * coeff (k + 6) G + ((k : ℚ) ^ 2 + 8*(k : ℚ) + 12) * coeff (k + 5) G = 0 := by
  have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have k5 : (5 : ℚ⟦X⟧) = C (5 : ℚ) := (map_ofNat C 5).symm
  have k6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
  have k7 : (7 : ℚ⟦X⟧) = C (7 : ℚ) := (map_ofNat C 7).symm
  have e : (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0 - (4 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) - (2 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 1) + (7 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) - (6 : ℚ⟦X⟧) * (G * X ^ 1) - (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 2 + (3 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) - (2 : ℚ⟦X⟧) * (G * X ^ 2) - (2 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 3) + (5 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 3) - (3 : ℚ⟦X⟧) * (G * X ^ 3) + (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 4 - (2 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 4) - (3 : ℚ⟦X⟧) * (G * X ^ 4) - (3 : ℚ⟦X⟧) * (1 * X ^ 6) - (5 : ℚ⟦X⟧) * (1 * X ^ 5) = 0 := by
    have h := ode
    try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    linear_combination h
  rw [k2, k3, k4, k5, k6, k7] at e
  have hc := congrArg (coeff (k + 9)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a188460_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 9 := by omega
  have s1 : k + 9 - 1 = k + 8 := by omega
  have c2 : (2 : ℕ) ≤ k + 9 := by omega
  have s2 : k + 9 - 2 = k + 7 := by omega
  have c3 : (3 : ℕ) ≤ k + 9 := by omega
  have s3 : k + 9 - 3 = k + 6 := by omega
  have c4 : (4 : ℕ) ≤ k + 9 := by omega
  have s4 : k + 9 - 4 = k + 5 := by omega
  have c5 : (5 : ℕ) ≤ k + 9 := by omega
  have s5 : k + 9 - 5 = k + 4 := by omega
  have c6 : (6 : ℕ) ≤ k + 9 := by omega
  have s6 : k + 9 - 6 = k + 3 := by omega
  have t0 : ¬ (k + 9 = 0) := by omega
  have t1 : ¬ (k + 8 = 0) := by omega
  have t2 : ¬ (k + 7 = 0) := by omega
  have t3 : ¬ (k + 6 = 0) := by omega
  have t4 : ¬ (k + 5 = 0) := by omega
  have t5 : ¬ (k + 4 = 0) := by omega
  have t6 : ¬ (k + 3 = 0) := by omega
  have t7 : ¬ (k + 2 = 0) := by omega
  have t8 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, c3, s3, c4, s4, c5, s5, c6, s6, t0, t1, t2, t3, t4, t5, t6, t7, t8, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a188460_virt : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 →
    coeff 0 S = 1 →
    G * (2) = 1 - 2 * X - X ^ 3 + (-1 + X) * S →
    ∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) ^ 2 + 6 * (n : ℚ) + 5) * coeff (n + 5) G + (-2 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 10) * coeff (n + 4) G + (-(n : ℚ) ^ 2 - 3 * (n : ℚ) - 2) * coeff (n + 3) G + (-2 * (n : ℚ) ^ 2 - 3 * (n : ℚ) - 1) * coeff (n + 2) G + ((n : ℚ) ^ 2 - 4) * coeff (n + 1) G = 0 := by
  intro S G h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have r_S_0 : -1 + S ^ 2 + 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 = 0 := by linear_combination h1
  have r_G_0 : -1 + 2 * G + S + 2 * X - X * S + X ^ 3 = 0 := by linear_combination h3
  have hcS : constantCoeff S = 1 := by
    simpa using h2
  have hF0 : (S : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hC : (64 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_ofNat, map_one, map_zero] at h2
    norm_num at h2
  have hM : (64 * S ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have e : (64 * S ^ 3 : ℚ⟦X⟧) = (64 : ℚ⟦X⟧) * ((S) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero hC (pow_ne_zero _ hF0)
  have ode := OMA.a188460_ode S G r_S_0 r_G_0 hM
  have hc := OMA.a188460_crec G ode k
  have zp1 : k + 4 + 1 = k + 5 := by omega
  have zp2 : k + 4 + 2 = k + 6 := by omega
  have zp3 : k + 4 + 3 = k + 7 := by omega
  have zp4 : k + 4 + 4 = k + 8 := by omega
  have zp5 : k + 4 + 5 = k + 9 := by omega
  rw [zp1, zp2, zp3, zp4, zp5]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc

open OMA.S_oeis_a188460 in
theorem OMA.a188460_sq : S ^ 2 = (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : S ^ 2 = R := by
    unfold S
    rw [← subst_pow hs, pow_two, ← binomialSeries_add]
    have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
    ring
  rw [h]; rfl

open OMA.S_oeis_a188460 in
theorem OMA.a188460_c0 : coeff 0 S = 1 := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  unfold S
  rw [coeff_subst' hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : coeff 0 ((R - 1) ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow]
      have : constantCoeff (R - 1) = 0 := by simp [R]
      rw [this, zero_pow hd]
    rw [h0, smul_zero]

open OMA.S_oeis_a188460 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188460.main := by
  intro n hn
  have hD : (2 : ℚ⟦X⟧)⁻¹ * (2) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := by
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one]
      norm_num
    rw [h2]; norm_num
  have hG : ((1 - 2 * X - X ^ 3 + (-1 + X) * S)
      * (2 : ℚ⟦X⟧)⁻¹) * (2) =
      1 - 2 * X - X ^ 3 + (-1 + X) * S := by
    linear_combination (1 - 2 * X - X ^ 3 + (-1 + X) * S) * hD
  have h := OMA.a188460_virt S _ OMA.a188460_sq OMA.a188460_c0 hG n hn
  have e1 : n - 1 + 5 = n + 4 := by omega
  have e2 : n - 2 + 5 = n + 3 := by omega
  have e3 : n - 3 + 5 = n + 2 := by omega
  have e4 : n - 4 + 5 = n + 1 := by omega
  unfold a
  rw [e1, e2, e3, e4]
  exact h
