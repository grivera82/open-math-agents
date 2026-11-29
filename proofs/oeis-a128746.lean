import OMAStatements.S_oeis_a128746
import Mathlib

open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a128746_ode (S G : ℚ⟦X⟧)
    (r_S_0 : -1 + S ^ 2 + 6 * X - 5 * X ^ 2 = 0)
    (r_G_0 : -2 + 2 * G + 2 * S + 11 * X - 5 * X * S - 11 * X ^ 2 = 0)
    (hM : (64 * S ^ 3 : ℚ⟦X⟧) ≠ 0) :
    2 * X * ((d⁄dX ℚ) G) + 11 * X * G - X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 9 * X ^ 2 * ((d⁄dX ℚ) G) + 6 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 5 * X ^ 3 * ((d⁄dX ℚ) G) - 5 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d5 : (d⁄dX ℚ) (5 : ℚ⟦X⟧) = 0 := by
    rw [show (5 : ℚ⟦X⟧) = C (5 : ℚ) from (map_ofNat C 5).symm]; exact derivative_C
  have d6 : (d⁄dX ℚ) (6 : ℚ⟦X⟧) = 0 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm]; exact derivative_C
  have d10 : (d⁄dX ℚ) (10 : ℚ⟦X⟧) = 0 := by
    rw [show (10 : ℚ⟦X⟧) = C (10 : ℚ) from (map_ofNat C 10).symm]; exact derivative_C
  have d11 : (d⁄dX ℚ) (11 : ℚ⟦X⟧) = 0 := by
    rw [show (11 : ℚ⟦X⟧) = C (11 : ℚ) from (map_ofNat C 11).symm]; exact derivative_C
  have d22 : (d⁄dX ℚ) (22 : ℚ⟦X⟧) = 0 := by
    rw [show (22 : ℚ⟦X⟧) = C (22 : ℚ) from (map_ofNat C 22).symm]; exact derivative_C
  have r_S_1 : 6 + 2 * S * ((d⁄dX ℚ) S) - 10 * X = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d5, d6, d10, d11, d22] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : 11 + 2 * ((d⁄dX ℚ) G) + 2 * ((d⁄dX ℚ) S) - 5 * S - 22 * X - 5 * X * ((d⁄dX ℚ) S) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d5, d6, d10, d11, d22] at h'
    push_cast at h'
    linear_combination h'
  have r_S_2 : -10 + 2 * ((d⁄dX ℚ) S) ^ 2 + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d5, d6, d10, d11, d22] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : -22 + 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 10 * ((d⁄dX ℚ) S) - 5 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d5, d6, d10, d11, d22] at h'
    push_cast at h'
    linear_combination h'
  have key : (64 * S ^ 3) * (2 * X * ((d⁄dX ℚ) G) + 11 * X * G - X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 9 * X ^ 2 * ((d⁄dX ℚ) G) + 6 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 5 * X ^ 3 * ((d⁄dX ℚ) G) - 5 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
    linear_combination (-32 * X ^ 2 * S ^ 3 + 192 * X ^ 3 * S ^ 3 - 160 * X ^ 4 * S ^ 3) * r_G_2 + (32 * X ^ 2 * S ^ 2 - 272 * X ^ 3 * S ^ 2 + 640 * X ^ 4 * S ^ 2 - 400 * X ^ 5 * S ^ 2) * r_S_2 + (64 * X * S ^ 3 - 288 * X ^ 2 * S ^ 3 + 160 * X ^ 3 * S ^ 3) * r_G_1 + (-64 * X * S ^ 2 + 96 * X ^ 2 - 32 * X ^ 2 * S * ((d⁄dX ℚ) S) + 288 * X ^ 2 * S ^ 2 - 976 * X ^ 3 + 272 * X ^ 3 * S * ((d⁄dX ℚ) S) + 80 * X ^ 3 * S ^ 2 + 3280 * X ^ 4 - 640 * X ^ 4 * S * ((d⁄dX ℚ) S) - 400 * X ^ 4 * S ^ 2 - 4400 * X ^ 5 + 400 * X ^ 5 * S * ((d⁄dX ℚ) S) + 2000 * X ^ 6) * r_S_1 + (352 * X * S ^ 3) * r_G_0 + (-384 * X * S ^ 2 + 576 * X ^ 2 + 320 * X ^ 2 * S ^ 2 - 3360 * X ^ 3 + 800 * X ^ 3 * S ^ 2 + 6400 * X ^ 4 - 4000 * X ^ 5) * r_S_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a128746_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a128746_crec (G : ℚ⟦X⟧)
    (ode : 2 * X * ((d⁄dX ℚ) G) + 11 * X * G - X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 9 * X ^ 2 * ((d⁄dX ℚ) G) + 6 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 5 * X ^ 3 * ((d⁄dX ℚ) G) - 5 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0) (k : ℕ) :
    (-(k : ℚ) ^ 2 - 7*(k : ℚ) - 10) * coeff (k + 5) G + (6*(k : ℚ) ^ 2 + 33*(k : ℚ) + 47) * coeff (k + 4) G + (-5*(k : ℚ) ^ 2 - 20*(k : ℚ) - 15) * coeff (k + 3) G = 0 := by
  have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have k5 : (5 : ℚ⟦X⟧) = C (5 : ℚ) := (map_ofNat C 5).symm
  have k6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
  have k10 : (10 : ℚ⟦X⟧) = C (10 : ℚ) := (map_ofNat C 10).symm
  have k11 : (11 : ℚ⟦X⟧) = C (11 : ℚ) := (map_ofNat C 11).symm
  have k15 : (15 : ℚ⟦X⟧) = C (15 : ℚ) := (map_ofNat C 15).symm
  have e : -((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0) + (3 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) + (6 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 1) - (15 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) + (11 : ℚ⟦X⟧) * (G * X ^ 1) - (5 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 2) + (10 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) = 0 := by
    have h := ode
    try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    linear_combination h
  rw [k3, k5, k6, k10, k11, k15] at e
  have hc := congrArg (coeff (k + 5)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a128746_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 5 := by omega
  have s1 : k + 5 - 1 = k + 4 := by omega
  have c2 : (2 : ℕ) ≤ k + 5 := by omega
  have s2 : k + 5 - 2 = k + 3 := by omega
  have t0 : ¬ (k + 5 = 0) := by omega
  have t1 : ¬ (k + 4 = 0) := by omega
  have t2 : ¬ (k + 3 = 0) := by omega
  have t3 : ¬ (k + 2 = 0) := by omega
  have t4 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, t0, t1, t2, t3, t4, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a128746_virt : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 6 * X + 5 * X ^ 2 →
    coeff 0 S = 1 →
    G * (2) = 2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S →
    ∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) ^ 2 - (n : ℚ) + 2) * coeff (n + 2) G + (6 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 2) * coeff (n + 1) G + (-5 * (n : ℚ) ^ 2 + 10 * (n : ℚ)) * coeff n G = 0 := by
  intro S G h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have r_S_0 : -1 + S ^ 2 + 6 * X - 5 * X ^ 2 = 0 := by linear_combination h1
  have r_G_0 : -2 + 2 * G + 2 * S + 11 * X - 5 * X * S - 11 * X ^ 2 = 0 := by linear_combination h3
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
  have ode := OMA.a128746_ode S G r_S_0 r_G_0 hM
  have hc := OMA.a128746_crec G ode k
  have zp1 : k + 3 + 1 = k + 4 := by omega
  have zp2 : k + 3 + 2 = k + 5 := by omega
  rw [zp1, zp2]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc

open OMA.S_oeis_a128746 in
theorem OMA.a128746_sq : S ^ 2 = (1 - 6 * X + 5 * X ^ 2 : ℚ⟦X⟧) := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : S ^ 2 = R := by
    unfold S
    rw [← subst_pow hs, pow_two, ← binomialSeries_add]
    have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
    ring
  rw [h]; rfl

open OMA.S_oeis_a128746 in
theorem OMA.a128746_c0 : coeff 0 S = 1 := by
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

open OMA.S_oeis_a128746 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128746.main := by
  intro n hn
  have hD : (2 : ℚ⟦X⟧)⁻¹ * (2) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := by
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one]
      norm_num
    rw [h2]; norm_num
  have hG : ((2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S)
      * (2 : ℚ⟦X⟧)⁻¹) * (2) =
      2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S := by
    linear_combination (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * hD
  have h := OMA.a128746_virt S _ OMA.a128746_sq OMA.a128746_c0 hG n hn
  have e1 : n - 1 + 2 = n + 1 := by omega
  have e2 : n - 2 + 2 = n := by omega
  unfold a
  rw [e1, e2]
  exact h
