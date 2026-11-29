import OMAStatements.S_oeis_a116881
import Mathlib

open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a116881_ode (S G : ℚ⟦X⟧)
    (r_S_0 : -1 + S ^ 2 + 8 * X = 0)
    (r_G_0 : -1 + 2 * G - S + 10 * X - 12 * X * G - 10 * X * S - 16 * X ^ 2 - 30 * X ^ 2 * G - 16 * X ^ 3 * G = 0)
    (hM : (64 * S ^ 3 - 1152 * X * S ^ 3 + 4032 * X ^ 2 * S ^ 3 + 19200 * X ^ 3 * S ^ 3 - 42048 * X ^ 4 * S ^ 3 - 268416 * X ^ 5 * S ^ 3 - 480192 * X ^ 6 * S ^ 3 - 419328 * X ^ 7 * S ^ 3 - 184320 * X ^ 8 * S ^ 3 - 32768 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) ≠ 0) :
    -8 * X - X * ((d⁄dX ℚ) G) + 12 * X * G + 3 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 20 * X ^ 2 * ((d⁄dX ℚ) G) - 60 * X ^ 2 * G - 21 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 100 * X ^ 3 * ((d⁄dX ℚ) G) - 24 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d8 : (d⁄dX ℚ) (8 : ℚ⟦X⟧) = 0 := by
    rw [show (8 : ℚ⟦X⟧) = C (8 : ℚ) from (map_ofNat C 8).symm]; exact derivative_C
  have d10 : (d⁄dX ℚ) (10 : ℚ⟦X⟧) = 0 := by
    rw [show (10 : ℚ⟦X⟧) = C (10 : ℚ) from (map_ofNat C 10).symm]; exact derivative_C
  have d12 : (d⁄dX ℚ) (12 : ℚ⟦X⟧) = 0 := by
    rw [show (12 : ℚ⟦X⟧) = C (12 : ℚ) from (map_ofNat C 12).symm]; exact derivative_C
  have d16 : (d⁄dX ℚ) (16 : ℚ⟦X⟧) = 0 := by
    rw [show (16 : ℚ⟦X⟧) = C (16 : ℚ) from (map_ofNat C 16).symm]; exact derivative_C
  have d20 : (d⁄dX ℚ) (20 : ℚ⟦X⟧) = 0 := by
    rw [show (20 : ℚ⟦X⟧) = C (20 : ℚ) from (map_ofNat C 20).symm]; exact derivative_C
  have d24 : (d⁄dX ℚ) (24 : ℚ⟦X⟧) = 0 := by
    rw [show (24 : ℚ⟦X⟧) = C (24 : ℚ) from (map_ofNat C 24).symm]; exact derivative_C
  have d30 : (d⁄dX ℚ) (30 : ℚ⟦X⟧) = 0 := by
    rw [show (30 : ℚ⟦X⟧) = C (30 : ℚ) from (map_ofNat C 30).symm]; exact derivative_C
  have d32 : (d⁄dX ℚ) (32 : ℚ⟦X⟧) = 0 := by
    rw [show (32 : ℚ⟦X⟧) = C (32 : ℚ) from (map_ofNat C 32).symm]; exact derivative_C
  have d48 : (d⁄dX ℚ) (48 : ℚ⟦X⟧) = 0 := by
    rw [show (48 : ℚ⟦X⟧) = C (48 : ℚ) from (map_ofNat C 48).symm]; exact derivative_C
  have d60 : (d⁄dX ℚ) (60 : ℚ⟦X⟧) = 0 := by
    rw [show (60 : ℚ⟦X⟧) = C (60 : ℚ) from (map_ofNat C 60).symm]; exact derivative_C
  have d96 : (d⁄dX ℚ) (96 : ℚ⟦X⟧) = 0 := by
    rw [show (96 : ℚ⟦X⟧) = C (96 : ℚ) from (map_ofNat C 96).symm]; exact derivative_C
  have d120 : (d⁄dX ℚ) (120 : ℚ⟦X⟧) = 0 := by
    rw [show (120 : ℚ⟦X⟧) = C (120 : ℚ) from (map_ofNat C 120).symm]; exact derivative_C
  have r_S_1 : 8 + 2 * S * ((d⁄dX ℚ) S) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d8, d10, d12, d16, d20, d24, d30, d32, d48, d60, d96, d120] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : 10 + 2 * ((d⁄dX ℚ) G) - 12 * G - ((d⁄dX ℚ) S) - 10 * S - 32 * X - 12 * X * ((d⁄dX ℚ) G) - 60 * X * G - 10 * X * ((d⁄dX ℚ) S) - 30 * X ^ 2 * ((d⁄dX ℚ) G) - 48 * X ^ 2 * G - 16 * X ^ 3 * ((d⁄dX ℚ) G) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d8, d10, d12, d16, d20, d24, d30, d32, d48, d60, d96, d120] at h'
    push_cast at h'
    linear_combination h'
  have r_S_2 : 2 * ((d⁄dX ℚ) S) ^ 2 + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d8, d10, d12, d16, d20, d24, d30, d32, d48, d60, d96, d120] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : -32 + 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 24 * ((d⁄dX ℚ) G) - 60 * G - ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 20 * ((d⁄dX ℚ) S) - 12 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 120 * X * ((d⁄dX ℚ) G) - 96 * X * G - 10 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 30 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 96 * X ^ 2 * ((d⁄dX ℚ) G) - 16 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d8, d10, d12, d16, d20, d24, d30, d32, d48, d60, d96, d120] at h'
    push_cast at h'
    linear_combination h'
  have key : (64 * S ^ 3 - 1152 * X * S ^ 3 + 4032 * X ^ 2 * S ^ 3 + 19200 * X ^ 3 * S ^ 3 - 42048 * X ^ 4 * S ^ 3 - 268416 * X ^ 5 * S ^ 3 - 480192 * X ^ 6 * S ^ 3 - 419328 * X ^ 7 * S ^ 3 - 184320 * X ^ 8 * S ^ 3 - 32768 * X ^ 9 * S ^ 3) * (-8 * X - X * ((d⁄dX ℚ) G) + 12 * X * G + 3 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 20 * X ^ 2 * ((d⁄dX ℚ) G) - 60 * X ^ 2 * G - 21 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 100 * X ^ 3 * ((d⁄dX ℚ) G) - 24 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
    linear_combination (96 * X ^ 2 * S ^ 3 - 1824 * X ^ 3 * S ^ 3 + 7872 * X ^ 4 * S ^ 3 + 20928 * X ^ 5 * S ^ 3 - 84000 * X ^ 6 * S ^ 3 - 318624 * X ^ 7 * S ^ 3 - 401664 * X ^ 8 * S ^ 3 - 227328 * X ^ 9 * S ^ 3 - 49152 * X ^ 10 * S ^ 3) * r_G_2 + (48 * X ^ 2 * S ^ 2 - 432 * X ^ 3 * S ^ 2 - 5184 * X ^ 4 * S ^ 2 + 49824 * X ^ 5 * S ^ 2 + 62640 * X ^ 6 * S ^ 2 - 579312 * X ^ 7 * S ^ 2 - 1793952 * X ^ 8 * S ^ 2 - 2121984 * X ^ 9 * S ^ 2 - 1161216 * X ^ 10 * S ^ 2 - 245760 * X ^ 11 * S ^ 2) * r_S_2 + (-32 * X * S ^ 3 + 896 * X ^ 2 * S ^ 3 - 4928 * X ^ 3 * S ^ 3 - 19072 * X ^ 4 * S ^ 3 + 82144 * X ^ 5 * S ^ 3 + 387584 * X ^ 6 * S ^ 3 + 572800 * X ^ 7 * S ^ 3 + 370688 * X ^ 8 * S ^ 3 + 90112 * X ^ 9 * S ^ 3) * r_G_1 + (-16 * X * S ^ 2 + 192 * X ^ 2 - 48 * X ^ 2 * S * ((d⁄dX ℚ) S) + 1248 * X ^ 2 * S ^ 2 - 1728 * X ^ 3 + 432 * X ^ 3 * S * ((d⁄dX ℚ) S) - 16224 * X ^ 3 * S ^ 2 - 20736 * X ^ 4 + 5184 * X ^ 4 * S * ((d⁄dX ℚ) S) + 44544 * X ^ 4 * S ^ 2 + 199296 * X ^ 5 - 49824 * X ^ 5 * S * ((d⁄dX ℚ) S) + 154992 * X ^ 5 * S ^ 2 + 250560 * X ^ 6 - 62640 * X ^ 6 * S * ((d⁄dX ℚ) S) - 235488 * X ^ 6 * S ^ 2 - 2317248 * X ^ 7 + 579312 * X ^ 7 * S * ((d⁄dX ℚ) S) - 961920 * X ^ 7 * S ^ 2 - 7175808 * X ^ 8 + 1793952 * X ^ 8 * S * ((d⁄dX ℚ) S) - 967296 * X ^ 8 * S ^ 2 - 8487936 * X ^ 9 + 2121984 * X ^ 9 * S * ((d⁄dX ℚ) S) - 374784 * X ^ 9 * S ^ 2 - 4644864 * X ^ 10 + 1161216 * X ^ 10 * S * ((d⁄dX ℚ) S) - 40960 * X ^ 10 * S ^ 2 - 983040 * X ^ 11 + 245760 * X ^ 11 * S * ((d⁄dX ℚ) S)) * r_S_1 + (192 * X * S ^ 3 - 384 * X ^ 2 * S ^ 3 + 5760 * X ^ 3 * S ^ 3 - 67584 * X ^ 4 * S ^ 3 - 342336 * X ^ 5 * S ^ 3 - 554112 * X ^ 6 * S ^ 3 - 384000 * X ^ 7 * S ^ 3 - 98304 * X ^ 8 * S ^ 3) * r_G_0 + (-128 * X * S ^ 2 + 1536 * X ^ 2 + 10496 * X ^ 2 * S ^ 2 - 1536 * X ^ 3 - 47360 * X ^ 3 * S ^ 2 - 178176 * X ^ 4 - 200704 * X ^ 4 * S ^ 2 + 168960 * X ^ 5 - 196736 * X ^ 5 * S ^ 2 + 3356160 * X ^ 6 - 101632 * X ^ 6 * S ^ 2 + 8311296 * X ^ 7 - 197120 * X ^ 7 * S ^ 2 + 9083904 * X ^ 8 - 231424 * X ^ 8 * S ^ 2 + 4767744 * X ^ 9 - 81920 * X ^ 9 * S ^ 2 + 983040 * X ^ 10) * r_S_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a116881_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a116881_crec (G : ℚ⟦X⟧)
    (ode : -8 * X - X * ((d⁄dX ℚ) G) + 12 * X * G + 3 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 20 * X ^ 2 * ((d⁄dX ℚ) G) - 60 * X ^ 2 * G - 21 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 100 * X ^ 3 * ((d⁄dX ℚ) G) - 24 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0) (k : ℕ) :
    (3*(k : ℚ) ^ 2 + 8*(k : ℚ) + 4) * coeff (k + 2) G + (-21*(k : ℚ) ^ 2 - 41*(k : ℚ) - 8) * coeff (k + 1) G + (-24*(k : ℚ) ^ 2 - 76*(k : ℚ) - 60) * coeff (k) G = 0 := by
  have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have k8 : (8 : ℚ⟦X⟧) = C (8 : ℚ) := (map_ofNat C 8).symm
  have k12 : (12 : ℚ⟦X⟧) = C (12 : ℚ) := (map_ofNat C 12).symm
  have k21 : (21 : ℚ⟦X⟧) = C (21 : ℚ) := (map_ofNat C 21).symm
  have k24 : (24 : ℚ⟦X⟧) = C (24 : ℚ) := (map_ofNat C 24).symm
  have k60 : (60 : ℚ⟦X⟧) = C (60 : ℚ) := (map_ofNat C 60).symm
  have k76 : (76 : ℚ⟦X⟧) = C (76 : ℚ) := (map_ofNat C 76).symm
  have e : (3 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0) - (4 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) - (21 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 1) + (X * (d⁄dX ℚ) G) * X ^ 1 + (12 : ℚ⟦X⟧) * (G * X ^ 1) - (24 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 2) - (76 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) - (60 : ℚ⟦X⟧) * (G * X ^ 2) - (8 : ℚ⟦X⟧) * (1 * X ^ 1) = 0 := by
    have h := ode
    try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    linear_combination h
  rw [k3, k4, k8, k12, k21, k24, k60, k76] at e
  have hc := congrArg (coeff (k + 2)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a116881_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 2 := by omega
  have s1 : k + 2 - 1 = k + 1 := by omega
  have c2 : (2 : ℕ) ≤ k + 2 := by omega
  have s2 : k + 2 - 2 = k := by omega
  have t0 : ¬ (k + 2 = 0) := by omega
  have t1 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, t0, t1, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a116881_virt : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 8 * X →
    coeff 0 S = 1 →
    G * (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3) = 1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S →
    ∀ n : ℕ, 2 ≤ n →
      (3 * (n : ℚ) ^ 2 - 4 * (n : ℚ)) * coeff n G + (-21 * (n : ℚ) ^ 2 + 43 * (n : ℚ) - 10) * coeff (n - 1) G + (-24 * (n : ℚ) ^ 2 + 20 * (n : ℚ) - 4) * coeff (n - 2) G = 0 := by
  intro S G h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have r_S_0 : -1 + S ^ 2 + 8 * X = 0 := by linear_combination h1
  have r_G_0 : -1 + 2 * G - S + 10 * X - 12 * X * G - 10 * X * S - 16 * X ^ 2 - 30 * X ^ 2 * G - 16 * X ^ 3 * G = 0 := by linear_combination h3
  have hcS : constantCoeff S = 1 := by
    simpa using h2
  have hF0 : (S : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hF1 : (-1 + 8 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hF2 : (1 + X : ℚ⟦X⟧) ≠ 0 := by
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
  have hM : (64 * S ^ 3 - 1152 * X * S ^ 3 + 4032 * X ^ 2 * S ^ 3 + 19200 * X ^ 3 * S ^ 3 - 42048 * X ^ 4 * S ^ 3 - 268416 * X ^ 5 * S ^ 3 - 480192 * X ^ 6 * S ^ 3 - 419328 * X ^ 7 * S ^ 3 - 184320 * X ^ 8 * S ^ 3 - 32768 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have e : (64 * S ^ 3 - 1152 * X * S ^ 3 + 4032 * X ^ 2 * S ^ 3 + 19200 * X ^ 3 * S ^ 3 - 42048 * X ^ 4 * S ^ 3 - 268416 * X ^ 5 * S ^ 3 - 480192 * X ^ 6 * S ^ 3 - 419328 * X ^ 7 * S ^ 3 - 184320 * X ^ 8 * S ^ 3 - 32768 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) = (-64 : ℚ⟦X⟧) * ((S) ^ 3 * (-1 + 8 * X) ^ 3 * (1 + X) ^ 6) := by ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr hC) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hF0) (pow_ne_zero _ hF1)) (pow_ne_zero _ hF2))
  have ode := OMA.a116881_ode S G r_S_0 r_G_0 hM
  have hc := OMA.a116881_crec G ode k
  have zm2 : k + 2 - 2 = k := by omega
  have zm1 : k + 2 - 1 = k + 1 := by omega
  rw [zm2, zm1]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc

open OMA.S_oeis_a116881 in
theorem OMA.a116881_sq : S ^ 2 = (1 - 8 * X : ℚ⟦X⟧) := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : S ^ 2 = R := by
    unfold S
    rw [← subst_pow hs, pow_two, ← binomialSeries_add]
    have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
    ring
  rw [h]; rfl

open OMA.S_oeis_a116881 in
theorem OMA.a116881_c0 : coeff 0 S = 1 := by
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

open OMA.S_oeis_a116881 in
theorem OMA.solution : type_of% @OMA.S_oeis_a116881.main := by
  intro n hn
  have hD : (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3 : ℚ⟦X⟧)⁻¹ * (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3 : ℚ⟦X⟧) = 2 := by
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one]
      norm_num
    rw [h2]; norm_num
  have hG : ((1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S)
      * (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3 : ℚ⟦X⟧)⁻¹) * (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3) =
      1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S := by
    linear_combination (1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S) * hD
  have h := OMA.a116881_virt S _ OMA.a116881_sq OMA.a116881_c0 hG n hn
  unfold a
  exact h
