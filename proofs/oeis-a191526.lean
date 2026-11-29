import OMAStatements.S_oeis_a191526
import Mathlib

open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a191526_ode (S G : ℚ⟦X⟧)
    (r_S_0 : -1 + S ^ 2 + 4 * X ^ 2 = 0)
    (r_G_0 : 1 + 4 * G - S - 3 * X - 8 * X * G - X * S + 2 * X ^ 2 + 2 * X ^ 2 * G - 4 * X ^ 3 * G = 0)
    (hM : (512 * S ^ 3 - 3072 * X * S ^ 3 + 6912 * X ^ 2 * S ^ 3 - 8704 * X ^ 3 * S ^ 3 + 9600 * X ^ 4 * S ^ 3 - 8448 * X ^ 5 * S ^ 3 + 4672 * X ^ 6 * S ^ 3 - 3456 * X ^ 7 * S ^ 3 + 768 * X ^ 8 * S ^ 3 - 512 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) ≠ 0) :
    -20 * X + 20 * X * ((d⁄dX ℚ) G) - 60 * X * G + 20 * X ^ 2 - 6 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 12 * X ^ 2 * ((d⁄dX ℚ) G) + 46 * X ^ 2 * G - 34 * X ^ 3 * ((d⁄dX ℚ) G) - 18 * X ^ 3 * G + 21 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 6 * X ^ 4 * ((d⁄dX ℚ) G) + 8 * X ^ 4 * G + 32 * X ^ 5 * ((d⁄dX ℚ) G) + 12 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d3 : (d⁄dX ℚ) (3 : ℚ⟦X⟧) = 0 := by
    rw [show (3 : ℚ⟦X⟧) = C (3 : ℚ) from (map_ofNat C 3).symm]; exact derivative_C
  have d4 : (d⁄dX ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C
  have d8 : (d⁄dX ℚ) (8 : ℚ⟦X⟧) = 0 := by
    rw [show (8 : ℚ⟦X⟧) = C (8 : ℚ) from (map_ofNat C 8).symm]; exact derivative_C
  have d12 : (d⁄dX ℚ) (12 : ℚ⟦X⟧) = 0 := by
    rw [show (12 : ℚ⟦X⟧) = C (12 : ℚ) from (map_ofNat C 12).symm]; exact derivative_C
  have d16 : (d⁄dX ℚ) (16 : ℚ⟦X⟧) = 0 := by
    rw [show (16 : ℚ⟦X⟧) = C (16 : ℚ) from (map_ofNat C 16).symm]; exact derivative_C
  have d24 : (d⁄dX ℚ) (24 : ℚ⟦X⟧) = 0 := by
    rw [show (24 : ℚ⟦X⟧) = C (24 : ℚ) from (map_ofNat C 24).symm]; exact derivative_C
  have r_S_1 : 2 * S * ((d⁄dX ℚ) S) + 8 * X = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d8, d12, d16, d24] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : -3 + 4 * ((d⁄dX ℚ) G) - 8 * G - ((d⁄dX ℚ) S) - S + 4 * X - 8 * X * ((d⁄dX ℚ) G) + 4 * X * G - X * ((d⁄dX ℚ) S) + 2 * X ^ 2 * ((d⁄dX ℚ) G) - 12 * X ^ 2 * G - 4 * X ^ 3 * ((d⁄dX ℚ) G) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d8, d12, d16, d24] at h'
    push_cast at h'
    linear_combination h'
  have r_S_2 : 8 + 2 * ((d⁄dX ℚ) S) ^ 2 + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d8, d12, d16, d24] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : 4 + 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 16 * ((d⁄dX ℚ) G) + 4 * G - ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 2 * ((d⁄dX ℚ) S) - 8 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 8 * X * ((d⁄dX ℚ) G) - 24 * X * G - X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 2 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 24 * X ^ 2 * ((d⁄dX ℚ) G) - 4 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d8, d12, d16, d24] at h'
    push_cast at h'
    linear_combination h'
  have key : (512 * S ^ 3 - 3072 * X * S ^ 3 + 6912 * X ^ 2 * S ^ 3 - 8704 * X ^ 3 * S ^ 3 + 9600 * X ^ 4 * S ^ 3 - 8448 * X ^ 5 * S ^ 3 + 4672 * X ^ 6 * S ^ 3 - 3456 * X ^ 7 * S ^ 3 + 768 * X ^ 8 * S ^ 3 - 512 * X ^ 9 * S ^ 3) * (-20 * X + 20 * X * ((d⁄dX ℚ) G) - 60 * X * G + 20 * X ^ 2 - 6 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 12 * X ^ 2 * ((d⁄dX ℚ) G) + 46 * X ^ 2 * G - 34 * X ^ 3 * ((d⁄dX ℚ) G) - 18 * X ^ 3 * G + 21 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 6 * X ^ 4 * ((d⁄dX ℚ) G) + 8 * X ^ 4 * G + 32 * X ^ 5 * ((d⁄dX ℚ) G) + 12 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
    linear_combination (-768 * X ^ 2 * S ^ 3 + 3072 * X ^ 3 * S ^ 3 - 1152 * X ^ 4 * S ^ 3 - 7680 * X ^ 5 * S ^ 3 + 11712 * X ^ 6 * S ^ 3 - 16128 * X ^ 7 * S ^ 3 + 18336 * X ^ 8 * S ^ 3 - 8832 * X ^ 9 * S ^ 3 + 9216 * X ^ 10 * S ^ 3 - 1536 * X ^ 11 * S ^ 3 + 1536 * X ^ 12 * S ^ 3) * r_G_2 + (-384 * X ^ 2 * S ^ 2 + 1152 * X ^ 3 * S ^ 2 + 960 * X ^ 4 * S ^ 2 - 4416 * X ^ 5 * S ^ 2 + 2016 * X ^ 6 * S ^ 2 - 2208 * X ^ 7 * S ^ 2 + 1104 * X ^ 8 * S ^ 2 + 4752 * X ^ 9 * S ^ 2 + 192 * X ^ 10 * S ^ 2 + 3840 * X ^ 11 * S ^ 2 + 768 * X ^ 13 * S ^ 2) * r_S_2 + (2560 * X * S ^ 3 - 11776 * X ^ 2 * S ^ 3 + 9984 * X ^ 3 * S ^ 3 + 17152 * X ^ 4 * S ^ 3 - 29824 * X ^ 5 * S ^ 3 + 43392 * X ^ 6 * S ^ 3 - 56512 * X ^ 7 * S ^ 3 + 24640 * X ^ 8 * S ^ 3 - 29952 * X ^ 9 * S ^ 3 + 4352 * X ^ 10 * S ^ 3 - 5120 * X ^ 11 * S ^ 3) * r_G_1 + (1280 * X * S ^ 2 + 384 * X ^ 2 * S * ((d⁄dX ℚ) S) - 5376 * X ^ 2 * S ^ 2 - 1536 * X ^ 3 - 1152 * X ^ 3 * S * ((d⁄dX ℚ) S) + 2176 * X ^ 3 * S ^ 2 + 4608 * X ^ 4 - 960 * X ^ 4 * S * ((d⁄dX ℚ) S) + 12416 * X ^ 4 * S ^ 2 + 3840 * X ^ 5 + 4416 * X ^ 5 * S * ((d⁄dX ℚ) S) - 14016 * X ^ 5 * S ^ 2 - 17664 * X ^ 6 - 2016 * X ^ 6 * S * ((d⁄dX ℚ) S) + 18496 * X ^ 6 * S ^ 2 + 8064 * X ^ 7 + 2208 * X ^ 7 * S * ((d⁄dX ℚ) S) - 22688 * X ^ 7 * S ^ 2 - 8832 * X ^ 8 - 1104 * X ^ 8 * S * ((d⁄dX ℚ) S) + 2400 * X ^ 8 * S ^ 2 + 4416 * X ^ 9 - 4752 * X ^ 9 * S * ((d⁄dX ℚ) S) - 11488 * X ^ 9 * S ^ 2 + 19008 * X ^ 10 - 192 * X ^ 10 * S * ((d⁄dX ℚ) S) - 3584 * X ^ 10 * S ^ 2 + 768 * X ^ 11 - 3840 * X ^ 11 * S * ((d⁄dX ℚ) S) - 1920 * X ^ 11 * S ^ 2 + 15360 * X ^ 12 - 1024 * X ^ 12 * S ^ 2 - 768 * X ^ 13 * S * ((d⁄dX ℚ) S) + 3072 * X ^ 14) * r_S_1 + (-2560 * X * S ^ 3 + 21504 * X ^ 2 * S ^ 3 - 65280 * X ^ 3 * S ^ 3 + 89600 * X ^ 4 * S ^ 3 - 94080 * X ^ 5 * S ^ 3 + 102144 * X ^ 6 * S ^ 3 - 46400 * X ^ 7 * S ^ 3 + 45696 * X ^ 8 * S ^ 3 - 7680 * X ^ 9 * S ^ 3 + 7168 * X ^ 10 * S ^ 3) * r_G_0 + (7168 * X ^ 2 * S ^ 2 - 33792 * X ^ 3 * S ^ 2 - 12288 * X ^ 4 + 41472 * X ^ 4 * S ^ 2 + 36864 * X ^ 5 - 34304 * X ^ 5 * S ^ 2 - 18432 * X ^ 6 + 51456 * X ^ 6 * S ^ 2 + 6144 * X ^ 7 - 768 * X ^ 7 * S ^ 2 - 9216 * X ^ 8 + 23936 * X ^ 8 * S ^ 2 - 46080 * X ^ 9 + 8064 * X ^ 9 * S ^ 2 - 1536 * X ^ 10 + 3840 * X ^ 10 * S ^ 2 - 32256 * X ^ 11 + 2048 * X ^ 11 * S ^ 2 - 6144 * X ^ 13) * r_S_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a191526_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a191526_crec (G : ℚ⟦X⟧)
    (ode : -20 * X + 20 * X * ((d⁄dX ℚ) G) - 60 * X * G + 20 * X ^ 2 - 6 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 12 * X ^ 2 * ((d⁄dX ℚ) G) + 46 * X ^ 2 * G - 34 * X ^ 3 * ((d⁄dX ℚ) G) - 18 * X ^ 3 * G + 21 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 6 * X ^ 4 * ((d⁄dX ℚ) G) + 8 * X ^ 4 * G + 32 * X ^ 5 * ((d⁄dX ℚ) G) + 12 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0) (k : ℕ) :
    (-6*(k : ℚ) ^ 2 - 34*(k : ℚ) - 20) * coeff (k + 5) G + (12*(k : ℚ) - 12) * coeff (k + 4) G + (21*(k : ℚ) ^ 2 + 71*(k : ℚ) + 70) * coeff (k + 3) G + (6*(k : ℚ) - 6) * coeff (k + 2) G + (12*(k : ℚ) ^ 2 + 44*(k : ℚ) + 40) * coeff (k + 1) G = 0 := by
  have k6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
  have k8 : (8 : ℚ⟦X⟧) = C (8 : ℚ) := (map_ofNat C 8).symm
  have k12 : (12 : ℚ⟦X⟧) = C (12 : ℚ) := (map_ofNat C 12).symm
  have k18 : (18 : ℚ⟦X⟧) = C (18 : ℚ) := (map_ofNat C 18).symm
  have k20 : (20 : ℚ⟦X⟧) = C (20 : ℚ) := (map_ofNat C 20).symm
  have k21 : (21 : ℚ⟦X⟧) = C (21 : ℚ) := (map_ofNat C 21).symm
  have k26 : (26 : ℚ⟦X⟧) = C (26 : ℚ) := (map_ofNat C 26).symm
  have k46 : (46 : ℚ⟦X⟧) = C (46 : ℚ) := (map_ofNat C 46).symm
  have k55 : (55 : ℚ⟦X⟧) = C (55 : ℚ) := (map_ofNat C 55).symm
  have k60 : (60 : ℚ⟦X⟧) = C (60 : ℚ) := (map_ofNat C 60).symm
  have e : -((6 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0)) + (26 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) + (12 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) - (60 : ℚ⟦X⟧) * (G * X ^ 1) + (21 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 2) - (55 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) + (46 : ℚ⟦X⟧) * (G * X ^ 2) + (6 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 3) - (18 : ℚ⟦X⟧) * (G * X ^ 3) + (12 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 4) + (20 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 4) + (8 : ℚ⟦X⟧) * (G * X ^ 4) + (20 : ℚ⟦X⟧) * (1 * X ^ 2) - (20 : ℚ⟦X⟧) * (1 * X ^ 1) = 0 := by
    have h := ode
    try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    linear_combination h
  rw [k6, k8, k12, k18, k20, k21, k26, k46, k55, k60] at e
  have hc := congrArg (coeff (k + 5)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a191526_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 5 := by omega
  have s1 : k + 5 - 1 = k + 4 := by omega
  have c2 : (2 : ℕ) ≤ k + 5 := by omega
  have s2 : k + 5 - 2 = k + 3 := by omega
  have c3 : (3 : ℕ) ≤ k + 5 := by omega
  have s3 : k + 5 - 3 = k + 2 := by omega
  have c4 : (4 : ℕ) ≤ k + 5 := by omega
  have s4 : k + 5 - 4 = k + 1 := by omega
  have t0 : ¬ (k + 5 = 0) := by omega
  have t1 : ¬ (k + 4 = 0) := by omega
  have t2 : ¬ (k + 3 = 0) := by omega
  have t3 : ¬ (k + 2 = 0) := by omega
  have t4 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, c3, s3, c4, s4, t0, t1, t2, t3, t4, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a191526_virt : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    G * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3) = -1 + 3 * X - 2 * X ^ 2 + (1 + X) * S →
    ∀ n : ℕ, 4 ≤ n →
      (-6 * (n : ℚ) ^ 2 + 14 * (n : ℚ) + 20) * coeff (n + 1) G + (12 * (n : ℚ) - 60) * coeff n G + (21 * (n : ℚ) ^ 2 - 97 * (n : ℚ) + 122) * coeff (n - 1) G + (6 * (n : ℚ) - 30) * coeff (n - 2) G + (12 * (n : ℚ) ^ 2 - 52 * (n : ℚ) + 56) * coeff (n - 3) G = 0 := by
  intro S G h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have r_S_0 : -1 + S ^ 2 + 4 * X ^ 2 = 0 := by linear_combination h1
  have r_G_0 : 1 + 4 * G - S - 3 * X - 8 * X * G - X * S + 2 * X ^ 2 + 2 * X ^ 2 * G - 4 * X ^ 3 * G = 0 := by linear_combination h3
  have hcS : constantCoeff S = 1 := by
    simpa using h2
  have hF0 : (S : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hF1 : (-1 + 2 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hF2 : (2 + X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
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
  have hM : (512 * S ^ 3 - 3072 * X * S ^ 3 + 6912 * X ^ 2 * S ^ 3 - 8704 * X ^ 3 * S ^ 3 + 9600 * X ^ 4 * S ^ 3 - 8448 * X ^ 5 * S ^ 3 + 4672 * X ^ 6 * S ^ 3 - 3456 * X ^ 7 * S ^ 3 + 768 * X ^ 8 * S ^ 3 - 512 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have e : (512 * S ^ 3 - 3072 * X * S ^ 3 + 6912 * X ^ 2 * S ^ 3 - 8704 * X ^ 3 * S ^ 3 + 9600 * X ^ 4 * S ^ 3 - 8448 * X ^ 5 * S ^ 3 + 4672 * X ^ 6 * S ^ 3 - 3456 * X ^ 7 * S ^ 3 + 768 * X ^ 8 * S ^ 3 - 512 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) = (-64 : ℚ⟦X⟧) * ((S) ^ 3 * (-1 + 2 * X) ^ 3 * (2 + X ^ 2) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr hC) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hF0) (pow_ne_zero _ hF1)) (pow_ne_zero _ hF2))
  have ode := OMA.a191526_ode S G r_S_0 r_G_0 hM
  have hc := OMA.a191526_crec G ode k
  have zm3 : k + 4 - 3 = k + 1 := by omega
  have zm2 : k + 4 - 2 = k + 2 := by omega
  have zm1 : k + 4 - 1 = k + 3 := by omega
  have zp1 : k + 4 + 1 = k + 5 := by omega
  rw [zm3, zm2, zm1, zp1]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc

open OMA.S_oeis_a191526 in
theorem OMA.a191526_sq : S ^ 2 = (1 - 4 * X ^ 2 : ℚ⟦X⟧) := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : S ^ 2 = R := by
    unfold S
    rw [← subst_pow hs, pow_two, ← binomialSeries_add]
    have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
    ring
  rw [h]; rfl

open OMA.S_oeis_a191526 in
theorem OMA.a191526_c0 : coeff 0 S = 1 := by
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

open OMA.S_oeis_a191526 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191526.main := by
  intro n hn
  have hD : (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹ * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧) = 4 := by
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one]
      norm_num
    rw [h2]; norm_num
  have hG : ((-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S)
      * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹) * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3) =
      -1 + 3 * X - 2 * X ^ 2 + (1 + X) * S := by
    linear_combination (-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) * hD
  have h := OMA.a191526_virt S _ OMA.a191526_sq OMA.a191526_c0 hG n hn
  have e1 : n - 1 + 1 = n := by omega
  have e2 : n - 2 + 1 = n - 1 := by omega
  have e3 : n - 3 + 1 = n - 2 := by omega
  have e4 : n - 4 + 1 = n - 3 := by omega
  unfold a
  rw [e1, e2, e3, e4]
  exact h
