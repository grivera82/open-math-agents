import OMAStatements.S_oeis_a108630
import Mathlib

open OMA.S_oeis_a108630 PowerSeries

theorem OMA.a108630_sq : S ^ 2 = R := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  unfold S
  rw [← subst_pow hs, pow_two, ← binomialSeries_add]
  have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
  rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
  ring

theorem OMA.a108630_s0 : coeff 0 S = 1 := by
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

theorem OMA.a108630_R : R = 1 - C (2 : ℚ) * (1 * X ^ 1) - C (7 : ℚ) * (1 * X ^ 2) - C (8 : ℚ) * (1 * X ^ 3)
    - C (4 : ℚ) * (1 * X ^ 4) := by
  unfold R
  simp only [map_ofNat]
  ring

theorem OMA.a108630_Rc (n : ℕ) : coeff n R = (if n = 0 then 1 else 0) - 2 * (if n = 1 then 1 else 0)
    - 7 * (if n = 2 then 1 else 0) - 8 * (if n = 3 then 1 else 0) - 4 * (if n = 4 then 1 else 0) := by
  rw [OMA.a108630_R]
  simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one]
  have e : ∀ k : ℕ, (if k ≤ n then (if n - k = 0 then (1 : ℚ) else 0) else 0) = if n = k then 1 else 0 := by
    intro k
    split_ifs <;> first | rfl | omega
  simp only [e]

theorem OMA.a108630_s1 : coeff 1 S = (-1 : ℚ) := by
  have h := congrArg (coeff 1) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0] at h
  linarith

theorem OMA.a108630_s2 : coeff 2 S = (-4 : ℚ) := by
  have h := congrArg (coeff 2) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0, OMA.a108630_s1] at h
  linarith

theorem OMA.a108630_s3 : coeff 3 S = (-8 : ℚ) := by
  have h := congrArg (coeff 3) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0, OMA.a108630_s1, OMA.a108630_s2] at h
  linarith

theorem OMA.a108630_s4 : coeff 4 S = (-18 : ℚ) := by
  have h := congrArg (coeff 4) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0, OMA.a108630_s1, OMA.a108630_s2, OMA.a108630_s3] at h
  linarith

theorem OMA.a108630_s5 : coeff 5 S = (-50 : ℚ) := by
  have h := congrArg (coeff 5) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0, OMA.a108630_s1, OMA.a108630_s2, OMA.a108630_s3, OMA.a108630_s4] at h
  linarith

theorem OMA.a108630_s6 : coeff 6 S = (-154 : ℚ) := by
  have h := congrArg (coeff 6) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0, OMA.a108630_s1, OMA.a108630_s2, OMA.a108630_s3, OMA.a108630_s4, OMA.a108630_s5] at h
  linarith

theorem OMA.a108630_s7 : coeff 7 S = (-498 : ℚ) := by
  have h := congrArg (coeff 7) OMA.a108630_sq
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S),
    OMA.a108630_Rc] at h
  simp [Finset.sum_range_succ, OMA.a108630_s0, OMA.a108630_s1, OMA.a108630_s2, OMA.a108630_s3, OMA.a108630_s4, OMA.a108630_s5, OMA.a108630_s6] at h
  linarith

theorem OMA.a108630_G : PowerSeries.mk a * (2 * (1 + X + X ^ 2)) = 1 + X - S := by
  have hD : (2 * (1 + X + X ^ 2) : ℚ⟦X⟧)⁻¹ * (2 * (1 + X + X ^ 2)) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (2 * (1 + X + X ^ 2) : ℚ⟦X⟧) = 2 := by
      simp only [map_mul, map_add, map_pow, constantCoeff_X, map_ofNat, map_one]
      norm_num
    rw [h2]; norm_num
  have e : PowerSeries.mk a = (1 + X - S) * (2 * (1 + X + X ^ 2) : ℚ⟦X⟧)⁻¹ := by
    ext n
    rw [coeff_mk]
    rfl
  rw [e]
  linear_combination (1 + X - S) * hD

theorem OMA.a108630_Gc (n : ℕ) : 2 * a n + 2 * (if 1 ≤ n then a (n - 1) else 0) + 2 * (if 2 ≤ n then a (n - 2) else 0)
    = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - coeff n S := by
  have h := congrArg (coeff n) OMA.a108630_G
  have e : PowerSeries.mk a * (2 * (1 + X + X ^ 2) : ℚ⟦X⟧) = C (2 : ℚ) * (PowerSeries.mk a * X ^ 0)
      + C (2 : ℚ) * (PowerSeries.mk a * X ^ 1) + C (2 : ℚ) * (PowerSeries.mk a * X ^ 2) := by
    simp only [map_ofNat]
    ring
  have e2 : (1 + X - S : ℚ⟦X⟧) = 1 * X ^ 0 + 1 * X ^ 1 - S := by ring
  rw [e, e2] at h
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk] at h
  have e3 : ∀ k : ℕ, (if k ≤ n then (if n - k = 0 then (1 : ℚ) else 0) else 0) = if n = k then 1 else 0 := by
    intro k
    split_ifs <;> first | rfl | omega
  simp only [e3, Nat.zero_le, if_true, Nat.sub_zero] at h
  linarith

theorem OMA.a108630_a0 : a 0 = (0 : ℚ) := by
  have h := OMA.a108630_Gc 0
  simp [OMA.a108630_s0] at h
  linarith

theorem OMA.a108630_a1 : a 1 = (1 : ℚ) := by
  have h := OMA.a108630_Gc 1
  simp [OMA.a108630_s1, OMA.a108630_a0] at h
  linarith

theorem OMA.a108630_a2 : a 2 = (1 : ℚ) := by
  have h := OMA.a108630_Gc 2
  simp [OMA.a108630_s2, OMA.a108630_a0, OMA.a108630_a1] at h
  linarith

theorem OMA.a108630_a3 : a 3 = (2 : ℚ) := by
  have h := OMA.a108630_Gc 3
  simp [OMA.a108630_s3, OMA.a108630_a1, OMA.a108630_a2] at h
  linarith

theorem OMA.a108630_a4 : a 4 = (6 : ℚ) := by
  have h := OMA.a108630_Gc 4
  simp [OMA.a108630_s4, OMA.a108630_a2, OMA.a108630_a3] at h
  linarith

theorem OMA.a108630_a5 : a 5 = (17 : ℚ) := by
  have h := OMA.a108630_Gc 5
  simp [OMA.a108630_s5, OMA.a108630_a3, OMA.a108630_a4] at h
  linarith

theorem OMA.a108630_a6 : a 6 = (54 : ℚ) := by
  have h := OMA.a108630_Gc 6
  simp [OMA.a108630_s6, OMA.a108630_a4, OMA.a108630_a5] at h
  linarith

theorem OMA.a108630_a7 : a 7 = (178 : ℚ) := by
  have h := OMA.a108630_Gc 7
  simp [OMA.a108630_s7, OMA.a108630_a5, OMA.a108630_a6] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108630.main) := by
  intro h
  have h7 := h 7 (by norm_num)
  simp only [show 7 - 1 = 6 from rfl, show 7 - 2 = 5 from rfl, show 7 - 3 = 4 from rfl, show 7 - 4 = 3 from rfl,
    show 7 - 5 = 2 from rfl, show 7 - 6 = 1 from rfl, OMA.a108630_a7, OMA.a108630_a6, OMA.a108630_a5, OMA.a108630_a4,
    OMA.a108630_a3, OMA.a108630_a2, OMA.a108630_a1] at h7
  norm_num at h7
