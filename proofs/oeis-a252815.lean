import OMAStatements.S_oeis_a252815
import Mathlib

open OMA.S_oeis_a252815 PowerSeries

set_option maxRecDepth 100000 in
theorem OMA.a252815_nil : (transition - 1) ^ 7 = 0 := by decide +kernel

theorem OMA.a252815_comm (k : ℕ) : (transition - 1) ^ k * transition = transition * (transition - 1) ^ k :=
  ((Commute.sub_left (Commute.refl transition) (Commute.one_left transition)).pow_left k).eq

/-- Row sums of `T ^ n * (T - 1) ^ k` over the four starting rows. -/
def OMA.a252815_f (k n : ℕ) : ℤ :=
  ∑ i : Fin 4, ∑ row : Row, (transition ^ n * (transition - 1) ^ k) (firstRow i) row

theorem OMA.a252815_fs (k n : ℕ) :
    OMA.a252815_f (k + 1) n = OMA.a252815_f k (n + 1) - OMA.a252815_f k n := by
  unfold OMA.a252815_f
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro row _
  have e : transition ^ n * (transition - 1) ^ (k + 1) =
      transition ^ (n + 1) * (transition - 1) ^ k - transition ^ n * (transition - 1) ^ k := by
    calc transition ^ n * (transition - 1) ^ (k + 1)
        = transition ^ n * ((transition - 1) ^ k * transition - (transition - 1) ^ k) := by
          rw [pow_succ (transition - 1), mul_sub, mul_one]
      _ = transition ^ n * (transition * (transition - 1) ^ k) - transition ^ n * (transition - 1) ^ k := by
          rw [OMA.a252815_comm, mul_sub]
      _ = transition ^ (n + 1) * (transition - 1) ^ k - transition ^ n * (transition - 1) ^ k := by
          rw [← mul_assoc, ← pow_succ]
  rw [e, Matrix.sub_apply]

theorem OMA.a252815_f0 (n : ℕ) : OMA.a252815_f 0 n = a (n + 1) := by
  unfold OMA.a252815_f
  simp only [pow_zero, mul_one]
  rfl

theorem OMA.a252815_f7 (n : ℕ) : OMA.a252815_f 7 n = 0 := by
  unfold OMA.a252815_f
  rw [OMA.a252815_nil, mul_zero]
  simp

theorem OMA.a252815_rec (m : ℕ) :
    a (m + 8) = 7 * a (m + 7) - 21 * a (m + 6) + 35 * a (m + 5) - 35 * a (m + 4) + 21 * a (m + 3) - 7 * a (m + 2) + a (m + 1) := by
  have h7 := OMA.a252815_f7 m
  have s6_0 := OMA.a252815_fs 6 m
  have s5_0 := OMA.a252815_fs 5 m
  have s5_1 := OMA.a252815_fs 5 (m + 1)
  have s4_0 := OMA.a252815_fs 4 m
  have s4_1 := OMA.a252815_fs 4 (m + 1)
  have s4_2 := OMA.a252815_fs 4 (m + 2)
  have s3_0 := OMA.a252815_fs 3 m
  have s3_1 := OMA.a252815_fs 3 (m + 1)
  have s3_2 := OMA.a252815_fs 3 (m + 2)
  have s3_3 := OMA.a252815_fs 3 (m + 3)
  have s2_0 := OMA.a252815_fs 2 m
  have s2_1 := OMA.a252815_fs 2 (m + 1)
  have s2_2 := OMA.a252815_fs 2 (m + 2)
  have s2_3 := OMA.a252815_fs 2 (m + 3)
  have s2_4 := OMA.a252815_fs 2 (m + 4)
  have s1_0 := OMA.a252815_fs 1 m
  have s1_1 := OMA.a252815_fs 1 (m + 1)
  have s1_2 := OMA.a252815_fs 1 (m + 2)
  have s1_3 := OMA.a252815_fs 1 (m + 3)
  have s1_4 := OMA.a252815_fs 1 (m + 4)
  have s1_5 := OMA.a252815_fs 1 (m + 5)
  have s0_0 := OMA.a252815_fs 0 m
  have s0_1 := OMA.a252815_fs 0 (m + 1)
  have s0_2 := OMA.a252815_fs 0 (m + 2)
  have s0_3 := OMA.a252815_fs 0 (m + 3)
  have s0_4 := OMA.a252815_fs 0 (m + 4)
  have s0_5 := OMA.a252815_fs 0 (m + 5)
  have s0_6 := OMA.a252815_fs 0 (m + 6)
  have z0 := OMA.a252815_f0 m
  have z1 := OMA.a252815_f0 (m + 1)
  have z2 := OMA.a252815_f0 (m + 2)
  have z3 := OMA.a252815_f0 (m + 3)
  have z4 := OMA.a252815_f0 (m + 4)
  have z5 := OMA.a252815_f0 (m + 5)
  have z6 := OMA.a252815_f0 (m + 6)
  have z7 := OMA.a252815_f0 (m + 7)
  simp only [add_assoc, Nat.reduceAdd] at s6_0 s5_0 s5_1 s4_0 s4_1 s4_2 s3_0 s3_1 s3_2 s3_3 s2_0 s2_1 s2_2 s2_3 s2_4 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 z0 z1 z2 z3 z4 z5 z6 z7
  linarith

set_option maxRecDepth 100000 in
theorem OMA.a252815_v1 : a 1 = 4 := by decide +kernel

theorem OMA.a252815_v2 : a 2 = 17 := by decide +kernel

theorem OMA.a252815_v3 : a 3 = 63 := by decide +kernel

theorem OMA.a252815_v4 : a 4 = 187 := by decide +kernel

theorem OMA.a252815_v5 : a 5 = 468 := by decide +kernel

theorem OMA.a252815_v6 : a 6 = 1032 := by decide +kernel

theorem OMA.a252815_v7 : a 7 = 2067 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a252815.main := by
  refine ⟨?_, ?_⟩
  · have e1 : ((1 - X) ^ 7 : ℤ⟦X⟧) * mk a =
        mk a - (7 : ℤ⟦X⟧) * (mk a * X ^ 1) + (21 : ℤ⟦X⟧) * (mk a * X ^ 2) - (35 : ℤ⟦X⟧) * (mk a * X ^ 3) + (35 : ℤ⟦X⟧) * (mk a * X ^ 4) - (21 : ℤ⟦X⟧) * (mk a * X ^ 5) + (7 : ℤ⟦X⟧) * (mk a * X ^ 6) - mk a * X ^ 7 := by ring
    have e2 : (X * (4 - 11 * X + 28 * X ^ 2 - 37 * X ^ 3 + 27 * X ^ 4 - 11 * X ^ 5 + 2 * X ^ 6) : ℤ⟦X⟧) =
        (4 : ℤ⟦X⟧) * (1 * X ^ 1) - (11 : ℤ⟦X⟧) * (1 * X ^ 2) + (28 : ℤ⟦X⟧) * (1 * X ^ 3) - (37 : ℤ⟦X⟧) * (1 * X ^ 4) + (27 : ℤ⟦X⟧) * (1 * X ^ 5) - (11 : ℤ⟦X⟧) * (1 * X ^ 6) + (2 : ℤ⟦X⟧) * (1 * X ^ 7) := by ring
    have h2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := (map_ofNat C 2).symm
    have h4 : (4 : ℤ⟦X⟧) = C (4 : ℤ) := (map_ofNat C 4).symm
    have h7 : (7 : ℤ⟦X⟧) = C (7 : ℤ) := (map_ofNat C 7).symm
    have h11 : (11 : ℤ⟦X⟧) = C (11 : ℤ) := (map_ofNat C 11).symm
    have h21 : (21 : ℤ⟦X⟧) = C (21 : ℤ) := (map_ofNat C 21).symm
    have h27 : (27 : ℤ⟦X⟧) = C (27 : ℤ) := (map_ofNat C 27).symm
    have h28 : (28 : ℤ⟦X⟧) = C (28 : ℤ) := (map_ofNat C 28).symm
    have h35 : (35 : ℤ⟦X⟧) = C (35 : ℤ) := (map_ofNat C 35).symm
    have h37 : (37 : ℤ⟦X⟧) = C (37 : ℤ) := (map_ofNat C 37).symm
    rw [e1, e2, h2, h4, h7, h11, h21, h27, h28, h35, h37]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    have v0 : a 0 = 0 := rfl
    match n with
    | 0 => simp [v0, ]
    | 1 => simp [v0, OMA.a252815_v1]
    | 2 => simp [v0, OMA.a252815_v1, OMA.a252815_v2]
    | 3 => simp [v0, OMA.a252815_v1, OMA.a252815_v2, OMA.a252815_v3]
    | 4 => simp [v0, OMA.a252815_v1, OMA.a252815_v2, OMA.a252815_v3, OMA.a252815_v4]
    | 5 => simp [v0, OMA.a252815_v1, OMA.a252815_v2, OMA.a252815_v3, OMA.a252815_v4, OMA.a252815_v5]
    | 6 => simp [v0, OMA.a252815_v1, OMA.a252815_v2, OMA.a252815_v3, OMA.a252815_v4, OMA.a252815_v5, OMA.a252815_v6]
    | 7 => simp [v0, OMA.a252815_v1, OMA.a252815_v2, OMA.a252815_v3, OMA.a252815_v4, OMA.a252815_v5, OMA.a252815_v6, OMA.a252815_v7]
    | (m + 8) =>
      have h := OMA.a252815_rec m
      have c1 : (1 : ℕ) ≤ m + 8 := by omega
      have s1 : m + 8 - 1 = m + 7 := by omega
      have t1 : ¬ (m + 7 = 0) := by omega
      have c2 : (2 : ℕ) ≤ m + 8 := by omega
      have s2 : m + 8 - 2 = m + 6 := by omega
      have t2 : ¬ (m + 6 = 0) := by omega
      have c3 : (3 : ℕ) ≤ m + 8 := by omega
      have s3 : m + 8 - 3 = m + 5 := by omega
      have t3 : ¬ (m + 5 = 0) := by omega
      have c4 : (4 : ℕ) ≤ m + 8 := by omega
      have s4 : m + 8 - 4 = m + 4 := by omega
      have t4 : ¬ (m + 4 = 0) := by omega
      have c5 : (5 : ℕ) ≤ m + 8 := by omega
      have s5 : m + 8 - 5 = m + 3 := by omega
      have t5 : ¬ (m + 3 = 0) := by omega
      have c6 : (6 : ℕ) ≤ m + 8 := by omega
      have s6 : m + 8 - 6 = m + 2 := by omega
      have t6 : ¬ (m + 2 = 0) := by omega
      have c7 : (7 : ℕ) ≤ m + 8 := by omega
      have s7 : m + 8 - 7 = m + 1 := by omega
      have t7 : ¬ (m + 1 = 0) := by omega
      simp only [c1, s1, t1, c2, s2, t2, c3, s3, t3, c4, s4, t4, c5, s5, t5, c6, s6, t6, c7, s7, t7, if_true, if_false]
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h := OMA.a252815_rec m
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e3 : m + 8 - 3 = m + 5 := by omega
    have e4 : m + 8 - 4 = m + 4 := by omega
    have e5 : m + 8 - 5 = m + 3 := by omega
    have e6 : m + 8 - 6 = m + 2 := by omega
    have e7 : m + 8 - 7 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    exact h
