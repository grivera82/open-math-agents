import OMAStatements.S_oeis_a388269
import Mathlib

open OMA.S_oeis_a388269

theorem OMA.a388269_le (k : ℕ) : ArithmeticFunction.sigma 1 k ≤ (Nat.divisors k).card * k := by
  rw [ArithmeticFunction.sigma_one_apply]
  calc ∑ d ∈ k.divisors, d ≤ ∑ _d ∈ k.divisors, k := Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- If `σ(k)/k = τ(k)/H` with `H` a positive integer, the numerator of `σ(k)/k` is at most `τ(k)`. -/
theorem OMA.a388269_key (k H : ℕ) (hk : 0 < k) (hH : 0 < H)
    (h : (ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ) = ((Nat.divisors k).card : ℚ) / (H : ℚ)) :
    ((Nat.divisors k).card : ℤ) ≥ ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num := by
  have hτ : 0 < (Nat.divisors k).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩
  rw [h, show ((Nat.divisors k).card : ℚ) / (H : ℚ) =
      Rat.divInt ((Nat.divisors k).card : ℤ) (H : ℤ) by rw [Rat.divInt_eq_div]; push_cast; rfl]
  exact Int.le_of_dvd (by exact_mod_cast hτ) (Rat.num_dvd _ (by exact_mod_cast hH.ne'))

theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  refine ⟨fun k ⟨hk, hd⟩ hodd => ⟨hodd, ?_⟩, fun k ⟨hk, hd⟩ hodd => ⟨hodd, ?_⟩⟩
  · obtain ⟨H, hH⟩ := hd
    have hτ : 0 < (Nat.divisors k).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩
    have hH0 : 0 < H := by
      rcases Nat.eq_zero_or_pos H with h0 | h0
      · rw [h0, mul_zero] at hH
        have := Nat.mul_pos hk hτ
        omega
      · exact h0
    apply OMA.a388269_key k H hk hH0
    have hs : 0 < ArithmeticFunction.sigma 1 k := by
      have := Nat.mul_pos hk hτ
      rw [hH] at this
      exact Nat.pos_of_mul_pos_right this
    rw [div_eq_div_iff (by exact_mod_cast hk.ne') (by exact_mod_cast hH0.ne')]
    have := congrArg (fun x : ℕ => (x : ℚ)) hH
    push_cast at this
    linarith
  · obtain ⟨m, hm⟩ := hd
    have hm' : (ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ) = ((m : ℕ) : ℚ) := by
      rw [hm]
      push_cast
      field_simp
    rw [hm', Rat.num_natCast]
    have hle := OMA.a388269_le k
    rw [hm, mul_comm] at hle
    have := Nat.le_of_mul_le_mul_right hle hk
    exact_mod_cast this
