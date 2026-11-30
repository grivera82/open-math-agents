import OMAStatements.S_oeis_a260408
import Mathlib

open OMA.S_oeis_a260408

theorem OMA.a260408_prime {p : ℕ} (hp : p.Prime) : primeSum p = p ∧ inverseSum p = 1 := by
  simp [primeSum, inverseSum, hp.primeFactors, Nat.div_self hp.pos]

theorem OMA.a260408_sp (S : Finset ℕ) (h : ∀ r ∈ S, 2 ≤ r) : ∑ r ∈ S, r ≤ ∏ r ∈ S, r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha2 := h a (Finset.mem_insert_self a s)
    have ih' := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hP : 2 ≤ ∏ r ∈ s, r :=
        le_trans (h b (Finset.mem_insert_of_mem hb))
          (Nat.le_of_dvd (Finset.prod_pos (fun r hr => by
            have := h r (Finset.mem_insert_of_mem hr); omega)) (Finset.dvd_prod_of_mem _ hb))
      nlinarith

/-- For composite `n`, the sum of the distinct prime factors is at most `∑ n / p`. -/
theorem OMA.a260408_comp (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) : primeSum n ≤ inverseSum n := by
  have hpp : n.minFac.Prime := Nat.minFac_prime (by omega)
  set p := n.minFac with hpdef
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hpF : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩
  unfold primeSum inverseSum
  rw [← Finset.add_sum_erase _ _ hpF, ← Finset.add_sum_erase _ _ hpF]
  have hnp0 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos
  have hE : ∑ r ∈ n.primeFactors.erase p, r ≤ n / p := by
    refine le_trans (OMA.a260408_sp _ (fun r hr =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).two_le)) ?_
    apply Nat.le_of_dvd hnp0
    apply Nat.dvd_div_of_mul_dvd
    have hm := Finset.mul_prod_erase n.primeFactors (fun r => r) hpF
    rw [hm]
    exact Nat.prod_primeFactors_dvd n
  rcases (n.primeFactors.erase p).eq_empty_or_nonempty with hE0 | ⟨q, hq⟩
  · rw [hE0, Finset.sum_empty, Finset.sum_empty]
    have hne1 : n / p ≠ 1 := by
      intro h1
      have : n = p := by
        have := Nat.div_mul_cancel hpn
        rw [h1, one_mul] at this
        exact this.symm
      exact hnp (this ▸ hpp)
    have hr := Nat.minFac_prime hne1
    have hrd : (n / p).minFac ∣ n := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hpn)
    have hrp : (n / p).minFac = p := by
      by_contra hc
      have : (n / p).minFac ∈ n.primeFactors.erase p :=
        Finset.mem_erase.mpr ⟨hc, Nat.mem_primeFactors.mpr ⟨hr, hrd, by omega⟩⟩
      rw [hE0] at this
      exact absurd this (Finset.notMem_empty _)
    have : p ∣ n / p := by
      have h := Nat.minFac_dvd (n / p)
      rwa [hrp] at h
    have := Nat.le_of_dvd hnp0 this
    omega
  · have hqF := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hqq := Nat.prime_of_mem_primeFactors hqF
    have hqn := Nat.dvd_of_mem_primeFactors hqF
    have hnq0 : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hqq.pos
    have hpq : p ∣ n / q := by
      have h1 : p ∣ q * (n / q) := by rw [Nat.mul_div_cancel' hqn]; exact hpn
      rcases (Nat.Prime.dvd_mul hpp).mp h1 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hqq).mp h) (Ne.symm hqp)
      · exact h
    have h1 := Nat.le_of_dvd hnq0 hpq
    have h2 : n / q ≤ ∑ r ∈ n.primeFactors.erase p, n / r :=
      Finset.single_le_sum (f := fun r => n / r) (fun _ _ => Nat.zero_le _) hq
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a260408.main := by
  rintro x y ⟨hx1, hxy, hsum, hne⟩
  by_cases hx : x.Prime <;> by_cases hy : y.Prime
  · exfalso
    obtain ⟨a1, a2⟩ := OMA.a260408_prime hx
    obtain ⟨b1, b2⟩ := OMA.a260408_prime hy
    omega
  · simp [hx, hy]
  · simp [hx, hy]
  · exfalso
    have := OMA.a260408_comp x (by omega) hx
    have := OMA.a260408_comp y (by omega) hy
    omega
