import OMAStatements.S_oeis_a239126
import Mathlib

open OMA.S_oeis_a239126

theorem OMA.a239126_iff : ∀ n m : ℕ, followsUD n m ↔ 2 ^ (n + 1) ∣ m + 1 := by
  intro n
  induction n with
  | zero =>
    intro m
    show m % 2 = 1 ↔ 2 ^ (0 + 1) ∣ m + 1
    rw [show (2 : ℕ) ^ (0 + 1) = 2 from rfl]
    omega
  | succ n ih =>
    intro m
    show (m % 2 = 1 ∧ followsUD n ((3 * m + 1) / 2)) ↔ 2 ^ (n + 1 + 1) ∣ m + 1
    rw [ih]
    constructor
    · rintro ⟨h1, k, hk⟩
      have h3 : 3 * (m + 1) = 2 * (2 ^ (n + 1) * k) := by
        generalize 2 ^ (n + 1) * k = t at hk
        omega
      have hd : 2 ^ (n + 1 + 1) ∣ 3 * (m + 1) := ⟨k, by rw [h3]; ring⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 2 3)) hd
    · rintro ⟨k, hk⟩
      have h2 : m + 1 = 2 * (2 ^ (n + 1) * k) := by rw [hk]; ring
      refine ⟨by omega, 3 * k, ?_⟩
      have e : 2 ^ (n + 1) * (3 * k) = 3 * (2 ^ (n + 1) * k) := by ring
      rw [e]
      generalize 2 ^ (n + 1) * k = t at h2
      omega

theorem OMA.a239126_odd (k x : ℕ) (h : x % 2 = 1) : ups (k + 1) x = 1 + ups k (3 * x + 1) := by
  show (if x % 2 = 1 then 1 + ups k (3 * x + 1) else ups k (x / 2)) = _
  rw [if_pos h]

theorem OMA.a239126_even (k x : ℕ) (h : ¬ x % 2 = 1) : ups (k + 1) x = ups k (x / 2) := by
  show (if x % 2 = 1 then 1 + ups k (3 * x + 1) else ups k (x / 2)) = _
  rw [if_neg h]

theorem OMA.a239126_le : ∀ k x : ℕ, ups k x ≤ (k + 1) / 2 ∧ (x % 2 = 0 → ups k x ≤ k / 2) := by
  intro k
  induction k with
  | zero =>
    intro x
    have e : ups 0 x = 0 := rfl
    rw [e]
    exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    intro x
    by_cases hx : x % 2 = 1
    · have h := (ih (3 * x + 1)).2 (by omega)
      rw [OMA.a239126_odd k x hx]
      exact ⟨by omega, fun h0 => by omega⟩
    · have h := (ih (x / 2)).1
      rw [OMA.a239126_even k x hx]
      exact ⟨by omega, fun _ => by omega⟩

theorem OMA.a239126_eq : ∀ n m : ℕ, followsUD n m → ups (2 * n) m = n := by
  intro n
  induction n with
  | zero => intro m _; rfl
  | succ n ih =>
    intro m h
    have h' : m % 2 = 1 ∧ followsUD n ((3 * m + 1) / 2) := h
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by ring, OMA.a239126_odd _ _ h'.1,
      OMA.a239126_even _ _ (by omega), ih _ h'.2]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a239126.main := by
  intro n _ m
  refine ⟨?_, fun h => ⟨OMA.a239126_eq n m h, fun x => ?_⟩⟩
  · rw [OMA.a239126_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp at hk
      · exact h0
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩
  · have h := (OMA.a239126_le (2 * n) x).1
    omega
