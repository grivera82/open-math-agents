import OMAStatements.S_oeis_a352337
import Mathlib

open OMA.S_oeis_a352337

/-- Take the first iterate equal to `1`; the iterate just before it is `≠ 1`, positive, and
solves `2x - σ(x) = 1`, so by hypothesis it is a power of two with positive exponent. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a352337.main := by
  classical
  intro H m hm ⟨j, hj, hA⟩
  have hex : ∃ j, 1 ≤ j ∧ A m j = 1 := ⟨j, hj, hA⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set j0 := Nat.find hex with hj0
  have hj2 : 2 ≤ j0 := by
    by_contra hc
    have : j0 = 1 := by omega
    rw [this] at h2
    simp [A] at h2
    omega
  have hstep : A m j0 = step (A m (j0 - 1)) := by
    unfold A
    rw [show j0 - 1 = (j0 - 1 - 1) + 1 by omega, Function.iterate_succ_apply',
      show j0 - 1 - 1 + 1 - 1 = j0 - 1 - 1 by omega]
  have hne : A m (j0 - 1) ≠ 1 := fun h =>
    Nat.find_min hex (show j0 - 1 < j0 by omega) ⟨by omega, h⟩
  have hpos : 0 < A m (j0 - 1) := by
    rcases Nat.eq_zero_or_pos (A m (j0 - 1)) with h0 | h0
    · rw [hstep, h0] at h2
      simp [step] at h2
    · exact h0
  obtain ⟨r, hr⟩ := H _ hpos (by
    have := hstep.symm.trans h2
    exact this)
  refine ⟨j0 - 1, r, by omega, ?_, hr⟩
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · rw [h0, pow_zero] at hr
    exact absurd hr hne
  · exact h0
