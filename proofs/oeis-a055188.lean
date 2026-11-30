import OMAStatements.S_oeis_a055188
import Mathlib

open OMA.S_oeis_a055188

/-- Every written number is positive: the seed is `2`, and each segment only writes counts of
numbers already present (which are positive) and those numbers themselves. -/
theorem OMA.a055188_pos : ∀ n : ℕ, ∀ y ∈ written n, 0 < y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    simp [written] at hy
    omega
  | succ n ih =>
    intro y hy
    rw [written, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ih y hy
    · unfold nextSegment at hy
      rw [List.mem_flatMap] at hy
      obtain ⟨x, hx, hy⟩ := hy
      have hx' : x ∈ written n := List.mem_eraseDups.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact List.count_pos_iff.mpr hx'
      · exact ih _ hx'

/-- The statement fails at `x = 0`: `0` is never written. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055188.main) := by
  intro h
  obtain ⟨n, hn⟩ := h 0
  exact (lt_irrefl 0) (OMA.a055188_pos n 0 hn)
