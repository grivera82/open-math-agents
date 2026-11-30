import OMAStatements.S_oeis_a299409
import Mathlib

open OMA.S_oeis_a299409

theorem OMA.a299409_a0 : a 0 = 1 := by
  show leastNew ∅ = 1
  unfold leastNew
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by simp⟩, fun m hm h => ?_⟩
  omega

/-- The first lower bound fails at `n = 0`: `17·0 − 11 − 4·a(0) = −15 < 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299409.main) := by
  intro h
  have := (h 0).1.1
  rw [OMA.a299409_a0] at this
  norm_num at this
