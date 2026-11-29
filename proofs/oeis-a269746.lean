import OMAStatements.S_oeis_a269746
import Mathlib

open OMA.S_oeis_a269746

/-- For `n = 2` the triangle has three cells, lying on the three vertical lines `2, 3, 1`. -/
theorem OMA.a269746_tri (T : Finset ℕ) :
    triOnes 2 T = (if 2 ∈ T then 1 else 0) + ((if 3 ∈ T then 1 else 0) + (if 1 ∈ T then 1 else 0)) := by
  unfold triOnes
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have v0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  simp only [v0, v1, diagIdx]
  by_cases h1 : 1 ∈ T <;> by_cases h2 : 2 ∈ T <;> by_cases h3 : 3 ∈ T <;>
    simp [h1, h2, h3]

/-- `{1, 3}` is an optimal solution of the triangle problem for `n = 2`. -/
theorem OMA.a269746_opt : IsOptTri 2 {1, 3} := by
  refine ⟨by decide, ?_, ?_⟩
  · intro r c d hd hlt h
    have hr : r = 0 := by omega
    have hc : c = 0 := by omega
    subst hr hc
    have h0 := h.1
    simp [diagIdx] at h0
  · intro T _ hT
    rw [OMA.a269746_tri, OMA.a269746_tri]
    by_cases h1 : 1 ∈ T <;> by_cases h2 : 2 ∈ T <;> by_cases h3 : 3 ∈ T <;>
      simp [h1, h2, h3]
    exact hT 0 0 1 (by norm_num) (by norm_num)
      ⟨by simpa [diagIdx] using h2, by simpa [diagIdx] using h1, by simpa [diagIdx] using h3⟩

/-- `{1, 2}` has no subsquare for `n = 2`. -/
theorem OMA.a269746_sq : HasNoSubsquare 2 {1, 2} := by
  intro r c d hd h1 h2 h
  have hr : r = 0 := by omega
  have hc : c = 0 := by omega
  have hd1 : d = 1 := by omega
  subst hr hc hd1
  have h0 := h.2.2.1
  simp [diagIdx] at h0

/-- The statement fails at `n = 2`: `S = {1, 3}` is optimal for the triangle (2 ones, the maximum),
but not for the square, where it gives 2 ones while `{1, 2}` gives 3. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746.main) := by
  intro h
  have hs := (h 2 (by norm_num) {1, 3}).mp OMA.a269746_opt
  have hle := hs.2.2 {1, 2} (by decide) OMA.a269746_sq
  have e1 : sqOnes 2 {1, 2} = 3 := by decide
  have e2 : sqOnes 2 {1, 3} = 2 := by decide
  omega
