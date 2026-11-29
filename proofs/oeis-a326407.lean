import OMAStatements.S_oeis_a326407
import Mathlib

open OMA.S_oeis_a326407 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326407.main := by
  first
    | exact fun _ _ => rfl
    | exact fun _ => rfl
    | rfl
    | (intros; rfl)
    | decide
    | (intros; omega)
    | (intros; norm_num)
    | (intros; simp_all)
    | (intros; simp_all [a, terms])
    | (intros; simp [a, terms]; omega)
    | (intros; norm_num [a, terms])
    | (intro n h1; interval_cases n <;> decide)
    | (intro n h1 h2; interval_cases n <;> decide)
    | (intro n h1; interval_cases n <;> simp_all [a, terms])
    | (intro n h1 h2; interval_cases n <;> simp_all [a, terms])
    | (unfold a terms; decide)
    | (intros; unfold a terms; split_ifs <;> omega)
    | tauto
    | aesop
