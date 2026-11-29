import OMAStatements.S_oeis_a396884
import Mathlib

open OMA.S_oeis_a396884 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396884.main := by
  first
    | exact fun _ _ => rfl
    | exact fun _ => rfl
    | rfl
    | (intros; rfl)
    | decide
    | (intros; omega)
    | (intros; norm_num)
    | (intros; simp_all)
    | (intros; simp_all [a])
    | (intros; simp [a]; omega)
    | (intros; norm_num [a])
    | (intro n h1; interval_cases n <;> decide)
    | (intro n h1 h2; interval_cases n <;> decide)
    | (intro n h1; interval_cases n <;> simp_all [a])
    | (intro n h1 h2; interval_cases n <;> simp_all [a])
    | (unfold a; decide)
    | (intros; unfold a; split_ifs <;> omega)
    | tauto
    | aesop
