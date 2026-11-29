import OMAStatements.S_oeis_a229795
import Mathlib

open OMA.S_oeis_a229795

/-- Extension of the increasing enumeration of `S` to a strictly monotone map `ℕ → ℕ`. -/
def OMA.a229795_ext (S : Finset ℕ) : ℕ → ℕ := fun i =>
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else S.sup id + 1 + i

theorem OMA.a229795_ext_strictMono (S : Finset ℕ) : StrictMono (OMA.a229795_ext S) := by
  intro a b hab
  unfold OMA.a229795_ext
  by_cases ha : a < S.card
  · by_cases hb : b < S.card
    · rw [dif_pos ha, dif_pos hb]
      exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
    · rw [dif_pos ha, dif_neg hb]
      have h1 : id (S.orderEmbOfFin rfl ⟨a, ha⟩) ≤ S.sup id :=
        Finset.le_sup (f := id) (S.orderEmbOfFin_mem rfl ⟨a, ha⟩)
      simp only [id] at h1
      omega
  · have hb : ¬ b < S.card := by omega
    rw [dif_neg ha, dif_neg hb]
    omega

/-- Number of surjective patterns `Fin k → Fin j` satisfying `P`. -/
def OMA.a229795_t {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P] (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin j)).filter
    (fun y => P (fun i => (y i : ℕ)) ∧ Finset.univ.image y = Finset.univ)).card

theorem OMA.a229795_fiber {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ g : ℕ → ℕ, StrictMono g → ∀ x : Fin k → ℕ, P (fun i => g (x i)) ↔ P x)
    (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    ((Finset.univ : Finset (Fin k → Fin N)).filter
      (fun x => P (fun i => (x i : ℕ)) ∧ Finset.univ.image (fun i => (x i : ℕ)) = S)).card =
    OMA.a229795_t P S.card := by
  unfold OMA.a229795_t
  symm
  apply Finset.card_bij (fun y _ => fun i =>
    (⟨S.orderEmbOfFin rfl (y i), Finset.mem_range.mp (hS (S.orderEmbOfFin_mem rfl (y i)))⟩ : Fin N))
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨-, hPy, hsurj⟩ := hy
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h1 := hP (OMA.a229795_ext S) (OMA.a229795_ext_strictMono S) (fun i => (y i : ℕ))
      have h2 : (fun i => OMA.a229795_ext S ((y i : ℕ))) = (fun i => ((S.orderEmbOfFin rfl (y i)) : ℕ)) := by
        funext i
        unfold OMA.a229795_ext
        rw [dif_pos (y i).isLt]
      rw [h2] at h1
      exact h1.mpr hPy
    · ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact S.orderEmbOfFin_mem rfl (y i)
      · intro hv
        have hv' : v ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        obtain ⟨a, rfl⟩ := hv'
        have ha : a ∈ Finset.univ.image y := by rw [hsurj]; exact Finset.mem_univ a
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    have h1 := congrArg Fin.val (congrFun h i)
    exact (S.orderEmbOfFin rfl).injective h1
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hPx, himg⟩ := hx
    have hex : ∀ i, ∃ a : Fin S.card, S.orderEmbOfFin rfl a = (x i : ℕ) := by
      intro i
      have h1 : (x i : ℕ) ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have h2 : (x i : ℕ) ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hex
    refine ⟨y, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h1 := hP (OMA.a229795_ext S) (OMA.a229795_ext_strictMono S) (fun i => (y i : ℕ))
        have h2 : (fun i => OMA.a229795_ext S ((y i : ℕ))) = (fun i => (x i : ℕ)) := by
          funext i
          unfold OMA.a229795_ext
          rw [dif_pos (y i).isLt]
          exact hy i
        rw [h2] at h1
        exact h1.mp hPx
      · ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        have ha : S.orderEmbOfFin rfl a ∈ Finset.univ.image (fun i => (x i : ℕ)) := by
          rw [himg]; exact S.orderEmbOfFin_mem rfl a
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha
        refine ⟨i, ?_⟩
        apply (S.orderEmbOfFin rfl).injective
        rw [hy i]; exact hi
    · funext i
      apply Fin.ext
      exact hy i

theorem OMA.a229795_tzero {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P] (j : ℕ) (hj : k < j) :
    OMA.a229795_t P j = 0 := by
  unfold OMA.a229795_t
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨-, h⟩
  have h1 : (Finset.univ.image y).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
  rw [h, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  omega

/-- The number of `x : Fin k → Fin N` satisfying an order-invariant condition is a combination of
the binomial coefficients `N.choose m`, `m ≤ k`, with coefficients independent of `N`. -/
theorem OMA.a229795_poly {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ g : ℕ → ℕ, StrictMono g → ∀ x : Fin k → ℕ, P (fun i => g (x i)) ↔ P x) :
    ∃ t : ℕ → ℕ, ∀ N : ℕ,
      ((Finset.univ : Finset (Fin k → Fin N)).filter (fun x => P (fun i => (x i : ℕ)))).card =
        ∑ m ∈ Finset.range (k + 1), N.choose m * t m := by
  refine ⟨OMA.a229795_t P, ?_⟩
  intro N
  have h1 : ((Finset.univ : Finset (Fin k → Fin N)).filter (fun x => P (fun i => (x i : ℕ)))).card
      = ∑ S ∈ (Finset.range N).powerset,
        (((Finset.univ : Finset (Fin k → Fin N)).filter (fun x => P (fun i => (x i : ℕ)))).filter
          (fun x => Finset.univ.image (fun i => (x i : ℕ)) = S)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x _
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (x i).isLt
  rw [h1]
  have h2 : ∀ S ∈ (Finset.range N).powerset,
      (((Finset.univ : Finset (Fin k → Fin N)).filter (fun x => P (fun i => (x i : ℕ)))).filter
          (fun x => Finset.univ.image (fun i => (x i : ℕ)) = S)).card =
      OMA.a229795_t P S.card := by
    intro S hS
    rw [Finset.filter_filter]
    exact OMA.a229795_fiber P hP N S (Finset.mem_powerset.mp hS)
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card (OMA.a229795_t P), Finset.card_range]
  simp only [smul_eq_mul]
  rcases Nat.lt_or_ge N k with h | h
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm
    have hm' : N < m := by
      have := Finset.mem_range.not.mp hm
      omega
    rw [Nat.choose_eq_zero_of_lt hm', zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm
    have hm' : k < m := by
      have := Finset.mem_range.not.mp hm
      omega
    rw [OMA.a229795_tzero P m hm', mul_zero]

/-- The condition on the four entries, read row by row. -/
def OMA.a229795_good (y : Fin 4 → ℕ) : Prop :=
  (y 0 < y 2 ∨ (y 0 = y 2 ∧ y 1 ≤ y 3)) ∧ (y 0 < y 1 ∨ (y 0 = y 1 ∧ y 2 ≤ y 3))

instance : DecidablePred OMA.a229795_good := fun y => by
  unfold OMA.a229795_good
  infer_instance

theorem OMA.a229795_inv : ∀ g : ℕ → ℕ, StrictMono g → ∀ x : Fin 4 → ℕ,
    OMA.a229795_good (fun i => g (x i)) ↔ OMA.a229795_good x := by
  intro g hg x
  unfold OMA.a229795_good
  simp only [hg.lt_iff_lt, hg.le_iff_le, hg.injective.eq_iff]

def OMA.a229795_E (α : Type) : (Fin 2 → Fin 2 → α) ≃ (Fin 4 → α) where
  toFun f := ![f 0 0, f 0 1, f 1 0, f 1 1]
  invFun y := ![![y 0, y 1], ![y 2, y 3]]
  left_inv f := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv y := by
    funext i
    fin_cases i <;> rfl

theorem OMA.a229795_bridge (n : ℕ) : a n =
    ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card := by
  unfold a
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (OMA.a229795_E (Fin (n + 1))) _ _ (fun f => ?_)
  apply if_congr _ rfl rfl
  simp only [lexLE, Fin.ext_iff]
  exact Iff.rfl

def OMA.a229795_e (α : Type) : (Fin 4 → α) ≃ α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem OMA.a229795_cnt (N : ℕ) : ((Finset.univ : Finset (Fin 4 → Fin N)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card =
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      (if ((a : ℕ) < (c : ℕ) ∨ ((a : ℕ) = (c : ℕ) ∧ (b : ℕ) ≤ (d : ℕ))) ∧ ((a : ℕ) < (b : ℕ) ∨ ((a : ℕ) = (b : ℕ) ∧ (c : ℕ) ≤ (d : ℕ))) then 1 else 0) := by
  rw [Finset.card_filter, ← Fintype.sum_equiv (OMA.a229795_e (Fin N)).symm
    (fun p => if ((p.1 : ℕ) < (p.2.2.1 : ℕ) ∨ ((p.1 : ℕ) = (p.2.2.1 : ℕ) ∧ (p.2.1 : ℕ) ≤ (p.2.2.2 : ℕ))) ∧ ((p.1 : ℕ) < (p.2.1 : ℕ) ∨ ((p.1 : ℕ) = (p.2.1 : ℕ) ∧ (p.2.2.1 : ℕ) ≤ (p.2.2.2 : ℕ))) then 1 else 0)
    (fun x => if OMA.a229795_good (fun i => (x i : ℕ)) then 1 else 0) (fun p => if_congr Iff.rfl rfl rfl)]
  simp only [Fintype.sum_prod_type]

set_option maxRecDepth 1000000 in
theorem OMA.a229795_c0 : ((Finset.univ : Finset (Fin 4 → Fin 0)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card = 0 := by
  rw [OMA.a229795_cnt]
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a229795_c1 : ((Finset.univ : Finset (Fin 4 → Fin 1)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card = 1 := by
  rw [OMA.a229795_cnt]
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a229795_c2 : ((Finset.univ : Finset (Fin 4 → Fin 2)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card = 7 := by
  rw [OMA.a229795_cnt]
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a229795_c3 : ((Finset.univ : Finset (Fin 4 → Fin 3)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card = 29 := by
  rw [OMA.a229795_cnt]
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a229795_c4 : ((Finset.univ : Finset (Fin 4 → Fin 4)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card = 86 := by
  rw [OMA.a229795_cnt]
  decide +kernel

theorem OMA.a229795_closed : ∀ N : ℕ, ((Finset.univ : Finset (Fin 4 → Fin N)).filter (fun x => OMA.a229795_good (fun i => (x i : ℕ)))).card =
    N.choose 0 * 0 + N.choose 1 * 1 + N.choose 2 * 5 + N.choose 3 * 11 + N.choose 4 * 8 := by
  obtain ⟨t, ht⟩ := OMA.a229795_poly OMA.a229795_good OMA.a229795_inv
  have e0 := ht 0
  have e1 := ht 1
  have e2 := ht 2
  have e3 := ht 3
  have e4 := ht 4
  rw [OMA.a229795_c0] at e0
  rw [OMA.a229795_c1] at e1
  rw [OMA.a229795_c2] at e2
  rw [OMA.a229795_c3] at e3
  rw [OMA.a229795_c4] at e4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e0 e1 e2 e3 e4
  norm_num [Nat.choose] at e0 e1 e2 e3 e4
  have t0 : t 0 = 0 := by omega
  have t1 : t 1 = 1 := by omega
  have t2 : t 2 = 5 := by omega
  have t3 : t 3 = 11 := by omega
  have t4 : t 4 = 8 := by omega
  intro N
  rw [ht N]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0, t1, t2, t3, t4]
  ring

theorem OMA.a229795_Rk (m k : ℕ) : ((k : ℚ) + 1) * (m.choose (k + 1) : ℚ) = ((m : ℚ) - k) * (m.choose k : ℚ) := by
  have h := Nat.add_one_mul_choose_eq m k
  have h2 := Nat.choose_succ_succ m k
  have h1 : (((m + 1) * m.choose k : ℕ) : ℚ) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℚ) := by rw [h]
  have h3 : (((m + 1).choose (k + 1) : ℕ) : ℚ) = ((m.choose k + m.choose (k + 1) : ℕ) : ℚ) := by rw [h2]
  push_cast at h1 h3
  rw [h3] at h1
  linear_combination -h1

theorem OMA.a229795_q (n : ℕ) : (a n : ℚ) = ((1 / 3) * (n : ℚ) ^ 4 + (7 / 6) * (n : ℚ) ^ 3 + (13 / 6) * (n : ℚ) ^ 2 + (7 / 3) * (n : ℚ) + 1) := by
  have h : a n = (n + 1).choose 0 * 0 + (n + 1).choose 1 * 1 + (n + 1).choose 2 * 5 + (n + 1).choose 3 * 11 + (n + 1).choose 4 * 8 := by
    rw [OMA.a229795_bridge]
    exact OMA.a229795_closed (n + 1)
  have r0 := OMA.a229795_Rk (n + 1) 0
  have r1 := OMA.a229795_Rk (n + 1) 1
  have r2 := OMA.a229795_Rk (n + 1) 2
  have r3 := OMA.a229795_Rk (n + 1) 3
  rw [h]
  simp only [Nat.choose_zero_right, zero_add] at r0 r1 r2 r3 ⊢
  push_cast at r0 r1 r2 r3 ⊢
  linear_combination ((1 / 3) * (n : ℚ) ^ 3 + (5 / 6) * (n : ℚ) ^ 2 + (4 / 3) * (n : ℚ) + 1) * r0 + ((1 / 3) * (n : ℚ) ^ 2 + (5 / 6) * (n : ℚ) + (4 / 3)) * r1 + ((2 / 3) * (n : ℚ) + (7 / 3)) * r2 + (2) * r3

theorem OMA.a229795_rec (m : ℕ) : (a (m + 5) : ℤ) = 5 * (a (m + 4) : ℤ) - 10 * (a (m + 3) : ℤ) + 10 * (a (m + 2) : ℤ) - 5 * (a (m + 1) : ℤ) + (a m : ℤ) := by
  have h : (((a (m + 5) : ℕ) : ℤ) : ℚ) = ((5 * (a (m + 4) : ℤ) - 10 * (a (m + 3) : ℤ) + 10 * (a (m + 2) : ℤ) - 5 * (a (m + 1) : ℤ) + (a m : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [OMA.a229795_q (m + 5), OMA.a229795_q (m + 4), OMA.a229795_q (m + 3), OMA.a229795_q (m + 2), OMA.a229795_q (m + 1), OMA.a229795_q m]
    push_cast
    ring
  exact_mod_cast h

theorem OMA.a229795_v1 : (a 1 : ℤ) = 7 := by
  have h := OMA.a229795_q 1
  norm_num at h
  exact_mod_cast h

theorem OMA.a229795_v2 : (a 2 : ℤ) = 29 := by
  have h := OMA.a229795_q 2
  norm_num at h
  exact_mod_cast h

theorem OMA.a229795_v3 : (a 3 : ℤ) = 86 := by
  have h := OMA.a229795_q 3
  norm_num at h
  exact_mod_cast h

theorem OMA.a229795_v4 : (a 4 : ℤ) = 205 := by
  have h := OMA.a229795_q 4
  norm_num at h
  exact_mod_cast h

theorem OMA.a229795_v5 : (a 5 : ℤ) = 421 := by
  have h := OMA.a229795_q 5
  norm_num at h
  exact_mod_cast h

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a229795.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m + 0 by omega]
    exact OMA.a229795_rec m
  · have e1 : ((1 - X) ^ 5 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) : ℤ⟦X⟧) =
        C (1 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * X ^ 0) - C (5 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * X ^ 1) + C (10 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * X ^ 2) - C (10 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * X ^ 3) + C (5 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * X ^ 4) - C (1 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * X ^ 5) := by
      simp only [map_ofNat, map_one]
      ring
    have e2 : (X * (7 - 6 * X + 11 * X ^ 2 - 5 * X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
        C (7 : ℤ) * ((1 : ℤ⟦X⟧) * X ^ 1) - C (6 : ℤ) * ((1 : ℤ⟦X⟧) * X ^ 2) + C (11 : ℤ) * ((1 : ℤ⟦X⟧) * X ^ 3) - C (5 : ℤ) * ((1 : ℤ⟦X⟧) * X ^ 4) + C (1 : ℤ) * ((1 : ℤ⟦X⟧) * X ^ 5) := by
      simp only [map_ofNat, map_one]
      ring
    rw [e1, e2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [OMA.a229795_v1, OMA.a229795_v2, OMA.a229795_v3, OMA.a229795_v4, OMA.a229795_v5]
    | 1 => simp [OMA.a229795_v1, OMA.a229795_v2, OMA.a229795_v3, OMA.a229795_v4, OMA.a229795_v5]
    | 2 => simp [OMA.a229795_v1, OMA.a229795_v2, OMA.a229795_v3, OMA.a229795_v4, OMA.a229795_v5]
    | 3 => simp [OMA.a229795_v1, OMA.a229795_v2, OMA.a229795_v3, OMA.a229795_v4, OMA.a229795_v5]
    | 4 => simp [OMA.a229795_v1, OMA.a229795_v2, OMA.a229795_v3, OMA.a229795_v4, OMA.a229795_v5]
    | 5 => simp [OMA.a229795_v1, OMA.a229795_v2, OMA.a229795_v3, OMA.a229795_v4, OMA.a229795_v5]
    | (m + 6) =>
      have s1 : m + 6 - 1 = m + 5 := by omega
      have s2 : m + 6 - 2 = m + 4 := by omega
      have s3 : m + 6 - 3 = m + 3 := by omega
      have s4 : m + 6 - 4 = m + 2 := by omega
      have s5 : m + 6 - 5 = m + 1 := by omega
      have c0 : (0 : ℕ) ≤ m + 6 := by omega
      have c1 : (1 : ℕ) ≤ m + 6 := by omega
      have c2 : (2 : ℕ) ≤ m + 6 := by omega
      have c3 : (3 : ℕ) ≤ m + 6 := by omega
      have c4 : (4 : ℕ) ≤ m + 6 := by omega
      have c5 : (5 : ℕ) ≤ m + 6 := by omega
      have c6 : (6 : ℕ) ≤ m + 6 := by omega
      have z0 : ¬ (m + 6 = 0) := by omega
      have z1 : ¬ (m + 5 = 0) := by omega
      have z2 : ¬ (m + 4 = 0) := by omega
      have z3 : ¬ (m + 3 = 0) := by omega
      have z4 : ¬ (m + 2 = 0) := by omega
      have z5 : ¬ (m + 1 = 0) := by omega
      have hr := OMA.a229795_rec (m + 1)
      rw [show m + 1 + 5 = m + 6 by ring, show m + 1 + 4 = m + 5 by ring, show m + 1 + 3 = m + 4 by ring, show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at hr
      simp only [s1, s2, s3, s4, s5, c0, c1, c2, c3, c4, c5, c6, z0, z1, z2, z3, z4, z5, if_true, if_false, Nat.sub_zero]
      simp
      linarith
