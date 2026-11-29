import OMAStatements.S_oeis_a165540
import Mathlib

open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a165540_ode (S G : ℚ⟦X⟧)
    (r_S_0 : -1 + S ^ 2 + 4 * X = 0)
    (r_G_0 : 2 + 2 * G - 2 * S - 21 * X - 14 * X * G + 17 * X * S + 78 * X ^ 2 + 26 * X ^ 2 * G - 48 * X ^ 2 * S - 122 * X ^ 3 - 8 * X ^ 3 * G + 50 * X ^ 3 * S + 77 * X ^ 4 - 13 * X ^ 4 * S - 20 * X ^ 5 = 0)
    (hM : (64 * S ^ 3 - 1344 * X * S ^ 3 + 11904 * X ^ 2 * S ^ 3 - 57664 * X ^ 3 * S ^ 3 + 165504 * X ^ 4 * S ^ 3 - 284736 * X ^ 5 * S ^ 3 + 283456 * X ^ 6 * S ^ 3 - 151296 * X ^ 7 * S ^ 3 + 39936 * X ^ 8 * S ^ 3 - 4096 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) ≠ 0) :
    158592 * X * ((d⁄dX ℚ) G) + 555072 * X * G + 14681 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 2740826 * X ^ 2 * ((d⁄dX ℚ) G) - 8169958 * X ^ 2 * G - 563862 * X ^ 3 + 14681 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 13660300 * X ^ 3 * ((d⁄dX ℚ) G) + 26562024 * X ^ 3 * G + 6768780 * X ^ 4 - 888761 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 26431224 * X ^ 4 * ((d⁄dX ℚ) G) - 24791340 * X ^ 4 * G - 19419476 * X ^ 5 + 3270446 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 19354288 * X ^ 5 * ((d⁄dX ℚ) G) + 3637296 * X ^ 5 * G + 14661846 * X ^ 6 - 3817006 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 2939820 * X ^ 6 * ((d⁄dX ℚ) G) - 456300 * X ^ 7 + 1029912 * X ^ 7 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d4 : (d⁄dX ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C
  have d8 : (d⁄dX ℚ) (8 : ℚ⟦X⟧) = 0 := by
    rw [show (8 : ℚ⟦X⟧) = C (8 : ℚ) from (map_ofNat C 8).symm]; exact derivative_C
  have d13 : (d⁄dX ℚ) (13 : ℚ⟦X⟧) = 0 := by
    rw [show (13 : ℚ⟦X⟧) = C (13 : ℚ) from (map_ofNat C 13).symm]; exact derivative_C
  have d14 : (d⁄dX ℚ) (14 : ℚ⟦X⟧) = 0 := by
    rw [show (14 : ℚ⟦X⟧) = C (14 : ℚ) from (map_ofNat C 14).symm]; exact derivative_C
  have d17 : (d⁄dX ℚ) (17 : ℚ⟦X⟧) = 0 := by
    rw [show (17 : ℚ⟦X⟧) = C (17 : ℚ) from (map_ofNat C 17).symm]; exact derivative_C
  have d20 : (d⁄dX ℚ) (20 : ℚ⟦X⟧) = 0 := by
    rw [show (20 : ℚ⟦X⟧) = C (20 : ℚ) from (map_ofNat C 20).symm]; exact derivative_C
  have d21 : (d⁄dX ℚ) (21 : ℚ⟦X⟧) = 0 := by
    rw [show (21 : ℚ⟦X⟧) = C (21 : ℚ) from (map_ofNat C 21).symm]; exact derivative_C
  have d24 : (d⁄dX ℚ) (24 : ℚ⟦X⟧) = 0 := by
    rw [show (24 : ℚ⟦X⟧) = C (24 : ℚ) from (map_ofNat C 24).symm]; exact derivative_C
  have d26 : (d⁄dX ℚ) (26 : ℚ⟦X⟧) = 0 := by
    rw [show (26 : ℚ⟦X⟧) = C (26 : ℚ) from (map_ofNat C 26).symm]; exact derivative_C
  have d28 : (d⁄dX ℚ) (28 : ℚ⟦X⟧) = 0 := by
    rw [show (28 : ℚ⟦X⟧) = C (28 : ℚ) from (map_ofNat C 28).symm]; exact derivative_C
  have d34 : (d⁄dX ℚ) (34 : ℚ⟦X⟧) = 0 := by
    rw [show (34 : ℚ⟦X⟧) = C (34 : ℚ) from (map_ofNat C 34).symm]; exact derivative_C
  have d48 : (d⁄dX ℚ) (48 : ℚ⟦X⟧) = 0 := by
    rw [show (48 : ℚ⟦X⟧) = C (48 : ℚ) from (map_ofNat C 48).symm]; exact derivative_C
  have d50 : (d⁄dX ℚ) (50 : ℚ⟦X⟧) = 0 := by
    rw [show (50 : ℚ⟦X⟧) = C (50 : ℚ) from (map_ofNat C 50).symm]; exact derivative_C
  have d52 : (d⁄dX ℚ) (52 : ℚ⟦X⟧) = 0 := by
    rw [show (52 : ℚ⟦X⟧) = C (52 : ℚ) from (map_ofNat C 52).symm]; exact derivative_C
  have d77 : (d⁄dX ℚ) (77 : ℚ⟦X⟧) = 0 := by
    rw [show (77 : ℚ⟦X⟧) = C (77 : ℚ) from (map_ofNat C 77).symm]; exact derivative_C
  have d78 : (d⁄dX ℚ) (78 : ℚ⟦X⟧) = 0 := by
    rw [show (78 : ℚ⟦X⟧) = C (78 : ℚ) from (map_ofNat C 78).symm]; exact derivative_C
  have d96 : (d⁄dX ℚ) (96 : ℚ⟦X⟧) = 0 := by
    rw [show (96 : ℚ⟦X⟧) = C (96 : ℚ) from (map_ofNat C 96).symm]; exact derivative_C
  have d100 : (d⁄dX ℚ) (100 : ℚ⟦X⟧) = 0 := by
    rw [show (100 : ℚ⟦X⟧) = C (100 : ℚ) from (map_ofNat C 100).symm]; exact derivative_C
  have d104 : (d⁄dX ℚ) (104 : ℚ⟦X⟧) = 0 := by
    rw [show (104 : ℚ⟦X⟧) = C (104 : ℚ) from (map_ofNat C 104).symm]; exact derivative_C
  have d122 : (d⁄dX ℚ) (122 : ℚ⟦X⟧) = 0 := by
    rw [show (122 : ℚ⟦X⟧) = C (122 : ℚ) from (map_ofNat C 122).symm]; exact derivative_C
  have d150 : (d⁄dX ℚ) (150 : ℚ⟦X⟧) = 0 := by
    rw [show (150 : ℚ⟦X⟧) = C (150 : ℚ) from (map_ofNat C 150).symm]; exact derivative_C
  have d156 : (d⁄dX ℚ) (156 : ℚ⟦X⟧) = 0 := by
    rw [show (156 : ℚ⟦X⟧) = C (156 : ℚ) from (map_ofNat C 156).symm]; exact derivative_C
  have d192 : (d⁄dX ℚ) (192 : ℚ⟦X⟧) = 0 := by
    rw [show (192 : ℚ⟦X⟧) = C (192 : ℚ) from (map_ofNat C 192).symm]; exact derivative_C
  have d300 : (d⁄dX ℚ) (300 : ℚ⟦X⟧) = 0 := by
    rw [show (300 : ℚ⟦X⟧) = C (300 : ℚ) from (map_ofNat C 300).symm]; exact derivative_C
  have d308 : (d⁄dX ℚ) (308 : ℚ⟦X⟧) = 0 := by
    rw [show (308 : ℚ⟦X⟧) = C (308 : ℚ) from (map_ofNat C 308).symm]; exact derivative_C
  have d366 : (d⁄dX ℚ) (366 : ℚ⟦X⟧) = 0 := by
    rw [show (366 : ℚ⟦X⟧) = C (366 : ℚ) from (map_ofNat C 366).symm]; exact derivative_C
  have d400 : (d⁄dX ℚ) (400 : ℚ⟦X⟧) = 0 := by
    rw [show (400 : ℚ⟦X⟧) = C (400 : ℚ) from (map_ofNat C 400).symm]; exact derivative_C
  have d732 : (d⁄dX ℚ) (732 : ℚ⟦X⟧) = 0 := by
    rw [show (732 : ℚ⟦X⟧) = C (732 : ℚ) from (map_ofNat C 732).symm]; exact derivative_C
  have d924 : (d⁄dX ℚ) (924 : ℚ⟦X⟧) = 0 := by
    rw [show (924 : ℚ⟦X⟧) = C (924 : ℚ) from (map_ofNat C 924).symm]; exact derivative_C
  have r_S_1 : 4 + 2 * S * ((d⁄dX ℚ) S) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d13, d14, d17, d20, d21, d24, d26, d28, d34, d48, d50, d52, d77, d78, d96, d100, d104, d122, d150, d156, d192, d300, d308, d366, d400, d732, d924] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : -21 + 2 * ((d⁄dX ℚ) G) - 14 * G - 2 * ((d⁄dX ℚ) S) + 17 * S + 156 * X - 14 * X * ((d⁄dX ℚ) G) + 52 * X * G + 17 * X * ((d⁄dX ℚ) S) - 96 * X * S - 366 * X ^ 2 + 26 * X ^ 2 * ((d⁄dX ℚ) G) - 24 * X ^ 2 * G - 48 * X ^ 2 * ((d⁄dX ℚ) S) + 150 * X ^ 2 * S + 308 * X ^ 3 - 8 * X ^ 3 * ((d⁄dX ℚ) G) + 50 * X ^ 3 * ((d⁄dX ℚ) S) - 52 * X ^ 3 * S - 100 * X ^ 4 - 13 * X ^ 4 * ((d⁄dX ℚ) S) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d13, d14, d17, d20, d21, d24, d26, d28, d34, d48, d50, d52, d77, d78, d96, d100, d104, d122, d150, d156, d192, d300, d308, d366, d400, d732, d924] at h'
    push_cast at h'
    linear_combination h'
  have r_S_2 : 2 * ((d⁄dX ℚ) S) ^ 2 + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d13, d14, d17, d20, d21, d24, d26, d28, d34, d48, d50, d52, d77, d78, d96, d100, d104, d122, d150, d156, d192, d300, d308, d366, d400, d732, d924] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : 156 + 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 28 * ((d⁄dX ℚ) G) + 52 * G - 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 34 * ((d⁄dX ℚ) S) - 96 * S - 732 * X - 14 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 104 * X * ((d⁄dX ℚ) G) - 48 * X * G + 17 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 192 * X * ((d⁄dX ℚ) S) + 300 * X * S + 924 * X ^ 2 + 26 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 48 * X ^ 2 * ((d⁄dX ℚ) G) - 48 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 300 * X ^ 2 * ((d⁄dX ℚ) S) - 156 * X ^ 2 * S - 400 * X ^ 3 - 8 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 50 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 104 * X ^ 3 * ((d⁄dX ℚ) S) - 13 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d13, d14, d17, d20, d21, d24, d26, d28, d34, d48, d50, d52, d77, d78, d96, d100, d104, d122, d150, d156, d192, d300, d308, d366, d400, d732, d924] at h'
    push_cast at h'
    linear_combination h'
  have key : (64 * S ^ 3 - 1344 * X * S ^ 3 + 11904 * X ^ 2 * S ^ 3 - 57664 * X ^ 3 * S ^ 3 + 165504 * X ^ 4 * S ^ 3 - 284736 * X ^ 5 * S ^ 3 + 283456 * X ^ 6 * S ^ 3 - 151296 * X ^ 7 * S ^ 3 + 39936 * X ^ 8 * S ^ 3 - 4096 * X ^ 9 * S ^ 3) * (158592 * X * ((d⁄dX ℚ) G) + 555072 * X * G + 14681 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 2740826 * X ^ 2 * ((d⁄dX ℚ) G) - 8169958 * X ^ 2 * G - 563862 * X ^ 3 + 14681 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 13660300 * X ^ 3 * ((d⁄dX ℚ) G) + 26562024 * X ^ 3 * G + 6768780 * X ^ 4 - 888761 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 26431224 * X ^ 4 * ((d⁄dX ℚ) G) - 24791340 * X ^ 4 * G - 19419476 * X ^ 5 + 3270446 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 19354288 * X ^ 5 * ((d⁄dX ℚ) G) + 3637296 * X ^ 5 * G + 14661846 * X ^ 6 - 3817006 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 2939820 * X ^ 6 * ((d⁄dX ℚ) G) - 456300 * X ^ 7 + 1029912 * X ^ 7 * ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
    linear_combination (469792 * X ^ 2 * S ^ 3 - 6107296 * X ^ 3 * S ^ 3 + 216960 * X ^ 4 * S ^ 3 + 448793120 * X ^ 5 * S ^ 3 - 3703887680 * X ^ 6 * S ^ 3 + 15052557984 * X ^ 7 * S ^ 3 - 35946947552 * X ^ 8 * S ^ 3 + 52191709760 * X ^ 9 * S ^ 3 - 45083398080 * X ^ 10 * S ^ 3 + 21792830720 * X ^ 11 * S ^ 3 - 5381854208 * X ^ 12 * S ^ 3 + 527314944 * X ^ 13 * S ^ 3) * r_G_2 + (469792 * X ^ 2 * S ^ 2 - 10100528 * X ^ 3 * S ^ 2 + 63403984 * X ^ 4 * S ^ 2 + 288629056 * X ^ 5 * S ^ 2 - 7357686112 * X ^ 6 * S ^ 2 + 57261516720 * X ^ 7 * S ^ 2 - 264005412496 * X ^ 8 * S ^ 2 + 814516502848 * X ^ 9 * S ^ 2 - 1751828891808 * X ^ 10 * S ^ 2 + 2654118064336 * X ^ 11 * S ^ 2 - 2811070372336 * X ^ 12 * S ^ 2 + 2035632078432 * X ^ 13 * S ^ 2 - 971509533536 * X ^ 14 * S ^ 2 + 288855313536 * X ^ 15 * S ^ 2 - 48164925952 * X ^ 16 * S ^ 2 + 3427547136 * X ^ 17 * S ^ 2) * r_S_2 + (5074944 * X * S ^ 3 - 152178560 * X ^ 2 * S ^ 3 + 1981748736 * X ^ 3 * S ^ 3 - 14708687616 * X ^ 4 * S ^ 3 + 68627511296 * X ^ 5 * S ^ 3 - 209313779328 * X ^ 6 * S ^ 3 + 420257473536 * X ^ 7 * S ^ 3 - 545487928064 * X ^ 8 * S ^ 3 + 438048029184 * X ^ 9 * S ^ 3 - 202333816704 * X ^ 10 * S ^ 3 + 48556694528 * X ^ 11 * S ^ 3 - 4669077504 * X ^ 12 * S ^ 3) * r_G_1 + (5074944 * X * S ^ 2 + 939584 * X ^ 2 - 469792 * X ^ 2 * S * ((d⁄dX ℚ) S) - 203302048 * X ^ 2 * S ^ 2 - 20201056 * X ^ 3 + 10100528 * X ^ 3 * S * ((d⁄dX ℚ) S) + 3545989216 * X ^ 3 * S ^ 2 + 126807968 * X ^ 4 - 63403984 * X ^ 4 * S * ((d⁄dX ℚ) S) - 35993168448 * X ^ 4 * S ^ 2 + 577258112 * X ^ 5 - 288629056 * X ^ 5 * S * ((d⁄dX ℚ) S) + 238382645536 * X ^ 5 * S ^ 2 - 14715372224 * X ^ 6 + 7357686112 * X ^ 6 * S * ((d⁄dX ℚ) S) - 1090488900480 * X ^ 6 * S ^ 2 + 114523033440 * X ^ 7 - 57261516720 * X ^ 7 * S * ((d⁄dX ℚ) S) + 3548309037024 * X ^ 7 * S ^ 2 - 528010824992 * X ^ 8 + 264005412496 * X ^ 8 * S * ((d⁄dX ℚ) S) - 8317437339808 * X ^ 8 * S ^ 2 + 1629033005696 * X ^ 9 - 814516502848 * X ^ 9 * S * ((d⁄dX ℚ) S) + 14051146201344 * X ^ 9 * S ^ 2 - 3503657783616 * X ^ 10 + 1751828891808 * X ^ 10 * S * ((d⁄dX ℚ) S) - 16932831690048 * X ^ 10 * S ^ 2 + 5308236128672 * X ^ 11 - 2654118064336 * X ^ 11 * S * ((d⁄dX ℚ) S) + 14253936541888 * X ^ 11 * S ^ 2 - 5622140744672 * X ^ 12 + 2811070372336 * X ^ 12 * S * ((d⁄dX ℚ) S) - 8110202953728 * X ^ 12 * S ^ 2 + 4071264156864 * X ^ 13 - 2035632078432 * X ^ 13 * S * ((d⁄dX ℚ) S) + 2971821768576 * X ^ 13 * S ^ 2 - 1943019067072 * X ^ 14 + 971509533536 * X ^ 14 * S * ((d⁄dX ℚ) S) - 650017468608 * X ^ 14 * S ^ 2 + 577710627072 * X ^ 15 - 288855313536 * X ^ 15 * S * ((d⁄dX ℚ) S) + 73391791616 * X ^ 15 * S ^ 2 - 96329851904 * X ^ 16 + 48164925952 * X ^ 16 * S * ((d⁄dX ℚ) S) - 2928626688 * X ^ 16 * S ^ 2 + 6855094272 * X ^ 17 - 3427547136 * X ^ 17 * S * ((d⁄dX ℚ) S)) * r_S_1 + (53286912 * X * S ^ 3 - 1470851712 * X ^ 2 * S ^ 3 + 16715140992 * X ^ 3 * S ^ 3 - 103398861312 * X ^ 4 * S ^ 3 + 384326646912 * X ^ 5 * S ^ 3 - 888555045888 * X ^ 6 * S ^ 3 + 1273807260288 * X ^ 7 * S ^ 3 - 1093707739008 * X ^ 8 * S ^ 3 + 526926290688 * X ^ 9 * S ^ 3 - 129857637888 * X ^ 10 * S ^ 3 + 12705638400 * X ^ 11 * S ^ 3) * r_G_0 + (20299776 * X * S ^ 2 + 3758336 * X ^ 2 - 728250752 * X ^ 2 * S ^ 2 - 65770880 * X ^ 3 + 11205182976 * X ^ 3 * S ^ 2 + 244148352 * X ^ 4 - 98907793536 * X ^ 4 * S ^ 2 + 3285625856 * X ^ 5 + 561185033856 * X ^ 5 * S ^ 2 - 45718985472 * X ^ 6 - 2162934451968 * X ^ 6 * S ^ 2 + 275216191872 * X ^ 7 + 5816714532096 * X ^ 7 * S ^ 2 - 1011178532480 * X ^ 8 - 11014069763328 * X ^ 8 * S ^ 2 + 2471417892864 * X ^ 9 + 14619723644928 * X ^ 9 * S ^ 2 - 4128959563008 * X ^ 10 - 13381391743488 * X ^ 10 * S ^ 2 + 4717106262656 * X ^ 11 + 8207285456256 * X ^ 11 * S ^ 2 - 3620137928064 * X ^ 12 - 3231807917952 * X ^ 12 * S ^ 2 + 1804504915200 * X ^ 13 + 764560317696 * X ^ 13 * S ^ 2 - 554056607488 * X ^ 14 - 95885211136 * X ^ 14 * S ^ 2 + 94616078336 * X ^ 15 + 4642400256 * X ^ 15 * S ^ 2 - 6855094272 * X ^ 16) * r_S_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a165540_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a165540_crec (G : ℚ⟦X⟧)
    (ode : 158592 * X * ((d⁄dX ℚ) G) + 555072 * X * G + 14681 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 2740826 * X ^ 2 * ((d⁄dX ℚ) G) - 8169958 * X ^ 2 * G - 563862 * X ^ 3 + 14681 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 13660300 * X ^ 3 * ((d⁄dX ℚ) G) + 26562024 * X ^ 3 * G + 6768780 * X ^ 4 - 888761 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 26431224 * X ^ 4 * ((d⁄dX ℚ) G) - 24791340 * X ^ 4 * G - 19419476 * X ^ 5 + 3270446 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 19354288 * X ^ 5 * ((d⁄dX ℚ) G) + 3637296 * X ^ 5 * G + 14661846 * X ^ 6 - 3817006 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 2939820 * X ^ 6 * ((d⁄dX ℚ) G) - 456300 * X ^ 7 + 1029912 * X ^ 7 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0) (k : ℕ) :
    (14681*(k : ℚ) ^ 2 + 378807*(k : ℚ) + 2090872) * coeff (k + 8) G + (14681*(k : ℚ) ^ 2 - 2549973*(k : ℚ) - 18014108) * coeff (k + 7) G + (-888761*(k : ℚ) ^ 2 + 3883929*(k : ℚ) + 47129012) * coeff (k + 6) G + (3270446*(k : ℚ) ^ 2 + 3002790*(k : ℚ) - 40185176) * coeff (k + 5) G + (-3817006*(k : ℚ) ^ 2 - 7364754*(k : ℚ) + 6821740) * coeff (k + 4) G + (1029912*(k : ℚ) ^ 2 + 2209740*(k : ℚ) + 997308) * coeff (k + 3) G = 0 := by
  have k14681 : (14681 : ℚ⟦X⟧) = C (14681 : ℚ) := (map_ofNat C 14681).symm
  have k143911 : (143911 : ℚ⟦X⟧) = C (143911 : ℚ) := (map_ofNat C 143911).symm
  have k456300 : (456300 : ℚ⟦X⟧) = C (456300 : ℚ) := (map_ofNat C 456300).symm
  have k555072 : (555072 : ℚ⟦X⟧) = C (555072 : ℚ) := (map_ofNat C 555072).symm
  have k563862 : (563862 : ℚ⟦X⟧) = C (563862 : ℚ) := (map_ofNat C 563862).symm
  have k888761 : (888761 : ℚ⟦X⟧) = C (888761 : ℚ) := (map_ofNat C 888761).symm
  have k1029912 : (1029912 : ℚ⟦X⟧) = C (1029912 : ℚ) := (map_ofNat C 1029912).symm
  have k2755507 : (2755507 : ℚ⟦X⟧) = C (2755507 : ℚ) := (map_ofNat C 2755507).symm
  have k3270446 : (3270446 : ℚ⟦X⟧) = C (3270446 : ℚ) := (map_ofNat C 3270446).symm
  have k3637296 : (3637296 : ℚ⟦X⟧) = C (3637296 : ℚ) := (map_ofNat C 3637296).symm
  have k3817006 : (3817006 : ℚ⟦X⟧) = C (3817006 : ℚ) := (map_ofNat C 3817006).symm
  have k3969732 : (3969732 : ℚ⟦X⟧) = C (3969732 : ℚ) := (map_ofNat C 3969732).symm
  have k6768780 : (6768780 : ℚ⟦X⟧) = C (6768780 : ℚ) := (map_ofNat C 6768780).symm
  have k8169958 : (8169958 : ℚ⟦X⟧) = C (8169958 : ℚ) := (map_ofNat C 8169958).symm
  have k14549061 : (14549061 : ℚ⟦X⟧) = C (14549061 : ℚ) := (map_ofNat C 14549061).symm
  have k14661846 : (14661846 : ℚ⟦X⟧) = C (14661846 : ℚ) := (map_ofNat C 14661846).symm
  have k19419476 : (19419476 : ℚ⟦X⟧) = C (19419476 : ℚ) := (map_ofNat C 19419476).symm
  have k23171294 : (23171294 : ℚ⟦X⟧) = C (23171294 : ℚ) := (map_ofNat C 23171294).symm
  have k24791340 : (24791340 : ℚ⟦X⟧) = C (24791340 : ℚ) := (map_ofNat C 24791340).symm
  have k26562024 : (26562024 : ℚ⟦X⟧) = C (26562024 : ℚ) := (map_ofNat C 26562024).symm
  have k29701670 : (29701670 : ℚ⟦X⟧) = C (29701670 : ℚ) := (map_ofNat C 29701670).symm
  have e : (14681 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0) + (143911 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) + (14681 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 1) - (2755507 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) + (555072 : ℚ⟦X⟧) * (G * X ^ 1) - (888761 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 2) + (14549061 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) - (8169958 : ℚ⟦X⟧) * (G * X ^ 2) + (3270446 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 3) - (29701670 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 3) + (26562024 : ℚ⟦X⟧) * (G * X ^ 3) - (3817006 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 4) + (23171294 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 4) - (24791340 : ℚ⟦X⟧) * (G * X ^ 4) + (1029912 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 5) - (3969732 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 5) + (3637296 : ℚ⟦X⟧) * (G * X ^ 5) - (456300 : ℚ⟦X⟧) * (1 * X ^ 7) + (14661846 : ℚ⟦X⟧) * (1 * X ^ 6) - (19419476 : ℚ⟦X⟧) * (1 * X ^ 5) + (6768780 : ℚ⟦X⟧) * (1 * X ^ 4) - (563862 : ℚ⟦X⟧) * (1 * X ^ 3) = 0 := by
    have h := ode
    try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    linear_combination h
  rw [k14681, k143911, k456300, k555072, k563862, k888761, k1029912, k2755507, k3270446, k3637296, k3817006, k3969732, k6768780, k8169958, k14549061, k14661846, k19419476, k23171294, k24791340, k26562024, k29701670] at e
  have hc := congrArg (coeff (k + 8)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a165540_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 8 := by omega
  have s1 : k + 8 - 1 = k + 7 := by omega
  have c2 : (2 : ℕ) ≤ k + 8 := by omega
  have s2 : k + 8 - 2 = k + 6 := by omega
  have c3 : (3 : ℕ) ≤ k + 8 := by omega
  have s3 : k + 8 - 3 = k + 5 := by omega
  have c4 : (4 : ℕ) ≤ k + 8 := by omega
  have s4 : k + 8 - 4 = k + 4 := by omega
  have c5 : (5 : ℕ) ≤ k + 8 := by omega
  have s5 : k + 8 - 5 = k + 3 := by omega
  have c6 : (6 : ℕ) ≤ k + 8 := by omega
  have s6 : k + 8 - 6 = k + 2 := by omega
  have c7 : (7 : ℕ) ≤ k + 8 := by omega
  have s7 : k + 8 - 7 = k + 1 := by omega
  have t0 : ¬ (k + 8 = 0) := by omega
  have t1 : ¬ (k + 7 = 0) := by omega
  have t2 : ¬ (k + 6 = 0) := by omega
  have t3 : ¬ (k + 5 = 0) := by omega
  have t4 : ¬ (k + 4 = 0) := by omega
  have t5 : ¬ (k + 3 = 0) := by omega
  have t6 : ¬ (k + 2 = 0) := by omega
  have t7 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, c3, s3, c4, s4, c5, s5, c6, s6, c7, s7, t0, t1, t2, t3, t4, t5, t6, t7, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a165540_virt : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    G * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) = -2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S →
    ∀ n : ℕ, 5 ≤ n →
      (14681 * (n : ℚ) ^ 2 + 231997 * (n : ℚ) + 563862) * coeff (n + 3) G + (14681 * (n : ℚ) ^ 2 - 2696783 * (n : ℚ) - 4897218) * coeff (n + 2) G + (-888761 * (n : ℚ) ^ 2 + 12771539 * (n : ℚ) + 5490342) * coeff (n + 1) G + (3270446 * (n : ℚ) ^ 2 - 29701670 * (n : ℚ) + 26562024) * coeff n G + (-3817006 * (n : ℚ) ^ 2 + 30805306 * (n : ℚ) - 51779640) * coeff (n - 1) G + (1029912 * (n : ℚ) ^ 2 - 8089380 * (n : ℚ) + 15696408) * coeff (n - 2) G = 0 := by
  intro S G h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have r_S_0 : -1 + S ^ 2 + 4 * X = 0 := by linear_combination h1
  have r_G_0 : 2 + 2 * G - 2 * S - 21 * X - 14 * X * G + 17 * X * S + 78 * X ^ 2 + 26 * X ^ 2 * G - 48 * X ^ 2 * S - 122 * X ^ 3 - 8 * X ^ 3 * G + 50 * X ^ 3 * S + 77 * X ^ 4 - 13 * X ^ 4 * S - 20 * X ^ 5 = 0 := by linear_combination h3
  have hcS : constantCoeff S = 1 := by
    simpa using h2
  have hF0 : (S : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hF1 : (-1 + 4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hF2 : (1 - 3 * X + X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcS] at h2
    norm_num at h2
  have hC : (64 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_ofNat, map_one, map_zero] at h2
    norm_num at h2
  have hM : (64 * S ^ 3 - 1344 * X * S ^ 3 + 11904 * X ^ 2 * S ^ 3 - 57664 * X ^ 3 * S ^ 3 + 165504 * X ^ 4 * S ^ 3 - 284736 * X ^ 5 * S ^ 3 + 283456 * X ^ 6 * S ^ 3 - 151296 * X ^ 7 * S ^ 3 + 39936 * X ^ 8 * S ^ 3 - 4096 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have e : (64 * S ^ 3 - 1344 * X * S ^ 3 + 11904 * X ^ 2 * S ^ 3 - 57664 * X ^ 3 * S ^ 3 + 165504 * X ^ 4 * S ^ 3 - 284736 * X ^ 5 * S ^ 3 + 283456 * X ^ 6 * S ^ 3 - 151296 * X ^ 7 * S ^ 3 + 39936 * X ^ 8 * S ^ 3 - 4096 * X ^ 9 * S ^ 3 : ℚ⟦X⟧) = (-64 : ℚ⟦X⟧) * ((S) ^ 3 * (-1 + 4 * X) ^ 3 * (1 - 3 * X + X ^ 2) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr hC) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hF0) (pow_ne_zero _ hF1)) (pow_ne_zero _ hF2))
  have ode := OMA.a165540_ode S G r_S_0 r_G_0 hM
  have hc := OMA.a165540_crec G ode k
  have zm2 : k + 5 - 2 = k + 3 := by omega
  have zm1 : k + 5 - 1 = k + 4 := by omega
  have zp1 : k + 5 + 1 = k + 6 := by omega
  have zp2 : k + 5 + 2 = k + 7 := by omega
  have zp3 : k + 5 + 3 = k + 8 := by omega
  rw [zm2, zm1, zp1, zp2, zp3]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc

open OMA.S_oeis_a165540 in
theorem OMA.a165540_sq : S ^ 2 = (1 - 4 * X : ℚ⟦X⟧) := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : S ^ 2 = R := by
    unfold S
    rw [← subst_pow hs, pow_two, ← binomialSeries_add]
    have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
    ring
  rw [h]; rfl

open OMA.S_oeis_a165540 in
theorem OMA.a165540_c0 : coeff 0 S = 1 := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  unfold S
  rw [coeff_subst' hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : coeff 0 ((R - 1) ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow]
      have : constantCoeff (R - 1) = 0 := by simp [R]
      rw [this, zero_pow hd]
    rw [h0, smul_zero]

open OMA.S_oeis_a165540 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165540.main := by
  intro n hn
  have hD : (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) = 2 := by
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one]
      norm_num
    rw [h2]; norm_num
  have hG : ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S)
      * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹) * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) =
      -2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S := by
    linear_combination (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) * hD
  have h := OMA.a165540_virt S _ OMA.a165540_sq OMA.a165540_c0 hG n hn
  have e1 : n - 1 + 3 = n + 2 := by omega
  have e2 : n - 2 + 3 = n + 1 := by omega
  have e3 : n - 3 + 3 = n := by omega
  have e4 : n - 4 + 3 = n - 1 := by omega
  have e5 : n - 5 + 3 = n - 2 := by omega
  unfold a
  rw [e1, e2, e3, e4, e5]
  exact h
