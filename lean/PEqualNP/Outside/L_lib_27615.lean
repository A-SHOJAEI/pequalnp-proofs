import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27615_aux

def A (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2

theorem A_spec {f : Fin 3 → Bool} (h : A f = true) (c : Fin 3) : f c = true := by
  unfold A at h
  simp only [Bool.and_eq_true] at h
  fin_cases c
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def bad0 : Bool :=
  A fun c38 => A fun c42 => (c42 == c38) || A fun c11 => (c11 == c38) || A fun c48 => (c48 == c42 || c48 == c11) || A fun c4 => (c4 == c11) || A fun c30 => (c30 == c38 || c30 == c4) || A fun c27 => (c27 == c42 || c27 == c4) || A fun c21 => (c21 == c11 || c21 == c27) || A fun c14 => (c14 == c48 || c14 == c21) || A fun c8 => (c8 == c42 || c8 == c21) || A fun c12 => (c12 == c14 || c12 == c8) || A fun c19 => (c19 == c42 || c19 == c12) || A fun c22 => (c22 == c42 || c22 == c14) || A fun c13 => (c13 == c12 || c13 == c22) || A fun c29 => (c29 == c19 || c29 == c13) || A fun c32 => (c32 == c42 || c32 == c30 || c32 == c29) || A fun c35 => (c35 == c30 || c35 == c29) || A fun c2 => (c2 == c42 || c2 == c13 || c2 == c35) || A fun c41 => (c41 == c42 || c41 == c4) || A fun c17 => (c17 == c35) || A fun c34 => (c34 == c35 || c34 == c17) || A fun c26 => (c26 == c41 || c26 == c34) || A fun c20 => (c20 == c26) || A fun c36 => (c36 == c17 || c36 == c20) || A fun c47 => (c47 == c17 || c47 == c20 || c47 == c36) || false

theorem bad0_eq : bad0 = true := by
  decide +kernel

theorem piece0 (col : ℕ → Fin 3) (h : ∀ e ∈ ([(2, 13), (2, 35), (2, 42), (4, 11), (4, 30), (4, 41), (8, 12), (8, 21), (8, 42), (11, 21), (11, 38), (11, 48), (12, 13), (12, 14), (12, 19), (13, 22), (13, 29), (14, 21), (14, 22), (14, 48), (17, 34), (17, 35), (17, 36), (17, 47), (19, 29), (19, 42), (20, 26), (20, 36), (20, 47), (21, 27), (22, 42), (26, 34), (26, 41), (27, 42), (29, 32), (29, 35), (30, 32), (30, 35), (30, 38), (32, 42), (34, 35), (36, 47), (38, 42), (41, 42), (42, 48), (4, 27)] : List (ℕ × ℕ)), col e.1 ≠ col e.2) : False := by
  have e2_13 : col 2 ≠ col 13 := by
    have := h (2, 13) (by simp)
    exact this
  have e2_35 : col 2 ≠ col 35 := by
    have := h (2, 35) (by simp)
    exact this
  have e2_42 : col 2 ≠ col 42 := by
    have := h (2, 42) (by simp)
    exact this
  have e4_11 : col 4 ≠ col 11 := by
    have := h (4, 11) (by simp)
    exact this
  have e8_21 : col 8 ≠ col 21 := by
    have := h (8, 21) (by simp)
    exact this
  have e8_42 : col 8 ≠ col 42 := by
    have := h (8, 42) (by simp)
    exact this
  have e11_38 : col 11 ≠ col 38 := by
    have := h (11, 38) (by simp)
    exact this
  have e12_8 : col 12 ≠ col 8 := by
    have := h (8, 12) (by simp)
    exact fun h => this h.symm
  have e12_14 : col 12 ≠ col 14 := by
    have := h (12, 14) (by simp)
    exact this
  have e13_12 : col 13 ≠ col 12 := by
    have := h (12, 13) (by simp)
    exact fun h => this h.symm
  have e13_22 : col 13 ≠ col 22 := by
    have := h (13, 22) (by simp)
    exact this
  have e14_21 : col 14 ≠ col 21 := by
    have := h (14, 21) (by simp)
    exact this
  have e14_48 : col 14 ≠ col 48 := by
    have := h (14, 48) (by simp)
    exact this
  have e17_35 : col 17 ≠ col 35 := by
    have := h (17, 35) (by simp)
    exact this
  have e19_12 : col 19 ≠ col 12 := by
    have := h (12, 19) (by simp)
    exact fun h => this h.symm
  have e19_42 : col 19 ≠ col 42 := by
    have := h (19, 42) (by simp)
    exact this
  have e20_26 : col 20 ≠ col 26 := by
    have := h (20, 26) (by simp)
    exact this
  have e21_11 : col 21 ≠ col 11 := by
    have := h (11, 21) (by simp)
    exact fun h => this h.symm
  have e21_27 : col 21 ≠ col 27 := by
    have := h (21, 27) (by simp)
    exact this
  have e22_14 : col 22 ≠ col 14 := by
    have := h (14, 22) (by simp)
    exact fun h => this h.symm
  have e22_42 : col 22 ≠ col 42 := by
    have := h (22, 42) (by simp)
    exact this
  have e26_34 : col 26 ≠ col 34 := by
    have := h (26, 34) (by simp)
    exact this
  have e26_41 : col 26 ≠ col 41 := by
    have := h (26, 41) (by simp)
    exact this
  have e27_4 : col 27 ≠ col 4 := by
    have := h (4, 27) (by simp)
    exact fun h => this h.symm
  have e27_42 : col 27 ≠ col 42 := by
    have := h (27, 42) (by simp)
    exact this
  have e29_13 : col 29 ≠ col 13 := by
    have := h (13, 29) (by simp)
    exact fun h => this h.symm
  have e29_19 : col 29 ≠ col 19 := by
    have := h (19, 29) (by simp)
    exact fun h => this h.symm
  have e30_4 : col 30 ≠ col 4 := by
    have := h (4, 30) (by simp)
    exact fun h => this h.symm
  have e30_38 : col 30 ≠ col 38 := by
    have := h (30, 38) (by simp)
    exact this
  have e32_29 : col 32 ≠ col 29 := by
    have := h (29, 32) (by simp)
    exact fun h => this h.symm
  have e32_30 : col 32 ≠ col 30 := by
    have := h (30, 32) (by simp)
    exact fun h => this h.symm
  have e32_42 : col 32 ≠ col 42 := by
    have := h (32, 42) (by simp)
    exact this
  have e34_17 : col 34 ≠ col 17 := by
    have := h (17, 34) (by simp)
    exact fun h => this h.symm
  have e34_35 : col 34 ≠ col 35 := by
    have := h (34, 35) (by simp)
    exact this
  have e35_29 : col 35 ≠ col 29 := by
    have := h (29, 35) (by simp)
    exact fun h => this h.symm
  have e35_30 : col 35 ≠ col 30 := by
    have := h (30, 35) (by simp)
    exact fun h => this h.symm
  have e36_17 : col 36 ≠ col 17 := by
    have := h (17, 36) (by simp)
    exact fun h => this h.symm
  have e36_20 : col 36 ≠ col 20 := by
    have := h (20, 36) (by simp)
    exact fun h => this h.symm
  have e41_4 : col 41 ≠ col 4 := by
    have := h (4, 41) (by simp)
    exact fun h => this h.symm
  have e41_42 : col 41 ≠ col 42 := by
    have := h (41, 42) (by simp)
    exact this
  have e42_38 : col 42 ≠ col 38 := by
    have := h (38, 42) (by simp)
    exact fun h => this h.symm
  have e47_17 : col 47 ≠ col 17 := by
    have := h (17, 47) (by simp)
    exact fun h => this h.symm
  have e47_20 : col 47 ≠ col 20 := by
    have := h (20, 47) (by simp)
    exact fun h => this h.symm
  have e47_36 : col 47 ≠ col 36 := by
    have := h (36, 47) (by simp)
    exact fun h => this h.symm
  have e48_11 : col 48 ≠ col 11 := by
    have := h (11, 48) (by simp)
    exact fun h => this h.symm
  have e48_42 : col 48 ≠ col 42 := by
    have := h (42, 48) (by simp)
    exact fun h => this h.symm
  have h := bad0_eq
  unfold bad0 at h
  replace h := A_spec h (col 38)
  replace h := A_spec h (col 42)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e42_38
  replace h := A_spec h (col 11)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e11_38
  replace h := A_spec h (col 48)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e48_42
    · exact absurd h e48_11
  replace h := A_spec h (col 4)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e4_11
  replace h := A_spec h (col 30)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e30_38
    · exact absurd h e30_4
  replace h := A_spec h (col 27)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e27_42
    · exact absurd h e27_4
  replace h := A_spec h (col 21)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e21_11
    · exact absurd h e21_27
  replace h := A_spec h (col 14)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e14_48
    · exact absurd h e14_21
  replace h := A_spec h (col 8)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e8_42
    · exact absurd h e8_21
  replace h := A_spec h (col 12)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e12_14
    · exact absurd h e12_8
  replace h := A_spec h (col 19)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e19_42
    · exact absurd h e19_12
  replace h := A_spec h (col 22)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e22_42
    · exact absurd h e22_14
  replace h := A_spec h (col 13)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e13_12
    · exact absurd h e13_22
  replace h := A_spec h (col 29)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e29_19
    · exact absurd h e29_13
  replace h := A_spec h (col 32)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e32_42
    · exact absurd h e32_30
    · exact absurd h e32_29
  replace h := A_spec h (col 35)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e35_30
    · exact absurd h e35_29
  replace h := A_spec h (col 2)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e2_42
    · exact absurd h e2_13
    · exact absurd h e2_35
  replace h := A_spec h (col 41)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e41_42
    · exact absurd h e41_4
  replace h := A_spec h (col 17)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e17_35
  replace h := A_spec h (col 34)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e34_35
    · exact absurd h e34_17
  replace h := A_spec h (col 26)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e26_41
    · exact absurd h e26_34
  replace h := A_spec h (col 20)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e20_26
  replace h := A_spec h (col 36)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e36_17
    · exact absurd h e36_20
  replace h := A_spec h (col 47)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e47_17
    · exact absurd h e47_20
    · exact absurd h e47_36
  exact absurd h (by simp)

def bad1 : Bool :=
  A fun c40 => A fun c10 => (c10 == c40) || A fun c18 => (c18 == c10) || A fun c28 => (c28 == c40 || c28 == c18) || A fun c3 => (c3 == c18) || A fun c23 => (c23 == c10 || c23 == c3) || A fun c6 => (c6 == c18) || A fun c31 => (c31 == c3 || c31 == c6) || A fun c1 => (c1 == c28 || c1 == c6) || A fun c9 => (c9 == c1) || A fun c4 => (c4 == c28 || c4 == c9) || A fun c24 => (c24 == c40 || c24 == c4) || A fun c37 => (c37 == c23 || c37 == c9) || A fun c39 => (c39 == c10 || c39 == c37) || A fun c46 => (c46 == c40 || c46 == c39) || A fun c25 => (c25 == c24 || c25 == c46) || A fun c16 => (c16 == c9 || c16 == c39) || A fun c5 => (c5 == c46 || c5 == c16) || A fun c33 => (c33 == c25 || c33 == c5) || A fun c0 => (c0 == c31 || c0 == c33) || A fun c7 => (c7 == c25 || c7 == c0) || A fun c44 => (c44 == c9 || c44 == c24 || c44 == c7) || A fun c50 => (c50 == c3 || c50 == c0) || A fun c43 => (c43 == c9 || c43 == c7 || c43 == c50) || A fun c49 => (c49 == c23 || c49 == c9 || c49 == c50) || A fun c51 => (c51 == c31 || c51 == c33) || A fun c15 => (c15 == c9 || c15 == c5 || c15 == c51) || A fun c45 => (c45 == c6 || c45 == c9 || c45 == c51) || false

theorem bad1_eq : bad1 = true := by
  decide +kernel

theorem piece1 (col : ℕ → Fin 3) (h : ∀ e ∈ ([(0, 7), (0, 31), (0, 33), (0, 50), (1, 6), (1, 9), (1, 28), (3, 18), (3, 23), (3, 31), (3, 50), (4, 9), (4, 24), (5, 15), (5, 16), (5, 33), (5, 46), (6, 18), (6, 31), (6, 45), (7, 25), (7, 43), (7, 44), (9, 15), (9, 16), (9, 37), (9, 43), (9, 44), (9, 45), (9, 49), (10, 18), (10, 23), (10, 39), (10, 40), (15, 51), (16, 39), (18, 28), (23, 37), (23, 49), (24, 25), (24, 40), (24, 44), (25, 33), (25, 46), (28, 40), (31, 51), (33, 51), (37, 39), (39, 46), (40, 46), (43, 50), (45, 51), (49, 50), (4, 28)] : List (ℕ × ℕ)), col e.1 ≠ col e.2) : False := by
  have e0_31 : col 0 ≠ col 31 := by
    have := h (0, 31) (by simp)
    exact this
  have e0_33 : col 0 ≠ col 33 := by
    have := h (0, 33) (by simp)
    exact this
  have e1_6 : col 1 ≠ col 6 := by
    have := h (1, 6) (by simp)
    exact this
  have e1_28 : col 1 ≠ col 28 := by
    have := h (1, 28) (by simp)
    exact this
  have e3_18 : col 3 ≠ col 18 := by
    have := h (3, 18) (by simp)
    exact this
  have e4_9 : col 4 ≠ col 9 := by
    have := h (4, 9) (by simp)
    exact this
  have e4_28 : col 4 ≠ col 28 := by
    have := h (4, 28) (by simp)
    exact this
  have e5_16 : col 5 ≠ col 16 := by
    have := h (5, 16) (by simp)
    exact this
  have e5_46 : col 5 ≠ col 46 := by
    have := h (5, 46) (by simp)
    exact this
  have e6_18 : col 6 ≠ col 18 := by
    have := h (6, 18) (by simp)
    exact this
  have e7_0 : col 7 ≠ col 0 := by
    have := h (0, 7) (by simp)
    exact fun h => this h.symm
  have e7_25 : col 7 ≠ col 25 := by
    have := h (7, 25) (by simp)
    exact this
  have e9_1 : col 9 ≠ col 1 := by
    have := h (1, 9) (by simp)
    exact fun h => this h.symm
  have e10_40 : col 10 ≠ col 40 := by
    have := h (10, 40) (by simp)
    exact this
  have e15_5 : col 15 ≠ col 5 := by
    have := h (5, 15) (by simp)
    exact fun h => this h.symm
  have e15_9 : col 15 ≠ col 9 := by
    have := h (9, 15) (by simp)
    exact fun h => this h.symm
  have e15_51 : col 15 ≠ col 51 := by
    have := h (15, 51) (by simp)
    exact this
  have e16_9 : col 16 ≠ col 9 := by
    have := h (9, 16) (by simp)
    exact fun h => this h.symm
  have e16_39 : col 16 ≠ col 39 := by
    have := h (16, 39) (by simp)
    exact this
  have e18_10 : col 18 ≠ col 10 := by
    have := h (10, 18) (by simp)
    exact fun h => this h.symm
  have e23_3 : col 23 ≠ col 3 := by
    have := h (3, 23) (by simp)
    exact fun h => this h.symm
  have e23_10 : col 23 ≠ col 10 := by
    have := h (10, 23) (by simp)
    exact fun h => this h.symm
  have e24_4 : col 24 ≠ col 4 := by
    have := h (4, 24) (by simp)
    exact fun h => this h.symm
  have e24_40 : col 24 ≠ col 40 := by
    have := h (24, 40) (by simp)
    exact this
  have e25_24 : col 25 ≠ col 24 := by
    have := h (24, 25) (by simp)
    exact fun h => this h.symm
  have e25_46 : col 25 ≠ col 46 := by
    have := h (25, 46) (by simp)
    exact this
  have e28_18 : col 28 ≠ col 18 := by
    have := h (18, 28) (by simp)
    exact fun h => this h.symm
  have e28_40 : col 28 ≠ col 40 := by
    have := h (28, 40) (by simp)
    exact this
  have e31_3 : col 31 ≠ col 3 := by
    have := h (3, 31) (by simp)
    exact fun h => this h.symm
  have e31_6 : col 31 ≠ col 6 := by
    have := h (6, 31) (by simp)
    exact fun h => this h.symm
  have e33_5 : col 33 ≠ col 5 := by
    have := h (5, 33) (by simp)
    exact fun h => this h.symm
  have e33_25 : col 33 ≠ col 25 := by
    have := h (25, 33) (by simp)
    exact fun h => this h.symm
  have e37_9 : col 37 ≠ col 9 := by
    have := h (9, 37) (by simp)
    exact fun h => this h.symm
  have e37_23 : col 37 ≠ col 23 := by
    have := h (23, 37) (by simp)
    exact fun h => this h.symm
  have e39_10 : col 39 ≠ col 10 := by
    have := h (10, 39) (by simp)
    exact fun h => this h.symm
  have e39_37 : col 39 ≠ col 37 := by
    have := h (37, 39) (by simp)
    exact fun h => this h.symm
  have e43_7 : col 43 ≠ col 7 := by
    have := h (7, 43) (by simp)
    exact fun h => this h.symm
  have e43_9 : col 43 ≠ col 9 := by
    have := h (9, 43) (by simp)
    exact fun h => this h.symm
  have e43_50 : col 43 ≠ col 50 := by
    have := h (43, 50) (by simp)
    exact this
  have e44_7 : col 44 ≠ col 7 := by
    have := h (7, 44) (by simp)
    exact fun h => this h.symm
  have e44_9 : col 44 ≠ col 9 := by
    have := h (9, 44) (by simp)
    exact fun h => this h.symm
  have e44_24 : col 44 ≠ col 24 := by
    have := h (24, 44) (by simp)
    exact fun h => this h.symm
  have e45_6 : col 45 ≠ col 6 := by
    have := h (6, 45) (by simp)
    exact fun h => this h.symm
  have e45_9 : col 45 ≠ col 9 := by
    have := h (9, 45) (by simp)
    exact fun h => this h.symm
  have e45_51 : col 45 ≠ col 51 := by
    have := h (45, 51) (by simp)
    exact this
  have e46_39 : col 46 ≠ col 39 := by
    have := h (39, 46) (by simp)
    exact fun h => this h.symm
  have e46_40 : col 46 ≠ col 40 := by
    have := h (40, 46) (by simp)
    exact fun h => this h.symm
  have e49_9 : col 49 ≠ col 9 := by
    have := h (9, 49) (by simp)
    exact fun h => this h.symm
  have e49_23 : col 49 ≠ col 23 := by
    have := h (23, 49) (by simp)
    exact fun h => this h.symm
  have e49_50 : col 49 ≠ col 50 := by
    have := h (49, 50) (by simp)
    exact this
  have e50_0 : col 50 ≠ col 0 := by
    have := h (0, 50) (by simp)
    exact fun h => this h.symm
  have e50_3 : col 50 ≠ col 3 := by
    have := h (3, 50) (by simp)
    exact fun h => this h.symm
  have e51_31 : col 51 ≠ col 31 := by
    have := h (31, 51) (by simp)
    exact fun h => this h.symm
  have e51_33 : col 51 ≠ col 33 := by
    have := h (33, 51) (by simp)
    exact fun h => this h.symm
  have h := bad1_eq
  unfold bad1 at h
  replace h := A_spec h (col 40)
  replace h := A_spec h (col 10)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e10_40
  replace h := A_spec h (col 18)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e18_10
  replace h := A_spec h (col 28)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e28_40
    · exact absurd h e28_18
  replace h := A_spec h (col 3)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e3_18
  replace h := A_spec h (col 23)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e23_10
    · exact absurd h e23_3
  replace h := A_spec h (col 6)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e6_18
  replace h := A_spec h (col 31)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e31_3
    · exact absurd h e31_6
  replace h := A_spec h (col 1)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e1_28
    · exact absurd h e1_6
  replace h := A_spec h (col 9)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e9_1
  replace h := A_spec h (col 4)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e4_28
    · exact absurd h e4_9
  replace h := A_spec h (col 24)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e24_40
    · exact absurd h e24_4
  replace h := A_spec h (col 37)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e37_23
    · exact absurd h e37_9
  replace h := A_spec h (col 39)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e39_10
    · exact absurd h e39_37
  replace h := A_spec h (col 46)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e46_40
    · exact absurd h e46_39
  replace h := A_spec h (col 25)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e25_24
    · exact absurd h e25_46
  replace h := A_spec h (col 16)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e16_9
    · exact absurd h e16_39
  replace h := A_spec h (col 5)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e5_46
    · exact absurd h e5_16
  replace h := A_spec h (col 33)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e33_25
    · exact absurd h e33_5
  replace h := A_spec h (col 0)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e0_31
    · exact absurd h e0_33
  replace h := A_spec h (col 7)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e7_25
    · exact absurd h e7_0
  replace h := A_spec h (col 44)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e44_9
    · exact absurd h e44_24
    · exact absurd h e44_7
  replace h := A_spec h (col 50)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e50_3
    · exact absurd h e50_0
  replace h := A_spec h (col 43)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e43_9
    · exact absurd h e43_7
    · exact absurd h e43_50
  replace h := A_spec h (col 49)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e49_23
    · exact absurd h e49_9
    · exact absurd h e49_50
  replace h := A_spec h (col 51)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e51_31
    · exact absurd h e51_33
  replace h := A_spec h (col 15)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e15_9
    · exact absurd h e15_5
    · exact absurd h e15_51
  replace h := A_spec h (col 45)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e45_6
    · exact absurd h e45_9
    · exact absurd h e45_51
  exact absurd h (by simp)

theorem piece2 (col : ℕ → Fin 3) (h : ∀ e ∈ ([(0, 7), (0, 31), (0, 33), (0, 50), (1, 6), (1, 9), (1, 28), (2, 13), (2, 35), (2, 42), (3, 18), (3, 23), (3, 31), (3, 50), (4, 9), (4, 11), (4, 24), (4, 30), (4, 41), (5, 15), (5, 16), (5, 33), (5, 46), (6, 18), (6, 31), (6, 45), (7, 25), (7, 43), (7, 44), (8, 12), (8, 21), (8, 42), (9, 15), (9, 16), (9, 37), (9, 43), (9, 44), (9, 45), (9, 49), (10, 18), (10, 23), (10, 39), (10, 40), (11, 21), (11, 38), (11, 48), (12, 13), (12, 14), (12, 19), (13, 22), (13, 29), (14, 21), (14, 22), (14, 48), (15, 51), (16, 39), (17, 34), (17, 35), (17, 36), (17, 47), (18, 28), (19, 29), (19, 42), (20, 26), (20, 36), (20, 47), (21, 27), (22, 42), (23, 37), (23, 49), (24, 25), (24, 40), (24, 44), (25, 33), (25, 46), (26, 34), (26, 41), (27, 28), (27, 42), (28, 40), (29, 32), (29, 35), (30, 32), (30, 35), (30, 38), (31, 51), (32, 42), (33, 51), (34, 35), (36, 47), (37, 39), (38, 42), (39, 46), (40, 46), (41, 42), (42, 48), (43, 50), (45, 51), (49, 50)] : List (ℕ × ℕ)), col e.1 ≠ col e.2) : False := by
  have hy : col 27 ≠ col 28 := h (27, 28) (by simp)
  by_cases hx : col 4 = col 27
  · apply piece1 col
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact fun e => hy (hx.symm.trans e)
  · apply piece0 col
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact h _ (by simp)
    · exact hx

end PEqualNP.Outside.L_lib_27615_aux

theorem PEqualNP.Outside.L_lib_27615 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 31), (0, 33), (0, 50), (1, 6), (1, 9), (1, 28), (2, 13), (2, 35), (2, 42), (3, 18), (3, 23), (3, 31), (3, 50), (4, 9), (4, 11), (4, 24), (4, 30), (4, 41), (5, 15), (5, 16), (5, 33), (5, 46), (6, 18), (6, 31), (6, 45), (7, 25), (7, 43), (7, 44), (8, 12), (8, 21), (8, 42), (9, 15), (9, 16), (9, 37), (9, 43), (9, 44), (9, 45), (9, 49), (10, 18), (10, 23), (10, 39), (10, 40), (11, 21), (11, 38), (11, 48), (12, 13), (12, 14), (12, 19), (13, 22), (13, 29), (14, 21), (14, 22), (14, 48), (15, 51), (16, 39), (17, 34), (17, 35), (17, 36), (17, 47), (18, 28), (19, 29), (19, 42), (20, 26), (20, 36), (20, 47), (21, 27), (22, 42), (23, 37), (23, 49), (24, 25), (24, 40), (24, 44), (25, 33), (25, 46), (26, 34), (26, 41), (27, 28), (27, 42), (28, 40), (29, 32), (29, 35), (30, 32), (30, 35), (30, 38), (31, 51), (32, 42), (33, 51), (34, 35), (36, 47), (37, 39), (38, 42), (39, 46), (40, 46), (41, 42), (42, 48), (43, 50), (45, 51), (49, 50)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E hE ⟨col, hcol⟩
  subst hE
  exact PEqualNP.Outside.L_lib_27615_aux.piece2 col hcol
