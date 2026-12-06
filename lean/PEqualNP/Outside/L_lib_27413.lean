import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27413_aux

def A (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2

theorem A_spec {f : Fin 3 → Bool} (h : A f = true) (c : Fin 3) : f c = true := by
  unfold A at h
  simp only [Bool.and_eq_true] at h
  fin_cases c
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def bad : Bool :=
  A fun c12 => A fun c7 => (c7 == c12) || A fun c0 => (c0 == c7) || A fun c20 => (c20 == c12 || c20 == c0) || A fun c3 => (c3 == c0) || A fun c21 => (c21 == c7 || c21 == c3) || A fun c26 => (c26 == c20 || c26 == c21) || A fun c14 => (c14 == c12 || c14 == c26) || A fun c31 => (c31 == c3 || c31 == c26) || A fun c25 => (c25 == c14 || c25 == c31) || A fun c34 => (c34 == c20 || c34 == c21) || A fun c11 => (c11 == c7 || c11 == c34) || A fun c17 => (c17 == c12 || c17 == c11) || A fun c15 => (c15 == c14 || c15 == c17) || A fun c24 => (c24 == c0 || c24 == c34) || A fun c9 => (c9 == c11 || c9 == c24) || A fun c13 => (c13 == c3 || c13 == c24) || A fun c5 => (c5 == c9 || c5 == c13) || A fun c27 => (c27 == c25 || c27 == c15) || A fun c29 => (c29 == c17 || c29 == c9) || A fun c23 => (c23 == c15 || c23 == c29) || A fun c30 => (c30 == c31 || c30 == c13) || A fun c4 => (c4 == c5 || c4 == c30) || A fun c32 => (c32 == c25 || c32 == c30) || A fun c33 => (c33 == c5 || c33 == c29) || A fun c1 => (c1 == c4 || c1 == c33) || A fun c2 => (c2 == c23 || c2 == c33) || A fun c8 => (c8 == c1 || c8 == c2) || A fun c16 => (c16 == c27 || c16 == c32 || c16 == c8) || A fun c19 => (c19 == c27 || c19 == c23 || c19 == c8) || A fun c22 => (c22 == c4 || c22 == c32 || c22 == c8) || false

theorem bad_eq : bad = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27413_aux

theorem PEqualNP.Outside.L_lib_27413 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 7), (0, 20), (0, 24), (1, 4), (1, 8), (1, 33), (2, 6), (2, 8), (2, 10), (2, 23), (2, 33), (3, 13), (3, 21), (3, 31), (4, 5), (4, 22), (4, 30), (5, 9), (5, 13), (5, 33), (6, 10), (7, 11), (7, 12), (7, 21), (8, 16), (8, 19), (8, 22), (9, 11), (9, 24), (9, 29), (11, 17), (11, 34), (12, 14), (12, 17), (12, 20), (13, 24), (13, 30), (14, 15), (14, 25), (14, 26), (15, 17), (15, 23), (15, 27), (16, 27), (16, 32), (17, 29), (18, 28), (18, 29), (19, 23), (19, 27), (20, 26), (20, 34), (21, 26), (21, 34), (22, 32), (23, 29), (24, 34), (25, 27), (25, 31), (25, 32), (26, 31), (28, 29), (29, 33), (30, 31), (30, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E hE ⟨col, hcol⟩
  subst hE
  have e0_7 : col 0 ≠ col 7 := by
    have := hcol (0, 7) (by simp)
    exact this
  have e1_4 : col 1 ≠ col 4 := by
    have := hcol (1, 4) (by simp)
    exact this
  have e1_33 : col 1 ≠ col 33 := by
    have := hcol (1, 33) (by simp)
    exact this
  have e2_23 : col 2 ≠ col 23 := by
    have := hcol (2, 23) (by simp)
    exact this
  have e2_33 : col 2 ≠ col 33 := by
    have := hcol (2, 33) (by simp)
    exact this
  have e3_0 : col 3 ≠ col 0 := by
    have := hcol (0, 3) (by simp)
    exact fun h => this h.symm
  have e4_5 : col 4 ≠ col 5 := by
    have := hcol (4, 5) (by simp)
    exact this
  have e4_30 : col 4 ≠ col 30 := by
    have := hcol (4, 30) (by simp)
    exact this
  have e5_9 : col 5 ≠ col 9 := by
    have := hcol (5, 9) (by simp)
    exact this
  have e5_13 : col 5 ≠ col 13 := by
    have := hcol (5, 13) (by simp)
    exact this
  have e7_12 : col 7 ≠ col 12 := by
    have := hcol (7, 12) (by simp)
    exact this
  have e8_1 : col 8 ≠ col 1 := by
    have := hcol (1, 8) (by simp)
    exact fun h => this h.symm
  have e8_2 : col 8 ≠ col 2 := by
    have := hcol (2, 8) (by simp)
    exact fun h => this h.symm
  have e9_11 : col 9 ≠ col 11 := by
    have := hcol (9, 11) (by simp)
    exact this
  have e9_24 : col 9 ≠ col 24 := by
    have := hcol (9, 24) (by simp)
    exact this
  have e11_7 : col 11 ≠ col 7 := by
    have := hcol (7, 11) (by simp)
    exact fun h => this h.symm
  have e11_34 : col 11 ≠ col 34 := by
    have := hcol (11, 34) (by simp)
    exact this
  have e13_3 : col 13 ≠ col 3 := by
    have := hcol (3, 13) (by simp)
    exact fun h => this h.symm
  have e13_24 : col 13 ≠ col 24 := by
    have := hcol (13, 24) (by simp)
    exact this
  have e14_12 : col 14 ≠ col 12 := by
    have := hcol (12, 14) (by simp)
    exact fun h => this h.symm
  have e14_26 : col 14 ≠ col 26 := by
    have := hcol (14, 26) (by simp)
    exact this
  have e15_14 : col 15 ≠ col 14 := by
    have := hcol (14, 15) (by simp)
    exact fun h => this h.symm
  have e15_17 : col 15 ≠ col 17 := by
    have := hcol (15, 17) (by simp)
    exact this
  have e16_8 : col 16 ≠ col 8 := by
    have := hcol (8, 16) (by simp)
    exact fun h => this h.symm
  have e16_27 : col 16 ≠ col 27 := by
    have := hcol (16, 27) (by simp)
    exact this
  have e16_32 : col 16 ≠ col 32 := by
    have := hcol (16, 32) (by simp)
    exact this
  have e17_11 : col 17 ≠ col 11 := by
    have := hcol (11, 17) (by simp)
    exact fun h => this h.symm
  have e17_12 : col 17 ≠ col 12 := by
    have := hcol (12, 17) (by simp)
    exact fun h => this h.symm
  have e19_8 : col 19 ≠ col 8 := by
    have := hcol (8, 19) (by simp)
    exact fun h => this h.symm
  have e19_23 : col 19 ≠ col 23 := by
    have := hcol (19, 23) (by simp)
    exact this
  have e19_27 : col 19 ≠ col 27 := by
    have := hcol (19, 27) (by simp)
    exact this
  have e20_0 : col 20 ≠ col 0 := by
    have := hcol (0, 20) (by simp)
    exact fun h => this h.symm
  have e20_12 : col 20 ≠ col 12 := by
    have := hcol (12, 20) (by simp)
    exact fun h => this h.symm
  have e21_3 : col 21 ≠ col 3 := by
    have := hcol (3, 21) (by simp)
    exact fun h => this h.symm
  have e21_7 : col 21 ≠ col 7 := by
    have := hcol (7, 21) (by simp)
    exact fun h => this h.symm
  have e22_4 : col 22 ≠ col 4 := by
    have := hcol (4, 22) (by simp)
    exact fun h => this h.symm
  have e22_8 : col 22 ≠ col 8 := by
    have := hcol (8, 22) (by simp)
    exact fun h => this h.symm
  have e22_32 : col 22 ≠ col 32 := by
    have := hcol (22, 32) (by simp)
    exact this
  have e23_15 : col 23 ≠ col 15 := by
    have := hcol (15, 23) (by simp)
    exact fun h => this h.symm
  have e23_29 : col 23 ≠ col 29 := by
    have := hcol (23, 29) (by simp)
    exact this
  have e24_0 : col 24 ≠ col 0 := by
    have := hcol (0, 24) (by simp)
    exact fun h => this h.symm
  have e24_34 : col 24 ≠ col 34 := by
    have := hcol (24, 34) (by simp)
    exact this
  have e25_14 : col 25 ≠ col 14 := by
    have := hcol (14, 25) (by simp)
    exact fun h => this h.symm
  have e25_31 : col 25 ≠ col 31 := by
    have := hcol (25, 31) (by simp)
    exact this
  have e26_20 : col 26 ≠ col 20 := by
    have := hcol (20, 26) (by simp)
    exact fun h => this h.symm
  have e26_21 : col 26 ≠ col 21 := by
    have := hcol (21, 26) (by simp)
    exact fun h => this h.symm
  have e27_15 : col 27 ≠ col 15 := by
    have := hcol (15, 27) (by simp)
    exact fun h => this h.symm
  have e27_25 : col 27 ≠ col 25 := by
    have := hcol (25, 27) (by simp)
    exact fun h => this h.symm
  have e29_9 : col 29 ≠ col 9 := by
    have := hcol (9, 29) (by simp)
    exact fun h => this h.symm
  have e29_17 : col 29 ≠ col 17 := by
    have := hcol (17, 29) (by simp)
    exact fun h => this h.symm
  have e30_13 : col 30 ≠ col 13 := by
    have := hcol (13, 30) (by simp)
    exact fun h => this h.symm
  have e30_31 : col 30 ≠ col 31 := by
    have := hcol (30, 31) (by simp)
    exact this
  have e31_3 : col 31 ≠ col 3 := by
    have := hcol (3, 31) (by simp)
    exact fun h => this h.symm
  have e31_26 : col 31 ≠ col 26 := by
    have := hcol (26, 31) (by simp)
    exact fun h => this h.symm
  have e32_25 : col 32 ≠ col 25 := by
    have := hcol (25, 32) (by simp)
    exact fun h => this h.symm
  have e32_30 : col 32 ≠ col 30 := by
    have := hcol (30, 32) (by simp)
    exact fun h => this h.symm
  have e33_5 : col 33 ≠ col 5 := by
    have := hcol (5, 33) (by simp)
    exact fun h => this h.symm
  have e33_29 : col 33 ≠ col 29 := by
    have := hcol (29, 33) (by simp)
    exact fun h => this h.symm
  have e34_20 : col 34 ≠ col 20 := by
    have := hcol (20, 34) (by simp)
    exact fun h => this h.symm
  have e34_21 : col 34 ≠ col 21 := by
    have := hcol (21, 34) (by simp)
    exact fun h => this h.symm
  have h := PEqualNP.Outside.L_lib_27413_aux.bad_eq
  unfold PEqualNP.Outside.L_lib_27413_aux.bad at h
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 12)
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 7)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e7_12
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 0)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e0_7
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 20)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e20_12
    · exact absurd h e20_0
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 3)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h e3_0
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 21)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e21_7
    · exact absurd h e21_3
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 26)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e26_20
    · exact absurd h e26_21
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 14)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e14_12
    · exact absurd h e14_26
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 31)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e31_3
    · exact absurd h e31_26
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 25)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e25_14
    · exact absurd h e25_31
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 34)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e34_20
    · exact absurd h e34_21
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 11)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e11_7
    · exact absurd h e11_34
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 17)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e17_12
    · exact absurd h e17_11
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 15)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e15_14
    · exact absurd h e15_17
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 24)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e24_0
    · exact absurd h e24_34
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 9)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e9_11
    · exact absurd h e9_24
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 13)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e13_3
    · exact absurd h e13_24
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 5)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e5_9
    · exact absurd h e5_13
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 27)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e27_25
    · exact absurd h e27_15
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 29)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e29_17
    · exact absurd h e29_9
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 23)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e23_15
    · exact absurd h e23_29
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 30)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e30_31
    · exact absurd h e30_13
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 4)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e4_5
    · exact absurd h e4_30
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 32)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e32_25
    · exact absurd h e32_30
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 33)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e33_5
    · exact absurd h e33_29
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 1)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e1_4
    · exact absurd h e1_33
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 2)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e2_23
    · exact absurd h e2_33
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 8)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with (h | h)
    · exact absurd h e8_1
    · exact absurd h e8_2
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 16)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e16_27
    · exact absurd h e16_32
    · exact absurd h e16_8
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 19)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e19_27
    · exact absurd h e19_23
    · exact absurd h e19_8
  replace h := PEqualNP.Outside.L_lib_27413_aux.A_spec h (col 22)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rcases h with ((h | h) | h)
    · exact absurd h e22_4
    · exact absurd h e22_32
    · exact absurd h e22_8
  exact absurd h (by simp)
