import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26951_aux

theorem key : ∀ s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 : Bool,
    (s4 && t6 && !(s0 && t0) && !(s1 && t1) && !(s2 && t2) && !(s3 && t3) && !(s4 && t4) && !(s5 && t5) && !(s6 && t6) && !(s7 && t7) && (!s0 || s1 || s3 || s5 || s7) && (!s1 || s2 || s5 || s7) && (!s2 || s4 || s7) && (!s3 || s5 || s6) && (!s4 || s0 || s3) && (!s5 || s6 || s7) && (!s6 || s0 || s2) && (!s7 || s4 || s5 || s6) && (!t0 || t1 || t3 || t5 || t7) && (!t1 || t2 || t5 || t7) && (!t2 || t4 || t7) && (!t3 || t5 || t6) && (!t4 || t0 || t3) && (!t5 || t6 || t7) && (!t6 || t0 || t2) && (!t7 || t4 || t5 || t6)) = true → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26951_aux

theorem PEqualNP.Outside.L_lib_26951 : (let N : List (List ℕ) := [[1, 3, 5, 7], [2, 5, 7], [4, 7], [5, 6], [0, 3], [6, 7], [0, 2], [4, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have cp : ∀ v, (∃ i, p i = v) → ∃ i, p i ∈ N.getD v [] := by
    rintro v ⟨i, rfl⟩; exact ⟨i+1, (hstep i).1⟩
  have cq : ∀ v, (∃ i, q i = v) → ∃ i, q i ∈ N.getD v [] := by
    rintro v ⟨i, rfl⟩; exact ⟨i+1, (hstep i).2⟩
  have dj : ∀ v, ¬ ((∃ i, p i = v) ∧ (∃ j, q j = v)) := by
    rintro v ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; exact hdisj i j (hi.trans hj.symm)
  have h4 : ∃ i, p i = 4 := ⟨0, hp0⟩
  have h6 : ∃ i, q i = 6 := ⟨0, hq0⟩
  refine PEqualNP.Outside.L_lib_26951_aux.key
    (decide (∃ i, p i = 0))
    (decide (∃ i, p i = 1))
    (decide (∃ i, p i = 2))
    (decide (∃ i, p i = 3))
    (decide (∃ i, p i = 4))
    (decide (∃ i, p i = 5))
    (decide (∃ i, p i = 6))
    (decide (∃ i, p i = 7))
    (decide (∃ i, q i = 0))
    (decide (∃ i, q i = 1))
    (decide (∃ i, q i = 2))
    (decide (∃ i, q i = 3))
    (decide (∃ i, q i = 4))
    (decide (∃ i, q i = 5))
    (decide (∃ i, q i = 6))
    (decide (∃ i, q i = 7))
    ?_
  simp only [Bool.and_eq_true, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h4
  · simpa using h6
  · have h := dj 0; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 1; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 2; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 3; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 4; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 5; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 6; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · have h := dj 7; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
  · by_cases h0 : ∃ i, p i = 0
    · obtain ⟨i, hi⟩ := cp 0 h0
      simp [N] at hi
      rcases hi with hi | hi | hi | hi
      · simp [show ∃ j, p j = 1 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 3 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 1
    · obtain ⟨i, hi⟩ := cp 1 h0
      simp [N] at hi
      rcases hi with hi | hi | hi
      · simp [show ∃ j, p j = 2 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 2
    · obtain ⟨i, hi⟩ := cp 2 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, p j = 4 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 3
    · obtain ⟨i, hi⟩ := cp 3 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, p j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 6 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 4
    · obtain ⟨i, hi⟩ := cp 4 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, p j = 0 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 3 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 5
    · obtain ⟨i, hi⟩ := cp 5 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, p j = 6 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 6
    · obtain ⟨i, hi⟩ := cp 6 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, p j = 0 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 2 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, p i = 7
    · obtain ⟨i, hi⟩ := cp 7 h0
      simp [N] at hi
      rcases hi with hi | hi | hi
      · simp [show ∃ j, p j = 4 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, p j = 6 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 0
    · obtain ⟨i, hi⟩ := cq 0 h0
      simp [N] at hi
      rcases hi with hi | hi | hi | hi
      · simp [show ∃ j, q j = 1 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 3 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 1
    · obtain ⟨i, hi⟩ := cq 1 h0
      simp [N] at hi
      rcases hi with hi | hi | hi
      · simp [show ∃ j, q j = 2 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 2
    · obtain ⟨i, hi⟩ := cq 2 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, q j = 4 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 3
    · obtain ⟨i, hi⟩ := cq 3 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, q j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 6 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 4
    · obtain ⟨i, hi⟩ := cq 4 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, q j = 0 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 3 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 5
    · obtain ⟨i, hi⟩ := cq 5 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, q j = 6 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 7 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 6
    · obtain ⟨i, hi⟩ := cq 6 h0
      simp [N] at hi
      rcases hi with hi | hi
      · simp [show ∃ j, q j = 0 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 2 from ⟨i, hi⟩]
    · simp [h0]
  · by_cases h0 : ∃ i, q i = 7
    · obtain ⟨i, hi⟩ := cq 7 h0
      simp [N] at hi
      rcases hi with hi | hi | hi
      · simp [show ∃ j, q j = 4 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 5 from ⟨i, hi⟩]
      · simp [show ∃ j, q j = 6 from ⟨i, hi⟩]
    · simp [h0]
