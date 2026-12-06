import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28083_aux

def NN : List (List ℕ) := [[2,  9,  16],  [2,  3,  4,  5,  6,  7,  8],  [3,  9,  10],  [4,  10],  [5,  11,  12],  [6,  12],  [7,  13,  14],  [8,  14],  [0,  15],  [10,  16],  [11,  17,  18],  [12,  18],  [13,  19,  20],  [14,  20],  [15,  21,  22],  [0,  22],  [1,  17],  [1,  18],  [1,  19],  [1,  20],  [1,  21],  [1,  22],  [0,  1]]

lemma getD_big (u : ℕ) (h : 23 ≤ u) : NN.getD u [] = [] := by
  apply List.getD_eq_default; simpa [NN] using h

lemma walk_cross (r : ℕ → ℕ) (hr : ∀ v, r v < 23) (p : ℕ → ℕ) :
    ∃ i, r (p (i+1)) ≤ r (p i) := by
  by_contra h
  simp only [not_exists, not_le] at h
  have key : ∀ i, i ≤ r (p i) := by
    intro i; induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := h i; omega
  have h1 := key 23; have h2 := hr (p 23); omega

lemma rl_lt (RL : List ℕ) (h : ∀ x ∈ RL, x < 23) (v : ℕ) : RL.getD v 0 < 23 := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : RL[v]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hv)

lemma rf (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (RL : List ℕ) (E : List (ℕ × ℕ))
    (hRL : ∀ x ∈ RL, x < 23)
    (hE : ∀ u < 23, ∀ w ∈ NN.getD u [], RL.getD w 0 ≤ RL.getD u 0 → (u, w) ∈ E) :
    ∃ e ∈ E, (∃ i, p i = e.1) ∧ (∃ i, p i = e.2) := by
  obtain ⟨i, hi⟩ := walk_cross (fun v => RL.getD v 0) (rl_lt RL hRL) p
  have hu : p i < 23 := by
    by_contra h; rw [not_lt] at h; have := hp i; rw [getD_big _ h] at this; simp at this
  exact ⟨(p i, p (i+1)), hE _ hu _ (hp i) hi, ⟨i, rfl⟩, ⟨i+1, rfl⟩⟩

lemma succ (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (v : ℕ) (h : ∃ i, p i = v) :
    ∃ w ∈ NN.getD v [], ∃ i, p i = w := by
  obtain ⟨i, rfl⟩ := h; exact ⟨p (i+1), hp i, i+1, rfl⟩

lemma pred (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (v : ℕ) (h0 : p 0 ≠ v)
    (h : ∃ i, p i = v) : ∃ u < 23, v ∈ NN.getD u [] ∧ ∃ i, p i = u := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => exact absurd hj h0
  | succ j =>
    have h1 := hp j; rw [hj] at h1
    have hu : p j < 23 := by
      by_contra hc; rw [not_lt] at hc; rw [getD_big _ hc] at h1; simp at h1
    exact ⟨p j, hu, h1, j, rfl⟩

lemma R0 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 8) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 15) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 16) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 17) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 19) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 20) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 21) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 22) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 22) ∧ (∃ i, p i = 1)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22] [(8, 0), (15, 0), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 0), (22, 1)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩)))))))))

lemma R1 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 0) ∧ (∃ i, p i = 2)) ∨ ((∃ i, p i = 0) ∧ (∃ i, p i = 9)) ∨ ((∃ i, p i = 0) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 16) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 17) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 19) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 20) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 21) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 22) ∧ (∃ i, p i = 1)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [22,  0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21] [(0, 2), (0, 9), (0, 16), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩)))))))))

lemma R2 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 0) ∧ (∃ i, p i = 2)) ∨ ((∃ i, p i = 0) ∧ (∃ i, p i = 9)) ∨ ((∃ i, p i = 0) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 2)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 3)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 4)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 5)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 6)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 7)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 8)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [21,  22,  0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20] [(0, 2), (0, 9), (0, 16), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩)))))))))

lemma R6 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 0) ∧ (∃ i, p i = 9)) ∨ ((∃ i, p i = 0) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 6)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 7)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 8)) ∨ ((∃ i, p i = 2) ∧ (∃ i, p i = 9)) ∨ ((∃ i, p i = 2) ∧ (∃ i, p i = 10)) ∨ ((∃ i, p i = 3) ∧ (∃ i, p i = 10)) ∨ ((∃ i, p i = 4) ∧ (∃ i, p i = 11)) ∨ ((∃ i, p i = 4) ∧ (∃ i, p i = 12)) ∨ ((∃ i, p i = 5) ∧ (∃ i, p i = 6)) ∨ ((∃ i, p i = 5) ∧ (∃ i, p i = 12)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [17,  18,  19,  20,  21,  22,  0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16] [(0, 9), (0, 16), (1, 6), (1, 7), (1, 8), (2, 9), (2, 10), (3, 10), (4, 11), (4, 12), (5, 6), (5, 12)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩)))))))))))

lemma R9 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 0) ∧ (∃ i, p i = 9)) ∨ ((∃ i, p i = 0) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 2) ∧ (∃ i, p i = 9)) ∨ ((∃ i, p i = 2) ∧ (∃ i, p i = 10)) ∨ ((∃ i, p i = 3) ∧ (∃ i, p i = 10)) ∨ ((∃ i, p i = 4) ∧ (∃ i, p i = 11)) ∨ ((∃ i, p i = 4) ∧ (∃ i, p i = 12)) ∨ ((∃ i, p i = 5) ∧ (∃ i, p i = 12)) ∨ ((∃ i, p i = 6) ∧ (∃ i, p i = 13)) ∨ ((∃ i, p i = 6) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 7) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 8) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 8) ∧ (∃ i, p i = 15)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [14,  15,  16,  17,  18,  19,  20,  21,  22,  0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13] [(0, 9), (0, 16), (2, 9), (2, 10), (3, 10), (4, 11), (4, 12), (5, 12), (6, 13), (6, 14), (7, 14), (8, 0), (8, 15)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))))

lemma R14 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 0) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 6) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 7) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 8) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 8) ∧ (∃ i, p i = 15)) ∨ ((∃ i, p i = 9) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 10) ∧ (∃ i, p i = 17)) ∨ ((∃ i, p i = 10) ∧ (∃ i, p i = 18)) ∨ ((∃ i, p i = 11) ∧ (∃ i, p i = 18)) ∨ ((∃ i, p i = 12) ∧ (∃ i, p i = 19)) ∨ ((∃ i, p i = 12) ∧ (∃ i, p i = 20)) ∨ ((∃ i, p i = 13) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 13) ∧ (∃ i, p i = 20)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  0,  1,  2,  3,  4,  5,  6,  7,  8] [(0, 16), (6, 14), (7, 14), (8, 0), (8, 15), (9, 16), (10, 17), (10, 18), (11, 18), (12, 19), (12, 20), (13, 14), (13, 20)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))))

lemma R16 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 0) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 8) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 9) ∧ (∃ i, p i = 16)) ∨ ((∃ i, p i = 10) ∧ (∃ i, p i = 17)) ∨ ((∃ i, p i = 10) ∧ (∃ i, p i = 18)) ∨ ((∃ i, p i = 11) ∧ (∃ i, p i = 18)) ∨ ((∃ i, p i = 12) ∧ (∃ i, p i = 19)) ∨ ((∃ i, p i = 12) ∧ (∃ i, p i = 20)) ∨ ((∃ i, p i = 13) ∧ (∃ i, p i = 20)) ∨ ((∃ i, p i = 14) ∧ (∃ i, p i = 21)) ∨ ((∃ i, p i = 14) ∧ (∃ i, p i = 22)) ∨ ((∃ i, p i = 15) ∧ (∃ i, p i = 0)) ∨ ((∃ i, p i = 15) ∧ (∃ i, p i = 22)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  0,  1,  2,  3,  4,  5,  6] [(0, 16), (8, 0), (9, 16), (10, 17), (10, 18), (11, 18), (12, 19), (12, 20), (13, 20), (14, 21), (14, 22), (15, 0), (15, 22)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))))

lemma R34 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 1) ∧ (∃ i, p i = 5)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 6)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 7)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 8)) ∨ ((∃ i, p i = 4) ∧ (∃ i, p i = 5)) ∨ ((∃ i, p i = 4) ∧ (∃ i, p i = 12)) ∨ ((∃ i, p i = 11) ∧ (∃ i, p i = 12)) ∨ ((∃ i, p i = 16) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 17) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 19)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [12,  13,  14,  17,  20,  0,  3,  6,  9,  15,  18,  21,  1,  4,  7,  10,  16,  19,  22,  2,  5,  8,  11] [(1, 5), (1, 6), (1, 7), (1, 8), (4, 5), (4, 12), (11, 12), (16, 1), (17, 1), (18, 1), (18, 19)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))

lemma R37 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 1) ∧ (∃ i, p i = 6)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 7)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 8)) ∨ ((∃ i, p i = 5) ∧ (∃ i, p i = 6)) ∨ ((∃ i, p i = 12) ∧ (∃ i, p i = 13)) ∨ ((∃ i, p i = 12) ∧ (∃ i, p i = 20)) ∨ ((∃ i, p i = 16) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 17) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 19) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 19) ∧ (∃ i, p i = 20)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [9,  10,  11,  14,  17,  20,  0,  3,  6,  12,  15,  18,  21,  1,  4,  7,  13,  16,  19,  22,  2,  5,  8] [(1, 6), (1, 7), (1, 8), (5, 6), (12, 13), (12, 20), (16, 1), (17, 1), (18, 1), (19, 1), (19, 20)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))

lemma R40 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 1) ∧ (∃ i, p i = 7)) ∨ ((∃ i, p i = 1) ∧ (∃ i, p i = 8)) ∨ ((∃ i, p i = 6) ∧ (∃ i, p i = 7)) ∨ ((∃ i, p i = 6) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 13) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 16) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 17) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 19) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 20) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 20) ∧ (∃ i, p i = 21)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [6,  7,  8,  11,  14,  17,  20,  0,  3,  9,  12,  15,  18,  21,  1,  4,  10,  13,  16,  19,  22,  2,  5] [(1, 7), (1, 8), (6, 7), (6, 14), (13, 14), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (20, 21)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))

lemma R41 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 1) ∧ (∃ i, p i = 8)) ∨ ((∃ i, p i = 6) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 7) ∧ (∃ i, p i = 8)) ∨ ((∃ i, p i = 7) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 13) ∧ (∃ i, p i = 14)) ∨ ((∃ i, p i = 16) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 17) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 18) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 19) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 20) ∧ (∃ i, p i = 1)) ∨ ((∃ i, p i = 20) ∧ (∃ i, p i = 21)) := by
  obtain ⟨⟨u, w⟩, he, hu, hw⟩ := rf p hp [5,  6,  7,  10,  13,  16,  19,  22,  2,  8,  11,  14,  17,  20,  0,  3,  9,  12,  15,  18,  21,  1,  4] [(1, 8), (6, 14), (7, 8), (7, 14), (13, 14), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (20, 21)] (by decide) (by decide)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨hu, hw⟩)
  · exact Or.inr (Or.inl (⟨hu, hw⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hu, hw⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, hw⟩))))))))))

lemma SU2 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 2) :
    (∃ i, p i = 3) ∨ (∃ i, p i = 9) ∨ (∃ i, p i = 10) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 2 h
  rcases (by decide : ∀ w ∈ NN.getD 2 [], w = 3 ∨ w = 9 ∨ w = 10) w hw with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma SU3 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 3) :
    (∃ i, p i = 4) ∨ (∃ i, p i = 10) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 3 h
  rcases (by decide : ∀ w ∈ NN.getD 3 [], w = 4 ∨ w = 10) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU4 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 4) :
    (∃ i, p i = 5) ∨ (∃ i, p i = 11) ∨ (∃ i, p i = 12) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 4 h
  rcases (by decide : ∀ w ∈ NN.getD 4 [], w = 5 ∨ w = 11 ∨ w = 12) w hw with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma SU5 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 5) :
    (∃ i, p i = 6) ∨ (∃ i, p i = 12) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 5 h
  rcases (by decide : ∀ w ∈ NN.getD 5 [], w = 6 ∨ w = 12) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU6 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 6) :
    (∃ i, p i = 7) ∨ (∃ i, p i = 13) ∨ (∃ i, p i = 14) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 6 h
  rcases (by decide : ∀ w ∈ NN.getD 6 [], w = 7 ∨ w = 13 ∨ w = 14) w hw with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma SU7 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 7) :
    (∃ i, p i = 8) ∨ (∃ i, p i = 14) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 7 h
  rcases (by decide : ∀ w ∈ NN.getD 7 [], w = 8 ∨ w = 14) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU8 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 8) :
    (∃ i, p i = 0) ∨ (∃ i, p i = 15) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 8 h
  rcases (by decide : ∀ w ∈ NN.getD 8 [], w = 0 ∨ w = 15) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU9 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 9) :
    (∃ i, p i = 10) ∨ (∃ i, p i = 16) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 9 h
  rcases (by decide : ∀ w ∈ NN.getD 9 [], w = 10 ∨ w = 16) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU10 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 10) :
    (∃ i, p i = 11) ∨ (∃ i, p i = 17) ∨ (∃ i, p i = 18) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 10 h
  rcases (by decide : ∀ w ∈ NN.getD 10 [], w = 11 ∨ w = 17 ∨ w = 18) w hw with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma SU11 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 11) :
    (∃ i, p i = 12) ∨ (∃ i, p i = 18) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 11 h
  rcases (by decide : ∀ w ∈ NN.getD 11 [], w = 12 ∨ w = 18) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU12 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 12) :
    (∃ i, p i = 13) ∨ (∃ i, p i = 19) ∨ (∃ i, p i = 20) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 12 h
  rcases (by decide : ∀ w ∈ NN.getD 12 [], w = 13 ∨ w = 19 ∨ w = 20) w hw with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma SU13 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 13) :
    (∃ i, p i = 14) ∨ (∃ i, p i = 20) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 13 h
  rcases (by decide : ∀ w ∈ NN.getD 13 [], w = 14 ∨ w = 20) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU14 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 14) :
    (∃ i, p i = 15) ∨ (∃ i, p i = 21) ∨ (∃ i, p i = 22) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 14 h
  rcases (by decide : ∀ w ∈ NN.getD 14 [], w = 15 ∨ w = 21 ∨ w = 22) w hw with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma SU15 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 15) :
    (∃ i, p i = 0) ∨ (∃ i, p i = 22) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 15 h
  rcases (by decide : ∀ w ∈ NN.getD 15 [], w = 0 ∨ w = 22) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU16 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 16) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 17) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 16 h
  rcases (by decide : ∀ w ∈ NN.getD 16 [], w = 1 ∨ w = 17) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU17 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 17) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 18) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 17 h
  rcases (by decide : ∀ w ∈ NN.getD 17 [], w = 1 ∨ w = 18) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU18 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 18) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 19) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 18 h
  rcases (by decide : ∀ w ∈ NN.getD 18 [], w = 1 ∨ w = 19) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU19 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 19) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 20) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 19 h
  rcases (by decide : ∀ w ∈ NN.getD 19 [], w = 1 ∨ w = 20) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU20 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 20) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 21) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 20 h
  rcases (by decide : ∀ w ∈ NN.getD 20 [], w = 1 ∨ w = 21) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma SU21 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h : ∃ i, p i = 21) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 22) := by
  obtain ⟨w, hw, hS⟩ := succ p hp 21 h
  rcases (by decide : ∀ w ∈ NN.getD 21 [], w = 1 ∨ w = 22) w hw with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR3 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 3) (h : ∃ i, p i = 3) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 2) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 3 h0 h
  rcases (by decide : ∀ u < 23, 3 ∈ NN.getD u [] → u = 1 ∨ u = 2) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR4 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 4) (h : ∃ i, p i = 4) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 3) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 4 h0 h
  rcases (by decide : ∀ u < 23, 4 ∈ NN.getD u [] → u = 1 ∨ u = 3) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR5 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 5) (h : ∃ i, p i = 5) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 4) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 5 h0 h
  rcases (by decide : ∀ u < 23, 5 ∈ NN.getD u [] → u = 1 ∨ u = 4) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR6 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 6) (h : ∃ i, p i = 6) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 5) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 6 h0 h
  rcases (by decide : ∀ u < 23, 6 ∈ NN.getD u [] → u = 1 ∨ u = 5) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR7 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 7) (h : ∃ i, p i = 7) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 6) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 7 h0 h
  rcases (by decide : ∀ u < 23, 7 ∈ NN.getD u [] → u = 1 ∨ u = 6) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR8 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 8) (h : ∃ i, p i = 8) :
    (∃ i, p i = 1) ∨ (∃ i, p i = 7) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 8 h0 h
  rcases (by decide : ∀ u < 23, 8 ∈ NN.getD u [] → u = 1 ∨ u = 7) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR9 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 9) (h : ∃ i, p i = 9) :
    (∃ i, p i = 0) ∨ (∃ i, p i = 2) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 9 h0 h
  rcases (by decide : ∀ u < 23, 9 ∈ NN.getD u [] → u = 0 ∨ u = 2) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR10 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 10) (h : ∃ i, p i = 10) :
    (∃ i, p i = 2) ∨ (∃ i, p i = 3) ∨ (∃ i, p i = 9) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 10 h0 h
  rcases (by decide : ∀ u < 23, 10 ∈ NN.getD u [] → u = 2 ∨ u = 3 ∨ u = 9) u hu hv with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma PR11 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 11) (h : ∃ i, p i = 11) :
    (∃ i, p i = 4) ∨ (∃ i, p i = 10) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 11 h0 h
  rcases (by decide : ∀ u < 23, 11 ∈ NN.getD u [] → u = 4 ∨ u = 10) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR13 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 13) (h : ∃ i, p i = 13) :
    (∃ i, p i = 6) ∨ (∃ i, p i = 12) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 13 h0 h
  rcases (by decide : ∀ u < 23, 13 ∈ NN.getD u [] → u = 6 ∨ u = 12) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR15 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 15) (h : ∃ i, p i = 15) :
    (∃ i, p i = 8) ∨ (∃ i, p i = 14) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 15 h0 h
  rcases (by decide : ∀ u < 23, 15 ∈ NN.getD u [] → u = 8 ∨ u = 14) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR16 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 16) (h : ∃ i, p i = 16) :
    (∃ i, p i = 0) ∨ (∃ i, p i = 9) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 16 h0 h
  rcases (by decide : ∀ u < 23, 16 ∈ NN.getD u [] → u = 0 ∨ u = 9) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR17 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 17) (h : ∃ i, p i = 17) :
    (∃ i, p i = 10) ∨ (∃ i, p i = 16) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 17 h0 h
  rcases (by decide : ∀ u < 23, 17 ∈ NN.getD u [] → u = 10 ∨ u = 16) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR18 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 18) (h : ∃ i, p i = 18) :
    (∃ i, p i = 10) ∨ (∃ i, p i = 11) ∨ (∃ i, p i = 17) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 18 h0 h
  rcases (by decide : ∀ u < 23, 18 ∈ NN.getD u [] → u = 10 ∨ u = 11 ∨ u = 17) u hu hv with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma PR19 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 19) (h : ∃ i, p i = 19) :
    (∃ i, p i = 12) ∨ (∃ i, p i = 18) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 19 h0 h
  rcases (by decide : ∀ u < 23, 19 ∈ NN.getD u [] → u = 12 ∨ u = 18) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR21 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 21) (h : ∃ i, p i = 21) :
    (∃ i, p i = 14) ∨ (∃ i, p i = 20) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 21 h0 h
  rcases (by decide : ∀ u < 23, 21 ∈ NN.getD u [] → u = 14 ∨ u = 20) u hu hv with rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (hS)

lemma PR22 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 22) (h : ∃ i, p i = 22) :
    (∃ i, p i = 14) ∨ (∃ i, p i = 15) ∨ (∃ i, p i = 21) := by
  obtain ⟨u, hu, hv, hS⟩ := pred p hp 22 h0 h
  rcases (by decide : ∀ u < 23, 22 ∈ NN.getD u [] → u = 14 ∨ u = 15 ∨ u = 21) u hu hv with rfl | rfl | rfl
  · exact Or.inl (hS)
  · exact Or.inr (Or.inl (hS))
  · exact Or.inr (Or.inr (hS))

lemma core (p q : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) [])
    (hq : ∀ i, q (i+1) ∈ NN.getD (q i) []) (hp0 : p 0 = 0) (hq0 : q 0 = 1)
    (hd : ∀ v, (∃ i, p i = v) → (∃ i, q i = v) → False) : False := by
  have p0 : ∃ i, p i = 0 := ⟨0, hp0⟩
  have q1 : ∃ i, q i = 1 := ⟨0, hq0⟩
  rcases R0 p hp with ⟨p8, p0⟩ | ⟨p15, p0⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p21, p1⟩ | ⟨p22, p0⟩ | ⟨p22, p1⟩
  next =>
    rcases PR8 p hp (by rw [hp0]; decide) p8 with p1 | p7
    · exact hd 1 p1 q1
    next =>
      rcases PR7 p hp (by rw [hp0]; decide) p7 with p1 | p6
      · exact hd 1 p1 q1
      next =>
        rcases PR6 p hp (by rw [hp0]; decide) p6 with p1 | p5
        · exact hd 1 p1 q1
        next =>
          rcases PR5 p hp (by rw [hp0]; decide) p5 with p1 | p4
          · exact hd 1 p1 q1
          next =>
            rcases PR4 p hp (by rw [hp0]; decide) p4 with p1 | p3
            · exact hd 1 p1 q1
            next =>
              rcases PR3 p hp (by rw [hp0]; decide) p3 with p1 | p2
              · exact hd 1 p1 q1
              next =>
                rcases R2 q hq with ⟨q0, q2⟩ | ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q1, q4⟩ | ⟨q1, q5⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 3 p3 q3
                · exact hd 4 p4 q4
                · exact hd 5 p5 q5
                · exact hd 6 p6 q6
                · exact hd 7 p7 q7
                · exact hd 8 p8 q8
  next =>
    rcases PR15 p hp (by rw [hp0]; decide) p15 with p8 | p14
    next =>
      rcases PR8 p hp (by rw [hp0]; decide) p8 with p1 | p7
      · exact hd 1 p1 q1
      next =>
        rcases PR7 p hp (by rw [hp0]; decide) p7 with p1 | p6
        · exact hd 1 p1 q1
        next =>
          rcases PR6 p hp (by rw [hp0]; decide) p6 with p1 | p5
          · exact hd 1 p1 q1
          next =>
            rcases PR5 p hp (by rw [hp0]; decide) p5 with p1 | p4
            · exact hd 1 p1 q1
            next =>
              rcases PR4 p hp (by rw [hp0]; decide) p4 with p1 | p3
              · exact hd 1 p1 q1
              next =>
                rcases PR3 p hp (by rw [hp0]; decide) p3 with p1 | p2
                · exact hd 1 p1 q1
                next =>
                  rcases R2 q hq with ⟨q0, q2⟩ | ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q1, q4⟩ | ⟨q1, q5⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 5 p5 q5
                  · exact hd 6 p6 q6
                  · exact hd 7 p7 q7
                  · exact hd 8 p8 q8
    next =>
      rcases R1 p hp with ⟨p0, p2⟩ | ⟨p0, p9⟩ | ⟨p0, p16⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p21, p1⟩ | ⟨p22, p1⟩
      next =>
        rcases SU2 p hp p2 with p3 | p9 | p10
        next =>
          rcases SU3 p hp p3 with p4 | p10
          next =>
            rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
            · exact hd 0 p0 q0
            · exact hd 0 p0 q0
            · exact hd 2 p2 q2
            · exact hd 2 p2 q2
            · exact hd 3 p3 q3
            · exact hd 4 p4 q4
            · exact hd 4 p4 q4
            next =>
              rcases R34 p hp with ⟨p1, p5⟩ | ⟨p1, p6⟩ | ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p4, p5⟩ | ⟨p4, p12⟩ | ⟨p11, p12⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p18, p19⟩
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 5 p5 q5
              · exact hd 12 p12 q12
              · exact hd 12 p12 q12
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              next =>
                rcases R37 p hp with ⟨p1, p6⟩ | ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p5, p6⟩ | ⟨p12, p13⟩ | ⟨p12, p20⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p19, p20⟩
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 5 p5 q5
                · exact hd 12 p12 q12
                · exact hd 12 p12 q12
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU4 p hp p4 with p5 | p11 | p12
                    · exact hd 5 p5 q5
                    next =>
                      rcases SU21 p hp p21 with p1 | p22
                      · exact hd 1 p1 q1
                      next =>
                        rcases SU12 q hq q12 with q13 | q19 | q20
                        next =>
                          rcases SU13 q hq q13 with q14 | q20
                          · exact hd 14 p14 q14
                          · exact hd 20 p20 q20
                        · exact hd 19 p19 q19
                        · exact hd 20 p20 q20
                    · exact hd 12 p12 q12
            next =>
              rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 6 p6 q6
              · exact hd 6 p6 q6
              · exact hd 13 p13 q13
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              next =>
                rcases SU13 q hq q13 with q14 | q20
                · exact hd 14 p14 q14
                · exact hd 20 p20 q20
            · exact hd 14 p14 q14
            · exact hd 14 p14 q14
            · exact hd 0 p0 q0
            · exact hd 15 p15 q15
          next =>
            rcases SU10 p hp p10 with p11 | p17 | p18
            next =>
              rcases SU11 p hp p11 with p12 | p18
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 3 p3 q3
                · exact hd 11 p11 q11
                · exact hd 12 p12 q12
                · exact hd 12 p12 q12
                next =>
                  rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 6 p6 q6
                  · exact hd 6 p6 q6
                  · exact hd 13 p13 q13
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU13 q hq q13 with q14 | q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                · exact hd 15 p15 q15
              next =>
                rcases SU18 p hp p18 with p1 | p19
                · exact hd 1 p1 q1
                next =>
                  rcases SU19 p hp p19 with p1 | p20
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU20 p hp p20 with p1 | p21
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU21 p hp p21 with p1 | p22
                      · exact hd 1 p1 q1
                      next =>
                        rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                        · exact hd 0 p0 q0
                        · exact hd 14 p14 q14
                        · exact hd 14 p14 q14
                        · exact hd 0 p0 q0
                        · exact hd 15 p15 q15
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                        · exact hd 10 p10 q10
                        · exact hd 10 p10 q10
                        · exact hd 11 p11 q11
                        · exact hd 19 p19 q19
                        · exact hd 20 p20 q20
                        · exact hd 14 p14 q14
                        · exact hd 20 p20 q20
            next =>
              rcases SU17 p hp p17 with p1 | p18
              · exact hd 1 p1 q1
              next =>
                rcases SU18 p hp p18 with p1 | p19
                · exact hd 1 p1 q1
                next =>
                  rcases SU19 p hp p19 with p1 | p20
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU20 p hp p20 with p1 | p21
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU21 p hp p21 with p1 | p22
                      · exact hd 1 p1 q1
                      next =>
                        rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                        · exact hd 0 p0 q0
                        · exact hd 15 p15 q15
                        next =>
                          rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                          · exact hd 0 p0 q0
                          · exact hd 14 p14 q14
                          · exact hd 14 p14 q14
                          · exact hd 0 p0 q0
                          · exact hd 15 p15 q15
                          next =>
                            rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                            · exact hd 0 p0 q0
                            · exact hd 2 p2 q2
                          · exact hd 10 p10 q10
                          · exact hd 10 p10 q10
                          · exact hd 18 p18 q18
                          · exact hd 19 p19 q19
                          · exact hd 20 p20 q20
                          · exact hd 14 p14 q14
                          · exact hd 20 p20 q20
                        · exact hd 17 p17 q17
                        · exact hd 18 p18 q18
                        · exact hd 19 p19 q19
                        · exact hd 20 p20 q20
                        · exact hd 21 p21 q21
                        · exact hd 22 p22 q22
                        · exact hd 22 p22 q22
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU21 p hp p21 with p1 | p22
                    · exact hd 1 p1 q1
                    next =>
                      rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                      · exact hd 0 p0 q0
                      · exact hd 14 p14 q14
                      · exact hd 14 p14 q14
                      · exact hd 0 p0 q0
                      · exact hd 15 p15 q15
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                      · exact hd 10 p10 q10
                      · exact hd 10 p10 q10
                      · exact hd 18 p18 q18
                      · exact hd 19 p19 q19
                      · exact hd 20 p20 q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
        next =>
          rcases SU9 p hp p9 with p10 | p16
          next =>
            rcases SU10 p hp p10 with p11 | p17 | p18
            next =>
              rcases SU11 p hp p11 with p12 | p18
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 10 p10 q10
                · exact hd 11 p11 q11
                · exact hd 12 p12 q12
                · exact hd 12 p12 q12
                next =>
                  rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 6 p6 q6
                  · exact hd 6 p6 q6
                  · exact hd 13 p13 q13
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  next =>
                    rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                    · exact hd 0 p0 q0
                    · exact hd 14 p14 q14
                    · exact hd 14 p14 q14
                    · exact hd 0 p0 q0
                    · exact hd 15 p15 q15
                    · exact hd 9 p9 q9
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 11 p11 q11
                    · exact hd 12 p12 q12
                    · exact hd 12 p12 q12
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                · exact hd 15 p15 q15
              next =>
                rcases SU18 p hp p18 with p1 | p19
                · exact hd 1 p1 q1
                next =>
                  rcases SU19 p hp p19 with p1 | p20
                  · exact hd 1 p1 q1
                  next =>
                    rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                    · exact hd 0 p0 q0
                    · exact hd 14 p14 q14
                    · exact hd 14 p14 q14
                    · exact hd 0 p0 q0
                    · exact hd 15 p15 q15
                    · exact hd 9 p9 q9
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 11 p11 q11
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
            next =>
              rcases SU17 p hp p17 with p1 | p18
              · exact hd 1 p1 q1
              next =>
                rcases SU18 p hp p18 with p1 | p19
                · exact hd 1 p1 q1
                next =>
                  rcases SU19 p hp p19 with p1 | p20
                  · exact hd 1 p1 q1
                  next =>
                    rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                    · exact hd 0 p0 q0
                    · exact hd 14 p14 q14
                    · exact hd 14 p14 q14
                    · exact hd 0 p0 q0
                    · exact hd 15 p15 q15
                    · exact hd 9 p9 q9
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                  · exact hd 0 p0 q0
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 20 p20 q20
          next =>
            rcases SU16 p hp p16 with p1 | p17
            · exact hd 1 p1 q1
            next =>
              rcases SU17 p hp p17 with p1 | p18
              · exact hd 1 p1 q1
              next =>
                rcases SU18 p hp p18 with p1 | p19
                · exact hd 1 p1 q1
                next =>
                  rcases SU19 p hp p19 with p1 | p20
                  · exact hd 1 p1 q1
                  next =>
                    rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                    · exact hd 0 p0 q0
                    · exact hd 14 p14 q14
                    · exact hd 14 p14 q14
                    · exact hd 0 p0 q0
                    · exact hd 15 p15 q15
                    · exact hd 9 p9 q9
                    · exact hd 17 p17 q17
                    · exact hd 18 p18 q18
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
        next =>
          rcases SU10 p hp p10 with p11 | p17 | p18
          next =>
            rcases SU11 p hp p11 with p12 | p18
            next =>
              rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
              · exact hd 0 p0 q0
              · exact hd 0 p0 q0
              · exact hd 2 p2 q2
              · exact hd 2 p2 q2
              · exact hd 10 p10 q10
              · exact hd 11 p11 q11
              · exact hd 12 p12 q12
              · exact hd 12 p12 q12
              next =>
                rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 6 p6 q6
                · exact hd 6 p6 q6
                · exact hd 13 p13 q13
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                next =>
                  rcases SU13 q hq q13 with q14 | q20
                  · exact hd 14 p14 q14
                  · exact hd 20 p20 q20
              · exact hd 14 p14 q14
              · exact hd 14 p14 q14
              · exact hd 0 p0 q0
              · exact hd 15 p15 q15
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU21 p hp p21 with p1 | p22
                    · exact hd 1 p1 q1
                    next =>
                      rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                      · exact hd 0 p0 q0
                      · exact hd 14 p14 q14
                      · exact hd 14 p14 q14
                      · exact hd 0 p0 q0
                      · exact hd 15 p15 q15
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                      · exact hd 10 p10 q10
                      · exact hd 10 p10 q10
                      · exact hd 11 p11 q11
                      · exact hd 19 p19 q19
                      · exact hd 20 p20 q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
          next =>
            rcases SU17 p hp p17 with p1 | p18
            · exact hd 1 p1 q1
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU21 p hp p21 with p1 | p22
                    · exact hd 1 p1 q1
                    next =>
                      rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                      · exact hd 0 p0 q0
                      · exact hd 15 p15 q15
                      next =>
                        rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                        · exact hd 0 p0 q0
                        · exact hd 14 p14 q14
                        · exact hd 14 p14 q14
                        · exact hd 0 p0 q0
                        · exact hd 15 p15 q15
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                        · exact hd 10 p10 q10
                        · exact hd 10 p10 q10
                        · exact hd 18 p18 q18
                        · exact hd 19 p19 q19
                        · exact hd 20 p20 q20
                        · exact hd 14 p14 q14
                        · exact hd 20 p20 q20
                      · exact hd 17 p17 q17
                      · exact hd 18 p18 q18
                      · exact hd 19 p19 q19
                      · exact hd 20 p20 q20
                      · exact hd 21 p21 q21
                      · exact hd 22 p22 q22
                      · exact hd 22 p22 q22
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases SU21 p hp p21 with p1 | p22
                  · exact hd 1 p1 q1
                  next =>
                    rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                    · exact hd 0 p0 q0
                    · exact hd 14 p14 q14
                    · exact hd 14 p14 q14
                    · exact hd 0 p0 q0
                    · exact hd 15 p15 q15
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
      next =>
        rcases SU9 p hp p9 with p10 | p16
        next =>
          rcases SU10 p hp p10 with p11 | p17 | p18
          next =>
            rcases SU11 p hp p11 with p12 | p18
            next =>
              rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
              · exact hd 0 p0 q0
              · exact hd 0 p0 q0
              · exact hd 9 p9 q9
              · exact hd 10 p10 q10
              · exact hd 10 p10 q10
              · exact hd 11 p11 q11
              · exact hd 12 p12 q12
              · exact hd 12 p12 q12
              next =>
                rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 6 p6 q6
                · exact hd 6 p6 q6
                · exact hd 13 p13 q13
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                next =>
                  rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                  · exact hd 0 p0 q0
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  · exact hd 14 p14 q14
                  · exact hd 20 p20 q20
              · exact hd 14 p14 q14
              · exact hd 14 p14 q14
              · exact hd 0 p0 q0
              · exact hd 15 p15 q15
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                  · exact hd 0 p0 q0
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 20 p20 q20
          next =>
            rcases SU17 p hp p17 with p1 | p18
            · exact hd 1 p1 q1
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                  · exact hd 0 p0 q0
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 20 p20 q20
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                · exact hd 0 p0 q0
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                · exact hd 15 p15 q15
                · exact hd 9 p9 q9
                · exact hd 10 p10 q10
                · exact hd 10 p10 q10
                · exact hd 18 p18 q18
                · exact hd 19 p19 q19
                · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 20 p20 q20
        next =>
          rcases SU16 p hp p16 with p1 | p17
          · exact hd 1 p1 q1
          next =>
            rcases SU17 p hp p17 with p1 | p18
            · exact hd 1 p1 q1
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                  · exact hd 0 p0 q0
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
                  · exact hd 9 p9 q9
                  · exact hd 17 p17 q17
                  · exact hd 18 p18 q18
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 20 p20 q20
      next =>
        rcases SU16 p hp p16 with p1 | p17
        · exact hd 1 p1 q1
        next =>
          rcases SU17 p hp p17 with p1 | p18
          · exact hd 1 p1 q1
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases R14 q hq with ⟨q0, q16⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q14⟩ | ⟨q13, q20⟩
                · exact hd 0 p0 q0
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                · exact hd 15 p15 q15
                · exact hd 16 p16 q16
                · exact hd 17 p17 q17
                · exact hd 18 p18 q18
                · exact hd 18 p18 q18
                · exact hd 19 p19 q19
                · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 20 p20 q20
      · exact hd 1 p1 q1
      · exact hd 1 p1 q1
      · exact hd 1 p1 q1
      · exact hd 1 p1 q1
      · exact hd 1 p1 q1
      · exact hd 1 p1 q1
      · exact hd 1 p1 q1
  · exact hd 1 p1 q1
  · exact hd 1 p1 q1
  · exact hd 1 p1 q1
  · exact hd 1 p1 q1
  · exact hd 1 p1 q1
  · exact hd 1 p1 q1
  next =>
    rcases R1 p hp with ⟨p0, p2⟩ | ⟨p0, p9⟩ | ⟨p0, p16⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p21, p1⟩ | ⟨p22, p1⟩
    next =>
      rcases SU2 p hp p2 with p3 | p9 | p10
      next =>
        rcases SU3 p hp p3 with p4 | p10
        next =>
          rcases SU4 p hp p4 with p5 | p11 | p12
          next =>
            rcases SU5 p hp p5 with p6 | p12
            next =>
              rcases R2 q hq with ⟨q0, q2⟩ | ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q1, q4⟩ | ⟨q1, q5⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩
              · exact hd 0 p0 q0
              · exact hd 0 p0 q0
              · exact hd 0 p0 q0
              · exact hd 2 p2 q2
              · exact hd 3 p3 q3
              · exact hd 4 p4 q4
              · exact hd 5 p5 q5
              · exact hd 6 p6 q6
              next =>
                rcases SU6 p hp p6 with p7 | p13 | p14
                · exact hd 7 p7 q7
                next =>
                  rcases SU13 p hp p13 with p14 | p20
                  next =>
                    rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                    · exact hd 2 p2 q2
                    · exact hd 3 p3 q3
                    · exact hd 4 p4 q4
                    · exact hd 4 p4 q4
                    · exact hd 5 p5 q5
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 14 p14 q14
                    · exact hd 0 p0 q0
                    next =>
                      rcases SU15 q hq q15 with q0 | q22
                      · exact hd 0 p0 q0
                      · exact hd 22 p22 q22
                  next =>
                    rcases SU20 p hp p20 with p1 | p21
                    · exact hd 1 p1 q1
                    next =>
                      rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      · exact hd 4 p4 q4
                      · exact hd 4 p4 q4
                      · exact hd 5 p5 q5
                      · exact hd 6 p6 q6
                      · exact hd 6 p6 q6
                      next =>
                        rcases SU14 q hq q14 with q15 | q21 | q22
                        next =>
                          rcases SU15 q hq q15 with q0 | q22
                          · exact hd 0 p0 q0
                          · exact hd 22 p22 q22
                        · exact hd 21 p21 q21
                        · exact hd 22 p22 q22
                      · exact hd 0 p0 q0
                      next =>
                        rcases SU15 q hq q15 with q0 | q22
                        · exact hd 0 p0 q0
                        · exact hd 22 p22 q22
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 4 p4 q4
                  · exact hd 5 p5 q5
                  · exact hd 6 p6 q6
                  · exact hd 6 p6 q6
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  next =>
                    rcases SU15 q hq q15 with q0 | q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
              next =>
                rcases SU8 q hq q8 with q0 | q15
                · exact hd 0 p0 q0
                next =>
                  rcases SU15 q hq q15 with q0 | q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
            next =>
              rcases PR22 p hp (by rw [hp0]; decide) p22 with p14 | p15 | p21
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 3 p3 q3
                · exact hd 4 p4 q4
                · exact hd 4 p4 q4
                · exact hd 5 p5 q5
                next =>
                  rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 6 p6 q6
                  · exact hd 6 p6 q6
                  · exact hd 13 p13 q13
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU13 q hq q13 with q14 | q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                next =>
                  rcases SU15 q hq q15 with q0 | q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
              next =>
                rcases PR15 p hp (by rw [hp0]; decide) p15 with p8 | p14
                next =>
                  rcases PR8 p hp (by rw [hp0]; decide) p8 with p1 | p7
                  · exact hd 1 p1 q1
                  next =>
                    rcases PR7 p hp (by rw [hp0]; decide) p7 with p1 | p6
                    · exact hd 1 p1 q1
                    next =>
                      rcases R2 q hq with ⟨q0, q2⟩ | ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q1, q4⟩ | ⟨q1, q5⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      · exact hd 4 p4 q4
                      · exact hd 5 p5 q5
                      · exact hd 6 p6 q6
                      · exact hd 7 p7 q7
                      · exact hd 8 p8 q8
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 4 p4 q4
                  · exact hd 5 p5 q5
                  next =>
                    rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 13 p13 q13
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
              next =>
                rcases PR21 p hp (by rw [hp0]; decide) p21 with p14 | p20
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 4 p4 q4
                  · exact hd 5 p5 q5
                  next =>
                    rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 13 p13 q13
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  next =>
                    rcases SU15 q hq q15 with q0 | q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
                next =>
                  rcases R2 q hq with ⟨q0, q2⟩ | ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q1, q4⟩ | ⟨q1, q5⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 5 p5 q5
                  next =>
                    rcases SU6 q hq q6 with q7 | q13 | q14
                    next =>
                      rcases SU7 q hq q7 with q8 | q14
                      next =>
                        rcases SU8 q hq q8 with q0 | q15
                        · exact hd 0 p0 q0
                        next =>
                          rcases SU15 q hq q15 with q0 | q22
                          · exact hd 0 p0 q0
                          · exact hd 22 p22 q22
                      next =>
                        rcases SU14 q hq q14 with q15 | q21 | q22
                        next =>
                          rcases SU15 q hq q15 with q0 | q22
                          · exact hd 0 p0 q0
                          · exact hd 22 p22 q22
                        · exact hd 21 p21 q21
                        · exact hd 22 p22 q22
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      next =>
                        rcases SU14 q hq q14 with q15 | q21 | q22
                        next =>
                          rcases SU15 q hq q15 with q0 | q22
                          · exact hd 0 p0 q0
                          · exact hd 22 p22 q22
                        · exact hd 21 p21 q21
                        · exact hd 22 p22 q22
                      · exact hd 20 p20 q20
                    next =>
                      rcases SU14 q hq q14 with q15 | q21 | q22
                      next =>
                        rcases SU15 q hq q15 with q0 | q22
                        · exact hd 0 p0 q0
                        · exact hd 22 p22 q22
                      · exact hd 21 p21 q21
                      · exact hd 22 p22 q22
                  next =>
                    rcases SU7 q hq q7 with q8 | q14
                    next =>
                      rcases SU8 q hq q8 with q0 | q15
                      · exact hd 0 p0 q0
                      next =>
                        rcases SU15 q hq q15 with q0 | q22
                        · exact hd 0 p0 q0
                        · exact hd 22 p22 q22
                    next =>
                      rcases SU14 q hq q14 with q15 | q21 | q22
                      next =>
                        rcases SU15 q hq q15 with q0 | q22
                        · exact hd 0 p0 q0
                        · exact hd 22 p22 q22
                      · exact hd 21 p21 q21
                      · exact hd 22 p22 q22
                  next =>
                    rcases SU8 q hq q8 with q0 | q15
                    · exact hd 0 p0 q0
                    next =>
                      rcases SU15 q hq q15 with q0 | q22
                      · exact hd 0 p0 q0
                      · exact hd 22 p22 q22
          next =>
            rcases SU11 p hp p11 with p12 | p18
            next =>
              rcases PR22 p hp (by rw [hp0]; decide) p22 with p14 | p15 | p21
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 3 p3 q3
                · exact hd 4 p4 q4
                · exact hd 4 p4 q4
                · exact hd 12 p12 q12
                next =>
                  rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 6 p6 q6
                  · exact hd 6 p6 q6
                  · exact hd 13 p13 q13
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU13 q hq q13 with q14 | q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                next =>
                  rcases SU15 q hq q15 with q0 | q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
              next =>
                rcases PR15 p hp (by rw [hp0]; decide) p15 with p8 | p14
                next =>
                  rcases PR8 p hp (by rw [hp0]; decide) p8 with p1 | p7
                  · exact hd 1 p1 q1
                  next =>
                    rcases PR7 p hp (by rw [hp0]; decide) p7 with p1 | p6
                    · exact hd 1 p1 q1
                    next =>
                      rcases R6 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q6⟩ | ⟨q5, q12⟩
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      · exact hd 6 p6 q6
                      · exact hd 7 p7 q7
                      · exact hd 8 p8 q8
                      · exact hd 2 p2 q2
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      · exact hd 4 p4 q4
                      · exact hd 4 p4 q4
                      · exact hd 6 p6 q6
                      · exact hd 12 p12 q12
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 4 p4 q4
                  · exact hd 12 p12 q12
                  next =>
                    rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 13 p13 q13
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
              next =>
                rcases PR21 p hp (by rw [hp0]; decide) p21 with p14 | p20
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 4 p4 q4
                  · exact hd 12 p12 q12
                  next =>
                    rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 13 p13 q13
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  next =>
                    rcases SU15 q hq q15 with q0 | q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                  next =>
                    rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                    · exact hd 2 p2 q2
                    · exact hd 3 p3 q3
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                  next =>
                    rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                    · exact hd 2 p2 q2
                    · exact hd 3 p3 q3
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    next =>
                      rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                      · exact hd 0 p0 q0
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                    next =>
                      rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                      next =>
                        rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                        · exact hd 2 p2 q2
                        · exact hd 3 p3 q3
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                      · exact hd 18 p18 q18
                      · exact hd 11 p11 q11
                      · exact hd 19 p19 q19
                      · exact hd 20 p20 q20
                      · exact hd 20 p20 q20
                      · exact hd 21 p21 q21
                      · exact hd 22 p22 q22
                      · exact hd 0 p0 q0
                      · exact hd 22 p22 q22
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 22 p22 q22
          next =>
            rcases SU12 p hp p12 with p13 | p19 | p20
            next =>
              rcases SU13 p hp p13 with p14 | p20
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 3 p3 q3
                · exact hd 4 p4 q4
                · exact hd 4 p4 q4
                · exact hd 12 p12 q12
                · exact hd 13 p13 q13
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                next =>
                  rcases SU15 q hq q15 with q0 | q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 4 p4 q4
                  · exact hd 4 p4 q4
                  · exact hd 12 p12 q12
                  · exact hd 13 p13 q13
                  next =>
                    rcases SU14 q hq q14 with q15 | q21 | q22
                    next =>
                      rcases SU15 q hq q15 with q0 | q22
                      · exact hd 0 p0 q0
                      · exact hd 22 p22 q22
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                  next =>
                    rcases SU14 q hq q14 with q15 | q21 | q22
                    next =>
                      rcases SU15 q hq q15 with q0 | q22
                      · exact hd 0 p0 q0
                      · exact hd 22 p22 q22
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  next =>
                    rcases SU15 q hq q15 with q0 | q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                    · exact hd 0 p0 q0
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                  next =>
                    rcases PR17 q hq (by rw [hq0]; decide) q17 with q10 | q16
                    next =>
                      rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                    next =>
                      rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                      · exact hd 0 p0 q0
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                  next =>
                    rcases PR18 q hq (by rw [hq0]; decide) q18 with q10 | q11 | q17
                    next =>
                      rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                    next =>
                      rcases PR11 q hq (by rw [hq0]; decide) q11 with q4 | q10
                      · exact hd 4 p4 q4
                      next =>
                        rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                        · exact hd 2 p2 q2
                        · exact hd 3 p3 q3
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                    next =>
                      rcases PR17 q hq (by rw [hq0]; decide) q17 with q10 | q16
                      next =>
                        rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                        · exact hd 2 p2 q2
                        · exact hd 3 p3 q3
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                      next =>
                        rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                        · exact hd 0 p0 q0
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 22 p22 q22
            next =>
              rcases SU20 p hp p20 with p1 | p21
              · exact hd 1 p1 q1
              next =>
                rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                next =>
                  rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                next =>
                  rcases PR17 q hq (by rw [hq0]; decide) q17 with q10 | q16
                  next =>
                    rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                    · exact hd 2 p2 q2
                    · exact hd 3 p3 q3
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                  next =>
                    rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                    · exact hd 0 p0 q0
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                next =>
                  rcases PR18 q hq (by rw [hq0]; decide) q18 with q10 | q11 | q17
                  next =>
                    rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                    · exact hd 2 p2 q2
                    · exact hd 3 p3 q3
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                  next =>
                    rcases PR11 q hq (by rw [hq0]; decide) q11 with q4 | q10
                    · exact hd 4 p4 q4
                    next =>
                      rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                  next =>
                    rcases PR17 q hq (by rw [hq0]; decide) q17 with q10 | q16
                    next =>
                      rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                    next =>
                      rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                      · exact hd 0 p0 q0
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                next =>
                  rcases PR19 q hq (by rw [hq0]; decide) q19 with q12 | q18
                  · exact hd 12 p12 q12
                  next =>
                    rcases PR18 q hq (by rw [hq0]; decide) q18 with q10 | q11 | q17
                    next =>
                      rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                    next =>
                      rcases PR11 q hq (by rw [hq0]; decide) q11 with q4 | q10
                      · exact hd 4 p4 q4
                      next =>
                        rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                        · exact hd 2 p2 q2
                        · exact hd 3 p3 q3
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                    next =>
                      rcases PR17 q hq (by rw [hq0]; decide) q17 with q10 | q16
                      next =>
                        rcases PR10 q hq (by rw [hq0]; decide) q10 with q2 | q3 | q9
                        · exact hd 2 p2 q2
                        · exact hd 3 p3 q3
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                      next =>
                        rcases PR16 q hq (by rw [hq0]; decide) q16 with q0 | q9
                        · exact hd 0 p0 q0
                        next =>
                          rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                          · exact hd 0 p0 q0
                          · exact hd 2 p2 q2
                · exact hd 20 p20 q20
                · exact hd 21 p21 q21
                · exact hd 22 p22 q22
                · exact hd 22 p22 q22
        next =>
          rcases SU10 p hp p10 with p11 | p17 | p18
          next =>
            rcases SU11 p hp p11 with p12 | p18
            next =>
              rcases PR22 p hp (by rw [hp0]; decide) p22 with p14 | p15 | p21
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 3 p3 q3
                · exact hd 11 p11 q11
                · exact hd 12 p12 q12
                · exact hd 12 p12 q12
                next =>
                  rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 6 p6 q6
                  · exact hd 6 p6 q6
                  · exact hd 13 p13 q13
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  next =>
                    rcases SU13 q hq q13 with q14 | q20
                    · exact hd 14 p14 q14
                    · exact hd 20 p20 q20
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                next =>
                  rcases SU15 q hq q15 with q0 | q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
              next =>
                rcases PR15 p hp (by rw [hp0]; decide) p15 with p8 | p14
                next =>
                  rcases PR8 p hp (by rw [hp0]; decide) p8 with p1 | p7
                  · exact hd 1 p1 q1
                  next =>
                    rcases PR7 p hp (by rw [hp0]; decide) p7 with p1 | p6
                    · exact hd 1 p1 q1
                    next =>
                      rcases R6 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q6⟩ | ⟨q5, q12⟩
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      · exact hd 6 p6 q6
                      · exact hd 7 p7 q7
                      · exact hd 8 p8 q8
                      · exact hd 2 p2 q2
                      · exact hd 2 p2 q2
                      · exact hd 3 p3 q3
                      · exact hd 11 p11 q11
                      · exact hd 12 p12 q12
                      · exact hd 6 p6 q6
                      · exact hd 12 p12 q12
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  next =>
                    rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 13 p13 q13
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  · exact hd 15 p15 q15
              next =>
                rcases PR21 p hp (by rw [hp0]; decide) p21 with p14 | p20
                next =>
                  rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                  · exact hd 2 p2 q2
                  · exact hd 3 p3 q3
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  next =>
                    rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 6 p6 q6
                    · exact hd 6 p6 q6
                    · exact hd 13 p13 q13
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    · exact hd 1 p1 q1
                    next =>
                      rcases SU13 q hq q13 with q14 | q20
                      · exact hd 14 p14 q14
                      · exact hd 20 p20 q20
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 0 p0 q0
                  next =>
                    rcases SU15 q hq q15 with q0 | q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 11 p11 q11
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
          next =>
            rcases SU17 p hp p17 with p1 | p18
            · exact hd 1 p1 q1
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    next =>
                      rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                      · exact hd 0 p0 q0
                      · exact hd 0 p0 q0
                      next =>
                        rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                        · exact hd 0 p0 q0
                        · exact hd 2 p2 q2
                      · exact hd 10 p10 q10
                      · exact hd 10 p10 q10
                      · exact hd 18 p18 q18
                      · exact hd 19 p19 q19
                      · exact hd 20 p20 q20
                      · exact hd 20 p20 q20
                      · exact hd 21 p21 q21
                      · exact hd 22 p22 q22
                      · exact hd 0 p0 q0
                      · exact hd 22 p22 q22
                    · exact hd 17 p17 q17
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 22 p22 q22
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
      next =>
        rcases SU9 p hp p9 with p10 | p16
        next =>
          rcases SU10 p hp p10 with p11 | p17 | p18
          next =>
            rcases SU11 p hp p11 with p12 | p18
            next =>
              rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
              · exact hd 0 p0 q0
              · exact hd 0 p0 q0
              · exact hd 9 p9 q9
              · exact hd 10 p10 q10
              · exact hd 10 p10 q10
              · exact hd 11 p11 q11
              · exact hd 12 p12 q12
              · exact hd 12 p12 q12
              next =>
                rcases R37 p hp with ⟨p1, p6⟩ | ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p5, p6⟩ | ⟨p12, p13⟩ | ⟨p12, p20⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p19, p20⟩
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                next =>
                  rcases PR13 q hq (by rw [hq0]; decide) q13 with q6 | q12
                  · exact hd 6 p6 q6
                  · exact hd 12 p12 q12
                · exact hd 13 p13 q13
                · exact hd 20 p20 q20
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 20 p20 q20
              next =>
                rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                next =>
                  rcases R41 p hp with ⟨p1, p8⟩ | ⟨p6, p14⟩ | ⟨p7, p8⟩ | ⟨p7, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                  · exact hd 1 p1 q1
                  · exact hd 14 p14 q14
                  next =>
                    rcases R6 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q6⟩ | ⟨q5, q12⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    · exact hd 6 p6 q6
                    · exact hd 7 p7 q7
                    · exact hd 8 p8 q8
                    · exact hd 2 p2 q2
                    · exact hd 2 p2 q2
                    · exact hd 10 p10 q10
                    · exact hd 11 p11 q11
                    · exact hd 12 p12 q12
                    · exact hd 6 p6 q6
                    · exact hd 12 p12 q12
                  · exact hd 14 p14 q14
                  · exact hd 14 p14 q14
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 1 p1 q1
                  · exact hd 21 p21 q21
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 21 p21 q21
              · exact hd 22 p22 q22
              · exact hd 0 p0 q0
              · exact hd 22 p22 q22
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    · exact hd 9 p9 q9
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 11 p11 q11
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
          next =>
            rcases SU17 p hp p17 with p1 | p18
            · exact hd 1 p1 q1
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    · exact hd 9 p9 q9
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
        next =>
          rcases SU16 p hp p16 with p1 | p17
          · exact hd 1 p1 q1
          next =>
            rcases SU17 p hp p17 with p1 | p18
            · exact hd 1 p1 q1
            next =>
              rcases SU18 p hp p18 with p1 | p19
              · exact hd 1 p1 q1
              next =>
                rcases SU19 p hp p19 with p1 | p20
                · exact hd 1 p1 q1
                next =>
                  rcases SU20 p hp p20 with p1 | p21
                  · exact hd 1 p1 q1
                  next =>
                    rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    · exact hd 16 p16 q16
                    · exact hd 17 p17 q17
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 22 p22 q22
      next =>
        rcases SU10 p hp p10 with p11 | p17 | p18
        next =>
          rcases SU11 p hp p11 with p12 | p18
          next =>
            rcases SU12 p hp p12 with p13 | p19 | p20
            next =>
              rcases SU13 p hp p13 with p14 | p20
              next =>
                rcases R9 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q12⟩ | ⟨q6, q13⟩ | ⟨q6, q14⟩ | ⟨q7, q14⟩ | ⟨q8, q0⟩ | ⟨q8, q15⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 2 p2 q2
                · exact hd 2 p2 q2
                · exact hd 10 p10 q10
                · exact hd 11 p11 q11
                · exact hd 12 p12 q12
                · exact hd 12 p12 q12
                · exact hd 13 p13 q13
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 0 p0 q0
                next =>
                  rcases SU15 q hq q15 with q0 | q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  · exact hd 13 p13 q13
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 12 p12 q12
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
            next =>
              rcases SU20 p hp p20 with p1 | p21
              · exact hd 1 p1 q1
              next =>
                rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                next =>
                  rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                · exact hd 10 p10 q10
                · exact hd 10 p10 q10
                · exact hd 11 p11 q11
                · exact hd 12 p12 q12
                · exact hd 12 p12 q12
                · exact hd 20 p20 q20
                · exact hd 21 p21 q21
                · exact hd 22 p22 q22
                · exact hd 0 p0 q0
                · exact hd 22 p22 q22
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                    · exact hd 0 p0 q0
                    · exact hd 2 p2 q2
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
        next =>
          rcases SU17 p hp p17 with p1 | p18
          · exact hd 1 p1 q1
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  next =>
                    rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                    · exact hd 0 p0 q0
                    · exact hd 0 p0 q0
                    next =>
                      rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                      · exact hd 0 p0 q0
                      · exact hd 2 p2 q2
                    · exact hd 10 p10 q10
                    · exact hd 10 p10 q10
                    · exact hd 18 p18 q18
                    · exact hd 19 p19 q19
                    · exact hd 20 p20 q20
                    · exact hd 20 p20 q20
                    · exact hd 21 p21 q21
                    · exact hd 22 p22 q22
                    · exact hd 0 p0 q0
                    · exact hd 22 p22 q22
                  · exact hd 17 p17 q17
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 22 p22 q22
        next =>
          rcases SU18 p hp p18 with p1 | p19
          · exact hd 1 p1 q1
          next =>
            rcases SU19 p hp p19 with p1 | p20
            · exact hd 1 p1 q1
            next =>
              rcases SU20 p hp p20 with p1 | p21
              · exact hd 1 p1 q1
              next =>
                rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                next =>
                  rcases PR9 q hq (by rw [hq0]; decide) q9 with q0 | q2
                  · exact hd 0 p0 q0
                  · exact hd 2 p2 q2
                · exact hd 10 p10 q10
                · exact hd 10 p10 q10
                · exact hd 18 p18 q18
                · exact hd 19 p19 q19
                · exact hd 20 p20 q20
                · exact hd 20 p20 q20
                · exact hd 21 p21 q21
                · exact hd 22 p22 q22
                · exact hd 0 p0 q0
                · exact hd 22 p22 q22
    next =>
      rcases SU9 p hp p9 with p10 | p16
      next =>
        rcases SU10 p hp p10 with p11 | p17 | p18
        next =>
          rcases SU11 p hp p11 with p12 | p18
          next =>
            rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
            · exact hd 0 p0 q0
            · exact hd 0 p0 q0
            · exact hd 9 p9 q9
            · exact hd 10 p10 q10
            · exact hd 10 p10 q10
            · exact hd 11 p11 q11
            · exact hd 12 p12 q12
            · exact hd 12 p12 q12
            next =>
              rcases R37 p hp with ⟨p1, p6⟩ | ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p5, p6⟩ | ⟨p12, p13⟩ | ⟨p12, p20⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p19, p20⟩
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              next =>
                rcases PR13 q hq (by rw [hq0]; decide) q13 with q6 | q12
                · exact hd 6 p6 q6
                · exact hd 12 p12 q12
              · exact hd 13 p13 q13
              · exact hd 20 p20 q20
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 20 p20 q20
            next =>
              rcases R40 p hp with ⟨p1, p7⟩ | ⟨p1, p8⟩ | ⟨p6, p7⟩ | ⟨p6, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              next =>
                rcases R41 p hp with ⟨p1, p8⟩ | ⟨p6, p14⟩ | ⟨p7, p8⟩ | ⟨p7, p14⟩ | ⟨p13, p14⟩ | ⟨p16, p1⟩ | ⟨p17, p1⟩ | ⟨p18, p1⟩ | ⟨p19, p1⟩ | ⟨p20, p1⟩ | ⟨p20, p21⟩
                · exact hd 1 p1 q1
                · exact hd 14 p14 q14
                next =>
                  rcases R6 q hq with ⟨q0, q9⟩ | ⟨q0, q16⟩ | ⟨q1, q6⟩ | ⟨q1, q7⟩ | ⟨q1, q8⟩ | ⟨q2, q9⟩ | ⟨q2, q10⟩ | ⟨q3, q10⟩ | ⟨q4, q11⟩ | ⟨q4, q12⟩ | ⟨q5, q6⟩ | ⟨q5, q12⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 6 p6 q6
                  · exact hd 7 p7 q7
                  · exact hd 8 p8 q8
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 12 p12 q12
                  · exact hd 6 p6 q6
                  · exact hd 12 p12 q12
                · exact hd 14 p14 q14
                · exact hd 14 p14 q14
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 1 p1 q1
                · exact hd 21 p21 q21
              · exact hd 14 p14 q14
              · exact hd 14 p14 q14
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 1 p1 q1
              · exact hd 21 p21 q21
            · exact hd 22 p22 q22
            · exact hd 0 p0 q0
            · exact hd 22 p22 q22
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 11 p11 q11
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
        next =>
          rcases SU17 p hp p17 with p1 | p18
          · exact hd 1 p1 q1
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 9 p9 q9
                  · exact hd 10 p10 q10
                  · exact hd 10 p10 q10
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 0 p0 q0
                  · exact hd 22 p22 q22
        next =>
          rcases SU18 p hp p18 with p1 | p19
          · exact hd 1 p1 q1
          next =>
            rcases SU19 p hp p19 with p1 | p20
            · exact hd 1 p1 q1
            next =>
              rcases SU20 p hp p20 with p1 | p21
              · exact hd 1 p1 q1
              next =>
                rcases R16 q hq with ⟨q0, q16⟩ | ⟨q8, q0⟩ | ⟨q9, q16⟩ | ⟨q10, q17⟩ | ⟨q10, q18⟩ | ⟨q11, q18⟩ | ⟨q12, q19⟩ | ⟨q12, q20⟩ | ⟨q13, q20⟩ | ⟨q14, q21⟩ | ⟨q14, q22⟩ | ⟨q15, q0⟩ | ⟨q15, q22⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 9 p9 q9
                · exact hd 10 p10 q10
                · exact hd 10 p10 q10
                · exact hd 18 p18 q18
                · exact hd 19 p19 q19
                · exact hd 20 p20 q20
                · exact hd 20 p20 q20
                · exact hd 21 p21 q21
                · exact hd 22 p22 q22
                · exact hd 0 p0 q0
                · exact hd 22 p22 q22
      next =>
        rcases SU16 p hp p16 with p1 | p17
        · exact hd 1 p1 q1
        next =>
          rcases SU17 p hp p17 with p1 | p18
          · exact hd 1 p1 q1
          next =>
            rcases SU18 p hp p18 with p1 | p19
            · exact hd 1 p1 q1
            next =>
              rcases SU19 p hp p19 with p1 | p20
              · exact hd 1 p1 q1
              next =>
                rcases SU20 p hp p20 with p1 | p21
                · exact hd 1 p1 q1
                next =>
                  rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                  · exact hd 0 p0 q0
                  · exact hd 0 p0 q0
                  · exact hd 16 p16 q16
                  · exact hd 17 p17 q17
                  · exact hd 18 p18 q18
                  · exact hd 19 p19 q19
                  · exact hd 20 p20 q20
                  · exact hd 21 p21 q21
                  · exact hd 22 p22 q22
                  · exact hd 22 p22 q22
    next =>
      rcases SU16 p hp p16 with p1 | p17
      · exact hd 1 p1 q1
      next =>
        rcases SU17 p hp p17 with p1 | p18
        · exact hd 1 p1 q1
        next =>
          rcases SU18 p hp p18 with p1 | p19
          · exact hd 1 p1 q1
          next =>
            rcases SU19 p hp p19 with p1 | p20
            · exact hd 1 p1 q1
            next =>
              rcases SU20 p hp p20 with p1 | p21
              · exact hd 1 p1 q1
              next =>
                rcases R0 q hq with ⟨q8, q0⟩ | ⟨q15, q0⟩ | ⟨q16, q1⟩ | ⟨q17, q1⟩ | ⟨q18, q1⟩ | ⟨q19, q1⟩ | ⟨q20, q1⟩ | ⟨q21, q1⟩ | ⟨q22, q0⟩ | ⟨q22, q1⟩
                · exact hd 0 p0 q0
                · exact hd 0 p0 q0
                · exact hd 16 p16 q16
                · exact hd 17 p17 q17
                · exact hd 18 p18 q18
                · exact hd 19 p19 q19
                · exact hd 20 p20 q20
                · exact hd 21 p21 q21
                · exact hd 22 p22 q22
                · exact hd 22 p22 q22
    · exact hd 1 p1 q1
    · exact hd 1 p1 q1
    · exact hd 1 p1 q1
    · exact hd 1 p1 q1
    · exact hd 1 p1 q1
    · exact hd 1 p1 q1
    · exact hd 1 p1 q1
  · exact hd 1 p1 q1

end PEqualNP.Outside.L_lib_28083_aux

theorem PEqualNP.Outside.L_lib_28083 : (let N : List (List ℕ) := [[2, 9, 16], [2, 3, 4, 5, 6, 7, 8], [3, 9, 10], [4, 10], [5, 11, 12], [6, 12], [7, 13, 14], [8, 14], [0, 15], [10, 16], [11, 17, 18], [12, 18], [13, 19, 20], [14, 20], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  exact PEqualNP.Outside.L_lib_28083_aux.core p q (fun i => (hstep i).1) (fun i => (hstep i).2) hp0 hq0
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm))
