import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28324_aux

def NN : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 20], [9, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [8, 9], [9, 10], [0, 1]]

def pos (v : ℕ) : ℕ :=
  [0, 3, 5, 8, 9, 11, 14, 16, 18, 20, 21, 1, 2, 4, 6, 7, 10, 12, 13, 15, 17, 19, 22].getD v 0

def rk (b v : ℕ) : ℕ := (pos v + 22 - b) % 23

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

lemma cross (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (b : ℕ) :
    ∃ u w, (∃ i, p i = u) ∧ (∃ i, p i = w) ∧ u < 23 ∧ w ∈ NN.getD u [] ∧ rk b w ≤ rk b u := by
  obtain ⟨i, hi⟩ := walk_cross (rk b) (fun v => Nat.mod_lt _ (by norm_num)) p
  have hu : p i < 23 := by
    by_contra h; rw [not_lt] at h; have := hp i; rw [getD_big _ h] at this; simp at this
  exact ⟨p i, p (i+1), ⟨i, rfl⟩, ⟨i+1, rfl⟩, hu, hp i, hi⟩

lemma c4 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 4 w ≤ rk 4 u → w = 2 ∨ (u = 13 ∧ w = 3) := by decide
lemma c7 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 7 w ≤ rk 7 u → w = 3 ∨ w = 4 := by decide
lemma c8 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 8 w ≤ rk 8 u → w = 4 ∨ w = 5 := by decide
lemma c10 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 10 w ≤ rk 10 u → w = 5 ∨ w = 6 := by decide
lemma c13 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 13 w ≤ rk 13 u → w = 6 ∨ w = 7 := by decide
lemma c15 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 15 w ≤ rk 15 u → w = 7 ∨ w = 8 := by decide
lemma c17 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 17 w ≤ rk 17 u → w = 8 ∨ w = 9 := by decide
lemma c19 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 19 w ≤ rk 19 u → w = 9 ∨ w = 10 := by decide
lemma c21 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 21 w ≤ rk 21 u → (u = 10 ∧ w = 22) ∨ w = 0 := by
  decide
lemma c22 : ∀ u < 23, ∀ w ∈ NN.getD u [], rk 22 w ≤ rk 22 u → w = 0 ∨ w = 1 := by decide
lemma c13p : ∀ u < 23, 13 ∈ NN.getD u [] → u = 1 := by decide

lemma land2 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (b a c : ℕ)
    (hc : ∀ u < 23, ∀ w ∈ NN.getD u [], rk b w ≤ rk b u → w = a ∨ w = c) :
    (∃ i, p i = a) ∨ (∃ i, p i = c) := by
  obtain ⟨u, w, _, hw, hu, hwN, hr⟩ := cross p hp b
  rcases hc u hu w hwN hr with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

lemma pred13 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) (h0 : p 0 ≠ 13)
    (h : ∃ i, p i = 13) : ∃ i, p i = 1 := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => exact absurd hj h0
  | succ j =>
    have h1 := hp j; rw [hj] at h1
    have hu : p j < 23 := by
      by_contra hc; rw [not_lt] at hc; rw [getD_big _ hc] at h1; simp at h1
    exact ⟨j, c13p _ hu h1⟩

lemma coreA (X Y : ℕ → Prop) (hd : ∀ v, X v → Y v → False) (x3 : X 3) (x1 : X 1)
    (y78 : Y 3 ∨ Y 4) (x89 : X 4 ∨ X 5) (y1011 : Y 5 ∨ Y 6) (x1314 : X 6 ∨ X 7)
    (y1516 : Y 7 ∨ Y 8) (x1718 : X 8 ∨ X 9) (y1920 : Y 9 ∨ Y 10)
    (x2122 : (X 10 ∧ X 22) ∨ X 0) (y220 : Y 0 ∨ Y 1) : False := by
  have y4 : Y 4 := y78.resolve_left (fun h => hd 3 x3 h)
  have x5 : X 5 := x89.resolve_left (fun h => hd 4 h y4)
  have y6 : Y 6 := y1011.resolve_left (fun h => hd 5 x5 h)
  have x7 : X 7 := x1314.resolve_left (fun h => hd 6 h y6)
  have y8 : Y 8 := y1516.resolve_left (fun h => hd 7 x7 h)
  have x9 : X 9 := x1718.resolve_left (fun h => hd 8 h y8)
  have y10 : Y 10 := y1920.resolve_left (fun h => hd 9 x9 h)
  have x0 : X 0 := x2122.resolve_left (fun h => hd 10 h.1 y10)
  rcases y220 with h | h
  · exact hd 0 x0 h
  · exact hd 1 x1 h

lemma l45 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    (∃ i, p i = 2) ∨ ((∃ i, p i = 13) ∧ (∃ i, p i = 3)) := by
  obtain ⟨u, w, hu', hw, hu, hwN, hr⟩ := cross p hp 4
  rcases c4 u hu w hwN hr with rfl | ⟨rfl, rfl⟩
  · exact Or.inl hw
  · exact Or.inr ⟨hu', hw⟩

lemma l2122 (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) []) :
    ((∃ i, p i = 10) ∧ (∃ i, p i = 22)) ∨ (∃ i, p i = 0) := by
  obtain ⟨u, w, hu', hw, hu, hwN, hr⟩ := cross p hp 21
  rcases c21 u hu w hwN hr with ⟨rfl, rfl⟩ | rfl
  · exact Or.inl ⟨hu', hw⟩
  · exact Or.inr hw

lemma half (p q : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ NN.getD (p i) [])
    (hq : ∀ i, q (i+1) ∈ NN.getD (q i) []) (hp0 : p 0 ≠ 13)
    (hd : ∀ v, (∃ i, p i = v) → (∃ i, q i = v) → False)
    (h13 : ∃ i, p i = 13) (h3 : ∃ i, p i = 3) : False :=
  coreA (fun v => ∃ i, p i = v) (fun v => ∃ i, q i = v) hd h3 (pred13 p hp hp0 h13)
    (land2 q hq 7 3 4 c7) (land2 p hp 8 4 5 c8) (land2 q hq 10 5 6 c10)
    (land2 p hp 13 6 7 c13) (land2 q hq 15 7 8 c15) (land2 p hp 17 8 9 c17)
    (land2 q hq 19 9 10 c19) (l2122 p hp) (land2 q hq 22 0 1 c22)

end PEqualNP.Outside.L_lib_28324_aux

theorem PEqualNP.Outside.L_lib_28324 : (let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 20], [9, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [8, 9], [9, 10], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp : ∀ i, p (i+1) ∈ PEqualNP.Outside.L_lib_28324_aux.NN.getD (p i) [] :=
    fun i => (hstep i).1
  have hq : ∀ i, q (i+1) ∈ PEqualNP.Outside.L_lib_28324_aux.NN.getD (q i) [] :=
    fun i => (hstep i).2
  have hd : ∀ v, (∃ i, p i = v) → (∃ i, q i = v) → False := by
    rintro v ⟨i, hi⟩ ⟨j, hj⟩; exact hdisj i j (hi.trans hj.symm)
  have hp13 : p 0 ≠ 13 := by rw [hp0]; decide
  have hq13 : q 0 ≠ 13 := by rw [hq0]; decide
  rcases PEqualNP.Outside.L_lib_28324_aux.l45 p hp with h2 | ⟨h13, h3⟩
  · rcases PEqualNP.Outside.L_lib_28324_aux.l45 q hq with h2' | ⟨h13, h3⟩
    · exact hd 2 h2 h2'
    · exact PEqualNP.Outside.L_lib_28324_aux.half q p hq hp hq13 (fun v a b => hd v b a) h13 h3
  · exact PEqualNP.Outside.L_lib_28324_aux.half p q hp hq hp13 hd h13 h3
