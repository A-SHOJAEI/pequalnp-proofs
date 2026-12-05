import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24655_aux

open PEqualNP.UniformTemplate

theorem foldl_bit (p : ℕ → Bool) (t : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    Nat.testBit (l.foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) acc) t =
      (Nat.testBit acc t || (decide (t ∈ l) && p t)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    split
    · rename_i hx
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : x = t
      · subst h; simp [hx]
      · simp [h, Ne.symm h]
    · rename_i hx
      by_cases h : x = t
      · subst h; simp [hx]
      · simp [Ne.symm h]

theorem bit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [foldl_bit]
  simp [List.mem_range]

def TT : List Rule := [Rule.lt 1 2, Rule.E 1 2, Rule.not 2, Rule.and 1 3, Rule.ex 1 4, Rule.not 5]

theorem round_const (n m : ℕ) (prv : List ℕ) : round n 2 m TT prv = round n 2 m TT [] := rfl

theorem iter_eq (n m : ℕ) : ∀ j s, iter n 2 m TT (j + 1) s = round n 2 m TT [] := by
  intro j
  induction j with
  | zero => intro s; exact round_const n m s
  | succ j ih => intro s; exact ih _

def W4 (n m : ℕ) : ℕ :=
  (maskOf (n ^ 2) fun t => decide (dig n t 1 < dig n t 2)) &&&
    ((2 ^ (n ^ 2) - 1) ^^^ maskOf (n ^ 2) fun t => adj m (dig n t 1) (dig n t 2))

def W5 (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => Nat.testBit (W4 n m) (setDig n t 1 v)

theorem rel6 (n m : ℕ) : getRel (round n 2 m TT []) 6 = (2 ^ (n ^ 2) - 1) ^^^ W5 n m := rfl

theorem set_facts (n t v : ℕ) (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v ∧ dig n (setDig n t 1 v) 2 = dig n t 2 ∧ setDig n t 1 v < n ^ 2 := by
  have hn : 0 < n := by omega
  have hq : t / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn]; nlinarith
  have hsd : setDig n t 1 v = n * (t / n) + v := by
    unfold setDig dig
    have := Nat.div_add_mod t n
    simp only [Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    omega
  rw [hsd]
  refine ⟨?_, ?_, ?_⟩
  · unfold dig; simp [Nat.mod_eq_of_lt hv]
  · unfold dig
    simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
  · have : n * (t / n) + v < n * (t / n) + n := by omega
    calc n * (t / n) + v < n * (t / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact this
      _ ≤ n * n := Nat.mul_le_mul_left n hq
      _ = n ^ 2 := by ring

theorem bit4 (n m t v : ℕ) (ht : t < n ^ 2) (hv : v < n) :
    Nat.testBit (W4 n m) (setDig n t 1 v) = (decide (v < dig n t 2) && !adj m v (dig n t 2)) := by
  obtain ⟨h1, h2, h3⟩ := set_facts n t v ht hv
  unfold W4
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, bit_maskOf, bit_maskOf]
  simp [h1, h2, h3]

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (t : ℕ) (ht : t < n ^ 2) :
    Nat.testBit (getRel (iter n 2 m TT k (TT.map fun _ => 0)) 6) t = true ↔
      ∀ u : ℕ, u < dig n t 2 → adj m u (dig n t 2) = true := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_eq, rel6, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  unfold W5
  rw [bit_maskOf]
  have hd : dig n t 2 < n := Nat.mod_lt _ (by omega)
  simp only [decide_eq_true ht, Bool.true_and, Bool.true_xor, Bool.not_eq_true',
    List.any_eq_false, List.mem_range]
  constructor
  · intro h u hu
    have := h u (by omega)
    rw [bit4 n m t u ht (by omega)] at this
    simpa [hu] using this
  · intro h v hv
    rw [bit4 n m t v ht hv]
    by_cases hvd : v < dig n t 2
    · simp [hvd, h v hvd]
    · simp [hvd]

end PEqualNP.Outside.L_lib_24655_aux

theorem PEqualNP.Outside.L_lib_24655 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 6) t = true ↔
      ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 2) → PEqualNP.UniformTemplate.adj m u (PEqualNP.UniformTemplate.dig n t 2) = true)) := by
  intro n m k hn hk T s t ht
  exact PEqualNP.Outside.L_lib_24655_aux.main n m k hn hk t ht
