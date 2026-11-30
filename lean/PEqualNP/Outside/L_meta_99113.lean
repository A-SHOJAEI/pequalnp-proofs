import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99113_aux

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 18⟩

theorem hfan : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [wit, PEqualNP.MetaComplexity.FanInTwo]

theorem hback : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), wit.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg a ha
  have hlt : k < 13 := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp [wit]; omega)] at hg
    contradiction
  interval_cases k <;> simp [wit] at hg <;> subst hg <;> simp at ha <;> omega

theorem hev1 : ∀ x : Fin 6 → Bool, (wit.wires (List.ofFn x)).getD 18 false = (57171240239103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

theorem hev2 : ∀ x : Fin 6 → Bool, (wit.wires (List.ofFn x)).getD 14 false = (18446673708329779200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

end PEqualNP.Outside.L_meta_99113_aux

theorem PEqualNP.Outside.L_meta_99113 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (57171240239103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446673708329779200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_99113_aux.wit, PEqualNP.Outside.L_meta_99113_aux.hfan, by decide, PEqualNP.Outside.L_meta_99113_aux.hback, 18, 14, by decide, by decide, PEqualNP.Outside.L_meta_99113_aux.hev1, PEqualNP.Outside.L_meta_99113_aux.hev2⟩
