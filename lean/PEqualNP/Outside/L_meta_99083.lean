import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99083_aux

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 18⟩

theorem hfan : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [wit, PEqualNP.MetaComplexity.FanInTwo]

theorem hback : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), wit.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg a ha
  have hlt : k < 13 := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp [wit]; omega)] at hg
    contradiction
  interval_cases k <;> simp [wit] at hg <;> subst hg <;> simp at ha <;> omega

theorem hev1 : ∀ x : Fin 6 → Bool, (wit.wires (List.ofFn x)).getD 18 false = (23925739524282367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

theorem hev2 : ∀ x : Fin 6 → Bool, (wit.wires (List.ofFn x)).getD 17 false = (16909539409767563264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

end PEqualNP.Outside.L_meta_99083_aux

theorem PEqualNP.Outside.L_meta_99083 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23925739524282367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16909539409767563264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_99083_aux.wit, PEqualNP.Outside.L_meta_99083_aux.hfan, by decide, PEqualNP.Outside.L_meta_99083_aux.hback, 18, 17, by decide, by decide, PEqualNP.Outside.L_meta_99083_aux.hev1, PEqualNP.Outside.L_meta_99083_aux.hev2⟩
