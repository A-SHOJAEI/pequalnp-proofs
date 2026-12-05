import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736699297984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
