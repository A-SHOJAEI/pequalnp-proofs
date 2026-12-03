import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132032

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (18350759641977900493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132032

theorem PEqualNP.Outside.L_meta_132032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759641977900493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact ⟨PEqualNP.Outside.L_meta_132032.wit, PEqualNP.Outside.L_meta_132032.witFan, PEqualNP.Outside.L_meta_132032.witSize, PEqualNP.Outside.L_meta_132032.witEval⟩
