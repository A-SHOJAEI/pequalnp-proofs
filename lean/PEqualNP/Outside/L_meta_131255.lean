import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131255

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

def ext (x : Fin 6 → Bool) : Fin 8 → Bool :=
  fun j => if h : j.val < 6 then x ⟨j.val, h⟩ else decide (j.val = 7)

theorem ext_comp (x : Fin 6 → Bool) : ext x ∘ emb = x := by
  funext i
  simp [ext, emb, i.isLt]

theorem ofFn_ext (x : Fin 6 → Bool) : List.ofFn (ext x) = List.ofFn x ++ [false, true] := by
  simp [List.ofFn_succ, ext]

theorem key (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD
      (relabel 6 8 emb C).output false = C.eval (List.ofFn x) := by
  have h := (rel_fold 6 8 emb C.gates _ _ (rel_init 6 8 emb (ext x))).2.2 C.output
  rw [ext_comp, ofFn_ext] at h
  exact h

theorem notCount_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp [List.filter_map, relGate, Function.comp_def]
  rfl

theorem fan_relabel (C : Circuit) (fan : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

def msk (k : Nat) : Fin 6 → Bool := fun i => k.testBit i.val

theorem t0 : (18446626517246022933 : Nat).testBit (tableIndex (msk 0)) = true := by decide
theorem t1 : (18446626517246022933 : Nat).testBit (tableIndex (msk 1)) = false := by decide
theorem t23 : (18446626517246022933 : Nat).testBit (tableIndex (msk 23)) = true := by decide
theorem t31 : (18446626517246022933 : Nat).testBit (tableIndex (msk 31)) = false := by decide

theorem le01 : msk 0 ≤ msk 1 := by decide
theorem le123 : msk 1 ≤ msk 23 := by decide
theorem le2331 : msk 23 ≤ msk 31 := by decide

theorem main (C : Circuit) (fan : FanInTwo C)
    (hev : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446626517246022933 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (fan_relabel C fan)
  have val : ∀ x : Fin 6 → Bool,
      ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD
        (relabel 6 8 emb C).output false = (18446626517246022933 : Nat).testBit (tableIndex x) :=
    fun x => (key C x).trans (hev x)
  have fall : ∀ a b : Fin 6 → Bool, a ≤ b →
      (18446626517246022933 : Nat).testBit (tableIndex a) = true →
      (18446626517246022933 : Nat).testBit (tableIndex b) = false → h a < h b := by
    intro a b hab ha hb
    rcases (hmono hab).lt_or_eq with hl | he
    · exact hl
    · exfalso
      have := hstep a b hab he (relabel 6 8 emb C).output (by rw [val]; exact ha)
      rw [val, hb] at this
      exact Bool.false_ne_true this
  have s1 := fall _ _ le01 t0 t1
  have s2 := hmono le123
  have s3 := fall _ _ le2331 t23 t31
  have hb := hbound (msk 31)
  rw [notCount_relabel] at hb
  by_contra hc
  have hlt : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    calc 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlt
      _ = 2 := by norm_num
  omega

end PEqualNP.Outside.L_meta_131255

theorem PEqualNP.Outside.L_meta_131255 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18446626517246022933 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  exact fun C fan hev => PEqualNP.Outside.L_meta_131255.main C fan hev
