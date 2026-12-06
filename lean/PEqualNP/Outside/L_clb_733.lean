import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_733_aux
open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem foldl_length : ∀ (gs : List Gate) (x : List Bool),
    (gs.foldl step x).length = x.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro x; simp
  | cons g gs ih => intro x; rw [List.foldl_cons, ih]; simp [step]; omega

theorem foldl_getD_lt : ∀ (gs : List Gate) (x : List Bool) (i : ℕ), i < x.length →
    (gs.foldl step x).getD i false = x.getD i false := by
  intro gs
  induction gs with
  | nil => intro x i _; simp
  | cons g gs ih =>
    intro x i hi
    rw [List.foldl_cons, ih _ i (by simp [step]; omega)]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_getD_ge : ∀ (gs : List Gate) (x : List Bool) (i : ℕ), x.length + gs.length ≤ i →
    (gs.foldl step x).getD i false = false := by
  intro gs x i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [foldl_length]; omega)]
  rfl

theorem foldl_getD_gate : ∀ (gs : List Gate) (x : List Bool) (j : ℕ) (g : Gate), gs[j]? = some g →
    (gs.foldl step x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun i => ((gs.take j).foldl step x).getD i false) := by
  intro gs
  induction gs with
  | nil => intro x j g h; simp at h
  | cons g0 gs ih =>
    intro x j g h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.foldl_cons, foldl_getD_lt _ _ _ (by simp [step])]
      simp [step]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.foldl_cons, show x.length + (j + 1) = (step x g0).length + j by simp [step]; omega,
        ih _ j g h]
      simp

/-- Prefix agreement: the wires before gate `j` are the first wires of the full list. -/
theorem foldl_getD_prefix (gs : List Gate) (x : List Bool) (j i : ℕ) (hi : i < x.length + j)
    (hj : j ≤ gs.length) :
    (gs.foldl step x).getD i false = ((gs.take j).foldl step x).getD i false := by
  conv_lhs => rw [← List.take_append_drop j gs, List.foldl_append]
  apply foldl_getD_lt
  rw [foldl_length, List.length_take]; omega

theorem take_getD_ge (gs : List Gate) (x : List Bool) (j i : ℕ) (hi : x.length + j ≤ i) :
    ((gs.take j).foldl step x).getD i false = false := by
  apply foldl_getD_ge
  rw [List.length_take]; omega

end PEqualNP.Outside.L_clb_733_aux
namespace PEqualNP.Outside.L_clb_733_aux

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem mono_sum (M E : Finset ℕ) :
    (∑ T ∈ E.powerset, (if M ⊆ T then (1 : ZMod 2) else 0)) = if M = E then 1 else 0 := by
  by_cases hME : M ⊆ E
  · by_cases heq : M = E
    · subst heq
      rw [ite_eq_left rfl, Finset.sum_eq_single M]
      · simp
      · intro T hT hne
        rw [Finset.mem_powerset] at hT
        exact ite_eq_right (fun h => hne (Finset.Subset.antisymm hT h))
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl M)) h
    · rw [ite_eq_right heq]
      obtain ⟨e, heE, heM⟩ : ∃ e ∈ E, e ∉ M := by
        by_contra hc
        apply heq
        apply Finset.Subset.antisymm hME
        intro e he
        by_contra hm
        exact hc ⟨e, he, hm⟩
      rw [← Finset.insert_erase heE, Finset.sum_powerset_insert (Finset.notMem_erase e E)]
      have : ∀ T : Finset ℕ, (M ⊆ insert e T ↔ M ⊆ T) := by
        intro T
        exact Finset.subset_insert_iff_of_notMem heM
      simp only [this]
      exact zmod2_add_self _
  · rw [ite_eq_right (fun h : M = E => hME (h ▸ Finset.Subset.refl M))]
    apply Finset.sum_eq_zero
    intro T hT
    rw [Finset.mem_powerset] at hT
    exact ite_eq_right (fun h => hME (h.trans hT))

theorem const_sum (E : Finset ℕ) (hE : E.Nonempty) :
    (∑ _T ∈ E.powerset, (1 : ZMod 2)) = 0 := by
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
  obtain ⟨c, hc⟩ : ∃ c, E.card = c + 1 := ⟨E.card - 1, by have := hE.card_pos; omega⟩
  rw [hc, pow_succ]; push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, mul_zero]

theorem count_cast (L : List Bool) :
    ((L.count true : ℕ) : ZMod 2) = (L.map fun b => if b then (1 : ZMod 2) else 0).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    cases b
    · simp [ih]
    · simp [ih]; ring

theorem mod2_ite (c : ℕ) :
    (if c % 2 = 0 then (1 : ZMod 2) else 0) = 1 + (c : ZMod 2) := by
  rw [← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> decide

theorem sum_list_comm {α : Type*} (L : List α) (E : Finset ℕ) (f : α → Finset ℕ → ZMod 2) :
    (∑ T ∈ E.powerset, (L.map fun a => f a T).sum) = (L.map fun a => ∑ T ∈ E.powerset, f a T).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

end PEqualNP.Outside.L_clb_733_aux

namespace PEqualNP.Outside.L_clb_733_aux

def edges (n : ℕ) (S : Finset (Fin n)) : Finset ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2)).image (fun p => p.1.val * n + p.2.val)

theorem enc_inj {n u v u' v' : ℕ} (hv : v < n) (hv' : v' < n) (h : u * n + v = u' * n + v') :
    u = u' ∧ v = v' := by
  have hn : 0 < n := by omega
  have h1 : (u * n + v) / n = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]
  have h2 : (u' * n + v') / n = u' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv', Nat.zero_add]
  have hu : u = u' := by rw [← h1, ← h2, h]
  subst hu
  exact ⟨rfl, by omega⟩

theorem mem_edges {n : ℕ} {S : Finset (Fin n)} {p : ℕ} :
    p ∈ edges n S ↔ ∃ u ∈ S, ∃ v ∈ S, u < v ∧ u.val * n + v.val = p := by
  unfold edges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩; exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩; exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

theorem enc_lt {n : ℕ} (u v : Fin n) : u.val * n + v.val < n * n := by
  have hu := u.isLt; have hv := v.isLt
  calc u.val * n + v.val < u.val * n + n := by omega
    _ = (u.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hu

theorem edges_lt {n : ℕ} {S : Finset (Fin n)} {p : ℕ} (hp : p ∈ edges n S) : p < n * n := by
  obtain ⟨u, -, v, -, -, rfl⟩ := mem_edges.mp hp
  exact enc_lt u v

/-- The position of the pair `{u, v}` (`u ≠ v`) is in the edge set of any `S` holding both. -/
theorem pair_mem {n : ℕ} {S : Finset (Fin n)} {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    (min u v).val * n + (max u v).val ∈ edges n S := by
  rw [mem_edges]
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨min u v, by rw [min_eq_left h.le]; exact hu, max u v, by rw [max_eq_right h.le]; exact hv,
      by rw [min_eq_left h.le, max_eq_right h.le]; exact h, rfl⟩
  · exact ⟨min u v, by rw [min_eq_right h.le]; exact hv, max u v, by rw [max_eq_left h.le]; exact hu,
      by rw [min_eq_right h.le, max_eq_left h.le]; exact h, rfl⟩

/-- From a pair position in `edges n S`, both ends are in `S`. -/
theorem pair_of_mem {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (h : (min u v).val * n + (max u v).val ∈ edges n S) : u ∈ S ∧ v ∈ S := by
  obtain ⟨a, ha, b, hb, -, hab⟩ := mem_edges.mp h
  obtain ⟨h1, h2⟩ := enc_inj b.isLt (max u v).isLt hab
  have e1 : a = min u v := Fin.ext h1
  have e2 : b = max u v := Fin.ext h2
  rcases le_total u v with h' | h'
  · rw [min_eq_left h'] at e1; rw [max_eq_right h'] at e2; subst e1; subst e2; exact ⟨ha, hb⟩
  · rw [min_eq_right h'] at e1; rw [max_eq_left h'] at e2; subst e1; subst e2; exact ⟨hb, ha⟩

theorem subset_of_edges_subset {n : ℕ} {S S' : Finset (Fin n)} (hS : 1 < S.card)
    (h : edges n S ⊆ edges n S') : S ⊆ S' := by
  intro u hu
  obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne hS u
  exact (pair_of_mem (h (pair_mem hu hv (Ne.symm hvu)))).1

theorem edges_card {n : ℕ} {S : Finset (Fin n)} (hS : 2 < S.card) : 1 < (edges n S).card := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hS
  rw [Finset.one_lt_card]
  refine ⟨_, pair_mem ha hb hab, _, pair_mem ha hc hac, ?_⟩
  intro heq
  have h1 := pair_of_mem (S := {a, b}) (u := a) (v := c) (by
    rw [← heq]; exact pair_mem (by simp) (by simp) hab)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1.2 with h | h
  · exact hac h.symm
  · exact hbc h.symm

def xT (N : ℕ) (T : Finset ℕ) : List Bool := List.ofFn (fun p : Fin N => decide (p.val ∈ T))

theorem xT_length (N : ℕ) (T : Finset ℕ) : (xT N T).length = N := by simp [xT]

theorem xT_getD {N : ℕ} (T : Finset ℕ) {i : ℕ} (hi : i < N) : (xT N T).getD i false = decide (i ∈ T) := by
  simp [xT, List.getD_eq_getElem?_getD, hi]

theorem lang_iff {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) (hk : 2 ≤ k) {T : Finset ℕ}
    (hT : T ⊆ edges n S) :
    (∃ S' : Finset (Fin n), S'.card = k ∧ ∀ u ∈ S', ∀ v ∈ S', u < v →
      (xT (n * n) T).getD (u.val * n + v.val) false = true) ↔ T = edges n S := by
  constructor
  · rintro ⟨S', hS', hcl⟩
    have hcl' : ∀ u ∈ S', ∀ v ∈ S', u < v → u.val * n + v.val ∈ T := by
      intro u hu v hv huv
      have := hcl u hu v hv huv
      rwa [xT_getD T (enc_lt u v), decide_eq_true_iff] at this
    have hsub : S' ⊆ S := by
      apply subset_of_edges_subset (by omega)
      intro p hp
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_edges.mp hp
      exact hT (hcl' u hu v hv huv)
    have heq : S' = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst heq
    apply Finset.Subset.antisymm hT
    intro p hp
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_edges.mp hp
    exact hcl' u hu v hv huv
  · intro hTe
    refine ⟨S, hS, ?_⟩
    intro u hu v hv huv
    rw [xT_getD T (enc_lt u v), decide_eq_true_iff, hTe, mem_edges]
    exact ⟨u, hu, v, hv, huv, rfl⟩

end PEqualNP.Outside.L_clb_733_aux

namespace PEqualNP.Outside.L_clb_733_aux
open PEqualNP.CircuitLowerBounds

def mono (N j0 : ℕ) (gs : List Gate) (i : ℕ) : Option (Finset ℕ) :=
  if i < N then some {i} else if i < N + j0 then (gs[i - N]?).map (fun g => g.inputs.toFinset) else none

def vv (N j0 : ℕ) (gs : List Gate) (i : ℕ) (T : Finset ℕ) : ZMod 2 :=
  (mono N j0 gs i).elim 0 (fun M => if M ⊆ T then 1 else 0)

theorem all_toFinset (l : List ℕ) (T : Finset ℕ) :
    (l.all fun a => decide (a ∈ T)) = true ↔ l.toFinset ⊆ T := by
  rw [List.all_eq_true]
  constructor
  · intro h a ha; rw [List.mem_toFinset] at ha; simpa using h a ha
  · intro h a ha; simpa using h (List.mem_toFinset.mpr ha)

theorem circuit_key (n : ℕ) (C : Circuit)
    (hgates : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g →
      (n * n + j = C.output → g.op = GateOp.mod 2) ∧
      (n * n + j ≠ C.output → g.op = GateOp.and ∧ ∀ i ∈ g.inputs, i < n * n))
    (E : Finset ℕ) (hE : 1 < E.card)
    (hsum : (∑ T ∈ E.powerset, (if C.eval (xT (n * n) T) = true then (1 : ZMod 2) else 0)) = 1) :
    ∃ j, j < C.size ∧ ∃ g, C.gates[j]? = some g ∧ g.inputs.toFinset = E := by
  have hx : ∀ T, (xT (n * n) T).length = n * n := fun T => xT_length (n * n) T
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  by_cases ho1 : C.output < n * n
  · exfalso
    have h1 : ∀ T, C.eval (xT (n * n) T) = decide (C.output ∈ T) := by
      intro T
      unfold Circuit.eval
      rw [wires_eq, foldl_getD_lt _ _ _ (by rw [hx]; exact ho1), xT_getD T ho1]
    simp only [h1, decide_eq_true_iff] at hsum
    have h2 := mono_sum {C.output} E
    simp only [Finset.singleton_subset_iff] at h2
    rw [h2, ite_eq_right] at hsum
    · exact absurd hsum (by decide)
    · intro h; rw [← h] at hE; simp at hE
  by_cases ho2 : n * n + C.gates.length ≤ C.output
  · exfalso
    have h1 : ∀ T, C.eval (xT (n * n) T) = false := by
      intro T
      unfold Circuit.eval
      rw [wires_eq, foldl_getD_ge _ _ _ (by rw [hx]; exact ho2)]
    simp only [h1] at hsum
    simp at hsum
  obtain ⟨j0, hj0⟩ : ∃ j0, C.output = n * n + j0 := ⟨C.output - n * n, by omega⟩
  have hj0l : j0 < C.gates.length := by omega
  obtain ⟨g0, hg0⟩ : ∃ g0, C.gates[j0]? = some g0 := ⟨C.gates[j0], List.getElem?_eq_getElem hj0l⟩
  have hop0 : g0.op = GateOp.mod 2 := (hgates j0 g0 hg0).1 hj0.symm
  -- the value of each wire read by the output gate
  have hval : ∀ T i, (if ((C.gates.take j0).foldl step (xT (n * n) T)).getD i false = true
      then (1 : ZMod 2) else 0) = vv (n * n) j0 C.gates i T := by
    intro T i
    by_cases hi1 : i < n * n
    · rw [foldl_getD_lt _ _ _ (by rw [hx]; exact hi1), xT_getD T hi1]
      simp [vv, mono, hi1]
    by_cases hi2 : i < n * n + j0
    · obtain ⟨j', rfl⟩ : ∃ j', i = n * n + j' := ⟨i - n * n, by omega⟩
      have hj' : j' < C.gates.length := by omega
      obtain ⟨g', hg'⟩ : ∃ g', C.gates[j']? = some g' := ⟨C.gates[j'], List.getElem?_eq_getElem hj'⟩
      obtain ⟨hop', hin'⟩ := (hgates j' g' hg').2 (by omega)
      rw [← foldl_getD_prefix _ _ j0 _ (by rw [hx]; exact hi2) hj0l.le]
      have hgate := foldl_getD_gate _ (xT (n * n) T) _ _ hg'
      rw [hx] at hgate
      rw [hgate, hop']
      have hmap : (g'.inputs.map fun a => ((C.gates.take j').foldl step (xT (n * n) T)).getD a false) =
          g'.inputs.map fun a => decide (a ∈ T) := by
        apply List.map_congr_left
        intro a ha
        rw [foldl_getD_lt _ _ _ (by rw [hx]; exact hin' a ha), xT_getD T (hin' a ha)]
      rw [hmap]
      simp only [vv, mono, hi1, hi2, ite_false, ite_true, Nat.add_sub_cancel_left, hg', Option.map_some,
        Option.elim_some]
      simp only [GateOp.eval, List.all_map, Function.comp_def, id]
      exact if_congr (all_toFinset g'.inputs T) rfl rfl
    · rw [take_getD_ge _ _ _ _ (by rw [hx]; omega)]
      simp [vv, mono, hi1, hi2]
  have heval : ∀ T, (if C.eval (xT (n * n) T) = true then (1 : ZMod 2) else 0) =
      1 + (g0.inputs.map fun i => vv (n * n) j0 C.gates i T).sum := by
    intro T
    unfold Circuit.eval
    have hgate := foldl_getD_gate _ (xT (n * n) T) _ _ hg0
    rw [hx] at hgate
    rw [wires_eq, hj0, hgate, hop0]
    simp only [GateOp.eval, decide_eq_true_iff]
    rw [mod2_ite, count_cast, List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact hval T i
  simp only [heval] at hsum
  rw [Finset.sum_add_distrib, const_sum E hEne, zero_add, sum_list_comm] at hsum
  have hw : ∀ i, (∑ T ∈ E.powerset, vv (n * n) j0 C.gates i T) =
      if mono (n * n) j0 C.gates i = some E then 1 else 0 := by
    intro i
    cases h : mono (n * n) j0 C.gates i with
    | none => simp [vv, h]
    | some M =>
      simp only [vv, h, Option.elim_some, Option.some.injEq]
      exact mono_sum M E
  simp only [hw] at hsum
  obtain ⟨i, -, hi⟩ : ∃ i ∈ g0.inputs, mono (n * n) j0 C.gates i = some E := by
    by_contra hc
    apply absurd hsum
    rw [List.sum_eq_zero]
    · decide
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      rw [ite_eq_right]
      intro h; exact hc ⟨i, hi, h⟩
  unfold mono at hi
  by_cases hi1 : i < n * n
  · rw [ite_eq_left hi1, Option.some.injEq] at hi
    rw [← hi] at hE; simp at hE
  by_cases hi2 : i < n * n + j0
  · rw [ite_eq_right hi1, ite_eq_left hi2, Option.map_eq_some_iff] at hi
    obtain ⟨g', hg', hgE⟩ := hi
    refine ⟨i - n * n, ?_, g', hg', hgE⟩
    unfold Circuit.size; omega
  · rw [ite_eq_right hi1, ite_eq_right hi2] at hi
    exact absurd hi (by simp)

end PEqualNP.Outside.L_clb_733_aux

theorem PEqualNP.Outside.L_clb_733 : (∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  3 ≤ k → k ≤ n →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (n * n + j = C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.mod 2) ∧
    (n * n + j ≠ C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ i ∈ g.inputs, i < n * n)) →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
  n.choose k ≤ C.size) := by
  intro n k C hk hkn hgates hdec
  have key : ∀ S : Finset (Fin n), S.card = k →
      ∃ j, j < C.size ∧ ∃ g, C.gates[j]? = some g ∧
        g.inputs.toFinset = PEqualNP.Outside.L_clb_733_aux.edges n S := by
    intro S hS
    apply PEqualNP.Outside.L_clb_733_aux.circuit_key n C hgates
    · exact PEqualNP.Outside.L_clb_733_aux.edges_card (by omega)
    · have hind : ∀ T ∈ (PEqualNP.Outside.L_clb_733_aux.edges n S).powerset,
          (if C.eval (PEqualNP.Outside.L_clb_733_aux.xT (n * n) T) = true then (1 : ZMod 2) else 0) =
            if T = PEqualNP.Outside.L_clb_733_aux.edges n S then 1 else 0 := by
        intro T hT
        rw [Finset.mem_powerset] at hT
        apply if_congr _ rfl rfl
        rw [hdec _ (PEqualNP.Outside.L_clb_733_aux.xT_length _ _)]
        exact PEqualNP.Outside.L_clb_733_aux.lang_iff hS (by omega) hT
      rw [Finset.sum_congr rfl hind, Finset.sum_ite_eq']
      simp
  classical
  let f : Finset (Fin n) → ℕ := fun S => if h : S.card = k then Classical.choose (key S h) else 0
  have hf : ∀ S (h : S.card = k), f S < C.size ∧ ∃ g, C.gates[f S]? = some g ∧
      g.inputs.toFinset = PEqualNP.Outside.L_clb_733_aux.edges n S := by
    intro S h
    have := Classical.choose_spec (key S h)
    simp only [f, h, dite_true]
    exact this
  calc n.choose k = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.range C.size).card := by
        apply Finset.card_le_card_of_injOn f
        · intro S hS
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
          rw [Finset.coe_range, Set.mem_Iio]
          exact (hf S hS.2).1
        · intro S1 h1 S2 h2 heq
          rw [Finset.mem_coe, Finset.mem_powersetCard] at h1 h2
          obtain ⟨-, g1, hg1, he1⟩ := hf S1 h1.2
          obtain ⟨-, g2, hg2, he2⟩ := hf S2 h2.2
          rw [heq, hg2, Option.some.injEq] at hg1
          subst hg1
          have hE : PEqualNP.Outside.L_clb_733_aux.edges n S1 = PEqualNP.Outside.L_clb_733_aux.edges n S2 := by
            rw [← he1, ← he2]
          exact Finset.Subset.antisymm
            (PEqualNP.Outside.L_clb_733_aux.subset_of_edges_subset (by omega) hE.le)
            (PEqualNP.Outside.L_clb_733_aux.subset_of_edges_subset (by omega) hE.ge)
    _ = C.size := Finset.card_range _

