import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_703

theorem bridge {ι : Type} (s : Finset ι) (p : ι → Prop) (inst : DecidablePred p) :
    (@Finset.filter ι p inst s).card = Nat.card {i : ι // i ∈ s ∧ p i} := by
  classical
  have h : Nat.card {i : ι // i ∈ s ∧ p i} = Nat.card {i : ι // i ∈ @Finset.filter ι p inst s} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun i => by rw [Finset.mem_filter])
  rw [h, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem dec_bridge (a b : Bool) (inst : Decidable (a ≠ b)) :
    @decide (a ≠ b) inst = Bool.xor a b := by
  cases a <;> cases b <;> simp

theorem xor_ne (a b : Bool) : a ≠ b ↔ Bool.xor a b = true := by
  cases a <;> cases b <;> simp

def err {n : ℕ} (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (v j : Fin n) : Bool :=
  Bool.xor (E v j) (Bool.xor (f v) (f j))

theorem tf_card {ι : Type} (Q : Finset ι) (a : ι → Bool) :
    (Q.filter (fun u => a u = true)).card + (Q.filter (fun u => a u = false)).card = Q.card := by
  have h : Q.filter (fun u => a u = false) = Q.filter (fun u => ¬ (a u = true)) := by
    apply Finset.filter_congr
    intro u _
    simp
  rw [h, Finset.card_filter_add_card_filter_not]

theorem pair_count {ι : Type} (Q : Finset ι) (a : ι → Bool) :
    ∑ u ∈ Q, ∑ v ∈ Q, (if a u ≠ a v then 1 else 0) =
      2 * (Q.filter (fun u => a u = true)).card * (Q.filter (fun u => a u = false)).card := by
  have hin : ∀ u, ∑ v ∈ Q, (if a u ≠ a v then 1 else 0) =
      if a u = true then (Q.filter (fun w => a w = false)).card
      else (Q.filter (fun w => a w = true)).card := by
    intro u
    rw [← Finset.card_filter]
    by_cases h : a u = true
    · simp only [h, ↓reduceIte]
      congr 1
      apply Finset.filter_congr
      intro v _
      cases a v <;> simp
    · have h' : a u = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply Finset.filter_congr
      intro v _
      cases a v <;> simp
  simp only [hin]
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun u => a u = true)]
  have h1 : ∑ u ∈ Q.filter (fun u => a u = true),
      (if a u = true then (Q.filter (fun w => a w = false)).card
        else (Q.filter (fun w => a w = true)).card) =
      (Q.filter (fun u => a u = true)).card * (Q.filter (fun w => a w = false)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro u hu
    have h := (Finset.mem_filter.mp hu).2
    simp only [h, ↓reduceIte]
  have h2 : ∑ u ∈ Q.filter (fun u => ¬ (a u = true)),
      (if a u = true then (Q.filter (fun w => a w = false)).card
        else (Q.filter (fun w => a w = true)).card) =
      (Q.filter (fun u => ¬ (a u = true))).card * (Q.filter (fun w => a w = true)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro u hu
    have h := (Finset.mem_filter.mp hu).2
    simp only [h, Bool.false_eq_true, ↓reduceIte]
  have h3 : Q.filter (fun u => ¬ (a u = true)) = Q.filter (fun u => a u = false) := by
    apply Finset.filter_congr
    intro u _
    simp
  rw [h1, h2, h3]
  ring

theorem col_bound (t g : ℕ) (h : t + g = 5) : 2 * t * g ≤ 4 * t + 4 ∧ 2 * t * g ≤ 12 := by
  have ht : t ≤ 5 := by omega
  have hg : g = 5 - t := by omega
  subst hg
  interval_cases t <;> omega

theorem partA (n r : ℕ) (hnr : 13 * r < n) (E : Fin n → Fin n → Bool) (X H : Finset (Fin n))
    (f : Fin n → Bool) (hX : X.card ≤ r) (hH : ∀ j, j ∈ H ↔ j ∉ X)
    (dist : Fin n → Fin n → ℕ)
    (hdist : ∀ u v, dist u v =
      Nat.card {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) ∧ E u j ≠ E v j})
    (band : Fin n → Fin n → Prop)
    (hband : ∀ u v, band u v ↔ (n ≤ 2 * dist u v + r ∧ 2 * dist u v ≤ n + r))
    (hgood : ∀ v ∈ H, 4 * Nat.card {j : Fin n // j ∈ H ∧ E v j ≠ Bool.xor (f v) (f j)} ≤ H.card) :
    (∀ P : Finset (Fin n), P ⊆ H → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) → P.card ≤ 4) ∧
    ∃ P : Finset (Fin n), P ⊆ H ∧ P.card ≤ 4 ∧ (∀ v ∈ H, ∃ u ∈ P, ¬ band u v) ∧
      ∀ u ∈ P, ∀ v ∈ H, ¬ band u v → (f u = f v ↔ 2 * dist u v < n) := by
  classical
  have hm : H.card + X.card = n := by
    have h1 : H = Xᶜ := by
      ext j
      rw [hH, Finset.mem_compl]
    have h2 := Finset.card_le_univ X
    rw [Fintype.card_fin] at h2
    rw [h1, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨D, hDdef⟩ : ∃ D : Fin n → Fin n → ℕ, ∀ u v, D u v =
      (Finset.univ.filter (fun j => err E f u j ≠ err E f v j)).card := ⟨_, fun u v => rfl⟩
  obtain ⟨ec, hecdef⟩ : ∃ ec : Fin n → ℕ, ∀ v, ec v =
      (H.filter (fun j => err E f v j = true)).card := ⟨_, fun v => rfl⟩
  have hec : ∀ v ∈ H, 4 * ec v ≤ H.card := by
    intro v hv
    have h1 := hgood v hv
    have h2 : ec v = Nat.card {j : Fin n // j ∈ H ∧ E v j ≠ Bool.xor (f v) (f j)} := by
      rw [hecdef, bridge]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun j =>
        and_congr_right (fun _ => (xor_ne _ _).symm)))
    omega
  have hdist' : ∀ u v, dist u v = (Finset.univ.filter (fun j => E u j ≠ E v j)).card := by
    intro u v
    rw [hdist, bridge]
  have hds : ∀ u v, dist u v = dist v u := by
    intro u v
    rw [hdist', hdist']
    congr 1
    apply Finset.filter_congr
    intro j _
    exact ne_comm
  have hbsymm : ∀ u v, band u v ↔ band v u := by
    intro u v
    rw [hband, hband, hds]
  have hsame : ∀ u v, f u = f v → dist u v = D u v := by
    intro u v h
    rw [hdist', hDdef]
    congr 1
    apply Finset.filter_congr
    intro j _
    unfold err
    rw [h]
    generalize E u j = a
    generalize E v j = c
    generalize Bool.xor (f v) (f j) = d
    revert a c d
    decide
  have hdiff : ∀ u v, f u ≠ f v → dist u v + D u v = n := by
    intro u v h
    have h1 : (Finset.univ.filter (fun j => err E f u j ≠ err E f v j)) =
        Finset.univ.filter (fun j => ¬ (E u j ≠ E v j)) := by
      apply Finset.filter_congr
      intro j _
      unfold err
      revert h
      generalize E u j = a
      generalize E v j = c
      generalize f u = d
      generalize f v = d'
      generalize f j = g
      revert a c d d' g
      decide
    rw [hdist', hDdef, h1, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hD : ∀ u ∈ H, ∀ v ∈ H, 2 * D u v ≤ n + r := by
    intro u hu v hv
    have hsub : Finset.univ.filter (fun j => err E f u j ≠ err E f v j) ⊆
        (H.filter (fun j => err E f u j = true)) ∪ (H.filter (fun j => err E f v j = true)) ∪ X := by
      intro j hj
      rw [Finset.mem_filter] at hj
      by_cases hjX : j ∈ X
      · exact Finset.mem_union_right _ hjX
      · have hjH : j ∈ H := (hH j).mpr hjX
        apply Finset.mem_union_left
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        have h2 := hj.2
        by_cases h1 : err E f u j = true
        · exact Or.inl ⟨hjH, h1⟩
        · refine Or.inr ⟨hjH, ?_⟩
          revert h1 h2
          generalize err E f u j = a
          generalize err E f v j = c
          revert a c
          decide
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((H.filter (fun j => err E f u j = true)) ∪
      (H.filter (fun j => err E f v j = true))) X
    have h3 := Finset.card_union_le (H.filter (fun j => err E f u j = true))
      (H.filter (fun j => err E f v j = true))
    have h4 := hec u hu
    have h5 := hec v hv
    rw [hecdef] at h4 h5
    rw [hDdef]
    omega
  have hbandD : ∀ u v, band u v → n ≤ 2 * D u v + r := by
    intro u v hb
    rw [hband] at hb
    by_cases hf : f u = f v
    · have h1 := hsame u v hf
      omega
    · have h1 := hdiff u v hf
      omega
  have hA1 : ∀ P : Finset (Fin n), P ⊆ H → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) →
      P.card ≤ 4 := by
    intro P hPH hP
    by_contra hcon
    have h5 : 5 ≤ P.card := by omega
    obtain ⟨Q, hQP, hQ5⟩ := Finset.exists_subset_card_eq h5
    have hQH : Q ⊆ H := hQP.trans hPH
    have hlow : 20 * n ≤ 2 * (∑ u ∈ Q, ∑ v ∈ Q, D u v) + 20 * r := by
      have h1 : ∀ p ∈ Q.offDiag, n ≤ 2 * D p.1 p.2 + r := by
        intro p hp
        rw [Finset.mem_offDiag] at hp
        exact hbandD p.1 p.2 (hP p.1 (hQP hp.1) p.2 (hQP hp.2.1) hp.2.2)
      have h2 := Finset.sum_le_sum h1
      simp only [Finset.sum_const, Finset.offDiag_card, hQ5, Finset.sum_add_distrib,
        ← Finset.mul_sum, smul_eq_mul] at h2
      have h3 : ∑ p ∈ Q.offDiag, D p.1 p.2 ≤ ∑ p ∈ Q ×ˢ Q, D p.1 p.2 := by
        apply Finset.sum_le_sum_of_subset
        intro p hp
        rw [Finset.mem_offDiag] at hp
        exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
      rw [Finset.sum_product'] at h3
      omega
    have hDsum : ∀ u v, D u v =
        ∑ j : Fin n, (if err E f u j ≠ err E f v j then 1 else 0) := by
      intro u v
      rw [hDdef, Finset.card_filter]
    have hT : ∑ u ∈ Q, ∑ v ∈ Q, D u v =
        ∑ j : Fin n, ∑ u ∈ Q, ∑ v ∈ Q, (if err E f u j ≠ err E f v j then 1 else 0) := by
      calc ∑ u ∈ Q, ∑ v ∈ Q, D u v
          = ∑ u ∈ Q, ∑ v ∈ Q, ∑ j : Fin n, (if err E f u j ≠ err E f v j then 1 else 0) := by
            simp only [hDsum]
        _ = ∑ u ∈ Q, ∑ j : Fin n, ∑ v ∈ Q, (if err E f u j ≠ err E f v j then 1 else 0) :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
        _ = ∑ j : Fin n, ∑ u ∈ Q, ∑ v ∈ Q, (if err E f u j ≠ err E f v j then 1 else 0) :=
            Finset.sum_comm
    have hcol : ∀ j : Fin n,
        ∑ u ∈ Q, ∑ v ∈ Q, (if err E f u j ≠ err E f v j then 1 else 0) =
        2 * (Q.filter (fun u => err E f u j = true)).card *
          (Q.filter (fun u => err E f u j = false)).card :=
      fun j => pair_count Q (fun u => err E f u j)
    have htf : ∀ j : Fin n, (Q.filter (fun u => err E f u j = true)).card +
        (Q.filter (fun u => err E f u j = false)).card = 5 :=
      fun j => (tf_card Q (fun u => err E f u j)).trans hQ5
    have hup : ∑ u ∈ Q, ∑ v ∈ Q, D u v ≤
        4 * (∑ j ∈ H, (Q.filter (fun u => err E f u j = true)).card) + 4 * H.card + 12 * X.card := by
      rw [hT, ← Finset.sum_add_sum_compl H]
      have h1 : ∑ j ∈ H, ∑ u ∈ Q, ∑ v ∈ Q, (if err E f u j ≠ err E f v j then 1 else 0) ≤
          ∑ j ∈ H, (4 * (Q.filter (fun u => err E f u j = true)).card + 4) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hcol j]
        exact (col_bound _ _ (htf j)).1
      have h2 : ∑ j ∈ Hᶜ, ∑ u ∈ Q, ∑ v ∈ Q, (if err E f u j ≠ err E f v j then 1 else 0) ≤
          ∑ j ∈ Hᶜ, 12 := by
        apply Finset.sum_le_sum
        intro j _
        rw [hcol j]
        exact (col_bound _ _ (htf j)).2
      have h3 : (Hᶜ).card = X.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1
      rw [Finset.sum_const, smul_eq_mul, h3] at h2
      omega
    have hS : 4 * (∑ j ∈ H, (Q.filter (fun u => err E f u j = true)).card) ≤ 5 * H.card := by
      have h1 : ∑ j ∈ H, (Q.filter (fun u => err E f u j = true)).card = ∑ u ∈ Q, ec u := by
        simp only [hecdef, Finset.card_filter]
        exact Finset.sum_comm
      rw [h1, Finset.mul_sum]
      have h2 : ∑ u ∈ Q, 4 * ec u ≤ ∑ u ∈ Q, H.card :=
        Finset.sum_le_sum (fun u hu => hec u (hQH hu))
      rw [Finset.sum_const, smul_eq_mul, hQ5] at h2
      exact h2
    omega
  refine ⟨hA1, ?_⟩
  have hSne : (H.powerset.filter (fun P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v)).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  obtain ⟨P, hPS, hPmax⟩ := Finset.exists_max_image _ Finset.card hSne
  rw [Finset.mem_filter, Finset.mem_powerset] at hPS
  obtain ⟨hPH, hPb⟩ := hPS
  refine ⟨P, hPH, hA1 P hPH hPb, ?_, ?_⟩
  · intro v hv
    by_cases hvP : v ∈ P
    · refine ⟨v, hvP, ?_⟩
      rw [hband]
      have h0 : dist v v = 0 := by
        rw [hdist']
        simp
      omega
    · by_contra hcon0
      have hcon : ∀ u ∈ P, band u v := fun u hu => by_contra (fun h => hcon0 ⟨u, hu, h⟩)
      have hins : insert v P ∈
          H.powerset.filter (fun P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset hv hPH, ?_⟩
        intro a ha c hc hac
        rw [Finset.mem_insert] at ha hc
        rcases ha with ha | ha
        · rcases hc with hc | hc
          · exact absurd (ha.trans hc.symm) hac
          · rw [ha]
            exact (hbsymm _ _).mp (hcon c hc)
        · rcases hc with hc | hc
          · rw [hc]
            exact hcon a ha
          · exact hPb a ha c hc hac
      have h1 := hPmax _ hins
      rw [Finset.card_insert_of_notMem hvP] at h1
      omega
  · intro u hu v hv hnb
    rw [hband] at hnb
    have h1 := hD u (hPH hu) v hv
    by_cases hf : f u = f v
    · have h2 := hsame u v hf
      constructor
      · intro _
        omega
      · intro _
        exact hf
    · have h2 := hdiff u v hf
      constructor
      · intro h
        exact absurd h hf
      · intro h
        exfalso
        omega

def inS (i : Fin 5) (t : Fin 5 × Fin 26) : Bool :=
  if t.2.val < 4 then decide (i = t.1 - 1 ∨ i = t.1 + 1)
  else if t.2.val < 8 then decide (i = t.1 ∨ i = t.1 + 1)
  else decide (i = t.1)

def adj (s t : Fin 5 × Fin 26) : Bool :=
  (decide (s.2 = 0) && inS s.1 t) || (decide (t.2 = 0) && inS t.1 s)

def ers (t : Fin 5 × Fin 26) : Bool := decide (t.2.val = 3 ∨ t.2.val = 7)

set_option maxRecDepth 100000 in
theorem adj_irrefl : ∀ t : Fin 5 × Fin 26, adj t t = false := by
  decide +kernel

theorem adj_symm (s t : Fin 5 × Fin 26) : adj s t = adj t s := by
  unfold adj
  exact Bool.or_comm _ _

theorem ers_card : (Finset.univ.filter (fun t : Fin 5 × Fin 26 => ers t = true)).card = 10 := by
  decide

theorem ers_piv : ∀ k : Fin 5, ers (k, 0) = false := by decide

set_option maxRecDepth 100000 in
theorem deg_base : ∀ s : Fin 5 × Fin 26, ers s = false →
    (Finset.univ.filter (fun t : Fin 5 × Fin 26 => ers t = false ∧ adj s t = true)).card ≤ 30 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dist_base : ∀ i k : Fin 5, i ≠ k →
    (Finset.univ.filter (fun t : Fin 5 × Fin 26 => adj (i, 0) t ≠ adj (k, 0) t)).card = 60 := by
  decide +kernel

theorem card_fst {T : Type} [Fintype T] (b : ℕ) (p : T → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun w : T × Fin b => p w.1)).card = (Finset.univ.filter p).card * b := by
  have h : (Finset.univ.filter (fun w : T × Fin b => p w.1)) =
      (Finset.univ.filter p) ×ˢ (Finset.univ : Finset (Fin b)) := by
    ext ⟨t, q⟩
    simp
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem count_e {T : Type} [Fintype T] {N b : ℕ} (e : T × Fin b ≃ Fin N) (p : T → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun u : Fin N => p (e.symm u).1)).card = (Finset.univ.filter p).card * b := by
  rw [← card_fst b p, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e.symm _ _ (fun u => rfl)

theorem partB (b : ℕ) (hb : 0 < b) :
    ∃ (E : Fin (130 * b) → Fin (130 * b) → Bool) (X P : Finset (Fin (130 * b))),
      (∀ v, E v v = false) ∧ (∀ u v, E u v = E v u) ∧ X.card = 10 * b ∧
      (∀ u ∈ P, u ∉ X) ∧ P.card = 5 ∧
      (∀ v, v ∉ X → 4 * Nat.card {j : Fin (130 * b) // j ∉ X ∧ E v j = true} ≤ 130 * b - 10 * b) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        2 * Nat.card {j : Fin (130 * b) // j ∈ (Finset.univ : Finset (Fin (130 * b))) ∧ E u j ≠ E v j} =
          130 * b - 10 * b := by
  classical
  have hcard : Fintype.card ((Fin 5 × Fin 26) × Fin b) = 130 * b := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty ((Fin 5 × Fin 26) × Fin b ≃ Fin (130 * b)) := ⟨Fintype.equivFinOfCardEq hcard⟩
  have hinj : Function.Injective (fun k : Fin 5 => e ((k, (0 : Fin 26)), (⟨0, hb⟩ : Fin b))) := by
    intro i k h
    have h2 := e.injective h
    simpa using h2
  obtain ⟨pv, hpv⟩ : ∃ pv : Fin 5 ↪ Fin (130 * b), ∀ k, pv k = e ((k, (0 : Fin 26)), (⟨0, hb⟩ : Fin b)) :=
    ⟨⟨_, hinj⟩, fun k => rfl⟩
  have hsym : ∀ k, (e.symm (pv k)).1 = (k, (0 : Fin 26)) := by
    intro k
    rw [hpv, Equiv.symm_apply_apply]
  obtain ⟨E, hE⟩ : ∃ E : Fin (130 * b) → Fin (130 * b) → Bool,
      ∀ u v, E u v = adj (e.symm u).1 (e.symm v).1 := ⟨fun u v => adj (e.symm u).1 (e.symm v).1, fun u v => rfl⟩
  obtain ⟨X, hXm⟩ : ∃ X : Finset (Fin (130 * b)), X = Finset.univ.filter (fun u => ers (e.symm u).1 = true) :=
    ⟨_, rfl⟩
  have hXmem : ∀ u, u ∉ X ↔ ers (e.symm u).1 = false := by
    intro u
    rw [hXm, Finset.mem_filter]
    simp
  refine ⟨E, X, Finset.univ.map pv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hE]
    exact adj_irrefl _
  · intro u v
    rw [hE, hE]
    exact adj_symm _ _
  · rw [hXm, count_e e (fun t => ers t = true), ers_card]
  · intro u hu
    rw [Finset.mem_map] at hu
    obtain ⟨k, _, rfl⟩ := hu
    rw [hXmem, hsym]
    exact ers_piv k
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro v hv
    rw [hXmem] at hv
    have h1 : Nat.card {j : Fin (130 * b) // j ∉ X ∧ E v j = true} =
        (Finset.univ.filter (fun j : Fin (130 * b) =>
          ers (e.symm j).1 = false ∧ adj (e.symm v).1 (e.symm j).1 = true)).card := by
      rw [bridge]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun j => by
        rw [hXmem, hE]
        simp))
    rw [h1, count_e e (fun t => ers t = false ∧ adj (e.symm v).1 t = true)]
    have h2 := deg_base (e.symm v).1 hv
    have h3 := Nat.mul_le_mul_right b h2
    omega
  · intro u hu v hv huv
    rw [Finset.mem_map] at hu hv
    obtain ⟨i, _, rfl⟩ := hu
    obtain ⟨k, _, rfl⟩ := hv
    have hik : i ≠ k := fun h => huv (by rw [h])
    have h1 : Nat.card {j : Fin (130 * b) // j ∈ (Finset.univ : Finset (Fin (130 * b))) ∧ E (pv i) j ≠ E (pv k) j} =
        (Finset.univ.filter (fun j : Fin (130 * b) =>
          adj (i, 0) (e.symm j).1 ≠ adj (k, 0) (e.symm j).1)).card := by
      rw [bridge]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun j => by
        rw [hE, hE, hsym, hsym]))
    rw [h1, count_e e (fun t => adj (i, 0) t ≠ adj (k, 0) t), dist_base i k hik]
    omega

end PEqualNP.Outside.L_pcx_703

theorem PEqualNP.Outside.L_pcx_703 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ n r : ℕ, 13*r < n → ∀ (E : Fin n → Fin n → Bool) (X : Finset (Fin n))
    (f : Fin n → Bool), X.card ≤ r →
  let V : Finset (Fin n) := Finset.univ
  let H := V \ X
  let dist := fun (u v : Fin n) => (V.filter (fun j => E u j ≠ E v j)).card
  let band := fun (u v : Fin n) =>
    n ≤ 2*dist u v+r ∧ 2*dist u v ≤ n+r
  (∀ v ∈ H, 4*(H.filter (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ H.card) →
  (∀ P : Finset (Fin n), P ⊆ H → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) →
      P.card ≤ 4) ∧
    ∃ P : Finset (Fin n), P ⊆ H ∧ P.card ≤ 4 ∧
      (∀ v ∈ H, ∃ u ∈ P, ¬ band u v) ∧
      ∀ u ∈ P, ∀ v ∈ H, ¬ band u v → (f u = f v ↔ 2*dist u v < n)) ∧
∀ b : ℕ, 0 < b →
  let n := 130*b
  let r := 10*b
  let V : Finset (Fin n) := Finset.univ
  ∃ (E : Fin n → Fin n → Bool) (X P : Finset (Fin n)),
    (∀ v, E v v = false) ∧ (∀ u v, E u v = E v u) ∧ X.card = r ∧
    P ⊆ V \ X ∧ P.card = 5 ∧
    (∀ v ∈ V \ X, 4*((V \ X).filter (fun j => E v j = true)).card ≤ n-r) ∧
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      2*(V.filter (fun j => E u j ≠ E v j)).card = n-r) := by
  refine ⟨?_, ?_⟩
  · intro n r hnr E X f hX V H dist band hgood
    exact PEqualNP.Outside.L_pcx_703.partA n r hnr E X H f hX
      (fun j => by simp only [H, V, Finset.mem_sdiff, Finset.mem_univ, true_and])
      dist (fun u v => PEqualNP.Outside.L_pcx_703.bridge _ _ _)
      band (fun u v => Iff.rfl)
      (fun v hv => by
        have h := hgood v hv
        rw [PEqualNP.Outside.L_pcx_703.bridge] at h
        simpa only [PEqualNP.Outside.L_pcx_703.dec_bridge] using h)
  · intro b hb n r V
    obtain ⟨E, X, P, h1, h2, h3, h4, h5, h6, h7⟩ := PEqualNP.Outside.L_pcx_703.partB b hb
    refine ⟨E, X, P, h1, h2, h3, ?_, h5, ?_, ?_⟩
    · intro u hu
      simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact h4 u hu
    · intro v hv
      simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
      rw [PEqualNP.Outside.L_pcx_703.bridge]
      refine le_of_eq_of_le ?_ (h6 v hv)
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun j => by
        simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and]))
    · intro u hu v hv huv
      rw [PEqualNP.Outside.L_pcx_703.bridge]
      exact h7 u hu v hv huv
