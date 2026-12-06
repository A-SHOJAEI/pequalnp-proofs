import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2656_aux

open Finset

abbrev Cell (n : ℕ) := Fin n × Fin n

def Rook {n : ℕ} (D : Finset (Cell n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

def cnt {n : ℕ} (F S : Finset (Cell n)) : ℕ :=
  (univ.filter (fun π : Equiv.Perm (Fin n) =>
    (∀ c ∈ F, π c.1 = c.2) ∧ ∀ c ∈ S, π c.1 ≠ c.2)).card

theorem rook_mono {n : ℕ} {D D' : Finset (Cell n)} (h : D' ⊆ D) (hD : Rook D) : Rook D' :=
  fun a ha b hb hab => hD a (h ha) b (h hb) hab

theorem cnt_split {n : ℕ} (F S : Finset (Cell n)) (c : Cell n) :
    cnt F S = cnt F (insert c S) + cnt (insert c F) S := by
  unfold cnt
  have := card_filter_add_card_filter_not (s := univ.filter (fun π : Equiv.Perm (Fin n) =>
    (∀ c ∈ F, π c.1 = c.2) ∧ ∀ c ∈ S, π c.1 ≠ c.2)) (fun π : Equiv.Perm (Fin n) => π c.1 = c.2)
  rw [← this, add_comm]
  congr 1
  · congr 1; ext π
    simp only [mem_filter, mem_univ, true_and, forall_mem_insert]; tauto
  · congr 1; ext π
    simp only [mem_filter, mem_univ, true_and, forall_mem_insert]; tauto

theorem cnt_anti {n : ℕ} (F S S' : Finset (Cell n)) (h : S' ⊆ S) : cnt F S ≤ cnt F S' := by
  unfold cnt
  apply card_le_card
  intro π hπ
  simp only [mem_filter, mem_univ, true_and] at hπ ⊢
  exact ⟨hπ.1, fun c hc => hπ.2 c (h hc)⟩

theorem rook_card {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) : D.card ≤ n := by
  have := card_le_card_of_injOn Prod.fst (s := D) (t := (univ : Finset (Fin n)))
    (fun _ _ => mem_coe.mpr (mem_univ _)) (fun a ha b hb h => hD a ha b hb (Or.inl h))
  simpa using this

theorem rows_card {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) : (D.image Prod.fst).card = D.card :=
  card_image_of_injOn (fun a ha b hb h => hD a ha b hb (Or.inl h))

theorem cols_card {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) : (D.image Prod.snd).card = D.card :=
  card_image_of_injOn (fun a ha b hb h => hD a ha b hb (Or.inr h))

theorem cnt_base {n : ℕ} : ∀ F : Finset (Cell n), Rook F → cnt F ∅ = (n - F.card).factorial := by
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; simp [cnt, Fintype.card_perm]
  | insert c F hc ih =>
    intro hR
    have hF := ih (rook_mono (subset_insert _ _) hR)
    have hcard := rook_card _ hR
    rw [card_insert_of_notMem hc] at hcard ⊢
    -- fibres over the image of c.1
    have hfib : cnt F ∅ = ∑ q : Fin n, ((univ.filter (fun π : Equiv.Perm (Fin n) =>
        (∀ c ∈ F, π c.1 = c.2) ∧ ∀ c ∈ (∅ : Finset (Cell n)), π c.1 ≠ c.2)).filter
          (fun π => π c.1 = q)).card := by
      unfold cnt
      exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    have hcol : ∀ q : Fin n, (∃ d ∈ F, d.2 = q) → ((univ.filter (fun π : Equiv.Perm (Fin n) =>
        (∀ c ∈ F, π c.1 = c.2) ∧ ∀ c ∈ (∅ : Finset (Cell n)), π c.1 ≠ c.2)).filter
          (fun π => π c.1 = q)).card = 0 := by
      intro q ⟨d, hd, hdq⟩
      rw [card_eq_zero, filter_eq_empty_iff]
      intro π hπ hq
      simp only [mem_filter, mem_univ, true_and] at hπ
      have h1 := hπ.1 d hd
      have : d.1 = c.1 := π.injective (by rw [h1, hq, hdq])
      have := hR d (mem_insert_of_mem hd) c (mem_insert_self _ _) (Or.inl this)
      exact hc (this ▸ hd)
    have hfree : ∀ q : Fin n, ¬ (∃ d ∈ F, d.2 = q) → ((univ.filter (fun π : Equiv.Perm (Fin n) =>
        (∀ c ∈ F, π c.1 = c.2) ∧ ∀ c ∈ (∅ : Finset (Cell n)), π c.1 ≠ c.2)).filter
          (fun π => π c.1 = q)).card = cnt (insert c F) ∅ := by
      intro q hq
      unfold cnt
      have hne : ∀ d ∈ F, d.2 ≠ c.2 := by
        intro d hd h
        have := hR d (mem_insert_of_mem hd) c (mem_insert_self _ _) (Or.inr h)
        exact hc (this ▸ hd)
      have hnq : ∀ d ∈ F, d.2 ≠ q := fun d hd h => hq ⟨d, hd, h⟩
      apply card_bij' (fun π _ => Equiv.swap q c.2 * π) (fun π _ => Equiv.swap q c.2 * π)
      · intro π hπ
        simp only [mem_filter, mem_univ, true_and, forall_mem_insert, Equiv.Perm.mul_apply,
          notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hπ ⊢
        refine ⟨by rw [hπ.2]; exact Equiv.swap_apply_left _ _, fun d hd => ?_⟩
        rw [hπ.1 d hd]; exact Equiv.swap_apply_of_ne_of_ne (hnq d hd) (hne d hd)
      · intro π hπ
        simp only [mem_filter, mem_univ, true_and, forall_mem_insert, Equiv.Perm.mul_apply,
          notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hπ ⊢
        refine ⟨fun d hd => ?_, by rw [hπ.1]; exact Equiv.swap_apply_right _ _⟩
        rw [hπ.2 d hd]; exact Equiv.swap_apply_of_ne_of_ne (hnq d hd) (hne d hd)
      · intro π _; simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro π _; simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hfib, ← sum_filter_add_sum_filter_not univ (fun q : Fin n => ∃ d ∈ F, d.2 = q)] at hF
    rw [sum_eq_zero (fun q hq => hcol q (mem_filter.mp hq).2), zero_add,
      sum_congr rfl (fun q hq => hfree q (mem_filter.mp hq).2), sum_const, smul_eq_mul] at hF
    have hcnt : (univ.filter (fun q : Fin n => ¬ ∃ d ∈ F, d.2 = q)).card = n - F.card := by
      have : univ.filter (fun q : Fin n => ¬ ∃ d ∈ F, d.2 = q) = univ \ F.image Prod.snd := by
        ext q; simp
      rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        cols_card F (rook_mono (subset_insert _ _) hR)]
    rw [hcnt] at hF
    obtain ⟨m, hm⟩ : ∃ m, n - F.card = m + 1 := ⟨n - F.card - 1, by omega⟩
    rw [hm, Nat.factorial_succ] at hF
    rw [show n - (F.card + 1) = m by omega]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hF


theorem free_row {n : ℕ} (F : Finset (Cell n)) (hF : Rook F) (h : F.card < n) :
    ∃ p : Fin n, ∀ d ∈ F, d.1 ≠ p := by
  by_contra hno
  push_neg at hno
  have hs : (univ : Finset (Fin n)) ⊆ F.image Prod.fst := by
    intro p _; obtain ⟨d, hd, hdp⟩ := hno p; exact mem_image.mpr ⟨d, hd, hdp⟩
  have := card_le_card hs
  rw [card_univ, Fintype.card_fin, rows_card F hF] at this
  omega

theorem free_col {n : ℕ} (F S : Finset (Cell n)) (hF : Rook F) (hS : Rook S) (p : Fin n)
    (h : F.card + 2 ≤ n) : ∃ q : Fin n, (∀ d ∈ F, d.2 ≠ q) ∧ (p, q) ∉ S := by
  by_contra hno
  push_neg at hno
  have hsub : (univ : Finset (Fin n)) ⊆
      F.image Prod.snd ∪ (S.filter (fun s => s.1 = p)).image Prod.snd := by
    intro q _
    by_cases hq : ∀ d ∈ F, d.2 ≠ q
    · have := hno q hq
      exact mem_union_right _ (mem_image.mpr ⟨(p, q), mem_filter.mpr ⟨this, rfl⟩, rfl⟩)
    · push_neg at hq
      obtain ⟨d, hd, hdq⟩ := hq
      exact mem_union_left _ (mem_image.mpr ⟨d, hd, hdq⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (F.image Prod.snd) ((S.filter (fun s => s.1 = p)).image Prod.snd)
  have h3 : ((S.filter (fun s => s.1 = p)).image Prod.snd).card ≤ 1 := by
    refine card_image_le.trans ?_
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    exact hS a ha.1 b hb.1 (Or.inl (ha.2.trans hb.2.symm))
  rw [card_univ, Fintype.card_fin] at h1
  rw [cols_card F hF] at h2
  omega

theorem rook_insert {n : ℕ} (F : Finset (Cell n)) (x : Cell n) (hF : Rook F)
    (hx : ∀ d ∈ F, d.1 ≠ x.1 ∧ d.2 ≠ x.2) : Rook (insert x F) := by
  intro a ha b hb hab
  rw [mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exfalso; rcases hab with h | h
    · exact (hx b hb).1 h.symm
    · exact (hx b hb).2 h.symm
  · exfalso; rcases hab with h | h
    · exact (hx a ha).1 h
    · exact (hx a ha).2 h
  · exact hF a ha b hb hab

theorem cnt_ge {n : ℕ} (F S F' : Finset (Cell n)) (hFF : F ⊆ F')
    (hS : ∀ π : Equiv.Perm (Fin n), (∀ c ∈ F', π c.1 = c.2) → ∀ s ∈ S, π s.1 ≠ s.2) :
    cnt F' ∅ ≤ cnt F S := by
  unfold cnt
  apply card_le_card
  intro π hπ
  simp only [mem_filter, mem_univ, true_and, notMem_empty, IsEmpty.forall_iff, implies_true,
    and_true] at hπ ⊢
  exact ⟨fun c hc => hπ c (hFF hc), hS π hπ⟩

theorem cnt_pos {n : ℕ} : ∀ m, ∀ F S : Finset (Cell n), n = F.card + m → 2 ≤ m →
    Rook (F ∪ S) → Disjoint F S → 0 < cnt F S := by
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
    intro F S hm h2 hR hD
    have hF : Rook F := rook_mono subset_union_left hR
    have hS : Rook S := rook_mono subset_union_right hR
    have hSr : ∀ s ∈ S, ∀ d ∈ F, s.1 ≠ d.1 := by
      intro s hs d hd h
      have := hR s (mem_union_right _ hs) d (mem_union_left _ hd) (Or.inl h)
      exact disjoint_left.mp hD hd (this ▸ hs)
    have hSc : ∀ s ∈ S, ∀ d ∈ F, s.2 ≠ d.2 := by
      intro s hs d hd h
      have := hR s (mem_union_right _ hs) d (mem_union_left _ hd) (Or.inr h)
      exact disjoint_left.mp hD hd (this ▸ hs)
    rcases Nat.lt_or_ge 2 (m + 1) with hbig | hsmall
    · obtain ⟨p, hp⟩ := free_row F hF (by omega)
      obtain ⟨q, hq, hpq⟩ := free_col F S hF hS p (by omega)
      have hpF : (p, q) ∉ F := fun h => hp _ h rfl
      have hpos := ih (insert (p, q) F) (S.filter (fun s => s.1 ≠ p ∧ s.2 ≠ q))
        (by rw [card_insert_of_notMem hpF]; omega) (by omega) ?_ ?_
      · refine lt_of_lt_of_le hpos ?_
        unfold cnt
        apply card_le_card
        intro π hπ
        simp only [mem_filter, mem_univ, true_and, forall_mem_insert] at hπ ⊢
        obtain ⟨⟨hπp, hπF⟩, hπS⟩ := hπ
        refine ⟨hπF, fun s hs => ?_⟩
        by_cases hs1 : s.1 = p
        · rw [hs1, hπp]
          intro hq'
          have hs' : s = (p, q) := Prod.ext hs1 hq'.symm
          exact hpq (hs' ▸ hs)
        · by_cases hs2 : s.2 = q
          · intro h
            exact hs1 (π.injective (h.trans (hs2.trans hπp.symm)))
          · exact hπS s ⟨hs, hs1, hs2⟩
      · intro a ha b hb hab
        simp only [mem_union, mem_insert, mem_filter] at ha hb
        rcases ha with (rfl | ha) | ⟨ha, ha1, ha2⟩ <;> rcases hb with (rfl | hb) | ⟨hb, hb1, hb2⟩
        · rfl
        · exfalso; rcases hab with h | h
          · exact hp b hb h.symm
          · exact hq b hb h.symm
        · exfalso; rcases hab with h | h
          · exact hb1 h.symm
          · exact hb2 h.symm
        · exfalso; rcases hab with h | h
          · exact hp a ha h
          · exact hq a ha h
        · exact hR a (mem_union_left _ ha) b (mem_union_left _ hb) hab
        · exact hR a (mem_union_left _ ha) b (mem_union_right _ hb) hab
        · exfalso; rcases hab with h | h
          · exact ha1 h
          · exact ha2 h
        · exact hR a (mem_union_right _ ha) b (mem_union_left _ hb) hab
        · exact hR a (mem_union_right _ ha) b (mem_union_right _ hb) hab
      · rw [disjoint_left]
        intro a ha hb
        simp only [mem_insert, mem_filter] at ha hb
        rcases ha with rfl | ha
        · exact hb.2.1 rfl
        · exact disjoint_left.mp hD ha hb.1
    · have hm1 : m = 1 := by omega
      subst hm1
      have hr : (univ \ F.image Prod.fst).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, rows_card F hF]; omega
      have hc : (univ \ F.image Prod.snd).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cols_card F hF]; omega
      obtain ⟨p1, p2, hp12, hpe⟩ := card_eq_two.mp hr
      obtain ⟨q1, q2, hq12, hqe⟩ := card_eq_two.mp hc
      have hpr : ∀ x : Fin n, x ∉ F.image Prod.fst → x = p1 ∨ x = p2 := by
        intro x hx
        have : x ∈ univ \ F.image Prod.fst := mem_sdiff.mpr ⟨mem_univ _, hx⟩
        rw [hpe] at this
        simpa using this
      have hqr : ∀ x : Fin n, x ∉ F.image Prod.snd → x = q1 ∨ x = q2 := by
        intro x hx
        have : x ∈ univ \ F.image Prod.snd := mem_sdiff.mpr ⟨mem_univ _, hx⟩
        rw [hqe] at this
        simpa using this
      have fp : ∀ x, x ∈ univ \ F.image Prod.fst → ∀ d ∈ F, d.1 ≠ x := by
        intro x hx d hd h
        exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨d, hd, h⟩)
      have fq : ∀ x, x ∈ univ \ F.image Prod.snd → ∀ d ∈ F, d.2 ≠ x := by
        intro x hx d hd h
        exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨d, hd, h⟩)
      have hp1 := fp p1 (by rw [hpe]; simp)
      have hp2 := fp p2 (by rw [hpe]; simp)
      have hq1 := fq q1 (by rw [hqe]; simp)
      have hq2 := fq q2 (by rw [hqe]; simp)
      have hs1 : ∀ s ∈ S, s.1 = p1 ∨ s.1 = p2 := by
        intro s hs; apply hpr
        intro h; obtain ⟨d, hd, hds⟩ := mem_image.mp h; exact hSr s hs d hd hds.symm
      have hs2 : ∀ s ∈ S, s.2 = q1 ∨ s.2 = q2 := by
        intro s hs; apply hqr
        intro h; obtain ⟨d, hd, hds⟩ := mem_image.mp h; exact hSc s hs d hd hds.symm
      -- two completions
      have key : ∀ x1 x2 : Fin n, x1 ≠ x2 → (∀ d ∈ F, d.2 ≠ x1) → (∀ d ∈ F, d.2 ≠ x2) →
          (p1, x1) ∉ S → (p2, x2) ∉ S → (∀ s ∈ S, s.2 = x1 ∨ s.2 = x2) → 0 < cnt F S := by
        intro x1 x2 hx12 hx1 hx2 hS1 hS2 hsx
        have hR1 : Rook (insert (p2, x2) F) :=
          rook_insert F _ hF (fun d hd => ⟨hp2 d hd, hx2 d hd⟩)
        have hR2 : Rook (insert (p1, x1) (insert (p2, x2) F)) := by
          apply rook_insert _ _ hR1
          intro d hd
          rw [mem_insert] at hd
          rcases hd with rfl | hd
          · exact ⟨hp12.symm, hx12.symm⟩
          · exact ⟨hp1 d hd, hx1 d hd⟩
        have hn1 : (p2, x2) ∉ F := fun h => hp2 _ h rfl
        have hn2 : (p1, x1) ∉ insert (p2, x2) F := by
          rw [mem_insert]; rintro (h | h)
          · exact hp12 (congrArg Prod.fst h)
          · exact hp1 _ h rfl
        have hcard : (insert (p1, x1) (insert (p2, x2) F)).card = n := by
          rw [card_insert_of_notMem hn2, card_insert_of_notMem hn1]; omega
        have h1 := cnt_base _ hR2
        rw [hcard, Nat.sub_self, Nat.factorial_zero] at h1
        have h2 := cnt_ge F S (insert (p1, x1) (insert (p2, x2) F))
          (fun d hd => mem_insert_of_mem (mem_insert_of_mem hd)) ?_
        · omega
        · intro π hπ s hs
          simp only [forall_mem_insert] at hπ
          obtain ⟨e1, e2, _⟩ := hπ
          rcases hs1 s hs with h | h <;> rcases hsx s hs with h' | h'
          · exact absurd (show s = (p1, x1) from Prod.ext h h') (fun e => hS1 (e ▸ hs))
          · rw [h, h']; exact fun e => hx12 (e1.symm.trans e)
          · rw [h, h']; exact fun e => hx12 (e2.symm.trans e).symm
          · exact absurd (show s = (p2, x2) from Prod.ext h h') (fun e => hS2 (e ▸ hs))
      by_cases hx : (p1, q1) ∈ S ∨ (p2, q2) ∈ S
      · apply key q2 q1 hq12.symm hq2 hq1
        · intro h
          rcases hx with hx | hx
          · exact hq12 (congrArg Prod.snd (hS _ hx _ h (Or.inl rfl)))
          · exact hp12 (congrArg Prod.fst (hS _ h _ hx (Or.inr rfl)))
        · intro h
          rcases hx with hx | hx
          · exact hp12 (congrArg Prod.fst (hS _ hx _ h (Or.inr rfl)))
          · exact hq12 (congrArg Prod.snd (hS _ h _ hx (Or.inl rfl)))
        · intro s hs; rcases hs2 s hs with h | h
          · exact Or.inr h
          · exact Or.inl h
      · push_neg at hx
        exact key q1 q2 hq12 hq1 hq2 hx.1 hx.2 hs2

def Comp {n : ℕ} (F S : Finset (Cell n)) : Prop := Rook (F ∪ S) ∧ Disjoint F S

theorem comp_erase {n : ℕ} {F S : Finset (Cell n)} (h : Comp F S) {c : Cell n} (hc : c ∈ S) :
    Comp F (S.erase c) ∧ Comp (insert c F) (S.erase c) ∧ c ∉ F := by
  have hcF : c ∉ F := fun hcF => disjoint_left.mp h.2 hcF hc
  refine ⟨⟨rook_mono (union_subset_union_right (erase_subset _ _)) h.1,
    disjoint_of_subset_right (erase_subset _ _) h.2⟩, ⟨rook_mono ?_ h.1, ?_⟩, hcF⟩
  · exact union_subset (insert_subset (mem_union_right _ hc) subset_union_left)
      ((erase_subset _ _).trans subset_union_right)
  · rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _, disjoint_of_subset_right (erase_subset _ _) h.2⟩

theorem cnt_size {n : ℕ} : ∀ s, ∀ F S F' S' : Finset (Cell n), Comp F S → Comp F' S' →
    F.card = F'.card → S.card = s → S'.card = s → cnt F S = cnt F' S' := by
  intro s
  induction s with
  | zero =>
    intro F S F' S' h h' hF hS hS'
    rw [card_eq_zero] at hS hS'
    subst hS; subst hS'
    rw [cnt_base F (rook_mono subset_union_left h.1), cnt_base F' (rook_mono subset_union_left h'.1),
      hF]
  | succ s ih =>
    intro F S F' S' h h' hF hS hS'
    obtain ⟨c, hc⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨c', hc'⟩ : S'.Nonempty := card_pos.mp (by omega)
    have e1 := cnt_split F (S.erase c) c
    have e2 := cnt_split F' (S'.erase c') c'
    rw [insert_erase hc] at e1
    rw [insert_erase hc'] at e2
    obtain ⟨g1, g2, g3⟩ := comp_erase h hc
    obtain ⟨g1', g2', g3'⟩ := comp_erase h' hc'
    have k1 := ih F (S.erase c) F' (S'.erase c') g1 g1' hF (by rw [card_erase_of_mem hc]; omega)
      (by rw [card_erase_of_mem hc']; omega)
    have k2 := ih (insert c F) (S.erase c) (insert c' F') (S'.erase c') g2 g2'
      (by rw [card_insert_of_notMem g3, card_insert_of_notMem g3', hF])
      (by rw [card_erase_of_mem hc]; omega) (by rw [card_erase_of_mem hc']; omega)
    omega

theorem cnt_lt {n : ℕ} (F S S0 : Finset (Cell n)) (h : Comp F S) (hsub : S0 ⊆ S) (hne : S0 ≠ S)
    (hn : F.card + 3 ≤ n) : cnt F S < cnt F S0 := by
  obtain ⟨c, hcS, hc0⟩ : ∃ c ∈ S, c ∉ S0 := by
    by_contra hno; push_neg at hno; exact hne (Subset.antisymm hsub hno)
  have e := cnt_split F S0 c
  have hle := cnt_anti F S (insert c S0) (insert_subset hcS hsub)
  have hcF : c ∉ F := fun hcF => disjoint_left.mp h.2 hcF hcS
  have hpos := cnt_pos (n - F.card - 1) (insert c F) S0 (by rw [card_insert_of_notMem hcF]; omega)
    (by omega) (rook_mono (union_subset (insert_subset (mem_union_right _ hcS) subset_union_left)
      (hsub.trans subset_union_right)) h.1)
    (by rw [disjoint_insert_left]; exact ⟨hc0, disjoint_of_subset_right hsub h.2⟩)
  omega

noncomputable def cof {n : ℕ} (D : Finset (Cell n)) (z : Cell n) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π z.1 = z.2 ∧
      ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card

def off {n : ℕ} (D : Finset (Cell n)) (z : Cell n) : Finset (Cell n) :=
  D.filter (fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2)

def jc {n : ℕ} (D : Finset (Cell n)) (z : Cell n) : ℕ := (off D z).card

theorem cof_eq {n : ℕ} (D : Finset (Cell n)) (z : Cell n) : cof D z = cnt {z} (off D z) := by
  unfold cof cnt off
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha => h2 a ha.1 ha.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha hne => ?_⟩
    by_cases h : a.2 = z.2
    · intro e; exact hne (π.injective (e.trans (h.trans h1.symm)))
    · exact h2 a ⟨ha, hne, h⟩

theorem comp_off {n : ℕ} {D : Finset (Cell n)} (hD : Rook D) (z : Cell n) (S : Finset (Cell n))
    (hS : S ⊆ off D z) : Comp {z} S := by
  have hS' : ∀ a ∈ S, a ∈ D ∧ a.1 ≠ z.1 ∧ a.2 ≠ z.2 := fun a ha => mem_filter.mp (hS ha)
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_union, mem_singleton] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exfalso; rcases hab with h | h
      · exact (hS' b hb).2.1 h.symm
      · exact (hS' b hb).2.2 h.symm
    · exfalso; rcases hab with h | h
      · exact (hS' a ha).2.1 h
      · exact (hS' a ha).2.2 h
    · exact hD a (hS' a ha).1 b (hS' b hb).1 hab
  · rw [disjoint_singleton_left]
    intro h; exact (hS' z h).2.1 rfl

theorem cof_iff {n : ℕ} (hn : 4 ≤ n) (D E : Finset (Cell n)) (hD : Rook D) (hE : Rook E)
    (z : Cell n) : cof D z = cof E z ↔ jc D z = jc E z := by
  rw [cof_eq, cof_eq]
  unfold jc
  constructor
  · intro h
    by_contra hne
    have gen : ∀ D E : Finset (Cell n), Rook D → Rook E → (off D z).card < (off E z).card →
        cnt {z} (off E z) < cnt {z} (off D z) := by
      intro D E hD hE hlt
      obtain ⟨S0, hS0, hS0c⟩ := exists_subset_card_eq hlt.le
      have h1 := cnt_lt {z} (off E z) S0 (comp_off hE z _ subset_rfl) hS0
        (fun h => by rw [h] at hS0c; omega) (by simp; omega)
      have h2 := cnt_size _ {z} S0 {z} (off D z) (comp_off hE z _ hS0) (comp_off hD z _ subset_rfl)
        rfl hS0c rfl
      omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := gen D E hD hE hlt; omega
    · have := gen E D hE hD hlt; omega
  · intro h
    exact cnt_size _ {z} (off D z) {z} (off E z) (comp_off hD z _ subset_rfl)
      (comp_off hE z _ subset_rfl) rfl rfl h.symm


def ind {n : ℕ} (D : Finset (Cell n)) (z : Cell n) : ℤ := if z ∈ D then 1 else 0

def eps {n : ℕ} (D E : Finset (Cell n)) (z : Cell n) : ℤ := ind D z - ind E z

def rho {n : ℕ} (D E : Finset (Cell n)) (i : Fin n) : ℤ := ∑ k, eps D E (i, k)

def kap {n : ℕ} (D E : Finset (Cell n)) (k : Fin n) : ℤ := ∑ i, eps D E (i, k)

def dlt {n : ℕ} (D E : Finset (Cell n)) : ℤ := ∑ i, rho D E i

theorem jc_int {n : ℕ} (D : Finset (Cell n)) (z : Cell n) :
    (jc D z : ℤ) = (∑ i, ∑ k, ind D (i, k)) - (∑ k, ind D (z.1, k)) - (∑ i, ind D (i, z.2))
      + ind D z := by
  have h1 : jc D z = (univ.filter (fun w : Cell n => w ∈ D ∧ w.1 ≠ z.1 ∧ w.2 ≠ z.2)).card := by
    unfold jc off; congr 1; ext w; simp
  rw [h1, card_filter]
  push_cast
  have h2 : ∀ w : Cell n, ((if w ∈ D ∧ w.1 ≠ z.1 ∧ w.2 ≠ z.2 then 1 else 0 : ℤ)) =
      ind D w - (if w.1 = z.1 then ind D w else 0) - (if w.2 = z.2 then ind D w else 0)
        + (if w = z then ind D w else 0) := by
    intro w
    unfold ind
    by_cases hw : w ∈ D
    · by_cases e1 : w.1 = z.1 <;> by_cases e2 : w.2 = z.2
      · have : w = z := Prod.ext e1 e2
        simp [hw, e1, e2, this]
      · have : w ≠ z := fun h => e2 (h ▸ rfl)
        simp [hw, e1, e2, this]
      · have : w ≠ z := fun h => e1 (h ▸ rfl)
        simp [hw, e1, e2, this]
      · have : w ≠ z := fun h => e1 (h ▸ rfl)
        simp [hw, e1, e2, this]
    · simp [hw]
  rw [sum_congr rfl (fun w _ => h2 w)]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_ite_eq']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show (∑ x : Fin n, ∑ y : Fin n, if x = z.1 then ind D (x, y) else 0) =
    ∑ y, ind D (z.1, y) by rw [Finset.sum_comm]; simp]

theorem jc_diff {n : ℕ} (D E : Finset (Cell n)) (z : Cell n) :
    (jc D z : ℤ) - jc E z = dlt D E - rho D E z.1 - kap D E z.2 + eps D E z := by
  rw [jc_int, jc_int]
  unfold dlt rho kap eps
  simp only [sum_sub_distrib]
  ring

theorem eps_cases {n : ℕ} (D E : Finset (Cell n)) (z : Cell n) :
    (eps D E z = 1 ∧ z ∈ D ∧ z ∉ E) ∨ (eps D E z = -1 ∧ z ∉ D ∧ z ∈ E) ∨
      (eps D E z = 0 ∧ (z ∈ D ↔ z ∈ E)) := by
  unfold eps ind
  by_cases h1 : z ∈ D <;> by_cases h2 : z ∈ E <;> simp [h1, h2]

theorem row_le_one {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) (i : Fin n) :
    (univ.filter (fun k => (i, k) ∈ D)).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact congrArg Prod.snd (hD _ hx _ hy (Or.inl rfl))

theorem col_le_one {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) (k : Fin n) :
    (univ.filter (fun i => (i, k) ∈ D)).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact congrArg Prod.fst (hD _ hx _ hy (Or.inr rfl))

theorem rowpair {n : ℕ} {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E) (i : Fin n)
    {k k' : Fin n} (hk : k ≠ k') (h : eps D E (i, k) = eps D E (i, k')) : eps D E (i, k) = 0 := by
  rcases eps_cases D E (i, k) with ⟨e, m, _⟩ | ⟨e, _, m⟩ | ⟨e, _⟩
  · rcases eps_cases D E (i, k') with ⟨e', m', _⟩ | ⟨e', _, _⟩ | ⟨e', _⟩
    · exact absurd (congrArg Prod.snd (hD _ m _ m' (Or.inl rfl))) hk
    · omega
    · omega
  · rcases eps_cases D E (i, k') with ⟨e', _, _⟩ | ⟨e', _, m'⟩ | ⟨e', _⟩
    · omega
    · exact absurd (congrArg Prod.snd (hE _ m _ m' (Or.inl rfl))) hk
    · omega
  · exact e

theorem colpair {n : ℕ} {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E) (k : Fin n)
    {i i' : Fin n} (hi : i ≠ i') (h : eps D E (i, k) = eps D E (i', k)) : eps D E (i, k) = 0 := by
  rcases eps_cases D E (i, k) with ⟨e, m, _⟩ | ⟨e, _, m⟩ | ⟨e, _⟩
  · rcases eps_cases D E (i', k) with ⟨e', m', _⟩ | ⟨e', _, _⟩ | ⟨e', _⟩
    · exact absurd (congrArg Prod.fst (hD _ m _ m' (Or.inr rfl))) hi
    · omega
    · omega
  · rcases eps_cases D E (i', k) with ⟨e', _, _⟩ | ⟨e', _, m'⟩ | ⟨e', _⟩
    · omega
    · exact absurd (congrArg Prod.fst (hE _ m _ m' (Or.inr rfl))) hi
    · omega
  · exact e

theorem cl_row {n : ℕ} {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E) (i i' : Fin n)
    (K : Finset (Fin n)) (hK : 3 ≤ K.card) (t : ℤ)
    (h : ∀ k ∈ K, eps D E (i, k) - eps D E (i', k) = t) : t = 0 := by
  by_contra ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hs : K ⊆ univ.filter (fun k => (i, k) ∈ E) ∪ univ.filter (fun k => (i', k) ∈ D) := by
      intro k hk
      have := h k hk
      rcases eps_cases D E (i, k) with ⟨e, _, _⟩ | ⟨e, _, m⟩ | ⟨e, _⟩
      · rcases eps_cases D E (i', k) with ⟨e', m', _⟩ | ⟨e', _, _⟩ | ⟨e', _⟩ <;>
          first | omega | exact mem_union_right _ (by simpa using m')
      · exact mem_union_left _ (by simpa using m)
      · rcases eps_cases D E (i', k) with ⟨e', m', _⟩ | ⟨e', _, _⟩ | ⟨e', _⟩ <;>
          first | omega | exact mem_union_right _ (by simpa using m')
    have := (card_le_card hs).trans (card_union_le _ _)
    have := row_le_one E hE i
    have := row_le_one D hD i'
    omega
  · have hs : K ⊆ univ.filter (fun k => (i, k) ∈ D) ∪ univ.filter (fun k => (i', k) ∈ E) := by
      intro k hk
      have := h k hk
      rcases eps_cases D E (i, k) with ⟨e, m, _⟩ | ⟨e, _, _⟩ | ⟨e, _⟩
      · exact mem_union_left _ (by simpa using m)
      · rcases eps_cases D E (i', k) with ⟨e', _, _⟩ | ⟨e', _, m'⟩ | ⟨e', _⟩ <;> try omega
      · rcases eps_cases D E (i', k) with ⟨e', _, _⟩ | ⟨e', _, m'⟩ | ⟨e', _⟩ <;>
          first | omega | exact mem_union_right _ (by simpa using m')
    have := (card_le_card hs).trans (card_union_le _ _)
    have := row_le_one D hD i
    have := row_le_one E hE i'
    omega

theorem cl_col {n : ℕ} {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E) (k k' : Fin n)
    (I : Finset (Fin n)) (hI : 3 ≤ I.card) (t : ℤ)
    (h : ∀ i ∈ I, eps D E (i, k) - eps D E (i, k') = t) : t = 0 := by
  by_contra ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hs : I ⊆ univ.filter (fun i => (i, k) ∈ E) ∪ univ.filter (fun i => (i, k') ∈ D) := by
      intro i hi
      have := h i hi
      rcases eps_cases D E (i, k) with ⟨e, _, _⟩ | ⟨e, _, m⟩ | ⟨e, _⟩
      · rcases eps_cases D E (i, k') with ⟨e', m', _⟩ | ⟨e', _, _⟩ | ⟨e', _⟩ <;>
          first | omega | exact mem_union_right _ (by simpa using m')
      · exact mem_union_left _ (by simpa using m)
      · rcases eps_cases D E (i, k') with ⟨e', m', _⟩ | ⟨e', _, _⟩ | ⟨e', _⟩ <;>
          first | omega | exact mem_union_right _ (by simpa using m')
    have := (card_le_card hs).trans (card_union_le _ _)
    have := col_le_one E hE k
    have := col_le_one D hD k'
    omega
  · have hs : I ⊆ univ.filter (fun i => (i, k) ∈ D) ∪ univ.filter (fun i => (i, k') ∈ E) := by
      intro i hi
      have := h i hi
      rcases eps_cases D E (i, k) with ⟨e, m, _⟩ | ⟨e, _, _⟩ | ⟨e, _⟩
      · exact mem_union_left _ (by simpa using m)
      · rcases eps_cases D E (i, k') with ⟨e', _, _⟩ | ⟨e', _, m'⟩ | ⟨e', _⟩ <;> try omega
      · rcases eps_cases D E (i, k') with ⟨e', _, _⟩ | ⟨e', _, m'⟩ | ⟨e', _⟩ <;>
          first | omega | exact mem_union_right _ (by simpa using m')
    have := (card_le_card hs).trans (card_union_le _ _)
    have := col_le_one D hD k
    have := col_le_one E hE k'
    omega

theorem avoid {n : ℕ} (s : Finset (Fin n)) (h : s.card < n) : ∃ x : Fin n, x ∉ s := by
  by_contra hno
  push_neg at hno
  have : (univ : Finset (Fin n)) ⊆ s := fun x _ => hno x
  have := card_le_card this
  rw [card_univ, Fintype.card_fin] at this
  omega

theorem avoid2 {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, hz⟩ := avoid {x, y} ((card_insert_le _ _).trans_lt (by simp; omega))
  simp only [mem_insert, mem_singleton, not_or] at hz
  exact ⟨z, hz⟩

theorem avoid3 {n : ℕ} (hn : 4 ≤ n) (x y w : Fin n) : ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ z ≠ w := by
  obtain ⟨z, hz⟩ := avoid {x, y, w} ((card_insert_le _ _).trans_lt
    (by have := card_insert_le y {w}; simp at this ⊢; omega))
  simp only [mem_insert, mem_singleton, not_or] at hz
  exact ⟨z, hz⟩

theorem card_erase_univ {n : ℕ} (a : Fin n) : (univ.erase a).card = n - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem eq_of_eps {n : ℕ} {D E : Finset (Cell n)} (h : ∀ z, eps D E z = 0) : D = E := by
  ext z
  rcases eps_cases D E z with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨_, h'⟩
  · have := h z; omega
  · have := h z; omega
  · exact h'

theorem block_ne {n : ℕ} (hn : 4 ≤ n) {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E)
    (hDE : D ≠ E) (a b : Fin n) : ∃ z : Cell n, z.1 ≠ a ∧ z.2 ≠ b ∧ jc D z ≠ jc E z := by
  by_contra H
  push_neg at H
  have hG : ∀ i k, i ≠ a → k ≠ b → dlt D E - rho D E i - kap D E k + eps D E (i, k) = 0 := by
    intro i k hi hk
    have := jc_diff D E (i, k)
    rw [H (i, k) hi hk, sub_self] at this
    exact this.symm
  have hK : 3 ≤ (univ.erase b).card := by rw [card_erase_univ]; omega
  have hI : 3 ≤ (univ.erase a).card := by rw [card_erase_univ]; omega
  have s1 : ∀ i i', i ≠ a → i' ≠ a → rho D E i = rho D E i' := by
    intro i i' hi hi'
    have := cl_row hD hE i i' (univ.erase b) hK (rho D E i - rho D E i') (by
      intro k hk
      have hk' := ne_of_mem_erase hk
      have := hG i k hi hk'; have := hG i' k hi' hk'; linarith)
    linarith
  have s1' : ∀ i i', i ≠ a → i' ≠ a → ∀ k, k ≠ b → eps D E (i, k) = eps D E (i', k) := by
    intro i i' hi hi' k hk
    have := hG i k hi hk; have := hG i' k hi' hk; have := s1 i i' hi hi'; linarith
  have s2 : ∀ k k', k ≠ b → k' ≠ b → kap D E k = kap D E k' := by
    intro k k' hk hk'
    have := cl_col hD hE k k' (univ.erase a) hI (kap D E k - kap D E k') (by
      intro i hi
      have hi' := ne_of_mem_erase hi
      have := hG i k hi' hk; have := hG i k' hi' hk'; linarith)
    linarith
  have s2' : ∀ k k', k ≠ b → k' ≠ b → ∀ i, i ≠ a → eps D E (i, k) = eps D E (i, k') := by
    intro k k' hk hk' i hi
    have := hG i k hi hk; have := hG i k' hi hk'; have := s2 k k' hk hk'; linarith
  have s3 : ∀ i k, i ≠ a → k ≠ b → eps D E (i, k) = 0 := by
    intro i k hi hk
    obtain ⟨k', hk'1, hk'2⟩ := avoid2 (by omega) b k
    exact rowpair hD hE i (Ne.symm hk'2) (s2' k k' hk hk'1 i hi)
  have s4 : ∀ i, i ≠ a → rho D E i = eps D E (i, b) := by
    intro i hi
    unfold rho
    exact Fintype.sum_eq_single b (fun k hk => s3 i k hi hk)
  have s4' : ∀ k, k ≠ b → kap D E k = eps D E (a, k) := by
    intro k hk
    unfold kap
    exact Fintype.sum_eq_single a (fun i hi => s3 i k hi hk)
  have s5 : ∀ i k, i ≠ a → k ≠ b → dlt D E = rho D E i + kap D E k := by
    intro i k hi hk; have := hG i k hi hk; rw [s3 i k hi hk] at this; linarith
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin n, k0 ≠ b := by
    obtain ⟨z, hz, _⟩ := avoid2 (by omega) b b; exact ⟨z, hz⟩
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0 ≠ a := by
    obtain ⟨z, hz, _⟩ := avoid2 (by omega) a a; exact ⟨z, hz⟩
  have s6 : ∀ i, i ≠ a → eps D E (i, b) = 0 := by
    intro i hi
    obtain ⟨i', hi'1, hi'2⟩ := avoid2 (by omega) a i
    have e1 := s5 i k0 hi hk0
    have e2 := s5 i' k0 hi'1 hk0
    rw [s4 i hi] at e1; rw [s4 i' hi'1] at e2
    exact colpair hD hE b (Ne.symm hi'2) (by linarith)
  have s7 : ∀ k, k ≠ b → eps D E (a, k) = 0 := by
    intro k hk
    obtain ⟨k', hk'1, hk'2⟩ := avoid2 (by omega) b k
    have e1 := s5 i0 k hi0 hk
    have e2 := s5 i0 k' hi0 hk'1
    rw [s4 i0 hi0, s6 i0 hi0, s4' k hk] at e1
    rw [s4 i0 hi0, s6 i0 hi0, s4' k' hk'1] at e2
    exact rowpair hD hE a (Ne.symm hk'2) (by linarith)
  have hd0 : dlt D E = 0 := by
    have := s5 i0 k0 hi0 hk0
    rw [s4 i0 hi0, s6 i0 hi0, s4' k0 hk0, s7 k0 hk0] at this
    linarith
  have s8 : eps D E (a, b) = 0 := by
    have h1 : dlt D E = rho D E a := by
      unfold dlt
      exact Fintype.sum_eq_single a (fun i hi => by rw [s4 i hi, s6 i hi])
    have h2 : rho D E a = eps D E (a, b) := by
      unfold rho
      exact Fintype.sum_eq_single b (fun k hk => s7 k hk)
    linarith
  apply hDE
  apply eq_of_eps
  intro z
  by_cases h1 : z.1 = a <;> by_cases h2 : z.2 = b
  · have : z = (a, b) := Prod.ext h1 h2
    rw [this]; exact s8
  · have : z = (a, z.2) := Prod.ext h1 rfl
    rw [this]; exact s7 _ h2
  · have : z = (z.1, b) := Prod.ext rfl h2
    rw [this]; exact s6 _ h1
  · exact s3 z.1 z.2 h1 h2


theorem block_two {n : ℕ} (hn : 4 ≤ n) {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E)
    (hDE : D ≠ E) (a b : Fin n) :
    2 ≤ (univ.filter (fun z : Cell n => ((z.1 ≠ a ∧ z.2 ≠ b) ∨ z = (a, b)) ∧
      jc D z ≠ jc E z)).card := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨⟨p, q⟩, hp, hq, hpq⟩ := block_ne hn hD hE hDE a b
  simp only at hp hq
  have hmem : (p, q) ∈ univ.filter (fun z : Cell n => ((z.1 ≠ a ∧ z.2 ≠ b) ∨ z = (a, b)) ∧
      jc D z ≠ jc E z) := by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨Or.inl ⟨hp, hq⟩, hpq⟩
  have H : ∀ z : Cell n, ((z.1 ≠ a ∧ z.2 ≠ b) ∨ z = (a, b)) → z ≠ (p, q) → jc D z = jc E z := by
    intro z hz hzpq
    by_contra hne
    have hz' : z ∈ univ.filter (fun z : Cell n => ((z.1 ≠ a ∧ z.2 ≠ b) ∨ z = (a, b)) ∧
        jc D z ≠ jc E z) := by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨hz, hne⟩
    exact hzpq (card_le_one.mp (by omega) z hz' (p, q) hmem)
  have hG : ∀ i k, i ≠ a → k ≠ b → (i, k) ≠ (p, q) →
      dlt D E - rho D E i - kap D E k + eps D E (i, k) = 0 := by
    intro i k hi hk hne
    have := jc_diff D E (i, k)
    rw [H (i, k) (Or.inl ⟨hi, hk⟩) hne, sub_self] at this
    exact this.symm
  have hGab : dlt D E - rho D E a - kap D E b + eps D E (a, b) = 0 := by
    have := jc_diff D E (a, b)
    rw [H (a, b) (Or.inr rfl) (fun h => hp (congrArg Prod.fst h).symm), sub_self] at this
    exact this.symm
  have hGpq : dlt D E - rho D E p - kap D E q + eps D E (p, q) ≠ 0 := by
    have := jc_diff D E (p, q)
    intro h0
    rw [h0] at this
    exact hpq (by exact_mod_cast sub_eq_zero.mp this)
  have hK : 3 ≤ (univ.erase b).card := by rw [card_erase_univ]; omega
  have hI : 3 ≤ (univ.erase a).card := by rw [card_erase_univ]; omega
  have s1 : ∀ i i', i ≠ a → i ≠ p → i' ≠ a → i' ≠ p → rho D E i = rho D E i' := by
    intro i i' hi hip hi' hip'
    have := cl_row hD hE i i' (univ.erase b) hK (rho D E i - rho D E i') (by
      intro k hk
      have hk' := ne_of_mem_erase hk
      have := hG i k hi hk' (fun h => hip (congrArg Prod.fst h))
      have := hG i' k hi' hk' (fun h => hip' (congrArg Prod.fst h)); linarith)
    linarith
  have s1' : ∀ i i', i ≠ a → i ≠ p → i' ≠ a → i' ≠ p → ∀ k, k ≠ b →
      eps D E (i, k) = eps D E (i', k) := by
    intro i i' hi hip hi' hip' k hk
    have := hG i k hi hk (fun h => hip (congrArg Prod.fst h))
    have := hG i' k hi' hk (fun h => hip' (congrArg Prod.fst h))
    have := s1 i i' hi hip hi' hip'; linarith
  have s2 : ∀ k k', k ≠ b → k ≠ q → k' ≠ b → k' ≠ q → kap D E k = kap D E k' := by
    intro k k' hk hkq hk' hkq'
    have := cl_col hD hE k k' (univ.erase a) hI (kap D E k - kap D E k') (by
      intro i hi
      have hi' := ne_of_mem_erase hi
      have := hG i k hi' hk (fun h => hkq (congrArg Prod.snd h))
      have := hG i k' hi' hk' (fun h => hkq' (congrArg Prod.snd h)); linarith)
    linarith
  have s2' : ∀ k k', k ≠ b → k ≠ q → k' ≠ b → k' ≠ q → ∀ i, i ≠ a →
      eps D E (i, k) = eps D E (i, k') := by
    intro k k' hk hkq hk' hkq' i hi
    have := hG i k hi hk (fun h => hkq (congrArg Prod.snd h))
    have := hG i k' hi hk' (fun h => hkq' (congrArg Prod.snd h))
    have := s2 k k' hk hkq hk' hkq'; linarith
  have s3 : ∀ i k, i ≠ a → i ≠ p → k ≠ b → k ≠ q → eps D E (i, k) = 0 := by
    intro i k hi hip hk hkq
    obtain ⟨k', h1, h2, h3⟩ := avoid3 hn b q k
    exact rowpair hD hE i (Ne.symm h3) (s2' k k' hk hkq h1 h2 i hi)
  have s4 : ∀ k, k ≠ b → k ≠ q → eps D E (p, k) = 0 := by
    intro k hk hkq
    obtain ⟨k', h1, h2, h3⟩ := avoid3 hn b q k
    exact rowpair hD hE p (Ne.symm h3) (s2' k k' hk hkq h1 h2 p hp)
  have s5 : ∀ i, i ≠ a → i ≠ p → eps D E (i, q) = 0 := by
    intro i hi hip
    obtain ⟨i', h1, h2, h3⟩ := avoid3 hn a p i
    exact colpair hD hE q (Ne.symm h3) (s1' i i' hi hip h1 h2 q hq)
  have s6 : ∀ i, i ≠ a → i ≠ p → rho D E i = eps D E (i, b) := by
    intro i hi hip
    unfold rho
    apply Fintype.sum_eq_single b
    intro k hk
    by_cases hkq : k = q
    · rw [hkq]; exact s5 i hi hip
    · exact s3 i k hi hip hk hkq
  have s6' : ∀ k, k ≠ b → k ≠ q → kap D E k = eps D E (a, k) := by
    intro k hk hkq
    unfold kap
    apply Fintype.sum_eq_single a
    intro i hi
    by_cases hip : i = p
    · rw [hip]; exact s4 k hk hkq
    · exact s3 i k hi hip hk hkq
  obtain ⟨i0, hi0a, hi0p⟩ := avoid2 (by omega) a p
  obtain ⟨k0, hk0b, hk0q⟩ := avoid2 (by omega) b q
  have s7 : ∀ i k, i ≠ a → i ≠ p → k ≠ b → k ≠ q → dlt D E = rho D E i + kap D E k := by
    intro i k hi hip hk hkq
    have := hG i k hi hk (fun h => hip (congrArg Prod.fst h))
    rw [s3 i k hi hip hk hkq] at this; linarith
  have s8 : ∀ i, i ≠ a → i ≠ p → eps D E (i, b) = 0 := by
    intro i hi hip
    obtain ⟨i', h1, h2, h3⟩ := avoid3 hn a p i
    have := s1 i i' hi hip h1 h2
    rw [s6 i hi hip, s6 i' h1 h2] at this
    exact colpair hD hE b (Ne.symm h3) this
  have s9 : ∀ k, k ≠ b → k ≠ q → eps D E (a, k) = 0 := by
    intro k hk hkq
    obtain ⟨k', h1, h2, h3⟩ := avoid3 hn b q k
    have e1 := s7 i0 k hi0a hi0p hk hkq
    have e2 := s7 i0 k' hi0a hi0p h1 h2
    rw [s6 i0 hi0a hi0p, s8 i0 hi0a hi0p, s6' k hk hkq] at e1
    rw [s6 i0 hi0a hi0p, s8 i0 hi0a hi0p, s6' k' h1 h2] at e2
    exact rowpair hD hE a (Ne.symm h3) (by linarith)
  have hd0 : dlt D E = 0 := by
    have := s7 i0 k0 hi0a hi0p hk0b hk0q
    rw [s6 i0 hi0a hi0p, s8 i0 hi0a hi0p, s6' k0 hk0b hk0q, s9 k0 hk0b hk0q] at this; linarith
  have hrp : rho D E p = 0 := by
    have := hG p k0 hp hk0b (fun h => hk0q (congrArg Prod.snd h))
    rw [s4 k0 hk0b hk0q, hd0, s6' k0 hk0b hk0q, s9 k0 hk0b hk0q] at this; linarith
  have hkq : kap D E q = 0 := by
    have := hG i0 q hi0a hq (fun h => hi0p (congrArg Prod.fst h))
    rw [s5 i0 hi0a hi0p, hd0, s6 i0 hi0a hi0p, s8 i0 hi0a hi0p] at this; linarith
  have e11 : rho D E p = eps D E (p, b) + eps D E (p, q) := by
    unfold rho
    exact Fintype.sum_eq_add b q (Ne.symm hq) (fun k hk => s4 k hk.1 hk.2)
  have e12 : kap D E q = eps D E (a, q) + eps D E (p, q) := by
    unfold kap
    exact Fintype.sum_eq_add a p (Ne.symm hp) (fun i hi => s5 i hi.1 hi.2)
  have e13 : dlt D E = rho D E a + rho D E p := by
    unfold dlt
    exact Fintype.sum_eq_add a p (Ne.symm hp)
      (fun i hi => by rw [s6 i hi.1 hi.2, s8 i hi.1 hi.2])
  have e14 : rho D E a = eps D E (a, b) + eps D E (a, q) := by
    unfold rho
    exact Fintype.sum_eq_add b q (Ne.symm hq) (fun k hk => s9 k hk.1 hk.2)
  have e15 : kap D E b = eps D E (a, b) + eps D E (p, b) := by
    unfold kap
    exact Fintype.sum_eq_add a p (Ne.symm hp) (fun i hi => s8 i hi.1 hi.2)
  apply hGpq
  linarith

def Dset {n : ℕ} (D E : Finset (Cell n)) : Finset (Cell n) := univ.filter (fun z => jc D z ≠ jc E z)

theorem four_le {n : ℕ} (hn : 4 ≤ n) {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E)
    (hDE : D ≠ E) : 4 ≤ (Dset D E).card := by
  obtain ⟨z1, -, -, h1⟩ := block_ne hn hD hE hDE ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨w, hw1, hw2, hw⟩ := block_ne hn hD hE hDE z1.1 z1.2
  have h2 := block_two hn hD hE hDE z1.1 w.2
  set X := univ.filter (fun z : Cell n => ((z.1 ≠ z1.1 ∧ z.2 ≠ w.2) ∨ z = (z1.1, w.2)) ∧
    jc D z ≠ jc E z) with hX
  have hz1X : z1 ∉ X := by
    rw [hX, mem_filter]
    rintro ⟨_, (⟨h, _⟩ | h), _⟩
    · exact h rfl
    · exact hw2 (congrArg Prod.snd h).symm
  have hwX : w ∉ X := by
    rw [hX, mem_filter]
    rintro ⟨_, (⟨_, h⟩ | h), _⟩
    · exact h rfl
    · exact hw1 (by simpa using congrArg Prod.fst h)
  have hz1w : z1 ∉ insert w X := by
    rw [mem_insert]; rintro (h | h)
    · exact hw1 (congrArg Prod.fst h).symm
    · exact hz1X h
  have hsub : insert z1 (insert w X) ⊆ Dset D E := by
    intro z hz
    simp only [mem_insert] at hz
    unfold Dset
    rcases hz with h | h | h
    · rw [h]; simpa using h1
    · rw [h]; simpa using hw
    · rw [hX, mem_filter] at h; simpa using h.2.2
  have := card_le_card hsub
  rw [card_insert_of_notMem hz1w, card_insert_of_notMem hwX] at this
  omega

theorem rowsum {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) (i : Fin n) :
    ∑ k, ind D (i, k) = if ∃ c ∈ D, c.1 = i then 1 else 0 := by
  split_ifs with h
  · obtain ⟨c, hc, hci⟩ := h
    have hc' : (i, c.2) ∈ D := by rw [show (i, c.2) = c from Prod.ext hci.symm rfl]; exact hc
    rw [Fintype.sum_eq_single c.2]
    · simp [ind, hc']
    · intro k hk
      have : (i, k) ∉ D := fun hmem => hk (congrArg Prod.snd (hD _ hmem _ hc' (Or.inl rfl)))
      simp [ind, this]
  · apply Finset.sum_eq_zero
    intro k _
    have : (i, k) ∉ D := fun hmem => h ⟨(i, k), hmem, rfl⟩
    simp [ind, this]

theorem colsum {n : ℕ} (D : Finset (Cell n)) (hD : Rook D) (k : Fin n) :
    ∑ i, ind D (i, k) = if ∃ c ∈ D, c.2 = k then 1 else 0 := by
  split_ifs with h
  · obtain ⟨c, hc, hck⟩ := h
    have hc' : (c.1, k) ∈ D := by rw [show (c.1, k) = c from Prod.ext rfl hck.symm]; exact hc
    rw [Fintype.sum_eq_single c.1]
    · simp [ind, hc']
    · intro i hi
      have : (i, k) ∉ D := fun hmem => hi (congrArg Prod.fst (hD _ hmem _ hc' (Or.inr rfl)))
      simp [ind, this]
  · apply Finset.sum_eq_zero
    intro i _
    have : (i, k) ∉ D := fun hmem => h ⟨(i, k), hmem, rfl⟩
    simp [ind, this]

theorem same_rc {n : ℕ} {D E : Finset (Cell n)} (hD : Rook D) (hE : Rook E)
    (hr : ∀ i, (∃ c ∈ D, c.1 = i) ↔ (∃ c ∈ E, c.1 = i))
    (hc : ∀ k, (∃ c ∈ D, c.2 = k) ↔ (∃ c ∈ E, c.2 = k))
    (z : Cell n) (hzD : z ∉ D) (hzE : z ∉ E) : jc D z = jc E z := by
  have hrho : ∀ i, rho D E i = 0 := by
    intro i; unfold rho eps
    rw [sum_sub_distrib, rowsum D hD, rowsum E hE]
    by_cases h : ∃ c ∈ D, c.1 = i
    · simp [h, (hr i).mp h]
    · simp [h, mt (hr i).mpr h]
  have hkap : ∀ k, kap D E k = 0 := by
    intro k; unfold kap eps
    rw [sum_sub_distrib, colsum D hD, colsum E hE]
    by_cases h : ∃ c ∈ D, c.2 = k
    · simp [h, (hc k).mp h]
    · simp [h, mt (hc k).mpr h]
  have hd : dlt D E = 0 := by unfold dlt; simp [hrho]
  have he : eps D E z = 0 := by simp [eps, ind, hzD, hzE]
  have := jc_diff D E z
  rw [hd, hrho, hkap, he] at this
  have : (jc D z : ℤ) = jc E z := by linarith
  exact_mod_cast this

theorem switch {n : ℕ} {a c b d : Fin n} (hac : a ≠ c) (hbd : b ≠ d) :
    Rook ({(a, b), (c, d)} : Finset (Cell n)) ∧ Rook ({(a, d), (c, b)} : Finset (Cell n)) ∧
    ({(a, b), (c, d)} : Finset (Cell n)) ≠ {(a, d), (c, b)} ∧
    ∀ z, jc {(a, b), (c, d)} z ≠ jc {(a, d), (c, b)} z →
      z = (a, b) ∨ z = (c, d) ∨ z = (a, d) ∨ z = (c, b) := by
  have r1 : Rook ({(a, b), (c, d)} : Finset (Cell n)) := by
    intro x hx y hy h
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [eq_comm]
  have r2 : Rook ({(a, d), (c, b)} : Finset (Cell n)) := by
    intro x hx y hy h
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [eq_comm]
  refine ⟨r1, r2, ?_, ?_⟩
  · intro h
    have : (a, b) ∈ ({(a, d), (c, b)} : Finset (Cell n)) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
    rcases this with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hbd h'
    · exact hac h'
  · intro z hz
    by_contra hno
    push_neg at hno
    apply hz
    apply same_rc r1 r2
    · intro i; simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    · intro k; simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hno.1, hno.2.1⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hno.2.2.1, hno.2.2.2⟩


def Lfree {n : ℕ} (T : Finset (Cell n)) : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d → (a, b) ∈ T → (a, d) ∈ T → (c, b) ∈ T → False

def crossS {n : ℕ} (a b : Fin n) : Finset (Cell n) :=
  univ.filter (fun z => (z.1 = a ∧ z.2 ≠ b) ∨ (z.1 ≠ a ∧ z.2 = b))

def RS {n : ℕ} (T : Finset (Cell n)) (c : Cell n) : Prop := ∀ c' ∈ T, c'.1 = c.1 → c' = c

open Classical in
noncomputable def phi {n : ℕ} (T : Finset (Cell n)) (c : Cell n) : Fin n ⊕ Fin n :=
  if RS T c then Sum.inl c.1 else Sum.inr c.2

theorem phi_rs {n : ℕ} {T : Finset (Cell n)} {c : Cell n} (h : RS T c) :
    phi T c = Sum.inl c.1 := by unfold phi; simp [h]

theorem phi_nrs {n : ℕ} {T : Finset (Cell n)} {c : Cell n} (h : ¬ RS T c) :
    phi T c = Sum.inr c.2 := by unfold phi; simp [h]

theorem star {n : ℕ} (hn : 3 ≤ n) (T : Finset (Cell n)) (hT : Lfree T) :
    T.card ≤ 2 * n - 2 ∧ (T.card = 2 * n - 2 → ∃ a b, T = crossS a b) := by
  have hcs : ∀ c ∈ T, ¬ RS T c → ∀ c' ∈ T, c'.2 = c.2 → c' = c := by
    intro c hc hns c' hc' h2
    by_contra hne
    simp only [RS, not_forall] at hns
    obtain ⟨y, hy, hy1, hyc⟩ := hns
    have hy2 : y.2 ≠ c.2 := fun h => hyc (Prod.ext hy1 h)
    have hc'1 : c'.1 ≠ c.1 := fun h => hne (Prod.ext h h2)
    apply hT c.1 c.2 c'.1 y.2 (Ne.symm hc'1) (Ne.symm hy2)
    · exact hc
    · rw [← hy1]; exact hy
    · rw [← h2]; exact hc'
  have hinj : Set.InjOn (phi T) T := by
    intro x hx y hy hxy
    by_cases hxs : RS T x <;> by_cases hys : RS T y
    · rw [phi_rs hxs, phi_rs hys] at hxy
      exact (hxs y hy (Sum.inl.inj hxy).symm).symm
    · rw [phi_rs hxs, phi_nrs hys] at hxy; exact absurd hxy (by simp)
    · rw [phi_nrs hxs, phi_rs hys] at hxy; exact absurd hxy (by simp)
    · rw [phi_nrs hxs, phi_nrs hys] at hxy
      exact (hcs x hx hxs y hy (Sum.inr.inj hxy).symm).symm
  have hcard : (T.image (phi T)).card = T.card := card_image_of_injOn hinj
  by_cases hmr : ∃ c ∈ T, ¬ RS T c
  · by_cases hmc : ∃ c ∈ T, ∃ c' ∈ T, c.2 = c'.2 ∧ c ≠ c'
    · obtain ⟨ca, hca, hcans⟩ := hmr
      obtain ⟨cb, hcb, cb', hcb', hcb2, hne⟩ := hmc
      have hsub : T.image (phi T) ⊆ univ \ {Sum.inl ca.1, Sum.inr cb.2} := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
        constructor
        · intro h
          by_cases hcs' : RS T c
          · rw [phi_rs hcs'] at h
            have e := hcs' ca hca (Sum.inl.inj h).symm
            exact hcans (e ▸ hcs')
          · rw [phi_nrs hcs'] at h; exact absurd h (by simp)
        · intro h
          by_cases hcs' : RS T c
          · rw [phi_rs hcs'] at h; exact absurd h (by simp)
          · rw [phi_nrs hcs'] at h
            have h' := Sum.inr.inj h
            exact hne ((hcs c hc hcs' cb hcb h'.symm).trans
              (hcs c hc hcs' cb' hcb' (hcb2 ▸ h').symm).symm)
      have hc2 : (univ \ {Sum.inl ca.1, Sum.inr cb.2} : Finset (Fin n ⊕ Fin n)).card = 2 * n - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_sum, Fintype.card_fin,
          card_pair (by simp)]
        omega
      have hle := card_le_card hsub
      rw [hc2, hcard] at hle
      refine ⟨hle, fun heq => ?_⟩
      have himg : T.image (phi T) = univ \ {Sum.inl ca.1, Sum.inr cb.2} :=
        eq_of_subset_of_card_le hsub (by rw [hc2, hcard, heq])
      set a := ca.1 with ha
      set b := cb.2 with hb
      have hi : ∀ i, i ≠ a → ∃ c ∈ T, RS T c ∧ c.1 = i := by
        intro i hia
        have : Sum.inl i ∈ T.image (phi T) := by
          rw [himg]; simp [hia]
        obtain ⟨c, hc, hci⟩ := mem_image.mp this
        by_cases hcs' : RS T c
        · rw [phi_rs hcs'] at hci; exact ⟨c, hc, hcs', Sum.inl.inj hci⟩
        · rw [phi_nrs hcs'] at hci; exact absurd hci (by simp)
      have hk : ∀ k, k ≠ b → ∃ c ∈ T, ¬ RS T c ∧ c.2 = k := by
        intro k hkb
        have : Sum.inr k ∈ T.image (phi T) := by
          rw [himg]; simp [hkb]
        obtain ⟨c, hc, hck⟩ := mem_image.mp this
        by_cases hcs' : RS T c
        · rw [phi_rs hcs'] at hck; exact absurd hck (by simp)
        · rw [phi_nrs hcs'] at hck; exact ⟨c, hc, hcs', Sum.inr.inj hck⟩
      have hrow : ∀ c ∈ T, ¬ RS T c → c.1 = a := by
        intro c hc hcs'
        by_contra hca'
        obtain ⟨c', hc', hrs, hc'1⟩ := hi c.1 hca'
        exact hcs' ((hrs c hc hc'1.symm) ▸ hrs)
      refine ⟨a, b, ?_⟩
      ext z
      simp only [crossS, mem_filter, mem_univ, true_and]
      constructor
      · intro hz
        by_cases hzs : RS T z
        · have hz1 : z.1 ≠ a := by
            intro h
            have e := hzs ca hca (by rw [h])
            exact hcans (e ▸ hzs)
          refine Or.inr ⟨hz1, ?_⟩
          by_contra hz2
          obtain ⟨c, hc, hcs', hc2⟩ := hk z.2 hz2
          have e := hcs c hc hcs' z hz hc2.symm
          exact hcs' (e ▸ hzs)
        · refine Or.inl ⟨hrow z hz hzs, ?_⟩
          intro hz2
          exact hne ((hcs z hz hzs cb hcb (by rw [hz2])).trans
            (hcs z hz hzs cb' hcb' (by rw [hz2, hcb2])).symm)
      · rintro (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
        · obtain ⟨c, hc, hcs', hc2⟩ := hk z.2 hz2
          have : c = z := Prod.ext ((hrow c hc hcs').trans hz1.symm) hc2
          exact this ▸ hc
        · obtain ⟨c, hc, hrs, hc1⟩ := hi z.1 hz1
          have hc2 : c.2 = b := by
            by_contra hc2
            obtain ⟨c', hc', hcs', hc'2⟩ := hk c.2 hc2
            have e := hcs c' hc' hcs' c hc hc'2.symm
            exact hcs' (e ▸ hrs)
          have : c = z := Prod.ext hc1 (hc2.trans hz2.symm)
          exact this ▸ hc
    · push_neg at hmc
      have : T.card ≤ n := by
        have := card_le_card_of_injOn Prod.snd (s := T) (t := (univ : Finset (Fin n)))
          (fun _ _ => by simp) (fun x hx y hy hxy => hmc x hx y hy hxy)
        simpa using this
      exact ⟨by omega, fun h => by omega⟩
  · push_neg at hmr
    have : T.card ≤ n := by
      have := card_le_card_of_injOn Prod.fst (s := T) (t := (univ : Finset (Fin n)))
        (fun _ _ => by simp) (fun x hx y hy hxy => hmr y hy x hx hxy)
      simpa using this
    exact ⟨by omega, fun h => by omega⟩

theorem cycle_pair {n : ℕ} (hn : 1 ≤ n) (T : Finset (Cell n)) (hT : 2 * n ≤ T.card) :
    ∃ D E : Finset (Cell n), D ⊆ T ∧ E ⊆ T ∧ Rook D ∧ Rook E ∧ D ≠ E ∧
      (∀ i, (∃ c ∈ D, c.1 = i) ↔ (∃ c ∈ E, c.1 = i)) ∧
      (∀ k, (∃ c ∈ D, c.2 = k) ↔ (∃ c ∈ E, c.2 = k)) := by
  classical
  let R : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop :=
    fun x y => ∃ c ∈ T, x = Sum.inl c.1 ∧ y = Sum.inr c.2
  let G : SimpleGraph (Fin n ⊕ Fin n) := SimpleGraph.fromRel R
  have hadj : ∀ x y, G.Adj x y → ∃ c ∈ T, (x = Sum.inl c.1 ∧ y = Sum.inr c.2) ∨
      (x = Sum.inr c.2 ∧ y = Sum.inl c.1) := by
    intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩
    · exact ⟨c, hc, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨c, hc, Or.inr ⟨h2, h1⟩⟩
  have hcard : Nat.card (Fin n ⊕ Fin n) ≤ G.edgeSet.ncard := by
    have hsub : ((T.image (fun c : Cell n => s(Sum.inl c.1, Sum.inr c.2)) : Finset _) :
        Set (Sym2 (Fin n ⊕ Fin n))) ⊆ G.edgeSet := by
      intro e he
      rw [mem_coe, mem_image] at he
      obtain ⟨c, hc, rfl⟩ := he
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl ⟨c, hc, rfl, rfl⟩⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, card_image_of_injective] at h1
    · simp only [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_sum]; omega
    · intro x y hxy
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
        or_false] at hxy
      exact Prod.ext hxy.1 hxy.2
  haveI : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hcard
  have hL : 3 ≤ c.length := hc.three_le_length
  have hw0 : c.getVert 0 = v := c.getVert_zero
  have hwL : c.getVert c.length = v := c.getVert_length
  have hinj : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → c.getVert i = c.getVert j →
      i = j := fun i j hi1 hi2 hj1 hj2 h => hc.getVert_injOn ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ h
  have hinj0 : ∀ i j, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j := by
    intro i j hi hj h
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · have h' : c.getVert c.length = c.getVert j := hwL.trans (hw0.symm.trans h)
      have := hinj _ _ (by omega) le_rfl hj0 hj.le h'; omega
    · have h' : c.getVert i = c.getVert c.length := h.trans (hw0.trans hwL.symm)
      have := hinj _ _ hi0 hi.le (by omega) le_rfl h'; omega
    · exact hinj _ _ hi0 hi.le hj0 hj.le h
  set L := c.length with hLdef
  have stepR : ∀ i < L, ∀ r, c.getVert i = Sum.inl r → ∃ k, c.getVert (i + 1) = Sum.inr k ∧ (r, k) ∈ T := by
    intro i hi r hr
    obtain ⟨d, hd, (⟨h1, h2⟩ | ⟨h1, _⟩)⟩ := hadj _ _ (c.adj_getVert_succ hi)
    · rw [hr] at h1; have e := Sum.inl.inj h1; exact ⟨d.2, h2, by rw [e]; exact hd⟩
    · rw [hr] at h1; exact absurd h1 (by simp)
  have stepC : ∀ i < L, ∀ k, c.getVert i = Sum.inr k → ∃ r, c.getVert (i + 1) = Sum.inl r ∧ (r, k) ∈ T := by
    intro i hi k hk
    obtain ⟨d, hd, (⟨h1, _⟩ | ⟨h1, h2⟩)⟩ := hadj _ _ (c.adj_getVert_succ hi)
    · rw [hk] at h1; exact absurd h1 (by simp)
    · rw [hk] at h1; have e := Sum.inr.inj h1; exact ⟨d.1, h2, by rw [e]; exact hd⟩
  have backR : ∀ i < L, ∀ r, c.getVert (i + 1) = Sum.inl r → ∃ k, c.getVert i = Sum.inr k ∧ (r, k) ∈ T := by
    intro i hi r hr
    obtain ⟨d, hd, (⟨_, h2⟩ | ⟨h1, h2⟩)⟩ := hadj _ _ (c.adj_getVert_succ hi)
    · rw [hr] at h2; exact absurd h2 (by simp)
    · rw [hr] at h2; have e := Sum.inl.inj h2; exact ⟨d.2, h1, by rw [e]; exact hd⟩
  have backC : ∀ i < L, ∀ k, c.getVert (i + 1) = Sum.inr k → ∃ r, c.getVert i = Sum.inl r ∧ (r, k) ∈ T := by
    intro i hi k hk
    obtain ⟨d, hd, (⟨h1, h2⟩ | ⟨_, h2⟩)⟩ := hadj _ _ (c.adj_getVert_succ hi)
    · rw [hk] at h2; have e := Sum.inr.inj h2; exact ⟨d.1, h1, by rw [e]; exact hd⟩
    · rw [hk] at h2; exact absurd h2 (by simp)
  have hwLw : c.getVert L = c.getVert 0 := hwL.trans hw0.symm
  refine ⟨T.filter (fun d => ∃ i < L, c.getVert i = Sum.inl d.1 ∧ c.getVert (i + 1) = Sum.inr d.2),
    T.filter (fun d => ∃ i < L, c.getVert i = Sum.inr d.2 ∧ c.getVert (i + 1) = Sum.inl d.1),
    filter_subset _ _, filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_filter] at hx hy
    obtain ⟨_, i, hi, hx1, hx2⟩ := hx
    obtain ⟨_, j, hj, hy1, hy2⟩ := hy
    rcases hxy with h | h
    · have hij : i = j := hinj0 i j hi hj (by rw [hx1, hy1, h])
      subst hij
      exact Prod.ext h (Sum.inr.inj (hx2.symm.trans hy2))
    · have hij : i + 1 = j + 1 := hinj _ _ (by omega) hi (by omega) hj (by rw [hx2, hy2, h])
      have hij' : i = j := by omega
      subst hij'
      exact Prod.ext (Sum.inl.inj (hx1.symm.trans hy1)) h
  · intro x hx y hy hxy
    simp only [mem_filter] at hx hy
    obtain ⟨_, i, hi, hx1, hx2⟩ := hx
    obtain ⟨_, j, hj, hy1, hy2⟩ := hy
    rcases hxy with h | h
    · have hij : i + 1 = j + 1 := hinj _ _ (by omega) hi (by omega) hj (by rw [hx2, hy2, h])
      have hij' : i = j := by omega
      subst hij'
      exact Prod.ext h (Sum.inr.inj (hx1.symm.trans hy1))
    · have hij : i = j := hinj0 i j hi hj (by rw [hx1, hy1, h])
      subst hij
      exact Prod.ext (Sum.inl.inj (hx2.symm.trans hy2)) h
  · intro hDE
    -- D is nonempty
    obtain ⟨d, hd⟩ : ∃ d, d ∈ T.filter (fun d => ∃ i < L, c.getVert i = Sum.inl d.1 ∧
        c.getVert (i + 1) = Sum.inr d.2) := by
      rcases h0 : c.getVert 0 with r | k
      · obtain ⟨k, hk, hT'⟩ := stepR 0 (by omega) r h0
        exact ⟨(r, k), mem_filter.mpr ⟨hT', 0, by omega, h0, hk⟩⟩
      · obtain ⟨r, hr, _⟩ := stepC 0 (by omega) k h0
        obtain ⟨k', hk', hT'⟩ := stepR 1 (by omega) r hr
        exact ⟨(r, k'), mem_filter.mpr ⟨hT', 1, by omega, hr, hk'⟩⟩
    have hd' := hd
    rw [hDE] at hd'
    simp only [mem_filter] at hd hd'
    obtain ⟨_, i, hi, h1, h2⟩ := hd
    obtain ⟨_, j, hj, h3, h4⟩ := hd'
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have e1 : c.getVert (i + 1) = c.getVert L := by rw [h2, hwLw, h3]
      have := hinj _ _ (by omega) (by omega) (by omega) le_rfl e1
      have e2 : c.getVert i = c.getVert 1 := by rw [h1, h4]
      have := hinj _ _ (by omega) (by omega) le_rfl (by omega) e2
      omega
    · have e1 : c.getVert (i + 1) = c.getVert j := by rw [h2, h3]
      have hij := hinj _ _ (by omega) (by omega) hj0 hj.le e1
      have e2 : c.getVert i = c.getVert (j + 1) := by rw [h1, h4]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [← hwLw] at e2
        have := hinj _ _ (by omega) le_rfl (by omega) (by omega) e2
        omega
      · have := hinj _ _ hi0 hi.le (by omega) (by omega) e2
        omega
  · intro r
    simp only [mem_filter]
    constructor
    · rintro ⟨d, ⟨_, i, hi, h1, _⟩, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have : c.getVert (L - 1 + 1) = Sum.inl d.1 := by rw [show L - 1 + 1 = L by omega, hwLw, h1]
        obtain ⟨k, hk, hT'⟩ := backR (L - 1) (by omega) d.1 this
        exact ⟨(d.1, k), ⟨hT', L - 1, by omega, hk, this⟩, rfl⟩
      · have : c.getVert (i - 1 + 1) = Sum.inl d.1 := by rw [show i - 1 + 1 = i by omega, h1]
        obtain ⟨k, hk, hT'⟩ := backR (i - 1) (by omega) d.1 this
        exact ⟨(d.1, k), ⟨hT', i - 1, by omega, hk, this⟩, rfl⟩
    · rintro ⟨d, ⟨_, j, hj, _, h2⟩, rfl⟩
      rcases Nat.lt_or_ge (j + 1) L with hj1 | hj1
      · obtain ⟨k, hk, hT'⟩ := stepR (j + 1) hj1 d.1 h2
        exact ⟨(d.1, k), ⟨hT', j + 1, hj1, h2, hk⟩, rfl⟩
      · have hjL : j + 1 = L := by omega
        have h0 : c.getVert 0 = Sum.inl d.1 := by rw [← hwLw, ← hjL, h2]
        obtain ⟨k, hk, hT'⟩ := stepR 0 (by omega) d.1 h0
        exact ⟨(d.1, k), ⟨hT', 0, by omega, h0, hk⟩, rfl⟩
  · intro k
    simp only [mem_filter]
    constructor
    · rintro ⟨d, ⟨_, i, hi, _, h2⟩, rfl⟩
      rcases Nat.lt_or_ge (i + 1) L with hi1 | hi1
      · obtain ⟨r, hr, hT'⟩ := stepC (i + 1) hi1 d.2 h2
        exact ⟨(r, d.2), ⟨hT', i + 1, hi1, h2, hr⟩, rfl⟩
      · have hiL : i + 1 = L := by omega
        have h0 : c.getVert 0 = Sum.inr d.2 := by rw [← hwLw, ← hiL, h2]
        obtain ⟨r, hr, hT'⟩ := stepC 0 (by omega) d.2 h0
        exact ⟨(r, d.2), ⟨hT', 0, by omega, h0, hr⟩, rfl⟩
    · rintro ⟨d, ⟨_, j, hj, h1, _⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : c.getVert (L - 1 + 1) = Sum.inr d.2 := by rw [show L - 1 + 1 = L by omega, hwLw, h1]
        obtain ⟨r, hr, hT'⟩ := backC (L - 1) (by omega) d.2 this
        exact ⟨(r, d.2), ⟨hT', L - 1, by omega, hr, this⟩, rfl⟩
      · have : c.getVert (j - 1 + 1) = Sum.inr d.2 := by rw [show j - 1 + 1 = j by omega, h1]
        obtain ⟨r, hr, hT'⟩ := backC (j - 1) (by omega) d.2 this
        exact ⟨(r, d.2), ⟨hT', j - 1, by omega, hr, this⟩, rfl⟩


def Works {n : ℕ} (Q : Finset (Cell n)) (e r : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ D E : Finset (Cell n), Rook D → Rook E → ∀ L : Finset (Cell n), L ⊆ Q → L.card ≤ r →
    ∀ y : Cell n → ℕ,
      ((Q \ L).filter (fun z => cof D z ≠ y z)).card ≤ e →
      ((Q \ L).filter (fun z => cof E z ≠ y z)).card ≤ e → D = E

def W {n : ℕ} (Q : Finset (Cell n)) (e r : ℕ) : Prop :=
  ∀ D E : Finset (Cell n), Rook D → Rook E → ∀ L : Finset (Cell n), L ⊆ Q → L.card ≤ r →
    ∀ y : Cell n → ℕ,
      ((Q \ L).filter (fun z => cof D z ≠ y z)).card ≤ e →
      ((Q \ L).filter (fun z => cof E z ≠ y z)).card ≤ e → D = E

theorem works_iff {n : ℕ} (Q : Finset (Cell n)) (e r : ℕ) : Works Q e r ↔ W Q e r := by
  unfold Works W
  constructor
  · intro h D E hD hE L hL hr y h1 h2
    exact h D E hD hE L hL hr y (by convert h1) (by convert h2)
  · intro h D E hD hE L hL hr y h1 h2
    exact h D E hD hE L hL hr y (by convert h1) (by convert h2)

theorem w_of {n : ℕ} (hn : 4 ≤ n) (Q : Finset (Cell n)) (e r : ℕ)
    (h : ∀ D E : Finset (Cell n), Rook D → Rook E → D ≠ E →
      2 * e + r + 1 ≤ (Q.filter (fun z => jc D z ≠ jc E z)).card) : W Q e r := by
  intro D E hD hE L hL hr y h1 h2
  by_contra hne
  have hX := h D E hD hE hne
  have hsub : Q.filter (fun z => jc D z ≠ jc E z) ⊆ L ∪ ((Q \ L).filter (fun z => cof D z ≠ y z) ∪
      (Q \ L).filter (fun z => cof E z ≠ y z)) := by
    intro z hz
    rw [mem_filter] at hz
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_sdiff]
    by_cases hzL : z ∈ L
    · exact Or.inl hzL
    · right
      have hc : cof D z ≠ cof E z := fun h => hz.2 ((cof_iff hn D E hD hE z).mp h)
      by_cases hy : cof D z = y z
      · right; exact ⟨⟨hz.1, hzL⟩, fun h => hc (hy.trans h.symm)⟩
      · left; exact ⟨⟨hz.1, hzL⟩, hy⟩
  have := card_le_card hsub
  have := card_union_le L ((Q \ L).filter (fun z => cof D z ≠ y z) ∪
    (Q \ L).filter (fun z => cof E z ≠ y z))
  have := card_union_le ((Q \ L).filter (fun z => cof D z ≠ y z))
    ((Q \ L).filter (fun z => cof E z ≠ y z))
  omega

theorem not_w {n : ℕ} (hn : 4 ≤ n) (Q : Finset (Cell n)) (e r : ℕ) (D E : Finset (Cell n))
    (hD : Rook D) (hE : Rook E) (hne : D ≠ E)
    (hX : (Q.filter (fun z => jc D z ≠ jc E z)).card ≤ 2 * e + r) : ¬ W Q e r := by
  intro hW
  set X := Q.filter (fun z => jc D z ≠ jc E z) with hXdef
  obtain ⟨L, hLX, hLc⟩ := exists_subset_card_eq (show min r X.card ≤ X.card from min_le_right _ _)
  obtain ⟨A, hAX, hAc⟩ :=
    exists_subset_card_eq (show min e (X \ L).card ≤ (X \ L).card from min_le_right _ _)
  apply hne
  apply hW D E hD hE L (hLX.trans (filter_subset _ _)) (by rw [hLc]; exact min_le_left _ _)
    (fun z => if z ∈ A then cof E z else cof D z)
  · calc _ ≤ A.card := card_le_card (by
            intro z hz
            rw [mem_filter] at hz
            by_contra hzA
            apply hz.2
            simp [hzA])
      _ ≤ e := by rw [hAc]; exact min_le_left _ _
  · have hcard : ((X \ L) \ A).card ≤ e := by
      rw [card_sdiff_of_subset hAX, hAc, card_sdiff_of_subset hLX, hLc]
      omega
    calc _ ≤ ((X \ L) \ A).card := card_le_card (by
            intro z hz
            rw [mem_filter, mem_sdiff] at hz
            obtain ⟨⟨hzQ, hzL⟩, hzy⟩ := hz
            by_cases hzA : z ∈ A
            · simp [hzA] at hzy
            · simp only [hzA] at hzy
              rw [mem_sdiff, mem_sdiff]
              refine ⟨⟨?_, hzL⟩, hzA⟩
              rw [hXdef, mem_filter]
              exact ⟨hzQ, fun h => hzy (by simpa using ((cof_iff hn D E hD hE z).mpr h).symm)⟩)
      _ ≤ e := hcard

theorem filt_le {n : ℕ} (Q S S' : Finset (Cell n)) (h : ∀ z ∈ S, z ∈ Q → z ∈ S') :
    (S.filter (· ∈ Q)).card ≤ S'.card :=
  card_le_card (fun z hz => by rw [mem_filter] at hz; exact h z hz.1 hz.2)

theorem sw_not_w {n : ℕ} (hn : 4 ≤ n) (Q : Finset (Cell n)) (e r : ℕ) {a c b d : Fin n}
    (hac : a ≠ c) (hbd : b ≠ d)
    (h : (({(a, b), (c, d), (a, d), (c, b)} : Finset (Cell n)).filter (· ∈ Q)).card ≤ 2 * e + r) :
    ¬ W Q e r := by
  obtain ⟨r1, r2, hne, hz⟩ := switch hac hbd
  apply not_w hn Q e r _ _ r1 r2 hne
  refine le_trans (card_le_card ?_) h
  intro z hz'
  rw [mem_filter] at hz' ⊢
  refine ⟨?_, hz'.1⟩
  rcases hz z hz'.2 with h | h | h | h <;> rw [h] <;> simp

theorem card4 {n : ℕ} (p q r s : Cell n) : ({p, q, r, s} : Finset (Cell n)).card ≤ 4 := by
  have h1 := card_insert_le p {q, r, s}
  have h2 := card_insert_le q {r, s}
  have h3 := card_insert_le r {s}
  simp only [card_singleton] at h3
  omega

theorem key_sq {n : ℕ} (hn : 1 ≤ n) : (n - 1) * (n - 1) + 2 * n = n * n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem card_cells {n : ℕ} : (univ : Finset (Cell n)).card = n * n := by
  rw [card_univ, Fintype.card_prod, Fintype.card_fin]

def blk {n : ℕ} (a b : Fin n) : Finset (Cell n) := univ.filter (fun z : Cell n => z.1 ≠ a ∧ z.2 ≠ b)

theorem card_blk {n : ℕ} (a b : Fin n) : (blk a b).card = (n - 1) * (n - 1) := by
  have : blk a b = (univ.erase a) ×ˢ (univ.erase b) := by
    ext z; simp [blk]
  rw [this, card_product, card_erase_univ, card_erase_univ]

def blk1 {n : ℕ} (a b : Fin n) : Finset (Cell n) :=
  univ.filter (fun z : Cell n => (z.1 ≠ a ∧ z.2 ≠ b) ∨ z = (a, b))

theorem card_blk1 {n : ℕ} (a b : Fin n) : (blk1 a b).card = (n - 1) * (n - 1) + 1 := by
  have : blk1 a b = insert (a, b) (blk a b) := by
    ext z; simp [blk1, blk]; tauto
  rw [this, card_insert_of_notMem (by simp [blk]), card_blk]

theorem two_out {n : ℕ} (hn : 4 ≤ n) (Q : Finset (Cell n)) (c1 c2 : Cell n) (h12 : c1 ≠ c2)
    (h1 : c1 ∉ Q) (h2 : c2 ∉ Q) : ∀ e r, 2 ≤ 2 * e + r → ¬ W Q e r := by
  have main : ∀ e r, 2 ≤ 2 * e + r → ¬ W Q e r := by
    intro e r her
    by_cases hr : c1.1 = c2.1
    · have hd : c1.2 ≠ c2.2 := fun h => h12 (Prod.ext hr h)
      obtain ⟨c', hc', _⟩ := avoid2 (by omega) c1.1 c1.1
      apply sw_not_w hn Q e r (Ne.symm hc') hd
      refine le_trans (filt_le Q _ {(c', c2.2), (c', c1.2)} ?_) (le_trans (card_insert_le _ _) (by simp; omega))
      intro z hz hzQ
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd hzQ h1
      · exact Or.inl rfl
      · exact absurd hzQ (by rw [show (c1.1, c2.2) = c2 from Prod.ext hr rfl]; exact h2)
      · exact Or.inr rfl
    · by_cases hc : c1.2 = c2.2
      · obtain ⟨d, hd, _⟩ := avoid2 (by omega) c1.2 c1.2
        apply sw_not_w hn Q e r hr (Ne.symm hd)
        refine le_trans (filt_le Q _ {(c2.1, d), (c1.1, d)} ?_)
          (le_trans (card_insert_le _ _) (by simp; omega))
        intro z hz hzQ
        simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact absurd hzQ h1
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hzQ (by rw [show (c2.1, c1.2) = c2 from Prod.ext rfl hc]; exact h2)
      · apply sw_not_w hn Q e r hr hc
        refine le_trans (filt_le Q _ {(c1.1, c2.2), (c2.1, c1.2)} ?_)
          (le_trans (card_insert_le _ _) (by simp; omega))
        intro z hz hzQ
        simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact absurd hzQ h1
        · exact absurd hzQ h2
        · exact Or.inl rfl
        · exact Or.inr rfl
  exact main


theorem part1 {n : ℕ} (hn : 4 ≤ n) (e r s : ℕ) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ Q : Finset (Cell n), Q.card ≤ s ∧ Works Q e r) ↔
      2 * e + r ≤ 3 ∧ (if 2 * e + r = 0 then (n - 1) ^ 2 else if 2 * e + r = 1 then (n - 1) ^ 2 + 1
        else if 2 * e + r = 2 then n ^ 2 - 1 else n ^ 2) ≤ s := by
  have hsq := key_sq (show 1 ≤ n by omega)
  have hsq1 : (n - 1) ^ 2 = (n - 1) * (n - 1) := sq _
  have hsq2 : n ^ 2 = n * n := sq _
  rw [hsq1, hsq2]
  generalize hA : (n - 1) * (n - 1) = A at hsq ⊢
  generalize hB : n * n = B at hsq ⊢
  have hcells : (univ : Finset (Cell n)).card = B := by rw [card_cells, hB]
  have hTc : ∀ Q : Finset (Cell n), (univ \ Q).card = B - Q.card := by
    intro Q; rw [card_sdiff_of_subset (subset_univ _), hcells]
  have hQle : ∀ Q : Finset (Cell n), Q.card ≤ B := fun Q => hcells ▸ card_le_univ Q
  let x0 : Fin n := ⟨0, by omega⟩
  let x1 : Fin n := ⟨1, by omega⟩
  have h01 : x0 ≠ x1 := by simp [x0, x1, Fin.ext_iff]
  constructor
  · rintro ⟨Q, hQs, hW⟩
    rw [works_iff] at hW
    have hh3 : 2 * e + r ≤ 3 := by
      by_contra hgt
      exact sw_not_w hn Q e r h01 h01
        ((card_filter_le _ _).trans ((card4 _ _ _ _).trans (by omega))) hW
    refine ⟨hh3, ?_⟩
    split_ifs with c0 c1 c2
    · by_contra hlt
      have hT : 2 * n ≤ (univ \ Q).card := by rw [hTc]; omega
      obtain ⟨D, E, hDT, hET, hD, hE, hne, hr, hc⟩ := cycle_pair (by omega) _ hT
      apply not_w hn Q e r D E hD hE hne _ hW
      have : Q.filter (fun z => jc D z ≠ jc E z) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z hz hne'
        apply hne'
        apply same_rc hD hE hr hc z
        · intro hzD; exact (mem_sdiff.mp (hDT hzD)).2 hz
        · intro hzE; exact (mem_sdiff.mp (hET hzE)).2 hz
      rw [this, card_empty]; omega
    · by_contra hlt
      have hT : 2 * n - 1 ≤ (univ \ Q).card := by rw [hTc]; omega
      have hnl : ¬ Lfree (univ \ Q) := fun hL => by have := (star (by omega) _ hL).1; omega
      unfold Lfree at hnl
      push_neg at hnl
      obtain ⟨a, b, c, d, hac, hbd, h1, h2, h3⟩ := hnl
      apply sw_not_w hn Q e r hac hbd _ hW
      refine le_trans (filt_le Q _ {(c, d)} ?_) (by simp; omega)
      intro z hz hzQ
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd hzQ (mem_sdiff.mp h1).2
      · rfl
      · exact absurd hzQ (mem_sdiff.mp h2).2
      · exact absurd hzQ (mem_sdiff.mp h3.1).2
    · by_contra hlt
      have hT : 1 < (univ \ Q).card := by rw [hTc]; omega
      obtain ⟨c1', hc1, c2', hc2, h12⟩ := one_lt_card.mp hT
      exact two_out hn Q c1' c2' h12 (mem_sdiff.mp hc1).2 (mem_sdiff.mp hc2).2 e r (by omega) hW
    · by_contra hlt
      have hT : 0 < (univ \ Q).card := by rw [hTc]; omega
      obtain ⟨c, hc⟩ := card_pos.mp hT
      have hcQ := (mem_sdiff.mp hc).2
      obtain ⟨c', hc', _⟩ := avoid2 (by omega) c.1 c.1
      obtain ⟨d, hd, _⟩ := avoid2 (by omega) c.2 c.2
      apply sw_not_w hn Q e r (Ne.symm hc') (Ne.symm hd) _ hW
      refine le_trans (filt_le Q _ {(c', d), (c.1, d), (c', c.2)} ?_) ((card_insert_le _ _).trans
        (by have := card_insert_le (c.1, d) {(c', c.2)}; simp at this ⊢; omega))
      intro z hz hzQ
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd hzQ hcQ
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro ⟨hh3, hp⟩
    split_ifs at hp with c0 c1 c2
    · refine ⟨blk x0 x0, by rw [card_blk, hA]; exact hp, ?_⟩
      rw [works_iff]
      apply w_of hn
      intro D E hD hE hne
      obtain ⟨z, hz1, hz2, hz⟩ := block_ne hn hD hE hne x0 x0
      have : z ∈ (blk x0 x0).filter (fun z => jc D z ≠ jc E z) := by
        simp [blk, hz1, hz2, hz]
      have := card_pos.mpr ⟨z, this⟩
      omega
    · refine ⟨blk1 x0 x0, by rw [card_blk1, hA]; exact hp, ?_⟩
      rw [works_iff]
      apply w_of hn
      intro D E hD hE hne
      have h2 := block_two hn hD hE hne x0 x0
      have : (blk1 x0 x0).filter (fun z => jc D z ≠ jc E z) = univ.filter (fun z : Cell n =>
          ((z.1 ≠ x0 ∧ z.2 ≠ x0) ∨ z = (x0, x0)) ∧ jc D z ≠ jc E z) := by
        unfold blk1; rw [filter_filter]
      rw [this]; omega
    · refine ⟨univ.erase (x0, x0), by rw [card_erase_of_mem (mem_univ _), hcells]; exact hp, ?_⟩
      rw [works_iff]
      apply w_of hn
      intro D E hD hE hne
      have h4 := four_le hn hD hE hne
      have hsub : Dset D E ⊆ insert (x0, x0) ((univ.erase (x0, x0)).filter
          (fun z => jc D z ≠ jc E z)) := by
        intro z hz
        unfold Dset at hz
        rw [mem_filter] at hz
        rw [mem_insert, mem_filter, mem_erase]
        by_cases h : z = (x0, x0)
        · exact Or.inl h
        · exact Or.inr ⟨⟨h, mem_univ _⟩, hz.2⟩
      have := (card_le_card hsub).trans (card_insert_le _ _)
      omega
    · refine ⟨univ, by rw [hcells]; exact hp, ?_⟩
      rw [works_iff]
      apply w_of hn
      intro D E hD hE hne
      have h4 := four_le hn hD hE hne
      unfold Dset at h4
      omega

theorem part2 {n : ℕ} (hn : 4 ≤ n) (Q : Finset (Cell n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (Q.card = (n - 1) ^ 2 + 1 ∧ Works Q 0 1) ↔ ∃ a b : Fin n, Finset.univ \ Q =
      Finset.univ.filter (fun z : Cell n => (z.1 = a ∧ z.2 ≠ b) ∨ (z.1 ≠ a ∧ z.2 = b)) := by
  have hsq := key_sq (show 1 ≤ n by omega)
  constructor
  · rintro ⟨hc, hW⟩
    rw [works_iff] at hW
    have hL : Lfree (univ \ Q) := by
      intro a b c d hac hbd h1 h2 h3
      apply sw_not_w hn Q 0 1 hac hbd ?_ hW
      refine le_trans (filt_le Q _ {(c, d)} ?_) (by simp)
      intro z hz hzQ
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd hzQ (mem_sdiff.mp h1).2
      · rfl
      · exact absurd hzQ (mem_sdiff.mp h2).2
      · exact absurd hzQ (mem_sdiff.mp h3).2
    have hTc : (univ \ Q).card = 2 * n - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_cells, hc, sq]
      omega
    obtain ⟨a, b, hab⟩ := (star (by omega) _ hL).2 hTc
    refine ⟨a, b, ?_⟩
    ext z
    have := congrArg (z ∈ ·) hab
    simp only [mem_sdiff, mem_univ, true_and, crossS, mem_filter, eq_iff_iff] at this ⊢
    exact this
  · rintro ⟨a, b, hab⟩
    have hQ : Q = blk1 a b := by
      ext z
      have := congrArg (z ∈ ·) hab
      simp only [mem_sdiff, mem_univ, true_and, mem_filter, eq_iff_iff] at this
      simp only [blk1, mem_filter, mem_univ, true_and, Prod.ext_iff]
      tauto
    subst hQ
    refine ⟨by rw [card_blk1, sq], ?_⟩
    rw [works_iff]
    apply w_of hn
    intro D E hD hE hne
    have h2 := block_two hn hD hE hne a b
    have : (blk1 a b).filter (fun z => jc D z ≠ jc E z) = univ.filter (fun z : Cell n =>
        ((z.1 ≠ a ∧ z.2 ≠ b) ∨ z = (a, b)) ∧ jc D z ≠ jc E z) := by
      unfold blk1; rw [filter_filter]
    rw [this]; omega

end PEqualNP.Outside.L_lib_2656_aux

theorem PEqualNP.Outside.L_lib_2656 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let I := Fin n
  let Cell := I × I
  let Board := Finset Cell
  let rook := fun (D : Board) => ∀ a ∈ D, ∀ b ∈ D,
    a.1 = b.1 ∨ a.2 = b.2 → a = b
  let cofactor := fun (D : Board) (z : Cell) => (Finset.univ.filter
    (fun π : Equiv.Perm I => π z.1 = z.2 ∧
      ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
  let works := fun (Q : Board) (e r : Nat) =>
    ∀ D E : Board, rook D → rook E → ∀ L : Board, L ⊆ Q → L.card ≤ r →
      ∀ y : Cell → Nat,
        ((Q \ L).filter (fun z => cofactor D z ≠ y z)).card ≤ e →
        ((Q \ L).filter (fun z => cofactor E z ≠ y z)).card ≤ e → D = E
  let price := fun h : Nat => if h = 0 then (n - 1)^2 else
    if h = 1 then (n - 1)^2 + 1 else if h = 2 then n^2 - 1 else n^2
  let cross := fun (a : I) (b : I) => Finset.univ.filter
    (fun z : Cell => (z.1 = a ∧ z.2 ≠ b) ∨ (z.1 ≠ a ∧ z.2 = b))
  (∀ e r s : Nat, (∃ Q : Board, Q.card ≤ s ∧ works Q e r) ↔
    2*e+r ≤ 3 ∧ price (2*e+r) ≤ s) ∧
  (∀ Q : Board, (Q.card = (n-1)^2+1 ∧ works Q 0 1) ↔
    ∃ a b : I, Finset.univ \ Q = cross a b)) := by
  intro n hn
  intro I Cell Board rook cofactor works price cross
  exact ⟨fun e r s => PEqualNP.Outside.L_lib_2656_aux.part1 hn e r s,
    fun Q => PEqualNP.Outside.L_lib_2656_aux.part2 hn Q⟩
