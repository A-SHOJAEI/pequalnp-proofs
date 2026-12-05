import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125441__k14_aux

theorem engine_credit_V_meta_125395_k15_Apache2 : True := trivial

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2

section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk

abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 15088035712

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (15088035712 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)



def unpackSwF : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)

abbrev unpackSw (h : ℕ) : List (ℕ × ℕ) := unpackSwF 96 h

def chkTr (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')

theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : chkTr xs M M' A A' = true) (hs : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h hs

theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : RootFree M A K req) : RootFree M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor

theorem maskList_sublist : ∀ (L : List ℕ) (am : ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x

lemma inpAll_cell_nodup : (INP_ALL.map (· &&& CELL_FULL)).Nodup := by decide +kernel

def chkKill (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms CELL_FULL) Ms && !Nat.beq (Nat.land TARGET_FULL Ms) 0 &&
  !Nat.beq (Nat.land TARGET_FULL Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)

theorem killP {Ms Ks K m : ℕ} (h : chkKill Ms Ks K (inpA m) = true) (hL : SubRefuteFrom Ms (inpA m) Ks) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& CELL_FULL = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : TARGET_FULL &&& Ms ≠ 0 := fun he => by simp [land_eq, he] at ht0b
  have ht1 : TARGET_FULL &&& Ms ≠ Ms := fun he => by simp [land_eq, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& CELL_FULL) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm CELL_FULL Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := livePor_to_trace hpor
  have hinv : ∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := liveTrace_proj_submat (M := CELL_FULL) (M' := Ms)
    (target := TARGET_FULL &&& CELL_FULL) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& CELL_FULL)).Sublist (INP_ALL.map (· &&& CELL_FULL)) :=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& CELL_FULL)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2

theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'

def m60F : ℕ := 2 ^ (mkPairs CELL_FULL TARGET_FULL (List.range NM)).length - 1

theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (checkNodeS CELL_FULL TARGET_FULL (Nat.xor CELL_FULL TARGET_FULL) m60F 0 0 K [] &&
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& CELL_FULL)))) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) : SubRefuteFrom CELL_FULL INP_ALL K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : okRoot m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& CELL_FULL) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := mem_mkInpwA (hlsub.subset hw)
    have htt : w.tt = y &&& CELL_FULL := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩

theorem N {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (((mkInpwA M target lanes A).sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : RootFree M A K req:=prove_rootFreeS hchk hL hRoots
theorem O {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : SubRefuteFrom M A K:=prove_submatAS hchk hL hRoots
abbrev X (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=SubRefuteFrom M A k
abbrev T (M:ℕ) (A:List ℕ) (K:ℕ) (q:List ℕ):Prop:=RootFree M A K q
theorem U (xs:List (ℕ×ℕ)) {M M2 k:ℕ} {A A2:List ℕ} (h:chkTr xs M M2 A A2=true) (hs:SubRefuteFrom M2 A2 k):SubRefuteFrom M A k:=transportP xs h hs
theorem Y (am:ℕ) {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefuteFrom M (inpA am) k:=subRefuteFrom_of_full am h
theorem Z {M k:ℕ} {A A2:List ℕ} (h:A.all (fun a=>A2.contains a)=true) (hs:SubRefuteFrom M A2 k):SubRefuteFrom M A k:=weakA h hs
theorem B (w:ℕ) {M K:ℕ} {A A2 q:List ℕ} (hA:A.all (fun a=>a==w||A2.contains a)=true) (h1:RootFree M A2 K q) (h2:RootFree M A K (w::q)):RootFree M A K q:=rootFree_split w hA h1 h2
theorem E {α:Type} {P:α→Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x):∀ x ∈ a::l, P x:=bc ha hl
theorem J {α:Type} {P:α→Prop}:∀ x ∈ ([]:List α), P x:=ball_nil
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=andL (andL (andL h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=andR (andL (andL h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=andR (andL h)
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=andR h
abbrev Rt (M t:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ) (m g b K:ℕ):List St:=((mkInpwA M t L A).sublists.filter (okRoot m g b K)).map (fun l=>⟨0,Nat.sub b (sumC l),l⟩)
abbrev Rq (M t:ℕ) (L:List (ℕ×ℕ)) (A q:List ℕ) (m g b K:ℕ):List St:=((mkInpwA M t L A).sublists.filter (fun l=>reqIn M q l && okRoot m g b K l)).map (fun l=>⟨0,Nat.sub b (sumC l),l⟩)
abbrev Fn (M t n m g K:ℕ) (s:St):Bool:=!noptF M t n m g K s.ls s.pz s.ws
theorem pS {M K : ℕ} {A : List ℕ} (target ngoal m60 guard binit : ℕ) (lanes : List (ℕ × ℕ))
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := prove_submatAS hchk hL hRoots
theorem pR {M K : ℕ} {A req : List ℕ} (target ngoal m60 guard binit : ℕ) (lanes : List (ℕ × ℕ))
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := prove_rootFreeS hchk hL hRoots
theorem oF (am : ℕ) {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_of_full am h
theorem mN {M k : ℕ} {A A2 : List ℕ} (h : A.all (fun a => A2.contains a) = true)
    (h2 : SubRefuteFrom M A2 k) : SubRefuteFrom M A k := subRefuteFrom_mono h h2
lemma s0 : SubRefuteFrom 1597440 (inpA 4091) 3 :=
  pS 1056768 540672 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s1 : SubRefuteFrom 1597440 (inpA 4087) 3 :=
  pS 1056768 540672 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s2 : SubRefuteFrom 1597440 (inpA 3967) 3 :=
  pS 1056768 540672 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s3 : SubRefuteFrom 1597440 (inpA 3839) 3 :=
  pS 1056768 540672 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s4 : SubRefuteFrom 1597440 (inpA 3963) 3 :=
  pS 1056768 540672 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s5 : SubRefuteFrom 1597440 (inpA 3831) 3 :=
  pS 1056768 540672 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s6 : SubRefuteFrom 83886400 (inpA 3837) 3 :=
  pS 16777472 67108928 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s7 : SubRefuteFrom 85196800 (inpA 4079) 3 :=
  pS 17825792 67371008 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s8 : SubRefuteFrom 102236160 (inpA 4087) 3 :=
  pS 34603008 67633152 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s9 : SubRefuteFrom 102236160 (inpA 4079) 3 :=
  pS 34603008 67633152 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s10 : SubRefuteFrom 102236160 (inpA 3967) 3 :=
  pS 34603008 67633152 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s11 : SubRefuteFrom 102236160 (inpA 3839) 3 :=
  pS 34603008 67633152 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s12 : SubRefuteFrom 102236160 (inpA 3951) 3 :=
  pS 34603008 67633152 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s13 : SubRefuteFrom 150995520 (inpA 4093) 3 :=
  pS 16777728 134217792 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s14 : SubRefuteFrom 285213760 (inpA 4093) 3 :=
  pS 16778240 268435520 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s15 : SubRefuteFrom 285282304 (inpA 4091) 3 :=
  pS 16842752 268439552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s16 : SubRefuteFrom 285282304 (inpA 4079) 3 :=
  pS 16842752 268439552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s17 : SubRefuteFrom 285282304 (inpA 4027) 3 :=
  pS 16842752 268439552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s18 : SubRefuteFrom 289669120 (inpA 4079) 3 :=
  pS 20971520 268697600 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s19 : SubRefuteFrom 289669120 (inpA 4031) 3 :=
  pS 20971520 268697600 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s20 : SubRefuteFrom 289669120 (inpA 3071) 3 :=
  pS 20971520 268697600 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s21 : SubRefuteFrom 289669120 (inpA 4023) 3 :=
  pS 20971520 268697600 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s22 : SubRefuteFrom 306708480 (inpA 4087) 3 :=
  pS 37748736 268959744 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s23 : SubRefuteFrom 306708480 (inpA 4079) 3 :=
  pS 37748736 268959744 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s24 : SubRefuteFrom 306708480 (inpA 3967) 3 :=
  pS 37748736 268959744 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s25 : SubRefuteFrom 306708480 (inpA 3959) 3 :=
  pS 37748736 268959744 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s26 : SubRefuteFrom 306708480 (inpA 3951) 3 :=
  pS 37748736 268959744 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s27 : SubRefuteFrom 5452595200 (inpA 4079) 3 :=
  pS 4311744512 1140850688 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s28 : SubRefuteFrom 5452595200 (inpA 3839) 3 :=
  pS 4311744512 1140850688 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s29 : SubRefuteFrom 9814671360 (inpA 4079) 3 :=
  pS 8606711808 1207959552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s30 : SubRefuteFrom 9814671360 (inpA 4031) 3 :=
  pS 8606711808 1207959552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s31 : SubRefuteFrom 9814671360 (inpA 3583) 3 :=
  pS 8606711808 1207959552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s32 : SubRefuteFrom 9814671360 (inpA 3999) 3 :=
  pS 8606711808 1207959552 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s33 : SubRefuteFrom 19332071424 (inpA 4087) 3 :=
  pS 2151677952 17180393472 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s34 : SubRefuteFrom 19332071424 (inpA 4063) 3 :=
  pS 2151677952 17180393472 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s35 : SubRefuteFrom 19332071424 (inpA 3063) 3 :=
  pS 2151677952 17180393472 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s36 : SubRefuteFrom 19332071424 (inpA 3935) 3 :=
  pS 2151677952 17180393472 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s37 : SubRefuteFrom 21474918400 (inpA 4091) 3 :=
  pS 4295032832 17179885568 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s38 : SubRefuteFrom 21474918400 (inpA 4063) 3 :=
  pS 4295032832 17179885568 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s39 : SubRefuteFrom 21474918400 (inpA 3839) 3 :=
  pS 4295032832 17179885568 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s40 : SubRefuteFrom 21474918400 (inpA 3835) 3 :=
  pS 4295032832 17179885568 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s41 : SubRefuteFrom 21474918400 (inpA 3067) 3 :=
  pS 4295032832 17179885568 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s42 : SubRefuteFrom 21474918400 (inpA 3807) 3 :=
  pS 4295032832 17179885568 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s43 : SubRefuteFrom 25769902080 (inpA 4063) 3 :=
  pS 8590000128 17179901952 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s44 : SubRefuteFrom 25769902080 (inpA 3583) 3 :=
  pS 8590000128 17179901952 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s45 : SubRefuteFrom 25769902080 (inpA 3579) 3 :=
  pS 8590000128 17179901952 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s46 : SubRefuteFrom 25769902080 (inpA 3551) 3 :=
  pS 8590000128 17179901952 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s47 : SubRefuteFrom 25776095232 (inpA 4063) 3 :=
  pS 8594128896 17181966336 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s48 : SubRefuteFrom 25776095232 (inpA 3583) 3 :=
  pS 8594128896 17181966336 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s49 : SubRefuteFrom 25776095232 (inpA 3071) 3 :=
  pS 8594128896 17181966336 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s50 : SubRefuteFrom 25776095232 (inpA 3575) 3 :=
  pS 8594128896 17181966336 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s51 : SubRefuteFrom 25776095232 (inpA 3551) 3 :=
  pS 8594128896 17181966336 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s52 : SubRefuteFrom 25776095232 (inpA 3039) 3 :=
  pS 8594128896 17181966336 0xf 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s53 : SubRefuteFrom 1597824 (inpA 3837) 4 :=
  pS 1057152 540672 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s54 : SubRefuteFrom 5857280 (inpA 4091) 4 :=
  pS 5316608 540672 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s55 : SubRefuteFrom 102236544 (inpA 3837) 4 :=
  pS 34603392 67633152 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s56 : SubRefuteFrom 184550080 (inpA 4093) 4 :=
  pS 50332288 134217792 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s57 : SubRefuteFrom 318768320 (inpA 4093) 4 :=
  pS 50332800 268435520 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s58 : SubRefuteFrom 318844928 (inpA 4091) 4 :=
  pS 50405376 268439552 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s59 : SubRefuteFrom 7633633280 (inpA 4079) 4 :=
  pS 6492782592 1140850688 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s60 : SubRefuteFrom 11995709440 (inpA 4079) 4 :=
  pS 10787749888 1207959552 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s61 : SubRefuteFrom 19332145152 (inpA 3967) 4 :=
  pS 2151751680 17180393472 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s62 : SubRefuteFrom 21480161280 (inpA 3839) 4 :=
  pS 4300275712 17179885568 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s63 : SubRefuteFrom 23622410240 (inpA 4091) 4 :=
  pS 6442524672 17179885568 0xff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s64 : SubRefuteFrom 45771 (inpA 4094) 3 :=
  pS 8832 36939 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s65 : SubRefuteFrom 158118 (inpA 4094) 3 :=
  pS 8576 149542 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s66 : SubRefuteFrom 158118 (inpA 2047) 3 :=
  pS 8576 149542 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s67 : SubRefuteFrom 174762 (inpA 2047) 3 :=
  pS 8832 165930 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s68 : SubRefuteFrom 174762 (inpA 2046) 3 :=
  pS 8832 165930 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s69 : SubRefuteFrom 216372 (inpA 4094) 3 :=
  pS 66816 149556 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s70 : SubRefuteFrom 216372 (inpA 2047) 3 :=
  pS 66816 149556 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s71 : SubRefuteFrom 233016 (inpA 4094) 3 :=
  pS 67072 165944 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s72 : SubRefuteFrom 233016 (inpA 2047) 3 :=
  pS 67072 165944 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s73 : SubRefuteFrom 233016 (inpA 2046) 3 :=
  pS 67072 165944 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s74 : SubRefuteFrom 6555225 (inpA 4094) 3 :=
  pS 4195840 2359385 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s75 : SubRefuteFrom 6922266 (inpA 4094) 3 :=
  pS 4268032 2654234 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s76 : SubRefuteFrom 9963942 (inpA 4094) 3 :=
  pS 1048960 8914982 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s77 : SubRefuteFrom 9963942 (inpA 2047) 3 :=
  pS 1048960 8914982 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s78 : SubRefuteFrom 11184768 (inpA 2047) 3 :=
  pS 8832 11175936 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s79 : SubRefuteFrom 11537196 (inpA 2047) 3 :=
  pS 1049344 10487852 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s80 : SubRefuteFrom 13110450 (inpA 4094) 3 :=
  pS 4195456 8914994 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s81 : SubRefuteFrom 13110450 (inpA 2047) 3 :=
  pS 4195456 8914994 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s82 : SubRefuteFrom 13312050 (inpA 4094) 3 :=
  pS 4268032 9044018 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s83 : SubRefuteFrom 13312050 (inpA 2047) 3 :=
  pS 4268032 9044018 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s84 : SubRefuteFrom 13844532 (inpA 4094) 3 :=
  pS 5308416 8536116 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s85 : SubRefuteFrom 13844532 (inpA 2047) 3 :=
  pS 5308416 8536116 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s86 : SubRefuteFrom 13844532 (inpA 2046) 3 :=
  pS 5308416 8536116 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s87 : SubRefuteFrom 14683704 (inpA 4094) 3 :=
  pS 4195840 10487864 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s88 : SubRefuteFrom 14683704 (inpA 2047) 3 :=
  pS 4195840 10487864 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s89 : SubRefuteFrom 436314138 (inpA 4094) 3 :=
  pS 33628160 402685978 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s90 : SubRefuteFrom 587204835 (inpA 2046) 3 :=
  pS 50331776 536873059 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s91 : SubRefuteFrom 587345955 (inpA 2046) 3 :=
  pS 50339840 537006115 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s92 : SubRefuteFrom 637536678 (inpA 4094) 3 :=
  pS 33554816 603981862 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s93 : SubRefuteFrom 637536678 (inpA 2047) 3 :=
  pS 33554816 603981862 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s94 : SubRefuteFrom 704645802 (inpA 4094) 3 :=
  pS 33555072 671090730 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s95 : SubRefuteFrom 704645802 (inpA 2047) 3 :=
  pS 33555072 671090730 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s96 : SubRefuteFrom 838864050 (inpA 2047) 3 :=
  pS 33555584 805308466 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s97 : SubRefuteFrom 839065650 (inpA 2047) 3 :=
  pS 33628160 805437490 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s98 : SubRefuteFrom 872631552 (inpA 2047) 3 :=
  pS 66816 872564736 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s99 : SubRefuteFrom 20401095891 (inpA 4094) 3 :=
  pS 2147484800 18253611091 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s100 : SubRefuteFrom 26843547225 (inpA 4094) 3 :=
  pS 8589936128 18253611097 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s101 : SubRefuteFrom 38168166435 (inpA 2046) 3 :=
  pS 2197815296 35970351139 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s102 : SubRefuteFrom 40802344998 (inpA 4094) 3 :=
  pS 6442459136 34359885862 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s103 : SubRefuteFrom 40802344998 (inpA 2046) 3 :=
  pS 6442459136 34359885862 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s104 : SubRefuteFrom 40812150822 (inpA 4094) 3 :=
  pS 6443499520 34368651302 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s105 : SubRefuteFrom 41439723558 (inpA 2046) 3 :=
  pS 6476005376 34963718182 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s106 : SubRefuteFrom 45097328682 (inpA 4094) 3 :=
  pS 10737426432 34359902250 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s107 : SubRefuteFrom 45097328682 (inpA 2046) 3 :=
  pS 10737426432 34359902250 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s108 : SubRefuteFrom 45108338688 (inpA 2047) 3 :=
  pS 10737426432 34370912256 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s109 : SubRefuteFrom 45801799722 (inpA 2046) 3 :=
  pS 10770972672 35030827050 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s110 : SubRefuteFrom 47256174636 (inpA 2046) 3 :=
  pS 12885950464 34370224172 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s111 : SubRefuteFrom 53687094450 (inpA 4094) 3 :=
  pS 2147484800 51539609650 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s112 : SubRefuteFrom 53687296050 (inpA 4094) 3 :=
  pS 2147557376 51539738674 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s113 : SubRefuteFrom 55834578228 (inpA 4094) 3 :=
  pS 4294968576 51539609652 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s114 : SubRefuteFrom 55834578228 (inpA 2046) 3 :=
  pS 4294968576 51539609652 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s115 : SubRefuteFrom 55848206388 (inpA 4094) 3 :=
  pS 4300210176 51547996212 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s116 : SubRefuteFrom 55848206388 (inpA 2046) 3 :=
  pS 4300210176 51547996212 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s117 : SubRefuteFrom 56706993408 (inpA 2047) 3 :=
  pS 4294968576 52412024832 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s118 : SubRefuteFrom 60129545784 (inpA 4094) 3 :=
  pS 8589936128 51539609656 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s119 : SubRefuteFrom 60129545784 (inpA 2046) 3 :=
  pS 8589936128 51539609656 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s120 : SubRefuteFrom 5857302 (inpA 4094) 4 :=
  pS 5316608 540694 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s121 : SubRefuteFrom 10119552 (inpA 2047) 4 :=
  pS 1057152 9062400 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s122 : SubRefuteFrom 117440967 (inpA 4094) 4 :=
  pS 50332032 67108935 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s123 : SubRefuteFrom 184550091 (inpA 4094) 4 :=
  pS 50332288 134217803 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s124 : SubRefuteFrom 318768339 (inpA 4094) 4 :=
  pS 50332800 268435539 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s125 : SubRefuteFrom 318844947 (inpA 4094) 4 :=
  pS 50405376 268439571 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s126 : SubRefuteFrom 443129856 (inpA 3583) 4 :=
  pS 37822464 405307392 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s127 : SubRefuteFrom 647498112 (inpA 2047) 4 :=
  pS 34603392 612894720 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s128 : SubRefuteFrom 851971200 (inpA 2047) 4 :=
  pS 37749888 814221312 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s129 : SubRefuteFrom 852172800 (inpA 2047) 4 :=
  pS 37822464 814350336 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s130 : SubRefuteFrom 7633633287 (inpA 4094) 4 :=
  pS 6492782592 1140850695 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s131 : SubRefuteFrom 11995709451 (inpA 4094) 4 :=
  pS 10787749888 1207959563 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s132 : SubRefuteFrom 23622410262 (inpA 4094) 4 :=
  pS 6442524672 17179885590 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s133 : SubRefuteFrom 23628087318 (inpA 4094) 4 :=
  pS 6447693824 17180393494 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s134 : SubRefuteFrom 27917393946 (inpA 4094) 4 :=
  pS 10737491968 17179901978 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s135 : SubRefuteFrom 30072111132 (inpA 4094) 4 :=
  pS 12890144768 17181966364 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s136 : SubRefuteFrom 41449684992 (inpA 2047) 4 :=
  pS 6477053952 34972631040 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s137 : SubRefuteFrom 53700201600 (inpA 4093) 4 :=
  pS 2151679104 51548522496 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s138 : SubRefuteFrom 53700201600 (inpA 2047) 4 :=
  pS 2151679104 51548522496 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s139 : SubRefuteFrom 53700403200 (inpA 2047) 4 :=
  pS 2151751680 51548651520 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s140 : SubRefuteFrom 55834791168 (inpA 2047) 4 :=
  pS 4295034112 51539757056 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s141 : SubRefuteFrom 55848419328 (inpA 2047) 4 :=
  pS 4300275712 51548143616 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s142 : SubRefuteFrom 60129775104 (inpA 4093) 4 :=
  pS 8590001664 51539773440 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s143 : SubRefuteFrom 60129775104 (inpA 2047) 4 :=
  pS 8590001664 51539773440 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s144 : SubRefuteFrom 60144225792 (inpA 4093) 4 :=
  pS 8594130432 51550095360 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s145 : SubRefuteFrom 60144225792 (inpA 2047) 4 :=
  pS 8594130432 51550095360 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s146 : SubRefuteFrom 119304192 INP_ALL 5 :=
  pS 51388416 67915776 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s147 : SubRefuteFrom 221512512 INP_ALL 5 :=
  pS 17826560 203685952 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s148 : SubRefuteFrom 323749056 (inpA 4093) 5 :=
  pS 54527104 269221952 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s149 : SubRefuteFrom 323825664 INP_ALL 5 :=
  pS 54599680 269225984 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s150 : SubRefuteFrom 352408896 INP_ALL 5 :=
  pS 16844032 335564864 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s151 : SubRefuteFrom 357912576 INP_ALL 5 :=
  pS 22085632 335826944 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s152 : SubRefuteFrom 374956032 INP_ALL 5 :=
  pS 38871040 336084992 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s153 : SubRefuteFrom 419534400 INP_ALL 5 :=
  pS 16844288 402690112 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s154 : SubRefuteFrom 7635468288 INP_ALL 5 :=
  pS 6493831168 1141637120 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s155 : SubRefuteFrom 14180155392 (inpA 3583) 5 :=
  pS 12902727680 1277427712 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s156 : SubRefuteFrom 20724842496 INP_ALL 5 :=
  pS 2202009600 18522832896 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s157 : SubRefuteFrom 22900901184 INP_ALL 5 :=
  pS 4311745792 18589155392 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s158 : SubRefuteFrom 22906404864 INP_ALL 5 :=
  pS 4316987392 18589417472 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s159 : SubRefuteFrom 23628177408 INP_ALL 5 :=
  pS 6447767552 17180409856 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s160 : SubRefuteFrom 23997186048 INP_ALL 5 :=
  pS 6481248256 17515937792 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s161 : SubRefuteFrom 27262977600 INP_ALL 5 :=
  pS 8606713344 18656264256 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s162 : SubRefuteFrom 28360310784 INP_ALL 5 :=
  pS 10775166976 17585143808 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s163 : SubRefuteFrom 119304192 (inpA 3839) 6 :=
  pS 51388416 67915776 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s164 : SubRefuteFrom 357912576 (inpA 4079) 6 :=
  pS 22085632 335826944 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s165 : SubRefuteFrom 374956032 (inpA 3967) 6 :=
  pS 38871040 336084992 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s166 : SubRefuteFrom 7635468288 (inpA 3839) 6 :=
  pS 6493831168 1141637120 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s167 : SubRefuteFrom 14180155392 (inpA 4079) 6 :=
  pS 12902727680 1277427712 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s168 : SubRefuteFrom 14180155392 (inpA 4031) 6 :=
  pS 12902727680 1277427712 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s169 : SubRefuteFrom 20724842496 (inpA 3071) 6 :=
  pS 2202009600 18522832896 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s170 : SubRefuteFrom 22906404864 (inpA 4079) 6 :=
  pS 4316987392 18589417472 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s171 : SubRefuteFrom 22906404864 (inpA 4031) 6 :=
  pS 4316987392 18589417472 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s172 : SubRefuteFrom 23997186048 (inpA 3967) 6 :=
  pS 6481248256 17515937792 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s173 : SubRefuteFrom 27924209664 (inpA 4063) 6 :=
  pS 10741686272 17182523392 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s174 : SubRefuteFrom 28360310784 (inpA 3071) 6 :=
  pS 10775166976 17585143808 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s175 : SubRefuteFrom 30072225792 (inpA 4063) 6 :=
  pS 12890210304 17182015488 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s176 : SubRefuteFrom 22900985856 (inpA 4027) 7 :=
  pS 4311810048 18589175808 0x3ffff 0x20 0x23 [(285282304,4)] (by decide +kernel) (bc s17 ball_nil) (by decide +kernel)
lemma s177 : SubRefuteFrom 22900985856 (inpA 3835) 7 :=
  pS 4311810048 18589175808 0x3ffff 0x20 0x23 [(21474918400,4)] (by decide +kernel) (bc s40 ball_nil) (by decide +kernel)
lemma s178 : SubRefuteFrom 23628177408 (inpA 3963) 7 :=
  pS 6447767552 17180409856 0x3ffff 0x20 0x23 [(1597440,4)] (by decide +kernel) (bc s4 ball_nil) (by decide +kernel)
lemma s179 : SubRefuteFrom 23628177408 (inpA 3067) 7 :=
  pS 6447767552 17180409856 0x3ffff 0x20 0x23 [(21474918400,4)] (by decide +kernel) (bc s41 ball_nil) (by decide +kernel)
lemma s180 : SubRefuteFrom 23628177408 (inpA 3831) 7 :=
  pS 6447767552 17180409856 0x3ffff 0x20 0x23 [(1597440,4)] (by decide +kernel) (bc s5 ball_nil) (by decide +kernel)
lemma s181 : SubRefuteFrom 23628177408 (inpA 3063) 7 :=
  pS 6447767552 17180409856 0x3ffff 0x20 0x23 [(19332071424,4)] (by decide +kernel) (bc s35 ball_nil) (by decide +kernel)
lemma s182 : SubRefuteFrom 23628177408 (inpA 3935) 7 :=
  pS 6447767552 17180409856 0x3ffff 0x20 0x23 [(19332071424,4)] (by decide +kernel) (bc s36 ball_nil) (by decide +kernel)
lemma s183 : SubRefuteFrom 23628177408 (inpA 3807) 7 :=
  pS 6447767552 17180409856 0x3ffff 0x20 0x23 [(21474918400,4)] (by decide +kernel) (bc s42 ball_nil) (by decide +kernel)
lemma s184 : SubRefuteFrom 23997186048 (inpA 3959) 7 :=
  pS 6481248256 17515937792 0xfffff 0x20 0x23 [(306708480,4)] (by decide +kernel) (bc s25 ball_nil) (by decide +kernel)
lemma s185 : SubRefuteFrom 27263078400 (inpA 3579) 7 :=
  pS 8606777344 18656301056 0x3ffff 0x20 0x23 [(25769902080,4)] (by decide +kernel) (bc s45 ball_nil) (by decide +kernel)
lemma s186 : SubRefuteFrom 27269529600 (inpA 4023) 7 :=
  pS 8610906112 18658623488 0x3ffff 0x20 0x23 [(289669120,4)] (by decide +kernel) (bc s21 ball_nil) (by decide +kernel)
lemma s187 : SubRefuteFrom 27269529600 (inpA 3575) 7 :=
  pS 8610906112 18658623488 0x3ffff 0x20 0x23 [(25776095232,4)] (by decide +kernel) (bc s50 ball_nil) (by decide +kernel)
lemma s188 : SubRefuteFrom 27269529600 (inpA 3999) 7 :=
  pS 8610906112 18658623488 0x3ffff 0x20 0x23 [(9814671360,4)] (by decide +kernel) (bc s32 ball_nil) (by decide +kernel)
lemma s189 : SubRefuteFrom 27269529600 (inpA 3039) 7 :=
  pS 8610906112 18658623488 0x3ffff 0x20 0x23 [(25776095232,4)] (by decide +kernel) (bc s52 ball_nil) (by decide +kernel)
lemma s190 : SubRefuteFrom 11451072 (inpA 4093) 4 :=
  pS 8832 11442240 0x7ffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s191 : SubRefuteFrom 28353603200 (inpA 4093) 5 :=
  pS 10771048064 17582555136 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s192 : SubRefuteFrom 12249984 (inpA 2047) 6 :=
  pS 1057664 11192320 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s193 : SubRefuteFrom 14377014 (inpA 2043) 6 :=
  pS 5316608 9060406 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s194 : SubRefuteFrom 117469639 (inpA 4094) 6 :=
  pS 50340224 67129415 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s195 : SubRefuteFrom 119275975 (inpA 4094) 6 :=
  pS 51380608 67895367 0x7ffffffff 0x20 0x21 [(117440967,5)] (by decide +kernel) (bc s122 ball_nil) (by decide +kernel)
lemma s196 : SubRefuteFrom 184595147 (inpA 4094) 6 :=
  pS 50340480 134254667 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s197 : SubRefuteFrom 323749075 (inpA 4094) 6 :=
  pS 54527104 269221971 0x7ffffffff 0x20 0x21 [(318768339,5)] (by decide +kernel) (bc s124 ball_nil) (by decide +kernel)
lemma s198 : SubRefuteFrom 323825683 (inpA 4094) 6 :=
  pS 54599680 269226003 0x7ffffffff 0x20 0x21 [(318844947,5)] (by decide +kernel) (bc s125 ball_nil) (by decide +kernel)
lemma s199 : SubRefuteFrom 443131520 (inpA 4093) 6 :=
  pS 37824128 405307392 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s200 : SubRefuteFrom 460173312 (inpA 3583) 6 :=
  pS 54599680 405573632 0x7ffffffff 0x20 0x21 [(443129856,5)] (by decide +kernel) (bc s126 ball_nil) (by decide +kernel)
lemma s201 : SubRefuteFrom 664537536 (inpA 2047) 6 :=
  pS 51380608 613156928 0x7ffffffff 0x20 0x21 [(647498112,5)] (by decide +kernel) (bc s127 ball_nil) (by decide +kernel)
lemma s202 : SubRefuteFrom 732695232 (inpA 4093) 6 :=
  pS 50332288 682362944 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s203 : SubRefuteFrom 783813504 (inpA 2047) 6 :=
  pS 34603904 749209600 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s204 : SubRefuteFrom 869010624 (inpA 4093) 6 :=
  pS 54527104 814483520 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s205 : SubRefuteFrom 869010624 (inpA 2047) 6 :=
  pS 54527104 814483520 0x7ffffffff 0x20 0x21 [(851971200,5)] (by decide +kernel) (bc s128 ball_nil) (by decide +kernel)
lemma s206 : SubRefuteFrom 869216256 (inpA 2047) 6 :=
  pS 54599680 814616576 0x7ffffffff 0x20 0x21 [(852172800,5)] (by decide +kernel) (bc s129 ball_nil) (by decide +kernel)
lemma s207 : SubRefuteFrom 920346624 (inpA 2047) 6 :=
  pS 38871040 881475584 0x7ffffffff 0x20 0x21 [(852172800,5)] (by decide +kernel) (bc s129 ball_nil) (by decide +kernel)
lemma s208 : SubRefuteFrom 956538432 (inpA 4093) 6 :=
  pS 16844288 939694144 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s209 : SubRefuteFrom 971247168 (inpA 4093) 6 :=
  pS 20973056 950274112 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s210 : SubRefuteFrom 988286592 (inpA 2047) 6 :=
  pS 37750400 950536192 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s211 : SubRefuteFrom 7518056455 (inpA 3838) 6 :=
  pS 6443507712 1074548743 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s212 : SubRefuteFrom 7633661959 (inpA 4094) 6 :=
  pS 6492790784 1140871175 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s213 : SubRefuteFrom 11995754507 (inpA 4094) 6 :=
  pS 10787758080 1207996427 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s214 : SubRefuteFrom 20719862995 (inpA 4094) 6 :=
  pS 2197816448 18522046547 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s215 : SubRefuteFrom 20719939603 (inpA 4094) 6 :=
  pS 2197889024 18522050579 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s216 : SubRefuteFrom 22554169365 (inpA 3838) 6 :=
  pS 4300275712 18253893653 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s217 : SubRefuteFrom 23628177430 (inpA 4094) 6 :=
  pS 6447767552 17180409878 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s218 : SubRefuteFrom 23991509014 (inpA 4094) 6 :=
  pS 6476079104 17515429910 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s219 : SubRefuteFrom 23997186070 (inpA 4094) 6 :=
  pS 6481248256 17515937814 0x7ffffffff 0x20 0x21 [(23628087318,5)] (by decide +kernel) (bc s133 ball_nil) (by decide +kernel)
lemma s220 : SubRefuteFrom 24702185472 INP_ALL 6 :=
  pS 6447767552 18254417920 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s221 : SubRefuteFrom 27924209690 (inpA 4094) 6 :=
  pS 10741686272 17182523418 0x7ffffffff 0x20 0x21 [(27917393946,5)] (by decide +kernel) (bc s134 ball_nil) (by decide +kernel)
lemma s222 : SubRefuteFrom 27924211328 (inpA 4093) 6 :=
  pS 10741687936 17182523392 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s223 : SubRefuteFrom 28353601562 (inpA 4094) 6 :=
  pS 10771046400 17582555162 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s224 : SubRefuteFrom 28360312448 (inpA 4093) 6 :=
  pS 10775168640 17585143808 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s225 : SubRefuteFrom 30072225820 (inpA 4094) 6 :=
  pS 12890210304 17182015516 0x7ffffffff 0x20 0x21 [(30072111132,5)] (by decide +kernel) (bc s135 ball_nil) (by decide +kernel)
lemma s226 : SubRefuteFrom 42540466176 (inpA 2047) 6 :=
  pS 6493831168 36046635008 0x7ffffffff 0x20 0x21 [(41449684992,5)] (by decide +kernel) (bc s136 ball_nil) (by decide +kernel)
lemma s227 : SubRefuteFrom 49404370944 (inpA 2047) 6 :=
  pS 15033442304 34370928640 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s228 : SubRefuteFrom 49404370944 (inpA 2015) 6 :=
  pS 15033442304 34370928640 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s229 : SubRefuteFrom 50175934464 (inpA 2047) 6 :=
  pS 15066988544 35108945920 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s230 : SubRefuteFrom 57797726208 (inpA 4079) 6 :=
  pS 4311810048 53485916160 0x7ffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s231 : SubRefuteFrom 57982279734 (inpA 2043) 6 :=
  pS 6442524672 51539755062 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s232 : SubRefuteFrom 57996435456 (inpA 2047) 6 :=
  pS 6447767552 51548667904 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s233 : SubRefuteFrom 58902183936 (inpA 4079) 6 :=
  pS 6481248256 52420935680 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s234 : SubRefuteFrom 58902183936 (inpA 2047) 6 :=
  pS 6481248256 52420935680 0x7ffffffff 0x20 0x21 [(41449684992,5)] (by decide +kernel) (bc s136 ball_nil) (by decide +kernel)
lemma s235 : SubRefuteFrom 62159588928 (inpA 4093) 6 :=
  pS 8606713344 53552875584 0xffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s236 : SubRefuteFrom 62292467712 (inpA 2047) 6 :=
  pS 10741686272 51550781440 0x7ffffffff 0x20 0x21 [(53700403200,5)] (by decide +kernel) (bc s139 ball_nil) (by decide +kernel)
lemma s237 : SubRefuteFrom 64440483840 (inpA 2047) 6 :=
  pS 12890210304 51550273536 0x7ffffffff 0x20 0x21 [(55848419328,5)] (by decide +kernel) (bc s141 ball_nil) (by decide +kernel)
lemma s238 : SubRefuteFrom 391999488 INP_ALL 7 :=
  pS 55648256 336351232 0xfffffffff 0x820820 0x861861 [(119304192,6),(323825664,6),(357912576,6),(374956032,6)] (by decide +kernel) (bc s146 (bc s149 (bc s151 (bc s152 ball_nil)))) (by decide +kernel)
lemma s239 : SubRefuteFrom 391999488 (inpA 4091) 7 :=
  pS 55648256 336351232 0xfffffffff 0x820 0x8e3 [(1597440,4),(285282304,4)] (by decide +kernel) (bc s0 (bc s15 ball_nil)) (by decide +kernel)
lemma s240 : SubRefuteFrom 869216256 (inpA 4079) 7 :=
  pS 54599680 814616576 0x7ffffffff 0x820 0x8e3 [(289669120,4),(306708480,4)] (by decide +kernel) (bc s18 (bc s23 ball_nil)) (by decide +kernel)
lemma s241 : SubRefuteFrom 920346624 (inpA 2039) 7 :=
  pS 38871040 881475584 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s242 : SubRefuteFrom 23628177430 (inpA 3838) 7 :=
  pS 6447767552 17180409878 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s243 : SubRefuteFrom 25087967232 INP_ALL 7 :=
  pS 6498025472 18589941760 0xfffffffff 0x820820 0x861861 [(7635468288,6),(20724842496,6),(22906404864,6),(23997186048,6)] (by decide +kernel) (bc s154 (bc s156 (bc s158 (bc s160 ball_nil)))) (by decide +kernel)
lemma s244 : SubRefuteFrom 27263080000 (inpA 4093) 7 :=
  pS 8606778880 18656301120 0x7ffffffff 0x820 0x8e3 [(150995520,4),(285213760,4)] (by decide +kernel) (bc s13 (bc s14 ball_nil)) (by decide +kernel)
lemma s245 : SubRefuteFrom 27269531200 (inpA 4093) 7 :=
  pS 8610907648 18658623552 0x7ffffffff 0x820 0x8e3 [(150995520,4),(285213760,4)] (by decide +kernel) (bc s13 (bc s14 ball_nil)) (by decide +kernel)
lemma s246 : SubRefuteFrom 32220241920 (inpA 3583) 7 :=
  pS 15037702144 17182539776 0x7ffffffff 0x820 0x8e3 [(25769902080,4),(25776095232,4)] (by decide +kernel) (bc s44 (bc s48 ball_nil)) (by decide +kernel)
lemma s247 : SubRefuteFrom 42540466176 (inpA 4079) 7 :=
  pS 6493831168 36046635008 0x7ffffffff 0x820 0x8e3 [(102236160,4),(5452595200,4)] (by decide +kernel) (bc s9 (bc s27 ball_nil)) (by decide +kernel)
lemma s248 : SubRefuteFrom 57996435456 (inpA 2043) 7 :=
  pS 6447767552 51548667904 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s249 : SubRefuteFrom 57996435456 (inpA 2039) 7 :=
  pS 6447767552 51548667904 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s250 : SubRefuteFrom 57996435456 (inpA 2015) 7 :=
  pS 6447767552 51548667904 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s251 : SubRefuteFrom 58902183936 (inpA 2039) 7 :=
  pS 6481248256 52420935680 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s252 : SubRefuteFrom 62292467712 (inpA 2015) 7 :=
  pS 10741686272 51550781440 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s253 : SubRefuteFrom 64440483840 (inpA 2015) 7 :=
  pS 12890210304 51550273536 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s254 : SubRefuteFrom 119304640 (inpA 3837) 8 :=
  pS 51388800 67915840 0xfffffffff 0x20820 0x248e3 [(1597824,5),(102236544,5),(83886400,4)] (by decide +kernel) (bc s53 (bc s55 (bc s6 ball_nil))) (by decide +kernel)
lemma s255 : SubRefuteFrom 22906490880 (inpA 4079) 8 :=
  pS 4317052928 18589437952 0x7ffffffff 0x820820 0x924861 [(357912576,7),(22906404864,7),(285282304,4),(5452595200,4)] (by decide +kernel) (bc s164 (bc s170 (bc s16 (bc s27 ball_nil)))) (by decide +kernel)
lemma s256 : SubRefuteFrom 22906490880 (inpA 4027) 8 :=
  pS 4317052928 18589437952 0x7ffffffff 0x20 0x20 [(22900985856,8)] (by decide +kernel) (bc s176 ball_nil) (by decide +kernel)
lemma s257 : SubRefuteFrom 22906490880 (inpA 3835) 8 :=
  pS 4317052928 18589437952 0x7ffffffff 0x20 0x20 [(22900985856,8)] (by decide +kernel) (bc s177 ball_nil) (by decide +kernel)
lemma s258 : SubRefuteFrom 23997276160 (inpA 4087) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x820820 0x924924 [(1597440,4),(102236160,4),(306708480,4),(19332071424,4)] (by decide +kernel) (bc s1 (bc s8 (bc s22 (bc s33 ball_nil)))) (by decide +kernel)
lemma s259 : SubRefuteFrom 23997276160 (inpA 3967) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x820820820 0x924923861 [(374956032,7),(23997186048,7),(19332145152,5),(1597440,4),(102236160,4),(306708480,4)] (by decide +kernel) (bc s165 (bc s172 (bc s61 (bc s2 (bc s10 (bc s24 ball_nil)))))) (by decide +kernel)
lemma s260 : SubRefuteFrom 23997276160 (inpA 3963) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23628177408,8)] (by decide +kernel) (bc s178 ball_nil) (by decide +kernel)
lemma s261 : SubRefuteFrom 23997276160 (inpA 3067) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23628177408,8)] (by decide +kernel) (bc s179 ball_nil) (by decide +kernel)
lemma s262 : SubRefuteFrom 23997276160 (inpA 3959) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23997186048,8)] (by decide +kernel) (bc s184 ball_nil) (by decide +kernel)
lemma s263 : SubRefuteFrom 23997276160 (inpA 3831) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23628177408,8)] (by decide +kernel) (bc s180 ball_nil) (by decide +kernel)
lemma s264 : SubRefuteFrom 23997276160 (inpA 3063) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23628177408,8)] (by decide +kernel) (bc s181 ball_nil) (by decide +kernel)
lemma s265 : SubRefuteFrom 23997276160 (inpA 3951) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x820 0x924 [(102236160,4),(306708480,4)] (by decide +kernel) (bc s12 (bc s26 ball_nil)) (by decide +kernel)
lemma s266 : SubRefuteFrom 23997276160 (inpA 3935) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23628177408,8)] (by decide +kernel) (bc s182 ball_nil) (by decide +kernel)
lemma s267 : SubRefuteFrom 23997276160 (inpA 3807) 8 :=
  pS 6481321984 17515954176 0x7ffffffff 0x20 0x20 [(23628177408,8)] (by decide +kernel) (bc s183 ball_nil) (by decide +kernel)
lemma s268 : SubRefuteFrom 27263080000 (inpA 3579) 8 :=
  pS 8606778880 18656301120 0x7ffffffff 0x20 0x20 [(27263078400,8)] (by decide +kernel) (bc s185 ball_nil) (by decide +kernel)
lemma s269 : SubRefuteFrom 27269531200 (inpA 4023) 8 :=
  pS 8610907648 18658623552 0x7ffffffff 0x20 0x20 [(27269529600,8)] (by decide +kernel) (bc s186 ball_nil) (by decide +kernel)
lemma s270 : SubRefuteFrom 27269531200 (inpA 3575) 8 :=
  pS 8610907648 18658623552 0x7ffffffff 0x20 0x20 [(27269529600,8)] (by decide +kernel) (bc s187 ball_nil) (by decide +kernel)
lemma s271 : SubRefuteFrom 27269632000 (inpA 3999) 8 :=
  pS 8610971648 18658660352 0xffffffff 0x20 0x20 [(27269529600,8)] (by decide +kernel) (bc s188 ball_nil) (by decide +kernel)
lemma s272 : SubRefuteFrom 27269632000 (inpA 3039) 8 :=
  pS 8610971648 18658660352 0xffffffff 0x20 0x20 [(27269529600,8)] (by decide +kernel) (bc s189 ball_nil) (by decide +kernel)
lemma s273 : SubRefuteFrom 29451091968 (inpA 3071) 8 :=
  pS 10791944192 18659147776 0x7ffffffff 0x820820 0x924861 [(20724842496,7),(28360310784,7),(289669120,4),(25776095232,4)] (by decide +kernel) (bc s169 (bc s174 (bc s20 (bc s49 ball_nil)))) (by decide +kernel)
lemma s274 : SubRefuteFrom 31632654336 (inpA 4079) 8 :=
  pS 12906921984 18725732352 0x7ffffffff 0x820820820 0x924924861 [(14180155392,7),(22906404864,7),(85196800,4),(289669120,4),(5452595200,4),(9814671360,4)] (by decide +kernel) (bc s167 (bc s170 (bc s7 (bc s18 (bc s27 (bc s29 ball_nil)))))) (by decide +kernel)
lemma s275 : SubRefuteFrom 31632654336 (inpA 4031) 8 :=
  pS 12906921984 18725732352 0x7ffffffff 0x820820 0x924861 [(14180155392,7),(22906404864,7),(289669120,4),(9814671360,4)] (by decide +kernel) (bc s168 (bc s171 (bc s19 (bc s30 ball_nil)))) (by decide +kernel)
lemma s276 : SubRefuteFrom 32220241920 (inpA 4063) 8 :=
  pS 15037702144 17182539776 0x7ffffffff 0x820820820 0x924924861 [(27924209664,7),(30072225792,7),(19332071424,4),(21474918400,4),(25769902080,4),(25776095232,4)] (by decide +kernel) (bc s173 (bc s175 (bc s34 (bc s38 (bc s43 (bc s47 ball_nil)))))) (by decide +kernel)
lemma s277 : SubRefuteFrom 32220241920 (inpA 3551) 8 :=
  pS 15037702144 17182539776 0x7ffffffff 0x820 0x924 [(25769902080,4),(25776095232,4)] (by decide +kernel) (bc s46 (bc s51 ball_nil)) (by decide +kernel)
lemma s278 : SubRefuteFrom 800852928 (inpA 2047) 7 :=
  pS 51381120 749471808 0x3fffffffffffff 0x20 0x20 [(783813504,7)] (by decide +kernel) (bc s203 ball_nil) (by decide +kernel)
lemma s279 : SubRefuteFrom 7633662407 (inpA 4094) 7 :=
  pS 6492791168 1140871239 0xffffffffffffff 0x20 0x20 [(7633661959,7)] (by decide +kernel) (bc s212 ball_nil) (by decide +kernel)
lemma s280 : SubRefuteFrom 20719940819 (inpA 4094) 7 :=
  pS 2197890176 18522050643 0xffffffffffffff 0x20 0x20 [(20719939603,7)] (by decide +kernel) (bc s215 ball_nil) (by decide +kernel)
lemma s281 : SubRefuteFrom 23991510422 (inpA 4094) 7 :=
  pS 6476080512 17515429910 0xffffffffffffff 0x20 0x20 [(23991509014,7)] (by decide +kernel) (bc s218 ball_nil) (by decide +kernel)
lemma s282 : SubRefuteFrom 28353603226 (inpA 4094) 7 :=
  pS 10771048064 17582555162 0xffffffffffffff 0x20 0x20 [(28353601562,7)] (by decide +kernel) (bc s223 ball_nil) (by decide +kernel)
lemma s283 : SubRefuteFrom 28360418944 (inpA 4093) 8 :=
  pS 10775242368 17585176576 0x3fffffffffffff 0x820820 0x8a1861 [(443131520,7),(27924211328,7),(28360312448,7),(28353603200,6)] (by decide +kernel) (bc s199 (bc s222 (bc s224 (bc s191 ball_nil)))) (by decide +kernel)
lemma s284 : SubRefuteFrom 23997277568 (inpA 4087) 9 :=
  pS 6481323392 17515954176 0x3ffffffffffff 0x20 0x20 [(23997276160,9)] (by decide +kernel) (bc s258 ball_nil) (by decide +kernel)
lemma s285 : SubRefuteFrom 23997277568 (inpA 3951) 9 :=
  pS 6481323392 17515954176 0x3ffffffffffff 0x20 0x20 [(23997276160,9)] (by decide +kernel) (bc s265 ball_nil) (by decide +kernel)
lemma s286 : SubRefuteFrom 33814216704 (inpA 4079) 9 :=
  pS 15087960064 18726256640 0xffffffffffffff 0x20820820 0x25964920 [(31632654336,9),(7633633280,5),(11995709440,5),(102236160,4),(306708480,4)] (by decide +kernel) (bc s274 (bc s59 (bc s60 (bc s9 (bc s23 ball_nil))))) (by decide +kernel)
lemma s287 : SubRefuteFrom 64356089856 (inpA 3071) 9 :=
  pS 10791944192 53564145664 0x3ffffffffffff 0x20 0x20 [(29451091968,9)] (by decide +kernel) (bc s273 ball_nil) (by decide +kernel)
lemma s288 : SubRefuteFrom 66537652224 (inpA 4031) 9 :=
  pS 12906921984 53630730240 0x3ffffffffffff 0x20 0x20 [(31632654336,9)] (by decide +kernel) (bc s275 ball_nil) (by decide +kernel)
lemma s289 : SubRefuteFrom 66588499968 (inpA 3551) 9 :=
  pS 15037702144 51550797824 0xffffffffffffff 0x20 0x20 [(32220241920,9)] (by decide +kernel) (bc s277 ball_nil) (by decide +kernel)
lemma s290 : SubRefuteFrom 66588499968 (inpA 2015) 9 :=
  pS 15037702144 51550797824 0xffffffffffffff 0x820820 0x8a1861 [(57996435456,8),(62292467712,8),(64440483840,8),(49404370944,7)] (by decide +kernel) (bc s250 (bc s252 (bc s253 (bc s228 ball_nil)))) (by decide +kernel)
lemma s291 : SubRefuteFrom 7190235 (inpA 4094) 6 :=
  pS 4269696 2920539 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s292 : SubRefuteFrom 14380470 (inpA 4094) 6 :=
  pS 5318016 9062454 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s293 : SubRefuteFrom 14380470 (inpA 2047) 6 :=
  pS 5318016 9062454 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s294 : SubRefuteFrom 15445690 (inpA 2047) 6 :=
  pS 4269696 11175994 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s295 : SubRefuteFrom 15978300 (inpA 2047) 6 :=
  pS 5310208 10668092 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s296 : SubRefuteFrom 973319866 (inpA 2047) 6 :=
  pS 33629824 939690042 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s297 : SubRefuteFrom 1022611200 (inpA 2047) 6 :=
  pS 5310208 1017300992 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s298 : SubRefuteFrom 28991141595 (inpA 4094) 6 :=
  pS 10737493632 18253647963 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s299 : SubRefuteFrom 57982283190 (inpA 4094) 6 :=
  pS 6442526080 51539757110 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s300 : SubRefuteFrom 57996217782 (inpA 4094) 6 :=
  pS 6447695232 51548522550 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s301 : SubRefuteFrom 58888031670 (inpA 2046) 6 :=
  pS 6476006784 52412024886 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s302 : SubRefuteFrom 62277267130 (inpA 4094) 6 :=
  pS 10737493632 51539773498 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s303 : SubRefuteFrom 64440241980 (inpA 4094) 6 :=
  pS 12890146560 51550095420 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s304 : SubRefuteFrom 64440241980 (inpA 2046) 6 :=
  pS 12890146560 51550095420 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s305 : SubRefuteFrom 65446874880 (inpA 2047) 6 :=
  pS 12890146560 52556728320 0x7fffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s306 : SubRefuteFrom 988524160 (inpA 4093) 7 :=
  pS 37824128 950700032 0x7fffffffffffffff 0x20 0x20 [(443131520,7)] (by decide +kernel) (bc s199 ball_nil) (by decide +kernel)
lemma s307 : SubRefuteFrom 25081939415 (inpA 4094) 7 :=
  pS 6492784000 18589155415 0x7fffffffffffffff 0x20 0x22 [(7633633287,5)] (by decide +kernel) (bc s130 ball_nil) (by decide +kernel)
lemma s308 : SubRefuteFrom 25082032151 (inpA 4094) 7 :=
  pS 6492856320 18589175831 0xfffffffffffffff 0x20820 0x228a2 [(318844947,5),(7633633287,5),(23622410262,5)] (by decide +kernel) (bc s125 (bc s130 (bc s132 ball_nil))) (by decide +kernel)
lemma s309 : SubRefuteFrom 29444015835 (inpA 4094) 7 :=
  pS 10787751552 18656264283 0x7fffffffffffffff 0x20 0x22 [(11995709451,5)] (by decide +kernel) (bc s131 ball_nil) (by decide +kernel)
lemma s310 : SubRefuteFrom 29444124699 (inpA 4094) 7 :=
  pS 10787823616 18656301083 0xfffffffffffffff 0x20820 0x228a2 [(318844947,5),(11995709451,5),(27917393946,5)] (by decide +kernel) (bc s125 (bc s131 (bc s134 ball_nil))) (by decide +kernel)
lemma s311 : SubRefuteFrom 62292471424 (inpA 4093) 7 :=
  pS 10741687936 51550783488 0xffffffffffffffff 0x20 0x20 [(27924211328,7)] (by decide +kernel) (bc s222 ball_nil) (by decide +kernel)
lemma s312 : SubRefuteFrom 63265312384 (inpA 4093) 7 :=
  pS 10775168640 52490143744 0x7fffffffffffffff 0x20 0x20 [(28360312448,7)] (by decide +kernel) (bc s224 ball_nil) (by decide +kernel)
lemma s313 : SubRefuteFrom 460175040 (inpA 4093) 8 :=
  pS 54601344 405573696 0xffffffffffffffff 0x20820 0x24921 [(443131520,7),(150995520,4),(285213760,4)] (by decide +kernel) (bc s199 (bc s13 (bc s14 ball_nil))) (by decide +kernel)
lemma s314 : SubRefuteFrom 29444126400 (inpA 4093) 8 :=
  pS 10787825280 18656301120 0x7fffffffffffffff 0x820 0x8e0 [(27263080000,8),(318768320,5)] (by decide +kernel) (bc s244 (bc s57 ball_nil)) (by decide +kernel)
lemma s315 : SubRefuteFrom 29451093696 (inpA 4093) 8 :=
  pS 10791945856 18659147840 0xffffffffffffffff 0x20820 0x238a1 [(28360312448,7),(323749056,6),(184550080,5)] (by decide +kernel) (bc s224 (bc s148 (bc s56 ball_nil))) (by decide +kernel)
lemma s316 : SubRefuteFrom 29451202560 (inpA 3583) 8 :=
  pS 10792017920 18659184640 0x7fffffffffffffff 0x20820 0x24924 [(9814671360,4),(25769902080,4),(25776095232,4)] (by decide +kernel) (bc s31 (bc s44 (bc s48 ball_nil))) (by decide +kernel)
lemma s317 : SubRefuteFrom 31632773120 (inpA 3583) 8 :=
  pS 12906987520 18725785600 0xfffffffffffffff 0x20820 0x24924 [(9814671360,4),(25769902080,4),(25776095232,4)] (by decide +kernel) (bc s31 (bc s44 (bc s48 ball_nil))) (by decide +kernel)
lemma s318 : SubRefuteFrom 32723558400 (inpA 3583) 8 :=
  pS 15071256576 17652301824 0xffffffffffffffff 0x20 0x20 [(32220241920,8)] (by decide +kernel) (bc s246 ball_nil) (by decide +kernel)
lemma s319 : SubRefuteFrom 62159822400 (inpA 4093) 8 :=
  pS 8606778880 53553043520 0x7fffffffffffff 0x820820 0x8e1860 [(27263080000,8),(956538432,7),(62159588928,7),(60129775104,5)] (by decide +kernel) (bc s244 (bc s208 (bc s235 (bc s142 ball_nil)))) (by decide +kernel)
lemma s320 : SubRefuteFrom 62174531136 (inpA 4093) 8 :=
  pS 8610907648 53563623488 0x7fffffffffffff 0x820820 0x8e1860 [(27269531200,8),(971247168,7),(62159588928,7),(60144225792,5)] (by decide +kernel) (bc s245 (bc s209 (bc s235 (bc s144 ball_nil)))) (by decide +kernel)
lemma s321 : SubRefuteFrom 24702185495 (inpA 3838) 9 :=
  pS 6447767552 18254417943 0xfffffffffffffff 0x20820 0x228a1 [(23628177430,8),(7518056455,7),(22554169365,7)] (by decide +kernel) (bc s242 (bc s211 (bc s216 ball_nil))) (by decide +kernel)
abbrev L322 : List (ℕ × ℕ) := [(391999488,8),(25087967232,8),(24702185472,7),(119304192,6),(323825664,6),(357912576,6),(374956032,6),(7635468288,6),(20724842496,6),(22906404864,6),(23628177408,6),(23997186048,6)]
abbrev f322 (k : ℕ) (s : St) : Bool := !noptF 25088061440 6498099200 18589962240 0xffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev r322 : List St := ((mkInpwA 25088061440 6498099200 L322 INP_ALL).sublists.filter (okRoot 0xffffffffffffffff 0x820820820820820820 0x8e38e38e38e38e2861 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38e38e38e2861 (sumC l), l⟩)
lemma j322_0 : (r322.take 2).all (f322 9) = true := by decide +kernel
lemma j322_1 : ((r322.drop 2).take 1).all (f322 9) = true := by decide +kernel
lemma j322_2 : ((r322.drop 3).take 1).all (f322 9) = true := by decide +kernel
lemma j322_3 : ((r322.drop 4).take 1).all (f322 9) = true := by decide +kernel
lemma j322_4 : ((r322.drop 5).take 1).all (f322 9) = true := by decide +kernel
lemma j322_5 : ((r322.drop 6).take 2).all (f322 9) = true := by decide +kernel
lemma j322_6 : ((r322.drop 8).take 2).all (f322 9) = true := by decide +kernel
lemma j322_7 : ((r322.drop 10).take 2).all (f322 9) = true := by decide +kernel
lemma j322_8 : ((r322.drop 12).take 2).all (f322 9) = true := by decide +kernel
lemma j322_9 : ((r322.drop 14).take 2).all (f322 9) = true := by decide +kernel
lemma j322_10 : ((r322.drop 16).take 2).all (f322 9) = true := by decide +kernel
lemma j322_11 : ((r322.drop 18).take 2).all (f322 9) = true := by decide +kernel
lemma j322_12 : ((r322.drop 20).take 2).all (f322 9) = true := by decide +kernel
lemma j322_13 : ((r322.drop 22).take 2).all (f322 9) = true := by decide +kernel
abbrev k322_14 : List St := (r322.drop 24).flatMap (kidsL 25088061440 0xffffffffffffffff 0x820820820820820820 8)
lemma j322_14_g : (r322.drop 24).all (fun s => !isGoalW 6498099200 s.ws) = true := by decide +kernel
lemma j322_14_0 : (k322_14.take 18).all (f322 8) = true := by decide +kernel
lemma j322_14_1 : (k322_14.drop 18).all (f322 8) = true := by decide +kernel
lemma j322_14 : (r322.drop 24).all (f322 9) = true :=
  expand_refute 25088061440 6498099200 18589962240 0xffffffffffffffff 0x820820820820820820 6 (r322.drop 24) j322_14_g (all_first k322_14 (f322 8) 18 j322_14_0 j322_14_1)
lemma s322 : SubRefuteFrom 25088061440 INP_ALL 9 :=
  pS 6498099200 18589962240 0xffffffffffffffff 0x820820820820820820 0x8e38e38e38e38e2861 L322 (by decide +kernel) (bc s238 (bc s243 (bc s220 (bc s146 (bc s149 (bc s151 (bc s152 (bc s154 (bc s156 (bc s158 (bc s159 (bc s160 ball_nil)))))))))))) (all_first r322 (f322 9) 2 j322_0 (all_next r322 (f322 9) 2 1 j322_1 (all_next r322 (f322 9) 3 1 j322_2 (all_next r322 (f322 9) 4 1 j322_3 (all_next r322 (f322 9) 5 1 j322_4 (all_next r322 (f322 9) 6 2 j322_5 (all_next r322 (f322 9) 8 2 j322_6 (all_next r322 (f322 9) 10 2 j322_7 (all_next r322 (f322 9) 12 2 j322_8 (all_next r322 (f322 9) 14 2 j322_9 (all_next r322 (f322 9) 16 2 j322_10 (all_next r322 (f322 9) 18 2 j322_11 (all_next r322 (f322 9) 20 2 j322_12 (all_next r322 (f322 9) 22 2 j322_13 j322_14))))))))))))))
abbrev L323 : List (ℕ × ℕ) := [(391999488,8),(5857280,5),(318844928,5),(23622410240,5),(1597440,4),(285282304,4),(21474918400,4)]
abbrev f323 (k : ℕ) (s : St) : Bool := !noptF 25088061440 6498099200 18589962240 0xffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev r323 : List St := ((mkInpwA 25088061440 6498099200 L323 (inpA 4091)).sublists.filter (okRoot 0xffffffffffffffff 0x20820820820 0x25965924921 9)).map (fun l => ⟨0, Nat.sub 0x25965924921 (sumC l), l⟩)
lemma j323_0 : (r323.take 3).all (f323 9) = true := by decide +kernel
lemma j323_1 : (r323.drop 3).all (f323 9) = true := by decide +kernel
lemma s323 : SubRefuteFrom 25088061440 (inpA 4091) 9 :=
  pS 6498099200 18589962240 0xffffffffffffffff 0x20820820820 0x25965924921 L323 (by decide +kernel) (bc s239 (bc s54 (bc s58 (bc s63 (bc s0 (bc s15 (bc s37 ball_nil))))))) (all_first r323 (f323 9) 3 j323_0 j323_1)
lemma s324 : SubRefuteFrom 25088061440 (inpA 3839) 9 :=
  pS 6498099200 18589962240 0xffffffffffffffff 0x20820820820 0x259659648a2 [(119304192,7),(7635468288,7),(21480161280,5),(1597440,4),(102236160,4),(5452595200,4),(21474918400,4)] (by decide +kernel) (bc s163 (bc s166 (bc s62 (bc s3 (bc s11 (bc s28 (bc s39 ball_nil))))))) (by decide +kernel)
lemma s325 : SubRefuteFrom 57996435510 (inpA 2043) 9 :=
  pS 6447767552 51548667958 0xfffffffffffffff 0x20820 0x228a1 [(57996435456,8),(14377014,7),(57982279734,7)] (by decide +kernel) (bc s248 (bc s193 (bc s231 ball_nil))) (by decide +kernel)
lemma s326 : SubRefuteFrom 58902405120 (inpA 2039) 9 :=
  pS 6481321984 52421083136 0x7fffffffffffffff 0x20820 0x21861 [(920346624,8),(57996435456,8),(58902183936,8)] (by decide +kernel) (bc s241 (bc s249 (bc s251 ball_nil))) (by decide +kernel)
lemma s327 : SubRefuteFrom 62174764608 (inpA 2047) 7 :=
  pS 8610973184 53563791424 0xfffffffffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma s328 : SubRefuteFrom 16510910 (inpA 2047) 8 :=
  pS 5318528 11192382 0xffffffffffffffffffffffff 0x20820820820 0x24924924921 [(12249984,7),(216372,4),(233016,4),(13110450,4),(13312050,4),(13844532,4),(14683704,4)] (by decide +kernel) (bc s192 (bc s70 (bc s72 (bc s81 (bc s83 (bc s85 (bc s88 ball_nil))))))) (by decide +kernel)
lemma s329 : SubRefuteFrom 920350134 (inpA 2047) 8 :=
  pS 38872448 881477686 0xffffffffffffffffffffffff 0x820820820 0x924924921 [(920346624,7),(216372,4),(9963942,4),(13312050,4),(637536678,4),(838864050,4)] (by decide +kernel) (bc s207 (bc s70 (bc s77 (bc s83 (bc s93 (bc s96 ball_nil)))))) (by decide +kernel)
lemma s330 : SubRefuteFrom 28998219483 (inpA 4094) 8 :=
  pS 10741687936 18256531547 0xffffffffffffffffffffffff 0x20820820 0x24924861 [(27924209690,7),(28991141595,7),(6555225,4),(20401095891,4),(26843547225,4)] (by decide +kernel) (bc s221 (bc s298 (bc s74 (bc s99 (bc s100 ball_nil))))) (by decide +kernel)
lemma s331 : SubRefuteFrom 51266718656 (inpA 2047) 8 :=
  pS 15083766656 36182952000 0x7ffffffffffffffffffffffff 0x20 0x20 [(800852928,8)] (by decide +kernel) (bc s278 ball_nil) (by decide +kernel)
lemma s332 : SubRefuteFrom 58902187446 (inpA 4094) 8 :=
  pS 6481249664 52420937782 0xffffffffffffffffffffffff 0x820820820 0x924924921 [(23997186070,7),(13110450,4),(637536678,4),(40812150822,4),(53687094450,4),(55834578228,4)] (by decide +kernel) (bc s219 (bc s80 (bc s92 (bc s104 (bc s111 (bc s113 ball_nil)))))) (by decide +kernel)
lemma s333 : SubRefuteFrom 62292471482 (inpA 4094) 8 :=
  pS 10741687936 51550783546 0xffffffffffffffffffffffff 0x20820820 0x24924861 [(27924209690,7),(62277267130,7),(14683704,4),(53687094450,4),(60129545784,4)] (by decide +kernel) (bc s221 (bc s302 (bc s87 (bc s111 (bc s118 ball_nil))))) (by decide +kernel)
lemma s334 : SubRefuteFrom 63250345658 (inpA 4094) 8 :=
  pS 10771048064 52479297594 0xffffffffffffffffffffffff 0x820820820 0x924924921 [(28353601562,7),(233016,4),(704645802,4),(45097328682,4),(53687094450,4),(60129545784,4)] (by decide +kernel) (bc s223 (bc s71 (bc s94 (bc s106 (bc s111 (bc s118 ball_nil)))))) (by decide +kernel)
lemma s335 : SubRefuteFrom 64440487740 (inpA 4094) 8 :=
  pS 12890212096 51550275644 0xffffffffffffffffffffffff 0x20820820 0x24924861 [(30072225820,7),(64440241980,7),(14683704,4),(55834578228,4),(60129545784,4)] (by decide +kernel) (bc s225 (bc s303 (bc s87 (bc s113 (bc s118 ball_nil))))) (by decide +kernel)
lemma s336 : SubRefuteFrom 66537656128 (inpA 2047) 8 :=
  pS 12906923776 53630732352 0xffffffffffffffffffffffff 0x820 0x8e2 [(22906404864,6),(60144225792,5)] (by decide +kernel) (bc (oF 2047 s158) (bc s145 ball_nil)) (by decide +kernel)
abbrev L337 : List (ℕ × ℕ) := [(184595147,7),(323749075,7),(323825683,7),(7190235,7),(419534400,6),(45771,4),(6922266,4),(436314138,4)]
abbrev f337 (k : ℕ) (s : St) : Bool := !noptF 460175067 54601344 405573723 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r337 : List St := ((mkInpwA 460175067 54601344 L337 (inpA 4094)).sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820 0x9659638a28a2 9)).map (fun l => ⟨0, Nat.sub 0x9659638a28a2 (sumC l), l⟩)
lemma j337_0 : (r337.take 1).all (f337 9) = true := by decide +kernel
lemma j337_1 : ((r337.drop 1).take 1).all (f337 9) = true := by decide +kernel
lemma j337_2 : ((r337.drop 2).take 2).all (f337 9) = true := by decide +kernel
lemma j337_3 : (r337.drop 4).all (f337 9) = true := by decide +kernel
lemma s337 : SubRefuteFrom 460175067 (inpA 4094) 9 :=
  pS 54601344 405573723 0xffffffffffffffffffffffff 0x820820820820 0x9659638a28a2 L337 (by decide +kernel) (bc s196 (bc s197 (bc s198 (bc s291 (bc (oF 4094 s153) (bc s64 (bc s75 (bc s89 ball_nil)))))))) (all_first r337 (f337 9) 1 j337_0 (all_next r337 (f337 9) 1 1 j337_1 (all_next r337 (f337 9) 2 2 j337_2 j337_3)))
lemma s338 : SubRefuteFrom 937393600 (inpA 2047) 9 :=
  pS 55649664 881743936 0x7ffffffffffffffffffffffff 0x820820820 0x9648e28a2 [(664537536,7),(869010624,7),(920346624,7),(352408896,6),(10119552,5),(872631552,4)] (by decide +kernel) (bc s201 (bc s205 (bc s207 (bc (oF 2047 s150) (bc s121 (bc s98 ball_nil)))))) (by decide +kernel)
lemma s339 : SubRefuteFrom 1005567680 (inpA 4093) 9 :=
  pS 54601344 950966336 0xffffffffffffffffffffffff 0x820820 0x9228a0 [(460175040,9),(869010624,7),(956538432,7),(11451072,5)] (by decide +kernel) (bc s313 (bc s204 (bc s208 (bc s190 ball_nil)))) (by decide +kernel)
lemma s340 : SubRefuteFrom 1056698240 (inpA 2047) 9 :=
  pS 38872960 1017825280 0x7ffffffffffffffffffffffff 0x820820820 0x9648a28a2 [(12249984,7),(920346624,7),(988286592,7),(1022611200,7),(852172800,5),(872631552,4)] (by decide +kernel) (bc s192 (bc s207 (bc s210 (bc s297 (bc s129 (bc s98 ball_nil)))))) (by decide +kernel)
lemma s341 : SubRefuteFrom 25082033623 (inpA 4094) 9 :=
  pS 6492857728 18589175895 0x7ffffffffffffffffffffffff 0x20820820820 0x24923861861 [(7633662407,8),(23991510422,8),(25081939415,8),(25082032151,8),(352408896,6),(318844947,5),(23622410262,5)] (by decide +kernel) (bc s279 (bc s281 (bc s307 (bc s308 (bc (oF 4094 s150) (bc s125 (bc s132 ball_nil))))))) (by decide +kernel)
lemma s342 : SubRefuteFrom 29444126427 (inpA 4094) 9 :=
  pS 10787825280 18656301147 0x7ffffffffffffffffffffffff 0x820820820820 0x924923861861 [(20719940819,8),(28353603226,8),(29444015835,8),(29444124699,8),(419534400,6),(184550091,5),(318844947,5),(27917393946,5)] (by decide +kernel) (bc s280 (bc s282 (bc s309 (bc s310 (bc (oF 4094 s153) (bc s123 (bc s125 (bc s134 ball_nil)))))))) (by decide +kernel)
lemma s343 : SubRefuteFrom 29451202587 (inpA 4094) 9 :=
  pS 10792017920 18659184667 0x7ffffffffffffffffffffff 0x820820820 0x9238e28a2 [(323825683,7),(11995754507,7),(27924209690,7),(20724842496,6),(28360310784,6),(11995709451,5)] (by decide +kernel) (bc s198 (bc s213 (bc s221 (bc (oF 4094 s156) (bc (oF 4094 s162) (bc s131 ball_nil)))))) (by decide +kernel)
abbrev L344 : List (ℕ × ℕ) := [(23628177430,7),(14380470,7),(57982283190,7),(57996217782,7),(5857302,5),(23622410262,5),(23628087318,5),(158118,4),(216372,4),(9963942,4),(13110450,4),(13312050,4),(13844532,4),(40802344998,4),(40812150822,4),(53687094450,4),(53687296050,4),(55834578228,4),(55848206388,4)]
abbrev f344 (k : ℕ) (s : St) : Bool := !noptF 57996438966 6447768960 51548670006 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 k s.ls s.pz s.ws
abbrev r344 : List St := ((mkInpwA 57996438966 6447768960 L344 (inpA 4094)).sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 0x259659659659659659649248a28a2 9)).map (fun l => ⟨0, Nat.sub 0x259659659659659659649248a28a2 (sumC l), l⟩)
abbrev k344_0 : List St := (r344.take 1).flatMap (kidsL 57996438966 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 8)
lemma j344_0_g : (r344.take 1).all (fun s => !isGoalW 6447768960 s.ws) = true := by decide +kernel
lemma j344_0_0 : (k344_0.take 9).all (f344 8) = true := by decide +kernel
lemma j344_0_1 : ((k344_0.drop 9).take 12).all (f344 8) = true := by decide +kernel
lemma j344_0_2 : ((k344_0.drop 21).take 6).all (f344 8) = true := by decide +kernel
lemma j344_0_3 : ((k344_0.drop 27).take 1).all (f344 8) = true := by decide +kernel
lemma j344_0_4 : ((k344_0.drop 28).take 7).all (f344 8) = true := by decide +kernel
lemma j344_0_5 : (k344_0.drop 35).all (f344 8) = true := by decide +kernel
lemma j344_0 : (r344.take 1).all (f344 9) = true :=
  expand_refute 57996438966 6447768960 51548670006 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 6 (r344.take 1) j344_0_g (all_first k344_0 (f344 8) 9 j344_0_0 (all_next k344_0 (f344 8) 9 12 j344_0_1 (all_next k344_0 (f344 8) 21 6 j344_0_2 (all_next k344_0 (f344 8) 27 1 j344_0_3 (all_next k344_0 (f344 8) 28 7 j344_0_4 j344_0_5)))))
lemma j344_1 : ((r344.drop 1).take 3).all (f344 9) = true := by decide +kernel
abbrev k344_2 : List St := (r344.drop 4).flatMap (kidsL 57996438966 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 8)
lemma j344_2_g : (r344.drop 4).all (fun s => !isGoalW 6447768960 s.ws) = true := by decide +kernel
lemma j344_2_0 : (k344_2.take 17).all (f344 8) = true := by decide +kernel
lemma j344_2_1 : ((k344_2.drop 17).take 17).all (f344 8) = true := by decide +kernel
lemma j344_2_2 : (k344_2.drop 34).all (f344 8) = true := by decide +kernel
lemma j344_2 : (r344.drop 4).all (f344 9) = true :=
  expand_refute 57996438966 6447768960 51548670006 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 6 (r344.drop 4) j344_2_g (all_first k344_2 (f344 8) 17 j344_2_0 (all_next k344_2 (f344 8) 17 17 j344_2_1 j344_2_2))
lemma s344 : SubRefuteFrom 57996438966 (inpA 4094) 9 :=
  pS 6447768960 51548670006 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820 0x259659659659659659649248a28a2 L344 (by decide +kernel) (bc s217 (bc s292 (bc s299 (bc s300 (bc s120 (bc s132 (bc s133 (bc s65 (bc s69 (bc s76 (bc s80 (bc s82 (bc s84 (bc s102 (bc s104 (bc s111 (bc s112 (bc s113 (bc s115 ball_nil))))))))))))))))))) (all_first r344 (f344 9) 1 j344_0 (all_next r344 (f344 9) 1 3 j344_1 j344_2))
lemma s345 : SubRefuteFrom 59992968640 (inpA 2047) 9 :=
  pS 6498026880 53494941760 0x7ffffffffffffffffffffffff 0x820820820 0x9648e28a2 [(869010624,7),(42540466176,7),(58902183936,7),(22900901184,6),(53700201600,5),(56706993408,4)] (by decide +kernel) (bc s205 (bc s226 (bc s234 (bc (oF 2047 s157) (bc s138 (bc s117 ball_nil)))))) (by decide +kernel)
lemma s346 : SubRefuteFrom 63265549952 (inpA 4093) 9 :=
  pS 10775242368 52490307584 0x7ffffffffffffffffffffffff 0x20820820 0x24861860 [(28360418944,9),(988524160,8),(62292471424,8),(63265312384,8),(60129775104,5)] (by decide +kernel) (bc s283 (bc s306 (bc s311 (bc s312 (bc s142 ball_nil))))) (by decide +kernel)
lemma s347 : SubRefuteFrom 66588503936 (inpA 2047) 9 :=
  pS 15037704064 51550799872 0x7ffffffffffffffffffffffff 0x820820820 0x9249248a2 [(12249984,7),(57996435456,7),(53700201600,5),(55834791168,5),(60129775104,5),(60144225792,5)] (by decide +kernel) (bc s192 (bc s232 (bc s138 (bc s140 (bc s143 (bc s145 ball_nil)))))) (by decide +kernel)
lemma s348 : SubRefuteFrom 67628437376 (inpA 2047) 9 :=
  pS 15071184768 52557252608 0xfffffffffffffffffffffffff 0x20820820820 0x259248a28a2 [(783813504,7),(988286592,7),(58902183936,7),(65446874880,7),(53700201600,5),(60144225792,5),(56706993408,4)] (by decide +kernel) (bc s203 (bc s210 (bc s234 (bc s305 (bc s138 (bc s145 (bc s117 ball_nil))))))) (by decide +kernel)
abbrev L349 : List (ℕ × ℕ) := [(28360418944,9),(460175040,9),(29444126400,9),(29451093696,9),(27269531200,8),(27924211328,7),(184550080,5),(318768320,5),(150995520,4),(285213760,4)]
abbrev f349 (k : ℕ) (s : St) : Bool := !noptF 29451204288 10792019584 18659184704 0xfffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev r349 : List St := ((mkInpwA 29451204288 10792019584 L349 (inpA 4093)).sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820 0x9a69658e2861861 10)).map (fun l => ⟨0, Nat.sub 0x9a69658e2861861 (sumC l), l⟩)
lemma j349_0 : (r349.take 2).all (f349 10) = true := by decide +kernel
lemma j349_1 : ((r349.drop 2).take 1).all (f349 10) = true := by decide +kernel
lemma j349_2 : ((r349.drop 3).take 1).all (f349 10) = true := by decide +kernel
lemma j349_3 : (r349.drop 4).all (f349 10) = true := by decide +kernel
lemma s349 : SubRefuteFrom 29451204288 (inpA 4093) 10 :=
  pS 10792019584 18659184704 0xfffffffffffffffffffffffff 0x820820820820820 0x9a69658e2861861 L349 (by decide +kernel) (bc s283 (bc s313 (bc s314 (bc s315 (bc s245 (bc s222 (bc s56 (bc s57 (bc s13 (bc s14 ball_nil)))))))))) (all_first r349 (f349 10) 2 j349_0 (all_next r349 (f349 10) 2 1 j349_1 (all_next r349 (f349 10) 3 1 j349_2 j349_3)))
lemma s350 : SubRefuteFrom 33814343680 (inpA 4079) 10 :=
  pS 15088033792 18726309888 0x7ffffffffffffffffffffffff 0x20 0x20 [(33814216704,10)] (by decide +kernel) (bc s286 ball_nil) (by decide +kernel)
abbrev L351 : List (ℕ × ℕ) := [(29451202560,9),(31632773120,9),(32723558400,9),(32220241920,8),(460173312,7),(14180155392,6),(9814671360,4),(25769902080,4),(25776095232,4)]
abbrev f351 (k : ℕ) (s : St) : Bool := !noptF 33814343680 15088033792 18726309888 0x7ffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev r351 : List St := ((mkInpwA 33814343680 15088033792 L351 (inpA 3583)).sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820820 0x269a69238a1861 10)).map (fun l => ⟨0, Nat.sub 0x269a69238a1861 (sumC l), l⟩)
lemma j351_0 : (r351.take 2).all (f351 10) = true := by decide +kernel
lemma j351_1 : ((r351.drop 2).take 1).all (f351 10) = true := by decide +kernel
lemma j351_2 : ((r351.drop 3).take 1).all (f351 10) = true := by decide +kernel
lemma j351_3 : (r351.drop 4).all (f351 10) = true := by decide +kernel
lemma s351 : SubRefuteFrom 33814343680 (inpA 3583) 10 :=
  pS 15088033792 18726309888 0x7ffffffffffffffffffffffff 0x20820820820820 0x269a69238a1861 L351 (by decide +kernel) (bc s316 (bc s317 (bc s318 (bc s246 (bc s200 (bc s155 (bc s31 (bc s44 (bc s48 ball_nil))))))))) (all_first r351 (f351 10) 2 j351_0 (all_next r351 (f351 10) 2 1 j351_1 (all_next r351 (f351 10) 3 1 j351_2 j351_3)))
lemma s352 : SubRefuteFrom 59993190400 (inpA 4079) 10 :=
  pS 6498099200 53495091200 0xffffffffffffffffffffffff 0x820820820820 0x9a69638e28a1 [(22906490880,9),(869216256,8),(42540466176,8),(57797726208,7),(58902183936,7),(7633633280,5),(102236160,4),(306708480,4)] (by decide +kernel) (bc s255 (bc s240 (bc s247 (bc s230 (bc s233 (bc s59 (bc s9 (bc s23 ball_nil)))))))) (by decide +kernel)
abbrev L353 : List (ℕ × ℕ) := [(460175067,10),(29444126427,10),(29451202587,10),(28998219483,9),(29444015835,8),(184595147,7),(323749075,7),(20719862995,7),(27924209690,7),(28353601562,7),(419534400,6),(27262977600,6),(28360310784,6),(184550091,5),(11995709451,5),(45771,4),(6555225,4)]
abbrev f353 (k : ℕ) (s : St) : Bool := !noptF 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 k s.ls s.pz s.ws
abbrev r353 : List St := ((mkInpwA 29451204315 10792019584 L353 (inpA 4094)).sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x279e69a59659249249238a1861 11)).map (fun l => ⟨0, Nat.sub 0x279e69a59659249249238a1861 (sumC l), l⟩)
abbrev k353_0 : List St := (r353.take 4).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10)
lemma j353_0_g : (r353.take 4).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_0_0 : (k353_0.take 8).all (f353 10) = true := by decide +kernel
lemma j353_0_1 : ((k353_0.drop 8).take 13).all (f353 10) = true := by decide +kernel
lemma j353_0_2 : ((k353_0.drop 21).take 19).all (f353 10) = true := by decide +kernel
lemma j353_0_3 : ((k353_0.drop 40).take 2).all (f353 10) = true := by decide +kernel
lemma j353_0_4 : ((k353_0.drop 42).take 6).all (f353 10) = true := by decide +kernel
lemma j353_0_5 : ((k353_0.drop 48).take 2).all (f353 10) = true := by decide +kernel
lemma j353_0_6 : ((k353_0.drop 50).take 5).all (f353 10) = true := by decide +kernel
lemma j353_0_7 : ((k353_0.drop 55).take 2).all (f353 10) = true := by decide +kernel
lemma j353_0_8 : ((k353_0.drop 57).take 11).all (f353 10) = true := by decide +kernel
lemma j353_0_9 : ((k353_0.drop 68).take 16).all (f353 10) = true := by decide +kernel
lemma j353_0_10 : ((k353_0.drop 84).take 11).all (f353 10) = true := by decide +kernel
lemma j353_0_11 : ((k353_0.drop 95).take 7).all (f353 10) = true := by decide +kernel
lemma j353_0_12 : ((k353_0.drop 102).take 21).all (f353 10) = true := by decide +kernel
lemma j353_0_13 : ((k353_0.drop 123).take 3).all (f353 10) = true := by decide +kernel
lemma j353_0_14 : ((k353_0.drop 126).take 9).all (f353 10) = true := by decide +kernel
lemma j353_0_15 : ((k353_0.drop 135).take 2).all (f353 10) = true := by decide +kernel
lemma j353_0_16 : ((k353_0.drop 137).take 9).all (f353 10) = true := by decide +kernel
lemma j353_0_17 : (k353_0.drop 146).all (f353 10) = true := by decide +kernel
lemma j353_0 : (r353.take 4).all (f353 11) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 8 (r353.take 4) j353_0_g (all_first k353_0 (f353 10) 8 j353_0_0 (all_next k353_0 (f353 10) 8 13 j353_0_1 (all_next k353_0 (f353 10) 21 19 j353_0_2 (all_next k353_0 (f353 10) 40 2 j353_0_3 (all_next k353_0 (f353 10) 42 6 j353_0_4 (all_next k353_0 (f353 10) 48 2 j353_0_5 (all_next k353_0 (f353 10) 50 5 j353_0_6 (all_next k353_0 (f353 10) 55 2 j353_0_7 (all_next k353_0 (f353 10) 57 11 j353_0_8 (all_next k353_0 (f353 10) 68 16 j353_0_9 (all_next k353_0 (f353 10) 84 11 j353_0_10 (all_next k353_0 (f353 10) 95 7 j353_0_11 (all_next k353_0 (f353 10) 102 21 j353_0_12 (all_next k353_0 (f353 10) 123 3 j353_0_13 (all_next k353_0 (f353 10) 126 9 j353_0_14 (all_next k353_0 (f353 10) 135 2 j353_0_15 (all_next k353_0 (f353 10) 137 9 j353_0_16 j353_0_17)))))))))))))))))
abbrev k353_1 : List St := (r353.drop 4).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10)
lemma j353_1_g : (r353.drop 4).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_0 : (k353_1.take 2).all (f353 10) = true := by decide +kernel
abbrev k353_1_1 : List St := ((k353_1.drop 2).take 1).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9)
lemma j353_1_1_g : ((k353_1.drop 2).take 1).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_1_0 : (k353_1_1.take 2).all (f353 9) = true := by decide +kernel
lemma j353_1_1_1 : ((k353_1_1.drop 2).take 4).all (f353 9) = true := by decide +kernel
lemma j353_1_1_2 : ((k353_1_1.drop 6).take 10).all (f353 9) = true := by decide +kernel
lemma j353_1_1_3 : ((k353_1_1.drop 16).take 5).all (f353 9) = true := by decide +kernel
lemma j353_1_1_4 : ((k353_1_1.drop 21).take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_1_5 : (k353_1_1.drop 30).all (f353 9) = true := by decide +kernel
lemma j353_1_1 : ((k353_1.drop 2).take 1).all (f353 10) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 7 ((k353_1.drop 2).take 1) j353_1_1_g (all_first k353_1_1 (f353 9) 2 j353_1_1_0 (all_next k353_1_1 (f353 9) 2 4 j353_1_1_1 (all_next k353_1_1 (f353 9) 6 10 j353_1_1_2 (all_next k353_1_1 (f353 9) 16 5 j353_1_1_3 (all_next k353_1_1 (f353 9) 21 9 j353_1_1_4 j353_1_1_5)))))
lemma j353_1_2 : ((k353_1.drop 3).take 1).all (f353 10) = true := by decide +kernel
abbrev k353_1_3 : List St := ((k353_1.drop 4).take 1).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9)
lemma j353_1_3_g : ((k353_1.drop 4).take 1).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_3_0 : (k353_1_3.take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_3_1 : (k353_1_3.drop 9).all (f353 9) = true := by decide +kernel
lemma j353_1_3 : ((k353_1.drop 4).take 1).all (f353 10) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 7 ((k353_1.drop 4).take 1) j353_1_3_g (all_first k353_1_3 (f353 9) 9 j353_1_3_0 j353_1_3_1)
lemma j353_1_4 : ((k353_1.drop 5).take 2).all (f353 10) = true := by decide +kernel
lemma j353_1_5 : ((k353_1.drop 7).take 2).all (f353 10) = true := by decide +kernel
abbrev k353_1_6 : List St := ((k353_1.drop 9).take 2).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9)
lemma j353_1_6_g : ((k353_1.drop 9).take 2).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_6_0 : (k353_1_6.take 7).all (f353 9) = true := by decide +kernel
lemma j353_1_6_1 : ((k353_1_6.drop 7).take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_6_2 : ((k353_1_6.drop 16).take 12).all (f353 9) = true := by decide +kernel
lemma j353_1_6_3 : ((k353_1_6.drop 28).take 23).all (f353 9) = true := by decide +kernel
lemma j353_1_6_4 : ((k353_1_6.drop 51).take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_6_5 : (k353_1_6.drop 60).all (f353 9) = true := by decide +kernel
lemma j353_1_6 : ((k353_1.drop 9).take 2).all (f353 10) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 7 ((k353_1.drop 9).take 2) j353_1_6_g (all_first k353_1_6 (f353 9) 7 j353_1_6_0 (all_next k353_1_6 (f353 9) 7 9 j353_1_6_1 (all_next k353_1_6 (f353 9) 16 12 j353_1_6_2 (all_next k353_1_6 (f353 9) 28 23 j353_1_6_3 (all_next k353_1_6 (f353 9) 51 9 j353_1_6_4 j353_1_6_5)))))
lemma j353_1_7 : ((k353_1.drop 11).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_8 : ((k353_1.drop 12).take 2).all (f353 10) = true := by decide +kernel
lemma j353_1_9 : ((k353_1.drop 14).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_10 : ((k353_1.drop 15).take 2).all (f353 10) = true := by decide +kernel
lemma j353_1_11 : ((k353_1.drop 17).take 4).all (f353 10) = true := by decide +kernel
abbrev k353_1_12 : List St := ((k353_1.drop 21).take 1).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9)
lemma j353_1_12_g : ((k353_1.drop 21).take 1).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_12_0 : (k353_1_12.take 8).all (f353 9) = true := by decide +kernel
lemma j353_1_12_1 : ((k353_1_12.drop 8).take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_12_2 : ((k353_1_12.drop 17).take 11).all (f353 9) = true := by decide +kernel
lemma j353_1_12_3 : ((k353_1_12.drop 28).take 19).all (f353 9) = true := by decide +kernel
lemma j353_1_12_4 : (k353_1_12.drop 47).all (f353 9) = true := by decide +kernel
lemma j353_1_12 : ((k353_1.drop 21).take 1).all (f353 10) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 7 ((k353_1.drop 21).take 1) j353_1_12_g (all_first k353_1_12 (f353 9) 8 j353_1_12_0 (all_next k353_1_12 (f353 9) 8 9 j353_1_12_1 (all_next k353_1_12 (f353 9) 17 11 j353_1_12_2 (all_next k353_1_12 (f353 9) 28 19 j353_1_12_3 j353_1_12_4))))
lemma j353_1_13 : ((k353_1.drop 22).take 1).all (f353 10) = true := by decide +kernel
abbrev k353_1_14 : List St := ((k353_1.drop 23).take 2).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9)
lemma j353_1_14_g : ((k353_1.drop 23).take 2).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_14_0 : (k353_1_14.take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_14_1 : ((k353_1_14.drop 9).take 19).all (f353 9) = true := by decide +kernel
lemma j353_1_14_2 : ((k353_1_14.drop 28).take 20).all (f353 9) = true := by decide +kernel
lemma j353_1_14_3 : ((k353_1_14.drop 48).take 6).all (f353 9) = true := by decide +kernel
lemma j353_1_14_4 : ((k353_1_14.drop 54).take 8).all (f353 9) = true := by decide +kernel
lemma j353_1_14_5 : ((k353_1_14.drop 62).take 12).all (f353 9) = true := by decide +kernel
lemma j353_1_14_6 : ((k353_1_14.drop 74).take 9).all (f353 9) = true := by decide +kernel
lemma j353_1_14_7 : (k353_1_14.drop 83).all (f353 9) = true := by decide +kernel
lemma j353_1_14 : ((k353_1.drop 23).take 2).all (f353 10) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 7 ((k353_1.drop 23).take 2) j353_1_14_g (all_first k353_1_14 (f353 9) 9 j353_1_14_0 (all_next k353_1_14 (f353 9) 9 19 j353_1_14_1 (all_next k353_1_14 (f353 9) 28 20 j353_1_14_2 (all_next k353_1_14 (f353 9) 48 6 j353_1_14_3 (all_next k353_1_14 (f353 9) 54 8 j353_1_14_4 (all_next k353_1_14 (f353 9) 62 12 j353_1_14_5 (all_next k353_1_14 (f353 9) 74 9 j353_1_14_6 j353_1_14_7)))))))
lemma j353_1_15 : ((k353_1.drop 25).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_16 : ((k353_1.drop 26).take 4).all (f353 10) = true := by decide +kernel
lemma j353_1_17 : ((k353_1.drop 30).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_18 : ((k353_1.drop 31).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_19 : ((k353_1.drop 32).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_20 : ((k353_1.drop 33).take 2).all (f353 10) = true := by decide +kernel
lemma j353_1_21 : ((k353_1.drop 35).take 1).all (f353 10) = true := by decide +kernel
lemma j353_1_22 : ((k353_1.drop 36).take 2).all (f353 10) = true := by decide +kernel
lemma j353_1_23 : ((k353_1.drop 38).take 2).all (f353 10) = true := by decide +kernel
lemma j353_1_24 : ((k353_1.drop 40).take 4).all (f353 10) = true := by decide +kernel
abbrev k353_1_25 : List St := ((k353_1.drop 44).take 1).flatMap (kidsL 29451204315 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9)
lemma j353_1_25_g : ((k353_1.drop 44).take 1).all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j353_1_25_0 : (k353_1_25.take 4).all (f353 9) = true := by decide +kernel
lemma j353_1_25_1 : ((k353_1_25.drop 4).take 7).all (f353 9) = true := by decide +kernel
lemma j353_1_25_2 : ((k353_1_25.drop 11).take 16).all (f353 9) = true := by decide +kernel
lemma j353_1_25_3 : (k353_1_25.drop 27).all (f353 9) = true := by decide +kernel
lemma j353_1_25 : ((k353_1.drop 44).take 1).all (f353 10) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 7 ((k353_1.drop 44).take 1) j353_1_25_g (all_first k353_1_25 (f353 9) 4 j353_1_25_0 (all_next k353_1_25 (f353 9) 4 7 j353_1_25_1 (all_next k353_1_25 (f353 9) 11 16 j353_1_25_2 j353_1_25_3)))
lemma j353_1_26 : ((k353_1.drop 45).take 7).all (f353 10) = true := by decide +kernel
lemma j353_1_27 : ((k353_1.drop 52).take 5).all (f353 10) = true := by decide +kernel
lemma j353_1_28 : (k353_1.drop 57).all (f353 10) = true := by decide +kernel
lemma j353_1 : (r353.drop 4).all (f353 11) = true :=
  expand_refute 29451204315 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 8 (r353.drop 4) j353_1_g (all_first k353_1 (f353 10) 2 j353_1_0 (all_next k353_1 (f353 10) 2 1 j353_1_1 (all_next k353_1 (f353 10) 3 1 j353_1_2 (all_next k353_1 (f353 10) 4 1 j353_1_3 (all_next k353_1 (f353 10) 5 2 j353_1_4 (all_next k353_1 (f353 10) 7 2 j353_1_5 (all_next k353_1 (f353 10) 9 2 j353_1_6 (all_next k353_1 (f353 10) 11 1 j353_1_7 (all_next k353_1 (f353 10) 12 2 j353_1_8 (all_next k353_1 (f353 10) 14 1 j353_1_9 (all_next k353_1 (f353 10) 15 2 j353_1_10 (all_next k353_1 (f353 10) 17 4 j353_1_11 (all_next k353_1 (f353 10) 21 1 j353_1_12 (all_next k353_1 (f353 10) 22 1 j353_1_13 (all_next k353_1 (f353 10) 23 2 j353_1_14 (all_next k353_1 (f353 10) 25 1 j353_1_15 (all_next k353_1 (f353 10) 26 4 j353_1_16 (all_next k353_1 (f353 10) 30 1 j353_1_17 (all_next k353_1 (f353 10) 31 1 j353_1_18 (all_next k353_1 (f353 10) 32 1 j353_1_19 (all_next k353_1 (f353 10) 33 2 j353_1_20 (all_next k353_1 (f353 10) 35 1 j353_1_21 (all_next k353_1 (f353 10) 36 2 j353_1_22 (all_next k353_1 (f353 10) 38 2 j353_1_23 (all_next k353_1 (f353 10) 40 4 j353_1_24 (all_next k353_1 (f353 10) 44 1 j353_1_25 (all_next k353_1 (f353 10) 45 7 j353_1_26 (all_next k353_1 (f353 10) 52 5 j353_1_27 j353_1_28))))))))))))))))))))))))))))
lemma s353 : SubRefuteFrom 29451204315 (inpA 4094) 11 :=
  pS 10792019584 18659184731 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x279e69a59659249249238a1861 L353 (by decide +kernel) (bc s337 (bc s342 (bc s343 (bc s330 (bc s309 (bc s196 (bc s197 (bc s214 (bc s221 (bc s223 (bc (oF 4094 s153) (bc (oF 4094 s161) (bc (oF 4094 s162) (bc s123 (bc s131 (bc s64 (bc s74 ball_nil))))))))))))))))) (all_first r353 (f353 11) 4 j353_0 j353_1)
lemma s354 : SubRefuteFrom 68719472640 (inpA 4079) 11 :=
  pS 15088033792 53631438848 0x7fffffffffffffffffffffffffffffffff 0x820 0x820 [(33814343680,11),(59993190400,11)] (by decide +kernel) (bc s350 (bc s352 ball_nil)) (by decide +kernel)
abbrev L355 : List (ℕ × ℕ) := [(1056698240,10),(16510910,9),(920350134,9),(12249984,7),(783813504,7),(920346624,7),(988286592,7),(14380470,7),(15445690,7),(15978300,7),(973319866,7),(158118,4),(174762,4),(216372,4),(233016,4),(9963942,4),(11537196,4),(13110450,4),(13312050,4),(13844532,4),(14683704,4),(637536678,4),(704645802,4),(838864050,4),(839065650,4)]
abbrev f355 (k : ℕ) (s : St) : Bool := !noptF 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev r355 : List St := ((mkInpwA 1056698302 38872960 L355 (inpA 2047)).sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 0x269a69a69a69a69a69a69a38e38e38e38e1860 10)).map (fun l => ⟨0, Nat.sub 0x269a69a69a69a69a69a69a38e38e38e38e1860 (sumC l), l⟩)
abbrev k355_0 : List St := r355.flatMap (kidsL 1056698302 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 9)
lemma j355_0_g : r355.all (fun s => !isGoalW 38872960 s.ws) = true := by decide +kernel
abbrev k355_0_0 : List St := (k355_0.take 1).flatMap (kidsL 1056698302 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 8)
lemma j355_0_0_g : (k355_0.take 1).all (fun s => !isGoalW 38872960 s.ws) = true := by decide +kernel
lemma j355_0_0_0 : (k355_0_0.take 9).all (f355 8) = true := by decide +kernel
lemma j355_0_0_1 : ((k355_0_0.drop 9).take 2).all (f355 8) = true := by decide +kernel
lemma j355_0_0_2 : ((k355_0_0.drop 11).take 2).all (f355 8) = true := by decide +kernel
lemma j355_0_0_3 : ((k355_0_0.drop 13).take 12).all (f355 8) = true := by decide +kernel
lemma j355_0_0_4 : (k355_0_0.drop 25).all (f355 8) = true := by decide +kernel
lemma j355_0_0 : (k355_0.take 1).all (f355 9) = true :=
  expand_refute 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 6 (k355_0.take 1) j355_0_0_g (all_first k355_0_0 (f355 8) 9 j355_0_0_0 (all_next k355_0_0 (f355 8) 9 2 j355_0_0_1 (all_next k355_0_0 (f355 8) 11 2 j355_0_0_2 (all_next k355_0_0 (f355 8) 13 12 j355_0_0_3 j355_0_0_4))))
lemma j355_0_1 : ((k355_0.drop 1).take 1).all (f355 9) = true := by decide +kernel
lemma j355_0_2 : ((k355_0.drop 2).take 1).all (f355 9) = true := by decide +kernel
abbrev k355_0_3 : List St := ((k355_0.drop 3).take 1).flatMap (kidsL 1056698302 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 8)
lemma j355_0_3_g : ((k355_0.drop 3).take 1).all (fun s => !isGoalW 38872960 s.ws) = true := by decide +kernel
lemma j355_0_3_0 : (k355_0_3.take 9).all (f355 8) = true := by decide +kernel
lemma j355_0_3_1 : ((k355_0_3.drop 9).take 12).all (f355 8) = true := by decide +kernel
lemma j355_0_3_2 : (k355_0_3.drop 21).all (f355 8) = true := by decide +kernel
lemma j355_0_3 : ((k355_0.drop 3).take 1).all (f355 9) = true :=
  expand_refute 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 6 ((k355_0.drop 3).take 1) j355_0_3_g (all_first k355_0_3 (f355 8) 9 j355_0_3_0 (all_next k355_0_3 (f355 8) 9 12 j355_0_3_1 j355_0_3_2))
lemma j355_0_4 : ((k355_0.drop 4).take 3).all (f355 9) = true := by decide +kernel
abbrev k355_0_5 : List St := ((k355_0.drop 7).take 1).flatMap (kidsL 1056698302 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 8)
lemma j355_0_5_g : ((k355_0.drop 7).take 1).all (fun s => !isGoalW 38872960 s.ws) = true := by decide +kernel
lemma j355_0_5_0 : (k355_0_5.take 9).all (f355 8) = true := by decide +kernel
lemma j355_0_5_1 : ((k355_0_5.drop 9).take 19).all (f355 8) = true := by decide +kernel
lemma j355_0_5_2 : (k355_0_5.drop 28).all (f355 8) = true := by decide +kernel
lemma j355_0_5 : ((k355_0.drop 7).take 1).all (f355 9) = true :=
  expand_refute 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 6 ((k355_0.drop 7).take 1) j355_0_5_g (all_first k355_0_5 (f355 8) 9 j355_0_5_0 (all_next k355_0_5 (f355 8) 9 19 j355_0_5_1 j355_0_5_2))
lemma j355_0_6 : ((k355_0.drop 8).take 6).all (f355 9) = true := by decide +kernel
lemma j355_0_7 : ((k355_0.drop 14).take 1).all (f355 9) = true := by decide +kernel
lemma j355_0_8 : ((k355_0.drop 15).take 1).all (f355 9) = true := by decide +kernel
lemma j355_0_9 : ((k355_0.drop 16).take 2).all (f355 9) = true := by decide +kernel
lemma j355_0_10 : ((k355_0.drop 18).take 3).all (f355 9) = true := by decide +kernel
abbrev k355_0_11 : List St := ((k355_0.drop 21).take 1).flatMap (kidsL 1056698302 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 8)
lemma j355_0_11_g : ((k355_0.drop 21).take 1).all (fun s => !isGoalW 38872960 s.ws) = true := by decide +kernel
lemma j355_0_11_0 : (k355_0_11.take 1).all (f355 8) = true := by decide +kernel
lemma j355_0_11_1 : ((k355_0_11.drop 1).take 7).all (f355 8) = true := by decide +kernel
lemma j355_0_11_2 : ((k355_0_11.drop 8).take 3).all (f355 8) = true := by decide +kernel
lemma j355_0_11_3 : (k355_0_11.drop 11).all (f355 8) = true := by decide +kernel
lemma j355_0_11 : ((k355_0.drop 21).take 1).all (f355 9) = true :=
  expand_refute 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 6 ((k355_0.drop 21).take 1) j355_0_11_g (all_first k355_0_11 (f355 8) 1 j355_0_11_0 (all_next k355_0_11 (f355 8) 1 7 j355_0_11_1 (all_next k355_0_11 (f355 8) 8 3 j355_0_11_2 j355_0_11_3)))
lemma j355_0_12 : ((k355_0.drop 22).take 1).all (f355 9) = true := by decide +kernel
abbrev k355_0_13 : List St := ((k355_0.drop 23).take 1).flatMap (kidsL 1056698302 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 8)
lemma j355_0_13_g : ((k355_0.drop 23).take 1).all (fun s => !isGoalW 38872960 s.ws) = true := by decide +kernel
lemma j355_0_13_0 : (k355_0_13.take 8).all (f355 8) = true := by decide +kernel
lemma j355_0_13_1 : ((k355_0_13.drop 8).take 10).all (f355 8) = true := by decide +kernel
lemma j355_0_13_2 : (k355_0_13.drop 18).all (f355 8) = true := by decide +kernel
lemma j355_0_13 : ((k355_0.drop 23).take 1).all (f355 9) = true :=
  expand_refute 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 6 ((k355_0.drop 23).take 1) j355_0_13_g (all_first k355_0_13 (f355 8) 8 j355_0_13_0 (all_next k355_0_13 (f355 8) 8 10 j355_0_13_1 j355_0_13_2))
lemma j355_0_14 : ((k355_0.drop 24).take 2).all (f355 9) = true := by decide +kernel
lemma j355_0_15 : ((k355_0.drop 26).take 9).all (f355 9) = true := by decide +kernel
lemma j355_0_16 : ((k355_0.drop 35).take 5).all (f355 9) = true := by decide +kernel
lemma j355_0_17 : (k355_0.drop 40).all (f355 9) = true := by decide +kernel
lemma j355_0 : r355.all (f355 10) = true :=
  expand_refute 1056698302 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 7 r355 j355_0_g (all_first k355_0 (f355 9) 1 j355_0_0 (all_next k355_0 (f355 9) 1 1 j355_0_1 (all_next k355_0 (f355 9) 2 1 j355_0_2 (all_next k355_0 (f355 9) 3 1 j355_0_3 (all_next k355_0 (f355 9) 4 3 j355_0_4 (all_next k355_0 (f355 9) 7 1 j355_0_5 (all_next k355_0 (f355 9) 8 6 j355_0_6 (all_next k355_0 (f355 9) 14 1 j355_0_7 (all_next k355_0 (f355 9) 15 1 j355_0_8 (all_next k355_0 (f355 9) 16 2 j355_0_9 (all_next k355_0 (f355 9) 18 3 j355_0_10 (all_next k355_0 (f355 9) 21 1 j355_0_11 (all_next k355_0 (f355 9) 22 1 j355_0_12 (all_next k355_0 (f355 9) 23 1 j355_0_13 (all_next k355_0 (f355 9) 24 2 j355_0_14 (all_next k355_0 (f355 9) 26 9 j355_0_15 (all_next k355_0 (f355 9) 35 5 j355_0_16 j355_0_17)))))))))))))))))
lemma s355 : SubRefuteFrom 1056698302 (inpA 2047) 10 :=
  pS 38872960 1017825342 0xffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 0x269a69a69a69a69a69a69a38e38e38e38e1860 L355 (by decide +kernel) (bc s340 (bc s328 (bc s329 (bc s192 (bc s203 (bc s207 (bc s210 (bc s293 (bc s294 (bc s295 (bc s296 (bc s66 (bc s67 (bc s70 (bc s72 (bc s77 (bc s79 (bc s81 (bc s83 (bc s85 (bc s88 (bc s93 (bc s95 (bc s96 (bc s97 ball_nil))))))))))))))))))))))))) j355_0
abbrev L356 : List (ℕ × ℕ) := [(869216256,7),(988286592,7),(62292467712,7),(60129775104,5),(11184768,4),(45108338688,4)]
abbrev f356 (k : ℕ) (s : St) : Bool := !noptF 64356335296 10792019584 53564315712 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev r356 : List St := ((mkInpwA 64356335296 10792019584 L356 (inpA 2047)).sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x9a69638e3 10)).map (fun l => ⟨0, Nat.sub 0x9a69638e3 (sumC l), l⟩)
lemma j356_0 : (r356.take 5).all (f356 10) = true := by decide +kernel
lemma j356_1 : (r356.drop 5).all (f356 10) = true := by decide +kernel
lemma s356 : SubRefuteFrom 64356335296 (inpA 2047) 10 :=
  pS 10792019584 53564315712 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x9a69638e3 L356 (by decide +kernel) (bc s206 (bc s210 (bc s236 (bc s143 (bc s78 (bc s108 ball_nil)))))) (all_first r356 (f356 10) 5 j356_0 j356_1)
abbrev L357 : List (ℕ × ℕ) := [(66537656128,9),(62174764608,8),(64440483840,7),(221512512,6),(357912576,6),(419534400,6),(22906404864,6),(27262977600,6),(55834791168,5),(55848419328,5),(60129775104,5),(60144225792,5)]
abbrev f357 (k : ℕ) (s : St) : Bool := !noptF 66537905984 12906989312 53630916672 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev r357 : List St := ((mkInpwA 66537905984 12906989312 L357 (inpA 2047)).sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x9659659249249238a1 10)).map (fun l => ⟨0, Nat.sub 0x9659659249249238a1 (sumC l), l⟩)
lemma j357_0 : (r357.take 3).all (f357 10) = true := by decide +kernel
lemma j357_1 : ((r357.drop 3).take 2).all (f357 10) = true := by decide +kernel
lemma j357_2 : (r357.drop 5).all (f357 10) = true := by decide +kernel
lemma s357 : SubRefuteFrom 66537905984 (inpA 2047) 10 :=
  pS 12906989312 53630916672 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x9659659249249238a1 L357 (by decide +kernel) (bc s336 (bc s327 (bc s237 (bc (oF 2047 s147) (bc (oF 2047 s151) (bc (oF 2047 s153) (bc (oF 2047 s158) (bc (oF 2047 s161) (bc s140 (bc s141 (bc s143 (bc s145 ball_nil)))))))))))) (all_first r357 (f357 10) 3 j357_0 (all_next r357 (f357 10) 3 2 j357_1 j357_2))
abbrev L358 : List (ℕ × ℕ) := [(29451204288,11),(1005567680,10),(63265549952,10),(62159822400,9),(62174531136,9),(988524160,8),(62292471424,8),(63265312384,8),(732695232,7),(869010624,7),(53700201600,5),(60129775104,5),(11451072,5)]
abbrev f358 (k : ℕ) (s : St) : Bool := !noptF 64356335296 10792019584 53564315712 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev r358 : List St := ((mkInpwA 64356335296 10792019584 L358 (inpA 4093)).sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x269a69248e38e28a1860 11)).map (fun l => ⟨0, Nat.sub 0x269a69248e38e28a1860 (sumC l), l⟩)
abbrev k358_0 : List St := r358.flatMap (kidsL 64356335296 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 10)
lemma j358_0_g : r358.all (fun s => !isGoalW 10792019584 s.ws) = true := by decide +kernel
lemma j358_0_0 : (k358_0.take 4).all (f358 10) = true := by decide +kernel
lemma j358_0_1 : ((k358_0.drop 4).take 11).all (f358 10) = true := by decide +kernel
lemma j358_0_2 : (k358_0.drop 15).all (f358 10) = true := by decide +kernel
lemma j358_0 : r358.all (f358 11) = true :=
  expand_refute 64356335296 10792019584 53564315712 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 8 r358 j358_0_g (all_first k358_0 (f358 10) 4 j358_0_0 (all_next k358_0 (f358 10) 4 11 j358_0_1 j358_0_2))
lemma s358 : SubRefuteFrom 64356335296 (inpA 4093) 11 :=
  pS 10792019584 53564315712 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x269a69248e38e28a1860 L358 (by decide +kernel) (bc s349 (bc s339 (bc s346 (bc s319 (bc s320 (bc s306 (bc s311 (bc s312 (bc s202 (bc s204 (bc s137 (bc s142 (bc s190 ball_nil))))))))))))) j358_0
abbrev L359 : List (ℕ × ℕ) := [(64356335296,11),(66537905984,11),(937393600,10),(59992968640,10),(66588503936,10),(67628437376,10),(51266718656,9),(12249984,7),(664537536,7),(783813504,7),(869010624,7),(920346624,7),(42540466176,7),(49404370944,7),(57996435456,7),(58902183936,7),(62292467712,7),(64440483840,7),(119304192,6),(27262977600,6),(10119552,5),(55834791168,5),(60129775104,5)]
abbrev f359 (k : ℕ) (s : St) : Bool := !noptF 68719476672 15088035712 53631440960 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev r359 : List St := ((mkInpwA 68719476672 15088035712 L359 (inpA 2047)).sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 0x279e79a69659659659659659638a28a2861 12)).map (fun l => ⟨0, Nat.sub 0x279e79a69659659659659659638a28a2861 (sumC l), l⟩)
abbrev k359_0 : List St := (r359.take 2).flatMap (kidsL 68719476672 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 11)
lemma j359_0_g : (r359.take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j359_0_0 : (k359_0.take 7).all (f359 11) = true := by decide +kernel
lemma j359_0_1 : ((k359_0.drop 7).take 3).all (f359 11) = true := by decide +kernel
lemma j359_0_2 : ((k359_0.drop 10).take 15).all (f359 11) = true := by decide +kernel
lemma j359_0_3 : ((k359_0.drop 25).take 8).all (f359 11) = true := by decide +kernel
lemma j359_0_4 : (k359_0.drop 33).all (f359 11) = true := by decide +kernel
lemma j359_0 : (r359.take 2).all (f359 12) = true :=
  expand_refute 68719476672 15088035712 53631440960 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 9 (r359.take 2) j359_0_g (all_first k359_0 (f359 11) 7 j359_0_0 (all_next k359_0 (f359 11) 7 3 j359_0_1 (all_next k359_0 (f359 11) 10 15 j359_0_2 (all_next k359_0 (f359 11) 25 8 j359_0_3 j359_0_4))))
lemma j359_1 : ((r359.drop 2).take 1).all (f359 12) = true := by decide +kernel
abbrev k359_2 : List St := ((r359.drop 3).take 1).flatMap (kidsL 68719476672 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 11)
lemma j359_2_g : ((r359.drop 3).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j359_2_0 : (k359_2.take 5).all (f359 11) = true := by decide +kernel
lemma j359_2_1 : ((k359_2.drop 5).take 5).all (f359 11) = true := by decide +kernel
lemma j359_2_2 : ((k359_2.drop 10).take 3).all (f359 11) = true := by decide +kernel
lemma j359_2_3 : ((k359_2.drop 13).take 5).all (f359 11) = true := by decide +kernel
lemma j359_2_4 : (k359_2.drop 18).all (f359 11) = true := by decide +kernel
lemma j359_2 : ((r359.drop 3).take 1).all (f359 12) = true :=
  expand_refute 68719476672 15088035712 53631440960 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 9 ((r359.drop 3).take 1) j359_2_g (all_first k359_2 (f359 11) 5 j359_2_0 (all_next k359_2 (f359 11) 5 5 j359_2_1 (all_next k359_2 (f359 11) 10 3 j359_2_2 (all_next k359_2 (f359 11) 13 5 j359_2_3 j359_2_4))))
lemma j359_3 : ((r359.drop 4).take 1).all (f359 12) = true := by decide +kernel
abbrev k359_4 : List St := (r359.drop 5).flatMap (kidsL 68719476672 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 11)
lemma j359_4_g : (r359.drop 5).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j359_4_0 : (k359_4.take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_1 : ((k359_4.drop 1).take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_2 : ((k359_4.drop 2).take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_3 : ((k359_4.drop 3).take 3).all (f359 11) = true := by decide +kernel
lemma j359_4_4 : ((k359_4.drop 6).take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_5 : ((k359_4.drop 7).take 4).all (f359 11) = true := by decide +kernel
lemma j359_4_6 : ((k359_4.drop 11).take 5).all (f359 11) = true := by decide +kernel
lemma j359_4_7 : ((k359_4.drop 16).take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_8 : ((k359_4.drop 17).take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_9 : ((k359_4.drop 18).take 1).all (f359 11) = true := by decide +kernel
lemma j359_4_10 : ((k359_4.drop 19).take 5).all (f359 11) = true := by decide +kernel
lemma j359_4_11 : (k359_4.drop 24).all (f359 11) = true := by decide +kernel
lemma j359_4 : (r359.drop 5).all (f359 12) = true :=
  expand_refute 68719476672 15088035712 53631440960 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 9 (r359.drop 5) j359_4_g (all_first k359_4 (f359 11) 1 j359_4_0 (all_next k359_4 (f359 11) 1 1 j359_4_1 (all_next k359_4 (f359 11) 2 1 j359_4_2 (all_next k359_4 (f359 11) 3 3 j359_4_3 (all_next k359_4 (f359 11) 6 1 j359_4_4 (all_next k359_4 (f359 11) 7 4 j359_4_5 (all_next k359_4 (f359 11) 11 5 j359_4_6 (all_next k359_4 (f359 11) 16 1 j359_4_7 (all_next k359_4 (f359 11) 17 1 j359_4_8 (all_next k359_4 (f359 11) 18 1 j359_4_9 (all_next k359_4 (f359 11) 19 5 j359_4_10 j359_4_11)))))))))))
lemma s359 : SubRefuteFrom 68719476672 (inpA 2047) 12 :=
  pS 15088035712 53631440960 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 0x279e79a69659659659659659638a28a2861 L359 (by decide +kernel) (bc s356 (bc s357 (bc s338 (bc s345 (bc s347 (bc s348 (bc s331 (bc s192 (bc s201 (bc s203 (bc s205 (bc s207 (bc s226 (bc s227 (bc s232 (bc s234 (bc s236 (bc s237 (bc (oF 2047 s146) (bc (oF 2047 s161) (bc s121 (bc s140 (bc s143 ball_nil))))))))))))))))))))))) (all_first r359 (f359 12) 2 j359_0 (all_next r359 (f359 12) 2 1 j359_1 (all_next r359 (f359 12) 3 1 j359_2 (all_next r359 (f359 12) 4 1 j359_3 j359_4))))
lemma s360 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(66588499968,10)] (by decide +kernel) (bc s290 ball_nil) (by decide +kernel)
lemma s361 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(68719472640,12)] (by decide +kernel) (bc (mN (by decide) s354) ball_nil) (by decide +kernel)
lemma s362 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(58902405120,10)] (by decide +kernel) (bc s326 ball_nil) (by decide +kernel)
lemma s363 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(57996435510,10)] (by decide +kernel) (bc s325 ball_nil) (by decide +kernel)
lemma s364 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(64356335296,12)] (by decide +kernel) (bc (mN (by decide) s358) ball_nil) (by decide +kernel)
abbrev L365 : List (ℕ × ℕ) := [(57996438966,10),(29451204315,12),(1056698302,11),(29451202587,10),(58902187446,9),(63250345658,9),(25082033623,10),(64440487740,9),(62292471482,9),(50175934464,7),(42540466176,7),(28353601562,7),(23991509014,7),(7633661959,7),(20719862995,7),(64440483840,7),(49404370944,7),(920346624,7),(119275975,7),(988286592,7),(783813504,7),(184595147,7),(117469639,7),(12249984,7),(58888031670,7),(64440241980,7),(45801799722,4),(41439723558,4),(38168166435,4),(55848206388,4),(47256174636,4),(45097328682,4),(40802344998,4),(60129545784,4),(55834578228,4),(221512512,6),(587345955,4),(587204835,4),(13844532,4),(233016,4),(174762,4)]
abbrev f365 (k : ℕ) (s : St) : Bool := !noptF 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev r365 : List St := ((mkInpwA 68719476735 15088035712 L365 (inpA 2046)).sublists.filter (fun l => reqIn 68719476735 (inpA 2046) l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 0x29a69a699e9a69a69a69a699a69a69a69a69a69a69a69a69a49239248e2863 13 l)).map (fun l => ⟨0, Nat.sub 0x29a69a699e9a69a69a69a699a69a69a69a69a69a69a69a69a49239248e2863 (sumC l), l⟩)
abbrev k365_0 : List St := r365.flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 12)
lemma j365_0_g : r365.all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
abbrev k365_0_0 : List St := (k365_0.take 4).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_0_g : (k365_0.take 4).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_0 : (k365_0_0.take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_0_1 : ((k365_0_0.drop 5).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_2 : ((k365_0_0.drop 6).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_3 : ((k365_0_0.drop 7).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_4 : List St := ((k365_0_0.drop 8).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_4_g : ((k365_0_0.drop 8).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_4_0 : (k365_0_0_4.take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_0_4_1 : (k365_0_0_4.drop 9).all (f365 10) = true := by decide +kernel
lemma j365_0_0_4 : ((k365_0_0.drop 8).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 8).take 1) j365_0_0_4_g (all_first k365_0_0_4 (f365 10) 9 j365_0_0_4_0 j365_0_0_4_1)
lemma j365_0_0_5 : ((k365_0_0.drop 9).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_6 : ((k365_0_0.drop 10).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_7 : List St := ((k365_0_0.drop 12).take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_7_g : ((k365_0_0.drop 12).take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_7_0 : (k365_0_0_7.take 11).all (f365 10) = true := by decide +kernel
lemma j365_0_0_7_1 : ((k365_0_0_7.drop 11).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_0_7_2 : ((k365_0_0_7.drop 13).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_0_7_3 : ((k365_0_0_7.drop 15).take 20).all (f365 10) = true := by decide +kernel
lemma j365_0_0_7_4 : ((k365_0_0_7.drop 35).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_0_7_5 : (k365_0_0_7.drop 39).all (f365 10) = true := by decide +kernel
lemma j365_0_0_7 : ((k365_0_0.drop 12).take 2).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 12).take 2) j365_0_0_7_g (all_first k365_0_0_7 (f365 10) 11 j365_0_0_7_0 (all_next k365_0_0_7 (f365 10) 11 2 j365_0_0_7_1 (all_next k365_0_0_7 (f365 10) 13 2 j365_0_0_7_2 (all_next k365_0_0_7 (f365 10) 15 20 j365_0_0_7_3 (all_next k365_0_0_7 (f365 10) 35 4 j365_0_0_7_4 j365_0_0_7_5)))))
lemma j365_0_0_8 : ((k365_0_0.drop 14).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_9 : List St := ((k365_0_0.drop 17).take 3).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_9_g : ((k365_0_0.drop 17).take 3).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_9_0 : (k365_0_0_9.take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_1 : ((k365_0_0_9.drop 8).take 13).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_2 : ((k365_0_0_9.drop 21).take 17).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_3 : ((k365_0_0_9.drop 38).take 13).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_4 : ((k365_0_0_9.drop 51).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_5 : ((k365_0_0_9.drop 52).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_6 : ((k365_0_0_9.drop 53).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_7 : ((k365_0_0_9.drop 58).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9_8 : (k365_0_0_9.drop 67).all (f365 10) = true := by decide +kernel
lemma j365_0_0_9 : ((k365_0_0.drop 17).take 3).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 17).take 3) j365_0_0_9_g (all_first k365_0_0_9 (f365 10) 8 j365_0_0_9_0 (all_next k365_0_0_9 (f365 10) 8 13 j365_0_0_9_1 (all_next k365_0_0_9 (f365 10) 21 17 j365_0_0_9_2 (all_next k365_0_0_9 (f365 10) 38 13 j365_0_0_9_3 (all_next k365_0_0_9 (f365 10) 51 1 j365_0_0_9_4 (all_next k365_0_0_9 (f365 10) 52 1 j365_0_0_9_5 (all_next k365_0_0_9 (f365 10) 53 5 j365_0_0_9_6 (all_next k365_0_0_9 (f365 10) 58 9 j365_0_0_9_7 j365_0_0_9_8))))))))
lemma j365_0_0_10 : ((k365_0_0.drop 20).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_11 : List St := ((k365_0_0.drop 21).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_11_g : ((k365_0_0.drop 21).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_11_0 : (k365_0_0_11.take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_0_11_1 : ((k365_0_0_11.drop 3).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_0_11_2 : ((k365_0_0_11.drop 6).take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_0_11_3 : ((k365_0_0_11.drop 13).take 6).all (f365 10) = true := by decide +kernel
lemma j365_0_0_11_4 : (k365_0_0_11.drop 19).all (f365 10) = true := by decide +kernel
lemma j365_0_0_11 : ((k365_0_0.drop 21).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 21).take 1) j365_0_0_11_g (all_first k365_0_0_11 (f365 10) 3 j365_0_0_11_0 (all_next k365_0_0_11 (f365 10) 3 3 j365_0_0_11_1 (all_next k365_0_0_11 (f365 10) 6 7 j365_0_0_11_2 (all_next k365_0_0_11 (f365 10) 13 6 j365_0_0_11_3 j365_0_0_11_4))))
lemma j365_0_0_12 : ((k365_0_0.drop 22).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_13 : ((k365_0_0.drop 23).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_0_14 : ((k365_0_0.drop 25).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_15 : ((k365_0_0.drop 26).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_0_16 : ((k365_0_0.drop 32).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_17 : ((k365_0_0.drop 33).take 13).all (f365 11) = true := by decide +kernel
lemma j365_0_0_18 : ((k365_0_0.drop 46).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_0_19 : ((k365_0_0.drop 51).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_0_20 : ((k365_0_0.drop 55).take 7).all (f365 11) = true := by decide +kernel
lemma j365_0_0_21 : ((k365_0_0.drop 62).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_0_22 : ((k365_0_0.drop 64).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_0_23 : ((k365_0_0.drop 68).take 13).all (f365 11) = true := by decide +kernel
lemma j365_0_0_24 : ((k365_0_0.drop 81).take 14).all (f365 11) = true := by decide +kernel
lemma j365_0_0_25 : ((k365_0_0.drop 95).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_26 : ((k365_0_0.drop 96).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_27 : ((k365_0_0.drop 97).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_28 : ((k365_0_0.drop 98).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_29 : ((k365_0_0.drop 99).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_0_30 : ((k365_0_0.drop 101).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_31 : ((k365_0_0.drop 102).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_0_32 : ((k365_0_0.drop 104).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_33 : ((k365_0_0.drop 105).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_0_34 : ((k365_0_0.drop 108).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_0_35 : ((k365_0_0.drop 111).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_36 : ((k365_0_0.drop 112).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_37 : List St := ((k365_0_0.drop 113).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_37_g : ((k365_0_0.drop 113).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_37_0 : (k365_0_0_37.take 6).all (f365 10) = true := by decide +kernel
lemma j365_0_0_37_1 : (k365_0_0_37.drop 6).all (f365 10) = true := by decide +kernel
lemma j365_0_0_37 : ((k365_0_0.drop 113).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 113).take 1) j365_0_0_37_g (all_first k365_0_0_37 (f365 10) 6 j365_0_0_37_0 j365_0_0_37_1)
lemma j365_0_0_38 : ((k365_0_0.drop 114).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_39 : ((k365_0_0.drop 115).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_40 : ((k365_0_0.drop 116).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_0_41 : ((k365_0_0.drop 119).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_0_42 : ((k365_0_0.drop 124).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_0_43 : ((k365_0_0.drop 130).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_44 : List St := ((k365_0_0.drop 133).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_44_g : ((k365_0_0.drop 133).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_44_0 : (k365_0_0_44.take 12).all (f365 10) = true := by decide +kernel
lemma j365_0_0_44_1 : ((k365_0_0_44.drop 12).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_0_44_2 : (k365_0_0_44.drop 15).all (f365 10) = true := by decide +kernel
lemma j365_0_0_44 : ((k365_0_0.drop 133).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 133).take 1) j365_0_0_44_g (all_first k365_0_0_44 (f365 10) 12 j365_0_0_44_0 (all_next k365_0_0_44 (f365 10) 12 3 j365_0_0_44_1 j365_0_0_44_2))
lemma j365_0_0_45 : ((k365_0_0.drop 134).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_46 : List St := ((k365_0_0.drop 135).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_46_g : ((k365_0_0.drop 135).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_46_0 : (k365_0_0_46.take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_0_46_1 : ((k365_0_0_46.drop 4).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_0_46_2 : ((k365_0_0_46.drop 8).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_0_46_3 : ((k365_0_0_46.drop 9).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_0_46_4 : (k365_0_0_46.drop 13).all (f365 10) = true := by decide +kernel
lemma j365_0_0_46 : ((k365_0_0.drop 135).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 135).take 1) j365_0_0_46_g (all_first k365_0_0_46 (f365 10) 4 j365_0_0_46_0 (all_next k365_0_0_46 (f365 10) 4 4 j365_0_0_46_1 (all_next k365_0_0_46 (f365 10) 8 1 j365_0_0_46_2 (all_next k365_0_0_46 (f365 10) 9 4 j365_0_0_46_3 j365_0_0_46_4))))
lemma j365_0_0_47 : ((k365_0_0.drop 136).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_48 : List St := ((k365_0_0.drop 139).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_48_g : ((k365_0_0.drop 139).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_48_0 : (k365_0_0_48.take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_0_48_1 : ((k365_0_0_48.drop 8).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_0_48_2 : ((k365_0_0_48.drop 12).take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_0_48_3 : (k365_0_0_48.drop 20).all (f365 10) = true := by decide +kernel
lemma j365_0_0_48 : ((k365_0_0.drop 139).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 139).take 1) j365_0_0_48_g (all_first k365_0_0_48 (f365 10) 8 j365_0_0_48_0 (all_next k365_0_0_48 (f365 10) 8 4 j365_0_0_48_1 (all_next k365_0_0_48 (f365 10) 12 8 j365_0_0_48_2 j365_0_0_48_3)))
lemma j365_0_0_49 : ((k365_0_0.drop 140).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_0_50 : ((k365_0_0.drop 144).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_51 : ((k365_0_0.drop 145).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_52 : ((k365_0_0.drop 146).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_53 : ((k365_0_0.drop 147).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_0_54 : List St := ((k365_0_0.drop 150).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_0_54_g : ((k365_0_0.drop 150).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_0_54_0 : (k365_0_0_54.take 12).all (f365 10) = true := by decide +kernel
lemma j365_0_0_54_1 : (k365_0_0_54.drop 12).all (f365 10) = true := by decide +kernel
lemma j365_0_0_54 : ((k365_0_0.drop 150).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_0.drop 150).take 1) j365_0_0_54_g (all_first k365_0_0_54 (f365 10) 12 j365_0_0_54_0 j365_0_0_54_1)
lemma j365_0_0_55 : ((k365_0_0.drop 151).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_0_56 : ((k365_0_0.drop 157).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_0_57 : (k365_0_0.drop 158).all (f365 11) = true := by decide +kernel
lemma j365_0_0 : (k365_0.take 4).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 (k365_0.take 4) j365_0_0_g (all_first k365_0_0 (f365 11) 5 j365_0_0_0 (all_next k365_0_0 (f365 11) 5 1 j365_0_0_1 (all_next k365_0_0 (f365 11) 6 1 j365_0_0_2 (all_next k365_0_0 (f365 11) 7 1 j365_0_0_3 (all_next k365_0_0 (f365 11) 8 1 j365_0_0_4 (all_next k365_0_0 (f365 11) 9 1 j365_0_0_5 (all_next k365_0_0 (f365 11) 10 2 j365_0_0_6 (all_next k365_0_0 (f365 11) 12 2 j365_0_0_7 (all_next k365_0_0 (f365 11) 14 3 j365_0_0_8 (all_next k365_0_0 (f365 11) 17 3 j365_0_0_9 (all_next k365_0_0 (f365 11) 20 1 j365_0_0_10 (all_next k365_0_0 (f365 11) 21 1 j365_0_0_11 (all_next k365_0_0 (f365 11) 22 1 j365_0_0_12 (all_next k365_0_0 (f365 11) 23 2 j365_0_0_13 (all_next k365_0_0 (f365 11) 25 1 j365_0_0_14 (all_next k365_0_0 (f365 11) 26 6 j365_0_0_15 (all_next k365_0_0 (f365 11) 32 1 j365_0_0_16 (all_next k365_0_0 (f365 11) 33 13 j365_0_0_17 (all_next k365_0_0 (f365 11) 46 5 j365_0_0_18 (all_next k365_0_0 (f365 11) 51 4 j365_0_0_19 (all_next k365_0_0 (f365 11) 55 7 j365_0_0_20 (all_next k365_0_0 (f365 11) 62 2 j365_0_0_21 (all_next k365_0_0 (f365 11) 64 4 j365_0_0_22 (all_next k365_0_0 (f365 11) 68 13 j365_0_0_23 (all_next k365_0_0 (f365 11) 81 14 j365_0_0_24 (all_next k365_0_0 (f365 11) 95 1 j365_0_0_25 (all_next k365_0_0 (f365 11) 96 1 j365_0_0_26 (all_next k365_0_0 (f365 11) 97 1 j365_0_0_27 (all_next k365_0_0 (f365 11) 98 1 j365_0_0_28 (all_next k365_0_0 (f365 11) 99 2 j365_0_0_29 (all_next k365_0_0 (f365 11) 101 1 j365_0_0_30 (all_next k365_0_0 (f365 11) 102 2 j365_0_0_31 (all_next k365_0_0 (f365 11) 104 1 j365_0_0_32 (all_next k365_0_0 (f365 11) 105 3 j365_0_0_33 (all_next k365_0_0 (f365 11) 108 3 j365_0_0_34 (all_next k365_0_0 (f365 11) 111 1 j365_0_0_35 (all_next k365_0_0 (f365 11) 112 1 j365_0_0_36 (all_next k365_0_0 (f365 11) 113 1 j365_0_0_37 (all_next k365_0_0 (f365 11) 114 1 j365_0_0_38 (all_next k365_0_0 (f365 11) 115 1 j365_0_0_39 (all_next k365_0_0 (f365 11) 116 3 j365_0_0_40 (all_next k365_0_0 (f365 11) 119 5 j365_0_0_41 (all_next k365_0_0 (f365 11) 124 6 j365_0_0_42 (all_next k365_0_0 (f365 11) 130 3 j365_0_0_43 (all_next k365_0_0 (f365 11) 133 1 j365_0_0_44 (all_next k365_0_0 (f365 11) 134 1 j365_0_0_45 (all_next k365_0_0 (f365 11) 135 1 j365_0_0_46 (all_next k365_0_0 (f365 11) 136 3 j365_0_0_47 (all_next k365_0_0 (f365 11) 139 1 j365_0_0_48 (all_next k365_0_0 (f365 11) 140 4 j365_0_0_49 (all_next k365_0_0 (f365 11) 144 1 j365_0_0_50 (all_next k365_0_0 (f365 11) 145 1 j365_0_0_51 (all_next k365_0_0 (f365 11) 146 1 j365_0_0_52 (all_next k365_0_0 (f365 11) 147 3 j365_0_0_53 (all_next k365_0_0 (f365 11) 150 1 j365_0_0_54 (all_next k365_0_0 (f365 11) 151 6 j365_0_0_55 (all_next k365_0_0 (f365 11) 157 1 j365_0_0_56 j365_0_0_57)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev k365_0_1 : List St := ((k365_0.drop 4).take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_1_g : ((k365_0.drop 4).take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_1_0 : (k365_0_1.take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_1_1 : ((k365_0_1.drop 6).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_1_2 : ((k365_0_1.drop 12).take 7).all (f365 11) = true := by decide +kernel
lemma j365_0_1_3 : ((k365_0_1.drop 19).take 8).all (f365 11) = true := by decide +kernel
lemma j365_0_1_4 : ((k365_0_1.drop 27).take 18).all (f365 11) = true := by decide +kernel
lemma j365_0_1_5 : ((k365_0_1.drop 45).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_1_6 : List St := ((k365_0_1.drop 48).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_1_6_g : ((k365_0_1.drop 48).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_1_6_0 : (k365_0_1_6.take 10).all (f365 10) = true := by decide +kernel
lemma j365_0_1_6_1 : (k365_0_1_6.drop 10).all (f365 10) = true := by decide +kernel
lemma j365_0_1_6 : ((k365_0_1.drop 48).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_1.drop 48).take 1) j365_0_1_6_g (all_first k365_0_1_6 (f365 10) 10 j365_0_1_6_0 j365_0_1_6_1)
lemma j365_0_1_7 : ((k365_0_1.drop 49).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_1_8 : ((k365_0_1.drop 52).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_1_9 : ((k365_0_1.drop 55).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_1_10 : ((k365_0_1.drop 58).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_1_11 : ((k365_0_1.drop 59).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_1_12 : ((k365_0_1.drop 60).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_1_13 : ((k365_0_1.drop 61).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_1_14 : ((k365_0_1.drop 63).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_1_15 : ((k365_0_1.drop 64).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_1_16 : ((k365_0_1.drop 69).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_1_17 : (k365_0_1.drop 74).all (f365 11) = true := by decide +kernel
lemma j365_0_1 : ((k365_0.drop 4).take 2).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 4).take 2) j365_0_1_g (all_first k365_0_1 (f365 11) 6 j365_0_1_0 (all_next k365_0_1 (f365 11) 6 6 j365_0_1_1 (all_next k365_0_1 (f365 11) 12 7 j365_0_1_2 (all_next k365_0_1 (f365 11) 19 8 j365_0_1_3 (all_next k365_0_1 (f365 11) 27 18 j365_0_1_4 (all_next k365_0_1 (f365 11) 45 3 j365_0_1_5 (all_next k365_0_1 (f365 11) 48 1 j365_0_1_6 (all_next k365_0_1 (f365 11) 49 3 j365_0_1_7 (all_next k365_0_1 (f365 11) 52 3 j365_0_1_8 (all_next k365_0_1 (f365 11) 55 3 j365_0_1_9 (all_next k365_0_1 (f365 11) 58 1 j365_0_1_10 (all_next k365_0_1 (f365 11) 59 1 j365_0_1_11 (all_next k365_0_1 (f365 11) 60 1 j365_0_1_12 (all_next k365_0_1 (f365 11) 61 2 j365_0_1_13 (all_next k365_0_1 (f365 11) 63 1 j365_0_1_14 (all_next k365_0_1 (f365 11) 64 5 j365_0_1_15 (all_next k365_0_1 (f365 11) 69 5 j365_0_1_16 j365_0_1_17)))))))))))))))))
lemma j365_0_2 : ((k365_0.drop 6).take 1).all (f365 12) = true := by decide +kernel
lemma j365_0_3 : ((k365_0.drop 7).take 1).all (f365 12) = true := by decide +kernel
abbrev k365_0_4 : List St := ((k365_0.drop 8).take 3).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_4_g : ((k365_0.drop 8).take 3).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
abbrev k365_0_4_0 : List St := (k365_0_4.take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_0_g : (k365_0_4.take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_0_0 : (k365_0_4_0.take 13).all (f365 10) = true := by decide +kernel
lemma j365_0_4_0_1 : ((k365_0_4_0.drop 13).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_4_0_2 : (k365_0_4_0.drop 18).all (f365 10) = true := by decide +kernel
lemma j365_0_4_0 : (k365_0_4.take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 (k365_0_4.take 1) j365_0_4_0_g (all_first k365_0_4_0 (f365 10) 13 j365_0_4_0_0 (all_next k365_0_4_0 (f365 10) 13 5 j365_0_4_0_1 j365_0_4_0_2))
lemma j365_0_4_1 : ((k365_0_4.drop 1).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_2 : ((k365_0_4.drop 2).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_3 : List St := ((k365_0_4.drop 3).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_3_g : ((k365_0_4.drop 3).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_3_0 : (k365_0_4_3.take 14).all (f365 10) = true := by decide +kernel
lemma j365_0_4_3_1 : (k365_0_4_3.drop 14).all (f365 10) = true := by decide +kernel
lemma j365_0_4_3 : ((k365_0_4.drop 3).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 3).take 1) j365_0_4_3_g (all_first k365_0_4_3 (f365 10) 14 j365_0_4_3_0 j365_0_4_3_1)
lemma j365_0_4_4 : ((k365_0_4.drop 4).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_5 : ((k365_0_4.drop 5).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_4_6 : ((k365_0_4.drop 7).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_4_7 : ((k365_0_4.drop 11).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_4_8 : ((k365_0_4.drop 16).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_9 : List St := ((k365_0_4.drop 17).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_9_g : ((k365_0_4.drop 17).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_9_0 : (k365_0_4_9.take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_4_9_1 : ((k365_0_4_9.drop 7).take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_4_9_2 : (k365_0_4_9.drop 15).all (f365 10) = true := by decide +kernel
lemma j365_0_4_9 : ((k365_0_4.drop 17).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 17).take 1) j365_0_4_9_g (all_first k365_0_4_9 (f365 10) 7 j365_0_4_9_0 (all_next k365_0_4_9 (f365 10) 7 8 j365_0_4_9_1 j365_0_4_9_2))
lemma j365_0_4_10 : ((k365_0_4.drop 18).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_11 : List St := ((k365_0_4.drop 21).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_11_g : ((k365_0_4.drop 21).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_11_0 : (k365_0_4_11.take 6).all (f365 10) = true := by decide +kernel
lemma j365_0_4_11_1 : ((k365_0_4_11.drop 6).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_11_2 : (k365_0_4_11.drop 10).all (f365 10) = true := by decide +kernel
lemma j365_0_4_11 : ((k365_0_4.drop 21).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 21).take 1) j365_0_4_11_g (all_first k365_0_4_11 (f365 10) 6 j365_0_4_11_0 (all_next k365_0_4_11 (f365 10) 6 4 j365_0_4_11_1 j365_0_4_11_2))
lemma j365_0_4_12 : ((k365_0_4.drop 22).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_4_13 : ((k365_0_4.drop 24).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_4_14 : ((k365_0_4.drop 27).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_4_15 : ((k365_0_4.drop 30).take 10).all (f365 11) = true := by decide +kernel
lemma j365_0_4_16 : ((k365_0_4.drop 40).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_17 : ((k365_0_4.drop 41).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_18 : ((k365_0_4.drop 42).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_19 : List St := ((k365_0_4.drop 43).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_19_g : ((k365_0_4.drop 43).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_19_0 : (k365_0_4_19.take 12).all (f365 10) = true := by decide +kernel
lemma j365_0_4_19_1 : ((k365_0_4_19.drop 12).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_4_19_2 : (k365_0_4_19.drop 15).all (f365 10) = true := by decide +kernel
lemma j365_0_4_19 : ((k365_0_4.drop 43).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 43).take 1) j365_0_4_19_g (all_first k365_0_4_19 (f365 10) 12 j365_0_4_19_0 (all_next k365_0_4_19 (f365 10) 12 3 j365_0_4_19_1 j365_0_4_19_2))
lemma j365_0_4_20 : ((k365_0_4.drop 44).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_21 : List St := ((k365_0_4.drop 45).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_21_g : ((k365_0_4.drop 45).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_21_0 : (k365_0_4_21.take 10).all (f365 10) = true := by decide +kernel
lemma j365_0_4_21_1 : (k365_0_4_21.drop 10).all (f365 10) = true := by decide +kernel
lemma j365_0_4_21 : ((k365_0_4.drop 45).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 45).take 1) j365_0_4_21_g (all_first k365_0_4_21 (f365 10) 10 j365_0_4_21_0 j365_0_4_21_1)
lemma j365_0_4_22 : ((k365_0_4.drop 46).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_23 : List St := ((k365_0_4.drop 48).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_23_g : ((k365_0_4.drop 48).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_23_0 : (k365_0_4_23.take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_4_23_1 : (k365_0_4_23.drop 9).all (f365 10) = true := by decide +kernel
lemma j365_0_4_23 : ((k365_0_4.drop 48).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 48).take 1) j365_0_4_23_g (all_first k365_0_4_23 (f365 10) 9 j365_0_4_23_0 j365_0_4_23_1)
lemma j365_0_4_24 : ((k365_0_4.drop 49).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_25 : List St := ((k365_0_4.drop 51).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_25_g : ((k365_0_4.drop 51).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_25_0 : (k365_0_4_25.take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_4_25_1 : ((k365_0_4_25.drop 5).take 11).all (f365 10) = true := by decide +kernel
lemma j365_0_4_25_2 : (k365_0_4_25.drop 16).all (f365 10) = true := by decide +kernel
lemma j365_0_4_25 : ((k365_0_4.drop 51).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 51).take 1) j365_0_4_25_g (all_first k365_0_4_25 (f365 10) 5 j365_0_4_25_0 (all_next k365_0_4_25 (f365 10) 5 11 j365_0_4_25_1 j365_0_4_25_2))
lemma j365_0_4_26 : ((k365_0_4.drop 52).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_4_27 : ((k365_0_4.drop 55).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_28 : ((k365_0_4.drop 56).take 4).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_29 : List St := ((k365_0_4.drop 60).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_29_g : ((k365_0_4.drop 60).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_29_0 : (k365_0_4_29.take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_29_1 : ((k365_0_4_29.drop 1).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_4_29_2 : ((k365_0_4_29.drop 10).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_29_3 : ((k365_0_4_29.drop 11).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_4_29_4 : (k365_0_4_29.drop 14).all (f365 10) = true := by decide +kernel
lemma j365_0_4_29 : ((k365_0_4.drop 60).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 60).take 1) j365_0_4_29_g (all_first k365_0_4_29 (f365 10) 1 j365_0_4_29_0 (all_next k365_0_4_29 (f365 10) 1 9 j365_0_4_29_1 (all_next k365_0_4_29 (f365 10) 10 1 j365_0_4_29_2 (all_next k365_0_4_29 (f365 10) 11 3 j365_0_4_29_3 j365_0_4_29_4))))
lemma j365_0_4_30 : ((k365_0_4.drop 61).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_31 : List St := ((k365_0_4.drop 62).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_31_g : ((k365_0_4.drop 62).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_31_0 : (k365_0_4_31.take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_1 : ((k365_0_4_31.drop 1).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_2 : ((k365_0_4_31.drop 2).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_3 : ((k365_0_4_31.drop 3).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_4 : ((k365_0_4_31.drop 8).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_5 : ((k365_0_4_31.drop 12).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_6 : ((k365_0_4_31.drop 14).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_7 : ((k365_0_4_31.drop 15).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31_8 : (k365_0_4_31.drop 19).all (f365 10) = true := by decide +kernel
lemma j365_0_4_31 : ((k365_0_4.drop 62).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 62).take 1) j365_0_4_31_g (all_first k365_0_4_31 (f365 10) 1 j365_0_4_31_0 (all_next k365_0_4_31 (f365 10) 1 1 j365_0_4_31_1 (all_next k365_0_4_31 (f365 10) 2 1 j365_0_4_31_2 (all_next k365_0_4_31 (f365 10) 3 5 j365_0_4_31_3 (all_next k365_0_4_31 (f365 10) 8 4 j365_0_4_31_4 (all_next k365_0_4_31 (f365 10) 12 2 j365_0_4_31_5 (all_next k365_0_4_31 (f365 10) 14 1 j365_0_4_31_6 (all_next k365_0_4_31 (f365 10) 15 4 j365_0_4_31_7 j365_0_4_31_8))))))))
lemma j365_0_4_32 : ((k365_0_4.drop 63).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_33 : ((k365_0_4.drop 64).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_34 : List St := ((k365_0_4.drop 66).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_34_g : ((k365_0_4.drop 66).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_34_0 : (k365_0_4_34.take 14).all (f365 10) = true := by decide +kernel
lemma j365_0_4_34_1 : (k365_0_4_34.drop 14).all (f365 10) = true := by decide +kernel
lemma j365_0_4_34 : ((k365_0_4.drop 66).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 66).take 1) j365_0_4_34_g (all_first k365_0_4_34 (f365 10) 14 j365_0_4_34_0 j365_0_4_34_1)
lemma j365_0_4_35 : ((k365_0_4.drop 67).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_4_36 : ((k365_0_4.drop 73).take 12).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_37 : List St := ((k365_0_4.drop 85).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_37_g : ((k365_0_4.drop 85).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_37_0 : (k365_0_4_37.take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_37_1 : ((k365_0_4_37.drop 4).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_37_2 : ((k365_0_4_37.drop 8).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_4_37_3 : ((k365_0_4_37.drop 9).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_37_4 : (k365_0_4_37.drop 13).all (f365 10) = true := by decide +kernel
lemma j365_0_4_37 : ((k365_0_4.drop 85).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 85).take 1) j365_0_4_37_g (all_first k365_0_4_37 (f365 10) 4 j365_0_4_37_0 (all_next k365_0_4_37 (f365 10) 4 4 j365_0_4_37_1 (all_next k365_0_4_37 (f365 10) 8 1 j365_0_4_37_2 (all_next k365_0_4_37 (f365 10) 9 4 j365_0_4_37_3 j365_0_4_37_4))))
lemma j365_0_4_38 : ((k365_0_4.drop 86).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_39 : List St := ((k365_0_4.drop 87).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_39_g : ((k365_0_4.drop 87).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_39_0 : (k365_0_4_39.take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_4_39_1 : (k365_0_4_39.drop 9).all (f365 10) = true := by decide +kernel
lemma j365_0_4_39 : ((k365_0_4.drop 87).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 87).take 1) j365_0_4_39_g (all_first k365_0_4_39 (f365 10) 9 j365_0_4_39_0 j365_0_4_39_1)
lemma j365_0_4_40 : ((k365_0_4.drop 88).take 4).all (f365 11) = true := by decide +kernel
abbrev k365_0_4_41 : List St := ((k365_0_4.drop 92).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_4_41_g : ((k365_0_4.drop 92).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_4_41_0 : (k365_0_4_41.take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_41_1 : ((k365_0_4_41.drop 4).take 6).all (f365 10) = true := by decide +kernel
lemma j365_0_4_41_2 : ((k365_0_4_41.drop 10).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_4_41_3 : (k365_0_4_41.drop 14).all (f365 10) = true := by decide +kernel
lemma j365_0_4_41 : ((k365_0_4.drop 92).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_4.drop 92).take 1) j365_0_4_41_g (all_first k365_0_4_41 (f365 10) 4 j365_0_4_41_0 (all_next k365_0_4_41 (f365 10) 4 6 j365_0_4_41_1 (all_next k365_0_4_41 (f365 10) 10 4 j365_0_4_41_2 j365_0_4_41_3)))
lemma j365_0_4_42 : ((k365_0_4.drop 93).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_4_43 : ((k365_0_4.drop 95).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_4_44 : ((k365_0_4.drop 98).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_4_45 : ((k365_0_4.drop 99).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_4_46 : ((k365_0_4.drop 104).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_4_47 : (k365_0_4.drop 109).all (f365 11) = true := by decide +kernel
lemma j365_0_4 : ((k365_0.drop 8).take 3).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 8).take 3) j365_0_4_g (all_first k365_0_4 (f365 11) 1 j365_0_4_0 (all_next k365_0_4 (f365 11) 1 1 j365_0_4_1 (all_next k365_0_4 (f365 11) 2 1 j365_0_4_2 (all_next k365_0_4 (f365 11) 3 1 j365_0_4_3 (all_next k365_0_4 (f365 11) 4 1 j365_0_4_4 (all_next k365_0_4 (f365 11) 5 2 j365_0_4_5 (all_next k365_0_4 (f365 11) 7 4 j365_0_4_6 (all_next k365_0_4 (f365 11) 11 5 j365_0_4_7 (all_next k365_0_4 (f365 11) 16 1 j365_0_4_8 (all_next k365_0_4 (f365 11) 17 1 j365_0_4_9 (all_next k365_0_4 (f365 11) 18 3 j365_0_4_10 (all_next k365_0_4 (f365 11) 21 1 j365_0_4_11 (all_next k365_0_4 (f365 11) 22 2 j365_0_4_12 (all_next k365_0_4 (f365 11) 24 3 j365_0_4_13 (all_next k365_0_4 (f365 11) 27 3 j365_0_4_14 (all_next k365_0_4 (f365 11) 30 10 j365_0_4_15 (all_next k365_0_4 (f365 11) 40 1 j365_0_4_16 (all_next k365_0_4 (f365 11) 41 1 j365_0_4_17 (all_next k365_0_4 (f365 11) 42 1 j365_0_4_18 (all_next k365_0_4 (f365 11) 43 1 j365_0_4_19 (all_next k365_0_4 (f365 11) 44 1 j365_0_4_20 (all_next k365_0_4 (f365 11) 45 1 j365_0_4_21 (all_next k365_0_4 (f365 11) 46 2 j365_0_4_22 (all_next k365_0_4 (f365 11) 48 1 j365_0_4_23 (all_next k365_0_4 (f365 11) 49 2 j365_0_4_24 (all_next k365_0_4 (f365 11) 51 1 j365_0_4_25 (all_next k365_0_4 (f365 11) 52 3 j365_0_4_26 (all_next k365_0_4 (f365 11) 55 1 j365_0_4_27 (all_next k365_0_4 (f365 11) 56 4 j365_0_4_28 (all_next k365_0_4 (f365 11) 60 1 j365_0_4_29 (all_next k365_0_4 (f365 11) 61 1 j365_0_4_30 (all_next k365_0_4 (f365 11) 62 1 j365_0_4_31 (all_next k365_0_4 (f365 11) 63 1 j365_0_4_32 (all_next k365_0_4 (f365 11) 64 2 j365_0_4_33 (all_next k365_0_4 (f365 11) 66 1 j365_0_4_34 (all_next k365_0_4 (f365 11) 67 6 j365_0_4_35 (all_next k365_0_4 (f365 11) 73 12 j365_0_4_36 (all_next k365_0_4 (f365 11) 85 1 j365_0_4_37 (all_next k365_0_4 (f365 11) 86 1 j365_0_4_38 (all_next k365_0_4 (f365 11) 87 1 j365_0_4_39 (all_next k365_0_4 (f365 11) 88 4 j365_0_4_40 (all_next k365_0_4 (f365 11) 92 1 j365_0_4_41 (all_next k365_0_4 (f365 11) 93 2 j365_0_4_42 (all_next k365_0_4 (f365 11) 95 3 j365_0_4_43 (all_next k365_0_4 (f365 11) 98 1 j365_0_4_44 (all_next k365_0_4 (f365 11) 99 5 j365_0_4_45 (all_next k365_0_4 (f365 11) 104 5 j365_0_4_46 j365_0_4_47)))))))))))))))))))))))))))))))))))))))))))))))
lemma j365_0_5 : ((k365_0.drop 11).take 1).all (f365 12) = true := by decide +kernel
abbrev k365_0_6 : List St := ((k365_0.drop 12).take 3).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_6_g : ((k365_0.drop 12).take 3).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_6_0 : (k365_0_6.take 12).all (f365 11) = true := by decide +kernel
lemma j365_0_6_1 : ((k365_0_6.drop 12).take 25).all (f365 11) = true := by decide +kernel
lemma j365_0_6_2 : ((k365_0_6.drop 37).take 15).all (f365 11) = true := by decide +kernel
lemma j365_0_6_3 : ((k365_0_6.drop 52).take 21).all (f365 11) = true := by decide +kernel
lemma j365_0_6_4 : ((k365_0_6.drop 73).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_6_5 : ((k365_0_6.drop 77).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_6_6 : ((k365_0_6.drop 78).take 7).all (f365 11) = true := by decide +kernel
lemma j365_0_6_7 : ((k365_0_6.drop 85).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_6_8 : ((k365_0_6.drop 91).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_6_9 : ((k365_0_6.drop 92).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_6_10 : ((k365_0_6.drop 96).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_6_11 : ((k365_0_6.drop 97).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_6_12 : ((k365_0_6.drop 98).take 8).all (f365 11) = true := by decide +kernel
lemma j365_0_6_13 : (k365_0_6.drop 106).all (f365 11) = true := by decide +kernel
lemma j365_0_6 : ((k365_0.drop 12).take 3).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 12).take 3) j365_0_6_g (all_first k365_0_6 (f365 11) 12 j365_0_6_0 (all_next k365_0_6 (f365 11) 12 25 j365_0_6_1 (all_next k365_0_6 (f365 11) 37 15 j365_0_6_2 (all_next k365_0_6 (f365 11) 52 21 j365_0_6_3 (all_next k365_0_6 (f365 11) 73 4 j365_0_6_4 (all_next k365_0_6 (f365 11) 77 1 j365_0_6_5 (all_next k365_0_6 (f365 11) 78 7 j365_0_6_6 (all_next k365_0_6 (f365 11) 85 6 j365_0_6_7 (all_next k365_0_6 (f365 11) 91 1 j365_0_6_8 (all_next k365_0_6 (f365 11) 92 4 j365_0_6_9 (all_next k365_0_6 (f365 11) 96 1 j365_0_6_10 (all_next k365_0_6 (f365 11) 97 1 j365_0_6_11 (all_next k365_0_6 (f365 11) 98 8 j365_0_6_12 j365_0_6_13)))))))))))))
lemma j365_0_7 : ((k365_0.drop 15).take 1).all (f365 12) = true := by decide +kernel
lemma j365_0_8 : ((k365_0.drop 16).take 1).all (f365 12) = true := by decide +kernel
abbrev k365_0_9 : List St := ((k365_0.drop 17).take 4).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_9_g : ((k365_0.drop 17).take 4).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_9_0 : (k365_0_9.take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_1 : ((k365_0_9.drop 1).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_2 : ((k365_0_9.drop 2).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_9_3 : ((k365_0_9.drop 7).take 8).all (f365 11) = true := by decide +kernel
lemma j365_0_9_4 : ((k365_0_9.drop 15).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_5 : ((k365_0_9.drop 16).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_6 : ((k365_0_9.drop 17).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_7 : ((k365_0_9.drop 18).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_9_8 : ((k365_0_9.drop 21).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_9_9 : ((k365_0_9.drop 25).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_9_10 : ((k365_0_9.drop 28).take 10).all (f365 11) = true := by decide +kernel
lemma j365_0_9_11 : ((k365_0_9.drop 38).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_12 : ((k365_0_9.drop 39).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_9_13 : ((k365_0_9.drop 42).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_9_14 : ((k365_0_9.drop 46).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_9_15 : ((k365_0_9.drop 50).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_9_16 : ((k365_0_9.drop 52).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_17 : ((k365_0_9.drop 53).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_18 : ((k365_0_9.drop 54).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_19 : ((k365_0_9.drop 55).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_9_20 : ((k365_0_9.drop 57).take 19).all (f365 11) = true := by decide +kernel
lemma j365_0_9_21 : ((k365_0_9.drop 76).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_9_22 : ((k365_0_9.drop 79).take 8).all (f365 11) = true := by decide +kernel
lemma j365_0_9_23 : ((k365_0_9.drop 87).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_24 : ((k365_0_9.drop 88).take 12).all (f365 11) = true := by decide +kernel
lemma j365_0_9_25 : ((k365_0_9.drop 100).take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_9_26 : ((k365_0_9.drop 106).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_9_27 : ((k365_0_9.drop 109).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_28 : ((k365_0_9.drop 110).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_29 : ((k365_0_9.drop 111).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_9_30 : ((k365_0_9.drop 116).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_9_31 : ((k365_0_9.drop 119).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_32 : ((k365_0_9.drop 120).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_33 : ((k365_0_9.drop 121).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_9_34 : ((k365_0_9.drop 123).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_9_35 : (k365_0_9.drop 124).all (f365 11) = true := by decide +kernel
lemma j365_0_9 : ((k365_0.drop 17).take 4).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 17).take 4) j365_0_9_g (all_first k365_0_9 (f365 11) 1 j365_0_9_0 (all_next k365_0_9 (f365 11) 1 1 j365_0_9_1 (all_next k365_0_9 (f365 11) 2 5 j365_0_9_2 (all_next k365_0_9 (f365 11) 7 8 j365_0_9_3 (all_next k365_0_9 (f365 11) 15 1 j365_0_9_4 (all_next k365_0_9 (f365 11) 16 1 j365_0_9_5 (all_next k365_0_9 (f365 11) 17 1 j365_0_9_6 (all_next k365_0_9 (f365 11) 18 3 j365_0_9_7 (all_next k365_0_9 (f365 11) 21 4 j365_0_9_8 (all_next k365_0_9 (f365 11) 25 3 j365_0_9_9 (all_next k365_0_9 (f365 11) 28 10 j365_0_9_10 (all_next k365_0_9 (f365 11) 38 1 j365_0_9_11 (all_next k365_0_9 (f365 11) 39 3 j365_0_9_12 (all_next k365_0_9 (f365 11) 42 4 j365_0_9_13 (all_next k365_0_9 (f365 11) 46 4 j365_0_9_14 (all_next k365_0_9 (f365 11) 50 2 j365_0_9_15 (all_next k365_0_9 (f365 11) 52 1 j365_0_9_16 (all_next k365_0_9 (f365 11) 53 1 j365_0_9_17 (all_next k365_0_9 (f365 11) 54 1 j365_0_9_18 (all_next k365_0_9 (f365 11) 55 2 j365_0_9_19 (all_next k365_0_9 (f365 11) 57 19 j365_0_9_20 (all_next k365_0_9 (f365 11) 76 3 j365_0_9_21 (all_next k365_0_9 (f365 11) 79 8 j365_0_9_22 (all_next k365_0_9 (f365 11) 87 1 j365_0_9_23 (all_next k365_0_9 (f365 11) 88 12 j365_0_9_24 (all_next k365_0_9 (f365 11) 100 6 j365_0_9_25 (all_next k365_0_9 (f365 11) 106 3 j365_0_9_26 (all_next k365_0_9 (f365 11) 109 1 j365_0_9_27 (all_next k365_0_9 (f365 11) 110 1 j365_0_9_28 (all_next k365_0_9 (f365 11) 111 5 j365_0_9_29 (all_next k365_0_9 (f365 11) 116 3 j365_0_9_30 (all_next k365_0_9 (f365 11) 119 1 j365_0_9_31 (all_next k365_0_9 (f365 11) 120 1 j365_0_9_32 (all_next k365_0_9 (f365 11) 121 2 j365_0_9_33 (all_next k365_0_9 (f365 11) 123 1 j365_0_9_34 j365_0_9_35)))))))))))))))))))))))))))))))))))
abbrev k365_0_10 : List St := ((k365_0.drop 21).take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_10_g : ((k365_0.drop 21).take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_10_0 : (k365_0_10.take 11).all (f365 11) = true := by decide +kernel
lemma j365_0_10_1 : ((k365_0_10.drop 11).take 12).all (f365 11) = true := by decide +kernel
lemma j365_0_10_2 : ((k365_0_10.drop 23).take 16).all (f365 11) = true := by decide +kernel
lemma j365_0_10_3 : ((k365_0_10.drop 39).take 9).all (f365 11) = true := by decide +kernel
lemma j365_0_10_4 : (k365_0_10.drop 48).all (f365 11) = true := by decide +kernel
lemma j365_0_10 : ((k365_0.drop 21).take 2).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 21).take 2) j365_0_10_g (all_first k365_0_10 (f365 11) 11 j365_0_10_0 (all_next k365_0_10 (f365 11) 11 12 j365_0_10_1 (all_next k365_0_10 (f365 11) 23 16 j365_0_10_2 (all_next k365_0_10 (f365 11) 39 9 j365_0_10_3 j365_0_10_4))))
lemma j365_0_11 : ((k365_0.drop 23).take 2).all (f365 12) = true := by decide +kernel
lemma j365_0_12 : ((k365_0.drop 25).take 2).all (f365 12) = true := by decide +kernel
abbrev k365_0_13 : List St := ((k365_0.drop 27).take 4).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_13_g : ((k365_0.drop 27).take 4).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_0 : (k365_0_13.take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_1 : List St := ((k365_0_13.drop 1).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_1_g : ((k365_0_13.drop 1).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_1_0 : (k365_0_13_1.take 12).all (f365 10) = true := by decide +kernel
lemma j365_0_13_1_1 : ((k365_0_13_1.drop 12).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_13_1_2 : (k365_0_13_1.drop 15).all (f365 10) = true := by decide +kernel
lemma j365_0_13_1 : ((k365_0_13.drop 1).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 1).take 1) j365_0_13_1_g (all_first k365_0_13_1 (f365 10) 12 j365_0_13_1_0 (all_next k365_0_13_1 (f365 10) 12 3 j365_0_13_1_1 j365_0_13_1_2))
lemma j365_0_13_2 : ((k365_0_13.drop 2).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_3 : ((k365_0_13.drop 3).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_13_4 : ((k365_0_13.drop 7).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_5 : List St := ((k365_0_13.drop 8).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_5_g : ((k365_0_13.drop 8).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_5_0 : (k365_0_13_5.take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_13_5_1 : ((k365_0_13_5.drop 7).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_13_5_2 : ((k365_0_13_5.drop 16).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_13_5_3 : (k365_0_13_5.drop 18).all (f365 10) = true := by decide +kernel
lemma j365_0_13_5 : ((k365_0_13.drop 8).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 8).take 1) j365_0_13_5_g (all_first k365_0_13_5 (f365 10) 7 j365_0_13_5_0 (all_next k365_0_13_5 (f365 10) 7 9 j365_0_13_5_1 (all_next k365_0_13_5 (f365 10) 16 2 j365_0_13_5_2 j365_0_13_5_3)))
lemma j365_0_13_6 : ((k365_0_13.drop 9).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_13_7 : ((k365_0_13.drop 11).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_13_8 : ((k365_0_13.drop 13).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_9 : ((k365_0_13.drop 14).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_13_10 : ((k365_0_13.drop 18).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_11 : List St := ((k365_0_13.drop 21).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_11_g : ((k365_0_13.drop 21).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_11_0 : (k365_0_13_11.take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_13_11_1 : ((k365_0_13_11.drop 5).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_11_2 : ((k365_0_13_11.drop 6).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_13_11_3 : ((k365_0_13_11.drop 9).take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_13_11_4 : ((k365_0_13_11.drop 16).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_13_11_5 : (k365_0_13_11.drop 20).all (f365 10) = true := by decide +kernel
lemma j365_0_13_11 : ((k365_0_13.drop 21).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 21).take 1) j365_0_13_11_g (all_first k365_0_13_11 (f365 10) 5 j365_0_13_11_0 (all_next k365_0_13_11 (f365 10) 5 1 j365_0_13_11_1 (all_next k365_0_13_11 (f365 10) 6 3 j365_0_13_11_2 (all_next k365_0_13_11 (f365 10) 9 7 j365_0_13_11_3 (all_next k365_0_13_11 (f365 10) 16 4 j365_0_13_11_4 j365_0_13_11_5)))))
lemma j365_0_13_12 : ((k365_0_13.drop 22).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_13_13 : ((k365_0_13.drop 26).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_13_14 : ((k365_0_13.drop 29).take 10).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_15 : List St := ((k365_0_13.drop 39).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_15_g : ((k365_0_13.drop 39).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_15_0 : (k365_0_13_15.take 10).all (f365 10) = true := by decide +kernel
lemma j365_0_13_15_1 : (k365_0_13_15.drop 10).all (f365 10) = true := by decide +kernel
lemma j365_0_13_15 : ((k365_0_13.drop 39).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 39).take 1) j365_0_13_15_g (all_first k365_0_13_15 (f365 10) 10 j365_0_13_15_0 j365_0_13_15_1)
lemma j365_0_13_16 : ((k365_0_13.drop 40).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_13_17 : ((k365_0_13.drop 43).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_18 : ((k365_0_13.drop 44).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_19 : List St := ((k365_0_13.drop 46).take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_19_g : ((k365_0_13.drop 46).take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_19_0 : (k365_0_13_19.take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_13_19_1 : ((k365_0_13_19.drop 9).take 19).all (f365 10) = true := by decide +kernel
lemma j365_0_13_19_2 : ((k365_0_13_19.drop 28).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_13_19_3 : (k365_0_13_19.drop 37).all (f365 10) = true := by decide +kernel
lemma j365_0_13_19 : ((k365_0_13.drop 46).take 2).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 46).take 2) j365_0_13_19_g (all_first k365_0_13_19 (f365 10) 9 j365_0_13_19_0 (all_next k365_0_13_19 (f365 10) 9 19 j365_0_13_19_1 (all_next k365_0_13_19 (f365 10) 28 9 j365_0_13_19_2 j365_0_13_19_3)))
lemma j365_0_13_20 : ((k365_0_13.drop 48).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_13_21 : ((k365_0_13.drop 51).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_22 : ((k365_0_13.drop 52).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_13_23 : ((k365_0_13.drop 54).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_13_24 : ((k365_0_13.drop 56).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_13_25 : ((k365_0_13.drop 59).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_26 : ((k365_0_13.drop 60).take 11).all (f365 11) = true := by decide +kernel
lemma j365_0_13_27 : ((k365_0_13.drop 71).take 5).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_28 : List St := ((k365_0_13.drop 76).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_28_g : ((k365_0_13.drop 76).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_28_0 : (k365_0_13_28.take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_1 : ((k365_0_13_28.drop 2).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_2 : ((k365_0_13_28.drop 3).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_3 : ((k365_0_13_28.drop 8).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_4 : ((k365_0_13_28.drop 10).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_5 : ((k365_0_13_28.drop 15).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_6 : ((k365_0_13_28.drop 16).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28_7 : (k365_0_13_28.drop 21).all (f365 10) = true := by decide +kernel
lemma j365_0_13_28 : ((k365_0_13.drop 76).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 76).take 1) j365_0_13_28_g (all_first k365_0_13_28 (f365 10) 2 j365_0_13_28_0 (all_next k365_0_13_28 (f365 10) 2 1 j365_0_13_28_1 (all_next k365_0_13_28 (f365 10) 3 5 j365_0_13_28_2 (all_next k365_0_13_28 (f365 10) 8 2 j365_0_13_28_3 (all_next k365_0_13_28 (f365 10) 10 5 j365_0_13_28_4 (all_next k365_0_13_28 (f365 10) 15 1 j365_0_13_28_5 (all_next k365_0_13_28 (f365 10) 16 5 j365_0_13_28_6 j365_0_13_28_7)))))))
lemma j365_0_13_29 : ((k365_0_13.drop 77).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_30 : List St := ((k365_0_13.drop 78).take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_30_g : ((k365_0_13.drop 78).take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_30_0 : (k365_0_13_30.take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_1 : ((k365_0_13_30.drop 1).take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_2 : ((k365_0_13_30.drop 8).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_3 : ((k365_0_13_30.drop 10).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_4 : ((k365_0_13_30.drop 15).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_5 : ((k365_0_13_30.drop 16).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_6 : ((k365_0_13_30.drop 19).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_7 : ((k365_0_13_30.drop 20).take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_8 : ((k365_0_13_30.drop 28).take 19).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_9 : ((k365_0_13_30.drop 47).take 13).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30_10 : (k365_0_13_30.drop 60).all (f365 10) = true := by decide +kernel
lemma j365_0_13_30 : ((k365_0_13.drop 78).take 2).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 78).take 2) j365_0_13_30_g (all_first k365_0_13_30 (f365 10) 1 j365_0_13_30_0 (all_next k365_0_13_30 (f365 10) 1 7 j365_0_13_30_1 (all_next k365_0_13_30 (f365 10) 8 2 j365_0_13_30_2 (all_next k365_0_13_30 (f365 10) 10 5 j365_0_13_30_3 (all_next k365_0_13_30 (f365 10) 15 1 j365_0_13_30_4 (all_next k365_0_13_30 (f365 10) 16 3 j365_0_13_30_5 (all_next k365_0_13_30 (f365 10) 19 1 j365_0_13_30_6 (all_next k365_0_13_30 (f365 10) 20 8 j365_0_13_30_7 (all_next k365_0_13_30 (f365 10) 28 19 j365_0_13_30_8 (all_next k365_0_13_30 (f365 10) 47 13 j365_0_13_30_9 j365_0_13_30_10))))))))))
lemma j365_0_13_31 : ((k365_0_13.drop 80).take 5).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_32 : List St := ((k365_0_13.drop 85).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_32_g : ((k365_0_13.drop 85).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_32_0 : (k365_0_13_32.take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_1 : ((k365_0_13_32.drop 1).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_2 : ((k365_0_13_32.drop 2).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_3 : ((k365_0_13_32.drop 5).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_4 : ((k365_0_13_32.drop 8).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_5 : ((k365_0_13_32.drop 9).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_6 : ((k365_0_13_32.drop 13).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32_7 : (k365_0_13_32.drop 22).all (f365 10) = true := by decide +kernel
lemma j365_0_13_32 : ((k365_0_13.drop 85).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 85).take 1) j365_0_13_32_g (all_first k365_0_13_32 (f365 10) 1 j365_0_13_32_0 (all_next k365_0_13_32 (f365 10) 1 1 j365_0_13_32_1 (all_next k365_0_13_32 (f365 10) 2 3 j365_0_13_32_2 (all_next k365_0_13_32 (f365 10) 5 3 j365_0_13_32_3 (all_next k365_0_13_32 (f365 10) 8 1 j365_0_13_32_4 (all_next k365_0_13_32 (f365 10) 9 4 j365_0_13_32_5 (all_next k365_0_13_32 (f365 10) 13 9 j365_0_13_32_6 j365_0_13_32_7)))))))
lemma j365_0_13_33 : ((k365_0_13.drop 86).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_34 : ((k365_0_13.drop 87).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_13_35 : List St := ((k365_0_13.drop 89).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_13_35_g : ((k365_0_13.drop 89).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_13_35_0 : (k365_0_13_35.take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_13_35_1 : ((k365_0_13_35.drop 5).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_13_35_2 : ((k365_0_13_35.drop 9).take 11).all (f365 10) = true := by decide +kernel
lemma j365_0_13_35_3 : (k365_0_13_35.drop 20).all (f365 10) = true := by decide +kernel
lemma j365_0_13_35 : ((k365_0_13.drop 89).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_13.drop 89).take 1) j365_0_13_35_g (all_first k365_0_13_35 (f365 10) 5 j365_0_13_35_0 (all_next k365_0_13_35 (f365 10) 5 4 j365_0_13_35_1 (all_next k365_0_13_35 (f365 10) 9 11 j365_0_13_35_2 j365_0_13_35_3)))
lemma j365_0_13_36 : ((k365_0_13.drop 90).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_37 : ((k365_0_13.drop 91).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_38 : ((k365_0_13.drop 92).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_39 : ((k365_0_13.drop 93).take 10).all (f365 11) = true := by decide +kernel
lemma j365_0_13_40 : ((k365_0_13.drop 103).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_41 : ((k365_0_13.drop 104).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_42 : ((k365_0_13.drop 105).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_43 : ((k365_0_13.drop 106).take 7).all (f365 11) = true := by decide +kernel
lemma j365_0_13_44 : ((k365_0_13.drop 113).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_45 : ((k365_0_13.drop 114).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_13_46 : ((k365_0_13.drop 118).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_13_47 : (k365_0_13.drop 119).all (f365 11) = true := by decide +kernel
lemma j365_0_13 : ((k365_0.drop 27).take 4).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 27).take 4) j365_0_13_g (all_first k365_0_13 (f365 11) 1 j365_0_13_0 (all_next k365_0_13 (f365 11) 1 1 j365_0_13_1 (all_next k365_0_13 (f365 11) 2 1 j365_0_13_2 (all_next k365_0_13 (f365 11) 3 4 j365_0_13_3 (all_next k365_0_13 (f365 11) 7 1 j365_0_13_4 (all_next k365_0_13 (f365 11) 8 1 j365_0_13_5 (all_next k365_0_13 (f365 11) 9 2 j365_0_13_6 (all_next k365_0_13 (f365 11) 11 2 j365_0_13_7 (all_next k365_0_13 (f365 11) 13 1 j365_0_13_8 (all_next k365_0_13 (f365 11) 14 4 j365_0_13_9 (all_next k365_0_13 (f365 11) 18 3 j365_0_13_10 (all_next k365_0_13 (f365 11) 21 1 j365_0_13_11 (all_next k365_0_13 (f365 11) 22 4 j365_0_13_12 (all_next k365_0_13 (f365 11) 26 3 j365_0_13_13 (all_next k365_0_13 (f365 11) 29 10 j365_0_13_14 (all_next k365_0_13 (f365 11) 39 1 j365_0_13_15 (all_next k365_0_13 (f365 11) 40 3 j365_0_13_16 (all_next k365_0_13 (f365 11) 43 1 j365_0_13_17 (all_next k365_0_13 (f365 11) 44 2 j365_0_13_18 (all_next k365_0_13 (f365 11) 46 2 j365_0_13_19 (all_next k365_0_13 (f365 11) 48 3 j365_0_13_20 (all_next k365_0_13 (f365 11) 51 1 j365_0_13_21 (all_next k365_0_13 (f365 11) 52 2 j365_0_13_22 (all_next k365_0_13 (f365 11) 54 2 j365_0_13_23 (all_next k365_0_13 (f365 11) 56 3 j365_0_13_24 (all_next k365_0_13 (f365 11) 59 1 j365_0_13_25 (all_next k365_0_13 (f365 11) 60 11 j365_0_13_26 (all_next k365_0_13 (f365 11) 71 5 j365_0_13_27 (all_next k365_0_13 (f365 11) 76 1 j365_0_13_28 (all_next k365_0_13 (f365 11) 77 1 j365_0_13_29 (all_next k365_0_13 (f365 11) 78 2 j365_0_13_30 (all_next k365_0_13 (f365 11) 80 5 j365_0_13_31 (all_next k365_0_13 (f365 11) 85 1 j365_0_13_32 (all_next k365_0_13 (f365 11) 86 1 j365_0_13_33 (all_next k365_0_13 (f365 11) 87 2 j365_0_13_34 (all_next k365_0_13 (f365 11) 89 1 j365_0_13_35 (all_next k365_0_13 (f365 11) 90 1 j365_0_13_36 (all_next k365_0_13 (f365 11) 91 1 j365_0_13_37 (all_next k365_0_13 (f365 11) 92 1 j365_0_13_38 (all_next k365_0_13 (f365 11) 93 10 j365_0_13_39 (all_next k365_0_13 (f365 11) 103 1 j365_0_13_40 (all_next k365_0_13 (f365 11) 104 1 j365_0_13_41 (all_next k365_0_13 (f365 11) 105 1 j365_0_13_42 (all_next k365_0_13 (f365 11) 106 7 j365_0_13_43 (all_next k365_0_13 (f365 11) 113 1 j365_0_13_44 (all_next k365_0_13 (f365 11) 114 4 j365_0_13_45 (all_next k365_0_13 (f365 11) 118 1 j365_0_13_46 j365_0_13_47)))))))))))))))))))))))))))))))))))))))))))))))
abbrev k365_0_14 : List St := ((k365_0.drop 31).take 3).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_14_g : ((k365_0.drop 31).take 3).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
abbrev k365_0_14_0 : List St := (k365_0_14.take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_14_0_g : (k365_0_14.take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_14_0_0 : (k365_0_14_0.take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_1 : ((k365_0_14_0.drop 4).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_2 : ((k365_0_14_0.drop 8).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_3 : ((k365_0_14_0.drop 9).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_4 : ((k365_0_14_0.drop 13).take 12).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_5 : ((k365_0_14_0.drop 25).take 10).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_6 : ((k365_0_14_0.drop 35).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_7 : ((k365_0_14_0.drop 38).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0_8 : (k365_0_14_0.drop 42).all (f365 10) = true := by decide +kernel
lemma j365_0_14_0 : (k365_0_14.take 2).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 (k365_0_14.take 2) j365_0_14_0_g (all_first k365_0_14_0 (f365 10) 4 j365_0_14_0_0 (all_next k365_0_14_0 (f365 10) 4 4 j365_0_14_0_1 (all_next k365_0_14_0 (f365 10) 8 1 j365_0_14_0_2 (all_next k365_0_14_0 (f365 10) 9 4 j365_0_14_0_3 (all_next k365_0_14_0 (f365 10) 13 12 j365_0_14_0_4 (all_next k365_0_14_0 (f365 10) 25 10 j365_0_14_0_5 (all_next k365_0_14_0 (f365 10) 35 3 j365_0_14_0_6 (all_next k365_0_14_0 (f365 10) 38 4 j365_0_14_0_7 j365_0_14_0_8))))))))
lemma j365_0_14_1 : ((k365_0_14.drop 2).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_14_2 : List St := ((k365_0_14.drop 4).take 2).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_14_2_g : ((k365_0_14.drop 4).take 2).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_14_2_0 : (k365_0_14_2.take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_1 : ((k365_0_14_2.drop 7).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_2 : ((k365_0_14_2.drop 16).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_3 : ((k365_0_14_2.drop 18).take 14).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_4 : ((k365_0_14_2.drop 32).take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_5 : ((k365_0_14_2.drop 40).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_6 : ((k365_0_14_2.drop 42).take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2_7 : (k365_0_14_2.drop 49).all (f365 10) = true := by decide +kernel
lemma j365_0_14_2 : ((k365_0_14.drop 4).take 2).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_14.drop 4).take 2) j365_0_14_2_g (all_first k365_0_14_2 (f365 10) 7 j365_0_14_2_0 (all_next k365_0_14_2 (f365 10) 7 9 j365_0_14_2_1 (all_next k365_0_14_2 (f365 10) 16 2 j365_0_14_2_2 (all_next k365_0_14_2 (f365 10) 18 14 j365_0_14_2_3 (all_next k365_0_14_2 (f365 10) 32 8 j365_0_14_2_4 (all_next k365_0_14_2 (f365 10) 40 2 j365_0_14_2_5 (all_next k365_0_14_2 (f365 10) 42 7 j365_0_14_2_6 j365_0_14_2_7)))))))
lemma j365_0_14_3 : ((k365_0_14.drop 6).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_4 : ((k365_0_14.drop 7).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_5 : ((k365_0_14.drop 8).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_14_6 : List St := ((k365_0_14.drop 10).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_14_6_g : ((k365_0_14.drop 10).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_14_6_0 : (k365_0_14_6.take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_14_6_1 : ((k365_0_14_6.drop 1).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_14_6_2 : ((k365_0_14_6.drop 4).take 6).all (f365 10) = true := by decide +kernel
lemma j365_0_14_6_3 : ((k365_0_14_6.drop 10).take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_14_6_4 : ((k365_0_14_6.drop 11).take 8).all (f365 10) = true := by decide +kernel
lemma j365_0_14_6_5 : (k365_0_14_6.drop 19).all (f365 10) = true := by decide +kernel
lemma j365_0_14_6 : ((k365_0_14.drop 10).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_14.drop 10).take 1) j365_0_14_6_g (all_first k365_0_14_6 (f365 10) 1 j365_0_14_6_0 (all_next k365_0_14_6 (f365 10) 1 3 j365_0_14_6_1 (all_next k365_0_14_6 (f365 10) 4 6 j365_0_14_6_2 (all_next k365_0_14_6 (f365 10) 10 1 j365_0_14_6_3 (all_next k365_0_14_6 (f365 10) 11 8 j365_0_14_6_4 j365_0_14_6_5)))))
lemma j365_0_14_7 : ((k365_0_14.drop 11).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_8 : ((k365_0_14.drop 12).take 4).all (f365 11) = true := by decide +kernel
abbrev k365_0_14_9 : List St := ((k365_0_14.drop 16).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_14_9_g : ((k365_0_14.drop 16).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_14_9_0 : (k365_0_14_9.take 1).all (f365 10) = true := by decide +kernel
lemma j365_0_14_9_1 : ((k365_0_14_9.drop 1).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_14_9_2 : ((k365_0_14_9.drop 3).take 3).all (f365 10) = true := by decide +kernel
lemma j365_0_14_9_3 : ((k365_0_14_9.drop 6).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_14_9_4 : ((k365_0_14_9.drop 11).take 4).all (f365 10) = true := by decide +kernel
lemma j365_0_14_9_5 : (k365_0_14_9.drop 15).all (f365 10) = true := by decide +kernel
lemma j365_0_14_9 : ((k365_0_14.drop 16).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_14.drop 16).take 1) j365_0_14_9_g (all_first k365_0_14_9 (f365 10) 1 j365_0_14_9_0 (all_next k365_0_14_9 (f365 10) 1 2 j365_0_14_9_1 (all_next k365_0_14_9 (f365 10) 3 3 j365_0_14_9_2 (all_next k365_0_14_9 (f365 10) 6 5 j365_0_14_9_3 (all_next k365_0_14_9 (f365 10) 11 4 j365_0_14_9_4 j365_0_14_9_5)))))
lemma j365_0_14_10 : ((k365_0_14.drop 17).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_11 : ((k365_0_14.drop 18).take 3).all (f365 11) = true := by decide +kernel
abbrev k365_0_14_12 : List St := ((k365_0_14.drop 21).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_14_12_g : ((k365_0_14.drop 21).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_14_12_0 : (k365_0_14_12.take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_14_12_1 : ((k365_0_14_12.drop 5).take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_14_12_2 : ((k365_0_14_12.drop 12).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_14_12_3 : (k365_0_14_12.drop 17).all (f365 10) = true := by decide +kernel
lemma j365_0_14_12 : ((k365_0_14.drop 21).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_14.drop 21).take 1) j365_0_14_12_g (all_first k365_0_14_12 (f365 10) 5 j365_0_14_12_0 (all_next k365_0_14_12 (f365 10) 5 7 j365_0_14_12_1 (all_next k365_0_14_12 (f365 10) 12 5 j365_0_14_12_2 j365_0_14_12_3)))
lemma j365_0_14_13 : ((k365_0_14.drop 22).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_14_14 : ((k365_0_14.drop 26).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_15 : ((k365_0_14.drop 27).take 10).all (f365 11) = true := by decide +kernel
lemma j365_0_14_16 : ((k365_0_14.drop 37).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_17 : ((k365_0_14.drop 38).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_14_18 : ((k365_0_14.drop 40).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_19 : ((k365_0_14.drop 41).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_14_20 : ((k365_0_14.drop 46).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_14_21 : List St := ((k365_0_14.drop 48).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_14_21_g : ((k365_0_14.drop 48).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_14_21_0 : (k365_0_14_21.take 11).all (f365 10) = true := by decide +kernel
lemma j365_0_14_21_1 : (k365_0_14_21.drop 11).all (f365 10) = true := by decide +kernel
lemma j365_0_14_21 : ((k365_0_14.drop 48).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_14.drop 48).take 1) j365_0_14_21_g (all_first k365_0_14_21 (f365 10) 11 j365_0_14_21_0 j365_0_14_21_1)
lemma j365_0_14_22 : ((k365_0_14.drop 49).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_14_23 : ((k365_0_14.drop 52).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_14_24 : ((k365_0_14.drop 53).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_14_25 : ((k365_0_14.drop 57).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_14_26 : ((k365_0_14.drop 59).take 14).all (f365 11) = true := by decide +kernel
lemma j365_0_14_27 : ((k365_0_14.drop 73).take 9).all (f365 11) = true := by decide +kernel
lemma j365_0_14_28 : (k365_0_14.drop 82).all (f365 11) = true := by decide +kernel
lemma j365_0_14 : ((k365_0.drop 31).take 3).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 31).take 3) j365_0_14_g (all_first k365_0_14 (f365 11) 2 j365_0_14_0 (all_next k365_0_14 (f365 11) 2 2 j365_0_14_1 (all_next k365_0_14 (f365 11) 4 2 j365_0_14_2 (all_next k365_0_14 (f365 11) 6 1 j365_0_14_3 (all_next k365_0_14 (f365 11) 7 1 j365_0_14_4 (all_next k365_0_14 (f365 11) 8 2 j365_0_14_5 (all_next k365_0_14 (f365 11) 10 1 j365_0_14_6 (all_next k365_0_14 (f365 11) 11 1 j365_0_14_7 (all_next k365_0_14 (f365 11) 12 4 j365_0_14_8 (all_next k365_0_14 (f365 11) 16 1 j365_0_14_9 (all_next k365_0_14 (f365 11) 17 1 j365_0_14_10 (all_next k365_0_14 (f365 11) 18 3 j365_0_14_11 (all_next k365_0_14 (f365 11) 21 1 j365_0_14_12 (all_next k365_0_14 (f365 11) 22 4 j365_0_14_13 (all_next k365_0_14 (f365 11) 26 1 j365_0_14_14 (all_next k365_0_14 (f365 11) 27 10 j365_0_14_15 (all_next k365_0_14 (f365 11) 37 1 j365_0_14_16 (all_next k365_0_14 (f365 11) 38 2 j365_0_14_17 (all_next k365_0_14 (f365 11) 40 1 j365_0_14_18 (all_next k365_0_14 (f365 11) 41 5 j365_0_14_19 (all_next k365_0_14 (f365 11) 46 2 j365_0_14_20 (all_next k365_0_14 (f365 11) 48 1 j365_0_14_21 (all_next k365_0_14 (f365 11) 49 3 j365_0_14_22 (all_next k365_0_14 (f365 11) 52 1 j365_0_14_23 (all_next k365_0_14 (f365 11) 53 4 j365_0_14_24 (all_next k365_0_14 (f365 11) 57 2 j365_0_14_25 (all_next k365_0_14 (f365 11) 59 14 j365_0_14_26 (all_next k365_0_14 (f365 11) 73 9 j365_0_14_27 j365_0_14_28))))))))))))))))))))))))))))
lemma j365_0_15 : ((k365_0.drop 34).take 1).all (f365 12) = true := by decide +kernel
lemma j365_0_16 : ((k365_0.drop 35).take 1).all (f365 12) = true := by decide +kernel
abbrev k365_0_17 : List St := ((k365_0.drop 36).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_17_g : ((k365_0.drop 36).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_17_0 : (k365_0_17.take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_17_1 : ((k365_0_17.drop 1).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_17_2 : ((k365_0_17.drop 4).take 2).all (f365 11) = true := by decide +kernel
abbrev k365_0_17_3 : List St := ((k365_0_17.drop 6).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_17_3_g : ((k365_0_17.drop 6).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_17_3_0 : (k365_0_17_3.take 13).all (f365 10) = true := by decide +kernel
lemma j365_0_17_3_1 : ((k365_0_17_3.drop 13).take 5).all (f365 10) = true := by decide +kernel
lemma j365_0_17_3_2 : ((k365_0_17_3.drop 18).take 10).all (f365 10) = true := by decide +kernel
lemma j365_0_17_3_3 : (k365_0_17_3.drop 28).all (f365 10) = true := by decide +kernel
lemma j365_0_17_3 : ((k365_0_17.drop 6).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_17.drop 6).take 1) j365_0_17_3_g (all_first k365_0_17_3 (f365 10) 13 j365_0_17_3_0 (all_next k365_0_17_3 (f365 10) 13 5 j365_0_17_3_1 (all_next k365_0_17_3 (f365 10) 18 10 j365_0_17_3_2 j365_0_17_3_3)))
lemma j365_0_17_4 : ((k365_0_17.drop 7).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_17_5 : ((k365_0_17.drop 9).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_17_6 : ((k365_0_17.drop 10).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_17_7 : ((k365_0_17.drop 13).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_17_8 : ((k365_0_17.drop 14).take 8).all (f365 11) = true := by decide +kernel
lemma j365_0_17_9 : ((k365_0_17.drop 22).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_17_10 : ((k365_0_17.drop 23).take 9).all (f365 11) = true := by decide +kernel
lemma j365_0_17_11 : (k365_0_17.drop 32).all (f365 11) = true := by decide +kernel
lemma j365_0_17 : ((k365_0.drop 36).take 1).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 36).take 1) j365_0_17_g (all_first k365_0_17 (f365 11) 1 j365_0_17_0 (all_next k365_0_17 (f365 11) 1 3 j365_0_17_1 (all_next k365_0_17 (f365 11) 4 2 j365_0_17_2 (all_next k365_0_17 (f365 11) 6 1 j365_0_17_3 (all_next k365_0_17 (f365 11) 7 2 j365_0_17_4 (all_next k365_0_17 (f365 11) 9 1 j365_0_17_5 (all_next k365_0_17 (f365 11) 10 3 j365_0_17_6 (all_next k365_0_17 (f365 11) 13 1 j365_0_17_7 (all_next k365_0_17 (f365 11) 14 8 j365_0_17_8 (all_next k365_0_17 (f365 11) 22 1 j365_0_17_9 (all_next k365_0_17 (f365 11) 23 9 j365_0_17_10 j365_0_17_11)))))))))))
lemma j365_0_18 : ((k365_0.drop 37).take 1).all (f365 12) = true := by decide +kernel
lemma j365_0_19 : ((k365_0.drop 38).take 1).all (f365 12) = true := by decide +kernel
lemma j365_0_20 : ((k365_0.drop 39).take 1).all (f365 12) = true := by decide +kernel
lemma j365_0_21 : ((k365_0.drop 40).take 1).all (f365 12) = true := by decide +kernel
abbrev k365_0_22 : List St := ((k365_0.drop 41).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_22_g : ((k365_0.drop 41).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_22_0 : (k365_0_22.take 6).all (f365 11) = true := by decide +kernel
lemma j365_0_22_1 : ((k365_0_22.drop 6).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_22_2 : (k365_0_22.drop 7).all (f365 11) = true := by decide +kernel
lemma j365_0_22 : ((k365_0.drop 41).take 1).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 41).take 1) j365_0_22_g (all_first k365_0_22 (f365 11) 6 j365_0_22_0 (all_next k365_0_22 (f365 11) 6 1 j365_0_22_1 j365_0_22_2))
lemma j365_0_23 : ((k365_0.drop 42).take 1).all (f365 12) = true := by decide +kernel
abbrev k365_0_24 : List St := ((k365_0.drop 43).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_24_g : ((k365_0.drop 43).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
abbrev k365_0_24_0 : List St := (k365_0_24.take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_24_0_g : (k365_0_24.take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_24_0_0 : (k365_0_24_0.take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_24_0_1 : (k365_0_24_0.drop 9).all (f365 10) = true := by decide +kernel
lemma j365_0_24_0 : (k365_0_24.take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 (k365_0_24.take 1) j365_0_24_0_g (all_first k365_0_24_0 (f365 10) 9 j365_0_24_0_0 j365_0_24_0_1)
lemma j365_0_24_1 : ((k365_0_24.drop 1).take 1).all (f365 11) = true := by decide +kernel
abbrev k365_0_24_2 : List St := ((k365_0_24.drop 2).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10)
lemma j365_0_24_2_g : ((k365_0_24.drop 2).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_24_2_0 : (k365_0_24_2.take 7).all (f365 10) = true := by decide +kernel
lemma j365_0_24_2_1 : ((k365_0_24_2.drop 7).take 9).all (f365 10) = true := by decide +kernel
lemma j365_0_24_2_2 : ((k365_0_24_2.drop 16).take 2).all (f365 10) = true := by decide +kernel
lemma j365_0_24_2_3 : (k365_0_24_2.drop 18).all (f365 10) = true := by decide +kernel
lemma j365_0_24_2 : ((k365_0_24.drop 2).take 1).all (f365 11) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 8 ((k365_0_24.drop 2).take 1) j365_0_24_2_g (all_first k365_0_24_2 (f365 10) 7 j365_0_24_2_0 (all_next k365_0_24_2 (f365 10) 7 9 j365_0_24_2_1 (all_next k365_0_24_2 (f365 10) 16 2 j365_0_24_2_2 j365_0_24_2_3)))
lemma j365_0_24_3 : ((k365_0_24.drop 3).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_24_4 : ((k365_0_24.drop 4).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_24_5 : ((k365_0_24.drop 6).take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_24_6 : ((k365_0_24.drop 8).take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_24_7 : ((k365_0_24.drop 12).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_24_8 : ((k365_0_24.drop 13).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_24_9 : ((k365_0_24.drop 18).take 3).all (f365 11) = true := by decide +kernel
lemma j365_0_24_10 : ((k365_0_24.drop 21).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_24_11 : (k365_0_24.drop 22).all (f365 11) = true := by decide +kernel
lemma j365_0_24 : ((k365_0.drop 43).take 1).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 43).take 1) j365_0_24_g (all_first k365_0_24 (f365 11) 1 j365_0_24_0 (all_next k365_0_24 (f365 11) 1 1 j365_0_24_1 (all_next k365_0_24 (f365 11) 2 1 j365_0_24_2 (all_next k365_0_24 (f365 11) 3 1 j365_0_24_3 (all_next k365_0_24 (f365 11) 4 2 j365_0_24_4 (all_next k365_0_24 (f365 11) 6 2 j365_0_24_5 (all_next k365_0_24 (f365 11) 8 4 j365_0_24_6 (all_next k365_0_24 (f365 11) 12 1 j365_0_24_7 (all_next k365_0_24 (f365 11) 13 5 j365_0_24_8 (all_next k365_0_24 (f365 11) 18 3 j365_0_24_9 (all_next k365_0_24 (f365 11) 21 1 j365_0_24_10 j365_0_24_11)))))))))))
lemma j365_0_25 : ((k365_0.drop 44).take 2).all (f365 12) = true := by decide +kernel
abbrev k365_0_26 : List St := ((k365_0.drop 46).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_26_g : ((k365_0.drop 46).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_26_0 : (k365_0_26.take 4).all (f365 11) = true := by decide +kernel
lemma j365_0_26_1 : ((k365_0_26.drop 4).take 7).all (f365 11) = true := by decide +kernel
lemma j365_0_26_2 : ((k365_0_26.drop 11).take 9).all (f365 11) = true := by decide +kernel
lemma j365_0_26_3 : ((k365_0_26.drop 20).take 5).all (f365 11) = true := by decide +kernel
lemma j365_0_26_4 : (k365_0_26.drop 25).all (f365 11) = true := by decide +kernel
lemma j365_0_26 : ((k365_0.drop 46).take 1).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 46).take 1) j365_0_26_g (all_first k365_0_26 (f365 11) 4 j365_0_26_0 (all_next k365_0_26 (f365 11) 4 7 j365_0_26_1 (all_next k365_0_26 (f365 11) 11 9 j365_0_26_2 (all_next k365_0_26 (f365 11) 20 5 j365_0_26_3 j365_0_26_4))))
lemma j365_0_27 : ((k365_0.drop 47).take 2).all (f365 12) = true := by decide +kernel
abbrev k365_0_28 : List St := ((k365_0.drop 49).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 11)
lemma j365_0_28_g : ((k365_0.drop 49).take 1).all (fun s => !isGoalW 15088035712 s.ws) = true := by decide +kernel
lemma j365_0_28_0 : (k365_0_28.take 2).all (f365 11) = true := by decide +kernel
lemma j365_0_28_1 : ((k365_0_28.drop 2).take 1).all (f365 11) = true := by decide +kernel
lemma j365_0_28_2 : (k365_0_28.drop 3).all (f365 11) = true := by decide +kernel
lemma j365_0_28 : ((k365_0.drop 49).take 1).all (f365 12) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 9 ((k365_0.drop 49).take 1) j365_0_28_g (all_first k365_0_28 (f365 11) 2 j365_0_28_0 (all_next k365_0_28 (f365 11) 2 1 j365_0_28_1 j365_0_28_2))
lemma j365_0_29 : (k365_0.drop 50).all (f365 12) = true := by decide +kernel
lemma j365_0 : r365.all (f365 13) = true :=
  expand_refute 68719476735 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 10 r365 j365_0_g (all_first k365_0 (f365 12) 4 j365_0_0 (all_next k365_0 (f365 12) 4 2 j365_0_1 (all_next k365_0 (f365 12) 6 1 j365_0_2 (all_next k365_0 (f365 12) 7 1 j365_0_3 (all_next k365_0 (f365 12) 8 3 j365_0_4 (all_next k365_0 (f365 12) 11 1 j365_0_5 (all_next k365_0 (f365 12) 12 3 j365_0_6 (all_next k365_0 (f365 12) 15 1 j365_0_7 (all_next k365_0 (f365 12) 16 1 j365_0_8 (all_next k365_0 (f365 12) 17 4 j365_0_9 (all_next k365_0 (f365 12) 21 2 j365_0_10 (all_next k365_0 (f365 12) 23 2 j365_0_11 (all_next k365_0 (f365 12) 25 2 j365_0_12 (all_next k365_0 (f365 12) 27 4 j365_0_13 (all_next k365_0 (f365 12) 31 3 j365_0_14 (all_next k365_0 (f365 12) 34 1 j365_0_15 (all_next k365_0 (f365 12) 35 1 j365_0_16 (all_next k365_0 (f365 12) 36 1 j365_0_17 (all_next k365_0 (f365 12) 37 1 j365_0_18 (all_next k365_0 (f365 12) 38 1 j365_0_19 (all_next k365_0 (f365 12) 39 1 j365_0_20 (all_next k365_0 (f365 12) 40 1 j365_0_21 (all_next k365_0 (f365 12) 41 1 j365_0_22 (all_next k365_0 (f365 12) 42 1 j365_0_23 (all_next k365_0 (f365 12) 43 1 j365_0_24 (all_next k365_0 (f365 12) 44 2 j365_0_25 (all_next k365_0 (f365 12) 46 1 j365_0_26 (all_next k365_0 (f365 12) 47 2 j365_0_27 (all_next k365_0 (f365 12) 49 1 j365_0_28 j365_0_29)))))))))))))))))))))))))))))
lemma s365 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820 0x29a69a699e9a69a69a69a699a69a69a69a69a69a69a69a69a49239248e2863 L365 (by decide +kernel) (bc (mN (by decide) s344) (bc (mN (by decide) s353) (bc (mN (by decide) s355) (bc (mN (by decide) s343) (bc (mN (by decide) s332) (bc (mN (by decide) s334) (bc (mN (by decide) s341) (bc (mN (by decide) s335) (bc (mN (by decide) s333) (bc (mN (by decide) s229) (bc (mN (by decide) s226) (bc (mN (by decide) s223) (bc (mN (by decide) s218) (bc (mN (by decide) s212) (bc (mN (by decide) s214) (bc (mN (by decide) s237) (bc (mN (by decide) s227) (bc (mN (by decide) s207) (bc (mN (by decide) s195) (bc (mN (by decide) s210) (bc (mN (by decide) s203) (bc (mN (by decide) s196) (bc (mN (by decide) s194) (bc (mN (by decide) s192) (bc s301 (bc s304 (bc s109 (bc s105 (bc s101 (bc s116 (bc s110 (bc s107 (bc s103 (bc s119 (bc s114 (bc (oF 2046 s147) (bc s91 (bc s90 (bc s86 (bc s73 (bc s68 ball_nil))))))))))))))))))))))))))))))))))))))))) j365_0
lemma s366 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(27269632000,9)] (by decide +kernel) (bc s272 ball_nil) (by decide +kernel)
lemma s367 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 [(59993190400,11)] (by decide +kernel) (bc (mN (by decide) s352) ball_nil) (by decide +kernel)
lemma s368 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s264 ball_nil) (by decide +kernel)
lemma s369 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s261 ball_nil) (by decide +kernel)
lemma s370 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(64356335296,12)] (by decide +kernel) (bc (mN (by decide) s358) ball_nil) (by decide +kernel)
lemma s371 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(29451204315,12)] (by decide +kernel) (bc (mN (by decide) s353) ball_nil) (by decide +kernel)
lemma s372 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(66588499968,10)] (by decide +kernel) (bc s289 ball_nil) (by decide +kernel)
lemma s373 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(68719472640,12)] (by decide +kernel) (bc (mN (by decide) s354) ball_nil) (by decide +kernel)
lemma s374 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(27269531200,9)] (by decide +kernel) (bc s270 ball_nil) (by decide +kernel)
lemma s375 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(27263080000,9)] (by decide +kernel) (bc s268 ball_nil) (by decide +kernel)
lemma s376 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(64356335296,12)] (by decide +kernel) (bc (mN (by decide) s358) ball_nil) (by decide +kernel)
lemma s377 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(29451204315,12)] (by decide +kernel) (bc (mN (by decide) s353) ball_nil) (by decide +kernel)
lemma s378 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s267 ball_nil) (by decide +kernel)
lemma s379 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(68719472640,12)] (by decide +kernel) (bc (mN (by decide) s354) ball_nil) (by decide +kernel)
lemma s380 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s263 ball_nil) (by decide +kernel)
lemma s381 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(22906490880,9)] (by decide +kernel) (bc s257 ball_nil) (by decide +kernel)
lemma s382 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(119304640,9)] (by decide +kernel) (bc s254 ball_nil) (by decide +kernel)
lemma s383 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(24702185495,10)] (by decide +kernel) (bc s321 ball_nil) (by decide +kernel)
lemma s384 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s266 ball_nil) (by decide +kernel)
lemma s385 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(23997277568,10)] (by decide +kernel) (bc s285 ball_nil) (by decide +kernel)
lemma s386 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s262 ball_nil) (by decide +kernel)
lemma s387 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s260 ball_nil) (by decide +kernel)
lemma s388 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(64356335296,12)] (by decide +kernel) (bc (mN (by decide) s358) ball_nil) (by decide +kernel)
lemma s389 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(29451204315,12)] (by decide +kernel) (bc (mN (by decide) s353) ball_nil) (by decide +kernel)
lemma s390 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(27269632000,9)] (by decide +kernel) (bc s271 ball_nil) (by decide +kernel)
lemma s391 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 [(59993190400,11)] (by decide +kernel) (bc (mN (by decide) s352) ball_nil) (by decide +kernel)
lemma s392 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(27269531200,9)] (by decide +kernel) (bc s269 ball_nil) (by decide +kernel)
lemma s393 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(22906490880,9)] (by decide +kernel) (bc s256 ball_nil) (by decide +kernel)
lemma s394 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(64356335296,12)] (by decide +kernel) (bc (mN (by decide) s358) ball_nil) (by decide +kernel)
lemma s395 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(29451204315,12)] (by decide +kernel) (bc (mN (by decide) s353) ball_nil) (by decide +kernel)
lemma s396 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(68719476672,13)] (by decide +kernel) (bc s359 ball_nil) (by decide +kernel)
lemma s397 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(64356089856,10)] (by decide +kernel) (bc s287 ball_nil) (by decide +kernel)
lemma s398 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 [(33814343680,11)] (by decide +kernel) (bc s351 ball_nil) (by decide +kernel)
lemma s399 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(25088061440,10)] (by decide +kernel) (bc s324 ball_nil) (by decide +kernel)
lemma s400 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(23997276160,9)] (by decide +kernel) (bc s259 ball_nil) (by decide +kernel)
lemma s401 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(66537652224,10)] (by decide +kernel) (bc s288 ball_nil) (by decide +kernel)
lemma s402 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x24 [(32220241920,9)] (by decide +kernel) (bc s276 ball_nil) (by decide +kernel)
lemma s403 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(68719472640,12)] (by decide +kernel) (bc s354 ball_nil) (by decide +kernel)
lemma s404 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(23997277568,10)] (by decide +kernel) (bc s284 ball_nil) (by decide +kernel)
lemma s405 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(25088061440,10)] (by decide +kernel) (bc s323 ball_nil) (by decide +kernel)
lemma s406 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(64356335296,12)] (by decide +kernel) (bc s358 ball_nil) (by decide +kernel)
lemma s407 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 [(29451204315,12)] (by decide +kernel) (bc s353 ball_nil) (by decide +kernel)
lemma s408 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) :=
  pR 15088035712 53631441023 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 [(25088061440,10)] (by decide +kernel) (bc s322 ball_nil) (by decide +kernel)
lemma top_cases : SubRefuteFrom 68719476735 INP_ALL 13 :=
  coverTop (masks:=[2015,2031,2039,2043,2045,2046,3039,3055,3063,3067,3069,3070,3551,3567,3575,3579,3581,3582,3807,3823,3831,3835,3837,3838,3935,3951,3959,3963,3965,3966,3999,4015,4023,4027,4029,4030,2047,3071,3583,3839,3967,4031,4063,4079,4087,4091,4093,4094,4095]) (by decide +kernel) (bc s360 (bc s361 (bc s362 (bc s363 (bc s364 (bc s365 (bc s366 (bc s367 (bc s368 (bc s369 (bc s370 (bc s371 (bc s372 (bc s373 (bc s374 (bc s375 (bc s376 (bc s377 (bc s378 (bc s379 (bc s380 (bc s381 (bc s382 (bc s383 (bc s384 (bc s385 (bc s386 (bc s387 (bc s388 (bc s389 (bc s390 (bc s391 (bc s392 (bc s393 (bc s394 (bc s395 (bc s396 (bc s397 (bc s398 (bc s399 (bc s400 (bc s401 (bc s402 (bc s403 (bc s404 (bc s405 (bc s406 (bc s407 (bc s408 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
lemma main_refute : SubRefute 68719476735 13 := subRefute_of_all top_cases

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (15088035712 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (15088035712 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125441__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [1, 18]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [16, 20]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125441__k14_aux

open PEqualNP.Outside.V_meta_125441__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125441__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15088035712 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15088035712 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
