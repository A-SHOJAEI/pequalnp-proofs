import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1988_aux

open Finset

def Good (k : ℕ) (π : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) (A : Finset (Fin k)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (∀ x, u x = none ∨ u x = some (decide (x ∈ A))) ∧
  ∀ x ∈ A, ∀ y : Fin k, π y ≤ π x → y ∈ A

def Gives (k : ℕ) (π : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) (o : Option (Finset (Fin k))) :
    Prop :=
  o.elim (¬ ∃ A, Good k π u A) (fun A => Good k π u A)

noncomputable def Cost (k : ℕ) (u : Fin k → Option Bool) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Fin k)).filter (fun x => (u x).isSome)).card

def Rich (k n b : ℕ) : Prop :=
  ∃ (f : Fin n → (Fin n → Option (Finset (Fin k))) → (Fin k → Option Bool))
    (g : (Fin n → Option (Finset (Fin k))) → Equiv.Perm (Fin k)),
  (∀ i t, Cost k (f i t) ≤ b) ∧
  (∀ (i : Fin n) (s t : Fin n → Option (Finset (Fin k))), (∀ j : Fin n, j < i → s j = t j) →
    f i s = f i t) ∧
  ∀ π t, (∀ i, Gives k π (f i t) (t i)) → g t = π

def Binary (k n : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (f : Fin n → (Fin n → Bool) → (Fin k → Option Bool)) (g : (Fin n → Bool) → Equiv.Perm (Fin k)),
  (∀ (i : Fin n) (s t : Fin n → Bool), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ π t, (∀ i, t i = decide (∃ A, Good k π (f i t) A)) → g t = π

/-! A transcript that answers every question by a rule that only reads earlier answers. -/

theorem fix_exists {α : Type} {n : ℕ} (a : α) (step : Fin n → (Fin n → α) → α)
    (hstep : ∀ i s t, (∀ j : Fin n, j < i → s j = t j) → step i s = step i t) :
    ∃ t : Fin n → α, ∀ i, t i = step i t := by
  classical
  suffices h : ∀ m, ∃ v : Fin n → α, ∀ i : Fin n, i.val < m → v i = step i v by
    obtain ⟨v, hv⟩ := h n
    exact ⟨v, fun i => hv i i.isLt⟩
  intro m
  induction m with
  | zero => exact ⟨fun _ => a, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih
    by_cases hm : m < n
    · refine ⟨Function.update v ⟨m, hm⟩ (step ⟨m, hm⟩ v), ?_⟩
      have agree : ∀ j : Fin n, j.val ≠ m →
          Function.update v ⟨m, hm⟩ (step ⟨m, hm⟩ v) j = v j := by
        intro j hj
        apply Function.update_of_ne
        intro h; apply hj; rw [h]
      intro i hi
      by_cases hi' : i.val < m
      · rw [agree i (by omega), hv i hi']
        apply hstep
        intro j hj
        rw [agree j (by rw [Fin.lt_def] at hj; omega)]
      · have hieq : i = ⟨m, hm⟩ := Fin.ext (by simp; omega)
        subst hieq
        rw [Function.update_self]
        apply hstep
        intro j hj
        rw [agree j (by rw [Fin.lt_def] at hj; simp at hj; omega)]
    · exact ⟨v, fun i hi => hv i (by have := i.isLt; omega)⟩

/-! Two adjacent positions swapped. -/

def sw (k : ℕ) (c : Fin (k - 1)) : Equiv.Perm (Fin k) :=
  Equiv.swap ⟨c.val, by omega⟩ ⟨c.val + 1, by omega⟩

theorem sw_rev (k : ℕ) (c : Fin (k - 1)) (p q : Fin k) (hpq : p < q) (h : sw k c q ≤ sw k c p) :
    p.val = c.val ∧ q.val = c.val + 1 := by
  unfold sw at h
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  rw [Fin.lt_def] at hpq
  split_ifs at h <;> simp only [Fin.ext_iff, Fin.le_def] at * <;> omega

theorem sw_ne (k : ℕ) (c : Fin (k - 1)) : sw k c ≠ 1 := by
  intro h
  have := congrArg (fun e => e ⟨c.val, by omega⟩) h
  simp [sw, Equiv.swap_apply_left] at this

/-! When a prefix agrees with the pins: every pinned-in place comes before every pinned-out one. -/

def Sep (k : ℕ) (π : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) : Prop :=
  ∀ x y, u x = some true → u y = some false → π x < π y

theorem good_iff_sep (k : ℕ) (π : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) :
    (∃ A, Good k π u A) ↔ Sep k π u := by
  classical
  constructor
  · rintro ⟨A, hc, hp⟩ x y hx hy
    have hxA : x ∈ A := by
      rcases hc x with h | h
      · rw [hx] at h; cases h
      · rw [hx] at h; simp at h; exact h
    have hyA : y ∉ A := by
      rcases hc y with h | h
      · rw [hy] at h; cases h
      · rw [hy] at h; simp at h; exact h
    by_contra hlt
    exact hyA (hp x hxA y (not_lt.mp hlt))
  · intro hs
    refine ⟨univ.filter (fun z => ∃ x, u x = some true ∧ π z ≤ π x), ?_, ?_⟩
    · intro z
      rcases hz : u z with _ | b
      · left; rfl
      · right
        cases b
        · simp only [Option.some.injEq]
          symm
          simp only [decide_eq_false_iff_not, mem_filter, mem_univ, true_and, not_exists, not_and]
          intro x hx hle
          exact absurd (hs x z hx hz) (not_lt.mpr hle)
        · simp only [Option.some.injEq]
          symm
          simp only [decide_eq_true_eq, mem_filter, mem_univ, true_and]
          exact ⟨z, hz, le_rfl⟩
    · intro z hz w hw
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      obtain ⟨x, hx, hle⟩ := hz
      exact ⟨x, hx, le_trans hw hle⟩

theorem cons_of_good {k : ℕ} {π : Equiv.Perm (Fin k)} {u : Fin k → Option Bool} {A : Finset (Fin k)}
    (h : Good k π u A) : ∀ x, u x = none ∨ u x = some (decide (x ∈ A)) := by
  classical
  intro x
  rcases h.1 x with h1 | h1
  · exact Or.inl h1
  · right; rw [h1]; simp only [Option.some.injEq, decide_eq_decide]

theorem mem_of_good {k : ℕ} {π : Equiv.Perm (Fin k)} {u : Fin k → Option Bool} {A : Finset (Fin k)}
    (h : Good k π u A) (x : Fin k) (hx : u x = some true) : x ∈ A := by
  classical
  rcases h.1 x with h1 | h1
  · rw [hx] at h1; cases h1
  · rw [hx] at h1; simp at h1; exact h1

theorem nmem_of_good {k : ℕ} {π : Equiv.Perm (Fin k)} {u : Fin k → Option Bool} {A : Finset (Fin k)}
    (h : Good k π u A) (x : Fin k) (hx : u x = some false) : x ∉ A := by
  classical
  rcases h.1 x with h1 | h1
  · rw [hx] at h1; cases h1
  · rw [hx] at h1; simp at h1; exact h1

/-! A permutation of `Fin k` is fixed by its order. -/

theorem rank_eq (k : ℕ) (π : Equiv.Perm (Fin k)) (z : Fin k) :
    (π z).val = (univ.filter (fun w => π w < π z)).card := by
  have : univ.filter (fun w => π w < π z) =
      (univ.filter (fun p : Fin k => p < π z)).map π.symm.toEmbedding := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨π w, h, by simp⟩
    · rintro ⟨p, hp, rfl⟩; simpa using hp
  rw [this, card_map, show (univ.filter (fun p : Fin k => p < π z)) = Iio (π z) by ext; simp,
    Fin.card_Iio]

theorem perm_eq_of_rank (k : ℕ) (h : Fin k → ℕ) (π π' : Equiv.Perm (Fin k))
    (hπ : ∀ z w, h z < h w → π z < π w) (hπ' : ∀ z w, h z < h w → π' z < π' w)
    (hinj : Function.Injective h) : π = π' := by
  have key : ∀ z w, π w < π z ↔ π' w < π' z := by
    intro z w
    by_cases hzw : z = w
    · subst hzw; exact ⟨fun c => absurd c (lt_irrefl _), fun c => absurd c (lt_irrefl _)⟩
    · have hne : h z ≠ h w := fun e => hzw (hinj e)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have a := hπ z w hlt; have b := hπ' z w hlt
        constructor
        · intro c; exact absurd (lt_trans a c) (lt_irrefl _)
        · intro c; exact absurd (lt_trans b c) (lt_irrefl _)
      · exact ⟨fun _ => hπ' w z hlt, fun _ => hπ w z hlt⟩
  ext z
  rw [rank_eq k π z, rank_eq k π' z]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  exact key z w


/-! The counting bound for yes/no answers. -/

theorem part3 (k n : ℕ) (hb : Binary k n) : Nat.factorial k ≤ 2 ^ n := by
  obtain ⟨f, g, hf, hg⟩ := hb
  have hT : ∀ π : Equiv.Perm (Fin k), ∃ t : Fin n → Bool, ∀ i, t i =
      @decide (∃ A, Good k π (f i t) A) (Classical.propDecidable _) := by
    intro π
    exact fix_exists false (fun i t => @decide (∃ A, Good k π (f i t) A) (Classical.propDecidable _))
      (fun i s t h => by rw [hf i s t h])
  choose T hT using hT
  have hinj : Function.Injective T := by
    intro a b hab
    have ha := hg a (T a) (hT a)
    have hb := hg b (T b) (hT b)
    rw [← ha, ← hb, hab]
  have := Fintype.card_le_of_injective T hinj
  simpa [Fintype.card_perm, Fintype.card_fin, Fintype.card_bool] using this

/-! Lower bounds: an adversary that fixes one order. -/

theorem cost_two {k : ℕ} (u : Fin k → Option Bool) (x z : Fin k) (hxz : x ≠ z)
    (hx : (u x).isSome = true) (hz : (u z).isSome = true) : 2 ≤ Cost k u := by
  unfold Cost
  rw [← Finset.card_pair hxz]
  apply Finset.card_le_card
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl <;> simp [hx, hz]

theorem part2a (k n b : ℕ) (hk : 2 ≤ k) (hr : Rich k n b) : 2 ≤ b := by
  classical
  obtain ⟨f, g, hc, ha, hg⟩ := hr
  by_contra hb
  have hb1 : b ≤ 1 := by omega
  let resp : (Fin k → Option Bool) → Option (Finset (Fin k)) :=
    fun u => if ∃ x, u x = some true then some univ else some ∅
  obtain ⟨t, ht⟩ := fix_exists none (fun i t => resp (f i t)) (fun i s t h => by rw [ha i s t h])
  have hall : ∀ π, ∀ i, Gives k π (f i t) (t i) := by
    intro π i
    rw [ht i]
    have hci := (hc i t).trans hb1
    by_cases hx : ∃ x, f i t x = some true
    · simp only [resp, hx, ite_true]
      show Good k π _ _
      obtain ⟨x, hx⟩ := hx
      refine ⟨fun z => ?_, fun z _ y _ => mem_univ y⟩
      by_cases hzx : z = x
      · subst hzx; right; rw [hx]; simp
      · left
        cases hz : f i t z with
        | none => rfl
        | some bb =>
          have := cost_two (f i t) z x hzx (by simp [hz]) (by simp [hx])
          omega
    · simp only [resp, hx, ite_false]
      show Good k π _ _
      refine ⟨fun z => ?_, fun z hz => absurd hz (Finset.notMem_empty z)⟩
      cases hz : f i t z with
      | none => left; rfl
      | some bb =>
        right
        cases bb
        · simp
        · exact absurd ⟨z, hz⟩ hx
  have h1 := hg 1 t (hall 1)
  have h2 := hg (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) t (hall _)
  rw [h1] at h2
  have := congrArg (fun e => e ⟨0, by omega⟩) h2
  simp [Equiv.swap_apply_left] at this

open Classical in
noncomputable def resp (k : ℕ) (σ : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) :
    Option (Finset (Fin k)) :=
  if Good k σ u ∅ then some ∅ else if Good k σ u univ then some univ else
    if h : ∃ A, Good k σ u A then some (Classical.choose h) else none

theorem resp_gives (k : ℕ) (σ : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) :
    Gives k σ u (resp k σ u) := by
  unfold resp
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact Classical.choose_spec h2
  · exact h2

theorem good_empty_any {k : ℕ} {σ τ : Equiv.Perm (Fin k)} {u : Fin k → Option Bool}
    (h : Good k σ u ∅) : Good k τ u ∅ :=
  ⟨h.1, fun x hx => absurd hx (Finset.notMem_empty x)⟩

theorem good_univ_any {k : ℕ} {σ τ : Equiv.Perm (Fin k)} {u : Fin k → Option Bool}
    (h : Good k σ u univ) : Good k τ u univ :=
  ⟨h.1, fun _ _ y _ => mem_univ y⟩

theorem gives_triv (k : ℕ) (σ τ : Equiv.Perm (Fin k)) (u : Fin k → Option Bool)
    (h : Good k σ u ∅ ∨ Good k σ u univ) : Gives k τ u (resp k σ u) := by
  unfold resp
  split_ifs with h0 h1 h2
  · exact good_empty_any h0
  · exact good_univ_any h1
  · rcases h with h | h
    · exact absurd h h0
    · exact absurd h h1
  · rcases h with h | h
    · exact absurd h h0
    · exact absurd h h1

theorem pre_swap {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : Fin (k - 1)) (A : Finset (Fin k))
    (hA : ∀ x ∈ A, ∀ y : Fin k, σ y ≤ σ x → y ∈ A)
    (hn : ¬ ∀ x ∈ A, ∀ y : Fin k, (σ.trans (sw k c)) y ≤ (σ.trans (sw k c)) x → y ∈ A) :
    ∃ x ∈ A, ∃ y, y ∉ A ∧ (σ x).val = c.val ∧ (σ y).val = c.val + 1 := by
  simp only [not_forall] at hn
  obtain ⟨x, hx, y, hle, hy⟩ := hn
  have hlt : σ x < σ y := by
    by_contra h
    exact hy (hA x hx y (not_lt.mp h))
  rw [Equiv.trans_apply, Equiv.trans_apply] at hle
  obtain ⟨h1, h2⟩ := sw_rev k c (σ x) (σ y) hlt hle
  exact ⟨x, hx, y, hy, h1, h2⟩

theorem resp_one (k : ℕ) (σ : Equiv.Perm (Fin k)) (u : Fin k → Option Bool) (c1 c2 : Fin (k - 1))
    (hne : c1 ≠ c2) (h1 : ¬ Gives k (σ.trans (sw k c1)) u (resp k σ u))
    (h2 : ¬ Gives k (σ.trans (sw k c2)) u (resp k σ u)) : False := by
  revert h1 h2
  unfold resp
  split_ifs with H0 H1 H2
  · intro h1 _; exact h1 (good_empty_any H0)
  · intro h1 _; exact h1 (good_univ_any H1)
  · intro h1 h2
    have hA := Classical.choose_spec H2
    set A := Classical.choose H2
    have n1 : ¬ ∀ x ∈ A, ∀ y : Fin k, (σ.trans (sw k c1)) y ≤ (σ.trans (sw k c1)) x → y ∈ A :=
      fun h => h1 ⟨hA.1, h⟩
    have n2 : ¬ ∀ x ∈ A, ∀ y : Fin k, (σ.trans (sw k c2)) y ≤ (σ.trans (sw k c2)) x → y ∈ A :=
      fun h => h2 ⟨hA.1, h⟩
    obtain ⟨x1, hx1, y1, hy1, e1, f1⟩ := pre_swap σ c1 A hA.2 n1
    obtain ⟨x2, hx2, y2, hy2, e2, f2⟩ := pre_swap σ c2 A hA.2 n2
    have hv : c1.val ≠ c2.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hv with hlt | hlt
    · exact hy1 (hA.2 x2 hx2 y1 (by rw [Fin.le_def]; omega))
    · exact hy2 (hA.2 x1 hx1 y2 (by rw [Fin.le_def]; omega))
  · intro h1 h2
    have ns : ¬ Sep k σ u := fun h => H2 ((good_iff_sep k σ u).mpr h)
    simp only [Sep, not_forall] at ns
    obtain ⟨x, y, hx, hy, hxy⟩ := ns
    have hne' : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
    have hyx : σ y < σ x := lt_of_le_of_ne (not_lt.mp hxy) (fun e => hne' (σ.injective e).symm)
    have s1 : Sep k (σ.trans (sw k c1)) u := (good_iff_sep k _ u).mp (not_not.mp h1)
    have s2 : Sep k (σ.trans (sw k c2)) u := (good_iff_sep k _ u).mp (not_not.mp h2)
    have l1 := s1 x y hx hy
    have l2 := s2 x y hx hy
    rw [Equiv.trans_apply, Equiv.trans_apply] at l1 l2
    obtain ⟨a1, _⟩ := sw_rev k c1 (σ y) (σ x) hyx (le_of_lt l1)
    obtain ⟨a2, _⟩ := sw_rev k c2 (σ y) (σ x) hyx (le_of_lt l2)
    exact hne (Fin.ext (by omega))


theorem adv_cover (k n : ℕ) (f : Fin n → (Fin n → Option (Finset (Fin k))) → (Fin k → Option Bool))
    (g : (Fin n → Option (Finset (Fin k))) → Equiv.Perm (Fin k))
    (hg : ∀ π t, (∀ i, Gives k π (f i t) (t i)) → g t = π) (σ : Equiv.Perm (Fin k))
    (t : Fin n → Option (Finset (Fin k))) (ht : ∀ i, t i = resp k σ (f i t)) (c : Fin (k - 1)) :
    ∃ i, ¬ Gives k (σ.trans (sw k c)) (f i t) (t i) := by
  by_contra hno
  simp only [not_exists, not_not] at hno
  have h1 := hg _ t hno
  have h2 := hg σ t (fun i => by rw [ht i]; exact resp_gives k σ (f i t))
  have e : σ.trans (sw k c) = σ := h1.symm.trans h2
  apply sw_ne k c
  ext p
  have := congrArg (fun e' => e' (σ.symm p)) e
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
  simp [this]

open Classical in
theorem adv_card (k n : ℕ) (f : Fin n → (Fin n → Option (Finset (Fin k))) → (Fin k → Option Bool))
    (g : (Fin n → Option (Finset (Fin k))) → Equiv.Perm (Fin k))
    (hg : ∀ π t, (∀ i, Gives k π (f i t) (t i)) → g t = π) (σ : Equiv.Perm (Fin k))
    (t : Fin n → Option (Finset (Fin k))) (ht : ∀ i, t i = resp k σ (f i t)) :
    k - 1 ≤ ∑ i, ((univ : Finset (Fin (k - 1))).filter
      (fun c => ¬ Gives k (σ.trans (sw k c)) (f i t) (t i))).card ∧
    ∀ i, ((univ : Finset (Fin (k - 1))).filter
      (fun c => ¬ Gives k (σ.trans (sw k c)) (f i t) (t i))).card ≤ 1 := by
  classical
  constructor
  · have hu : (univ : Finset (Fin (k - 1))) ⊆ univ.biUnion (fun i => (univ : Finset (Fin (k - 1))).filter
        (fun c => ¬ Gives k (σ.trans (sw k c)) (f i t) (t i))) := by
      intro c _
      obtain ⟨i, hi⟩ := adv_cover k n f g hg σ t ht c
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨i, hi⟩
    calc k - 1 = (univ : Finset (Fin (k - 1))).card := by simp
      _ ≤ _ := card_le_card hu
      _ ≤ _ := card_biUnion_le
  · intro i
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    by_contra hab
    rw [ht i] at ha hb
    exact resp_one k σ (f i t) a b hab ha hb

theorem first_safe (k : ℕ) (hk : 3 ≤ k) (u : Fin k → Option Bool) :
    ∃ σ : Equiv.Perm (Fin k), ∀ c : Fin (k - 1), Gives k (σ.trans (sw k c)) u (resp k σ u) := by
  classical
  by_cases hT : ∃ x, u x = some true
  · by_cases hF : ∃ y, u y = some false
    · obtain ⟨x, hx⟩ := hT
      obtain ⟨y, hy⟩ := hF
      have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
      set c0 : Fin k := ⟨0, by omega⟩ with hc0
      set c2 : Fin k := ⟨2, by omega⟩ with hc2
      set a := Equiv.swap y c0 x with ha
      have hac0 : a ≠ c0 := by
        intro h
        rw [ha, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact hxy h
      have hc02 : c0 ≠ c2 := by simp [hc0, hc2, Fin.ext_iff]
      set σ := (Equiv.swap y c0).trans (Equiv.swap a c2) with hσ
      have hσy : σ y = c0 := by
        rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hac0) hc02
      have hσx : σ x = c2 := by
        rw [hσ, Equiv.trans_apply, ← ha, Equiv.swap_apply_left]
      refine ⟨σ, ?_⟩
      have hyx : σ y < σ x := by rw [hσx, hσy, Fin.lt_def]; simp [hc0, hc2]
      have hresp : resp k σ u = none := by
        have n0 : ¬ Good k σ u ∅ := fun h => absurd (mem_of_good h x hx) (Finset.notMem_empty x)
        have n1 : ¬ Good k σ u univ := fun h => nmem_of_good h y hy (mem_univ y)
        have n2 : ¬ ∃ A, Good k σ u A := by
          rw [good_iff_sep]
          intro hs
          exact absurd (hs x y hx hy) (not_lt.mpr (le_of_lt hyx))
        unfold resp
        simp [n0, n1, n2]
      intro c
      rw [hresp]
      show ¬ ∃ A, Good k (σ.trans (sw k c)) u A
      rw [good_iff_sep]
      intro hs
      have l := hs x y hx hy
      rw [Equiv.trans_apply, Equiv.trans_apply] at l
      obtain ⟨e1, e2⟩ := sw_rev k c (σ y) (σ x) hyx (le_of_lt l)
      rw [hσy] at e1
      rw [hσx] at e2
      simp [hc0, hc2] at e1 e2
      omega
    · refine ⟨1, fun c => gives_triv k 1 _ u (Or.inr ⟨fun z => ?_, fun _ _ y _ => mem_univ y⟩)⟩
      cases hz : u z with
      | none => left; rfl
      | some bb =>
        right
        cases bb
        · exact absurd ⟨z, hz⟩ hF
        · simp
  · refine ⟨1, fun c => gives_triv k 1 _ u (Or.inl ⟨fun z => ?_, fun x hx => absurd hx (Finset.notMem_empty x)⟩)⟩
    cases hz : u z with
    | none => left; rfl
    | some bb =>
      right
      cases bb
      · simp
      · exact absurd ⟨z, hz⟩ hT

theorem part2 (k n b : ℕ) (hk : 2 ≤ k) (hr : Rich k n b) :
    2 ≤ b ∧ k - 1 ≤ n ∧ (3 ≤ k → k ≤ n) := by
  classical
  refine ⟨part2a k n b hk hr, ?_⟩
  obtain ⟨f, g, _, ha, hg⟩ := hr
  have tex : ∀ σ, ∃ t : Fin n → Option (Finset (Fin k)), ∀ i, t i = resp k σ (f i t) :=
    fun σ => fix_exists none (fun i t => resp k σ (f i t)) (fun i s t h => by rw [ha i s t h])
  have hb : k - 1 ≤ n := by
    obtain ⟨t, ht⟩ := tex 1
    obtain ⟨h1, h2⟩ := adv_card k n f g hg 1 t ht
    calc k - 1 ≤ _ := h1
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => h2 i)
      _ = n := by simp
  refine ⟨hb, fun hk3 => ?_⟩
  have hn : 0 < n := by omega
  have hu0 : ∀ t, f ⟨0, hn⟩ t = f ⟨0, hn⟩ (fun _ => none) := fun t =>
    ha ⟨0, hn⟩ t _ (fun j hj => absurd hj (by simp [Fin.lt_def]))
  obtain ⟨σ, hσ⟩ := first_safe k hk3 (f ⟨0, hn⟩ (fun _ => none))
  obtain ⟨t, ht⟩ := tex σ
  obtain ⟨h1, h2⟩ := adv_card k n f g hg σ t ht
  have h0 : ((univ : Finset (Fin (k - 1))).filter
      (fun c => ¬ Gives k (σ.trans (sw k c)) (f ⟨0, hn⟩ t) (t ⟨0, hn⟩))).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c _
    rw [not_not, ht ⟨0, hn⟩, hu0 t]
    exact hσ c
  rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, hn⟩ : Fin n)), h0, zero_add] at h1
  have h3 : ∑ i ∈ (univ : Finset (Fin n)).erase ⟨0, hn⟩, ((univ : Finset (Fin (k - 1))).filter
      (fun c => ¬ Gives k (σ.trans (sw k c)) (f i t) (t i))).card ≤ n - 1 := by
    calc _ ≤ ∑ _i ∈ (univ : Finset (Fin n)).erase ⟨0, hn⟩, 1 := Finset.sum_le_sum (fun i _ => h2 i)
      _ = n - 1 := by simp [card_erase_of_mem]
  omega


/-! The upper bound: a weak order refined by two-pin questions. -/

abbrev St (k : ℕ) := (Fin k → ℕ) × Option (Fin k × Fin k)

open Classical in
noncomputable def pairOf (k : ℕ) (s : St k) : Option (Fin k × Fin k) :=
  match s.2 with
  | some p => some p
  | none => if h : ∃ x y : Fin k, x ≠ y ∧ s.1 x = s.1 y then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h)) else none

def pinOf (k : ℕ) : Option (Fin k × Fin k) → (Fin k → Option Bool)
  | none => fun _ => none
  | some (a, b) => fun z => if z = a then some true else if z = b then some false else none

open Classical in
noncomputable def upd (k : ℕ) (s : St k) (o : Option (Finset (Fin k))) : St k :=
  match pairOf k s, o with
  | none, _ => (fun z => 2 * s.1 z, none)
  | some _, some A => (fun z => 2 * s.1 z + (if z ∈ A then 0 else 1), none)
  | some (a, b), none =>
    if s.2.isSome then (fun z => 2 * s.1 z, none)
    else if (univ.filter (fun z => s.1 z = s.1 a)).card = 2 then
      (fun z => 2 * s.1 z + (if z = a then 1 else 0), none)
    else (fun z => 2 * s.1 z, some (b, a))

noncomputable def stt (k n : ℕ) (t : Fin n → Option (Finset (Fin k))) : ℕ → St k
  | 0 => (fun _ => 0, none)
  | m + 1 => if hm : m < n then upd k (stt k n t m) (t ⟨m, hm⟩) else stt k n t m

theorem stt_congr (k n : ℕ) (s t : Fin n → Option (Finset (Fin k))) :
    ∀ m, (∀ j : Fin n, j.val < m → s j = t j) → stt k n s m = stt k n t m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [stt]
    split_ifs with hm
    · rw [ih (fun j hj => h j (by omega)), h ⟨m, hm⟩ (by simp)]
    · exact ih (fun j hj => h j (by omega))

theorem cost_eq (k : ℕ) (u : Fin k → Option Bool) :
    Cost k u = ((univ : Finset (Fin k)).filter (fun x => (u x).isSome = true)).card := by
  unfold Cost
  convert rfl

theorem cost_pin (k : ℕ) (p : Option (Fin k × Fin k)) : Cost k (pinOf k p) ≤ 2 := by
  rw [cost_eq]
  rcases p with _ | ⟨a, b⟩
  · simp [pinOf]
  · calc _ ≤ ({a, b} : Finset (Fin k)).card := by
          apply card_le_card
          intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz
          by_contra hn
          simp only [mem_insert, mem_singleton, not_or] at hn
          simp [pinOf, hn.1, hn.2] at hz
      _ ≤ 2 := by
          calc _ ≤ ({b} : Finset (Fin k)).card + 1 := card_insert_le _ _
            _ = 2 := by simp

def Inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : St k) : Prop :=
  (∀ z w, s.1 z < s.1 w → σ z < σ w) ∧
  (∀ y x, s.2 = some (y, x) → y ≠ x ∧ s.1 y = s.1 x ∧ σ y < σ x ∧
    3 ≤ (univ.filter (fun z => s.1 z = s.1 x)).card)

theorem pair_spec (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : St k) (hI : Inv k σ s) (a b : Fin k)
    (hp : pairOf k s = some (a, b)) :
    a ≠ b ∧ s.1 a = s.1 b ∧ (s.2 = none ∨ s.2 = some (a, b)) := by
  classical
  unfold pairOf at hp
  rcases hs : s.2 with _ | p
  · rw [hs] at hp
    simp only at hp
    split_ifs at hp with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨(Classical.choose_spec (Classical.choose_spec h)).1,
      (Classical.choose_spec (Classical.choose_spec h)).2, Or.inl rfl⟩
  · rw [hs] at hp
    simp only [Option.some.injEq] at hp
    subst hp
    obtain ⟨h1, h2, _, _⟩ := hI.2 a b hs
    exact ⟨h1, h2, Or.inr rfl⟩

theorem pairOf_none (k : ℕ) (s : St k) (hp : pairOf k s = none) :
    s.2 = none ∧ Function.Injective s.1 := by
  classical
  unfold pairOf at hp
  rcases hs : s.2 with _ | p
  · rw [hs] at hp
    simp only at hp
    split_ifs at hp with h
    refine ⟨rfl, fun x y hxy => ?_⟩
    by_contra hne
    exact h ⟨x, y, hne, hxy⟩
  · rw [hs] at hp
    simp at hp

theorem pin_true (k : ℕ) (a b z : Fin k) (h : pinOf k (some (a, b)) z = some true) : z = a := by
  simp only [pinOf] at h
  split_ifs at h with h1 h2 <;> simp_all

theorem pin_false (k : ℕ) (a b z : Fin k) (h : pinOf k (some (a, b)) z = some false) : z = b := by
  simp only [pinOf] at h
  split_ifs at h with h1 h2 <;> simp_all

theorem gives_some_pin (k : ℕ) (σ : Equiv.Perm (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (A : Finset (Fin k)) (h : Gives k σ (pinOf k (some (a, b))) (some A)) :
    a ∈ A ∧ b ∉ A ∧ ∀ x ∈ A, ∀ y : Fin k, σ y ≤ σ x → y ∈ A := by
  have hg : Good k σ (pinOf k (some (a, b))) A := h
  refine ⟨mem_of_good hg a (by simp [pinOf]), nmem_of_good hg b (by simp [pinOf, Ne.symm hab]), hg.2⟩

theorem gives_none_pin (k : ℕ) (σ : Equiv.Perm (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (h : Gives k σ (pinOf k (some (a, b))) none) : σ b < σ a := by
  have hn : ¬ ∃ A, Good k σ (pinOf k (some (a, b))) A := h
  rw [good_iff_sep] at hn
  by_contra hlt
  apply hn
  intro x y hx hy
  rw [pin_true k a b x hx, pin_false k a b y hy]
  exact lt_of_le_of_ne (not_lt.mp hlt) (fun e => hab (σ.injective e))

theorem card2_eq (k : ℕ) (h : Fin k → ℕ) (a b z : Fin k)
    (hc : (univ.filter (fun w => h w = h a)).card = 2) (hab : a ≠ b) (hb : h b = h a)
    (hz : h z = h a) (hza : z ≠ a) : z = b := by
  by_contra hzb
  have hsub : ({a, b, z} : Finset (Fin k)) ⊆ univ.filter (fun w => h w = h a) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl
    · rfl
    · exact hb
    · exact hz
  have h3 : ({a, b, z} : Finset (Fin k)).card = 3 := by
    rw [card_insert_of_notMem, card_pair (Ne.symm hzb)]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hab, Ne.symm hza⟩
  have := card_le_card hsub
  omega

theorem inv_upd (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : St k) (o : Option (Finset (Fin k)))
    (hI : Inv k σ s) (hG : Gives k σ (pinOf k (pairOf k s)) o) : Inv k σ (upd k s o) := by
  classical
  rcases hp : pairOf k s with _ | ⟨a, b⟩
  · have hu : upd k s o = (fun z => 2 * s.1 z, none) := by
      unfold upd; rw [hp]
    rw [hu]
    refine ⟨fun z w hzw => hI.1 z w (by simp only at hzw; omega), fun y x hyx => by simp at hyx⟩
  · obtain ⟨hab, hhab, hpend⟩ := pair_spec k σ s hI a b hp
    rw [hp] at hG
    rcases o with _ | A
    · have hba := gives_none_pin k σ a b hab hG
      by_cases hs : s.2.isSome
      · have hu : upd k s none = (fun z => 2 * s.1 z, none) := by
          unfold upd; rw [hp]; simp [hs]
        rw [hu]
        refine ⟨fun z w hzw => hI.1 z w (by simp only at hzw; omega), fun y x hyx => by simp at hyx⟩
      · by_cases hc : (univ.filter (fun z => s.1 z = s.1 a)).card = 2
        · have hu : upd k s none = (fun z => 2 * s.1 z + (if z = a then 1 else 0), none) := by
            unfold upd; rw [hp]; simp [hs, hc]
          rw [hu]
          refine ⟨fun z w hzw => ?_, fun y x hyx => by simp at hyx⟩
          simp only at hzw
          by_cases hlt : s.1 z < s.1 w
          · exact hI.1 z w hlt
          · have heq : s.1 z = s.1 w := by split_ifs at hzw <;> omega
            have hwa : w = a := by by_contra hw; split_ifs at hzw <;> omega
            have hza : z ≠ a := by intro hz; split_ifs at hzw <;> omega
            subst hwa
            have := card2_eq k s.1 w b z hc hab hhab.symm heq hza
            subst this
            exact hba
        · have hu : upd k s none = (fun z => 2 * s.1 z, some (b, a)) := by
            unfold upd; rw [hp]; simp [hs, hc]
          rw [hu]
          refine ⟨fun z w hzw => hI.1 z w (by simp only at hzw; omega), fun y x hyx => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hyx
          obtain ⟨rfl, rfl⟩ := hyx
          refine ⟨Ne.symm hab, by simp only; omega, hba, ?_⟩
          have hfe : (univ.filter (fun z => 2 * s.1 z = 2 * s.1 a)) =
              univ.filter (fun z => s.1 z = s.1 a) := by
            ext z; simp only [mem_filter, mem_univ, true_and]; omega
          simp only
          rw [hfe]
          have h2 : 2 ≤ (univ.filter (fun z => s.1 z = s.1 a)).card := by
            rw [← card_pair hab]
            apply card_le_card
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            simp only [mem_filter, mem_univ, true_and]
            rcases hz with rfl | rfl
            · rfl
            · exact hhab.symm
          omega
    · obtain ⟨haA, hbA, hpre⟩ := gives_some_pin k σ a b hab A hG
      have hu : upd k s (some A) = (fun z => 2 * s.1 z + (if z ∈ A then 0 else 1), none) := by
        unfold upd; rw [hp]
      rw [hu]
      refine ⟨fun z w hzw => ?_, fun y x hyx => by simp at hyx⟩
      simp only at hzw
      by_cases hlt : s.1 z < s.1 w
      · exact hI.1 z w hlt
      · have hzA : z ∈ A := by by_contra hz; split_ifs at hzw <;> omega
        have hwA : w ∉ A := by intro hw; split_ifs at hzw <;> omega
        by_contra hle
        exact hwA (hpre z hzA w (not_lt.mp hle))


/-! The potential: each level of size `c ≥ 2` costs `2c - 3`; a pending pair takes one off. -/

def w (c : ℕ) : ℕ := if c ≤ 1 then 0 else 2 * c - 3

theorem w_add (a b : ℕ) : w a + w b ≤ w (a + b) := by
  unfold w; split_ifs <;> omega

theorem w_add1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : w a + w b + 1 ≤ w (a + b) := by
  unfold w; split_ifs <;> omega

theorem w_add2 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h3 : 3 ≤ a + b) : w a + w b + 2 ≤ w (a + b) := by
  unfold w; split_ifs <;> omega

def cnt {k : ℕ} (h : Fin k → ℕ) (v : ℕ) : ℕ := (univ.filter (fun z => h z = v)).card

def Psi {k : ℕ} (M : ℕ) (h : Fin k → ℕ) : ℕ := ∑ v ∈ range M, w (cnt h v)

theorem sum_range_double (F : ℕ → ℕ) (M : ℕ) :
    ∑ v ∈ range (2 * M), F v = ∑ v ∈ range M, (F (2 * v) + F (2 * v + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem cnt_split {k : ℕ} (h d : Fin k → ℕ) (hd : ∀ z, d z ≤ 1) (v : ℕ) :
    cnt (fun z => 2 * h z + d z) (2 * v) =
      ((univ.filter (fun z => h z = v)).filter (fun z => d z = 0)).card ∧
    cnt (fun z => 2 * h z + d z) (2 * v + 1) =
      ((univ.filter (fun z => h z = v)).filter (fun z => ¬ d z = 0)).card := by
  unfold cnt
  constructor
  · congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; have := hd z; omega
  · congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; have := hd z; omega

theorem cnt_sum {k : ℕ} (h d : Fin k → ℕ) (hd : ∀ z, d z ≤ 1) (v : ℕ) :
    cnt (fun z => 2 * h z + d z) (2 * v) + cnt (fun z => 2 * h z + d z) (2 * v + 1) = cnt h v := by
  obtain ⟨h1, h2⟩ := cnt_split h d hd v
  rw [h1, h2, card_filter_add_card_filter_not]
  rfl

theorem psi_step {k : ℕ} (M : ℕ) (h d : Fin k → ℕ) (hd : ∀ z, d z ≤ 1) :
    Psi (2 * M) (fun z => 2 * h z + d z) =
      ∑ v ∈ range M, (w (cnt (fun z => 2 * h z + d z) (2 * v)) +
        w (cnt (fun z => 2 * h z + d z) (2 * v + 1))) := by
  unfold Psi
  exact sum_range_double _ M

theorem psi_le {k : ℕ} (M : ℕ) (h d : Fin k → ℕ) (hd : ∀ z, d z ≤ 1) :
    Psi (2 * M) (fun z => 2 * h z + d z) ≤ Psi M h := by
  rw [psi_step M h d hd]
  unfold Psi
  apply sum_le_sum
  intro v _
  rw [← cnt_sum h d hd v]
  exact w_add _ _

theorem sum_gap (S : Finset ℕ) (f g : ℕ → ℕ) (v0 : ℕ) (h0 : v0 ∈ S) (δ : ℕ)
    (hle : ∀ v ∈ S, f v ≤ g v) (hv0 : f v0 + δ ≤ g v0) : ∑ v ∈ S, f v + δ ≤ ∑ v ∈ S, g v := by
  rw [← add_sum_erase S f h0, ← add_sum_erase S g h0]
  have := sum_le_sum (s := S.erase v0) (fun v hv => hle v (mem_of_mem_erase hv))
  omega

theorem psi_lt {k : ℕ} (M : ℕ) (h d : Fin k → ℕ) (hd : ∀ z, d z ≤ 1) (hM : ∀ z, h z < M)
    (x y : Fin k) (hxy : h x = h y) (hx : d x = 0) (hy : d y = 1) (δ : ℕ)
    (hδ : δ = 1 ∨ (δ = 2 ∧ 3 ≤ cnt h (h x))) :
    Psi (2 * M) (fun z => 2 * h z + d z) + δ ≤ Psi M h := by
  rw [psi_step M h d hd]
  unfold Psi
  apply sum_gap (range M) _ _ (h x) (mem_range.mpr (hM x)) δ
  · intro v _
    rw [← cnt_sum h d hd v]
    exact w_add _ _
  · rw [← cnt_sum h d hd (h x)]
    have c1 : 1 ≤ cnt (fun z => 2 * h z + d z) (2 * h x) := by
      unfold cnt
      apply card_pos.mpr
      exact ⟨x, by simp [hx]⟩
    have c2 : 1 ≤ cnt (fun z => 2 * h z + d z) (2 * h x + 1) := by
      unfold cnt
      apply card_pos.mpr
      exact ⟨y, by simp [hy, hxy]⟩
    rcases hδ with rfl | ⟨rfl, h3⟩
    · exact w_add1 _ _ c1 c2
    · rw [← cnt_sum h d hd (h x)] at h3
      exact w_add2 _ _ c1 c2 h3

theorem psi_pos {k : ℕ} (M : ℕ) (h : Fin k → ℕ) (x : Fin k) (hM : h x < M) :
    w (cnt h (h x)) ≤ Psi M h := by
  unfold Psi
  exact single_le_sum (f := fun v => w (cnt h v)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hM)

theorem psi_init (k : ℕ) (hk : 2 ≤ k) : Psi 1 (fun _ : Fin k => 0) = 2 * k - 3 := by
  unfold Psi cnt w
  simp only [range_one, sum_singleton]
  have hc : (univ.filter (fun _ : Fin k => True)).card = k := by simp
  rw [hc]
  split_ifs <;> omega

/-! What `upd` does to the weak order. -/

def pv {k : ℕ} (s : St k) : ℕ := if s.2 = none then 0 else 1

theorem upd_form (k : ℕ) (s : St k) (o : Option (Finset (Fin k))) :
    ∃ d : Fin k → ℕ, (∀ z, d z ≤ 1) ∧ (upd k s o).1 = fun z => 2 * s.1 z + d z := by
  classical
  unfold upd
  rcases pairOf k s with _ | ⟨a, b⟩
  · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
  · rcases o with _ | A
    · simp only
      split_ifs
      · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
      · exact ⟨fun z => if z = a then 1 else 0, fun z => by (try dsimp only); split_ifs <;> omega, rfl⟩
      · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
    · exact ⟨fun z => if z ∈ A then 0 else 1, fun z => by (try dsimp only); split_ifs <;> omega, rfl⟩

theorem progress (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : St k) (o : Option (Finset (Fin k))) (M : ℕ)
    (hI : Inv k σ s) (hG : Gives k σ (pinOf k (pairOf k s)) o) (hM : ∀ z, s.1 z < M)
    (hni : ¬ Function.Injective s.1) :
    Psi (2 * M) (upd k s o).1 + 1 + pv s ≤ Psi M s.1 + pv (upd k s o) := by
  classical
  rcases hp : pairOf k s with _ | ⟨a, b⟩
  · exact absurd (pairOf_none k s hp).2 hni
  · obtain ⟨hab, hhab, hpend⟩ := pair_spec k σ s hI a b hp
    rw [hp] at hG
    rcases o with _ | A
    · have hba := gives_none_pin k σ a b hab hG
      rcases hpend with hs | hs
      · have hs' : ¬ s.2.isSome := by rw [hs]; simp
        by_cases hc : (univ.filter (fun z => s.1 z = s.1 a)).card = 2
        · have hu : upd k s none = (fun z => 2 * s.1 z + (if z = a then 1 else 0), none) := by
            unfold upd; rw [hp]; simp [hs', hc]
          rw [hu]
          have := psi_lt M s.1 (fun z => if z = a then 1 else 0) (fun z => by (try dsimp only); split_ifs <;> omega) hM
            b a hhab.symm (by simp [Ne.symm hab]) (by simp) 1 (Or.inl rfl)
          simp only [pv, hs]
          simpa using this
        · have hu : upd k s none = (fun z => 2 * s.1 z, some (b, a)) := by
            unfold upd; rw [hp]; simp [hs', hc]
          rw [hu]
          have := psi_le M s.1 (fun _ => 0) (fun _ => Nat.zero_le _)
          simp only [pv, hs]
          simp only [add_zero] at this
          simp
          omega
      · exact absurd ((hI.2 a b hs).2.2.1) (not_lt.mpr (le_of_lt hba))
    · obtain ⟨haA, hbA, _⟩ := gives_some_pin k σ a b hab A hG
      have hu : upd k s (some A) = (fun z => 2 * s.1 z + (if z ∈ A then 0 else 1), none) := by
        unfold upd; rw [hp]
      rw [hu]
      rcases hpend with hs | hs
      · have := psi_lt M s.1 (fun z => if z ∈ A then 0 else 1) (fun z => by (try dsimp only); split_ifs <;> omega) hM
          a b hhab (by simp [haA]) (by simp [hbA]) 1 (Or.inl rfl)
        simp only [pv, hs]
        simpa using this
      · have h3 := (hI.2 a b hs).2.2.2
        have hc : 3 ≤ cnt s.1 (s.1 a) := by unfold cnt; rw [hhab]; exact h3
        have := psi_lt M s.1 (fun z => if z ∈ A then 0 else 1) (fun z => by (try dsimp only); split_ifs <;> omega) hM
          a b hhab (by simp [haA]) (by simp [hbA]) 2 (Or.inr ⟨rfl, hc⟩)
        simp only [pv, hs]
        simp
        omega

/-! The run of the strategy against one order. -/

theorem run (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * k - 3 ≤ n) (t : Fin n → Option (Finset (Fin k)))
    (σ : Equiv.Perm (Fin k))
    (hG : ∀ i : Fin n, Gives k σ (pinOf k (pairOf k (stt k n t i.val))) (t i)) :
    Inv k σ (stt k n t n) ∧ Function.Injective (stt k n t n).1 := by
  have claim : ∀ m, m ≤ n → Inv k σ (stt k n t m) ∧ (∀ z, (stt k n t m).1 z < 2 ^ m) ∧
      (Function.Injective (stt k n t m).1 ∨
        Psi (2 ^ m) (stt k n t m).1 + m ≤ 2 * k - 3 + pv (stt k n t m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨⟨fun z w hzw => by simp [stt] at hzw, fun y x hyx => by simp [stt] at hyx⟩,
        fun z => by simp [stt], Or.inr ?_⟩
      have := psi_init k hk
      simp only [stt, pow_zero, pv]
      simp only [this]
      simp
    | succ m ih =>
      intro hm1
      have hm : m < n := by omega
      obtain ⟨hI, hB, hP⟩ := ih (by omega)
      have hs : stt k n t (m + 1) = upd k (stt k n t m) (t ⟨m, hm⟩) := by
        simp [stt, hm]
      rw [hs]
      have hGm := hG ⟨m, hm⟩
      obtain ⟨d, hd, hform⟩ := upd_form k (stt k n t m) (t ⟨m, hm⟩)
      refine ⟨inv_upd k σ _ _ hI hGm, ?_, ?_⟩
      · intro z
        rw [hform, pow_succ']
        have := hB z; have := hd z
        simp only
        omega
      · by_cases hinj : Function.Injective (stt k n t m).1
        · left
          rw [hform]
          intro z w hzw
          simp only at hzw
          have := hd z; have := hd w
          exact hinj (by omega)
        · right
          rcases hP with hP | hP
          · exact absurd hP hinj
          · have := progress k σ _ (t ⟨m, hm⟩) (2 ^ m) hI hGm hB hinj
            rw [pow_succ']
            omega
  obtain ⟨hI, hB, hP⟩ := claim n le_rfl
  refine ⟨hI, ?_⟩
  rcases hP with hP | hP
  · exact hP
  · by_contra hinj
    have hx : ∃ x y, x ≠ y ∧ (stt k n t n).1 x = (stt k n t n).1 y := by
      by_contra hno
      apply hinj
      intro x y hxy
      by_contra hne
      exact hno ⟨x, y, hne, hxy⟩
    obtain ⟨x, y, hne, hxy⟩ := hx
    have hc2 : 2 ≤ cnt (stt k n t n).1 ((stt k n t n).1 x) := by
      unfold cnt
      rw [← card_pair hne]
      apply card_le_card
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      simp only [mem_filter, mem_univ, true_and]
      rcases hz with rfl | rfl
      · rfl
      · exact hxy.symm
    have hpos := psi_pos (2 ^ n) (stt k n t n).1 x (hB x)
    unfold pv at hP
    split_ifs at hP with hpn
    · unfold w at hpos; split_ifs at hpos <;> omega
    · obtain ⟨⟨y', x'⟩, hyx⟩ := Option.ne_none_iff_exists'.mp hpn
      obtain ⟨_, _, _, h3⟩ := hI.2 y' x' hyx
      have hpos' := psi_pos (2 ^ n) (stt k n t n).1 x' (hB x')
      have : 3 ≤ cnt (stt k n t n).1 ((stt k n t n).1 x') := h3
      unfold w at hpos'; split_ifs at hpos' <;> omega

/-! The two-pin strategy is rich at cost two. -/

theorem part1 (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * k - 3 ≤ n) : Rich k n 2 := by
  classical
  refine ⟨fun i t => pinOf k (pairOf k (stt k n t i.val)),
    fun t => if h : ∃ π : Equiv.Perm (Fin k),
      ∀ i : Fin n, Gives k π (pinOf k (pairOf k (stt k n t i.val))) (t i)
      then Classical.choose h else 1,
    fun i t => cost_pin k _, ?_, ?_⟩
  · intro i s t h
    show pinOf k (pairOf k (stt k n s i.val)) = pinOf k (pairOf k (stt k n t i.val))
    rw [stt_congr k n s t i.val (fun j hj => h j hj)]
  · intro π t hG
    have hG' : ∀ i : Fin n, Gives k π (pinOf k (pairOf k (stt k n t i.val))) (t i) := hG
    have h1 := run k n hk hn t π hG'
    show (if h : ∃ π : Equiv.Perm (Fin k),
      ∀ i : Fin n, Gives k π (pinOf k (pairOf k (stt k n t i.val))) (t i)
      then Classical.choose h else 1) = π
    split_ifs with hex
    · have h2 := run k n hk hn t _ (Classical.choose_spec hex)
      exact perm_eq_of_rank k _ _ _ h2.1.1 h1.1.1 h1.2
    · exact absurd ⟨π, hG'⟩ hex

end PEqualNP.Outside.L_lib_1988_aux

theorem PEqualNP.Outside.L_lib_1988 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 2 ≤ k →
let I := Fin k
let Order := Equiv.Perm I
let Mask := Finset I
let Pin := I → Option Bool
let Out := Option Mask
let good := fun (π : Order) (u : Pin) (A : Mask) =>
  (∀ x, u x = none ∨ u x = some (decide (x ∈ A))) ∧
  ∀ x ∈ A, ∀ y : I, π y ≤ π x → y ∈ A
let gives := fun (π : Order) (u : Pin) (o : Out) =>
  o.elim (¬ ∃ A, good π u A) (fun A => good π u A)
let cost := fun u : Pin => ((Finset.univ : Finset I).filter (fun x => (u x).isSome)).card
let Hist := Fin n → Out
let rich := fun b : Nat => ∃ (f : Fin n → Hist → Pin) (g : Hist → Order),
  (∀ i t, cost (f i t) ≤ b) ∧
  (∀ (i : Fin n) (s t : Hist), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ π t, (∀ i, gives π (f i t) (t i)) → g t = π
let Bits := Fin n → Bool
let binary := ∃ (f : Fin n → Bits → Pin) (g : Bits → Order),
  (∀ (i : Fin n) (s t : Bits), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ π t, (∀ i, t i = decide (∃ A, good π (f i t) A)) → g t = π
(2*k-3 ≤ n → rich 2) ∧
(∀ b, rich b → 2 ≤ b ∧ k-1 ≤ n ∧ (3 ≤ k → k ≤ n)) ∧
(binary → Nat.factorial k ≤ 2^n)) := by
  intro k n hk
  intro I Order Mask Pin Out good gives cost Hist rich Bits binary
  exact ⟨fun hn => PEqualNP.Outside.L_lib_1988_aux.part1 k n hk hn,
    fun b hb => PEqualNP.Outside.L_lib_1988_aux.part2 k n b hk hb,
    fun hb => PEqualNP.Outside.L_lib_1988_aux.part3 k n hb⟩
