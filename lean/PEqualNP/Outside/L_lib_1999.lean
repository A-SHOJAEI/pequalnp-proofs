import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1999_aux
open Finset

variable {k n : ℕ}

def pref (π : Equiv.Perm (Fin k)) (l : Fin (k+1)) : Finset (Fin k) :=
  univ.filter (fun x => (π x).val < l.val)

def tr (π : Equiv.Perm (Fin k)) (s : Fin n → Fin (k+1)) : Fin n → Finset (Fin k) :=
  fun i => pref π (s i)

lemma card_pref (π : Equiv.Perm (Fin k)) (l : Fin (k+1)) : (pref π l).card = l.val := by
  have h1 : (pref π l).card = (univ.filter (fun y : Fin k => y.val < l.val)).card := by
    apply Finset.card_bij (fun x _ => π x)
    · intro x hx; simp [pref] at hx ⊢; exact hx
    · intro a _ b _ h; exact π.injective h
    · intro b hb; refine ⟨π.symm b, ?_, by simp⟩; simp [pref] at hb ⊢; exact hb
  rw [h1, Fin.card_filter_val_lt]; have := l.isLt; omega

lemma tr_inj (π : Equiv.Perm (Fin k)) : Function.Injective (tr (n := n) π) := by
  intro s s' h; funext i
  have := congrArg (fun t => (t i).card) h
  simp only [tr, card_pref] at this; exact Fin.ext this

def Tr (k n : ℕ) : Finset (Fin n → Finset (Fin k)) :=
  (univ : Finset (Equiv.Perm (Fin k) × (Fin n → Fin (k+1)))).image (fun p => tr p.1 p.2)

def C (t : Fin n → Finset (Fin k)) : Finset (Equiv.Perm (Fin k)) :=
  univ.filter (fun π => ∃ s, tr π s = t)

lemma mem_Tr (t : Fin n → Finset (Fin k)) : t ∈ Tr k n ↔ ∃ π s, tr π s = t := by
  simp [Tr]

lemma mem_C (t : Fin n → Finset (Fin k)) (π) : π ∈ C t ↔ ∃ s, tr π s = t := by
  simp [C]

lemma sum_swap (g : Equiv.Perm (Fin k) → (Fin n → Finset (Fin k)) → ℚ) :
    ∑ π, ∑ s, g π (tr π s) = ∑ t ∈ Tr k n, ∑ π ∈ C t, g π t := by
  have h1 : ∀ π, ∑ s, g π (tr π s) = ∑ t ∈ Tr k n, if π ∈ C t then g π t else 0 := by
    intro π
    rw [← Finset.sum_filter]
    have : (Tr k n).filter (fun t => π ∈ C t) = univ.image (tr π) := by
      ext t; simp only [mem_filter, mem_Tr, mem_C, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, s, rfl⟩; exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩; exact ⟨⟨π, s, rfl⟩, s, rfl⟩
    rw [this, Finset.sum_image (fun a _ b _ h => tr_inj π h)]
  rw [Finset.sum_congr rfl (fun π _ => h1 π), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [C, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro π _
  simp only [mem_filter, mem_univ, true_and]

lemma upper (D : (Fin n → Finset (Fin k)) → Equiv.Perm (Fin k) → ℚ)
    (hD : ∀ t, (∀ π, 0 ≤ D t π) ∧ ∑ π, D t π = 1) :
    ∑ π, ∑ s, D (tr π s) π ≤ (Tr k n).card := by
  rw [sum_swap (fun π t => D t π)]
  calc ∑ t ∈ Tr k n, ∑ π ∈ C t, D t π ≤ ∑ t ∈ Tr k n, (1:ℚ) := by
        apply sum_le_sum; intro t _; rw [← (hD t).2]
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro π _ _; exact (hD t).1 π
    _ = _ := by simp

def act (σ : Equiv.Perm (Fin k)) (t : Fin n → Finset (Fin k)) : Fin n → Finset (Fin k) :=
  fun i => (t i).map σ.toEmbedding

lemma tr_mul (π σ : Equiv.Perm (Fin k)) (s : Fin n → Fin (k+1)) :
    tr (π * σ) s = act σ⁻¹ (tr π s) := by
  funext i; ext x
  simp only [tr, act]; rw [Finset.mem_map_equiv, pref, pref, Finset.mem_filter, Finset.mem_filter]
  simp [Equiv.Perm.inv_def]

lemma act_act (σ τ : Equiv.Perm (Fin k)) (t : Fin n → Finset (Fin k)) :
    act σ (act τ t) = act (σ * τ) t := by
  funext i; ext x; simp only [act, Finset.mem_map_equiv, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma act_one (t : Fin n → Finset (Fin k)) : act 1 t = t := by
  funext i; ext x; simp [act, Equiv.Perm.one_def]

lemma card_C_act (σ : Equiv.Perm (Fin k)) (t : Fin n → Finset (Fin k)) :
    (C (act σ t)).card = (C t).card := by
  apply Finset.card_bij' (fun π _ => π * σ) (fun π _ => π * σ⁻¹)
  · intro π hπ; rw [mem_C] at hπ ⊢; obtain ⟨s, hs⟩ := hπ
    exact ⟨s, by rw [tr_mul, hs, act_act, inv_mul_cancel, act_one]⟩
  · intro π hπ; rw [mem_C] at hπ ⊢; obtain ⟨s, hs⟩ := hπ
    exact ⟨s, by rw [tr_mul, hs, inv_inv]⟩
  · intro π _; simp
  · intro π _; simp

def F (π : Equiv.Perm (Fin k)) : ℚ := ∑ s : Fin n → Fin (k+1), 1 / ((C (tr π s)).card : ℚ)

lemma F_mul (π σ : Equiv.Perm (Fin k)) : F (n := n) (π * σ) = F (n := n) π := by
  unfold F; apply Finset.sum_congr rfl; intro s _; rw [tr_mul, card_C_act]

lemma mem_C_tr (π : Equiv.Perm (Fin k)) (s : Fin n → Fin (k+1)) : π ∈ C (tr π s) :=
  (mem_C _ _).2 ⟨s, rfl⟩

lemma sum_F : ∑ π : Equiv.Perm (Fin k), F (n := n) π = (Tr k n).card := by
  unfold F
  rw [sum_swap (fun _ t => 1 / ((C t).card : ℚ))]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro t ht
  obtain ⟨π, s, rfl⟩ := (mem_Tr _).1 ht
  have : 0 < (C (tr π s)).card := Finset.card_pos.2 ⟨π, mem_C_tr π s⟩
  rw [Finset.sum_const, nsmul_eq_mul]; field_simp; simp

lemma F_eq (π : Equiv.Perm (Fin k)) : (Nat.factorial k : ℚ) * F (n := n) π = (Tr k n).card := by
  have h : ∀ τ : Equiv.Perm (Fin k), F (n := n) τ = F (n := n) π := by
    intro τ; have h1 := F_mul (n := n) 1 τ; have h2 := F_mul (n := n) 1 π
    simp only [one_mul] at h1 h2; rw [h1, h2]
  rw [← sum_F, Finset.sum_congr rfl (fun τ _ => h τ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def Dsym (t : Fin n → Finset (Fin k)) (π : Equiv.Perm (Fin k)) : ℚ :=
  if (C t).card = 0 then 1 / (Nat.factorial k : ℚ) else if π ∈ C t then 1 / ((C t).card : ℚ) else 0

lemma Dsym_ok (t : Fin n → Finset (Fin k)) :
    (∀ π, 0 ≤ Dsym t π) ∧ ∑ π, Dsym t π = 1 := by
  refine ⟨fun π => ?_, ?_⟩
  · unfold Dsym; split_ifs <;> positivity
  · unfold Dsym; split_ifs with h
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have : (0:ℚ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
      field_simp
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have : (0:ℚ) < (C t).card := by exact_mod_cast Nat.pos_of_ne_zero h
      field_simp

lemma Dsym_val (π : Equiv.Perm (Fin k)) : ∑ s, Dsym (tr (n := n) π s) π = F (n := n) π := by
  unfold F; apply Finset.sum_congr rfl; intro s _
  have h := mem_C_tr π s
  have : (C (tr π s)).card ≠ 0 := Finset.card_ne_zero.2 ⟨π, h⟩
  unfold Dsym; rw [if_neg this, if_pos h]


section rank
variable {α : Type*} [LinearOrder α]

def rnk (g : Fin k → α) (x : Fin k) : ℕ := (univ.filter (fun y => g y < g x)).card

lemma rnk_lt_k (g : Fin k → α) (x : Fin k) : rnk g x < k := by
  unfold rnk
  have h : (univ.filter (fun y => g y < g x)) ⊂ (univ : Finset (Fin k)) := by
    rw [Finset.ssubset_iff_of_subset (subset_univ _)]
    exact ⟨x, mem_univ _, by simp⟩
  have := Finset.card_lt_card h; simpa using this

lemma rnk_lt (g : Fin k → α) {x y : Fin k} (h : g y < g x) : rnk g y < rnk g x := by
  unfold rnk; apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp [h], by simp⟩
  · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans h

lemma rnk_inj (g : Fin k → α) (hg : Function.Injective g) : Function.Injective (rnk g) := by
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hg h)) with h | h
  · have := rnk_lt g h; omega
  · have := rnk_lt g h; omega

noncomputable def rperm (g : Fin k → α) (hg : Function.Injective g) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun x => (⟨rnk g x, rnk_lt_k g x⟩ : Fin k))
    (Finite.injective_iff_bijective.mp
      (fun x y h => rnk_inj g hg (by simpa using congrArg Fin.val h)))

lemma rperm_val (g : Fin k → α) (hg : Function.Injective g) (x : Fin k) :
    (rperm g hg x).val = rnk g x := rfl
end rank

def lev (j : ℕ) (f : Fin k → Fin (j+1)) (h : Fin (j+2)) : Finset (Fin k) :=
  if h.val < j then univ.filter (fun x => (f x).val ≤ h.val) else if h.val = j then ∅ else univ

def Phi (j : ℕ) (fw : (Fin k → Fin (j+1)) × (Fin n → Fin (j+2))) : Fin n → Finset (Fin k) :=
  fun i => lev j fw.1 (fw.2 i)

def gkey (j : ℕ) (f : Fin k → Fin (j+1)) (x : Fin k) : Lex (Fin (j+1) × Fin k) := toLex (f x, x)

lemma gkey_inj (j : ℕ) (f : Fin k → Fin (j+1)) : Function.Injective (gkey j f) := by
  intro x y h; simp only [gkey, toLex_inj, Prod.mk.injEq] at h; exact h.2

lemma gkey_le (j : ℕ) (f : Fin k → Fin (j+1)) {x y : Fin k} (h : gkey j f y < gkey j f x) :
    f y ≤ f x := by
  simp only [gkey, Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

lemma gkey_lt (j : ℕ) (f : Fin k → Fin (j+1)) {x y : Fin k} (h : f y < f x) :
    gkey j f y < gkey j f x := by
  simp only [gkey, Prod.Lex.toLex_lt_toLex]; exact Or.inl h

def cut (j : ℕ) (f : Fin k → Fin (j+1)) (h : Fin (j+2)) : Fin (k+1) :=
  if h.val < j then
    ⟨(univ.filter (fun y => (f y).val ≤ h.val)).card,
      Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩
  else if h.val = j then 0 else Fin.last k

lemma key_iff (j : ℕ) (f : Fin k → Fin (j+1)) (h : ℕ) (x : Fin k) :
    (f x).val ≤ h ↔ rnk (gkey j f) x < (univ.filter (fun y => (f y).val ≤ h)).card := by
  constructor
  · intro hx; unfold rnk; apply card_lt_card; rw [ssubset_iff_of_subset]
    · exact ⟨x, by simp [hx], by simp⟩
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have := gkey_le j f hy; exact le_trans (Fin.le_def.mp this) hx
  · intro hx; by_contra hc; rw [not_le] at hc
    have hs : (univ.filter (fun y => (f y).val ≤ h)) ⊆
        univ.filter (fun y => gkey j f y < gkey j f x) := by
      intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢
      apply gkey_lt; exact Fin.lt_def.mpr (by omega)
    have := card_le_card hs; unfold rnk at hx; omega

lemma lev_eq_pref (j : ℕ) (f : Fin k → Fin (j+1)) (h : Fin (j+2)) :
    lev j f h = pref (rperm (gkey j f) (gkey_inj j f)) (cut j f h) := by
  unfold lev cut pref
  split_ifs with h1 h2
  · ext x; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, rperm_val]
    exact key_iff j f h x
  · ext x; simp
  · ext x; rw [mem_filter]; simp only [mem_univ, Fin.val_last, true_and, rperm_val, true_iff]
    exact rnk_lt_k _ x

lemma Phi_mem (j : ℕ) (fw : (Fin k → Fin (j+1)) × (Fin n → Fin (j+2))) : Phi j fw ∈ Tr k n :=
  (mem_Tr _).2 ⟨rperm (gkey j fw.1) (gkey_inj j fw.1), fun i => cut j fw.1 (fw.2 i), by
    funext i; simp only [tr, Phi, lev_eq_pref]⟩

def prop (t : Fin n → Finset (Fin k)) : Finset (Finset (Fin k)) :=
  (univ.image t).filter (fun A => A ≠ ∅ ∧ A ≠ univ)

def Hs (j : ℕ) : Finset (Fin (j+2)) := univ.filter (fun h => h.val < j)

def Ontoj (k j : ℕ) : Finset (Fin k → Fin (j+1)) := univ.filter (fun f => Function.Surjective f)

def Wordsj (n j : ℕ) : Finset (Fin n → Fin (j+2)) :=
  univ.filter (fun w => ∀ h : Fin j, ∃ i, (w i).val = h.val)

section levs
variable {j : ℕ} {f : Fin k → Fin (j+1)}

lemma lev_lt (h : Fin (j+2)) (hh : h.val < j) :
    lev j f h = univ.filter (fun x => (f x).val ≤ h.val) := by simp [lev, hh]

lemma lev_j (h : Fin (j+2)) (hh : h.val = j) : lev j f h = ∅ := by simp [lev, hh]

lemma lev_big (h : Fin (j+2)) (hh : h.val = j + 1) : lev j f h = univ := by
  simp [lev, hh]

lemma mem_lev (h : Fin (j+2)) (hh : h.val < j) (x : Fin k) :
    x ∈ lev j f h ↔ (f x).val ≤ h.val := by rw [lev_lt h hh]; simp

lemma lev_ssub_iff (hf : Function.Surjective f) (h h' : Fin (j+2)) (hh : h.val < j)
    (hh' : h'.val < j) : lev j f h ⊂ lev j f h' ↔ h.val < h'.val := by
  constructor
  · intro hs; by_contra hc; rw [not_lt] at hc
    apply (not_subset_of_ssubset hs)
    intro x hx; rw [mem_lev h' hh'] at hx; rw [mem_lev h hh]; omega
  · intro hlt; rw [ssubset_iff_of_subset]
    · obtain ⟨x, hx⟩ := hf ⟨h'.val, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · rw [mem_lev h' hh', hx]
      · rw [mem_lev h hh, hx]; simp only; omega
    · intro x hx; rw [mem_lev h hh] at hx; rw [mem_lev h' hh']; omega

lemma lev_injOn (hf : Function.Surjective f) : Set.InjOn (lev j f) (Hs j : Set (Fin (j+2))) := by
  intro h hh h' hh' he
  simp only [Hs, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hh hh'
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hl | hl
  · have := (lev_ssub_iff hf h h' hh hh').2 hl; rw [he] at this; exact (lt_irrefl _ this)
  · have := (lev_ssub_iff hf h' h hh' hh).2 hl; rw [he] at this; exact (lt_irrefl _ this)

lemma lev_proper (hf : Function.Surjective f) (h : Fin (j+2)) (hh : h.val < j) :
    lev j f h ≠ ∅ ∧ lev j f h ≠ univ := by
  constructor
  · obtain ⟨x, hx⟩ := hf 0
    intro he; have : x ∈ lev j f h := by rw [mem_lev h hh, hx]; simp
    rw [he] at this; simp at this
  · obtain ⟨x, hx⟩ := hf (Fin.last j)
    intro he; have : x ∈ lev j f h := by rw [he]; simp
    rw [mem_lev h hh, hx] at this; simp at this; omega

lemma prop_Phi (hf : Function.Surjective f) {w : Fin n → Fin (j+2)}
    (hw : ∀ h : Fin j, ∃ i, (w i).val = h.val) :
    prop (Phi j (f, w)) = (Hs j).image (lev j f) := by
  ext A; simp only [prop, Phi, mem_filter, mem_image, mem_univ, true_and, Hs]
  constructor
  · rintro ⟨⟨i, rfl⟩, h1, h2⟩
    refine ⟨w i, ?_, rfl⟩
    by_contra hc
    by_cases hj : (w i).val = j
    · exact h1 (lev_j _ hj)
    · exact h2 (lev_big _ (by have := (w i).isLt; omega))
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨i, hi⟩ := hw ⟨h.val, hh⟩
    have : w i = h := Fin.ext hi
    exact ⟨⟨i, by rw [this]⟩, lev_proper hf h hh⟩

lemma nprop_Phi (hf : Function.Surjective f) {w : Fin n → Fin (j+2)}
    (hw : ∀ h : Fin j, ∃ i, (w i).val = h.val) : (prop (Phi j (f, w))).card = j := by
  rw [prop_Phi hf hw, card_image_of_injOn (lev_injOn hf), Hs, Fin.card_filter_val_lt]; omega

lemma recover_f (hf : Function.Surjective f) {w : Fin n → Fin (j+2)}
    (hw : ∀ h : Fin j, ∃ i, (w i).val = h.val) (x : Fin k) :
    (f x).val = ((prop (Phi j (f, w))).filter (fun A => x ∉ A)).card := by
  rw [prop_Phi hf hw, filter_image,
    card_image_of_injOn ((lev_injOn hf).mono (by simp only [coe_filter]; intro a ha; exact ha.1))]
  have : (Hs j).filter (fun h => x ∉ lev j f h) =
      univ.filter (fun h : Fin (j+2) => h.val < (f x).val) := by
    ext h; simp only [Hs, mem_filter, mem_univ, true_and]; constructor
    · rintro ⟨hh, hx⟩; rw [mem_lev h hh] at hx; omega
    · intro hh; have := (f x).isLt
      refine ⟨by omega, ?_⟩; rw [mem_lev h (by omega)]; omega
  rw [this, Fin.card_filter_val_lt]; have := (f x).isLt; omega

end levs

def Wt (t : Fin n → Finset (Fin k)) (i : Fin n) : ℕ :=
  if t i = ∅ then (prop t).card else if t i = univ then (prop t).card + 1
  else ((prop t).filter (fun A => A ⊂ t i)).card

lemma recover_w (hk : 1 ≤ k) {j : ℕ} {f : Fin k → Fin (j+1)} (hf : Function.Surjective f)
    {w : Fin n → Fin (j+2)} (hw : ∀ h : Fin j, ∃ i, (w i).val = h.val) (i : Fin n) :
    (w i).val = Wt (Phi j (f, w)) i := by
  have hP := nprop_Phi hf hw
  have hti : Phi j (f, w) i = lev j f (w i) := rfl
  unfold Wt
  by_cases h1 : (w i).val < j
  · have hp := lev_proper hf (w i) h1
    rw [hti, if_neg hp.1, if_neg hp.2, prop_Phi hf hw, filter_image,
      card_image_of_injOn ((lev_injOn hf).mono (by simp only [coe_filter]; intro a ha; exact ha.1))]
    have : (Hs j).filter (fun h => lev j f h ⊂ lev j f (w i)) =
        univ.filter (fun h : Fin (j+2) => h.val < (w i).val) := by
      ext h; simp only [Hs, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨hh, hs⟩; exact (lev_ssub_iff hf h (w i) hh h1).1 hs
      · intro hh; exact ⟨by omega, (lev_ssub_iff hf h (w i) (by omega) h1).2 hh⟩
    rw [this, Fin.card_filter_val_lt]; omega
  · by_cases h2 : (w i).val = j
    · rw [hti, lev_j _ h2, if_pos rfl, hP]; exact h2
    · have h3 : (w i).val = j + 1 := by have := (w i).isLt; omega
      have hne : (univ : Finset (Fin k)) ≠ ∅ := by
        intro he; have : (⟨0, hk⟩ : Fin k) ∈ (univ : Finset (Fin k)) := mem_univ _
        rw [he] at this; simp at this
      rw [hti, lev_big _ h3, if_neg hne, if_pos rfl, hP]; exact h3

lemma Phi_injOn (hk : 1 ≤ k) (j : ℕ) :
    Set.InjOn (Phi (n := n) (k := k) j)
      (((Ontoj k j ×ˢ Wordsj n j : Finset ((Fin k → Fin (j+1)) × (Fin n → Fin (j+2))))) :
        Set ((Fin k → Fin (j+1)) × (Fin n → Fin (j+2)))) := by
  rintro ⟨f, w⟩ hfw ⟨f', w'⟩ hfw' heq
  simp only [coe_product, Set.mem_prod, Ontoj, Wordsj, coe_filter, mem_univ, true_and,
    Set.mem_setOf_eq] at hfw hfw'
  have e1 : f = f' := funext fun x => Fin.ext (by
    rw [recover_f hfw.1 hfw.2, recover_f hfw'.1 hfw'.2, heq])
  have e2 : w = w' := funext fun i => Fin.ext (by
    rw [recover_w hk hfw.1 hfw.2, recover_w hk hfw'.1 hfw'.2, heq])
  rw [e1, e2]

lemma pref_sub (π : Equiv.Perm (Fin k)) {l l' : Fin (k+1)} (h : l.val ≤ l'.val) :
    pref π l ⊆ pref π l' := by
  intro x hx; simp only [pref, mem_filter, mem_univ, true_and] at hx ⊢; omega

lemma pref_ssub_iff (π : Equiv.Perm (Fin k)) (l l' : Fin (k+1)) :
    pref π l ⊂ pref π l' ↔ l.val < l'.val := by
  constructor
  · intro h; have := card_lt_card h; rwa [card_pref, card_pref] at this
  · intro h; refine Finset.ssubset_iff_subset_ne.2 ⟨pref_sub π h.le, fun e => ?_⟩
    have := congrArg card e; rw [card_pref, card_pref] at this; omega

lemma pref_empty (π : Equiv.Perm (Fin k)) (l : Fin (k+1)) (h : l.val = 0) : pref π l = ∅ :=
  card_eq_zero.1 (by rw [card_pref]; exact h)

lemma pref_univ (π : Equiv.Perm (Fin k)) (l : Fin (k+1)) (h : l.val = k) : pref π l = univ :=
  eq_univ_of_card _ (by rw [card_pref, Fintype.card_fin]; exact h)

lemma Phi_surj (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) (s : Fin n → Fin (k+1)) (j : ℕ)
    (hj : (prop (tr π s)).card = j) :
    ∃ fw ∈ Ontoj k j ×ˢ Wordsj n j, Phi j fw = tr π s := by
  set t := tr π s with ht_def
  set P := prop t with hP_def
  have memP : ∀ A, A ∈ P ↔ (∃ i, t i = A) ∧ A ≠ ∅ ∧ A ≠ univ := by
    intro A; simp [hP_def, prop]
  have formP : ∀ A ∈ P, ∃ l : Fin (k+1), A = pref π l := by
    intro A hA; obtain ⟨⟨i, rfl⟩, _, _⟩ := (memP A).1 hA; exact ⟨s i, rfl⟩
  have chain : ∀ A ∈ P, ∀ B ∈ P, A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB; obtain ⟨l, rfl⟩ := formP A hA; obtain ⟨l', rfl⟩ := formP B hB
    rcases le_total l.val l'.val with h | h
    · exact Or.inl (pref_sub π h)
    · exact Or.inr (pref_sub π h)
  set rk : Finset (Fin k) → ℕ := fun A => (P.filter (fun B => B ⊂ A)).card with hrk
  have rk_lt : ∀ A ∈ P, rk A < j := by
    intro A hA; rw [← hj]; apply card_lt_card; rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨A, hA, by simp⟩
  have rk_strict : ∀ A ∈ P, ∀ B ∈ P, A ⊂ B → rk A < rk B := by
    intro A hA B hB hAB; apply card_lt_card; rw [ssubset_iff_of_subset]
    · exact ⟨A, by simp [hA, hAB], by simp⟩
    · intro C hC; simp only [mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.trans hAB⟩
  have rk_inj : ∀ A ∈ P, ∀ B ∈ P, rk A = rk B → A = B := by
    intro A hA B hB he; by_contra hne
    rcases chain A hA B hB with h | h
    · have := rk_strict A hA B hB (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩); omega
    · have := rk_strict B hB A hA (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hne⟩); omega
  have rk_surj : ∀ h < j, ∃ A ∈ P, rk A = h := by
    intro h hh
    have := surj_on_of_inj_on_of_card_le (s := P) (t := range j) (fun A _ => rk A)
      (fun A hA => mem_range.2 (rk_lt A hA)) (fun A B hA hB he => rk_inj A hA B hB he)
      (by simp [hj])
    obtain ⟨A, hA, he⟩ := this h (mem_range.2 hh); exact ⟨A, hA, he.symm⟩
  have wit : ∀ l : Fin (k+1), 0 < l.val → ∃ x : Fin k, ∀ B ∈ P, (x ∉ B ↔ B ⊂ pref π l) := by
    intro l hl
    refine ⟨π.symm ⟨l.val - 1, by omega⟩, ?_⟩
    intro B hB; obtain ⟨l', rfl⟩ := formP B hB
    rw [pref_ssub_iff]; simp only [pref, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    omega
  have fv_le : ∀ x : Fin k, (P.filter (fun A => x ∉ A)).card < j + 1 := by
    intro x; have := card_filter_le P (fun A => x ∉ A); omega
  have wv_lt : ∀ i, (if t i = ∅ then j else if t i = univ then j+1 else rk (t i)) < j + 2 := by
    intro i; split_ifs with h1 h2
    · omega
    · omega
    · have := rk_lt (t i) ((memP _).2 ⟨⟨i, rfl⟩, h1, h2⟩); omega
  let f : Fin k → Fin (j+1) := fun x => ⟨(P.filter (fun A => x ∉ A)).card, fv_le x⟩
  let w : Fin n → Fin (j+2) := fun i =>
    ⟨if t i = ∅ then j else if t i = univ then j+1 else rk (t i), wv_lt i⟩
  have hwv : ∀ i, (w i).val = if t i = ∅ then j else if t i = univ then j+1 else rk (t i) :=
    fun i => rfl
  have hfv : ∀ x, (f x).val = (P.filter (fun A => x ∉ A)).card := fun x => rfl
  refine ⟨(f, w), ?_, ?_⟩
  · simp only [mem_product, Ontoj, Wordsj, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_cases hh : h.val < j
      · obtain ⟨A, hA, hrkA⟩ := rk_surj h.val hh
        obtain ⟨l, rfl⟩ := formP A hA
        have hl : 0 < l.val := by
          by_contra h0
          exact ((memP _).1 hA).2.1 (pref_empty π l (by omega))
        obtain ⟨x, hx⟩ := wit l hl
        refine ⟨x, Fin.ext ?_⟩; rw [hfv, ← hrkA]; apply congrArg card; apply filter_congr
        intro B hB; exact hx B hB
      · have hh' : h.val = j := by have := h.isLt; omega
        obtain ⟨x, hx⟩ := wit (Fin.last k) (by simp only [Fin.val_last]; omega)
        refine ⟨x, Fin.ext ?_⟩; rw [hfv, hh', ← hj]; apply congrArg card
        apply filter_true_of_mem
        intro B hB; rw [hx B hB, pref_univ π (Fin.last k) (by simp)]
        exact Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, ((memP B).1 hB).2.2⟩
    · intro h
      obtain ⟨A, hA, hrkA⟩ := rk_surj h.val h.isLt
      obtain ⟨⟨i, hi⟩, h1, h2⟩ := (memP A).1 hA
      refine ⟨i, ?_⟩
      rw [hwv, if_neg (by rw [hi]; exact h1), if_neg (by rw [hi]; exact h2), hi]; exact hrkA
  · funext i
    show lev j f (w i) = t i
    by_cases h1 : t i = ∅
    · rw [lev_j _ (by rw [hwv, if_pos h1]), h1]
    · by_cases h2 : t i = univ
      · rw [lev_big _ (by rw [hwv, if_neg h1, if_pos h2]), h2]
      · have hP : t i ∈ P := (memP _).2 ⟨⟨i, rfl⟩, h1, h2⟩
        have hw' : (w i).val = rk (t i) := by rw [hwv, if_neg h1, if_neg h2]
        rw [lev_lt _ (by rw [hw']; exact rk_lt _ hP)]
        ext x; simp only [mem_filter, mem_univ, true_and]; rw [hw', hfv]
        constructor
        · intro hle; by_contra hx
          have hs : P.filter (fun B => B ⊂ t i) ⊂ P.filter (fun A => x ∉ A) := by
            rw [ssubset_iff_of_subset]
            · exact ⟨t i, by simp [hP, hx], by simp⟩
            · intro B hB; simp only [mem_filter] at hB ⊢
              exact ⟨hB.1, fun hxB => hx (hB.2.subset hxB)⟩
          have := card_lt_card hs; simp only [hrk] at hle; omega
        · intro hx; apply card_le_card; intro B hB; simp only [mem_filter] at hB ⊢
          refine ⟨hB.1, ?_⟩
          rcases chain B hB.1 (t i) hP with h | h
          · exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hB.2 (e ▸ hx)⟩
          · exact absurd (h hx) hB.2

lemma nprop_lt (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) (s : Fin n → Fin (k+1)) :
    (prop (tr π s)).card < k := by
  have h1 : (prop (tr π s)).card ≤ (Finset.Ioo 0 k).card := by
    apply card_le_card_of_injOn (fun A => A.card)
    · intro A hA
      rw [mem_coe] at hA; rw [mem_coe]
      simp only [prop, mem_filter, mem_image, mem_univ, true_and] at hA
      obtain ⟨⟨i, rfl⟩, h1, h2⟩ := hA
      simp only [mem_Ioo, tr, card_pref]
      constructor
      · by_contra h; exact h1 (pref_empty π _ (by omega))
      · by_contra h; exact h2 (pref_univ π _ (by have := (s i).isLt; omega))
    · intro A hA B hB he
      rw [mem_coe] at hA hB
      simp only [prop, mem_filter, mem_image, mem_univ, true_and] at hA hB
      obtain ⟨⟨i, rfl⟩, _, _⟩ := hA; obtain ⟨⟨i', rfl⟩, _, _⟩ := hB
      simp only [tr, card_pref] at he ⊢; rw [Fin.ext he]
  simp only [Nat.card_Ioo] at h1; omega

lemma card_fiber (hk : 1 ≤ k) (j : ℕ) :
    ((Tr k n).filter (fun t => (prop t).card = j)).card = (Wordsj n j).card * (Ontoj k j).card := by
  have : (Tr k n).filter (fun t => (prop t).card = j) = (Ontoj k j ×ˢ Wordsj n j).image (Phi j) := by
    ext t; simp only [mem_filter, mem_image]; constructor
    · rintro ⟨ht, hj⟩; obtain ⟨π, s, rfl⟩ := (mem_Tr _).1 ht
      obtain ⟨fw, hfw, he⟩ := Phi_surj hk π s j hj; exact ⟨fw, hfw, he⟩
    · rintro ⟨⟨f, w⟩, hfw, rfl⟩
      simp only [mem_product, Ontoj, Wordsj, mem_filter, mem_univ, true_and] at hfw
      exact ⟨Phi_mem j (f, w), nprop_Phi hfw.1 hfw.2⟩
  rw [this, card_image_of_injOn (Phi_injOn hk j), card_product, mul_comm]

lemma card_Tr (hk : 1 ≤ k) :
    (Tr k n).card = ∑ j ∈ range k, (Wordsj n j).card * (Ontoj k j).card := by
  rw [card_eq_sum_card_fiberwise (f := fun t => (prop t).card) (t := range k)]
  · exact sum_congr rfl (fun j _ => card_fiber hk j)
  · intro t ht; rw [mem_coe] at ht; obtain ⟨π, s, rfl⟩ := (mem_Tr _).1 ht
    rw [mem_coe, mem_range]; exact nprop_lt hk π s

end PEqualNP.Outside.L_lib_1999_aux

theorem PEqualNP.Outside.L_lib_1999 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 1 ≤ k →
let V := Fin k
let Order := Equiv.Perm V
let A := Finset V
let Cut := Fin (k+1)
let pref := fun (π : Order) (l : Cut) => (Finset.univ : A).filter (fun x => (π x).val < l.val)
let Trace := Fin n → A
let words := fun j : Nat =>
  ((Finset.univ : Finset (Fin n → Fin (j+2))).filter
    (fun s => ∀ h : Fin j, ∃ i, (s i).val = h.val)).card
let onto := fun j : Nat =>
  ((Finset.univ : Finset (V → Fin (j+1))).filter (fun s => Function.Surjective s)).card
let M := (Finset.range k).sum (fun j => words j * onto j)
∀ v : ℚ,
(∃ D : Trace → Order → ℚ,
  (∀ t, (∀ π, 0 ≤ D t π) ∧ Finset.univ.sum (D t) = 1) ∧
  ∀ π, v * ((k+1 : Nat) : ℚ)^n ≤
    (Finset.univ : Finset (Fin n → Cut)).sum (fun s => D (fun i => pref π (s i)) π)) ↔
v * (Nat.factorial k : ℚ) * ((k+1 : Nat) : ℚ)^n ≤ (M : ℚ)) := by
  intro k n hk
  intro V Order A Cut pref' Trace words onto M v
  have hpref : ∀ π l, pref' π l = PEqualNP.Outside.L_lib_1999_aux.pref π l := by
    intro π l; ext x
    simp only [pref', PEqualNP.Outside.L_lib_1999_aux.pref, Finset.mem_filter]
  have htr : ∀ (π : Equiv.Perm (Fin k)) (s : Fin n → Fin (k+1)),
      (fun i => pref' π (s i)) = PEqualNP.Outside.L_lib_1999_aux.tr π s := by
    intro π s; funext i; exact hpref π (s i)
  have hw : ∀ j, words j = (PEqualNP.Outside.L_lib_1999_aux.Wordsj n j).card := by
    intro j; simp only [words, PEqualNP.Outside.L_lib_1999_aux.Wordsj]; congr 1; ext s; simp
  have ho : ∀ j, onto j = (PEqualNP.Outside.L_lib_1999_aux.Ontoj k j).card := by
    intro j; simp only [onto, PEqualNP.Outside.L_lib_1999_aux.Ontoj]; congr 1; ext s; simp
  have hM : M = (PEqualNP.Outside.L_lib_1999_aux.Tr k n).card := by
    rw [PEqualNP.Outside.L_lib_1999_aux.card_Tr hk]
    exact Finset.sum_congr rfl (fun j _ => by rw [hw, ho])
  constructor
  · rintro ⟨D, hD, hv⟩
    have hD' : ∀ t, (∀ π, 0 ≤ D t π) ∧ ∑ π, D t π = 1 := by
      intro t; refine ⟨(hD t).1, ?_⟩; convert (hD t).2 using 2; ext; simp
    have h1 : ∀ π, v * ((k+1 : ℕ) : ℚ)^n ≤ ∑ s, D (PEqualNP.Outside.L_lib_1999_aux.tr π s) π := by
      intro π; convert hv π using 3 with s
      rw [htr π s]
    have h2 := (Finset.sum_le_sum (fun π (_ : π ∈ Finset.univ) => h1 π)).trans
      (PEqualNP.Outside.L_lib_1999_aux.upper D hD')
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at h2
    rw [hM]
    calc v * (Nat.factorial k : ℚ) * ((k+1 : ℕ) : ℚ)^n
        = (Nat.factorial k : ℚ) * (v * ((k+1 : ℕ) : ℚ)^n) := by ring
      _ ≤ _ := h2
  · intro h
    refine ⟨PEqualNP.Outside.L_lib_1999_aux.Dsym, fun t =>
      ⟨(PEqualNP.Outside.L_lib_1999_aux.Dsym_ok t).1, by
        convert (PEqualNP.Outside.L_lib_1999_aux.Dsym_ok t).2 using 2; ext; simp⟩, fun π => ?_⟩
    have e2 := PEqualNP.Outside.L_lib_1999_aux.F_eq (n := n) π
    have hpos : (0:ℚ) < (Nat.factorial k : ℚ) := by exact_mod_cast Nat.factorial_pos k
    rw [hM] at h
    have key : v * ((k+1 : ℕ) : ℚ)^n ≤
        ∑ s : Fin n → Fin (k+1), PEqualNP.Outside.L_lib_1999_aux.Dsym (PEqualNP.Outside.L_lib_1999_aux.tr π s) π := by
      rw [PEqualNP.Outside.L_lib_1999_aux.Dsym_val π]
      apply le_of_mul_le_mul_left _ hpos
      calc (Nat.factorial k : ℚ) * (v * ((k+1 : ℕ) : ℚ)^n)
          = v * (Nat.factorial k : ℚ) * ((k+1 : ℕ) : ℚ)^n := by ring
        _ ≤ _ := h
        _ = _ := e2.symm
    convert key using 3 with s
    rw [htr π s]
