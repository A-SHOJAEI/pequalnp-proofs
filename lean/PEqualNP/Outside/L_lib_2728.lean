import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2728

theorem kk (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    refine le_trans ?_ h
    exact Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (s := Finset.range (k + 1)) (fun i _ => by positivity) (Finset.self_mem_range_succ k)
  have h3 : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have e : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) k
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4 : (k : ℝ) ^ k ≤ 3 ^ k * (k.factorial : ℝ) := by
    have := h1.trans h3
    rwa [div_le_iff₀ hf] at this
  exact_mod_cast h4

theorem term_bound (n m k : ℕ) (hk : 2 * k ≤ n) (hm : 3 * n ≤ 4 * m) :
    2 ^ k * (n.choose k * m.choose k * (k ^ 10) ^ k) ≤ (m ^ 10) ^ k := by
  have ha : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hb : k.factorial * m.choose k ≤ m ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  have hc := kk k
  have hd : 18 * n * k ^ 8 ≤ m ^ 9 := by
    have h1 : (2 * k) ^ 8 ≤ n ^ 8 := Nat.pow_le_pow_left hk 8
    have h2 : (3 * n) ^ 9 ≤ (4 * m) ^ 9 := Nat.pow_le_pow_left hm 9
    have h3 : 262144 * (18 * n * k ^ 8) ≤ 262144 * m ^ 9 := by
      calc 262144 * (18 * n * k ^ 8) = 18432 * n * (2 * k) ^ 8 := by ring
        _ ≤ 18432 * n * n ^ 8 := Nat.mul_le_mul_left _ h1
        _ ≤ 19683 * n * n ^ 8 := by
            apply Nat.mul_le_mul_right
            omega
        _ = (3 * n) ^ 9 := by ring
        _ ≤ (4 * m) ^ 9 := h2
        _ = 262144 * m ^ 9 := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
  have hd' : 2 ^ k * 3 ^ k * 3 ^ k * n ^ k * (k ^ 8) ^ k ≤ (m ^ 9) ^ k := by
    have := Nat.pow_le_pow_left hd k
    rwa [show (18 : ℕ) = 2 * 3 * 3 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow] at this
  have hpos : 0 < k.factorial * k.factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc k.factorial * k.factorial * (2 ^ k * (n.choose k * m.choose k * (k ^ 10) ^ k))
      = 2 ^ k * (k.factorial * n.choose k) * (k.factorial * m.choose k) * (k ^ 8) ^ k
          * (k ^ k * k ^ k) := by ring
    _ ≤ 2 ^ k * n ^ k * m ^ k * (k ^ 8) ^ k
          * ((3 ^ k * k.factorial) * (3 ^ k * k.factorial)) := by gcongr
    _ = (2 ^ k * 3 ^ k * 3 ^ k * n ^ k * (k ^ 8) ^ k) * (m ^ k * (k.factorial * k.factorial)) := by
        ring
    _ ≤ (m ^ 9) ^ k * (m ^ k * (k.factorial * k.factorial)) := Nat.mul_le_mul_right _ hd'
    _ = k.factorial * k.factorial * (m ^ 10) ^ k := by ring

theorem geo_sum (t : ℕ → ℕ) (M : ℕ) (hM : 0 < M) (K : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ K → 2 ^ k * t k ≤ M) :
    ∑ k ∈ Finset.Icc 1 K, t k < M := by
  have key : ∀ K, (∀ k, 1 ≤ k → k ≤ K → 2 ^ k * t k ≤ M) →
      2 ^ K * (∑ k ∈ Finset.Icc 1 K, t k) + M ≤ 2 ^ K * M := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro h
      have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
      have h2 := h (K + 1) (by omega) le_rfl
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
      rw [pow_succ] at h2 ⊢
      nlinarith [h1, h2]
  have h1 := key K h
  by_contra hcon
  rw [not_lt] at hcon
  have h2 : 2 ^ K * M ≤ 2 ^ K * ∑ k ∈ Finset.Icc 1 K, t k := Nat.mul_le_mul_left _ hcon
  omega

def Bad (n m : ℕ) (A : Finset (Fin n)) (B : Finset (Fin m)) : Finset (Fin n → Fin 10 → Fin m) :=
  Fintype.piFinset (fun a => if a ∈ A then Fintype.piFinset (fun _ : Fin 10 => B) else Finset.univ)

theorem mem_Bad {n m : ℕ} (A : Finset (Fin n)) (B : Finset (Fin m)) (f : Fin n → Fin 10 → Fin m) :
    f ∈ Bad n m A B ↔ ∀ a ∈ A, ∀ c, f a c ∈ B := by
  unfold Bad
  rw [Fintype.mem_piFinset]
  constructor
  · intro h a ha c
    have := h a
    rw [if_pos ha, Fintype.mem_piFinset] at this
    exact this c
  · intro h a
    by_cases ha : a ∈ A
    · rw [if_pos ha, Fintype.mem_piFinset]
      exact h a ha
    · rw [if_neg ha]
      exact Finset.mem_univ _

theorem card_Bad {n m : ℕ} (A : Finset (Fin n)) (B : Finset (Fin m)) :
    (Bad n m A B).card = (B.card ^ 10) ^ A.card * (m ^ 10) ^ (n - A.card) := by
  unfold Bad
  rw [Fintype.card_piFinset]
  have h0 : ∀ a : Fin n, (if a ∈ A then Fintype.piFinset (fun _ : Fin 10 => B)
      else (Finset.univ : Finset (Fin 10 → Fin m))).card = if a ∈ A then B.card ^ 10 else m ^ 10 := by
    intro a
    split_ifs
    · rw [Fintype.card_piFinset]
      simp
    · simp
  rw [Finset.prod_congr rfl (fun a _ => h0 a)]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun a : Fin n => a ∈ A)).card = A.card := by
    congr 1
    ext a
    simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun a : Fin n => a ∈ A)
  rw [Finset.card_univ, Fintype.card_fin, h1] at h2
  have h3 : (Finset.univ.filter (fun a : Fin n => ¬ a ∈ A)).card = n - A.card := by omega
  rw [h1, h3]

theorem expander (n m : ℕ) (hm : 3 * n ≤ 4 * m) (hn : 0 < n) :
    ∃ f : Fin n → Fin 10 → Fin m, ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∀ B : Finset (Fin m), (∀ a ∈ A, ∀ c, f a c ∈ B) → A.card ≤ B.card := by
  have hm0 : 0 < m := by omega
  let U : Finset (Fin n → Fin 10 → Fin m) :=
    (Finset.Icc 1 (n / 2)).biUnion (fun k =>
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))) ×ˢ
        (Finset.powersetCard k (Finset.univ : Finset (Fin m)))).biUnion
        (fun p => Bad n m p.1 p.2))
  have hU : U.card < (Finset.univ : Finset (Fin n → Fin 10 → Fin m)).card := by
    have h1 : U.card ≤ ∑ k ∈ Finset.Icc 1 (n / 2),
        n.choose k * m.choose k * ((k ^ 10) ^ k * (m ^ 10) ^ (n - k)) := by
      refine le_trans Finset.card_biUnion_le ?_
      apply Finset.sum_le_sum
      intro k hk
      refine le_trans Finset.card_biUnion_le ?_
      have hconst : ∀ p ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))) ×ˢ
          (Finset.powersetCard k (Finset.univ : Finset (Fin m))),
          (Bad n m p.1 p.2).card = (k ^ 10) ^ k * (m ^ 10) ^ (n - k) := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
        rw [card_Bad, hp.1.2, hp.2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product,
        Finset.card_powersetCard, Finset.card_powersetCard]
      simp
    have h2 : ∑ k ∈ Finset.Icc 1 (n / 2),
        n.choose k * m.choose k * ((k ^ 10) ^ k * (m ^ 10) ^ (n - k)) < (m ^ 10) ^ n := by
      apply geo_sum _ _ (by positivity)
      intro k hk1 hk2
      have hk : 2 * k ≤ n := by omega
      have := term_bound n m k hk hm
      calc 2 ^ k * (n.choose k * m.choose k * ((k ^ 10) ^ k * (m ^ 10) ^ (n - k)))
          = (2 ^ k * (n.choose k * m.choose k * (k ^ 10) ^ k)) * (m ^ 10) ^ (n - k) := by ring
        _ ≤ (m ^ 10) ^ k * (m ^ 10) ^ (n - k) := Nat.mul_le_mul_right _ this
        _ = (m ^ 10) ^ n := by
            rw [← pow_add]
            congr 1
            omega
    have h3 : (Finset.univ : Finset (Fin n → Fin 10 → Fin m)).card = (m ^ 10) ^ n := by
      rw [Finset.card_univ]
      simp
    omega
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨f, ?_⟩
  intro A hA B hB
  by_contra hlt
  rw [not_le] at hlt
  have hAm : A.card ≤ (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B', hBB', -, hB'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B) hlt.le hAm
  apply hf
  rw [Finset.mem_biUnion]
  refine ⟨A.card, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    constructor
    · omega
    · omega
  · rw [Finset.mem_biUnion]
    refine ⟨(A, B'), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, rfl⟩, ⟨Finset.subset_univ _, hB'⟩⟩
    · rw [mem_Bad]
      intro a ha c
      exact hBB' (hB a ha c)

noncomputable def od {V : Type} (F : Finset (V × V)) (v : V) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (F.filter (fun e => e.1 = v)).card

noncomputable def idg {V : Type} (F : Finset (V × V)) (v : V) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (F.filter (fun e => e.2 = v)).card

noncomputable def ind (P : Prop) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  exact if_pos h

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind
  exact if_neg h

@[simp] theorem ind_true : ind True = 1 := ind_pos trivial

@[simp] theorem ind_false : ind False = 0 := ind_neg id

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

def Route {V : Type} {n : ℕ} (src snk : Fin n → V) (F : Finset (V × V))
    (S T : Finset (Fin n)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ v : V,
    let inc := (F.filter (fun e => e.2 = v)).card
    let out := (F.filter (fun e => e.1 = v)).card
    inc ≤ 1 ∧ out ≤ 1 ∧
      out + (if v ∈ T.image snk then 1 else 0) =
      inc + (if v ∈ S.image src then 1 else 0)

def Router (n : ℕ) (V : Type) (src snk : Fin n → V) (c : ℕ) : Prop :=
  ∃ G : Finset (V × V), G.card ≤ c ∧
    ((∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)) ∧
      ∃ ht : V → ℕ, ∀ e ∈ G, ht e.1 < ht e.2) ∧
    ∀ S T : Finset (Fin n), S.card = T.card →
      ∃ F : Finset (V × V), F ⊆ G ∧ Route src snk F S T

theorem route_iff {V : Type} {n : ℕ} (src snk : Fin n → V) (F : Finset (V × V))
    (S T : Finset (Fin n)) :
    Route src snk F S T ↔ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      ∀ v : V, idg F v ≤ 1 ∧ od F v ≤ 1 ∧
        od F v + ind (v ∈ T.image snk) = idg F v + ind (v ∈ S.image src)) := Iff.rfl

open Classical in
theorem ind_mem_image {V : Type} {n : ℕ} (snk : Fin n → V) (T : Finset (Fin n)) (v : V) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      ind (v ∈ T.image snk)) = ind (∃ j ∈ T, snk j = v) :=
  ind_congr Finset.mem_image

theorem route_iff' {V : Type} {n : ℕ} (src snk : Fin n → V) (F : Finset (V × V))
    (S T : Finset (Fin n)) :
    Route src snk F S T ↔ ∀ v : V, idg F v ≤ 1 ∧ od F v ≤ 1 ∧
      od F v + ind (∃ j ∈ T, snk j = v) = idg F v + ind (∃ i ∈ S, src i = v) := by
  rw [route_iff]
  apply forall_congr'
  intro v
  rw [ind_mem_image, ind_mem_image]

open Classical in
theorem od_zero {V : Type} (F : Finset (V × V)) (v : V) (h : ∀ e ∈ F, e.1 ≠ v) : od F v = 0 := by
  unfold od
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact h e he

open Classical in
theorem idg_zero {V : Type} (F : Finset (V × V)) (v : V) (h : ∀ e ∈ F, e.2 ≠ v) :
    idg F v = 0 := by
  unfold idg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact h e he

open Classical in
theorem od_union {V : Type} [DecidableEq (V × V)] (A B : Finset (V × V)) (h : Disjoint A B)
    (v : V) : od (A ∪ B) v = od A v + od B v := by
  unfold od
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

open Classical in
theorem idg_union {V : Type} [DecidableEq (V × V)] (A B : Finset (V × V)) (h : Disjoint A B)
    (v : V) : idg (A ∪ B) v = idg A v + idg B v := by
  unfold idg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem disj_of {α : Type} (A B : Finset α) (p : α → Prop) (h1 : ∀ e ∈ A, p e)
    (h2 : ∀ e ∈ B, ¬ p e) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact h2 e he2 (h1 e he1)

theorem od_match {ι V : Type} [DecidableEq (V × V)] (I : Finset ι) (a b : ι → V)
    (ha : Set.InjOn a I) (v : V) :
    od (I.image (fun i => (a i, b i))) v = ind (∃ i ∈ I, a i = v) := by
  rcases Classical.em (∃ i ∈ I, a i = v) with h | h
  · rw [ind_pos h]
    obtain ⟨i, hi, rfl⟩ := h
    unfold od
    rw [Finset.card_eq_one]
    refine ⟨(a i, b i), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hje⟩
      have hji : j = i := ha (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hi) hje
      rw [hji]
    · rintro rfl
      exact ⟨⟨i, hi, rfl⟩, rfl⟩
  · rw [ind_neg h]
    apply od_zero
    intro e he hev
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact h ⟨j, hj, hev⟩

theorem idg_match {ι V : Type} [DecidableEq (V × V)] (I : Finset ι) (a b : ι → V)
    (hb : Set.InjOn b I) (v : V) :
    idg (I.image (fun i => (a i, b i))) v = ind (∃ i ∈ I, b i = v) := by
  rcases Classical.em (∃ i ∈ I, b i = v) with h | h
  · rw [ind_pos h]
    obtain ⟨i, hi, rfl⟩ := h
    unfold idg
    rw [Finset.card_eq_one]
    refine ⟨(a i, b i), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hje⟩
      have hji : j = i := hb (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hi) hje
      rw [hji]
    · rintro rfl
      exact ⟨⟨i, hi, rfl⟩, rfl⟩
  · rw [ind_neg h]
    apply idg_zero
    intro e he hev
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact h ⟨j, hj, hev⟩

open Classical in
theorem od_map {V U : Type} (φ : V ↪ U) (F : Finset (V × V)) (v : V) :
    od (F.map (φ.prodMap φ)) (φ v) = od F v := by
  unfold od
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro e _
  simp

open Classical in
theorem idg_map {V U : Type} (φ : V ↪ U) (F : Finset (V × V)) (v : V) :
    idg (F.map (φ.prodMap φ)) (φ v) = idg F v := by
  unfold idg
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro e _
  simp

theorem od_map_not {V U : Type} (φ : V ↪ U) (F : Finset (V × V)) (w : U)
    (hw : ∀ v, φ v ≠ w) : od (F.map (φ.prodMap φ)) w = 0 := by
  apply od_zero
  intro e he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
  exact hw x.1

theorem idg_map_not {V U : Type} (φ : V ↪ U) (F : Finset (V × V)) (w : U)
    (hw : ∀ v, φ v ≠ w) : idg (F.map (φ.prodMap φ)) w = 0 := by
  apply idg_zero
  intro e he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
  exact hw x.2

theorem hall_match {n m : ℕ} (f : Fin n → Fin 10 → Fin m)
    (hf : ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∀ B : Finset (Fin m), (∀ a ∈ A, ∀ c, f a c ∈ B) → A.card ≤ B.card)
    (I : Finset (Fin n)) (hI : 2 * I.card ≤ n) :
    ∃ μ : Fin n → Fin m, Set.InjOn μ I ∧ ∀ i ∈ I, ∃ c : Fin 10, f i c = μ i := by
  let t : {x // x ∈ I} → Finset (Fin m) := fun x => Finset.univ.image (f x.1)
  have hall : ∀ s : Finset {x // x ∈ I}, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : (s.map (Function.Embedding.subtype _)).card = s.card := Finset.card_map _
    rw [← h1]
    apply hf
    · have hsub : (s.map (Function.Embedding.subtype _)) ⊆ I := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.2
      have := Finset.card_le_card hsub
      omega
    · intro a ha c
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ha
      rw [Finset.mem_biUnion]
      exact ⟨y, hy, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨g, hg1, hg2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun i => if h : i ∈ I then g ⟨i, h⟩ else f i 0, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' : i ∈ I := hi
    have hj' : j ∈ I := hj
    simp only [dif_pos hi', dif_pos hj'] at hij
    exact congrArg Subtype.val (hg1 hij)
  · intro i hi
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (hg2 ⟨i, hi⟩)
    refine ⟨c, ?_⟩
    simp only [dif_pos hi]
    exact hc

abbrev W (n : ℕ) (V' : Type) := Fin n ⊕ (V' ⊕ Fin n)

def phi (n : ℕ) (V' : Type) : V' ↪ W n V' :=
  ⟨fun w => Sum.inr (Sum.inl w), fun a b h => by simpa using h⟩

theorem phi_apply {n : ℕ} {V' : Type} (w : V') : phi n V' w = Sum.inr (Sum.inl w) := rfl

def isSrc {n : ℕ} {V' : Type} : W n V' → Prop := Sum.elim (fun _ => True) (fun _ => False)

def isMid {n : ℕ} {V' : Type} : W n V' → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun _ => False))

def isSnk {n : ℕ} {V' : Type} : W n V' → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (fun _ => True))

open Classical in
theorem base (n : ℕ) (X : Type) :
    Router n (W n X) Sum.inl (fun j => Sum.inr (Sum.inr j)) (n * n) := by
  refine ⟨(Finset.univ : Finset (Fin n × Fin n)).image
    (fun p => ((Sum.inl p.1 : W n X), (Sum.inr (Sum.inr p.2) : W n X))), ?_, ⟨?_, ?_⟩, ?_⟩
  · refine le_trans Finset.card_image_le ?_
    simp
  · intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨fun i => by simp, fun j => by simp⟩
  · refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    simp
  · intro S T hST
    obtain ⟨σ⟩ : Nonempty ({x // x ∈ S} ≃ {x // x ∈ T}) := ⟨Finset.equivOfCardEq hST⟩
    refine ⟨S.attach.image
      (fun x => ((Sum.inl x.1 : W n X), (Sum.inr (Sum.inr (σ x).1) : W n X))), ?_, ?_⟩
    · intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨(x.1, (σ x).1), Finset.mem_univ _, rfl⟩
    · rw [route_iff']
      intro v
      have k1 := od_match S.attach (fun x => (Sum.inl x.1 : W n X))
        (fun x => (Sum.inr (Sum.inr (σ x).1) : W n X))
        (fun a _ b _ h => Subtype.ext (by simpa using h)) v
      have k2 := idg_match S.attach (fun x => (Sum.inl x.1 : W n X))
        (fun x => (Sum.inr (Sum.inr (σ x).1) : W n X))
        (fun a _ b _ h => σ.injective (Subtype.ext (by simpa using h))) v
      have e1 : (∃ x ∈ S.attach, (Sum.inl x.1 : W n X) = v) ↔ ∃ i ∈ S, (Sum.inl i : W n X) = v := by
        constructor
        · rintro ⟨x, _, h⟩
          exact ⟨x.1, x.2, h⟩
        · rintro ⟨i, hi, h⟩
          exact ⟨⟨i, hi⟩, Finset.mem_attach _ _, h⟩
      have e2 : (∃ x ∈ S.attach, (Sum.inr (Sum.inr (σ x).1) : W n X) = v) ↔
          ∃ j ∈ T, (Sum.inr (Sum.inr j) : W n X) = v := by
        constructor
        · rintro ⟨x, _, h⟩
          exact ⟨(σ x).1, (σ x).2, h⟩
        · rintro ⟨j, hj, h⟩
          refine ⟨σ.symm ⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩
          rw [Equiv.apply_symm_apply]
          exact h
      rw [k1, k2, ind_congr e1, ind_congr e2]
      refine ⟨?_, ?_, add_comm _ _⟩
      · rcases Classical.em (∃ j ∈ T, (Sum.inr (Sum.inr j) : W n X) = v) with h | h
        · rw [ind_pos h]
        · rw [ind_neg h]
          omega
      · rcases Classical.em (∃ i ∈ S, (Sum.inl i : W n X) = v) with h | h
        · rw [ind_pos h]
        · rw [ind_neg h]
          omega

open Classical in
theorem step {m n c' : ℕ} {V' : Type} (src' snk' : Fin m → V')
    (hs : Function.Injective src') (hk : Function.Injective snk')
    (f : Fin n → Fin 10 → Fin m)
    (hf : ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∀ B : Finset (Fin m), (∀ a ∈ A, ∀ c, f a c ∈ B) → A.card ≤ B.card)
    (R : Router m V' src' snk' c') :
    Router n (W n V') Sum.inl (fun j => Sum.inr (Sum.inr j)) (c' + 21 * n) := by
  obtain ⟨G', hc', ⟨hcl', h', hh'⟩, hr'⟩ := R
  obtain ⟨gD, hgD⟩ : ∃ gD : Finset (W n V' × W n V'),
      gD = (Finset.univ : Finset (Fin n)).image
        (fun i => (Sum.inl i, Sum.inr (Sum.inr i))) := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : Finset (W n V' × W n V'),
      g1 = (Finset.univ : Finset (Fin n × Fin 10)).image
        (fun p => (Sum.inl p.1, Sum.inr (Sum.inl (src' (f p.1 p.2))))) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Finset (W n V' × W n V'),
      g2 = (Finset.univ : Finset (Fin n × Fin 10)).image
        (fun p => (Sum.inr (Sum.inl (snk' (f p.1 p.2))), Sum.inr (Sum.inr p.1))) := ⟨_, rfl⟩
  refine ⟨gD ∪ g1 ∪ G'.map ((phi n V').prodMap (phi n V')) ∪ g2, ?_, ⟨?_, ?_⟩, ?_⟩
  · have e1 : gD.card ≤ n := by
      rw [hgD]
      refine le_trans Finset.card_image_le ?_
      simp
    have e2 : g1.card ≤ n * 10 := by
      rw [hg1]
      refine le_trans Finset.card_image_le ?_
      simp
    have e3 : g2.card ≤ n * 10 := by
      rw [hg2]
      refine le_trans Finset.card_image_le ?_
      simp
    have e4 : (G'.map ((phi n V').prodMap (phi n V'))).card ≤ c' := by
      rw [Finset.card_map]
      exact hc'
    have u1 := Finset.card_union_le (gD ∪ g1 ∪ G'.map ((phi n V').prodMap (phi n V'))) g2
    have u2 := Finset.card_union_le (gD ∪ g1) (G'.map ((phi n V').prodMap (phi n V')))
    have u3 := Finset.card_union_le gD g1
    omega
  · intro e he
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at he
    rcases he with ((he | he) | he) | he
    · rw [hgD] at he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨fun i => by simp, fun j => by simp⟩
    · rw [hg1] at he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨fun i => by simp, fun j => by simp⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
      exact ⟨fun i => by simp [phi_apply], fun j => by simp [phi_apply]⟩
    · rw [hg2] at he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨fun i => by simp, fun j => by simp⟩
  · refine ⟨Sum.elim (fun _ => 0) (Sum.elim (fun w => h' w + 1)
      (fun _ => (Finset.univ.sup (fun j : Fin m => h' (snk' j))) + 2)), ?_⟩
    intro e he
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at he
    rcases he with ((he | he) | he) | he
    · rw [hgD] at he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      simp
    · rw [hg1] at he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      simp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
      have := hh' x hx
      show h' x.1 + 1 < h' x.2 + 1
      omega
    · rw [hg2] at he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      have hle : h' (snk' (f p.1 p.2)) ≤ Finset.univ.sup (fun j : Fin m => h' (snk' j)) :=
        Finset.le_sup (f := fun j : Fin m => h' (snk' j)) (Finset.mem_univ (f p.1 p.2))
      show h' (snk' (f p.1 p.2)) + 1 < Finset.univ.sup (fun j : Fin m => h' (snk' j)) + 2
      omega
  · intro S T hST
    have hcard : (S \ T).card = (T \ S).card := by
      have a1 := Finset.card_sdiff_add_card_inter S T
      have a2 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at a2
      omega
    have hdis : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
    have hsmall : 2 * (S \ T).card ≤ n := by
      have a1 := Finset.card_union_of_disjoint hdis
      have a2 := Finset.card_le_univ ((S \ T) ∪ (T \ S))
      rw [Fintype.card_fin] at a2
      omega
    obtain ⟨μ, hμ1, hμ2⟩ := hall_match f hf (S \ T) hsmall
    obtain ⟨ν, hν1, hν2⟩ := hall_match f hf (T \ S) (by omega)
    have hcard' : ((S \ T).image μ).card = ((T \ S).image ν).card := by
      rw [Finset.card_image_of_injOn hμ1, Finset.card_image_of_injOn hν1, hcard]
    obtain ⟨F', hF', hR'⟩ := hr' _ _ hcard'
    obtain ⟨fD, hfD⟩ : ∃ fD : Finset (W n V' × W n V'),
        fD = (S ∩ T).image (fun i => (Sum.inl i, Sum.inr (Sum.inr i))) := ⟨_, rfl⟩
    obtain ⟨f1, hf1⟩ : ∃ f1 : Finset (W n V' × W n V'),
        f1 = (S \ T).image (fun i => (Sum.inl i, Sum.inr (Sum.inl (src' (μ i))))) := ⟨_, rfl⟩
    obtain ⟨f2, hf2⟩ : ∃ f2 : Finset (W n V' × W n V'),
        f2 = (T \ S).image (fun j => (Sum.inr (Sum.inl (snk' (ν j))), Sum.inr (Sum.inr j))) :=
      ⟨_, rfl⟩
    obtain ⟨FF, hFF⟩ : ∃ FF : Finset (W n V' × W n V'),
        FF = F'.map ((phi n V').prodMap (phi n V')) := ⟨_, rfl⟩
    refine ⟨fD ∪ f1 ∪ FF ∪ f2, ?_, ?_⟩
    · apply Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union ?_ ?_) ?_) ?_
      · rw [hfD, hgD]
        intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · rw [hf1, hg1]
        intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨c, hc⟩ := hμ2 i hi
        exact Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, by simp only [hc]⟩
      · rw [hFF]
        exact Finset.map_subset_map.mpr hF'
      · rw [hf2, hg2]
        intro e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨c, hc⟩ := hν2 j hj
        exact Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, by simp only [hc]⟩
    · have d1 : Disjoint fD f1 := by
        refine disj_of _ _ (fun e => isSnk e.2) ?_ ?_
        · intro e he
          rw [hfD] at he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          simp [isSnk]
        · intro e he
          rw [hf1] at he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          simp [isSnk]
      have d2 : Disjoint (fD ∪ f1) FF := by
        refine disj_of _ _ (fun e => isSrc e.1) ?_ ?_
        · intro e he
          rcases Finset.mem_union.mp he with he | he
          · rw [hfD] at he
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
            simp [isSrc]
          · rw [hf1] at he
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
            simp [isSrc]
        · intro e he
          rw [hFF] at he
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
          simp [isSrc, phi_apply]
      have d3 : Disjoint (fD ∪ f1 ∪ FF) f2 := by
        refine disj_of _ _ (fun e => isSrc e.1 ∨ isMid e.2) ?_ ?_
        · intro e he
          rcases Finset.mem_union.mp he with he | he
          · rcases Finset.mem_union.mp he with he | he
            · rw [hfD] at he
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
              simp [isSrc]
            · rw [hf1] at he
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
              simp [isSrc]
          · rw [hFF] at he
            obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
            simp [isMid, phi_apply]
        · intro e he
          rw [hf2] at he
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
          simp [isSrc, isMid]
      have hod : ∀ v : W n V', od (fD ∪ f1 ∪ FF ∪ f2) v =
          od fD v + od f1 v + od FF v + od f2 v := by
        intro v
        rw [od_union _ _ d3, od_union _ _ d2, od_union _ _ d1]
      have hid : ∀ v : W n V', idg (fD ∪ f1 ∪ FF ∪ f2) v =
          idg fD v + idg f1 v + idg FF v + idg f2 v := by
        intro v
        rw [idg_union _ _ d3, idg_union _ _ d2, idg_union _ _ d1]
      have oD : ∀ v : W n V', od fD v = ind (∃ i ∈ S ∩ T, (Sum.inl i : W n V') = v) := by
        intro v
        rw [hfD]
        exact od_match _ _ _ (fun a _ b _ h => by simpa using h) v
      have iD : ∀ v : W n V', idg fD v =
          ind (∃ i ∈ S ∩ T, (Sum.inr (Sum.inr i) : W n V') = v) := by
        intro v
        rw [hfD]
        exact idg_match _ _ _ (fun a _ b _ h => by simpa using h) v
      have o1 : ∀ v : W n V', od f1 v = ind (∃ i ∈ S \ T, (Sum.inl i : W n V') = v) := by
        intro v
        rw [hf1]
        exact od_match _ _ _ (fun a _ b _ h => by simpa using h) v
      have i1 : ∀ v : W n V', idg f1 v =
          ind (∃ i ∈ S \ T, (Sum.inr (Sum.inl (src' (μ i))) : W n V') = v) := by
        intro v
        rw [hf1]
        exact idg_match _ _ _ (fun a ha b hb h => hμ1 ha hb (hs (by simpa using h))) v
      have o2 : ∀ v : W n V', od f2 v =
          ind (∃ j ∈ T \ S, (Sum.inr (Sum.inl (snk' (ν j))) : W n V') = v) := by
        intro v
        rw [hf2]
        exact od_match _ _ _ (fun a ha b hb h => hν1 ha hb (hk (by simpa using h))) v
      have i2 : ∀ v : W n V', idg f2 v =
          ind (∃ j ∈ T \ S, (Sum.inr (Sum.inr j) : W n V') = v) := by
        intro v
        rw [hf2]
        exact idg_match _ _ _ (fun a _ b _ h => by simpa using h) v
      rw [route_iff']
      intro v
      rw [hod, hid, oD, o1, o2, iD, i1, i2]
      rcases v with i | w | j
      · have z1 : od FF (Sum.inl i : W n V') = 0 := by
          rw [hFF]
          exact od_map_not _ _ _ (fun v => by simp [phi_apply])
        have z2 : idg FF (Sum.inl i : W n V') = 0 := by
          rw [hFF]
          exact idg_map_not _ _ _ (fun v => by simp [phi_apply])
        rw [z1, z2]
        by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
      · have z1 : od FF (Sum.inr (Sum.inl w) : W n V') = od F' w := by
          rw [hFF]
          exact od_map (phi n V') F' w
        have z2 : idg FF (Sum.inr (Sum.inl w) : W n V') = idg F' w := by
          rw [hFF]
          exact idg_map (phi n V') F' w
        rw [z1, z2]
        obtain ⟨b1, b2, b3⟩ := (route_iff' _ _ _ _ _).mp hR' w
        have e1 : (∃ j ∈ T \ S, (Sum.inr (Sum.inl (snk' (ν j))) : W n V') = Sum.inr (Sum.inl w)) ↔
            ∃ j ∈ (T \ S).image ν, snk' j = w := by
          constructor
          · rintro ⟨j, hj, h⟩
            exact ⟨ν j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, by simpa using h⟩
          · rintro ⟨x, hx, h⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨j, hj, by rw [h]⟩
        have e2 : (∃ i ∈ S \ T, (Sum.inr (Sum.inl (src' (μ i))) : W n V') = Sum.inr (Sum.inl w)) ↔
            ∃ i ∈ (S \ T).image μ, src' i = w := by
          constructor
          · rintro ⟨j, hj, h⟩
            exact ⟨μ j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, by simpa using h⟩
          · rintro ⟨x, hx, h⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨j, hj, by rw [h]⟩
        rw [ind_congr e1, ind_congr e2]
        have c1 : (∃ j ∈ (T \ S).image ν, snk' j = w) → od F' w = 0 := by
          rintro ⟨j, _, rfl⟩
          apply od_zero
          intro e he
          exact (hcl' e (hF' he)).2 j
        have c2 : (∃ i ∈ (S \ T).image μ, src' i = w) → idg F' w = 0 := by
          rintro ⟨j, _, rfl⟩
          apply idg_zero
          intro e he
          exact (hcl' e (hF' he)).1 j
        have n1 : ¬ ∃ j ∈ T, (Sum.inr (Sum.inr j) : W n V') = Sum.inr (Sum.inl w) := by simp
        have n2 : ¬ ∃ i ∈ S, (Sum.inl i : W n V') = Sum.inr (Sum.inl w) := by simp
        have n3 : ¬ ∃ i ∈ S ∩ T, (Sum.inl i : W n V') = Sum.inr (Sum.inl w) := by simp
        have n4 : ¬ ∃ i ∈ S \ T, (Sum.inl i : W n V') = Sum.inr (Sum.inl w) := by simp
        have n5 : ¬ ∃ i ∈ S ∩ T, (Sum.inr (Sum.inr i) : W n V') = Sum.inr (Sum.inl w) := by simp
        have n6 : ¬ ∃ j ∈ T \ S, (Sum.inr (Sum.inr j) : W n V') = Sum.inr (Sum.inl w) := by simp
        rw [ind_neg n1, ind_neg n2, ind_neg n3, ind_neg n4, ind_neg n5, ind_neg n6]
        rcases Classical.em (∃ j ∈ (T \ S).image ν, snk' j = w) with hT | hT
        · have q1 := c1 hT
          rcases Classical.em (∃ i ∈ (S \ T).image μ, src' i = w) with hS' | hS'
          · have q2 := c2 hS'
            rw [ind_pos hT, ind_pos hS'] at b3 ⊢
            omega
          · rw [ind_pos hT, ind_neg hS'] at b3 ⊢
            omega
        · rcases Classical.em (∃ i ∈ (S \ T).image μ, src' i = w) with hS' | hS'
          · have q2 := c2 hS'
            rw [ind_neg hT, ind_pos hS'] at b3 ⊢
            omega
          · rw [ind_neg hT, ind_neg hS'] at b3 ⊢
            omega
      · have z1 : od FF (Sum.inr (Sum.inr j) : W n V') = 0 := by
          rw [hFF]
          exact od_map_not _ _ _ (fun v => by simp [phi_apply])
        have z2 : idg FF (Sum.inr (Sum.inr j) : W n V') = 0 := by
          rw [hFF]
          exact idg_map_not _ _ _ (fun v => by simp [phi_apply])
        rw [z1, z2]
        by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT]

theorem all (n : ℕ) : ∃ (X : Type) (u c : ℕ), Nonempty (X ≃ Fin u) ∧ u + c ≤ 100 * n ∧
    Router n (W n X) Sum.inl (fun j => Sum.inr (Sum.inr j)) c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 100
    · refine ⟨Fin 0, 0, n * n, ⟨Equiv.refl _⟩, ?_, base n (Fin 0)⟩
      have : n * n ≤ 100 * n := Nat.mul_le_mul_right n hn
      omega
    · have hm : (3 * n + 3) / 4 < n := by omega
      obtain ⟨X', u', c', ⟨ε⟩, hc', R'⟩ := ih _ hm
      obtain ⟨f, hf⟩ := expander n ((3 * n + 3) / 4) (by omega) (by omega)
      refine ⟨W ((3 * n + 3) / 4) X', (3 * n + 3) / 4 + (u' + (3 * n + 3) / 4), c' + 21 * n,
        ⟨?_⟩, ?_, ?_⟩
      · exact (Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumCongr ε (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv
      · omega
      · exact step Sum.inl (fun j => Sum.inr (Sum.inr j)) Sum.inl_injective
          (fun a b h => by simpa using h) f hf R'

theorem transfer {n c : ℕ} {V U : Type} (src snk : Fin n → V) (ψ : V ≃ U)
    (R : Router n V src snk c) :
    Router n U (fun i => ψ (src i)) (fun j => ψ (snk j)) c := by
  obtain ⟨G, hc, ⟨hcl, h, hh⟩, hr⟩ := R
  refine ⟨G.map (ψ.toEmbedding.prodMap ψ.toEmbedding), ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_map]
    exact hc
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    exact ⟨fun i hi => (hcl x hx).1 i (ψ.injective hi), fun j hj => (hcl x hx).2 j (ψ.injective hj)⟩
  · refine ⟨fun w => h (ψ.symm w), ?_⟩
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    have := hh x hx
    show h (ψ.symm (ψ x.1)) < h (ψ.symm (ψ x.2))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact this
  · intro S T hST
    obtain ⟨F, hF, hR⟩ := hr S T hST
    refine ⟨F.map (ψ.toEmbedding.prodMap ψ.toEmbedding), Finset.map_subset_map.mpr hF, ?_⟩
    rw [route_iff']
    intro w
    obtain ⟨v, rfl⟩ := ψ.surjective w
    obtain ⟨h1, h2, h3⟩ := (route_iff' _ _ _ _ _).mp hR v
    have k1 : od (F.map (ψ.toEmbedding.prodMap ψ.toEmbedding)) (ψ v) = od F v :=
      od_map ψ.toEmbedding F v
    have k2 : idg (F.map (ψ.toEmbedding.prodMap ψ.toEmbedding)) (ψ v) = idg F v :=
      idg_map ψ.toEmbedding F v
    have e1 : (∃ j ∈ T, ψ (snk j) = ψ v) ↔ ∃ j ∈ T, snk j = v := by
      simp only [EmbeddingLike.apply_eq_iff_eq]
    have e2 : (∃ i ∈ S, ψ (src i) = ψ v) ↔ ∃ i ∈ S, src i = v := by
      simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [k1, k2, ind_congr e1, ind_congr e2]
    exact ⟨h1, h2, h3⟩

theorem final (n : ℕ) : ∃ u c : ℕ, u + c ≤ 100 * n ∧
    Router n (Fin n ⊕ (Fin u ⊕ Fin n)) Sum.inl (fun j => Sum.inr (Sum.inr j)) c := by
  obtain ⟨X, u, c, ⟨ε⟩, hc, R⟩ := all n
  refine ⟨u, c, hc, ?_⟩
  exact transfer Sum.inl (fun j => Sum.inr (Sum.inr j))
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.sumCongr ε (Equiv.refl (Fin n)))) R

end PEqualNP.Outside.L_lib_2728

theorem PEqualNP.Outside.L_lib_2728 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, ∃ u : Nat,
    let V := Sum (Fin n) (Sum (Fin u) (Fin n))
    let src : Fin n → V := Sum.inl
    let snk : Fin n → V := fun j => Sum.inr (Sum.inr j)
    let clean := fun (G : Finset (V × V)) =>
      (∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)) ∧
      ∃ ht : V → Nat, ∀ e ∈ G, ht e.1 < ht e.2
    let route := fun (F : Finset (V × V)) (S : Finset (Fin n)) (T : Finset (Fin n)) =>
      ∀ v : V,
        let inc := (F.filter (fun e => e.2 = v)).card
        let out := (F.filter (fun e => e.1 = v)).card
        inc ≤ 1 ∧ out ≤ 1 ∧
          out + (if v ∈ T.image snk then 1 else 0) =
          inc + (if v ∈ S.image src then 1 else 0)
    ∃ G : Finset (V × V), u + G.card ≤ 100*n ∧ clean G ∧
      ∀ S T : Finset (Fin n), S.card = T.card →
        ∃ F : Finset (V × V), F ⊆ G ∧ route F S T) := by
  intro n
  obtain ⟨u, c, hc, G, hG, hclean, hroute⟩ := PEqualNP.Outside.L_lib_2728.final n
  exact ⟨u, G, by omega, hclean, hroute⟩
