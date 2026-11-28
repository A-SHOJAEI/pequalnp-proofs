import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57329

abbrev F2 := ZMod 2

lemma zmod2_cases : ∀ x : F2, x = 0 ∨ x = 1 := by decide

def q (v : Fin 4 → F2) : F2 := v 0 + v 3 + v 0 * v 3 + v 1 * v 2

lemma fin_rel : ∀ c : Fin 4 → F2, c ≠ 0 → ∃ l1 l2 : Fin 4 → F2, ∀ v : Fin 4 → F2,
    (∑ i, c i * v i = 0) → (∑ i, l1 i * v i = 0) → (∑ i, l2 i * v i = 0) → q v = 0 := by
  decide

lemma fin_plane' : ∀ x y : Fin 4 → F2, ¬(x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ q x = 0 ∧ q y = 0 ∧ q (x + y) = 0) := by
  decide

lemma fin_plane (x y : Fin 4 → F2) (h1 : x ≠ 0) (h2 : y ≠ 0) (h3 : x ≠ y) (h4 : q x = 0) (h5 : q y = 0)
    (h6 : q (x + y) = 0) : False := fin_plane' x y ⟨h1, h2, h3, h4, h5, h6⟩

lemma fin_card10 : (Finset.univ.filter (fun v : Fin 4 → F2 => q v = 1)).card = 10 := by decide

lemma fin_card3 : (Finset.univ.filter (fun v : Fin 2 → F2 => v 0 + v 1 + v 0 * v 1 = 1)).card = 3 := by decide


section counting
variable {K V : Type} [AddCommGroup K] [Module F2 K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

lemma fiber_card (g : K →ₗ[F2] V) (v : V) (w0 : K) (hw0 : g w0 = v) :
    (Finset.univ.filter (fun w => g w = v)).card = (Finset.univ.filter (fun w => g w = 0)).card := by
  refine Finset.card_bij' (fun w _ => w - w0) (fun w _ => w + w0) ?_ ?_ ?_ ?_
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; simp [hw, hw0]
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; simp [hw, hw0]
  · intro w _; simp
  · intro w _; simp

lemma fiber_card_le (g : K →ₗ[F2] V) (v : V) :
    (Finset.univ.filter (fun w => g w = v)).card ≤ (Finset.univ.filter (fun w => g w = 0)).card := by
  by_cases h : ∃ w0, g w0 = v
  · obtain ⟨w0, hw0⟩ := h; exact (fiber_card g v w0 hw0).le
  · push Not at h
    have : Finset.univ.filter (fun w => g w = v) = ∅ := by
      ext w; simp [h w]
    rw [this]; simp

lemma card_filter_comp (g : K →ₗ[F2] V) (hg : Function.Surjective g) (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun w => P (g w))).card =
      (Finset.univ.filter P).card * (Finset.univ.filter (fun w => g w = 0)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ.filter P)
    (fun w hw => by simpa using hw)]
  rw [Finset.sum_congr rfl (g := fun _ => (Finset.univ.filter (fun w => g w = 0)).card)]
  · simp
  · intro v hv
    obtain ⟨w0, hw0⟩ := hg v
    rw [← fiber_card g v w0 hw0]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hv, h⟩

lemma card_le_mul_filter (g : K →ₗ[F2] V) :
    Fintype.card K ≤ Fintype.card V * (Finset.univ.filter (fun w => g w = 0)).card := by
  have := Finset.card_eq_sum_card_fiberwise (f := g) (s := (Finset.univ : Finset K)) (t := Finset.univ)
    (fun w _ => Finset.mem_univ _)
  rw [Finset.card_univ] at this
  rw [this]
  calc ∑ v, (Finset.univ.filter (fun w => g w = v)).card
      ≤ ∑ _v : V, (Finset.univ.filter (fun w => g w = 0)).card :=
        Finset.sum_le_sum (fun v _ => by simpa using fiber_card_le g v)
    _ = _ := by simp

end counting

section surj
variable {K : Type} [AddCommGroup K] [Module F2 K]

lemma surj_or_rel {r : ℕ} (L : Fin r → (K →ₗ[F2] F2)) :
    Function.Surjective (LinearMap.pi L) ∨
      ∃ c : Fin r → F2, c ≠ 0 ∧ ∀ w, ∑ i, c i * L i w = 0 := by
  by_cases hs : Function.Surjective (LinearMap.pi L)
  · exact Or.inl hs
  right
  have hlt : LinearMap.range (LinearMap.pi L) < ⊤ :=
    lt_top_iff_ne_top.2 (fun h' => hs (LinearMap.range_eq_top.1 h'))
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  refine ⟨fun i => φ (Pi.single i 1), ?_, ?_⟩
  · intro hc
    apply hφ
    refine LinearMap.ext (fun v => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have := congrFun hc i
    simp only [Pi.zero_apply] at this
    have hsingle : (fun j => if i = j then (1:F2) else 0) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [hsingle, this, smul_zero]
  · intro w
    have hmem : LinearMap.pi L w ∈ LinearMap.range (LinearMap.pi L) := LinearMap.mem_range_self _ w
    have h0 : φ (LinearMap.pi L w) = 0 := by
      have : φ (LinearMap.pi L w) ∈ (LinearMap.range (LinearMap.pi L)).map φ :=
        Submodule.mem_map_of_mem hmem
      rw [hmap] at this; simpa using this
    rw [LinearMap.pi_apply_eq_sum_univ φ (LinearMap.pi L w)] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsingle : (fun j => if i = j then (1:F2) else 0) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [hsingle, LinearMap.pi_apply, smul_eq_mul, mul_comm]

lemma surj_of_norel {r : ℕ} (L : Fin r → (K →ₗ[F2] F2))
    (h : ∀ c : Fin r → F2, (∀ w, ∑ i, c i * L i w = 0) → c = 0) :
    Function.Surjective (LinearMap.pi L) := by
  rcases surj_or_rel L with hs | ⟨c, hc, hrel⟩
  · exact hs
  · exact absurd (h c hrel) hc

end surj


lemma detsum (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F2) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
            (fun J => J.image Prod.fst = U)),
          Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    H (0,0) (0,0) + H (0,1) (0,1) + H (0,0) (0,0) * H (0,1) (0,1) + H (0,0) (0,1) * H (0,1) (0,0) = 1 := by
  have hU : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by decide
  have hfil : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})) = {{(0,0)}, {(0,1)}, Finset.univ} := by decide
  have h1 : ∀ a : Fin 1 × Fin 2, Matrix.det (Matrix.submatrix H (fun i : ↥({a} : Finset (Fin 1 × Fin 2)) => i.val)
      (fun j : ↥({a} : Finset (Fin 1 × Fin 2)) => j.val)) = H a a := by
    intro a
    rw [Matrix.det_unique, Matrix.submatrix_apply]
    have := Finset.mem_singleton.mp (default : ↥({a} : Finset (Fin 1 × Fin 2))).2
    rw [this]
  have h2 : Matrix.det (Matrix.submatrix H (fun i : ↥(Finset.univ : Finset (Fin 1 × Fin 2)) => i.val)
      (fun j : ↥(Finset.univ : Finset (Fin 1 × Fin 2)) => j.val)) =
      H (0,0) (0,0) * H (0,1) (0,1) - H (0,0) (0,1) * H (0,1) (0,0) := by
    let e : ↥(Finset.univ : Finset (Fin 1 × Fin 2)) ≃ Fin 2 :=
      { toFun := fun x => x.val.2, invFun := fun b => ⟨(0, b), Finset.mem_univ _⟩,
        left_inv := fun x => by
          obtain ⟨⟨a, b⟩, h⟩ := x; simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]; exact Subsingleton.elim _ _,
        right_inv := fun b => rfl }
    have : Matrix.submatrix H (fun i : ↥(Finset.univ : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥(Finset.univ : Finset (Fin 1 × Fin 2)) => j.val) =
        Matrix.submatrix (Matrix.of fun a b : Fin 2 => H (0, a) (0, b)) e e := by
      ext ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hc⟩
      have : a = 0 := Subsingleton.elim _ _
      have : c = 0 := Subsingleton.elim _ _
      subst_vars; rfl
    rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_fin_two]; rfl
  constructor
  · rintro ⟨U, hne, hs⟩
    rw [(hU U).1 hne, hfil] at hs
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h1, h1, h2] at hs
    rcases zmod2_cases (H (0,0) (0,0)) with h | h <;> rcases zmod2_cases (H (0,1) (0,1)) with h' | h' <;>
      rcases zmod2_cases (H (0,0) (0,1)) with g | g <;> rcases zmod2_cases (H (0,1) (0,0)) with g' | g' <;>
      simp only [h, h', g, g'] at hs ⊢ <;> first | rfl | exact absurd rfl hs | (exfalso; exact hs (by decide))
  · intro hq
    refine ⟨{0}, by decide, ?_⟩
    rw [hfil, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h1, h1, h2]
    rcases zmod2_cases (H (0,0) (0,0)) with h | h <;> rcases zmod2_cases (H (0,1) (0,1)) with h' | h' <;>
      rcases zmod2_cases (H (0,0) (0,1)) with g | g <;> rcases zmod2_cases (H (0,1) (0,0)) with g' | g' <;>
      simp only [h, h', g, g'] at hq ⊢ <;> first | decide | exact absurd hq (by decide)


lemma f2_eq_of_add : ∀ x y : F2, x + y = 0 → x = y := by decide

section field
variable {K : Type} [Field K] [Algebra F2 K]

def Phi (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) (w : K) : F2 :=
  f0 (w * u0) + f1 (w * u1) + f0 (w * u0) * f1 (w * u1) + f0 (w * u1) * f1 (w * u0)

def piL (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) : K →ₗ[F2] (Fin 4 → F2) :=
  LinearMap.pi ![f0 ∘ₗ LinearMap.mulRight F2 u0, f0 ∘ₗ LinearMap.mulRight F2 u1,
    f1 ∘ₗ LinearMap.mulRight F2 u0, f1 ∘ₗ LinearMap.mulRight F2 u1]

lemma Phi_eq (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) (w : K) :
    Phi u0 u1 f0 f1 w = q (piL u0 u1 f0 f1 w) := by
  simp [Phi, q, piL]

def Indep (M1 M2 : K →ₗ[F2] F2) : Prop :=
  ∀ a b : F2, (∀ w, a * M1 w + b * M2 w = 0) → a = 0 ∧ b = 0

lemma ext_single (D0 D1 : K →ₗ[F2] F2) (e0 e1 : K) (h00 : D0 e0 = 1) (h01 : D0 e1 = 0)
    (h10 : D1 e0 = 0) (h11 : D1 e1 = 1) (N : K →ₗ[F2] F2) :
    ∃ N1 N2 : K →ₗ[F2] F2, Indep N1 N2 ∧ ∀ w, N1 w = 0 → N2 w = 0 → N w = 0 := by
  by_cases hN : ∀ w, N w = 0
  · refine ⟨D0, D1, ?_, fun w _ _ => hN w⟩
    intro a b h
    have h0 := h e0; have h1 := h e1
    simp [h00, h01, h10, h11] at h0 h1; exact ⟨h0, h1⟩
  · push Not at hN
    obtain ⟨w1, hw1⟩ := hN
    have hw1' : N w1 = 1 := (zmod2_cases _).resolve_left hw1
    by_cases hD : ∀ w, N w = D0 w
    · refine ⟨N, D1, ?_, fun w h _ => h⟩
      intro a b h
      have h0 := h e0; have h1 := h e1
      rw [hD] at h0 h1; simp [h00, h01, h10, h11] at h0 h1; exact ⟨h0, h1⟩
    · push Not at hD
      obtain ⟨w2, hw2⟩ := hD
      refine ⟨N, D0, ?_, fun w h _ => h⟩
      intro a b h
      rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb
      · exact ⟨ha, hb⟩
      · exfalso; have := h e0; simp [ha, hb, h00] at this
      · exfalso; have := h w1; simp [ha, hb, hw1'] at this
      · exfalso; apply hw2; have := h w2; simp only [ha, hb, one_mul] at this
        exact f2_eq_of_add _ _ this

lemma ext_pair (D0 D1 : K →ₗ[F2] F2) (e0 e1 : K) (h00 : D0 e0 = 1) (h01 : D0 e1 = 0)
    (h10 : D1 e0 = 0) (h11 : D1 e1 = 1) (M1 M2 : K →ₗ[F2] F2) :
    ∃ N1 N2 : K →ₗ[F2] F2, Indep N1 N2 ∧ ∀ w, N1 w = 0 → N2 w = 0 → M1 w = 0 ∧ M2 w = 0 := by
  by_cases hI : Indep M1 M2
  · exact ⟨M1, M2, hI, fun w h1 h2 => ⟨h1, h2⟩⟩
  unfold Indep at hI
  push Not at hI
  obtain ⟨a, b, hab, hne⟩ := hI
  have key : ∃ N : K →ₗ[F2] F2, ∀ w, N w = 0 → M1 w = 0 ∧ M2 w = 0 := by
    rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb
    · exact absurd hb (hne ha)
    · exact ⟨M1, fun w h => ⟨h, by have := hab w; simpa [ha, hb] using this⟩⟩
    · exact ⟨M2, fun w h => ⟨by have := hab w; simpa [ha, hb] using this, h⟩⟩
    · refine ⟨M1, fun w h => ⟨h, ?_⟩⟩
      have := hab w; simp only [ha, hb, one_mul] at this
      rw [← f2_eq_of_add _ _ this, h]
  obtain ⟨N, hN⟩ := key
  obtain ⟨N1, N2, hI, hN12⟩ := ext_single D0 D1 e0 e1 h00 h01 h10 h11 N
  exact ⟨N1, N2, hI, fun w h1 h2 => hN w (hN12 w h1 h2)⟩

lemma dich (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) :
    Function.Surjective (piL u0 u1 f0 f1) ∨
      ∃ M1 M2 : K →ₗ[F2] F2, ∀ w, M1 w = 0 → M2 w = 0 → Phi u0 u1 f0 f1 w = 0 := by
  rcases surj_or_rel (![f0 ∘ₗ LinearMap.mulRight F2 u0, f0 ∘ₗ LinearMap.mulRight F2 u1,
    f1 ∘ₗ LinearMap.mulRight F2 u0, f1 ∘ₗ LinearMap.mulRight F2 u1]) with hs | ⟨c, hc, hrel⟩
  · exact Or.inl hs
  right
  obtain ⟨l1, l2, hl⟩ := fin_rel c hc
  let L := ![f0 ∘ₗ LinearMap.mulRight F2 u0, f0 ∘ₗ LinearMap.mulRight F2 u1,
    f1 ∘ₗ LinearMap.mulRight F2 u0, f1 ∘ₗ LinearMap.mulRight F2 u1]
  refine ⟨∑ i, l1 i • L i, ∑ i, l2 i • L i, fun w h1 h2 => ?_⟩
  rw [Phi_eq]
  apply hl
  · exact hrel w
  · change ∑ i, l1 i * L i w = 0
    simpa [LinearMap.sum_apply] using h1
  · change ∑ i, l2 i * L i w = 0
    simpa [LinearMap.sum_apply] using h2

lemma two_eq_zero_K : (2 : K) = 0 := by
  have h : (algebraMap F2 K) 2 = 2 := map_ofNat _ 2
  rw [show (2 : F2) = 0 from rfl, map_zero] at h
  exact h.symm

lemma sq_surj [Finite K] (c : K) : ∃ r : K, r * r = c := by
  have hinj : Function.Injective (fun x : K => x * x) := by
    intro x y hxy
    simp only at hxy
    have h2 : (x - y) * (x - y) = x * x - y * y - 2 * (x * y - y * y) := by ring
    have : (x - y) * (x - y) = 0 := by rw [h2, hxy, two_eq_zero_K]; ring
    exact sub_eq_zero.mp (mul_self_eq_zero.mp this)
  exact Finite.surjective_of_injective hinj c

def Theta (N1 : K →ₗ[F2] F2) : K →ₗ[F2] Module.Dual F2 K where
  toFun c := N1 ∘ₗ LinearMap.mulRight F2 c
  map_add' a b := by
    refine LinearMap.ext (fun w => ?_)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply, mul_add, map_add]
  map_smul' a b := by
    refine LinearMap.ext (fun w => ?_)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, RingHom.id_apply, LinearMap.smul_apply,
      mul_smul_comm, map_smul]

lemma Theta_apply (N1 : K →ₗ[F2] F2) (c w : K) : Theta N1 c w = N1 (w * c) := rfl

lemma mulMap_surj [FiniteDimensional F2 K] (N1 : K →ₗ[F2] F2) (hN1 : N1 ≠ 0) (N2 : K →ₗ[F2] F2) :
    ∃ c : K, ∀ w, N2 w = N1 (w * c) := by
  have hinj : Function.Injective (Theta N1) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    apply hN1
    refine LinearMap.ext (fun x => ?_)
    have := LinearMap.congr_fun hc (x * c⁻¹)
    rw [Theta_apply, mul_assoc, inv_mul_cancel₀ hne, mul_one] at this
    simpa using this
  have hfr : Module.finrank F2 K = Module.finrank F2 (Module.Dual F2 K) := Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective (Theta N1) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  obtain ⟨c, hc⟩ := hsurj N2
  exact ⟨c, fun w => by rw [← hc, Theta_apply]⟩

lemma realize [FiniteDimensional F2 K] (N1 N2 : K →ₗ[F2] F2) (hN1 : N1 ≠ 0) :
    ∃ (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2), ∀ w, Phi u0 u1 f0 f1 w = N1 w + N2 w + N1 w * N2 w := by
  have : Finite K := Module.finite_of_finite F2
  obtain ⟨c, hc⟩ := mulMap_surj N1 hN1 N2
  obtain ⟨r, hr⟩ := sq_surj c
  refine ⟨1, r, N1, N1 ∘ₗ LinearMap.mulRight F2 (1 + r), fun w => ?_⟩
  simp only [Phi, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_one]
  have e1 : N1 (w * (1 + r)) = N1 w + N1 (w * r) := by rw [mul_add, mul_one, map_add]
  have e2 : N1 (w * r * (1 + r)) = N1 (w * r) + N2 w := by
    rw [hc w, mul_add, mul_one, map_add, mul_assoc, hr]
  rw [e1, e2]
  generalize N1 w = a, N1 (w * r) = b, N2 w = n
  revert a b n; decide


lemma pow_arith (k N : ℕ) (j : ℕ) (h : 2 ^ j * N = 2 ^ k) (hN : 1 ≤ N) : j ≤ k ∧ N = 2 ^ (k - j) := by
  have hjk : j ≤ k := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
    have : 2 ^ j ≤ 2 ^ j * N := Nat.le_mul_of_pos_right _ hN
    omega
  refine ⟨hjk, ?_⟩
  have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [this] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

variable [Fintype K] [DecidableEq K]

lemma card_S_surj (k : ℕ) (hK : Fintype.card K = 2 ^ k) (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2)
    (hs : Function.Surjective (piL u0 u1 f0 f1)) :
    (Finset.univ.filter (fun w => Phi u0 u1 f0 f1 w = 1)).card = 5 * 2 ^ (k - 3) ∧ 4 ≤ k := by
  set N := (Finset.univ.filter (fun w => piL u0 u1 f0 f1 w = 0)).card with hNdef
  have h1 := card_filter_comp (piL u0 u1 f0 f1) hs (fun v => q v = 1)
  have h2 := card_filter_comp (piL u0 u1 f0 f1) hs (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h2
  have hc16 : Fintype.card (Fin 4 → F2) = 2 ^ 4 := by simp
  rw [hK, hc16] at h2
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨0, by simp⟩
  obtain ⟨hk, hN⟩ := pow_arith k N 4 h2.symm hN1
  have hS : Finset.univ.filter (fun w => Phi u0 u1 f0 f1 w = 1) =
      Finset.univ.filter (fun w => q (piL u0 u1 f0 f1 w) = 1) := by
    simp only [Phi_eq]
  refine ⟨?_, hk⟩
  rw [hS, h1, fin_card10, ← hNdef, hN]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have e1 : j + 4 - 4 = j := by omega
  have e2 : j + 4 - 3 = j + 1 := by omega
  rw [e1, e2, pow_succ]; ring

lemma surj_pair (N1 N2 : K →ₗ[F2] F2) (hI : Indep N1 N2) :
    Function.Surjective (LinearMap.pi ![N1, N2]) := by
  apply surj_of_norel
  intro c hc
  have := hI (c 0) (c 1) (fun w => by simpa [Fin.sum_univ_two] using hc w)
  funext i; fin_cases i
  · exact this.1
  · exact this.2

lemma card_T (k : ℕ) (hK : Fintype.card K = 2 ^ k) (N1 N2 : K →ₗ[F2] F2) (hI : Indep N1 N2) :
    (Finset.univ.filter (fun w => N1 w + N2 w + N1 w * N2 w = 1)).card = 3 * 2 ^ (k - 2) ∧ 2 ≤ k := by
  have hs := surj_pair N1 N2 hI
  set N := (Finset.univ.filter (fun w => LinearMap.pi ![N1, N2] w = 0)).card with hNdef
  have h1 := card_filter_comp (LinearMap.pi ![N1, N2]) hs (fun v => v 0 + v 1 + v 0 * v 1 = 1)
  have h2 := card_filter_comp (LinearMap.pi ![N1, N2]) hs (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h2
  have hc4 : Fintype.card (Fin 2 → F2) = 2 ^ 2 := by simp
  rw [hK, hc4] at h2
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨0, by simp⟩
  obtain ⟨hk, hN⟩ := pow_arith k N 2 h2.symm hN1
  refine ⟨?_, hk⟩
  have hS : Finset.univ.filter (fun w => N1 w + N2 w + N1 w * N2 w = 1) =
      Finset.univ.filter (fun w => (LinearMap.pi ![N1, N2] w) 0 + (LinearMap.pi ![N1, N2] w) 1 +
        (LinearMap.pi ![N1, N2] w) 0 * (LinearMap.pi ![N1, N2] w) 1 = 1) := by
    simp
  rw [hS, h1, fin_card3, ← hNdef, hN]

lemma bmax (k : ℕ) (hK : Fintype.card K = 2 ^ k) (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2)
    (hs : Function.Surjective (piL u0 u1 f0 f1)) (M1 M2 : K →ₗ[F2] F2) :
    ¬ ∀ w, M1 w = 0 → M2 w = 0 → Phi u0 u1 f0 f1 w = 0 := by
  intro h
  set W := Finset.univ.filter (fun w => M1 w = 0 ∧ M2 w = 0) with hW
  set N := (Finset.univ.filter (fun w => piL u0 u1 f0 f1 w = 0)).card with hNdef
  have h2 := card_filter_comp (piL u0 u1 f0 f1) hs (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h2
  have hc16 : Fintype.card (Fin 4 → F2) = 16 := by simp
  rw [hc16] at h2
  have hW4 := card_le_mul_filter (LinearMap.pi ![M1, M2])
  have hWeq : Finset.univ.filter (fun w => LinearMap.pi ![M1, M2] w = 0) = W := by
    ext w; simp [W, funext_iff, Fin.forall_fin_two]
  rw [hWeq] at hW4
  have hc4 : Fintype.card (Fin 2 → F2) = 4 := by simp
  rw [hc4] at hW4
  have himg := Finset.card_le_mul_card_image W N (f := piL u0 u1 f0 f1) (fun a _ =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ W)))
      (fiber_card_le (piL u0 u1 f0 f1) a))
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨0, by simp⟩
  have hI4 : 4 ≤ (W.image (piL u0 u1 f0 f1)).card := by
    by_contra hlt; push Not at hlt
    have : 16 * N ≤ 4 * (N * (W.image (piL u0 u1 f0 f1)).card) := by
      calc 16 * N = Fintype.card K := h2.symm
        _ ≤ 4 * W.card := hW4
        _ ≤ 4 * (N * (W.image (piL u0 u1 f0 f1)).card) := Nat.mul_le_mul_left 4 himg
    have : N * (W.image (piL u0 u1 f0 f1)).card ≤ N * 3 := Nat.mul_le_mul_left N (by omega)
    omega
  have h0mem : (0 : Fin 4 → F2) ∈ W.image (piL u0 u1 f0 f1) :=
    Finset.mem_image.2 ⟨0, by simp [W], by simp⟩
  have hE : 1 < ((W.image (piL u0 u1 f0 f1)).erase 0).card := by
    rw [Finset.card_erase_of_mem h0mem]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hE
  obtain ⟨hx0, hx⟩ := Finset.mem_erase.1 hx
  obtain ⟨hy0, hy⟩ := Finset.mem_erase.1 hy
  obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.1 hy
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  have q1 : q (piL u0 u1 f0 f1 w1) = 0 := by rw [← Phi_eq]; exact h w1 hw1.1 hw1.2
  have q2 : q (piL u0 u1 f0 f1 w2) = 0 := by rw [← Phi_eq]; exact h w2 hw2.1 hw2.2
  have q3 : q (piL u0 u1 f0 f1 w1 + piL u0 u1 f0 f1 w2) = 0 := by
    rw [← map_add, ← Phi_eq]
    exact h (w1 + w2) (by simp [hw1.1, hw2.1]) (by simp [hw1.2, hw2.2])
  exact fin_plane _ _ hx0 hy0 hxy q1 q2 q3


lemma lin_indep_pow [FiniteDimensional F2 K] (hk : 4 ≤ Module.finrank F2 K) :
    ∃ α : K, ∀ c : Fin 4 → F2, (∑ i : Fin 4, c i • α ^ (i : ℕ)) = 0 → c = 0 := by
  have : Finite F2 := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot F2 K
  have hint : IsIntegral F2 α := IsIntegral.of_finite F2 α
  have hdeg : (minpoly F2 α).natDegree = Module.finrank F2 K := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  refine ⟨α, fun c hc => ?_⟩
  let P : Polynomial F2 := ∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hP : Polynomial.aeval α P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rw [← hc]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.smul_def]
  by_contra hne
  have hP0 : P ≠ 0 := by
    intro h0
    apply hne
    funext i
    have := congrArg (fun p : Polynomial F2 => p.coeff (i : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj
      have : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h).symm
      simp [this]
    · simp
  have h1 := minpoly.degree_le_of_ne_zero F2 α hP0 hP
  have h2 : P.natDegree ≤ 3 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h3 := Polynomial.natDegree_le_natDegree h1
  omega

lemma exists_surj [FiniteDimensional F2 K] (f : K →ₗ[F2] F2) (hf : f ≠ 0)
    (hk : 4 ≤ Module.finrank F2 K) :
    ∃ (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2), Function.Surjective (piL u0 u1 f0 f1) := by
  obtain ⟨α, hα⟩ := lin_indep_pow hk
  refine ⟨1, α, f, f ∘ₗ LinearMap.mulRight F2 (α ^ 2), surj_of_norel _ (fun c hc => ?_)⟩
  apply hα c
  by_contra hs
  set s := ∑ i : Fin 4, c i • α ^ (i : ℕ) with hsdef
  apply hf
  refine LinearMap.ext (fun x => ?_)
  have key : ∀ w : K, ∑ i, c i * (![f ∘ₗ LinearMap.mulRight F2 1, f ∘ₗ LinearMap.mulRight F2 α,
      (f ∘ₗ LinearMap.mulRight F2 (α ^ 2)) ∘ₗ LinearMap.mulRight F2 1,
      (f ∘ₗ LinearMap.mulRight F2 (α ^ 2)) ∘ₗ LinearMap.mulRight F2 α] i) w = f (w * s) := by
    intro w
    rw [hsdef, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    fin_cases i <;> simp [pow_succ, mul_assoc]
  have := hc (x * s⁻¹)
  rw [key, mul_assoc, inv_mul_cancel₀ hs, mul_one] at this
  simpa using this


def Sset (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) : Finset K :=
  Finset.univ.filter (fun w => Phi u0 u1 f0 f1 w = 1)

def Zset (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) : Finset K :=
  (Sset u0 u1 f0 f1).image (fun w => w⁻¹)

lemma sub_Zset (Z : Finset K) (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) :
    (∀ z ∈ Z, Phi u0 u1 f0 f1 z⁻¹ = 1) ↔ Z ⊆ Zset u0 u1 f0 f1 := by
  constructor
  · intro h z hz
    exact Finset.mem_image.2 ⟨z⁻¹, by simp [Sset, h z hz], inv_inv z⟩
  · intro h z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h hz)
    simpa [Sset] using hw

lemma card_Zset (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) : (Zset u0 u1 f0 f1).card = (Sset u0 u1 f0 f1).card :=
  Finset.card_image_of_injective _ inv_injective

lemma Zset_sub (u0 u1 v0 v1 : K) (f0 f1 g0 g1 : K →ₗ[F2] F2) :
    Zset u0 u1 f0 f1 ⊆ Zset v0 v1 g0 g1 ↔ Sset u0 u1 f0 f1 ⊆ Sset v0 v1 g0 g1 :=
  Finset.image_subset_image_iff inv_injective

lemma card_Sset_surj (k : ℕ) (hK : Fintype.card K = 2 ^ k) (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2)
    (hs : Function.Surjective (piL u0 u1 f0 f1)) :
    (Sset u0 u1 f0 f1).card = 5 * 2 ^ (k - 3) ∧ 4 ≤ k :=
  card_S_surj k hK u0 u1 f0 f1 hs

lemma indep_ne (N1 N2 : K →ₗ[F2] F2) (hI : Indep N1 N2) : N1 ≠ 0 := by
  intro h
  have := hI 1 0 (fun w => by simp [h])
  exact absurd this.1 (by decide)

lemma or_f2 : ∀ a b : F2, a + b + a * b ≠ 1 → a = 0 ∧ b = 0 := by decide

lemma Sset_sub_T [FiniteDimensional F2 K] (u0 u1 : K) (f0 f1 : K →ₗ[F2] F2) (N1 N2 : K →ₗ[F2] F2)
    (hN : ∀ w, N1 w = 0 → N2 w = 0 → Phi u0 u1 f0 f1 w = 0) (hI : Indep N1 N2) :
    ∃ (v0 v1 : K) (g0 g1 : K →ₗ[F2] F2), Sset u0 u1 f0 f1 ⊆ Sset v0 v1 g0 g1 ∧
      Sset v0 v1 g0 g1 = Finset.univ.filter (fun w => N1 w + N2 w + N1 w * N2 w = 1) := by
  obtain ⟨v0, v1, g0, g1, hv⟩ := realize N1 N2 (indep_ne N1 N2 hI)
  have hS : Sset v0 v1 g0 g1 = Finset.univ.filter (fun w => N1 w + N2 w + N1 w * N2 w = 1) := by
    simp only [Sset, hv]
  refine ⟨v0, v1, g0, g1, ?_, hS⟩
  rw [hS]
  intro w hw
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  by_contra hne
  obtain ⟨h1, h2⟩ := or_f2 _ _ hne
  rw [hN w h1 h2] at hw
  exact absurd hw (by decide)

end field

end PEqualNP.Outside.L_meta_57329

theorem PEqualNP.Outside.L_meta_57329 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  let feasible := fun (Z : Finset K) => (0 : K) ∉ Z ∧ serves 1 Z
  let maximal := fun (Z : Finset K) =>
    feasible Z ∧ ∀ Y : Finset K, feasible Y → Z ⊆ Y → Y = Z
  3 ≤ k → k % 2 = 1 → ∀ m : ℕ,
    (∃ Z : Finset K, maximal Z ∧ Z.card = m) ↔
      m = 3 * 2^(k-2) ∨ (5 ≤ k ∧ m = 5 * 2^(k-3))
) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves feasible maximal hk hodd m
  classical
  have hfin : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hrank : Module.finrank (ZMod 2) K = k := by
    rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]
  have hK : Fintype.card K = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card, hrank]
  have key : ∀ Z : Finset K, feasible Z ↔ ∃ (u0 u1 : K) (f0 f1 : K →ₗ[F] F),
      ∀ z ∈ Z, PEqualNP.Outside.L_meta_57329.Phi u0 u1 f0 f1 z⁻¹ = 1 := by
    intro Z
    constructor
    · rintro ⟨h0, hs⟩
      obtain ⟨u, f, hu⟩ := (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Z h0).mp hs
      refine ⟨u (0,0), u (0,1), f (0,0), f (0,1), fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_57329.detsum (fun i j => f i (z⁻¹ * u j))).mp (hu z hz)
    · rintro ⟨u0, u1, f0, f1, h⟩
      have h0 : (0:K) ∉ Z := fun hz => by
        have := h 0 hz; simp [PEqualNP.Outside.L_meta_57329.Phi] at this
      refine ⟨h0, (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Z h0).mpr
        ⟨fun i => if i.2 = 0 then u0 else u1, fun i => if i.2 = 0 then f0 else f1, fun z hz => ?_⟩⟩
      exact (PEqualNP.Outside.L_meta_57329.detsum _).mpr
        (by simpa [PEqualNP.Outside.L_meta_57329.Phi] using h z hz)
  have feasZ : ∀ (u0 u1 : K) (f0 f1 : K →ₗ[F] F),
      feasible (PEqualNP.Outside.L_meta_57329.Zset u0 u1 f0 f1) := fun u0 u1 f0 f1 =>
    (key _).2 ⟨u0, u1, f0, f1, (PEqualNP.Outside.L_meta_57329.sub_Zset _ _ _ _ _).2 subset_rfl⟩
  have feas_sub : ∀ Y : Finset K, feasible Y → ∃ (u0 u1 : K) (f0 f1 : K →ₗ[F] F),
      Y ⊆ PEqualNP.Outside.L_meta_57329.Zset u0 u1 f0 f1 := fun Y hY => by
    obtain ⟨u0, u1, f0, f1, h⟩ := (key Y).1 hY
    exact ⟨u0, u1, f0, f1, (PEqualNP.Outside.L_meta_57329.sub_Zset _ _ _ _ _).1 h⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h00 : basis.coord i0 (basis i0) = 1 := by simp
  have h01 : basis.coord i0 (basis i1) = 0 := by simp [Finsupp.single_apply, hi]
  have h10 : basis.coord i1 (basis i0) = 0 := by simp [Finsupp.single_apply, hi.symm]
  have h11 : basis.coord i1 (basis i1) = 1 := by simp
  have hI01 : PEqualNP.Outside.L_meta_57329.Indep (basis.coord i0) (basis.coord i1) := by
    intro a b h
    have e0 := h (basis i0); have e1 := h (basis i1)
    rw [h00, h10] at e0; rw [h01, h11] at e1
    simp at e0 e1; exact ⟨e0, e1⟩
  have h34 : 5 * 2 ^ (k - 3) < 3 * 2 ^ (k - 2) := by
    have : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; have : 0 < 2 ^ (k - 3) := by positivity
    omega
  constructor
  · rintro ⟨Z, ⟨hZf, hZmax⟩, rfl⟩
    obtain ⟨u0, u1, f0, f1, hZsub⟩ := feas_sub Z hZf
    have hZeq : PEqualNP.Outside.L_meta_57329.Zset u0 u1 f0 f1 = Z := hZmax _ (feasZ _ _ _ _) hZsub
    rcases PEqualNP.Outside.L_meta_57329.dich u0 u1 f0 f1 with hs | ⟨M1, M2, hM⟩
    · obtain ⟨hc, hk4⟩ := PEqualNP.Outside.L_meta_57329.card_Sset_surj k hK u0 u1 f0 f1 hs
      right
      refine ⟨by omega, ?_⟩
      rw [← hZeq, PEqualNP.Outside.L_meta_57329.card_Zset, hc]
    · left
      obtain ⟨N1, N2, hI, hN⟩ := PEqualNP.Outside.L_meta_57329.ext_pair _ _ _ _ h00 h01 h10 h11 M1 M2
      obtain ⟨v0, v1, g0, g1, hsub, hS⟩ := PEqualNP.Outside.L_meta_57329.Sset_sub_T u0 u1 f0 f1 N1 N2
        (fun w h1 h2 => hM w (hN w h1 h2).1 (hN w h1 h2).2) hI
      have hZ' : PEqualNP.Outside.L_meta_57329.Zset v0 v1 g0 g1 = Z :=
        hZmax _ (feasZ _ _ _ _) (hZeq ▸ (PEqualNP.Outside.L_meta_57329.Zset_sub _ _ _ _ _ _ _ _).2 hsub)
      rw [← hZ', PEqualNP.Outside.L_meta_57329.card_Zset, hS]
      exact (PEqualNP.Outside.L_meta_57329.card_T k hK N1 N2 hI).1
  · rintro (rfl | ⟨hk5, rfl⟩)
    · obtain ⟨v0, v1, g0, g1, hv⟩ := PEqualNP.Outside.L_meta_57329.realize (basis.coord i0) (basis.coord i1)
        (PEqualNP.Outside.L_meta_57329.indep_ne _ _ hI01)
      have hSv : PEqualNP.Outside.L_meta_57329.Sset v0 v1 g0 g1 = Finset.univ.filter
          (fun w => basis.coord i0 w + basis.coord i1 w + basis.coord i0 w * basis.coord i1 w = 1) := by
        simp only [PEqualNP.Outside.L_meta_57329.Sset, hv]
      have hcv : (PEqualNP.Outside.L_meta_57329.Zset v0 v1 g0 g1).card = 3 * 2 ^ (k - 2) := by
        rw [PEqualNP.Outside.L_meta_57329.card_Zset, hSv]
        exact (PEqualNP.Outside.L_meta_57329.card_T k hK _ _ hI01).1
      refine ⟨PEqualNP.Outside.L_meta_57329.Zset v0 v1 g0 g1, ⟨feasZ _ _ _ _, fun Y hY hsub => ?_⟩, hcv⟩
      obtain ⟨u0, u1, f0, f1, hYsub⟩ := feas_sub Y hY
      have hvu := hsub.trans hYsub
      rcases PEqualNP.Outside.L_meta_57329.dich u0 u1 f0 f1 with hs | ⟨M1, M2, hM⟩
      · exfalso
        obtain ⟨hc, _⟩ := PEqualNP.Outside.L_meta_57329.card_Sset_surj k hK u0 u1 f0 f1 hs
        have := Finset.card_le_card hvu
        rw [hcv, PEqualNP.Outside.L_meta_57329.card_Zset, hc] at this
        omega
      · obtain ⟨N1, N2, hI, hN⟩ := PEqualNP.Outside.L_meta_57329.ext_pair _ _ _ _ h00 h01 h10 h11 M1 M2
        obtain ⟨w0, w1, h0', h1', hsub', hS'⟩ := PEqualNP.Outside.L_meta_57329.Sset_sub_T u0 u1 f0 f1 N1 N2
          (fun w h1 h2 => hM w (hN w h1 h2).1 (hN w h1 h2).2) hI
        have huw := (PEqualNP.Outside.L_meta_57329.Zset_sub _ _ _ _ _ _ _ _).2 hsub'
        have hcw : (PEqualNP.Outside.L_meta_57329.Zset w0 w1 h0' h1').card = 3 * 2 ^ (k - 2) := by
          rw [PEqualNP.Outside.L_meta_57329.card_Zset, hS']
          exact (PEqualNP.Outside.L_meta_57329.card_T k hK N1 N2 hI).1
        have heq := Finset.eq_of_subset_of_card_le (hvu.trans huw) (by rw [hcw, hcv])
        exact Finset.Subset.antisymm (heq ▸ hYsub.trans huw) hsub
    · have hD0 : basis.coord i0 ≠ 0 := PEqualNP.Outside.L_meta_57329.indep_ne _ _ hI01
      obtain ⟨u0, u1, f0, f1, hs⟩ := PEqualNP.Outside.L_meta_57329.exists_surj (basis.coord i0) hD0
        (by rw [hrank]; omega)
      obtain ⟨hc, _⟩ := PEqualNP.Outside.L_meta_57329.card_Sset_surj k hK u0 u1 f0 f1 hs
      refine ⟨PEqualNP.Outside.L_meta_57329.Zset u0 u1 f0 f1, ⟨feasZ _ _ _ _, fun Y hY hsub => ?_⟩, ?_⟩
      · obtain ⟨v0, v1, g0, g1, hYsub⟩ := feas_sub Y hY
        have huv := hsub.trans hYsub
        rcases PEqualNP.Outside.L_meta_57329.dich v0 v1 g0 g1 with hs' | ⟨M1, M2, hM⟩
        · obtain ⟨hc', _⟩ := PEqualNP.Outside.L_meta_57329.card_Sset_surj k hK v0 v1 g0 g1 hs'
          have heq := Finset.eq_of_subset_of_card_le huv
            (by rw [PEqualNP.Outside.L_meta_57329.card_Zset, PEqualNP.Outside.L_meta_57329.card_Zset, hc, hc'])
          exact Finset.Subset.antisymm (heq ▸ hYsub) hsub
        · exfalso
          have hSS := (PEqualNP.Outside.L_meta_57329.Zset_sub _ _ _ _ _ _ _ _).1 huv
          apply PEqualNP.Outside.L_meta_57329.bmax k hK u0 u1 f0 f1 hs M1 M2
          intro w h1 h2
          have hw := hM w h1 h2
          rcases PEqualNP.Outside.L_meta_57329.zmod2_cases (PEqualNP.Outside.L_meta_57329.Phi u0 u1 f0 f1 w) with h | h
          · exact h
          · exfalso
            have hmem : w ∈ PEqualNP.Outside.L_meta_57329.Sset u0 u1 f0 f1 := by
              simp [PEqualNP.Outside.L_meta_57329.Sset, h]
            have := hSS hmem
            simp [PEqualNP.Outside.L_meta_57329.Sset, hw] at this
      · rw [PEqualNP.Outside.L_meta_57329.card_Zset, hc]
