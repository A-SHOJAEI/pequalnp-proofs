import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78680__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega


def dom_705 : Nat := 0x404040404040404
def goal_705 : Nat := 0x404040004000000
def roots_705 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_723 : Nat := 0x4444444444444444
def goal_723 : Nat := 0x4444444044404040
def roots_723 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_708 : Nat := 0x505050505050505
def goal_708 : Nat := 0x404040004000000
def roots_708 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_321 : Nat := 0x555500000000
def goal_321 : Nat := 0x544000000000
def roots_321 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_564 : Nat := 0x555500005555
def goal_564 : Nat := 0x544000005040
def roots_564 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_159 : Nat := 0x55550000
def goal_159 : Nat := 0x54400000
def roots_159 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_240 : Nat := 0x55555555
def goal_240 : Nat := 0x54405040
def roots_240 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_483 : Nat := 0x5555555500000000
def goal_483 : Nat := 0x5444544000000000
def roots_483 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_645 : Nat := 0x5555000055550000
def goal_645 : Nat := 0x5444000054400000
def roots_645 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_726 : Nat := 0x5555555555555555
def goal_726 : Nat := 0x5444544054405040
def roots_726 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_707 : Nat := 0xc0c0c0c0c0c0c0c
def goal_707 : Nat := 0xc0c0c080c080808
def roots_707 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_305 : Nat := 0xf0f00000000
def goal_305 : Nat := 0xe0800000000
def roots_305 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_467 : Nat := 0xf0f0f0f00000000
def goal_467 : Nat := 0xe0e0e0800000000
def roots_467 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_548 : Nat := 0xf0f00000f0f
def goal_548 : Nat := 0xe0800000808
def roots_548 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_197 : Nat := 0xf000f00
def goal_197 : Nat := 0xe000800
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_224 : Nat := 0xf0f0f0f
def goal_224 : Nat := 0xe0a0808
def roots_224 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_413 : Nat := 0xf000f00000000
def goal_413 : Nat := 0xe000800000000
def roots_413 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_710 : Nat := 0xf0f0f0f0f0f0f0f
def goal_710 : Nat := 0xe0e0e080e0a0808
def roots_710 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_317 : Nat := 0x333300000000
def goal_317 : Nat := 0x322000000000
def roots_317 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_323 : Nat := 0xffff00000000
def goal_323 : Nat := 0xfee800000000
def roots_323 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_566 : Nat := 0xffff0000ffff
def goal_566 : Nat := 0xfee80000f8e8
def roots_566 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_161 : Nat := 0xffff0000
def goal_161 : Nat := 0xfeea0000
def roots_161 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_215 : Nat := 0xff00ff00
def goal_215 : Nat := 0xfe00f800
def roots_215 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_26 : Nat := 0xff
def goal_26 : Nat := 0xe8
def roots_26 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_80 : Nat := 0xffff
def goal_80 : Nat := 0xf8e8
def roots_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_188 : Nat := 0xff00ff
def goal_188 : Nat := 0xea00e8
def roots_188 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_236 : Nat := 0x33333333
def goal_236 : Nat := 0x32223020
def roots_236 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_242 : Nat := 0xffffffff
def goal_242 : Nat := 0xfeeaf8e8
def roots_242 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_485 : Nat := 0xffffffff00000000
def goal_485 : Nat := 0xfeeefee800000000
def roots_485 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_656 : Nat := 0xf000f000f000f
def goal_656 : Nat := 0xe0008000a0008
def roots_656 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_269 : Nat := 0xff00000000
def goal_269 : Nat := 0xe800000000
def roots_269 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_431 : Nat := 0xff00ff00000000
def goal_431 : Nat := 0xee00e800000000
def roots_431 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_674 : Nat := 0xff00ff00ff00ff
def goal_674 : Nat := 0xee00e800ea00e8
def roots_674 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_722 : Nat := 0x3333333333333333
def goal_722 : Nat := 0x3222322032223020
def roots_722 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_725 : Nat := 0xcccccccccccccccc
def goal_725 : Nat := 0xccccccc8ccc8c8c8
def roots_725 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_521 : Nat := 0xf0000000f00
def goal_521 : Nat := 0xe0000000800
def roots_521 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_701 : Nat := 0xff00ff00ff00ff00
def goal_701 : Nat := 0xfe00fe00fe00f800
def roots_701 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_647 : Nat := 0xffff0000ffff0000
def goal_647 : Nat := 0xfeee0000feea0000
def roots_647 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_560 : Nat := 0x333300003333
def goal_560 : Nat := 0x322000003020
def roots_560 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_479 : Nat := 0x3333333300000000
def goal_479 : Nat := 0x3222322000000000
def roots_479 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_683 : Nat := 0xf000f000f000f00
def goal_683 : Nat := 0xe000e000e000800
def roots_683 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_539 : Nat := 0xff000000ff00
def goal_539 : Nat := 0xfe000000f800
def roots_539 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_512 : Nat := 0xff000000ff
def goal_512 : Nat := 0xe8000000e8
def roots_512 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_728 : Nat := 0xffffffffffffffff
def goal_728 : Nat := 0xfeeefee8feeaf8e8
def roots_728 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_705
def pairsG : List (Nat × Nat) := [(18, 26), (10, 26), (10, 42), (18, 50), (34, 42), (34, 50)]
def r1sG : List Nat := [18, 10, 10, 18, 34, 34]
def r2sG : List Nat := [26, 26, 42, 50, 42, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19834732685850, 37426650290730, 37460875287090, 19834329504282, 19834329504306, 19834464246298, 19834464246314, 19834732157466, 19834732681754, 37426515548714, 37426515548722, 37426649766442]
def xsM : List Nat := roots_705.map (· &&& dom_705)
def goalM : Nat := goal_705 &&& dom_705
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x364b6a63
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404040000000000000000000000000000000000000000000000000000000004040000040400000000000000000000000000000000000000000000000000000400040004000400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_705 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_705 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x4040000, 16)], [(0x40000000400, 8)], [(0x40000000400, 8), (0x4040000, 16)], [(0x4000400, 24), (0x4040000, 16)], [(0x4000400, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_705 == dom_705) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_705 goalM u ys) : RunD dom_705 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_705 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_705 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_705 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_705 roots_705 goal_705 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_705 goal_705 := by
    have h0 : isConstB dom_705 goal_705 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_705

theorem low_705 : Lower dom_705 roots_705 goal_705 4 := S_705.noCircuit

theorem low_723 : Lower dom_723 roots_723 goal_723 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 2, 6)] (by decide +kernel) (by decide +kernel) low_705

theorem low_708 : Lower dom_708 roots_708 goal_708 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 24, 26)] (by decide +kernel) (by decide +kernel) low_705

namespace S_321
def pairsG : List (Nat × Nat) := [(36, 38), (34, 38), (34, 42), (36, 44), (40, 42), (40, 44)]
def r1sG : List Nat := [36, 34, 34, 36, 40, 40]
def r2sG : List Nat := [38, 38, 42, 44, 42, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39729121471014, 44127100872234, 44135657121324, 39729020675622, 39729020675628, 39729054361126, 39729054361130, 39729121338918, 39729121469990, 44127067186730, 44127067186732, 44127100741162]
def xsM : List Nat := roots_321.map (· &&& dom_321)
def goalM : Nat := goal_321 &&& dom_321
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x66820991
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55000000000000000000000000000000000000000000000000000000000000005050000000000000000000000000000000000000000000000000000000000000444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_321 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_321 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x5000000000, 4)], [(0x40400000000, 2)], [(0x40400000000, 2), (0x5000000000, 4)], [(0x4400000000, 6), (0x5000000000, 4)], [(0x4400000000, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_321 == dom_321) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_321 goalM u ys) : RunD dom_321 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_321 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_321 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_321 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_321 roots_321 goal_321 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_321 goal_321 := by
    have h0 : isConstB dom_321 goal_321 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_321

theorem low_321 : Lower dom_321 roots_321 goal_321 4 := S_321.noCircuit

theorem low_564 : Lower dom_564 roots_564 goal_564 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x555500000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_321

namespace S_159
def pairsG : List (Nat × Nat) := [(20, 22), (18, 22), (18, 26), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [20, 18, 18, 20, 24, 24]
def r2sG : List Nat := [22, 22, 26, 28, 26, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22067946461718, 26465925862938, 26474482112028, 22067845666326, 22067845666332, 22067879351830, 22067879351834, 22067946329622, 22067946460694, 26465892177434, 26465892177436, 26465925731866]
def xsM : List Nat := roots_159.map (· &&& dom_159)
def goalM : Nat := goal_159 &&& dom_159
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa1e221b5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000000000000000000000000000000000000000000000000000000000000505000000000000000000000000000000000000000000000000000000000000044440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_159 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_159 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x500000, 4)], [(0x4040000, 2)], [(0x4040000, 2), (0x500000, 4)], [(0x440000, 6), (0x500000, 4)], [(0x440000, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_159 == dom_159) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_159 goalM u ys) : RunD dom_159 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_159 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_159 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_159 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_159 roots_159 goal_159 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_159 goal_159 := by
    have h0 : isConstB dom_159 goal_159 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_159

theorem low_159 : Lower dom_159 roots_159 goal_159 4 := S_159.noCircuit

theorem low_240 : Lower dom_240 roots_240 goal_240 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000, 10, 26)] (by decide +kernel) (by decide +kernel) low_159

theorem low_483 : Lower dom_483 roots_483 goal_483 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 34, 50)] (by decide +kernel) (by decide +kernel) low_321

theorem low_645 : Lower dom_645 roots_645 goal_645 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_159

namespace S_726
def pairsG : List (Nat × Nat) := [(4, 6), (2, 6), (4, 12), (10, 26), (10, 42), (8, 12), (10, 14), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (24, 26), (24, 28), (34, 38), (34, 42), (34, 50), (36, 38), (36, 44), (40, 42), (40, 44), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [4, 2, 4, 10, 10, 8, 10, 18, 18, 18, 20, 20, 24, 24, 34, 34, 34, 36, 36, 40, 40, 48, 52, 52, 56, 56]
def r2sG : List Nat := [6, 6, 12, 26, 42, 12, 14, 22, 26, 50, 22, 28, 26, 28, 38, 42, 50, 38, 44, 42, 44, 50, 54, 60, 58, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [19834732685850, 37426650290730, 37460875287090, 57217858012684, 57218127496716, 57218495548422, 57218496596998, 57218497121286, 57252855286790, 57252856335366, 57252856859654, 57321574763526]
def xsM : List Nat := roots_726.map (· &&& dom_726)
def goalM : Nat := goal_726 &&& dom_726
def NN : Nat → Nat
  | 5 => 8
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb6cffbabac1fffb293787a54226651e71a3d9d9117b655ee10e18bce0b9e5221
  | 6, 0 => 0xf438b0cea92b75249e7b792b85d3f3cd616ad6cd5f32b75e1a3d9d9115cffa9b0c99170a033d0547
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50505050505050500000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000444444440000000000000000000000000000000000000000000000000000000044004400440044000000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000000555500005555
  | 0, 1 => 0x555555555050505000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000005555505055555050000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000055505550555055500000000000000000000000000000000000000000000000005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xca6215ca7315c76105c86205ca7615c87305a76515cb7615
  | 6, 0, 0 => 0xca876460ca86250ca87350c87605ca87616ca987660ca76150da87650ca87650a87655
  | 7, 0, 0 => 0xca8765
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc60c05000000000000000000000000000000000000000000000000000000000001c3da000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000580000000000000000000000000000000000000000000000000000000003fe3c25000000000000000000000000000000000000000000000000000000000339f3fa0000000000000000000000000000000000000000000000000000000000e7cf8700000000000000000000000000000000000000000000000000000000001fc07f
  | 0, 1 => 0x3ffcc050000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003e63f850000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003de3c7d0000000000000000000000000000000000000000000000000000000003183078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d66ce700000000000000000000000000000000000000000000000000000000016bd7db00000000000000000000000000000000000000000000000000000000016bc210000000000000000000000000000000000000000000000000000000000108915800000000000000000000000000000000000000000000000000000000029428240000000000000000000000000000000000000000000000000000000001299318000000000000000000000000000000000000000000000000000000000063468300000000000000000000000000000000000000000000000000000000001ec077
  | 0, 1 => 0x3ffeef70000000000000000000000000000000000000000000000000000000003ffc2100000000000000000000000000000000000000000000000000000000003f77fef0000000000000000000000000000000000000000000000000000000003e13f880000000000000000000000000000000000000000000000000000000003defdff00000000000000000000000000000000000000000000000000000000039cb97c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 27
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdf6ec6cf3d4d704ea655429d7d25ed5bcda4e93a92b75249e7b792b9a8c29b48fdc2dbb8f0ad75e85d3f3cd80b00db87dc0ceb27c77e20a7310d2b96995bba84133e09a3f7531833b0dd74531c95a6215cffa9b10221fd50d4f12330c99170a0730af2b045a4696033d0547
  | 6, 0 => 0xef945754e96adfeac872f5e8b9f5ec8eb0c2758fa21300477d2307bf4a8681084a759e843ee011902957f7c720b8053b12ad228502274ca801faf53b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x30000000000006000000000000000000000000000000000000001000000000000000000000000010000000000005000000000000600000000000020000000000005000000000000500000000000070000000000000000000000000800000000000010000000000004000000000000500000000000060000000000001000000000000500000000000010000000000000000000000000100000000000020000000000000
  | 6, 0 => 0x300000000000010000000000000000000000000100000000000040000000000002000000000000400000000000000000000000003000000000000000000000000010000000000003000000000000100000000000040000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_723 roots_723 5 s ws hint
  | 1 => checkCutEntry dom_708 roots_708 5 s ws hint
  | 2 => checkCutEntry dom_564 roots_564 5 s ws hint
  | 3 => checkCutEntry dom_240 roots_240 5 s ws hint
  | 4 => checkCutEntry dom_483 roots_483 5 s ws hint
  | 5 => checkCutEntry dom_705 roots_705 4 s ws hint
  | 6 => checkCutEntry dom_321 roots_321 4 s ws hint
  | 7 => checkCutEntry dom_159 roots_159 4 s ws hint
  | 8 => checkCutEntry dom_645 roots_645 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_726 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_723 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_708 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_564 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_240 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_483 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_705 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_321 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_159 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_726 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x55550000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_726 == dom_726) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_726 goalM u ys) : RunD dom_726 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_726 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_726 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_726 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_726 roots_726 goal_726 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_726 goal_726 := by
    have h0 : isConstB dom_726 goal_726 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_726

theorem low_726 : Lower dom_726 roots_726 goal_726 8 := S_726.noCircuit

theorem low_707 : Lower dom_707 roots_707 goal_707 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_705

namespace S_305
def pairsG : List (Nat × Nat) := [(34, 35), (33, 35), (33, 41), (34, 42), (40, 41), (40, 42)]
def r1sG : List Nat := [34, 33, 33, 34, 40, 40]
def r2sG : List Nat := [35, 35, 41, 42, 41, 42]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525803116835, 44122772218665, 44127050343210, 37525685609251, 37525685609258, 37525702452003, 37525702452009, 37525803049763, 37525803115299, 44122755375913, 44122755375914, 44122772153129]
def xsM : List Nat := roots_305.map (· &&& dom_305)
def goalM : Nat := goal_305 &&& dom_305
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2977382d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000a0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_305 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_305 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc00000000, 6)], [(0x20200000000, 1)], [(0x20200000000, 1), (0xc00000000, 6)], [(0xa00000000, 7), (0xc00000000, 6)], [(0xa00000000, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_305 == dom_305) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_305 goalM u ys) : RunD dom_305 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_305 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_305 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_305 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_305 roots_305 goal_305 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_305 goal_305 := by
    have h0 : isConstB dom_305 goal_305 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_305

theorem low_305 : Lower dom_305 roots_305 goal_305 4 := S_305.noCircuit

theorem low_467 : Lower dom_467 roots_467 goal_467 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_305

theorem low_548 : Lower dom_548 roots_548 goal_548 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_305

namespace S_197
def pairsG : List (Nat × Nat) := [(10, 11), (9, 11), (9, 25), (10, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [10, 9, 9, 10, 24, 24]
def r2sG : List Nat := [11, 11, 25, 26, 25, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11034175346955, 26427103251225, 26431381375770, 11033923619595, 11033923619610, 11033940462347, 11033940462361, 11034175277835, 11034175343371, 26427086408473, 26427086408474, 26427103185689]
def xsM : List Nat := roots_197.map (· &&& dom_197)
def goalM : Nat := goal_197 &&& dom_197
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd96d8bcf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000a000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_197 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_197 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc00, 14)], [(0x2000200, 1)], [(0x2000200, 1), (0xc00, 14)], [(0xa00, 15), (0xc00, 14)], [(0xa00, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_197 == dom_197) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_197 goalM u ys) : RunD dom_197 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_197 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_197 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_197 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_197 roots_197 goal_197 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_197 goal_197 := by
    have h0 : isConstB dom_197 goal_197 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_197

theorem low_197 : Lower dom_197 roots_197 goal_197 4 := S_197.noCircuit

theorem low_224 : Lower dom_224 roots_224 goal_224 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 18, 26)] (by decide +kernel) (by decide +kernel) low_197

namespace S_413
def pairsG : List (Nat × Nat) := [(34, 35), (33, 35), (33, 49), (34, 50), (48, 49), (48, 50)]
def r1sG : List Nat := [34, 33, 33, 34, 48, 48]
def r2sG : List Nat := [35, 35, 49, 50, 49, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525937860899, 52918865765169, 52923143889714, 37525686133539, 37525686133554, 37525702976291, 37525702976305, 37525937791779, 37525937857315, 52918848922417, 52918848922418, 52918865699633]
def xsM : List Nat := roots_413.map (· &&& dom_413)
def goalM : Nat := goal_413 &&& dom_413
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1d06f24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000a000a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_413 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_413 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc00000000, 14)], [(0x2000200000000, 1)], [(0x2000200000000, 1), (0xc00000000, 14)], [(0xa00000000, 15), (0xc00000000, 14)], [(0xa00000000, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_413 == dom_413) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_413 goalM u ys) : RunD dom_413 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_413 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_413 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_413 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_413 roots_413 goal_413 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_413 goal_413 := by
    have h0 : isConstB dom_413 goal_413 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_413

theorem low_413 : Lower dom_413 roots_413 goal_413 4 := S_413.noCircuit

namespace S_710
def pairsG : List (Nat × Nat) := [(2, 3), (1, 3), (18, 26), (1, 17), (9, 41), (9, 11), (9, 25), (10, 11), (10, 26), (10, 42), (16, 17), (18, 19), (18, 50), (24, 25), (24, 26), (33, 35), (33, 41), (33, 49), (34, 35), (34, 42), (34, 50), (40, 41), (40, 42), (48, 49), (48, 50), (56, 57), (56, 58)]
def r1sG : List Nat := [2, 1, 18, 1, 9, 9, 9, 10, 10, 10, 16, 18, 18, 24, 24, 33, 33, 33, 34, 34, 34, 40, 40, 48, 48, 56, 56]
def r2sG : List Nat := [3, 3, 26, 17, 41, 11, 25, 11, 26, 42, 17, 19, 50, 25, 26, 35, 41, 49, 35, 42, 50, 41, 42, 49, 50, 57, 58]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [11034712215811, 11034713201155, 11034713264387, 11034713270531, 11034713788675, 11034713794819, 19830033482513, 19830437708561, 19830805238019, 19830806223363, 19830806286595, 19830806292739]
def xsM : List Nat := roots_710.map (· &&& dom_710)
def goalM : Nat := goal_710 &&& dom_710
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbb78fa15a576a76f31a80ded2f479397
  | 6, 0 => 0xe4fac21bcf7e460e7d6da2186ecbae435bafac8c0f0260ba
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 0, 1 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x764205965315964215765305
  | 6, 0, 0 => 0x96541509765359876546076540509764250976545
  | 7, 0, 0 => 0x976545
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7807c0400000000000000000000000000000000000000000000000000000000066063f000000000000000000000000000000000000000000000000000000000001c1b85000000000000000000000000000000000000000000000000000000000003807a0000000000000000000000000000000000000000000000000000000007fc7f850000000000000000000000000000000000000000000000000000000007e3e47a00000000000000000000000000000000000000000000000000000000007f83fb0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x7ff8000000000000000000000000000000000000000000000000000000000000783fc7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7927d4c00000000000000000000000000000000000000000000000000000000066963f400000000000000000000000000000000000000000000000000000000055cdba70000000000000000000000000000000000000000000000000000000002a7acfb00000000000000000000000000000000000000000000000000000000055853040000000000000000000000000000000000000000000000000000000002a3245800000000000000000000000000000000000000000000000000000000006d82b30000000000000000000000000000000000000000000000000000000000006def
  | 0, 1 => 0x7ff92100000000000000000000000000000000000000000000000000000000007b7fdff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 15
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf0dd32cce4fac21bcf7e460ebc640ccda967b5099374a8b26ecbae43641c84cb5bafac8c58550ce04638bc0344c40fa41d328cd31c2b91e00f0260ba
  | 6, 0 => 0xebb17d13df9b2bafdd329d31bc640ccdbc5f363ebb341e12a967b5099d544d899374a8b2771306256cb2dc48638b81de4638bc0343cbfcf33d562263104786800d6ebd47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x600000000000030000000000000000000000000000000000000010000000000000000000000000200000000000000000000000001000000000000500000000000020000000000007000000008110100000000000050000000000000
  | 6, 0 => 0x20000000000003000000000000000000000000000000000000000000000000000300000000000010000000000001000000000000200000000000030000000000004000000000000400000000000020000000000000000000000000100000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_708 roots_708 5 s ws hint
  | 1 => checkCutEntry dom_707 roots_707 5 s ws hint
  | 2 => checkCutEntry dom_467 roots_467 5 s ws hint
  | 3 => checkCutEntry dom_548 roots_548 5 s ws hint
  | 4 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 5 => checkCutEntry dom_705 roots_705 4 s ws hint
  | 6 => checkCutEntry dom_413 roots_413 4 s ws hint
  | 7 => checkCutEntry dom_305 roots_305 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_710 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_708 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_707 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_467 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_705 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_413 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_710 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_710 == dom_710) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_710 goalM u ys) : RunD dom_710 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_710 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_710 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_710 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_710 roots_710 goal_710 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_710 goal_710 := by
    have h0 : isConstB dom_710 goal_710 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_710

theorem low_710 : Lower dom_710 roots_710 goal_710 8 := S_710.noCircuit

namespace S_317
def pairsG : List (Nat × Nat) := [(36, 37), (33, 37), (33, 41), (36, 44), (40, 41), (40, 44)]
def r1sG : List Nat := [36, 33, 33, 36, 40, 40]
def r2sG : List Nat := [37, 37, 41, 44, 41, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39724826503461, 44122805904681, 44135640278316, 39724708865317, 39724708865324, 39724759393573, 39724759393577, 39724826305829, 39724826502437, 44122755376425, 44122755376428, 44122805708073]
def xsM : List Nat := roots_317.map (· &&& dom_317)
def goalM : Nat := goal_317 &&& dom_317
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6f0cc14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33000000000000000000000000000000000000000000000000000000000000003030000000000000000000000000000000000000000000000000000000000000222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_317 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_317 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x3000000000, 4)], [(0x20200000000, 3)], [(0x20200000000, 3), (0x3000000000, 4)], [(0x2200000000, 7), (0x3000000000, 4)], [(0x2200000000, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_317 == dom_317) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_317 goalM u ys) : RunD dom_317 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_317 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_317 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_317 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_317 roots_317 goal_317 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_317 goal_317 := by
    have h0 : isConstB dom_317 goal_317 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_317

theorem low_317 : Lower dom_317 roots_317 goal_317 4 := S_317.noCircuit

namespace S_323
def pairsG : List (Nat × Nat) := [(34, 35), (33, 35), (33, 37), (33, 41), (34, 38), (34, 42), (36, 37), (36, 38), (36, 44), (40, 41), (40, 42), (40, 44)]
def r1sG : List Nat := [34, 33, 33, 33, 34, 34, 36, 36, 36, 40, 40, 40]
def r2sG : List Nat := [35, 35, 37, 41, 38, 42, 37, 38, 44, 41, 42, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37525735744803, 37525803116835, 39724725445413, 39724826503461, 39729003569958, 39729121471014, 44122772218665, 44122805904681, 44127050343210, 44127100872234, 44135640278316, 44135657121324]
def xsM : List Nat := roots_323.map (· &&& dom_323)
def goalM : Nat := goal_323 &&& dom_323
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1b6cb243
  | 4, 0 => 0x19f1ec93103205fa
  | 5, 0 => 0xca58d9923fb602d23f17c5df21a17069
  | 6, 0 => 0xca58d992
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafa000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000033330000000000000000000000000000000000000000000000000000000000000f0f00000000
  | 0, 1 => 0xfff0000000000000000000000000000000000000000000000000000000000000ffcc000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fcfc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xba834
  | 4, 0, 0 => 0x94204b97435
  | 5, 0, 0 => 0x96434965435b96435096314
  | 6, 0, 0 => 0x96434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ce00000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000031000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000ff10000000000000000000000000000000000000000000000000000000000000fce0000000000000000000000000000000000000000000000000000000000000e3f
  | 0, 1 => 0xfc00000000000000000000000000000000000000000000000000000000000000e310000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbdf00000000000000000000000000000000000000000000000000000000000009d400000000000000000000000000000000000000000000000000000000000006ff00000000000000000000000000000000000000000000000000000000000004b3000000000000000000000000000000000000000000000000000000000000024f0000000000000000000000000000000000000000000000000000000000000db00000000000000000000000000000000000000000000000000000000000000b4c000000000000000000000000000000000000000000000000000000000000062b
  | 0, 1 => 0xffc0000000000000000000000000000000000000000000000000000000000000fbb0000000000000000000000000000000000000000000000000000000000000f280000000000000000000000000000000000000000000000000000000000000df7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xca58d99221a1706911293bef
  | 5, 0 => 0x894e651625adfc7a19b12777
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20000000000000
  | 5, 0 => 0x100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_321 roots_321 4 s ws hint
  | 1 => checkCutEntry dom_305 roots_305 4 s ws hint
  | 2 => checkCutEntry dom_317 roots_317 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_323 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_321 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_317 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_323 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000000000, 4)], [(0xc0c00000000, 2)], [(0xc0c00000000, 2), (0xf000000000, 4)], [(0xcc00000000, 6), (0xf000000000, 4)], [(0xcc00000000, 6)], [(0x222200000000, 1)], [(0x222200000000, 1), (0xf000000000, 4)], [(0x222200000000, 1), (0xc0c00000000, 2)], [(0x222200000000, 1), (0xc0c00000000, 2), (0xf000000000, 4)], [(0x222200000000, 1), (0xcc00000000, 6), (0xf000000000, 4)], [(0x222200000000, 1), (0xcc00000000, 6)], [(0xa0a00000000, 3), (0xc0c00000000, 2)], [(0xa0a00000000, 3), (0xc0c00000000, 2), (0xf000000000, 4)], [(0xa0a00000000, 3)], [(0xa0a00000000, 3), (0xf000000000, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_323 == dom_323) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_323 goalM u ys) : RunD dom_323 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_323 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_323 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_323 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_323 roots_323 goal_323 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_323 goal_323 := by
    have h0 : isConstB dom_323 goal_323 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_323

theorem low_323 : Lower dom_323 roots_323 goal_323 7 := S_323.noCircuit

theorem low_566 : Lower dom_566 roots_566 goal_566 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_323

theorem low_161 : Lower dom_161 roots_161 goal_161 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_159

theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 8, 12)] (by decide +kernel) (by decide +kernel) low_197

namespace S_26
def pairsG : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (2, 6), (4, 5), (4, 6)]
def r1sG : List Nat := [2, 1, 1, 2, 4, 4]
def r2sG : List Nat := [3, 3, 5, 6, 5, 6]
def mpG : Nat := 0x3f
def pool6G : List Nat := [2203385726211, 4402375426821, 4406653551366, 2203335328515, 2203335328518, 2203352171267, 2203352171269, 2203385660163, 2203385725699, 4402358584069, 4402358584070, 4402375361285]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc, 2)], [(0x22, 1)], [(0x22, 1), (0xc, 2)], [(0xa, 3), (0xc, 2)], [(0xa, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

theorem low_80 : Lower dom_80 roots_80 goal_80 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 4, 12)] (by decide +kernel) (by decide +kernel) low_26

theorem low_188 : Lower dom_188 roots_188 goal_188 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_26

namespace S_236
def pairsG : List (Nat × Nat) := [(4, 5), (1, 5), (4, 12), (1, 17), (8, 12), (9, 13), (9, 25), (16, 17), (20, 21), (20, 28), (24, 25), (24, 28)]
def r1sG : List Nat := [4, 1, 4, 1, 8, 9, 9, 16, 20, 20, 24, 24]
def r2sG : List Nat := [5, 5, 12, 17, 12, 13, 25, 17, 21, 28, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22029291031557, 22029039043845, 22029039043852, 22029039371525, 22029039371532, 22029039371537, 22029039373317, 22029039373324, 22029039373329, 22029223593221, 22029223593228, 22029223593233]
def xsM : List Nat := roots_236.map (· &&& dom_236)
def goalM : Nat := goal_236 &&& dom_236
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_236 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_236 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2020202, 3), (0x3300, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_236 == dom_236) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_236 goalM u ys) : RunD dom_236 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_236 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_236 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_236 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_236 roots_236 goal_236 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_236 goal_236 := by
    have h0 : isConstB dom_236 goal_236 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_236

theorem low_236 : Lower dom_236 roots_236 goal_236 4 := S_236.noCircuit

namespace S_242
def pairsG : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (4, 12), (1, 17), (2, 6), (4, 5), (4, 6), (8, 12), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (16, 17), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [2, 1, 1, 4, 1, 2, 4, 4, 8, 9, 9, 9, 10, 10, 10, 16, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def r2sG : List Nat := [3, 3, 5, 12, 17, 6, 5, 6, 12, 11, 13, 25, 11, 14, 26, 17, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [11034106922243, 11034107643395, 11034175344899, 19830033482513, 19830199944451, 19830200665603, 19830268367107, 22029055427333, 22029055820549, 22029056738065, 22029189645061, 22029190366725]
def xsM : List Nat := roots_242.map (· &&& dom_242)
def goalM : Nat := goal_242 &&& dom_242
def NN : Nat → Nat
  | 5 => 7
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe05b755092b4184b887f5fa977f7b44a6c51a7bf4f67311027b9bfe1
  | 6, 0 => 0xb41bdfa392b4184b7f5dffb92c3561912583c6991f16380d14e17f6b0d59fc0a
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xfffff0f000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc864150ca85350ca8435ca987660da85350ca64250a85305
  | 6, 0, 0 => 0xa865050ca8535ca86536ca986560cb86550ca86550ca8645ca87656
  | 7, 0, 0 => 0xca8655
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x77e3700000000000000000000000000000000000000000000000000000000000770210000000000000000000000000000000000000000000000000000000000000e160000000000000000000000000000000000000000000000000000000001fff1e90000000000000000000000000000000000000000000000000000000001f88fde0000000000000000000000000000000000000000000000000000000001c7ff3700000000000000000000000000000000000000000000000000000000003f80ff0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x1ff80c80000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001c07f160000000000000000000000000000000000000000000000000000000001c07f000000000000000000000000000000000000000000000000000000000000380ede00000000000000000000000000000000000000000000000000000000003800c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdffef700000000000000000000000000000000000000000000000000000000009772a30000000000000000000000000000000000000000000000000000000000499e570000000000000000000000000000000000000000000000000000000001b661a80000000000000000000000000000000000000000000000000000000001688d5c0000000000000000000000000000000000000000000000000000000000c5da1300000000000000000000000000000000000000000000000000000000001b80f700000000000000000000000000000000000000000000000000000000000037ef
  | 0, 1 => 0x1ffedfc0000000000000000000000000000000000000000000000000000000001ffc8100000000000000000000000000000000000000000000000000000000001edff5f0000000000000000000000000000000000000000000000000000000001e47f0800000000000000000000000000000000000000000000000000000000017bbfff00000000000000000000000000000000000000000000000000000000013a25ec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 36
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff21560dea0d2eb2bffc0f12ba896e2fb41bdfa3b115a250a1454acb9db7084995a5cc9d8f9570a77f95d588748073fd62f720366009783e579c512c52b9fb6450e1ccfb460ca3353fbe43133f47ba243216e1eb303a1b042c356191269d4de22583c6992515df972497746b21c99be51f16380d1b4f0df71986eab11949af1514e17f6b13c78a960922476105d2f105
  | 6, 0 => 0xd5d7a2ceaacb8ff062f72036569c8b90564c935634b0cb8f258c480e21a8620b202fbf561e29e5df09e2bbbd090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200000000851030000000000007000000000000600000000000030000000000000000000000000800000000811030000000000002000000000000600000000000010000000000001000000000000100000000000020000000000004000000000000400000000000000000000000001000000000000000000000000000000000000000000000000000600000000c1104000000000000000000000000000000000000000000000000000300000000000070000000000000000000000000000000000000090000000000001
  | 5, 1 => 0x600000000c110200000000000000000000000009
  | 6, 0 => 0x500000000000030000000000002000000000000100000000000010000000000000000000000000300000000000000000000000000000000000000400000000000030000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_240 roots_240 5 s ws hint
  | 1 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 2 => checkCutEntry dom_161 roots_161 5 s ws hint
  | 3 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 4 => checkCutEntry dom_80 roots_80 5 s ws hint
  | 5 => checkCutEntry dom_188 roots_188 5 s ws hint
  | 6 => checkCutEntry dom_197 roots_197 4 s ws hint
  | 7 => checkCutEntry dom_236 roots_236 4 s ws hint
  | 8 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 9 => checkCutEntry dom_159 roots_159 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_242 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_240 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_236 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_159 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_242 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a, 3), (0xff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_242 == dom_242) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_242 goalM u ys) : RunD dom_242 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_242 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_242 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_242 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_242 roots_242 goal_242 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_242 goal_242 := by
    have h0 : isConstB dom_242 goal_242 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_242

theorem low_242 : Lower dom_242 roots_242 goal_242 8 := S_242.noCircuit

theorem low_485 : Lower dom_485 roots_485 goal_485 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_323

theorem low_656 : Lower dom_656 roots_656 goal_656 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_413

namespace S_269
def pairsG : List (Nat × Nat) := [(34, 35), (33, 35), (33, 37), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [34, 33, 33, 34, 36, 36]
def r2sG : List Nat := [35, 35, 37, 38, 37, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525735744803, 39724725445413, 39729003569958, 37525685347107, 37525685347110, 37525702189859, 37525702189861, 37525735678755, 37525735744291, 39724708602661, 39724708602662, 39724725379877]
def xsM : List Nat := roots_269.map (· &&& dom_269)
def goalM : Nat := goal_269 &&& dom_269
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd942fcfb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_269 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_269 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc00000000, 2)], [(0x2200000000, 1)], [(0x2200000000, 1), (0xc00000000, 2)], [(0xa00000000, 3), (0xc00000000, 2)], [(0xa00000000, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_269 == dom_269) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_269 goalM u ys) : RunD dom_269 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_269 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_269 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_269 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_269 roots_269 goal_269 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_269 goal_269 := by
    have h0 : isConstB dom_269 goal_269 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_269

theorem low_269 : Lower dom_269 roots_269 goal_269 4 := S_269.noCircuit

theorem low_431 : Lower dom_431 roots_431 goal_431 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_269

namespace S_674
def pairsG : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (1, 17), (18, 50), (2, 6), (4, 5), (4, 6), (16, 17), (18, 19), (18, 22), (20, 21), (20, 22), (33, 35), (33, 37), (33, 49), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [2, 1, 1, 1, 18, 2, 4, 4, 16, 18, 18, 20, 20, 33, 33, 33, 34, 34, 34, 36, 36, 48, 48, 52, 52]
def r2sG : List Nat := [3, 3, 5, 17, 50, 6, 5, 6, 17, 19, 22, 21, 22, 35, 37, 49, 35, 38, 50, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [36361766830865, 36362065937667, 36362066658819, 36362068821251, 36362068824323, 37526002074883, 37526002796035, 37526004958467, 37526004961539, 57252468032262, 57316640948997, 57316641670661]
def xsM : List Nat := roots_674.map (· &&& dom_674)
def goalM : Nat := goal_674 &&& dom_674
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc6186b511927a61
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x358caeb105
  | 6, 0, 0 => 0x6b1a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe0000000000000000000000000000000000000000000000000000000000001e01f1000000000000000000000000000000000000000000000000000000000019818c00000000000000000000000000000000000000000000000000000000000070631000000000000000000000000000000000000000000000000000000000000e00e0000000000000000000000000000000000000000000000000000000001ff1ff10000000000000000000000000000000000000000000000000000000001f8f9ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe0100000000000000000000000000000000000000000000000000000000001e49f1800000000000000000000000000000000000000000000000000000000019a5ce400000000000000000000000000000000000000000000000000000000015736b30000000000000000000000000000000000000000000000000000000000a9eb4f00000000000000000000000000000000000000000000000000000000015614b00000000000000000000000000000000000000000000000000000000000a8c94c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd51ee616cffad924c9533b61a5e2e6eb963660d18c2a344e55bbd1f427b801ee236d2b7b2352f7d6165cbfdc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000000000001000000000000300000000000000000000000001000000000000000000000000000000000000000000000000000100000000000020000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_188 roots_188 5 s ws hint
  | 1 => checkCutEntry dom_656 roots_656 5 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 3 => checkCutEntry dom_431 roots_431 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_674 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_656 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_674 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_674 == dom_674) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_674 goalM u ys) : RunD dom_674 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_674 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_674 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_674 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_674 roots_674 goal_674 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_674 goal_674 := by
    have h0 : isConstB dom_674 goal_674 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_674

theorem low_674 : Lower dom_674 roots_674 goal_674 7 := S_674.noCircuit

theorem low_722 : Lower dom_722 roots_722 goal_722 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 1, 17), (0x3333333300000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_317

theorem low_725 : Lower dom_725 roots_725 goal_725 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 2, 3), (0xc0c0c0c0c0c0c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_705

namespace S_521
def pairsG : List (Nat × Nat) := [(10, 11), (9, 11), (9, 41), (10, 42), (40, 41), (40, 42)]
def r1sG : List Nat := [10, 9, 9, 10, 40, 40]
def r2sG : List Nat := [11, 11, 41, 42, 41, 42]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11034444835083, 44019290344233, 44023568468778, 11033924668171, 11033924668202, 11033941510923, 11033941510953, 11034444761867, 11034444827403, 44019273501481, 44019273501482, 44019290278697]
def xsM : List Nat := roots_521.map (· &&& dom_521)
def goalM : Nat := goal_521 &&& dom_521
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe377bddf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0000000c0000000000000000000000000000000000000000000000000000000a0000000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_521 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_521 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc00, 30)], [(0x20000000200, 1)], [(0x20000000200, 1), (0xc00, 30)], [(0xa00, 31), (0xc00, 30)], [(0xa00, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_521 == dom_521) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_521 goalM u ys) : RunD dom_521 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_521 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_521 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_521 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_521 roots_521 goal_521 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_521 goal_521 := by
    have h0 : isConstB dom_521 goal_521 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_521

theorem low_521 : Lower dom_521 roots_521 goal_521 4 := S_521.noCircuit

theorem low_701 : Lower dom_701 roots_701 goal_701 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 8, 12), (0xff00ff0000000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_197

theorem low_647 : Lower dom_647 roots_647 goal_647 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 16, 17), (0xffff000000000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_159

theorem low_560 : Lower dom_560 roots_560 goal_560 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x333300000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_317

theorem low_479 : Lower dom_479 roots_479 goal_479 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_317

theorem low_683 : Lower dom_683 roots_683 goal_683 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_197

theorem low_539 : Lower dom_539 roots_539 goal_539 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000, 8, 12)] (by decide +kernel) (by decide +kernel) low_521

theorem low_512 : Lower dom_512 roots_512 goal_512 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_26

namespace S_728
def pairsG : List (Nat × Nat) := [(2, 3), (1, 3), (1, 5), (4, 12), (1, 17), (9, 41), (2, 6), (4, 5), (4, 6), (8, 12), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (10, 42), (16, 17), (18, 19), (18, 22), (18, 26), (18, 50), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50), (36, 37), (36, 38), (36, 44), (40, 41), (40, 42), (40, 44), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 1, 1, 4, 1, 9, 2, 4, 4, 8, 9, 9, 9, 10, 10, 10, 10, 16, 18, 18, 18, 18, 20, 20, 20, 24, 24, 24, 33, 33, 33, 33, 34, 34, 34, 34, 36, 36, 36, 40, 40, 40, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [3, 3, 5, 12, 17, 41, 6, 5, 6, 12, 11, 13, 25, 11, 14, 26, 42, 17, 19, 22, 26, 50, 21, 22, 28, 25, 26, 28, 35, 37, 41, 49, 35, 38, 42, 50, 37, 38, 44, 41, 42, 44, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [11034643793155, 11034644514307, 19830033482513, 19830736815363, 19830737536515, 36327706199299, 36327706920451, 36361362604817, 36362065937667, 36362066658819, 37422922859779, 37422923580931]
def xsM : List Nat := roots_728.map (· &&& dom_728)
def goalM : Nat := goal_728 &&& dom_728
def NN : Nat → Nat
  | 6 => 73
  | 7 => 323
  | 8 => 197
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe8800051e4edeb9cdecc50dedbf5688fd5cd3068d47aaaeec864df7ac7474ecac3420f3cbe9130f7ba04a7adb8a6c9fdb3f16d26ae24fb59a62176c5a3c2637f9d13f6189700bb9196342e419570bd6f9260b6268a199f8a833bb76a81fe837f7e9ea95d7c6e6dc27c2cfebf7b3832d66f8372c469fda87569ed0ca265abec7f5f3c4d2a5bc885115a50e82e44661aa83faef32e3e5e79083d6089e83c2d61af37b0d0f0377c4b0136b649b1352d248a34702ab832fc7e7c2af9dc742ac5d5f2281a945927240e2c25eab7f8243c949722f657e020b305611f0af0e71d98c5b5193847c01874893c1134c32c0d227c4c08e602eb06b2f488051ef7b800e27e57
  | 6, 1 => 0xff684cc1f69881caf660afb3f524d58ef30184faf151a416f0f535d3e94e1f82e88747a0
  | 7, 0 => 0x2f1e9b132ed106232d7eac952c21ef762c20cee52c13aef82c002f4b2b0c54332afe6ca925abe19924bff095249ccc6f246a0b8a23efb98523b0b5072308cf9f2304dae022ae156b21d6d258219f004121701c681fcf4aa11ec8714f1d5224a81c6686f61c3386611b5aa7ce1aed178219ed676819324a89189eabce18917f94161b607615e3d4b9149a4ea113fda56312ca7d2a1182c6e9108dfb000e0efed00dea00600de050250c809ee40c3025590c1b94cd0b236e970b05271e0a9cd3050a3643350a07784409dbbd9309c7067a08ae6dda08993414079816f406711f870620bd3c0614be9f05b2eac5056af0ba04b7811a0437d0d702e42d53001528ba
  | 7, 1 => 0x676bb23d667b89e26658320f64cba8fe62bc2e5c62387e7861c76273608476f4606b75185fae7b465eda81035d97f1e35c9ed3475c8704475c7c04cf5c4850ef5bfa05395b7034a45b1a6abd5aca5d735a757c2359d8d2e55867f08455f262bd52f219fd5271f78f520b52db51da19ef51d54e5150e482755099836c4f7ae5254f5a6fd74eabf50f4cf3eddf4cd088264cc3be474bfbeabe4bd65d2f4a07ce474947355046d2964c45d63c9845bd00e6450de61343f8662a43cfd02243c4bd7b42e11d4e421019e53add98ba3a7c283e3a7a6f1037f723b837221fa7370a73e83622fc1e35d968a535823129342453793403b3df33f54673327951d130e5231c
  | 7, 2 => 0x9a67f3379a47073599fe87bf99e6df9498a2066197a7d92795c62ad994872291942d0a4993384e8a91b18ab19112ca9d8d9225708d7869e68cb24ca88c839dfd8b90331e8b537b518b3ffa088a7a9db889e9d6fb89ae061d888e78d48833f55187e29fff85bf743b841cbaf98395c4668394a9d48277261f80fcaa61809c81348032d8127f18940b7e62c7897e151cff7c6007d37aee6ced7ab7279279b25cf8799d3476790cff897837235677e18fb2766edfd873b1119373ab9b3373a86ee772df4d3a71fe46de70d14bca70d1106770be61216f7dddb36e2b15666b9ca6a46aed43bc6ac5e7666a697e6b69cae70769bc6b2669b46fdc696e78c4689eda76
  | 7, 3 => 0xcb808819cb69ce5ecb5012d4cb0f48bcc9184316c85246a6c71fc81ac69e7be3c52d6e65c4f3c18dc3f04a81c232b877bcf03cf9bbecc5edbbcd479fbb2c7caab906d2ffb85d3133b7aef41ab5902909b40d38c7b328f816b183e441b18017d5b177d426b04a8e0dafedb434afce53d6afa76697af2f8ca2aed89d0baeb1faadae7a07f8adbb0c5bad57fe49acf9bbbcaac6a920aa04f16ba9b63e9ca9925c3da9744f92a8d0e661a8a72972a8037771a7c8dcf2a76b4f4da6768364a6757836a5f87e3ba5d62380a54213c6a3981dd5a3731f65a104f34fa0a58af5a093d74aa06bbb55a03a73ba9e73e15c9bc5abf79ba964339b9499419b6f9ad19aeb76b1
  | 7, 4 => 0xfe23807cfd05efccfa77c670fa0187f4f8228934f6b5bc52f67b5be8f6076e1cf5be8b6cf476af49f4081177f39639ddf367d1f7f2f5ec66f26482d5f22dc195f0ee199df0c49457efe872aaefa703a7ef66b6a7ef2e9b0fee73db6eee28865dec61014eec027d90e64eb761e542f83be53126b1e38f2d78e3247725e2fd77ace2a3a791e2785dd5e2664f93e2314fc8e00253c3df831e66de8ede08de473e0edd580b4fdd244168dc8e32f7dc56f92cdc15be7adb5796e8db11adcfdae88803d9137c0cd77f99d2d46eb524d441c802d3d3e2c2d36d52f2d2ca2b1fd2b65212d10ff778d10eeb0ed06fa9abd008a737cf0f7ff4ccfdcb2eccc52a17cc5e9a47
  | 7, 5 => 0xfec7e6ddfeb74b0afe69f639
  | 8, 0 => 0x46e757da46cd9c50452bb7f64488eff643cfd0224307780a40f62fdf3fd89f2f3eca17bc3dad5fbf3d99f5103cc117773bcc4b8e3a2919be386dc675376a4f693661bf2535db239334bca48e33c0c9003265f799315f0dca30a941482f474c872ea681922cfda1512c33b3742bf8d6b72b5379482a7d9d1524f1d90e21f40ce01d42c60e1d0c61251c1160c61c02e4e51ae5543519b22bfc1972832318bc18ae17416487171222bd16ed244d147ef837141f8fdd140ddc3213b478a2116093e11106cdc710dfc44d0ecd7e060e62c7b30e50224f0de1f81f0db6ae630d60e47c0801277907540f080626d891052b8f990451cc9a020fff7e0185e19d00f26ece
  | 8, 1 => 0xa888922ba84de7dba79e5861a77db8c7a64e8b36a54e664ba1ad30669e86591b9d3b975e9839f57d97e41072967edfc8956af0e494ea215094acc9529477c98793494f89924276378ed4acb68e9d72eb8cac4f718c0b847c895dd9a1878389bf86bb2776868acfaf868841c186448212861a5c8185b3ccb184fccbd1824f20f68130b34b811277057e67abc27db0481d7d55c27b7b4367897a98c06578e4f5a2773a3b4c71e3fb2170e422b06f36b6b86ee55b736d7b8cdc6bf2d32667103ec562a89ff761ede05660c081b75f40357b5db7a25f5b1760205a0f56b158bcfd23555e780a52fd234e52b23514509f8ca35046c4424d2e4be94cae6cf64c8d80f4
  | 8, 2 => 0xf8037aa5f61649e1f4da989ff45693a4f1dccc71ef2e9b0fece046c1ec4ae460eb8687baeab44034e72b167be6a45857e66acd38e44b50b2e445238de4386609de6748a4dde38353dd44ebefdb2c04c2db08c38bdae5b725d753c3f4d6363344d5f72ec6d4f48f2ad4b5a9d7d3e57a00cff609b7cef2f817cdef810bcd52d7cdcb78c448cb41d630cad7f953ca1e5d15c88323f1c82a4e78c66c1ee5c629c73fc58557c3c2d474bfc04a8d0ec026c9e4bf75efa6be769f18be620e8cbaf4e799b940c30cb7f96484b749d50ab67e4a96b65b2236b3c7f7b0b0fdc4c9b0b06ff8adf62d26adf473f8ab7128a0aa9c248faa70fe3da99d0106a9536d8da8fc3611
  | 8, 3 => 0xff123350ff0a3806fdf4a2a0fc4e4806fbadfa39
  | 9, 0 => 0xf92dd199f61649e1ee12c54deab44034d43a869fc0a94172c02871deba47a138b749d50ab158ad0fb03b1c5fa42346308f8b65ae8d2c30e477cbd18269904ec962a89ff759e4d2203ef2c9303e51fe3b3ba45360242a74e0
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033
  | 0, 2 => 0xaaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000033773377337733770000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011551155115511550000000000000000000000000000000000000000000000001111111111111111
  | 0, 3 => 0xccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb
  | 0, 4 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 0, 5 => 0xf0f0fefef0f0fefe000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0
  | 0, 6 => 0xfcfcfcf0fcfcfcf0000000000000000000000000000000000000000000000000fcfcf8f8fcfcf8f8000000000000000000000000000000000000000000000000fcf8fcf8fcf8fcf8000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fca8fca8fca8fca8000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 0, 7 => 0xffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 0, 8 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccf0c0f0c0000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffc8ffc8ffc8ffc8
  | 0, 9 => 0xffffccccffffcccc000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffc8c8ffffc8c8000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 10 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffc00fffffc00000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffff3f3fffff3f3000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeaaffffeeaa
  | 0, 11 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1498a32c30035ca4f1db15a8dee527cf172d46e02ec878d119560149e232c380300b921c192c31ae488af1b232ce02e314658602601729315a8c6300b8f11961c09805278c56a300c02e4870c568c6017292e2a4c6300b8f18ad4609804878e18ad00c0293c5c549806
  | 6, 0, 1 => 0x17171526303300b949fbc624d805ca4f1aa32cc02e3c5eb9196601497232a300300b921e33628d805c785498f0cc02ec85c5498c6b935e2e46586380017242e36594000b94a1b42ca02e2e4654602601221ae34540300905898f1801805ca48cb0e18d7243c5cb4c8c7
  | 6, 0, 2 => 0x12171526300300b8f17162615805c78d119604c02e527ef118e6017293e78c51b00b949e31528d805c905498f18d7293c729519670172dbb5c589b00b9357232c31805c465478c0cc0243c2a4c7806017242e5a64630001764436859405ca4f1a1626d7294878c52a37
  | 6, 0, 3 => 0x1727ae3c5863005c8cb0c0401805c78c4b1304d7243c7064b0c701717232c302b5ca4f18ad4631ee4878e18ad18e02e3c70c56866b921e37628cb380b949e3946598048465478c00c0292e2c4c60060171e232c3c2b00b8b8b131809803c5c5898200d727bc5c78b0c7
  | 6, 0, 4 => 0x2e5278c52a3601721ae34543300b8f17152609805c2c4c78c0cc02e495c8cb0c601729312c4c6300b949e344655805278c4b1300c0005c78c54235
  | 7, 0, 0 => 0x121c2e465860070001e2e569d19660172948628cb0c7017293c5c8ce1670172c487eb8b137017294678c51967000243c5cb119660002e3c5ca1196601721bc5c8ca867017243c6eb919670172dc878b8b1370172c485c8ca8c70172948788cb0e7017293c5c7cb137017243c4678b0f7017243c4668a8f7
  | 7, 0, 1 => 0x17243d785898f7017243f5c5898c70171e385c8ca8670171e232c4c7867017642e465898c70002e2e46546066000243c5c5498060002e527ef18a36017243f78b918e70121fbc5c589807017264878b92a3701722bc5c589867017243c5c589897017243c5c8ce9570002e4880b919660121e2e46546007
  | 7, 0, 2 => 0x17242e4660b0c7017643c5c5898c70002e435c68b0660002e3c5c58982601729485c8ca8c701727cc5c8cb0c701724305c5898c7017293c5c9519670121e2e465868070002e5278d119660172648465878c70002e5678b8f9660121e2e4668a80701727c85c5898c701725c8788cb0f70002e485c5498c6
  | 7, 0, 3 => 0x149e2e5a8cb007017243c5c8ca877000243c46547806b921e315c8d0968000293c5c589806b93e43c5cb4b0c80121e2e4658800701724385cb4b0c70171e2e4668b027bb21e2e5a8cb0c8017242e4678b0c70171e2e5a8cb027017242e465868c70171e315c589867017243c5c5898170121e385cb4b007
  | 7, 0, 4 => 0x172438628cb0c7017293c76b8b1370121e38628cb007017172d4e8cb0c701725c85c8cb0c7017243d5c5898c7017292e5a8cb0c7017243c72b9196701727c8465878c701717232c4c60670002e48465478c60002e525c5898c6017242e465880c70002e4886b8e166017243d78b919570002e5b76b91966
  | 7, 0, 5 => 0x242e465460060171e2e5a589867b921e315cb518c80172b525c8cb0c7017243c5c58984701724435c8ca8c70171e315cb5186701222bc5c5898070002e3c5c8cb056b921e2e465860480002e488668b0f60171e2e2c4c6067b949e3b5cb5196801221bc5c8ca8070002e485c5898c6b94243c5c951968
  | 7, 0, 6 => 0x2e4f78b8f166017242e2c4c60a70172a5278b8b1370171e3a5c8cb06701724385c8ca8c701724232c4c78c70001e2e46581006017243c5c8ca8a701728c85c8cb0c70121e385c8ca80701724455c5898c7017243c68c519670121e232c4c78070002e4886b8e966017643c5c9519670002ec878d11966
  | 7, 0, 7 => 0x2ec85c5898c60002e4978b9196601725c8785898f70002e5278c4b13601718ae46586067017294c78b8b1370121e315c589807b921e2e4664b0c80002e2e4658602600024435c68b006017293c628cb0c70171e2e46587067017293c5c8d11670172c48785898f70172b485c8cb0c7017243c66b91967
  | 7, 0, 8 => 0x1729d278b8b1370171e233458786701727c85cb4b0c7017243c4684b0f7017242e305898c7017293c5c8d0167017293c628cd1670171e2d46587867000292e465860060172a4878b8b137017642e5a8cb0c701724315c5898c7017243c2c4c78c7017243c46587847017243c68b919570002e3c2c4c7866
  | 7, 0, 9 => 0x17243d78b8a93701721bc5c5898670172c485c5898c70171e2e465498670002e5278b8a936000244278b91966017243c5c94b137017293f78b8b137017243c6cb91967017243c345898f7017293c5c589827017243c62b92a37017293c5c8ca8c701217232c4c6007017293c628cf9670171e2e4a8cb067
  | 7, 0, 10 => 0x17242e465860470162bc878b8b137017293c5c8cf9570002e2e2c4c60660002e4f78b8f9660121e315cb51807017293c5c8cf16701725c85c5898c7017243c5c589827017293c5c8cd157017243c4670b0f7b94a43c5c9519680121e2e2c4c6007017294878d11967017242e465cb0c70002e4878e18ad6
  | 7, 0, 11 => 0x1729485c5898c7017244578b8a9370171e2e5a8cb0570172a525c8cb0c70121e3a5c8cb007017243c4a8cb0f7017264886b8d167017242e5a5898c70002e4878e0c96601722bc5c8ca86701724315cb518c70002e3c628cb0260171e385c589867017172d465860670002e5278c56a360121e2e5a589807
  | 7, 0, 12 => 0x17242e4670b0c7017243c5c991967017242e4664b0c70002e52628cb0c6017242e465870c7017294c5c8cb0c7017243a5c8cb0c701218ae465860070172cc878b8b13701727c85c8ca8c70002e52788cb0e6017293d78b8b137b95643c70b91968000293c628cb0060121e2e46587007017243c5c8cf957
  | 7, 0, 13 => 0x2e482c4c78c600f172d568cb067017243f78e18a37017643f78b8b137b921e2e5a8cb078b921fbc5c8cb148017643c5c8ca8c70172a485c8cb0c70121e2d46587807017244678b8b1370002e3c5c8ca826017293c5ca51967017243c5c5898770002e232c3c6066000243c2c4c7806b9222bc5c8cf168
  | 7, 0, 14 => 0x17643c5c8cd157b921e2e5a8cb0b8017243c5ca519670171e2e2c4c9067b96243f5c8cb138000293c5c8ca806017293c76c519670121e2e4a8cb007017242d465878c7017293e78b919670002e4886b8d156b921e2e4a8cb1180002ec878b8a9360002e4886d1716690f172d568cb0c80002e487ab8b126
  | 7, 0, 15 => 0x2e5286b8d1660121e385c589807012172d46586007017294878c4b137017293c76b91957000242e2c4c6006017242e2c4c60870172c4878b8a937000244382b8d16601724435c5898c7017242e465498c7017254878b8b13701221bc5c5898070121e2e46549807017294f5c8cb0c70002e525c8ca8c6
  | 7, 1, 0 => 0x1724455c8ca8c70149e2e46589807b94a43c628cd168017243f78c57137017243c5c5498c701724385c5898c7017243c6ab919670002e3c5c54986601222bc5c8ca80701724305c8cb0c701725c878b8a9370171fbc5c589867b921e2e465898180171e2e465898270171e2e465460670171c2e46586067
  | 7, 1, 1 => 0x17294878b8a937017242e465460a7017243c68b8b1370172c5278b8b137b921e2e4678b0c8017292e465898c70171e2e46586867b921e2e4660b0c80002e485c68b086017243c5ca919670172648785898f701724457eb8b1370171e2e4668a8670171e345c8cb067b93e63c5c8cb0c8017243c5c8d0957
  | 7, 1, 2 => 0xb96243c70c51968017243c465478c70002e4d78b919660002e3c46547866017293c5c5898c7017242e465898c70002ec85c8ca8c60171e2e46588067017243c5c8cb117017294b78b8b137b921e385cb4b0c800024232c3c60060171e385cb4b0670172c48788ca8f7017243c5c68a9370002e4878b96996
  | 7, 1, 3 => 0xb921e38628cb0c80171e38628cb067b921e395c951968017242e46586037b921e2e465898480002e48785498f6017293c5c8d09670172dd278b8b137b8f172d4e8cb0c8017243c5c8cb967017243f785898f7012172d568cb0c70121e2e2c4c9007017294878c56a37b949e2e5a8cb0c80172748788cb0f7
  | 7, 1, 4 => 0x2ec886b8d166017293c5c68b13701726485c5898c7
  | 8, 0, 0 => 0xb93e43f78b91968b94a43c5cb519680172c48788cb0f7017243c5c68b137017644378b91967017294878b8b137017242e465860a70172a5278b91967017243c5cb4b1370171e2e4668b067017243c5c8d0967017243c62b96a3701724455c8cb0c7b921e2e5a8cb0c801724437eb919670171e2e5a8cb067
  | 8, 0, 1 => 0xb93243c5c8cb1380172a4878b9196701724315c8cb0c7017243c465878c70002e3c465878660002ec85c8cb0c6017243c5c8ce167017243c5c8cc967b94a43c5c8cd1680002e5278c51966017243c5c8cb0e7017294c78b91967017243c74b919670121e315c8cb00701727c878b91957b921e2e5a8cd168
  | 8, 0, 2 => 0x17243c5c8ce9670121e2e46586007b921fbc5c8cb138b96243c70b91968b93244578b9196801721bc5c8cb0670172c485c8cb0c7017294f78b919670002e5278b91956017243c5c951967b921e2e5a911968017293f78b91967017243c4668b0f7017293c5c8cb027017243c5a8cb0f70002e48785898f6
  | 8, 0, 3 => 0x17243c70b8b137017242e5a8cb0c70121e2e4668b007017243c60b919670002e485c5898c6b95243c62b91968b921e385c8cb0c80171e385c8cb0670121e2e5a8cb007017244586b919670162bc878b919670002e2e46586066000243c5c589806017243c5c8cb027017244378b8b137017243c5c8ca937
  | 8, 0, 4 => 0x17243c5c8cb1370002ec878b919560002e48465878c6017643f78b91967017243d78b91967017244678b91967017243c5c8cb077000243c465878060172443788cb0f7017293c5c8cb1370172cc878b91967017244478b91967b921e385c8cd168b93e44578b9196801729485c8cb0c7017244578b91957
  | 8, 0, 5 => 0x17243c5c8cb0a7b92233c62b91968b921e3864b919680121e385c8cb007017294878c51967b93243c5c8cd168000242e465860060172c4878b9195701724435c8cb0c7017264878b8b137b9222bc5c8cb13801221bc5c8cb007017243c5c589927017243c5c8cb037b93243c5c8cb0c80121e2e5aad1967
  | 8, 0, 6 => 0x1727cc78b91967017243c60b8b1370172648788cb0f701724457eb9196701727c878b8b1370002e4878b8a936017243f78b8b137017274878b91967b93e43c5c8cb0c801724435c8cd167017243f78c57237017643c5c8cb137017243c5c8ca8c701724385c8cb0c70002e3c5c8ca8660171fbc5c8cb067
  | 8, 0, 7 => 0x17244778b919670172dd278b919670002e5278b8b136017243c5c8cb107017243f788cb0f7b93244378b91968017293c5c8cb0c7017243c70b96967b96243c5c8cb138017243c5c8cf167017243c5c8cb0d7017243c5c8cc167017243c5c8cd157017294878b91957017243c68b919670172c5278b91967
  | 8, 0, 8 => 0xb94a43c5c8cb1380172dc878b919670002e4878b8b136017293c5c8cf967017243c70c51967b93243c70b91968017293c5c8cd16701726485c8cb0c70171e2e5a9d196701725c878b91967017243d78b8b137017293c5cb51967b921e2e465898c801727c8788cb0f70171e2e465898670002e48788ca8f6
  | 8, 0, 9 => 0x1727c85c8cb0c7b921fbc70b919680002e485c8ca8c6b96243c62b91968b9222bc5cb51968017243f5c8cb0c701728c878b91967017243c5c8cf967017244578b8b137000243c5c8ca8060172b5278b919670121fbc5c8cb007017244378b9195701722bc5c8cb067017243c5c8cb0970172c487eb91967
  | 8, 0, 10 => 0x293c5c8cb006017643c5cb51967017243c62b8b1370002e4886b8d166017294378b919670002ec878b8b136b921e315c8cb0c80171e315c8cb067017243c5c8cb017017643c5c8cb0c701221c178b919670002e3c5c8cb0260172b4878b91967017244378e17167017243c70b91957017243c465898f7
  | 8, 0, 11 => 0x171e2e465860670002e485c8cb0c6b96243c5cb51968017293c76b919670172c4878b8b137017242e465898c7017243c5c8cb0870172d4878b91967b921fbc5c8ce168017244378b919670121e2e46589807b921e315c8cd1680002e525c8cb0c601727c878b96967017643c5c8cd167017243c5c60b137
  | 8, 0, 12 => 0x17243c5c5898c7017243c5c8cb0470002e3c5c58986601222bc5c8cb00701725c878b8b137
  | 9, 0, 0 => 0xb94a43c5c8cb3dc90f172d4659c05c90f171626d7243c5c8cb0c70171e2e4658335cb121e2e4659ee4878c57232ce02ec878b91966b9222bc5c8cb380b921e2e4659ae4878b919626e02e5278b91966b93e43c5c8cb380b921e2e4655ae487ef17232cf7264878b91967
  | 9, 0, 1 => 0x2e4878e17232ce02e485c8cb0c60121e2e4658035c910de2e4659c05c90f11961ed7243c5c8cd167
  | 10, 0, 0 => 0x2e4878b91966
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 53
  | 7 => 60
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0ff03e0057000000000000000000000000000000000000000000000000000003fff001ffff0000000000000000000000000000000000000000000000000000000ff001fc77000000000000000000000000000000000000000000000000000003ff0001e3c9000000000000000000000000000000000000000000000000000003f0f0001fbe0000000000000000000000000000000000000000000000000000038ff001fe770000000000000000000000000000000000000000000000000000007ff00001df000000000000000000000000000000000000000000000000000000000fffffff
  | 0, 1 => 0x38f8ffe3ffe7700000000000000000000000000000000000000000000000000038f8f0e3fe24100000000000000000000000000000000000000000000000000038f80fe021e3600000000000000000000000000000000000000000000000000007c7ff1fe01df0000000000000000000000000000000000000000000000000000000ff03c00570000000000000000000000000000000000000000000000000000000f003c004100000000000000000000000000000000000000000000000000007c7f01fe01c900000000000000000000000000000000000000000000000000007c70f1c2019e
  | 0, 2 => 0xff03c1c7700000000000000000000000000000000000000000000000000000000f0001c360000000000000000000000000000000000000000000000000003ffff0fffe3c90000000000000000000000000000000000000000000000000003fffffffe1fff0000000000000000000000000000000000000000000000000003fff0ffc21fbe000000000000000000000000000000000000000000000000000383800e001e200000000000000000000000000000000000000000000000000003ffff0ffe03c90000000000000000000000000000000000000000000000000003fff00fc20388
  | 0, 3 => 0x3c000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000007c70f1c3e19e000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fff0ffc21fbe
  | 0, 4 => 0x3c000000000000000000000000000000000000000000000000000000000000f001fc3600000000000000000000000000000000000000000000000000000000f001fc36000000000000000000000000000000000000000000000000000000000001fc200000000000000000000000000000000000000000000000000000000f003de04100000000000000000000000000000000000000000000000000000000003de00000000000000000000000000000000000000000000000000000000000003de00000000000000000000000000000000000000000000000000000000000003c0000
  | 0, 5 => 0x707ff1c1fdff0000000000000000000000000000000000000000000000000000707001c001880000000000000000000000000000000000000000000000000000000ff03dfc770000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000f03dfc3600000000000000000000000000000000000000000000000000000000f03c1c3600000000000000000000000000000000000000000000000000000000003c0000
  | 0, 6 => 0x707001fde1880000000000000000000000000000000000000000000000000000707001fc01880000000000000000000000000000000000000000000000000000707001c1e1880000000000000000000000000000000000000000000000000000707001c1e188000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000007070f1c01dbe0000000000000000000000000000000000000000000000000003fff0ffc21fbe
  | 0, 7 => 0x38380fe01fe3600000000000000000000000000000000000000000000000000038000fe001c360000000000000000000000000000000000000000000000000003fff0ffc3ffbe000000000000000000000000000000000000000000000000000383800e01fe20000000000000000000000000000000000000000000000000000380000e0000000000000000000000000000000000000000000000000000000000707ff1fdfdff00000000000000000000000000000000000000000000000000007070f1c1fdbe0000000000000000000000000000000000000000000000000000707f01fde1c9
  | 0, 8 => 0x3f3ff0ffdffe90000000000000000000000000000000000000000000000000003f3f0ffc1ffbe0000000000000000000000000000000000000000000000000003f3f00fc1ffa80000000000000000000000000000000000000000000000000003838ffe3dfe770000000000000000000000000000000000000000000000000003838f0e3dfe610000000000000000000000000000000000000000000000000003838f000000000000000000000000000000000000000000000000000000000003838f00000000000000000000000000000000000000000000000000000000000383800e01fe20
  | 0, 9 => 0x3fc0f0fffe0410000000000000000000000000000000000000000000000000003fc000fffe0000000000000000000000000000000000000000000000000000003fc000ffe00000000000000000000000000000000000000000000000000000003fc00fffe1c360000000000000000000000000000000000000000000000000003fff0fffe1fbe0000000000000000000000000000000000000000000000000003ff800ffe1e200000000000000000000000000000000000000000000000000003fff00ffe03880000000000000000000000000000000000000000000000000003fc000ffe0000
  | 0, 10 => 0x3ff80000000000000000000000000000000000000000000000000000000000003fc7f0fffe1c90000000000000000000000000000000000000000000000000003fc000fffe0000000000000000000000000000000000000000000000000000003fc70fffe1dbe0000000000000000000000000000000000000000000000000003fff0fffe1fbe0000000000000000000000000000000000000000000000000003fc700ffe01880000000000000000000000000000000000000000000000000003fc0ffffffc770000000000000000000000000000000000000000000000000003fc00fffffc36
  | 0, 11 => 0x3fffff1c001880000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000003fff00fffffa80000000000000000000000000000000000000000000000000003ff8f0ffffe610000000000000000000000000000000000000000000000000003ff80fffffe360000000000000000000000000000000000000000000000000003ff800ffffe20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0990260013000000000000000000000000000000000000000000000000000003f770016fef000000000000000000000000000000000000000000000000000001b770016de70000000000000000000000000000000000000000000000000000036600014348000000000000000000000000000000000000000000000000000002d060000aac000000000000000000000000000000000000000000000000000001855001242300000000000000000000000000000000000000000000000000000033300001c7000000000000000000000000000000000000000000000000000000000fdeffdf
  | 0, 1 => 0x18d8dd637b4330000000000000000000000000000000000000000000000000001090c0431800000000000000000000000000000000000000000000000000000008480c202103000000000000000000000000000000000000000000000000000003c3bb0ee01d700000000000000000000000000000000000000000000000000003c3bb0ee01d70000000000000000000000000000000000000000000000000000282b10ac01430000000000000000000000000000000000000000000000000000282a00a8014000000000000000000000000000000000000000000000000000001410a0420094
  | 0, 2 => 0xbcbbf2ee3df700000000000000000000000000000000000000000000000000009491f2463cb700000000000000000000000000000000000000000000000000036b6e0db9c3480000000000000000000000000000000000000000000000000002fefaebea1bfc0000000000000000000000000000000000000000000000000002d6d0eb421abc0000000000000000000000000000000000000000000000000002c2c04b001a2800000000000000000000000000000000000000000000000000026a6a09a803480000000000000000000000000000000000000000000000000002424009000208
  | 0, 3 => 0x1282a04bcc1400000000000000000000000000000000000000000000000000001280914bca403000000000000000000000000000000000000000000000000000121260499e540000000000000000000000000000000000000000000000000000101051415e40300000000000000000000000000000000000000000000000000011514a453e494000000000000000000000000000000000000000000000000000101040411e40000000000000000000000000000000000000000000000000000002023108c65430000000000000000000000000000000000000000000000000002d6d1fb463ebf
  | 0, 4 => 0x1bc0886fe90100000000000000000000000000000000000000000000000000001b5b7f6dffdf700000000000000000000000000000000000000000000000000019595f657fcb7000000000000000000000000000000000000000000000000000181844611fc200000000000000000000000000000000000000000000000000001292f14bde5430000000000000000000000000000000000000000000000000001292e04bde5400000000000000000000000000000000000000000000000000001290c04bde4000000000000000000000000000000000000000000000000000001282b14bce543
  | 0, 5 => 0x273f779c96fef0000000000000000000000000000000000000000000000000002727229c84bcc0000000000000000000000000000000000000000000000000001bdbff6fffdf70000000000000000000000000000000000000000000000000001bdbff0e949e40000000000000000000000000000000000000000000000000001bdbff02100200000000000000000000000000000000000000000000000000001bd9df6fffcb70000000000000000000000000000000000000000000000000001bcbbf6fefdf70000000000000000000000000000000000000000000000000001bc3aa6fed9d4
  | 0, 6 => 0x37b7e2dfdefcc00000000000000000000000000000000000000000000000000037a7b3dfcefcf000000000000000000000000000000000000000000000000000373773dddefcf000000000000000000000000000000000000000000000000000373762dd9efcc000000000000000000000000000000000000000000000000000353553d55ee8f000000000000000000000000000000000000000000000000000343440d11ee080000000000000000000000000000000000000000000000000002f6f3fbce7fff0000000000000000000000000000000000000000000000000002f6f2ebca5bfc
  | 0, 7 => 0x3d7d5ff57febf0000000000000000000000000000000000000000000000000003d6d1ff56febf0000000000000000000000000000000000000000000000000003d7d4ef53febc0000000000000000000000000000000000000000000000000003c3c44f11fe280000000000000000000000000000000000000000000000000003c2400f10da080000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f7f7ffdfffff00000000000000000000000000000000000000000000000000037b7f3dfdefcf
  | 0, 8 => 0x3fbff7ffdffef0000000000000000000000000000000000000000000000000003f7f7ffdfffff0000000000000000000000000000000000000000000000000003f3f66fd9ffec0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ebef5fbdff6b0000000000000000000000000000000000000000000000000003ebef59a94b680000000000000000000000000000000000000000000000000003ebef502100200000000000000000000000000000000000000000000000000003e3e75f9dff6b
  | 0, 9 => 0x3fd2f9ffff5530000000000000000000000000000000000000000000000000003fd0c8ffff4100000000000000000000000000000000000000000000000000003fc2b9ffef5530000000000000000000000000000000000000000000000000003fc99fffebcb70000000000000000000000000000000000000000000000000003fed8effe9abc0000000000000000000000000000000000000000000000000003fec8cffe9a380000000000000000000000000000000000000000000000000003fe488ffe92180000000000000000000000000000000000000000000000000003fc088ffe9010
  | 0, 10 => 0x3ffccc02100200000000000000000000000000000000000000000000000000003ff7fbfffffdf0000000000000000000000000000000000000000000000000003ff4c8ffffe180000000000000000000000000000000000000000000000000003fefbfffeffff0000000000000000000000000000000000000000000000000003fefaeffedbfc0000000000000000000000000000000000000000000000000003fe7aaffedbdc0000000000000000000000000000000000000000000000000003fdbffffffdf70000000000000000000000000000000000000000000000000003fd9dfffffcb7
  | 0, 11 => 0x3fffff9e94bec0000000000000000000000000000000000000000000000000003fffff02100200000000000000000000000000000000000000000000000000003fffeeffffffc0000000000000000000000000000000000000000000000000003ffefdfffff7b0000000000000000000000000000000000000000000000000003ffddfffffebf0000000000000000000000000000000000000000000000000003ffcccffffe38
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 94 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 94 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 94 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 89
  | 6 => 1259
  | 7 => 4715
  | 8 => 846
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa6e78df4a22682d7a113f74f9f36a40599e7376397b31185942d0a498de69259899fbf18894110e085c501018472bf3482f909248253d20381bfb2f08136415380ec770f7e271897750d42b874d3ab7e6fe9063f6d2586cd6d09be246c9c56166c29af0266b787f95bfa05395b182d1c590b35ed58e13c5857bfe47e56906d835245abb04e8ce8ef4dd7800a4520c01645208f8b3f1f6ab53ebf57e73a108a34395b17e738e2503e36a5ecf13640cde1361ea43d356c28b43496d9d5337029353242139d304fa5e62dfabec02d68a42029af9b3e27d0ce58258768b324d18f7f23eda0a720b7b35410b540010e0efed00c3dfa730b8b95b70b77f923000d7b7a
  | 5, 1 => 0xf8c9d4a1f141a55df0ae8be2f01c51bcefe872aaef90fb32ee886c76e88747a0e7d901bee19f98cedab81e51da0e58f7d7849a24d566695bd1a7c8d1c7116ed5c5ece0dfc549dafec1c6bbe0bf0dea41bcd4f2f8bbfec185bb38c035b0b6f191b0a8760b
  | 6, 0 => 0xfd7c2bc0fc3dad00fb28dd10efd143c0ef04fec0eba320c0e6c4d7f0dc0f27f0d891f440d8687440d60b7ea0ce2473b0cdced490cc4f2750ca46c920c72445d0be02c950bd83bfb0bd2dd2f0b7ea88c0ab365950ab1918c0a4ecc2f09fa4f0909f3d7890979a5d3095ad7b7094c320108b6f5e507fe3fd307bf06a2078ca5660774680507659ca30727f0e207274ffe06e2e068069959c706711f87066e59e2064c4b3a05ff187405fcea2e05c54fb805a6d28e058768a505817e3d041d784c03f21250035db3130343ad9802c3843f02a25bdd0292e27b02475e6a024022630219020901802f58011242b200f3ed6a00b0682200ae95180063d60500185e27
  | 6, 1 => 0x1d9255e01d5224a81d36059d1cf99be01ce3b81b1c7745501af254461aed17821ae554351ac1c4da1a97ec0a1a8f3f691a8f397d1a852e2a1a5903f51a519e6d1a3496fd19d9c47819cc23e419b22bfc19a4c6871975a18c196ca7cb1966e472195c32831937c60518bc18ae18af80cd18917f941812916417f4614317e1af3c17cf673617bba82c17ba9f9317a5c348171222bd16f8f56016f46c9f16d6d09316c4fc6816b3ac88167b11a9166fd21315e3898f15a29c4115954121156542b6155c736214d66535146e7c5114242f3614140b4713c88549138454c513516148133bb8d912f0f04011b3f3e41174cb2410e4bb651095f7dd10727d9f102a73eb
  | 6, 2 => 0x2d651ec12d299ff62d2083942cfda1512cd277aa2cab2e502ca892822c6c366c2c05dd8b2bf8d6b72bedc5d12b444d022a84cdb42a75ee9e2a0d01a229a8454229289a3b2902a3c428b8dba8289b955a27f93adf279f406d277cf7132739ab7626cdcec3266d2ce42611cae925d6b48025a631e72582335c254f9c3425400ba324dd5f8c24c2fdc2245cb8f52449c9ca2402d8e52374b2842359fe12230a381322e73582229cbbcb223f994721f40ce021da947121a84b1b219e23d2218ee9bc21564a7421181e7d209552c11fd528dc1f52c00d1f3639fd1ef5bbf81ef0a2e41e5d01b71e08e4c21e0248af1df753611df6b0161dd32fec1dcdd82c1d97a2c0
  | 6, 3 => 0x37388a5b36f50eb236f111dd36ca8513362abfef36214d0035a33f9635a1e29e358a3d1335889304354e35e93529c95e351ea90435055db334fac7b234dfdb9934bd11df34ab5128346b5049345f7c8f3456a4b43434ae773424537934189390340ca3a333e9102333b6ce6a33b203263354bcba3334713132f7d1dc32e3492232caf5f4329695ad31ff90e93122695f31136cea310dde7d31003e0330bbb4ab30af25f73020e408301295173006f0f730028f292fd7a63b2fc9d2f52f7ad77c2f7203572f474c872f422ef02f3679eb2ed593102eb28b342eb2873f2eb0b80b2ea681922ea109392e9f17e82e0e09d02de700562dd139c52d932dd92d6c15e8
  | 6, 4 => 0x4405e23f43f3c39143f03be443cfd022439cf8a64371409a42d6d1ce42ad9c654272e4f14241412041fabde641d7788e4176935b413905cc41204cd8411b779d4115074140ee06c340e82e67409fc519409aba8e408c557d402e5f043ffc07453f5a9daa3f304adc3f1f6ab53ec335e93ebc4b5d3e88f99d3e4ed27c3dc31def3da1f8eb3cefa3583cc117773cc096733c6a99333bde168d3bd1fdf23bcc4b8e3b3d39543ae5ec183ad34d3a3ac6837f3a8b73bd3a5f6ccf3a4e1a3239fb5db839f7395239c2aef139959ac1398d5870397aea3539430de1393e9a0f38d5bc77388f8e793883b06c387e237437fd769b37f7092d378f70a0377e5c1037433d32
  | 6, 5 => 0x51a5013c51550de85136137b50a3da94508cbf0e507d64615050e754504aa24b5002fe9d4fd1d1164fb01c5f4f8e21f84f60753a4ecae75e4ec730604e42e48a4e3cf9254e397dcd4dfab27e4da7af824d9e61f94d60f9874d0271844ce2f3b14cc706e34cbe2c8c4cabef634c91dafa4c84fab94c6b89114c28f4834be496a74ba07d3a4a43a17449ea40e5497e06634947355049178c1849167b1e48e58c7a48d6f6024894832748893a7a4858b45c481b4fe54802432547b93ca947b2176647aa6938479973254701655346e998dd46591a3d45bbc9714593de5545812ff94572b4734560379c453ae25c451a7cea4515f2c344aa96ce44a341e94459c9ea
  | 6, 6 => 0x5e7ec7515e7e71da5e66b7a95e665cdb5e303a095d91ec855d61d5195d3edab75d09429c5cb1fe155c78148b5c4561f55bfddb925bf0e2135b546ab25b25a9385a92aa8059f05d5859ddf8d959a7f53b593a8edc591e1344591d85f358bead5f58bcfd2358a6cb525885f8f55811f78157fa621b57c0fe8557c035945791288e5764b9525744efce5738c89656e03a0156ad25ac56813f6a563d9233563267f655e9766655e90ca155d75d1655519d3554ae798154955f8e548fc4d854810537546f0da5543154da542aa5c853cbe36053bc959653ba07f05388d455532cafce532180925310890252cd85645286e6535280b1bc527c05555264c9a151aff4b4
  | 6, 7 => 0x6a01001b69f1b7cd69b7b8786993e63769904ec969721eb369702c2969559b8d694fe006690bbcd368f71dd068eeb9bb68e13af3688c8ab56845fa196836130968312a4467d59b0167bb5db467922553677fee30676bb23d6732dfa3669fd499667b89e266410ee0661467a165d47a0f65b098ba656411a7654937286530c80e6527f1796517f46664f952e764f83f6464591594644ea83363292dcc63274522630a97fd630a677262e0be9362dc332b62b575c8624388906214c70f61fd584761ede05661da81d361a85c25619d4a3361464e0560c081b760868aa2602c3fef601583ce5ffa96f05fe5434c5f40357b5f2d24d05eeb9ed45eda81035eab866d
  | 6, 8 => 0x75bd86b475af5ef4759e1ba8756d4f04756c6a46755c37ee74b1b01a74af68d474806490747a456a7474b9be746fb46d746ae92e745b77d5744b0d2274297a2b7406be1b7404923d73f4f3ae73398c86733590ce732cfdfa72e1ad8972b0ab217273501672424eca7223928b71976acb717612f171619400711b575d710c6415709b0c51705648b3701d61636f7dddb36f2813c26efe35746e8a8c506e4d7f436e474c536e0506546e02eec26dd298c36d77deaa6d6b3bdb6d36bf876ce3176b6cd58f866c9c56166c76c0d66c5cdd3f6c4ae6e96c06eae66bf0de9e6bb7b1bd6b8785ad6b42f0446b2ac9b66ac88b096aa877466a7e72b86a7b4da16a3587f2
  | 6, 9 => 0x8407573383f13c1483b47f3683a3b11b837e27ba8379330c8373aa1f83519365831d24c78305193682f9a4cb82f225d88299414f826d4906823172d8821678788213e33781f51c1e8175104f8130b34b80c8cde880ae178d80901f81808545537f95e7547f85f57a7f58ca547f4b758c7f295a5c7eeaf4c57e9997c17e78a3427e395dff7d7d351a7d7c4d887d7c07117d55c27b7cac533b7ca79f477bba2dba7b9f798d7b6f03d67b24f0247aa014097a98c0657a30f7a17a18c64579e86437799fc211798678747921e27778cdbf9e78ccfed778c7d28f78bd00f878659e5f7859cd477830bf1a782415f177e798897720ead276df995a76cb143f763ca8e2
  | 6, 10 => 0x8f013e468eeddaa18ebf11788ea0b80f8e9d72eb8e953daa8e34b7f28de692598dd5150e8dcf3c5a8d9846f28d92c9d78d7562318d31e26d8d2a572c8cc727558c810a2e8c76a0c78c69fd018c4938178c422f548c3b11d38c0b847c8bafc74b8ba735af8b937bba8b42c62c8b41c0df8b1286288b0f5eb48af3960b8a8d69888a82c8e58a7a9db88a34f76c8a176bfd8a14db63898984eb894dd7d189192c2088db829f88add8b6889ac0ed8888c9e788787b80882f52c4880fa6b0876bff368755af51874adf0987049cef86a0cc0c868841c186820bda8676de0f85ca9dd685974f588559211384fccbd184ef3e9384d2cc6c84c3bfdc8472500184203667
  | 6, 11 => 0x9d3777d29d346b669cf9e96f9bedabfd9b8f5af29b7d71cd9ae48ed89aca1fc69a95faa19a94f9e899ef1dd799ba42d09992fc1b9930f6459915f51598eb849398b2ea6a98a3995e985c10ad984671279839f57d982559b4978f500b977927d8975d0f9c975b82aa974f8bc1970b0d3496cb06bb96be30a2968d735c967edfc8962aa6d79625b2bb96053d6d9540fa2c9477b09f941e120c9391693f93494f8993336ac59329a4639319bfce92f71a9f92d0a66b92917554928c1e7c9208fdc891c00e569111ae8390f9298090f6e4d190d0378190ccb9fc907f4ba09079899d900288528ff77bbc8fd6bd248fc615398f879da28f57ab848f346e288f32f03b
  | 6, 12 => 0xab5d8008aacebd6baabe6c9daabd402daa6f4995aa35233ba954d6e7a947c278a8fc3611a8f9840ea8e62d9ca8b98179a897013ca880c054a8301f28a8243c63a8037771a7e75866a7d27bf0a79e5861a77ca58aa77a6df2a773129aa70d7892a670ff5ea65948dca61aec0fa5c1ad00a5ba0475a5630a73a5276fbda526d4c1a4e0dc78a4c3d7bca4317329a37147dca35c3c08a2522fa8a1d07389a1af46aea1745b98a14341f8a135b15da0e983d2a0e2e10ba0d5b6d3a0d17f4ba0b5fce5a08597e8a042378b9ffbe9ee9fc14aa09fbe89f39f840ff99f8239cd9f6f8e069f067e049f0053849ed56de89ece8b4f9eb14c3a9e9f7e499e22ad489d391691
  | 6, 13 => 0xb9ac9aecb99bcde7b9728c16b8f48640b8d5d555b89e3fe4b877bcf7b8729aa7b7edea51b7d10f4ab7b79d9cb797d623b792d50fb749d50ab7453e6bb6b5fc22b67e4a96b65b2236b6167561b5ac4dcbb581f1bcb56799a0b51132b5b510e819b4d962f6b4909dceb4458a1bb4351023b428acc5b4037621b3a8ac85b289cd25b236a398b219bac1b162f4b7b15b932fb13ddd11b124fd41b0c89ae0b088540fb081337cb045227fb03ee8f2aff3e36bafe4ede0afb5a908af2f8ca2af16d433aef042ddaec8c810aeabd02dae7a07f8ae167fd3adfcdc67adb0c883ad9f6f56ad85b916acb5a53aac2a5aefac16c5f8abe96c26abd06a40ab9c763fab8ff411
  | 6, 14 => 0xc752c477c742daa6c6fb311bc6f45717c6d4154ac6a43d0fc672cac1c629c73fc59f4d35c54aed11c4ce6626c4aa221cc47cb834c46ef841c3fb1263c3f2cc4bc39e7024c36070c8c3573493c312285ac2d474bfc2c43a99c2b6cb33c280cbf2c25fc027c2353965c2323d0bc20c70eec1fc7741c1e74de9c1e22041c1db766bc1993a83c18b112cc1169b1ec11695cdc0e2da72c0dfbdc9c0dfad1ac09487ecc07bf03ec04a8d0ec021bcacc0201d9ebf9ce1dabf9c9c9fbf50f10cbeee9473bdf1332abdde868abd53a885bd3ac8b5bd0e86c7bcc02c10bbe7a850bb8eba4bbb6bd454bb6abbc0bb53afffbb01b403baf4e799bacc42f9b9e09fe4b9d31f25
  | 6, 15 => 0xd3f08d0dd3ecaa9fd3e67028d3e57a00d389964fd351fb03d3315ec6d329469bd3254dabd2dff5d4d2cb6ebdd2c55846d270552dd2622d21d24ddcc8d2465550d22b0b99d215ea13d2006eb7d1fe4484d1b23541d1869002d18478ded169122dd15eeae4d125c1b8d0ff9d74d0cbe88fd0338f3bd0196577cff609b7cfc67670cf993b4bcee14481cec001b0ce7ac251cde78c78cdc9abd4cdac8ea6cd317b52cc430b8dcc22a61bcbeb81abcb9f598ccb47d2d7cb4742dccb15aceecae37c23cad7f953cac5ef78cabeeea1ca77ef6aca58b31cca0a726bc9defaffc9c932d0c9814baac972059bc8a7f32ec85246a6c83a679dc7dac199c7adf1c2c75974f2
  | 6, 16 => 0xdf3a5626df0d10eedf0c5d83dec927b6dec85ec5deb49ad0dea7c9c5dea4046ede6748a4de5fa6ceddd391e7ddba6133dd86ee3add467f02dcfa915bdc63373adc59c666dc530cc6dc1deb24dc1b7cdbdc118c46dc00e03ddbcd1d99db4ad635db32cef9db2c04c2db2150bbdb0accefdaed7a8ddae5b725dad7d7dfda8eace0da7f7545da7def31da6bd2e9da33066ed9ac1b8bd99719abd9626f78d8ec4d9dd8b5672cd885241ed85c7978d83e3cacd81a681fd8087c4cd7eecd68d7e7ef97d79ea716d7045cc4d6ac039ad61b528fd5f72ec6d599de89d5998e6cd5977b92d566f8f9d566695bd52aa387d48927ffd460d120d4578ca8d437dd1dd4347a6d
  | 6, 17 => 0xeb580778eb28854aeafe0066eaafd76aea296bdaea17f63ee9d2dd78e9b73da2e989b504e94bc51ee9153832e9087136e900c3d8e8ff93dbe8bc0f1fe8a44df3e7f60c43e7aaedb2e7625dd8e7455612e70a3fa9e7023c22e6ec4d28e6e45802e6c5a717e6b9cfb0e6b31800e6a47854e66acd38e6595bfbe6003097e5f93c5de598a4c3e51ae467e50281bde4cf23e7e4cb32a0e48c47dce44b50b2e40d8546e39955eee392b92ce359a332e333b2e5e2a1be72e293206de24836b6e229bd73e2160776e215149ee1fd7feee1f673ebe1b2a394e16c2900e0f42f22e0b33483e07c7bbde067a185e032bb3fdfc6d690dfb093c7dfa22baadf5fcfc7df3f120f
  | 6, 18 => 0xf5fa8e5ff5dedc51f5da5a38f5a42a0af599f692f57e28b1f55cc843f51e3caaf4940ed1f493bfeef477bbfcf476af49f45b2b65f45a903ef33e35d5f3180796f2e765d2f2883690f273b024f1f8acdff1bfa95ef1a59126f19600c8f17b9efef103186ff100d122f0e445ccf0ba11e1f0986daff04f91e9efaec6f4ef9a318bef91a0b8ef81b261ef7c096fef733013ef6203f9ef4da853ef43df01ef1c6a34eef17874eeed22b9eed87be5ee8f6c8aee839dc7ee6515a0ee478af8ee1273b9ed8df216ed678b3ced4cee6fed2c3860ed2150faed011c19ec8a22e6ec549be2ec2ece5bec2d679dec017c18ebe2db01ebd6ced7eba6bd9ceb9cda82eb738b5c
  | 6, 19 => 0xfff47c19ff961027ff8dccd7ff89b5eaff8970b5ff844943ff4bbf28fe5dcfebfe5516d1fe23f563fdf9659afdf4a2a0fde9e44dfddb0a9bfdaf27bcfcec0225fccb3653fc1cd521fb9cc196fb81c661fb59aa75fb2e7c6efa92c537fa5cb61ef8a1f638f867c12cf86287bdf836958df836202af802f9a1f7ec9a4bf790e489f787f0e7f76298fbf72ec109f72e8fdaf6edf562f6e568f1f6c2eb5ef652342df64c77aff61649e1f60fd2dd
  | 7, 0 => 0x2e18ed902db817802d338cd02bf4aa502975820028e484802802906027b432e0260f4cb02601bb80256320d0254a4b60249c9fd023e56a5022e3e760229321f021e7fb0021dfac8020fff7e020a349501f3e07301eda1a001dfe0b301d838ff01c739ba01c3b20001c0cf2f01bf50c301a7a788019fb52f019f51af019520ef018e690b0185e19d0183aeef01766d81017544ee016d7b82015f4010015b511e014ed3520129179e01271ba7011f7f4301189fc60103da7000f544bb00e0ce0a00dea98400da455700d64fc300d21c5b00bcbea600ba862900b135ed009df599009978f500759f6f00412c3d002f4827002526510020f43c001c45a10014ac10
  | 7, 1 => 0x6d133fa06ad6fad06a9d42c0694c235068e25da068d4b130682030e0674bcee06487f4b0626d891060bf69f06094b0a05fd14ba05eae67805dba0bf05d8d5fa05d2cb9505b329cf05ab6a770593a65d058f39b4058c7df80578a68e0573298d0567fa510557dc4d055450540547962b0544cdf605406a460532d2370516df3e050cdc2204ec140904e7605104e0789504ddb57304cfcbb004b376ad049fe583049cefe70499b2c10498d968048e503b047e8d15047752aa0474133404625f8904441f6304290a3c0414a8770408fbf903de9a3803c42d3503b1e82a03afd08103acc1d5039a82b7039059ac037c8d3a0331cac6031c85c902f2cd0102eab600
  | 7, 2 => 0x97f4255097d96070971ca1b09646595095dfd54095537f9094cec420945fced0941df5f093090f10918ed4009109c05090e0f7708f88e9108e7e79d08c716c608c04d1d08a8fb0e08a77b2a08a53cc008a19ec20895d5190889983b087d45640875c3bc086df8bb085d017e0828fed70816cbb40812eb5408118e22080df7c00805cd7408028ac80801277907f8aaca07e732cd07d4482407d0ee7507ce1bcb07c8d1c207c6446507ac332c07a6bbf107a1618d0798ef0d07983db6078ccce5076924350768737d0758d026075836e407493bb1074742830741a7a4073e633707359d05072c54ff071274a5070b6e2706fdc40506f3e03006f2491d06d1977a
  | 7, 3 => 0xcd3e9650cbeacf30c9328990c90552f0c76b2fc0c7515ce0c65e41d0c57683c0c405b110c3d1e550c2ff16d0c2ea2cf0c2d49360c2aea730c26fae30c26e5a30c1f09b30c1713cb0c0600430bef8a3a0bc4398c0bb355150bac3a080ba6d6f80b77c9fd0b7770420b49e95c0b39b2ba0b36b2cc0b0d46330b0c86980b0ab8450b0a01d30affe72a0af9947a0acc9fe20ac187330abbeaee0ab46cdf0aa6acb40aa60fb30a89011e0a8353450a75aa570a6fa3900a5db90d0a49c2db0a46a9f90a4667970a432a050a4256000a403a720a3a77c00a3937ce0a0eeb570a06af530a05e1bf0a01adfb09f7460b09dac7a709d69a7109bdaa1609ac9565098a34cd
  | 7, 4 => 0xffe44da0fe6c67b0fd4c59b0fd1d4910fcf05c80fcc143d0fc6a75c0fc40faf0fadf9a70fabc3c80f970d4b0f8b94250f7d0cdf0f5e8c8c0f4449ac0f32a2810f250b2c0f2269d50f1c517e0f190d710f1120150ef217850eeac9300edc4daa0ed51c0e0ed4fd100ed4b88e0ebe310e0eb3a2c90e93727c0e7871670e68f5ce0e62c7b30e58868a0e5684bd0e50224f0e481d260e41de8b0e2bde830e0b84730e04134f0df8e8330df225850de1f81f0db6ae630daeef0b0d973d3f0d8687440d81ad000d7fc1df0d7b28520d7414df0d60e47c0d546c520d4867920d37803a0d2f75e70d1abb230d1a20270d16ec7b0cfdf2310cfa2d810cd85b720cd494d5
  | 7, 5 => 0x130fda26130e3cd91308149112fc6f7712f81fb112e220cf12e1540712db5da612d4145e12c3c65712a6ab2412a5b21f129e49aa128ad4511288b046128628ed127d3d8e12704be1126f0f31126ac74e125f1df2125ba482124890371245fb451227f09d122391de1221d83c121c126e1218d9d31205328f11f546a611eef42e11d469dc11c9fc59119e56a6119a20571194d57e118d0aae1180588911743303115cc89e115b2e171158bc8d113c00b6112ec5f51111940b110693d21101df7d10f5abf310ce361b10c3a54210bfb41810af571910ae369910a0c16410998c0c109959ad10987933108a262d10873aff107c28dc10391595102a73eb1002172d
  | 7, 6 => 0x170a8c801702826616e119ae16c7550716c4ecbb16bb565d16a0d74d169fa60f169f5cd9169cf48d16942b50164fc857164d3a69163e32a71639a28316377f341625c4911603e52015f0592715e204e215b1863715b0bac315a05935159e41e5159dc5ad159b56a6159807a9158cf5071583f51b1578ae8c1567d7b815653d68154ef37815465c651524759c15242337151904b314d7cd4914d1b9a314c25be7149c69bc146e9d3e146d40f41460b59214572b6314486c90144456111425a526140984d713f6d17313e801dc13e34d8013d3a913138bc72e1383ce791378cb9d136fa9de1357233a135185f9134ffb8f1345c7c5133bd6551332ca01131fe96f
  | 7, 7 => 0x1aa077081a939d131a76b50e1a6d03dc1a51aa891a4e16741a28899f1a2448241a141c851a0a201f1a0397ba19eb6a5d19e4b47719da5b9219d89f1219c79f4419c6de7e19b22bfc1972931919728323196c97d4195de6e8194d9690194a9f681946ccc4192f3fd61929eff6190801dd18fedad918fa400b18f7b2bb18f4e10a18ed5c0818da5da418c367c318b68ca618b26e2218a8693818a8008518a064fc1894fe89185ae160182077a4181dbe2818054bf517f275bf17e17fa417cbc60d17c783ff17c2485d17be67fd17bd685317bc20f017a2d1331779933a1769b970176707ad17637fb71747ce40173fcca6172ee108172babbb17210c8f1714a0de
  | 7, 8 => 0x1e3af5bb1e0f8bbb1e0058df1df5c4f81df400891de5ae731dd645d51dc7c5df1dc313eb1dbf8d0c1dbc06041daf8ff81daa88951da1c6791d8b4afa1d7fe80e1d64beba1d450e151d42b9e81d2e7c551d1ff9bc1d1a31a91d134ea11d0f04c81d0839f91cf266f11ce405841cc1ea541cc1c7601cc0dd241cbc6c011ca711891ca1fc5c1c9ec2491c9476741c92106b1c7f660e1c7e081d1c6ef0421c54452b1c3c8e591c2e522c1c1160c61c02e4e51bf4b44a1bf318101bdb1f341bd07d241bb8628c1badd8461ba9074c1ba7fc9f1b9f5cc01b9b06e31b8f4bc21b8f0daa1b60776d1b01564c1afdd39f1af0de741aef46af1add69f51adb9ef91acb7299
  | 7, 9 => 0x22272e9b2217b21a220a9a9b220099e721f40ce021f0ebfc21ec17a221da66e821d1f89e21aa64dc219084bb218b094a218a64562185dc37217fbd7e21638c9c2161cccc213b82992132c46a212bd532212acd6b2128826c2125b1672118d8ca2112506520fdc49f20fb4f1320f8ee5d20e4546420e3556c20d538db20bd10b420b6d82820b14afe20ad5c26208c33c420814bc4206ed1d9206e28eb206cf6d7202d9691202b40b21ff3b0e31ff0e4ee1fe850231fd697401fcef5c61fae5c421fa9b9161f83f96f1f763bd11f6a073f1f49dc541f3416121f2f304f1ede48191ecad99b1ebc9cbe1eb16aba1e85d81f1e69adb71e626b931e5c74251e56cbc3
  | 7, 10 => 0x26099ed52602070a25f197ff25e9af5025c7bf3b25c5d19325c57f8825c5372925b9dce3259f1f6f259f0aa2258b1b2c257943f5257200952565128125613c15252ee82b252a4b262525c6f92521c3b82518219f251127e525054eeb24f506d224d5ba0324cb8b5524c639ab24946f0f248e50e9248544a524821ad52476d72b244c9010242a74e0241a19e72400cca023e95a4623c877c023c6de8523a43ed423a24e1c2399309c239470462331768c232fdfb72328989d232448462305e8be22f9f00f22e6d25922d9bf8422d121d122cfb36122b87d0f22b3913a22a61a2122a39c5a2282cf1e227d94d9227d2b9e226f3018225227cd224e8fbb2238bab0
  | 7, 11 => 0x28f2496d28f114c028d0b9a828ceb45228c771b428c5433128c338c628c249cc28be657028acf73c28a03245289b7f93289b69732885da4d2883f42d287632fc28708577286f8452285f9db5285367de2850803028501b7228437ca22814af7b27feee2527f2fc1927eefdca27edaeb527e5038f27e4956727d7784d27d27a5a27d1bfc227c003a927bf8f0327bed2c027aec96227a2b1ad27872db9278193422780f8822773e486275bc79627420b01273c4f3c2736faa72726dd47271695c6270efc6026f79b6726b6427c26b0113626ae813526929ca9268e2ccc26723f67265991952643d870262fa6ea262f65cd261c62982615f27f26144d36260e8c57
  | 7, 12 => 0x2cd9cdf92cd48a3e2cd05e5f2cbfb75d2cb153e82ca863242ca651be2ca409f32c8f51db2c818c602c7be8862c64bf532c60eef42c38f6c62c2ca8702c235b482c05dd8b2bfb4c212be357312bd342aa2ba02e902b9d09942b9a961c2b93fd502b85abb12b77caf02b69f9522b4dccec2b3290202af61e482af4c4e42af160712aeff1232ae3339f2ad101ba2ac5b9242ac299d12abf74ef2ab297ff2aa17b532a7f6c962a7d9d152a71ab6e2a71985b2a442fcf2a3e98622a3a1b6a2a20277c2a177adb2a14a16929e5db7029c9cb4929c9501129c2baac299e69b3297400f82971d80f296764912941ddd12935e746292d55222920d6ee290c46622902148e
  | 7, 13 => 0x302f8f99302a880b2ff39f242ff00c9c2fd90f922fd77b4b2fcba6f62fa75c792fa0d4092f843a0a2f7e31ac2f7a10532f71d1182f611b732f44ea222f3471162f2f3f132f1865632f14219e2ee6a1a12ee11b4d2ec24ad72e90eb9c2e80ed852e796cff2e5c837b2e5c55862e4f101d2e3359162e2cb24b2e2c67a72e1f778a2e1f209f2e11824d2e01e3162e00a7792df82cc72dee78672de998422ddbe4da2dd5e4112dca65fb2dc19aa32db8ca292dad3e8d2d8a2b0a2d6e90942d6782ad2d48cd4d2d40c1662d2e9a712d2b64b72d1c7bc32d10216f2d0c193e2d0b08af2d07e1022d0161512cfda1512cf45da32cf08abe2ceb381e2ceadb072ce18246
  | 7, 14 => 0x3376af1533725b2e337098c0336fb5a3335bfb61333fecef3332ef6633328a9a33249109331a1cc632f5b1f632f1afcd32e0bed532d4864e32caf5f432c69f3432c40fca32c2068732b8339932adc65a32a56cb8327c9e7a3278a3aa3276ea7c3268995b32681bf43260b7ac322e7dbb31fea9ce31ceea5331ca880231c427d731bdaf9d31ac3e0a318e383a317dda3a315f0dca315e00dd3152907e314ab336311782d5311656bb3115c7c931098b413107d3ae30fcc69730fab30230f76c9330e1c75d30dffb0730d3ff1530d1d4d730c8322930a2a062308f3f3f308ead5a308487ca307ef2763079da87306bc8b9306ae55730462bf63044b910303247ff
  | 7, 15 => 0x3676c04d366a761b3661bf2536607174364f2538364efb093620a0303612699935dc57f135db239335d7765e35cceb7635c8c22235c4a17935b40ba635ac22d8359128c13590771235803b4d3574f688356eb6de3565de74355a4b1e3558b3053548a1e83545db6c3544324d35389f973532e67c350e8d43350a602a3509393734ea9d8534de448634dd734d34d3e2f334d143a234c730bd34bca48e34b762c134aeaf2434a2afe2349c7898348ee9a3347ba6683471f713346473883457b942344b3934341342a63401e4ed33fbeab133f8bf9833f8b6f933e9102333e5174533c0d8fd33b8069c33b2c29e33ac4949338c9ad2338b14573382e6dd337fa1c6
  | 7, 16 => 0x399d2fed39805cce393fefff3924435c392320c83917028c38fe1c8a38f9f1d038f9c94538f7929f38de45a838d71a6938c80f5538c12eb938b2abd838ab9cc138a6e37638a1d70b3899b8e1388ef4ef38879a07387cf532386dc6753865c14c386068c83844dc303839e56e382d8f77381ada5238168c59381516bf380b1a5e380acf4537fd769b37efe89237e7191037e2065137e0382c37d5aeff37bb71f837a23c01377f13a1376f49e8376a4f693763510937585f5937575bd837505abd37424769374100aa373bdb31372ddac8372dcc26372231663705812c36fac4d636d8161936d7b87036d40a5d36d1397b36c5b0ed36bba0ba36aafb6236936f68
  | 7, 17 => 0x3ce2044b3cd69d643cc117773cb7623b3cad014d3ca5244a3c83af333c7eb0e93c7bdb083c79d3023c72b92c3c5fea2a3c57fac93c46429c3c2a625c3bd23dc43bd1ee373bcc4b8e3bcad9623bbb8b303ba992c83ba453603b94fc5f3b901f663b8be03f3b6671ed3b64435b3b61c9ab3b5e2a783b39240a3b22fa393b1437703b00c11a3b00ab073ae373c73ac456db3aab550c3aa7a3773aa0f6463aa0418d3a9f95a83a99cd023a8e31643a8906683a8826b13a7a0f1c3a75cc833a673f433a6372fa3a611d373a4b34ee3a3b3ef43a3459703a2f9a2f3a1fbb533a1aa6c23a046aa13a04541d39f2dbb639e59dbf39d5849e39ae918a39ad638a39a1c177
  | 7, 18 => 0x3f775e1d3f70f8fc3f6d9a083f5fe1ad3f5b35893f4d583b3f2534db3efbbcfe3ef6c24e3ef2c9303ed70dae3eb72f933eb076c03eadf8b13e8fb1d63e7fa7453e764ae13e642c333e51fe3b3e3d7c5e3e2a98cc3e24e9a83e2424c43e1439d73e105ff63e098a5f3e0800243df9cadc3dded5bf3dd370153dccbcab3dbce0d53dbb25ce3db2a2c53daf7d303dad5fbf3da5b91c3da3a9703da22b0c3d9799303d927cff3d91f6c83d83bfe13d82cf403d8096923d71fd593d6f2a1f3d68e4823d58ffe73d5342703d4d45463d4d40833d45e9293d4337b83d41059b3d3c97f43d35d18c3d1bf2473d122f063d0e653e3d0508da3cfa499c3ce83b323ce6d272
  | 7, 19 => 0x430554dd430445ae42f9159c42eb779042e4851042de074342c3c8b242b870d042a5c7fd429bb670428c3b7e4289e7a54266f78e425cce83425c654d4258c7cf424dd2bc423d3c4e4222f01b420b483e41f65a4241deef1b41c3d78f41b7690441a7211b419ed36e4191a7134183d824417ae7e7416e7e79415b06a841588a44414c63494145d1b9412720ce4124f5c64118691c41163ed440fcd26d40f62fdf40f40ffa40e6327b40e06b1a40bd4a3540ba3bb340b8a2d140a8434040a1669c40811af0407e24ff407c02d9403e8c8e403aa2ec401b48293ff1a89f3fe1dd833fda13d13fd9664c3fd81e2b3fad42e13faa646c3f9ec7003f8f91733f8bd536
  | 7, 20 => 0x46a5aa934670065e466882e046588d094657b7be464f7355464e2c544646e00c46459910462ef4d7462698db46201ade461bcd6645fdc92045b5059c45b2fb6145a67cb6459ded53459a7aba458feefb457ce1024576490345701e22456b3bc44566e491456621344561370c455fb1d04559b20f452862d1450f94b944efaef644e3171544d27dc644cd039244c7b74d44b0b53e4493169f448b58424488eff6447f5f9c447f23434468db8444637b7c4458f2cf444e1891444ddd64442d00d143ff470e43e63bc343e3541543bcd98743bb166343a70ae5436d4d1c4366279843654e3f4362df81433fa33f43289eeb4322277f431a0d104307780a4306b86b
  | 7, 21 => 0x4ae809a44ae58e0c4ae0b3c94abf98414abc4f914abb17904ab9e0414ab10ba04aac3dc34a926a694a7975864a63da084a4cd7ba4a4cbebc4a24ec3f4a13c16a4a0a944549f8223749f1948249b7ddd149b68999499b5245497e8ab7496f4ed5496af251495faea7495d748b4954f821494f1930493799024911807a48f220d548b9b19448b14f3c48a30f48488dbb294884aee548769655486b9cc548699d5048621bc64860daab4852601f4830af334812cd734804f0f94800aec547ef23c547e56217477db19f477912bf477294e6474fb32f474db8aa473a6d9247124188470ecdb246f4054246f3f1d646e757da46da15bd46cd9c5046c561e546b17d45
  | 7, 22 => 0x4f3f67de4f0b9f864ef7b6644ef588884eef5b634ee29ddf4ecd1a174ebdb7684e68e09d4e635b894e5aaf8b4e5a8cf94e56f99a4e3c11704e197f304e10be834e0c25b64df6d1214dee8d704deb64974ddfac4c4dbbdc9f4da171e74d2fe8f14d297e064d0e53624ced57874ce69ba94cdc74604cd1a6274cb1200e4cae6cf64cacc4fc4ca2f80c4ca0b7c64c9a8ff24c8e2b884c821a0d4c7de44c4c77bfb74c74d9df4c69cffe4c587df64c50a0f34c3bfec74c2213244bf953694bf1bf454bd1e90b4bb6a0f34b9c124d4b9779ef4b8a3f804b85167f4b6be3774b60c5b44b5be5ab4b550f714b4ef6a84b4480574b36c4a04b2460544afc9a304aee9569
  | 7, 23 => 0x52996d67528bfbb0528a055552857735525ccee85259a305525043505242f00f524263ad523d340c52368d01521771ed5212764f52084b2c51f3ed9c51e1ba9751cea8ce51bb968e51b94a6151a51a245196fd6d5170136451529dc4514d96cf5144eb74513f899f513a3aeb5119fb22511905df5115050e51004d2d50f4e59f50f00c1a50ebe3bd50e8874550dee38250c746d250c1bb7d50c083ea50af841c509f8ca35089060c50806d945078b3fa506f73195069270750641f7a504b97f05047ee3f5047ce89500ee459500d517a5008758d4ffbb3824ffb3acc4feb23b54fe80fde4fc4d3114fb750c94f94b8d24f7b2b5a4f69c7124f620a504f47ef4c
  | 7, 24 => 0x55eaa36555d1961955c74a0f55b28f3855a25b1b5593c9de5582580355784b9c557784d6555e780a555672e1555158f75542636c553eb09b5539a68b552fe3e05522f6105511610f550f9dbf550d954955096b6b55073dee54faefe554b962bc54a8b169548e179a548cc5b55478803b546b9679546a257c54617bf9545a96ab5454258454465654544523635438ec195431b23f542a9fec5412a70453f6003c53e05ed253be501853ad504a539fb7ea5391b86c53756e9b5366bd7e535d66b7534f1015534cfb7a5344b7e2533d603a532862f053272c7c531c3092530dd69552fd234e52f8b83652e515da52e32ea252d41b9452c93ae352b83ce252afc257
  | 7, 25 => 0x59b5a9a259a90d5c59978e565979ab67595f9090594545ac59207f3258fc5c9c58f9f4ac58ec85ee58d35d3458c7185158c2ef5958b05b6658a8938c58a7d3995874c9ef585886a95850cbf4584f69635837f219581e04b25805a1cf58039e4a57f2be0f57b8c68257b8550057b0cc4c57ace74657a46824578e7901578b7161578a7e97577c15f457773057576511a95764c21c573a52d8572871f6571b20315714eb765710d06857106ce856f51c3656d3c25556ac9100569f9d8a569eb1a4569e151f5695158656932db2565ea3e9565d476a56590b955657a16056381351563762ee56337c84562c126856188095560e683c55fd98a955f8209255eebfe7
  | 7, 26 => 0x5dc4fbd95dbfdb0c5db7a25f5dadfbca5d42352f5d2bb3585d09429c5d05a0265d058acd5d03b9ec5ceb5e295ce604265ca8d8215c9013785c8bf8425c6956ae5c5cd60a5c47f1045c4539315c335d235c3153395c2bbcc45c09a8905bed4a165beabc285bcff2005bc3b2ae5bb3a9b85ba6fc795b791fcb5b78f32f5b6ee3475b6d297d5b60eb4b5b4fc2595b4c7f215b3983f85b3093285b212d615b0631845af814a75af068295aef23a75ae2e14c5abecab35abc4e925ab8a9c85a9ecb235a9cf1fb5a9ca8915a8e578f5a79a54a5a5fdbb45a5f46385a4238f35a3cffa55a2b544f5a24f22f5a003fdf59fda14059ee135a59e4d22059e3c8af59d88ff4
  | 7, 27 => 0x615159d7614941da613f8b8b613ba4ef613ae169610981d0610788a560fbbff060ea634a60e5b79460e1902460dd91ac60d24f0f60c081b760adc4f1609ba7106098323b6097f3ff608f820d605cf992605c2bfe602ebcf1602bde8860288ff3602430a3601d50b96013f455600403e25ffed7895fdec53c5fbb025f5f938c875f8c45775f8b3a0f5f83829a5f7401d15f6c6cfc5f66e6445f4dc09b5f48852f5f39deca5f20052e5f1dbb455f1837695f16df6a5f13a1b05f00cb7a5ef7b5895e99b3505e88f3ec5e7bfcba5e79bbf35e6d15f35e58bb835e471a635e214a9c5e1f89135e1836eb5e053f7f5e0276435dfc82eb5dea6aa65de69a595dd01033
  | 7, 28 => 0x64cc926764b7656c64a6aa8e649f79ed649434126493563e649211fa647d1d57647aa27f646f590d644eda1d64392b236438425e6412729763ffed5263eacde063e8c97763df5c5263d14a6963b7f7ba63b72ebb63aa72a863a876a4639d7a816397fc7263965c2863950bf5638540d46382fcd06374814a635f225d635d048e6354dce7634a0f8363498f8a63464687633312d3632afeaa6310a53b62f60e5762e2e9ec62ddcc1362ce0a6862cd417762c7ad3b62adb27b62a89ff7628562b1627e9338627e156e627d29de6245d479623567bb622d0e096215710961f677d061e7a1ee61db2acb61d9161e61afa1a361a3e23f61891ce26185d928616dfee3
  | 7, 29 => 0x678ebea3676ae4a96767de4a6742a7d3673d759c672c09646722ad006713e5b667108e526705e649670425a96700530566f87fdc66f41fba66e018ab66c18c7966c14da766c0cde966a35a25669aabc166988553668c7880668bce1e667e45c8667cc29c6678e44966759eef667312616657228c664bccff664a2e4d664606fd6635611e6633fa2c6621db7e6608c41365f7ba5e65e5a9e965df9c0165dd7ad365d965ca65d168a065bc276e65b9e4e565a57b5165a314906594b1966586ec1b657bce9e657b3878656f6b2e6564da55655e0be1655d5420655c4e5a6539ae466538dc5765364aa6652e1b4b6511e6c664fcd5a064f8cbec64e8456464d9641d
  | 7, 30 => 0x6abd58576abba0e16abb67e86ab6e6376aaaafcd6a858ec16a8406db6a8339f56a7bb2e16a71efd06a6ed2a06a6359d56a5413406a4dfa146a42239a6a40fc8c6a38ec4f6a1e59a76a161b426a0f43b969fcd31869fa5cf269f8150969f6dde669f45ddb69de091c69d7349269c19091699ee82469987c646991695b69904ec9698f8f776986998d6974934769736b1d69548d24693978f969204bcb690ef285690b0d3968ff83c268fb93eb68ec45e968e6746468cdc73668badc8d68b1090968939ee06892e45f688509b668377a746824d211680afefb68025c1d67e354ed67d6a2c867d44f0c67d1992867c9752c67a5dec4679e3ab8679b2929679098b8
  | 7, 31 => 0x6dac660c6da936f06da87bfb6da035b16d9c6fe46d977f9b6d8dd8eb6d7bb8346d77f9df6d71deff6d60d6bf6d468ad96d1b550a6d0d50876cfba4ef6cf699366cf10f6b6ce2ddcd6cd46e566cd1684b6cca26066cc833996cb4bf456cb455396ca5bfe46c96dad26c6b07056c5e9d666c55ce416c4a4ff06c383a706c3019736bff488a6be67b936be15a2f6bd02c766bb6c94b6bb1f39b6ba70ca76ba0ff156b8cc9266b8144326b7a5d706b78b4ba6b6f4ef26b58ddda6b58ac7e6b57a9846b504f2a6b48de156b408f3a6b3316866b3017626afdfaaf6af0fd6a6ae8dddb6ae86a606ad97ffd6ad71bf36acdbf8f6accd4e26ac987926ac4e77d6ac0491a
  | 7, 32 => 0x70cc7a7070cb1ea570ca2e0470c6f30370baa7b3709a5db27098f8c170925831708c395270827fab707dcbb87070be3a704b1802704a4f117032d0ab7029630f70236504700aa6386fd9346f6fd5c76f6fd50b576fc727d96fc2e2136fae628a6faa280c6fa7d2cb6fa224ac6f9d17036f81dd546f72d3006f6ddda66f6738536f543bc36f43ea976f37c2206f36cfa66f36b6b86f2eb18f6efc04706ee55b736edf7c9c6edcd3d26ecd801a6ea8afb66e9fdaee6e9f61156e991aae6e7696f56e73d1506e6656486e573b846e4d77046e464c076e4459026e42516e6e2a2c416e2912af6e1abd2b6e04cb746e04382c6df0fec26dc3b3946dbdca856db1357f
  | 7, 33 => 0x73b7125c73a727dd739d8e07739d6ef2739955aa73944620736b23c973678a4a734c9f76734c790a7348088d7343709f733e28407334fef67334bc72732cb95173217295731d278a731834937304240872f3936b72e3d16772df19eb72c7a5f272bc21e472ba3b1172b857c072ab5f4f72a7aeda72a793dc729f313672800926727f3775727e079d7278be207245fb5b72366ca3722f623071faf0d171f2bb8171f0977071e3fb2171de3ff571d3a02871bd945971afb55271a8d4f071976acb71853a97718536a27179e9417166fa5c7162bd45715882d271541dde7152b6dd711870ad70f6c51f70f5484d70e8ab9670e0f81a70dbcaae70cf873f70cd5ae4
  | 7, 34 => 0x76afa4d376acad0376abcfae76a6eed2769b5a35769aa38876990569768d3e1e766fd0dc766e13a97669dadc765f42f5764e172f76349f8b762fc5e0760b20f27608500876029f3575f0808775ec322d75d3bace75bddb9075b699b575ae586a75acb0c575a42d47758f0db07582fe25757bd3cb757a850f7576db037576423f75735431755e1631755806e1754e91397547b37f752d191a74ee7fdf74e4177e74e27ce574c5ff9774aef28374a1e3d3748aa99a748985367480d247746f8f6a746b1751745d9d987452eaad74529e8e743dfe16743b6ebe74381a6274289a007424f4bd741df4bf7412504373e5a4f873ccaf6873c7e87073c69f6a73c134fd
  | 7, 35 => 0x7a7938dc7a61ec727a5716df7a4904797a32e6c47a25b6d179f9724979f562cc79f474e879f15f8f79ef6f1079c9d65079be46ac7991bd5e7976ef1679716f92796641d979521c9b79436e27791d7bb778fa5a2578f83a3378ec302a78ebe05e78d90a2878d0df7878b9448078b29a8878ad4bf97895e888788c2ff5786dfc597862d6897860e639785ddb12785978f07856f37d780f5318780b1c527806e96477ea04de77d80d1677cd771577cbd18277c666a777bf593677b2125f77a411407791cd2277863a78777c697d77749b7677540ede77496a09773a3b4c77323623771e3820771744f5770faacd77075dda76f1fb2d76e3013076df530676dcc518
  | 7, 36 => 0x7e9e811e7e9d4c937e8710837e8234c07e6b005c7e5eb0787e2cecd07e2a1d6b7e296a9b7e0a408e7deb0c927de855dc7de46ed77dc0d44a7db4f3c07db062427dab38cc7d77ddab7d6f894a7d66c07c7d4a419d7d22d1117d1bcfb67d0f974d7d0c90937d0c8cbb7d072eee7d00d2c87cf70da37ce4770b7ce0aeae7ce0332e7cdaaad27cb029267ca839df7ca027e27c9f7e7c7c85f1297c7dc9917c6b35d47c3f68397c2d859c7c22fff67bff20977bbcd9e87bac4d1a7b9f80657b7199217b50240a7b28e4477b2108ee7b1f951d7b16567f7b103aa87b03262d7afac6a87ae4b3257ac9b8907ac3e1087abd97ab7aade3e47a9eb29b7a9c96c27a98c065
  | 7, 37 => 0x8209a61281f9b0d781f1780481e2fc7e81c8a6b281a9161581a2966481975c238168cc8a8167be348153847a813346f98130b34b8128f3f3812181df8121403f8119fa02811277058103242c80e8b9e880dc8ebc80dabcd280d3e75480ca967a80c3ed5680b8c97c806fd193806943d1806056fb80576af3803070bd80248442802347c3800b22f0800a6d96800a31bd8008788f7ffe9ef67febb44d7fdedf947fcee1ad7fbcc2ff7fa320dd7fa092ef7f8a6c827f8a66b87f89bf0c7f7cb5047f6c93bd7f5dd4017f295a5c7f29300d7f1dbf9e7f1c7ad37ef6390e7ef1f6427eed37017eeba0437ee79cd37ec9c7b37eb814087eb5102b7eb3423b7ea8c185
  | 7, 38 => 0x852257ac8515b8cd85014ca984e7610984d5d99584b61d848489c67d845c63d284582d55844692f58444c2a684439cc98440773484310318842db7348428a1a9841b4566841693fa84135e95840b659d83fa8b3383f4167483be51f683b647ca83b377ea83b31a7d83b2b94483ac3348838cae8a83839ba483783ed3836cb1a6836ab0b3836650848356ee5f83490ab08348f154834619258344af33833dca22833c7e9483324e8f8311c9608311930b83079e2782fdb88e82f711c782e59c1a82c9e0ae82b7dc9882b6236a82a1cddf82a146c4829961da8296f98e828ac9e3827d803c8278c24082771924826c6957826b45a8825a57dc82439bbb820ea373
  | 7, 39 => 0x88d9841188d4431e88c0cb5c88b6d63c88a3b6dc88924f2d886f26cd8869664f8856fc838856635b8844fe92883893c98832d026881a721687ead80287e8a22687d4247987b698fb87b5c41987a912ed87888bea878389bf877d46318778f3be87618c5c875a041087592602874f8de987428a318738119c873771588717158b86f41d3f86d3631f86c2eb4786bb989c86bb277686ba8011868acfaf86603f30865fd91e86453eb986448212861a5c818618a37a860c2be68608582185fefde185db428985d006bc85c1934085bde80e85b6fcdc85b3ccb185a951a885a1f14d85972e088577d8858574e55285721f6a856a8c298569583985437c80853b4c60
  | 7, 40 => 0x8c0175ea8bf8ce428bf7ba2a8bf75da08be0c4fd8bd6858c8bd60d088bbd9c9d8bbc70aa8bab26058ba622f48ba1dbf28ba102998b7f50dd8b6d2c9d8b66e6008b51c3df8b414eb68b3d7ca08b3a1cd38b394dd28b34a47b8b33bd8c8b226ac38b1d15ca8b1cd1a88b12e5758b04dcb88b0452828af2be0a8ac1d3288abe8f1b8aae30e98aa94f158aa2abe88a9882dd8a902fce8a78343c8a76282e8a7535398a28d8968a1656d28a0d691b89f8225889f648b489f3be1789f0105089e6fc4e89e6106889a4a62e898d508d898d1e2e89715d94895dfe56895dd9a18953d4258952d79488f9edfc88f4311788f357be88f1369f88ef7d7188ee848c88ebdfa7
  | 7, 41 => 0x8f9730f68f8cf8c18f8b65ae8f7bf8f38f6eb9328f6c36048f6c0e918f57c6da8f533e868f4fcfee8f2f8aec8f295bc48edcff458edadc728eda91c68ed154168ecf30ae8ec451bd8ead3fb68ea1b5b78e902fad8e8b339d8e84d5e78e84b4558e7fa0178e6ce5b78e5c42998e46ca478e40209a8e032ec18e00deb48dfeff248dfa8a278dde85a78dd424298dd098838dbcab698db1fd5d8d73f9a28d5bdeeb8d51789f8d2c30e48d235a548d0b55aa8cf9e23a8ce6acb38cbfd3648cbb13f68cb5433f8cac4f718ca6ef548ca1c75b8c9ff2068c8d4e388c61a0b78c49c2b48c41cd8e8c3f0db68c3afb688c2b3bce8c231ca38c2048b48c1f086f8c0b847c
  | 7, 42 => 0x933339f89323bdfe92fb6e8992f9ae4292f46dfd92eca66d92e53e3792db058492bd460992acd3a992a9353792a48079929380ab9289fbce92813d8e9274a5289270e19092646ea3925f8789925e91a5925aa1b39244de8392427637923924e79234e5099228fce591ecb7d991e35b0091ddaac391d7069f91c7f51c91a01a479180cfe59179540f91710276916040ff91562baf915246ab914ada459139be069123646d911fadd991176ef79113ee3f910d30c190eb9e8f90e3580390df0f3c90cda95f90c1e166909154dd9076eb63907613239061903f90576200903a25269032bced90211671900bd3a48ff3586c8fc876348fb6970b8faa2cc78f98755c
  | 7, 43 => 0x968cb753968cad86967edfc89677bd2a967690c4966e67f0965c9589965447c696517699964c72dd9643a52e9631868096305e1095eff11295c7433b95b99e2f95ad077595a2e9a2959ee858957fdd3c957a9ecf9553881e954d6df6954c1bfa954a07bc954042659527d4eb95225003951e8ced950c3c8095025f9094f0884194e8795694c3c47a94c02a2794b43fc294b2eb3894acc952949410e39493f2d89492ddb29486a72a9476f8d4944bfb4e944582d4943d6853942428a8941fa722941209fa940b25729400e2b093da0a2093d933dd93c7533e93c488f393c28b2c93a42ade939c8143938b73e29376a3c193593a8c9350940a934ff48a934f2dc4
  | 7, 44 => 0x9abd02799ab8455a9aa960819aa318589a47b1c99a43ff869a3c86029a399e549a31aaa69a2f1d139a23b0e599fbe18699f1845d99e00a1999d32ce299d1a7bd99ceb41599bb987e99b6382999a1c55d998e521e998bcfd1995d1805995d02aa9950b968992cc47f99243b9f991a12f1990ffb6b990ec80b99016ebb98f04ae198eda87898ea6f1298dd158298c8770b98c6cc9598b76a5d989a6e7d9880237c987da96a9867eae99863be119858d15b9851bf22983df041983dcbd69836ef26983614289832fbc79811ba83980f33cf97fd6b5a97d23c1e97d1d21e9773f442974a5a3997348d9c96fce5c696d0132196c8278896ac7d5196a3808196a30e8d
  | 7, 45 => 0x9e7b41be9e672afb9e5cb9a39e5912e49e4ff7719e48f74f9e469a269e36b0469e33d4ec9e3052909e2954c09e151af79e0665df9df4f9a79debb0569deb9d439dc536b89daa7bcd9d9b72049d9395b69d5e72479d3f16bb9d3e8f329cfe674c9cebfdea9cd5fbe69caccde79ca61f269c836fa89c80d7bd9c6d66999c6cacbb9c5e759b9c44bee19c1719c19c14133a9c0fa6e29c0945a09bf53f5d9bea9eb89bea8a5f9bd4a9df9bce994c9bab3d6d9ba9ed3b9b8c41a69b837b049b65def89b5bb1f19b53791e9b52b2589b4596879b2dce579b2cc29f9b2c44b59b1effeb9b0f88e99afbd78b9af22dbd9af166309ae8c2cb9adb719c9ad61d679abe621e
  | 7, 46 => 0xa31de7f6a317fe4ba304b735a2dfbe66a2dee76ea2ca453da2c93c18a2c58cb3a27497a3a2736feea25c45d6a24f97f8a214873fa20a0e4ea2066a62a204a732a2042573a1f6646ca1dd1a12a1c22db6a1ad3066a1ac26f5a19effcba18ed7a9a189276ca184d242a167285ea14b3eada14856ffa124d0b8a10bf6fba10922f3a106fcaea101dc92a0f982e0a0ca5129a0ba2447a09a887ca0936274a0855b69a028cb9ca022680ca01eb416a000505f9fe4afa69fae04fb9f9effc39f9d87719f959cee9f6f4fdb9f67cab99f6457389f49056c9f2debc79f1dec7a9f190a979f143c8f9f0ee7459f0c24059ee9b38d9ee576c99ed42a8b9e99574a9e887bee
  | 7, 47 => 0xa72bca30a72b3a68a71890a9a70e7e54a70893c1a707f931a7070867a6d71b65a6c9ae6ea699bdbfa697cd48a693d7cea672bf8ba66aaf8fa65ce9caa640a41ca6375980a6070061a5f97e97a5ef21d7a5eb0311a5e558d9a5dd0329a5ae4bb6a558841ea54e664ba54714f0a53f8738a5247141a51841d6a50738fda4eb4263a4de2fb6a4d35194a4cc9566a4ba6281a4b7b929a4ae5920a47e0aa5a468f3e0a4626ff5a4484375a4428a2da4234630a41c7b07a416cde4a406231da3d3de2ba3bd8ff3a3b74bbea3b71eeaa3b4a789a3b475bda39c9fa5a398ac2ea39854aaa3749775a372cfe7a36e07d5a33be304a32d150fa32c520aa32a47dca3268cfa
  | 7, 48 => 0xaa26b1caaa2423dcaa223d91aa18243eaa00d50da9f9f4e4a9f8e174a9ef7b1ea9d9cce3a9ce7a41a9cc52bea987160ea9775949a97724a4a96f2ce4a9601590a9536d8da94faecca947f467a93e704aa9377bcba927f774a91b1992a8f38970a8f30c98a8b50a79a898adeca888922ba8811156a87d58e2a85b4af6a8599b7ea8579795a84de7dba84a90f6a846db2aa8442ce6a84315e6a8417749a84135a5a82fc98ea8255610a82101fba80b335da7eaa3c9a7e2338da7e07051a7de7870a7ca4bdba7b27615a7a4d3f6a79e5861a799cf78a78974f5a77d7de0a778c454a768a282a76199bca75d781ea73e0d42a737afb8a7352dc1a734afd7a73369e3
  | 7, 49 => 0xadcd7a96adc2e497adc0950badb1d04aadb0dd5dada7c611ada685f3ad7ea0a4ad74bff1ad6ce09ead3f125fad37c974ad32289dad2932a8ad1e6eddad1cc822ad1aed5fad09eef0acf6a118acf4fbe3acf15deeacbbb496acb391a9aca9e3f5ac85e694ac7bf8f0ac584a90ac3f98f7ac203c81abea86aeabe68b3cabd77a1eabd06a40abceb28fabb3ea56aba9c0c6ab98ffe0ab909ae0ab7128a0ab59a92dab5569e4ab533477ab4afe3fab496af0ab377bdcab1f6bdaab08f5d1aaf860f8aaf7e2b6aaf11330aae4de31aaca7c94aabb0592aab8de38aaadf602aa96c495aa82d705aa820f7faa800584aa6baa8baa687f22aa570991aa452991aa30f7d9
  | 7, 50 => 0xb14a7c74b146c193b12e82a8b11cca9ab104e2a9b0f2383fb0ec7e09b0e0351cb0dcdba1b0c74a2eb0b06ff8b08e7f29b08e6291b07b4d3bb06b3df2b05faebbb053ef57b04a8658b048318cb03c8060b03b1c5fb03a9b5baff787eaaff5a17baff144d5afef98a3afdef203afd6dd83afd5efccafca72fdafb7db31afb5dacfafb0b350afacb969af969bc4af7e5c2daf737364af6e3d0aaf6a54ceaf470c66af44da2daf3327ccaf11b012af09eb8faf001399aee9412baee54362aee08379aedd696eaeb691e3aea402e0ae8e3c58ae7ba1faae7b7888ae744ef1ae6ef4ceae661821ae65c038ae5db543ae49084eae43e66cae2192bcadf473f8adda0e1b
  | 7, 51 => 0xb5212603b5068f18b4fddd0cb4ddd1dfb4d28f2cb4c9c506b4a6fb47b49889d0b496bf0cb462042cb457cd60b457597eb426fbacb4265a72b41f3c63b4122ae2b411f53eb403b48eb401dacfb3ea12e0b3d6fdccb3c9c30bb3c24a54b3bbbd96b387c9c4b3842a74b3686ebfb35ff266b34d471eb345fdbab340376eb33fc670b33cf176b3331311b320141eb2c75d23b2aa4fc4b2a532c5b2a359d7b292ea5eb28f99edb275c1e6b274a0a9b26a3914b26a02deb23ccd8fb2395506b22652b3b2069b61b201e21eb1f42d26b1e78c88b1df46c2b1c0920cb1b90588b1ac5a8ab1918fb0b18896bbb1838f47b16815f7b15eb993b158ad0fb1568ef3b14c9ae5
  | 7, 52 => 0xb881ec17b87ed1cfb8750d6ab848ab6db81852e2b813aba2b80d40f4b7fafb32b7e8b9e2b7d97460b7d57de9b7cbebfdb7c34ed0b7a8f6efb79ae05fb758a4ccb749d50ab737b8cab72f4b60b725744ab703982db6e531a4b6e2d1dcb6e24f16b6e02c80b6df5327b6c4937ab6c40d52b6c0a23cb6b375dab6af85aab6acc6c5b68b64efb67e4a96b66782beb65f5549b6592824b657f013b650d6b6b6451752b63e8ff7b628ef83b6270e3bb61ecb8fb603cd04b5e1844eb5e0c09eb5de5852b5d9db1ab5d85890b5ca4c10b5c668b8b5ba85f3b5b461f1b5af91d3b5aa3aa8b59cf503b58b1f69b57ac8adb5784485b574c2ceb5735a21b545ff79b52bb7cc
  | 7, 53 => 0xbb7ff28dbb7a2eeabb6bf353bb5f66ffbb49c479bb475f2cbb35131dbb3236c6bb067030bae435a9badb5254bac6d6c8baa7e037ba9c640eba97e41bba91991dba905adaba72e06cba6bf53cba618ff2ba5ece26ba506113ba47a138ba30f103ba28212eba1ac1e3ba0a4a0bb9fb3ed2b9eba717b9e2cb56b9d31f25b9cec865b9c6a8d1b9b21282b9af9df4b9a79df4b9a45e1db99c8e92b99af7c7b9839c69b962de3cb962521db95fd050b95247afb94ea2e4b94d94e8b944666eb94439beb9238bb6b91232bfb90d0024b8fa157bb8f461bab8e55231b8de8cccb8ce66bfb8c03314b8b4c543b8a7a1f5b8a2641cb89ac131b88ec8b7b8862f55b886036b
  | 7, 54 => 0xbee4cf57becb0aa5bec94c01bebf8ebabeb104f9beab9042bea311aabe9f0fa5be766b2cbe6b7a3abe5ee8f7be54e56bbe53d37bbe4929dbbe443450be440462be3bf042be390894be350c62be159bfbbe14a030bdf0165cbde508e2bddfe1a1bddf2757bdd97a8dbdc62a65bda861dabda75b24bd8f35b4bd70375abd6c11b4bd5c6ceabd569d44bd53855abd197d31bd16353ebcf80b4bbcf030bebce7fbf5bcd904bbbcc844cbbcc299f9bc9b2421bc885194bc79f6adbc697ed5bc645926bc4e049dbc47357bbc3ab682bc2007b4bc0e880fbbe6e79bbbdea910bbd5d798bbc3aab2bbc01f92bbbca07bbbaadf54bb96ba60bb965987bb9554cdbb825d4f
  | 7, 55 => 0xc242c128c240546fc23da4f7c23b429cc22fd643c22b236ac2223b36c2157f87c2046d3ac1fec366c1f2f63dc1de7afec1d21335c1ca2d65c1bd5ae8c1bbb061c1ad5ec7c1a9c324c1a1f633c1a163d1c194595ac18fbe0fc18ac36bc165d6b1c158b17ac14bae38c1438dfbc125a69bc124aa0ac11b3928c110bd6ec10c93d2c1026a71c0ffa2a0c0fd57b7c0e82d6ac0de2d89c0b58cbbc0aa5d7fc0a94172c0a7fd53c0828f42c04efcebc04a8d0ec0324461c02871dec016ba9bbfccba17bfb0431ebf9fd298bf8fc338bf851e63bf75efa6bf6f1e34bf6dea7dbf5a3394bf52f044bf477b6ebf42186dbf402d06bf1f8944bf1a8222bef44b58bee8615d
  | 7, 56 => 0xc63deca2c626b7cdc61b1e54c618b608c5f87b2fc5eeabb7c5d82793c5c197f6c5bd2dfdc5af49adc5ace161c5aa8602c58eebc9c58557c3c560d4a9c5491281c53b428bc532c1fdc52e1fb3c5265994c524134fc51e20c1c51c6308c50a2d2ec4f838f4c4f17c22c4e571b1c4e0caf2c4d7be61c4cf2a05c4cca2acc4b9cd4fc4b98e87c49d7c16c48f4f70c4817000c46ef841c46975e9c45b15b3c44e1870c44c184fc426f14bc406c3f6c4009011c3e97801c3e22da4c3b3d5e0c3ad4d7bc3a592b2c393e1e4c38bd864c3673a3fc35cbd48c35a0575c34ce25ac33155b1c329ebf9c31c48dac2e7ba3dc2e0bc50c2cf9800c2c63dc8c29ef34ec28ad745
  | 7, 57 => 0xc9db68ccc9d74c52c9b90e0bc9afe55ec9ac6cdec98e47ffc98b03f2c9685f4ec95b1a9dc93615f1c928a34fc9240959c90e5ae5c90b667ac8f91191c8ec0607c8ea4866c8e2cba9c8c9026fc8bad4eec89d7b8fc894f0a4c88eba07c8833829c882d1f6c862bc51c861da35c83fa6eec826fe78c81efb22c80f6476c7eb7b10c7e9128dc7e4a5b2c7db80e1c7db503ac7d51cecc7ccbca0c7c662d3c7c57366c7b9162ac7b58e37c7a8474bc786b9fac756aa88c745edd9c73809fdc72a8082c722d832c7183362c6f9b55cc6eafab3c6d9a3e1c6d8dc05c6d04f85c6af14d6c6a09950c677c7a3c673f56fc6728669c66a983bc64be26fc64bb21dc6478a4c
  | 7, 58 => 0xcd52d7cdcd43454dcd3ae17acd359d45cd330f57cd197cd1cd18a10accef4fa8cce6e03eccda1ac4ccd99578ccbf29a0ccaf9e7fcc9e418ecc98182ccc6e980bcc67d89bcc382b0acc2a050dcc247446cc021746cbe9c9f6cbe6b44ecbd0e45ccbbed836cbacd79bcba7ad70cb914436cb7d8f0bcb7d4e04cb7a5a8bcb78ebb5cb78c448cb5a8e8ccb50d9e6cb3ae2cbcb3a3a7ccb349801cb199ae2cb113012cb0e776bcb0b828dcb096daccb002944cad7f953cac0bd15cabe2c2bcab12130ca9a8855ca8e3519ca7074eeca6362e8ca5b00bfca546425ca294f69ca2828fbca1ff028ca011952c9fba24bc9face79c9f8ee7ac9f3d846c9ea6d51c9e8e892
  | 7, 59 => 0xd168d791d130e37ad11efea4d11e3c9dd111d72fd111535ad0ff3be6d0f46623d0bc3a17d0b92cb0d0b2fbe9d0973b74d02c02fdd00843b7cff0afa3cfe287e2cfcd8743cfb5f3d1cf8b2e49cf76134bcf73c5f6cf6ae6fbcf5420d8cf51c560cf519d1dcf2e0516cf2aecf3cf0d0abbcefa825bcef2f817ceea398ccee27a34ced1b316cecb05edce9d354ace9bbdfbce860fc7ce83a910ce7b1a32ce6b0b63ce50a007ce4ad0efce48fec0ce3806aace317d5ace2efa66ce2e5755ce0d14eace07748ecdfbffc3cdefb0f9cde9f7c0cdd01894cdcdfb05cdc8ba32cdc18071cda55937cd9f80efcd996f46cd95b64dcd851743cd78cfaccd725867cd66305e
  | 7, 60 => 0xd46c49c6d46a5f69d466f399d466ef8bd46549f8d44c5213d44455f0d43a869fd42672c6d42114b9d41e742ed41dce05d41890d1d40ca93ad40806fed404f3a6d3ff0dd7d3f580b8d3f1440bd3ef8addd3eac63ed3d26df4d3cbe778d3bd78b2d39eec29d395b018d394c8cad36c2b26d35f5289d3571d07d3563ec5d347af23d338bdb8d328d626d3208338d31e59f0d3155a6ed2dbcc80d2ccece4d2c7c583d2a6e32cd28da698d28c47b6d2846f97d25c6e74d257e8b9d2451f34d242598fd2310868d1e805bad1cce4d6d1c7e360d1bac628d1ba769bd1b1b30ed1ac48d4d19f9c4cd1920f41d1905613d1816841d17fd6a4d175aa0ed16f895bd16ca0be
  | 7, 61 => 0xd7f0ecd4d7e5e446d7d7b214d7d60451d7ca77cbd7c8d660d7c8ad1bd7c2a30fd7ad4458d7aaa508d793416cd7809995d76bc367d763d9cbd7633106d759f9b3d753c3f4d74112a8d734ab98d719f753d71460e3d6fbd481d6f8dbaed6f2c83dd6e85c04d6e386a6d6e1b064d6a332b4d6951e9fd68d3e27d6827ea1d67fc5b4d670e276d64c4e03d647910fd61a4d78d5fe0fffd5e6dcbdd5d51448d5b41e40d5a576d8d5a17583d59f3e98d57f7a4cd5619c4ad5484081d5443201d53d1000d5220327d5080b7bd4fddfbbd4f48f2ad4f0f799d4eb7512d4e45810d4c3a955d4b5a9d7d4ada4aed49fd409d499a6e4d48ce960d4861306d47a3ffcd46cb26d
  | 7, 62 => 0xdb7c6105db79602cdb73afb5db5a0184db456214db3dab48db33481cdb2c04c2db27b5cbdb24685edb17f248db11d828db08c38bdae5b725dace4958dab6ff36dab5fe11dab1896fda8e0a00da38631bda1a2cb1da05417fd9f7fa3ad9ef3af1d9ec0ea5d9e0ee8ed9dbfdc0d9c9b650d9c9159dd9bcf21bd98f9349d984ba31d982c8fbd981614cd9601a22d95b6233d95402cdd947c3c6d93d87e6d9179516d9150728d8efac19d8ed43cdd8e14a6ed8df48fdd8d69c0bd8c624d8d8c3bfbfd8bf10e2d8bc4c27d8b7b395d8b2683fd87f0030d8785702d85167f6d849a5f4d83add28d83adc2ed8316a54d825c4b2d809fbf4d808765ed8013417d7f9dca0
  | 7, 63 => 0xded551a2deceea45dea93a28dea768b3dea4ce9ede9849e3de91cd35de90c9b4de6d3adade61d0cede4dbcd2de49630fde3eec65de318c70de2b3452de29c0e1de25f21addf9af71ddf47b69ddea6151dde97157ddc76448ddc049aeddb2f137dda1346add926bb2dd8ac6c1dd44ebefdd42fd15dd34ca18dd29ad5edd2587bbdd22f2c4dd2064d6dd193586dd09945fdd0688a6dce541cadcdfd5abdcd67947dcc9e4eedcc45a99dcc2d6ebdcbab869dca43fefdc9f67b7dc80eb16dc79617bdc56894adc3b518bdc0b8b92dc054a56dbff3966dbebff0fdbdc24e7dbdb0b11dbda1018dbd1aeaddbaaaeb5dba270bddb9e4415db95469fdb94eee6db8952f8
  | 7, 64 => 0xe28a04cae283c095e27552aee2590ed6e23b04c5e23a18e3e232b543e22293eee220fcb9e2128133e1fdf0a7e1f74cd8e1f09bdde1e47322e1d5d790e1d31dd0e1cab48ce1c1513be17cf3aae15e03c6e15a7de4e1560784e1410c7ae136414be12a3852e1251169e121e20ae102d5cae0f5d9ede0effe7ee0c595e2e0b9caaae0b0c46fe0a57a9ee081fa10e07f22d5e07e2ddde064854be06426e6e057fc0ce04d6edde03bd2b0e017b384e010dfbae00a2735dffb111edfd0a4c9dfb96348df9c2c4cdf99d6a4df74e913df66fd53df54c55adf541160df38302cdf20247ddf138139df130c3cdefb491adef54073deef912ddeeb28eddee4c313dedb93ca
  | 7, 65 => 0xe6341ff9e6339474e6334511e62b425de626c786e62696f2e61c5f1fe604fcffe5f37bbee5c49980e59d96b3e59bae6ce5728106e571b8c9e54ed277e54da510e545bdb9e53c0e7ae5359600e517c32ce5159907e5116fb3e50d18f3e4db98e8e4bded31e4bb4e54e4aee3dfe4aea01ae4a9c7bfe4a7316be4a63fcce475f5fce4700f6ce46f7636e4642ca7e45d2571e4386609e432b17fe41f2a5be4126c34e400c89ee400a1f8e3e66f29e3cc9162e3c88cf0e3bb7d69e3b29cb6e38c6f84e382c2c8e36f32aee358474be31c2994e311d1c1e3115863e30df211e2d452cfe2cbffe1e2c35ee3e2c23b30e2b96760e2b0efa2e2af43c4e29aa61ee29557f5
  | 7, 66 => 0xe96a477ce9686ec4e9662a53e964c3aee94b2bc8e948e487e940a7a9e93d90ece9378b9ce935373ae9262754e92139dee90ba52fe90b96cbe9060583e90128e4e8f147ece8e13f4fe8cf8ba4e8c044a9e8bab8e2e89b62e1e8997053e8951f77e892c0b4e881f5cbe86884c7e85bedf5e85a7ff3e8538ae5e8368ec5e8336057e824a0abe809258be7f98424e7f44a52e7f13eace7e9b955e7ac6c48e7aaedb2e79d5b38e797c768e78ddb80e76e1fb8e76b2391e75621b1e74840b9e73e66e6e7363237e72b167be71e5c90e71705cde70eadafe6e489dbe6d3c175e6aaed47e69551c9e692fccee66acd38e669c3c7e649bbb3e645a3f3e645392be6343ff9
  | 7, 67 => 0xec92e36cec83f7cfec749d24ec72facaec6e369fec6735caec65e546ec4f9eb4ec4ae460ec41d777ec3416ccec28e3f4ec27864aec24de24ec20b13cec1f306debf8b90eebdaeb21ebd3d22febc63093ebaed3bfeba52384eb9e1ad9eb874b40eb8687baeb7e1f2aeb406b8feb222eefeb1d37caeb06b059eaf153e1eaec9307ead76c5aead01d45eacca4d1eac7b991eac6bae4eac49d33eab99961eab4e2f0eab44034eaac3b0beaa9ed24eaa7c7e8eaa78c21ea8b3a97ea6c0015ea64d82fea624232ea3d9d77ea18ce6cea080100ea074306e9e17778e9e08265e9da8063e9d791d3e9c5a95ae9c4d5cfe9bb41e0e9acd981e9877a69e9840b59e9820a44
  | 7, 68 => 0xf04f03a7f047ce9cf043d090f041e202f02d76b9f0296f4df0251fa5f015cc17efde5864ef95be8def88549def7ab892ef7a01b0ef6993d3ef5ebb5def52e826ef3bb4dcef37a9a1ef335fc1ef2065bcef1a9956ef14a663ef052e23eee669c2eeddb84beed4fd8aeed21892eecba126eeca28f2eeb5ebd3eea663e9eea09446ee9b0dd6ee459ecdee36c9a5ee343295ee1e9315ee12c54dedf34286edf00c4cedef23cbede691f5eddbee4dedcf8362edba3f30edac5b02ed97d271ed8d83bded8629efed7dc820ed57df0ded55252fed2a2a1aed19c6f9ed1702dded105b43ed0b875fecf958ccece046c1ecd4bac6ecc8d02feca2cb5dec99ef6dec94f3ac
  | 7, 69 => 0xf35b8100f34cf26cf34a8132f33fd9c9f32a4c71f30cf2f4f303c3f4f3031826f2e56719f2df2f8ef2d2cf3cf2d02965f2ccc65bf28eda32f286d36bf284aa97f280ddebf26edb8cf261a728f25261f5f24622c7f2462065f22bae07f229f9e4f21bf636f2155286f20d2c36f1fe0360f1f56646f1e82dc6f1e406f9f1de31ecf1dccc71f1da64f4f1ce1097f1c800dff1bbfcddf1b2d8fef1a4b920f18b6326f183bd6ff1784439f1775d4af165d328f1411580f1350785f1327997f12a5164f1195156f1131e82f11141fdf0fbe53cf0eeb9e8f0d31038f0d08e12f0c1d666f0be3d76f0bbd3faf0857a5ff083cb7ef07b02c5f070c8f8f05e0487f050f071
  | 7, 70 => 0xf6f0fbb0f6e28123f6d62584f6d5376df6c05a35f6b2a0f0f6a9cb55f69e5ecbf67ab570f66671a5f65f25e4f642186cf635a2a4f62f3c0af61649e1f6052156f5f1209cf5ed84a4f5e05daef5b4f1e4f5b27c5af5887efdf58012f0f56cfb82f5536598f542c7dcf5373f08f5347684f5325572f51e7c30f51d4b8df5118c29f4fa1d32f4f71225f4ee3618f4ee0efcf4c33fd5f4c177d5f4b303e2f4ad3575f4a64ff1f4a423e9f49f418ef4944c7bf488d54ef46d8c9cf46969daf45b2b65f4581c32f42bd9dcf42435d0f41b78dbf3f766a5f3d7c667f3caa704f3b72227f3a8a818f39f0de1f39b4a43f396896af391ebd2f37960cff3733036f37209e4
  | 7, 71 => 0xfa9cd08afa98c1d2fa8fbb69fa5569cdfa4e962dfa2c4715fa2bdd19fa2b1dc8fa26fbc3fa11d0d1f9f899fef9f0e2f7f9e090e5f9d2155ff9c44b15f9b38880f9af0a77f9963cc4f99310e1f98630cef97762a1f9611aa0f95b18eaf9554771f9552142f947aac1f931cab7f92dd199f9208f7cf91f3fb8f9008fb6f8fcd6f7f8dbc959f8da1b87f87884c7f86bc152f8677c43f8561392f855aad0f84a8b11f848f742f84785d6f8456696f82e5cddf81f627df81aa65df8076a9ef8037aa5f7f80c5df7f54a0af7d9adb1f7c46fa3f7c43d1bf79cbb55f79bc5daf7940a2df7815c1bf7813a1af780f192f760f6a9f75b3d8ef7568747f7566a5bf750e12c
  | 7, 72 => 0xfdeaed64fdbdb5bffdaefc54fda25f83fd93278afd8c0391fd8bcf87fd8afa16fd7b000bfd6ada13fd682a30fd676c26fd5cce03fd4c0f5dfd46b9c0fd28e9f6fd1eab16fcfad091fcef1659fcecae0dfcc3aa8ffcbd4b15fc91a1acfc8bca0cfc604af3fc510e04fc434d62fc34fec9fc1f4ed7fc125e58fc02cecffc010040fbf245abfbe92245fbd4f7bbfbd12960fbc7748afbc1bc8dfbbcb1d0fbb2d812fbafb367fbadfa39fba57992fb88fb78fb77b89bfb6b568bfb50f6a5fb46822dfb426b70fb3e6e67fb32f902fb31eed1fb2e4632fb16a3affb064e04faf68af6faf397f8faefa60ffae68bf7fadd8475facfb439fabc8e16fab0c0bcfa9e32cb
  | 7, 73 => 0xfff9febbfff6fd43ffeb90a2ffe0177cffdd3245ffc9fb9dff945926ff86098aff7ddfe0ff798e83ff70d4d5ff6ccf1cff57afedff570128ff4da10aff3f4c87ff3d1588ff22015dff213a97ff184320ff123350ff11a5e8ff0d80a2ff0402b5ff0082cafeff3cb5feb3c37afeabc667fea4a5a6fea4321afe8c40d3fe82066dfe79b3e6fe6faf54fe46a8dcfe43e0c7fe3fc121fe24198cfe236c5afe0b31bafdf4a2a0fdf3875ffdf0164b
  | 8, 0 => 0x133606d9132809e312fd05a512b5374512a036a6128177ed126f593f126ac74e11f546a611c9fc59111d5c6110bcd6ce10af5719108a262d106602d20f970d4b0f88aeee0f1c517e0ed133ec0eccb7400e9187990e532e160db3a33c0d4c5b2b0d359d660d2c2e290cf6d6570cd4669f0cd29d6b0c9500f20c041eab0bedd9ed0b8bbf6b0b203b970af1fed60a9f6c030a4a180909d69a7109bdaa1609ab8b680970372308cb2a3508719fb807f908f707f0d02407a389060790ca2a07852a5a0769545206d33f7404be9b5d0499b2c10426a5410402104d03e572760346c6ec0327c5450306fda902f5fddb01c0cf2f019bcd0d01737d88011dc737002f4827
  | 8, 1 => 0x244d7067242a74e0241a19e723d4986c23937e852358f6eb22b3913a220a9a9b22057900214b2741212bd53220bd10b42085ba6f2070a600204508b51f96edc61f505e561f28e87e1eb180c41e21c84f1dbf2e791da3c2791da0f8bb1d22f2e51cf1298c1cc9b3b41cc1ea541c7f660e1c3bd1d81c1a73291b9b06e31b54b30e1af782c81ad3e37a1a52295d1a44266019edd2a919e4b47719b15e681983ef5b196926bf1957081118ed5c0818b98c20189246be17c2485d17c0281517a485a0179ba568178028051742223f172371541703b38d169f5cd9167ebc1d1658ec56155b070715571efa14f312d414c25be7147be17a147387c8144456111439cce4
  | 8, 2 => 0x3a9cdd1a3a1aa6c23a1a9e38392a1219382614fb380b1a5e375c328c372ddac836aa157736209e15358f846f3578c84e3544324d352b3a5934dfdb9934bd92e333e83ed833ac494933740dd133549545327c9e7a3263f9b831c32ec331b30d7c30cd8a4230b17a1b307f0a6530452eee2f21b87a2f1583e82ee5f83b2ea7d59d2de5fa242dbb214e2d7c3bfb2d6782ad2d5cd03e2d2b64b72c9d909e2ad2a9b42aa9504829ac8396292e66d928f2496d28a5bcb427d93e0027a4a97827928aca2781934226dddbc726c74c0626b60929268e2ccc25e407c625e00859259565192547379b25029ba324c639ab24c4815c24ba3ed6249d63ef24923197248349f2
  | 8, 3 => 0x4b0d46544a93910d4a258bc54a1cb69d4a0c99e049e5240849dfd61948be36e948a30f48482cc711480017ee47e5621747c656fb47aec13b479295b94749554c4716cec6470ecdb246d9577146ce9687465f78f845d1eda1455fb1d04541e84844efaef644aae862449d41de448b58424433319843cb072843a4cbbe42de074342a809fe41cd32dd417604ab414c6349411da5b740b9cff8408d44063ff1a89f3f643da43f521ef63ef2c9303eb72f933e8587753e51fe3b3e0800243da3a9703da141243d9f9c853d9cd9ed3d88f5423d7b1e3a3d41059b3d0bb5b13d084ce73d0508da3ce83b323c8ae61d3c79d3023c5cd0913ba453603b6b92a33b4067bb
  | 8, 4 => 0x5f938c875f6ce3e65ebd6c475e471a635d3edab75d017f515c6c86d75bcd8fcd5b8a9b545b7badac5a9a33625a910ab55a5fb9955a24f22f59e4d22059bf3e1358871ddb58652e3d56cff38d56a65876564cc3ef562852a05619d07f560409b255fdc57d55da718055b00d5b552f3dc75516b86d5514da2a54bb116253fc1e2653ebb6ee53e9ff7853d943355391b86c538ed0be533d435d532b31af5310cae852e1023b52d41b9452c6dafb526f455b52652dd552377d075164663951529dc45111b38450c1bb7d506e3a1a4fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54ed13bb34e31041e4d5602a84d2f3c8a4cfebf194c50a0f34bba97004b43cfa0
  | 8, 5 => 0x70227bd6700149d46fef2b266f1f7e7a6ebd78496ea16f056e3ca8b56e04382c6d97aec66d6ed5cb6d16df326cd46e566c96dad26c8cdfa26bf88c416bd02c766bbf6b7e6b3d020a6afb3f026aeac5db6ad542766a866f276a20792e6a0e5a806999900369904ec96952e2d9690b0d3968975075688b91116874221a685bd80f684ad96a68273a5d682054d967e36ec2679e3ab867360e8c6722ad006716b47367108e52664b1a33664a2e4d6608c413655e0be1655be55d64ede01564d6e24c64bb1a68644d15206438425e63ff7f4763d8096f630363cc628eab4b620d6f8d61b0ce8d619f6a4561318505611f665760a42f02608a602b6013f4555fecffb2
  | 8, 6 => 0x848b98f3841693fa84135e9584013fe783b31a7d836cb1a683490ab08302b3d682fc9636824ebd7681a2fbbd816c4ed88128f3f38124f5e7810644fc80b185228077f719804dee4d801c3ae37fdfe9057fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7dd7bdf57dcefbd27dc3c7c37d80b43b7d57e2b57cf79aef7c3a52057c1b05047b9abeb87b7c8fb07ac297f57a7938dc7a51c30479ff8fe979fc07f67985c09778ba6f2e77cbd182779b444e76b73a4776abcfae764d3db5764401fc76374ac775a337077596bf2d759045d87584e273752fd48174e1c74f742c1b0373a4843a739f2b397357372d72f58c2c7278be207106087970821968706ffaba
  | 8, 7 => 0x964fc4fc960bbbd995f9626495a70165958aec4595546bd09542aab194ffe11f94dbd1b49492ddb29437159c94213f9093a06ffc92bd460992a935379244de83923c767591ffdd07917f8e97913e368f91360aec911bcb6190dec3a290c13cd3909701199094369190761323906c6bd98ff96af68faa1b9f8f9730f68f8b65ae8f0950aa8ea1b5b78e349d828e3118c78dbf9f568d8425078d4f66ca8d452c7b8d2c30e48cb80d3c8ca877188c5ba5cf8c53b6888c27a7848b9a7c8c8b3625d88b1d15ca8ac1d3288969c3558911bc2488f2ca4188c8f86088c3fb8588a3b6dc87abe5728646d6de861b4d8585db4289859d96c6857f377784d2c17584d0ab2d
  | 8, 8 => 0xa6ea9da8a69e95f1a61c3eeda5ef21d7a5dd0329a57263d1a558841ea549f6c7a4c9dd97a4c92733a45bcc45a42a80b8a4234630a3bebdf8a3bd12ada3ac4ce7a38fee89a304b735a2729855a156df12a0e18795a08ce91fa04f7c21a039bc45a022680c9f574e1a9ee8568d9e34edaf9df24a1a9deb9d439ddb52d89dc6e8679d717a869cee05e09c6b500d9c26fc249c08a19f9bed4a379bea8a5f9bce994c9bca85189ba44aeb9b87d20b9b67b39d9b4c7f429b237b579b0132a19a8d182a9a7af97c99f9d8c399d4553f999e3acc991cda3d98e639c898c8770b989ed46797de4ccf97a2ad88979476b897941ecf9790a9e096f519d9966e67f096608734
  | 8, 9 => 0xbb5f66ffbb553d6fbab4727aba47a138ba322c81ba2b822db9c192a0b9a45e1db981579cb93140c9b8f04debb8db3bf4b806c79fb7d2f7b7b7794bf6b75d58fdb750509fb6e02c80b6df5327b6c414e4b6b375dab5f481dbb5e0fc76b5d6d36bb535655eb49043bcb41a71fab40748eeb3ef6d88b399a266b3954d11b35ff266b32747c9b275c1e6b25ec8e9b19e29acb1838f47b158ad0fb14a7c74b141b29ab0b62913b03b1c5fb0316723aff87daeafabcd08af359018af1d0a4eaf0a244eae08364cadb8d1c0ad70b361ad1f9a1cac719787ac584a90aba7945fab8e1314aabb0592a906a98fa8fdcabba8f48ae1a8aceb64a7de7870a7420870a70cc526
  | 8, 10 => 0xd1c37e0ed175aa0ed118e234d111535ad0bc3a17d0ab1f49cf54f589cee4c42bcedaf033ceca0d03ceb7c1d8ce904c00ce63f497ce16f6e3cca5cfb7cb694c08cacb121cca8c625dca5896e9c9ad816cc98e47ffc972257ac90dcec6c8f91191c7fd48dcc7bf284bc7abb727c708d5a6c6dc9e7ac68acfd0c634e73dc613a061c5ca4838c5af49adc5825014c52d073fc5164b1ec4cca2acc48f09f6c4628c2dc43bc065c3827a75c3753fb4c242cba7c2157f87c1ad5ec7c18ac36bc11b76cfc0a94172c088584ac060a091c02871dec02126d4c016ba9bbfd6d0e9bfa320febf942fc8bebd2cbbbe2c3e52bd95ab3dbd541193bd15572dbcc844cbbc1d1430
  | 8, 11 => 0xe7311744e7125d9fe6918e0be62388c3e5f93c5de5f2c308e5116fb3e50d18f3e4ee680be3cc9162e3c453f9e3412cc1e2760958e2182b15e1f09bdde1edd638e0b0bd65e042b81de010dfbadf5c7d15df1b03fddf0b1436de9c7c68de2570bcddda770fddce86eeddb2f137dc851221dc5b1b28dbff73e2db7c6105db747efcdb152e11dae1e332dabcacbbdab6ff36da1ba67fda067d68da025fd3d99ad6ebd982c8fbd80e38fad7c1c93cd7a6873cd749a837d676da41d647465fd544585fd5053b33d4c65289d48d31c6d43a869fd428db12d4034cd6d3f99519d3f12e28d3d6fe7ad3ba0645d35f5289d358ca24d2c7c583d277431ed271ba71d23eabb7
  | 8, 12 => 0xf9554771f92dd199f8efc2edf8ec2452f8350b36f7fa7a3ef7d668baf7af6be0f7a272fef779aaaaf6b00b97f63e7977f46969daf42e45c1f303c3f4f28c5bebf26d989ff24622c7f198da04f071128bf05ab396f029aa86efb5a3deeeeb9e09eecba126eeca28f2eeb98278ee9b0dd6ee9a4055ee18b783ee12c54dedacebaced6973f8ed070007ed03ec8bec9f0221ec85e6b5ec663512ebf3dd49ebeba476ebe13684ebc5bbfbeb7d2b56eb6b0ca8eb500845eb406b8feacf38b1eace13c6eac36ef1eaac3b0bea5d0618ea36d74aea26b1ebe9e3dfc4e9b88a37e9a9cac8e9877a69e98254f0e91e322fe8a9e5dbe892c0b4e7d7a280e78c552be76e1fb8
  | 8, 13 => 0xff89d50dff33d146ff257e59fee73185feceb7ccfebb539efe971ab2fe96364ffbcfa734fb3c38d9fabb6945fab21684fa359d84f98cef47
  | 9, 0 => 0xfe971ab2f9554771e5f2c308c708d5a6c68acfd0c43bc065bc1d1430b40748eea0e187959437159c8ff96af68302b3d65d017f514e31041e46d9577144efaef6448b58423d084ce7358f846f196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000000012100000002044121300000050c5200000002044120d00000050c52000000000000008000003248120c0000000000011000000000001700000050c520000000000000150000000084100000000000a1000000032481205000002044121300000000000060000000000009000002148120c000000001210000000000000110000000000017000003048120d00099310c530400000054842000000000000017000000000e10000000000c5100000000000001300000000c51060000000000008000941048130a
  | 5, 1 => 0x50c520000000000000170000000000006000000000000500000354412070000000000015000001044020000000250c52000000032481205000941048130a000000000001700000204412130000000000011000000000a1010000000000011000192108530200000050c5200000000000001b00000000000090000000000017000000000000800000050c5200000000000001d00000314402000000000000017000003044121300000304c02000000000000017000002148420100000000000130000000000017000000000a100
  | 5, 2 => 0x110000000000011000000000a10000000000000100000035440200000000000e100000000000001400000050c520000000000c510600000104c52070010920441304000000000000900000050c520000000314842000000000000011000000000a1010000000000011000000008111300000050c52000001921085303000000000001000000000000180000000000019000000000000900095310c530a
  | 6, 0 => 0x17000000000001700000054c42020000000000008000000000a101000001044020100000050c5200000003248120500058425053040000000006101000000180a20000000054842020000000000014000000000000d000000000000d00000000000060000000000021000004000a20000000054c8201000000004110700000000c910000000054c42010000000084102000004000e20000000000811050010930481304000000000000600000000000170000000105107000000000a100000000180a20400000000c5100
  | 6, 1 => 0xa10000000000000000000000006105000000180e20a0000020480200000000000e100000000008410a00000000c5100000000280e2030000000000005000004240e202000000500a2000000000000003000000000000d000000000000d00000000000140000000000014000000000001b00000304c0200000000000000f00194424c5302000000080e20000000254c4204000000081220100000000000060000000002100000003544020000000058812000000020480200000000000000800000254402000000000806202
  | 6, 2 => 0x60000000041113000000080a200000000000000d00000000c510000000000811020000000041107000000000e1010000000000016000000000001100000000c1113000000000000900000354402000000010440200000000000002000000000c5100000000000001600000050c5200000000000001800000000841020000000000008000000000e1020000035440201000000080e201000000008110d00000304062030000000000000000000000a1000000021484201000001044020000000000000170000031402200
  | 6, 3 => 0x50c520000000314802000000031480200000002044120200058324c53040000020441202000000000000200000314c4201000000180e2000000000000000000000000000800000000000170000035440200000000000000600000324812050000000806201000000000000d00000214842010000000000014000004140a20000000008122010000025041200000000180e2020000000000013000000000001500000000c910000000000401000000000000016000000080a2000000000000017000000000a1010000043006202
  | 6, 4 => 0x244c420a000002148420100000314022000000000000017000000000001b000000001210300000050c52000000000000017000000008110d0000000000017000000180e2040000000806200000000000000d000000080a201000000080a202000000010910500085204413040000032481205000000000610200000028122000000000041107000000000000600000154c02000005842505303000000080e202000000500e20000000000000060019442441304000000000000c0000000812201000000000000800000000c5106
  | 6, 5 => 0x411070000000000020000000180a2010000000080100000003248120500000050c5200000000000001700000050c5200000002504120000000000c5100000000280e20a0000000006101000000000000d00059201053000000035041201000000000000f00000314c420100194424c5302000584050530400000054c420400000304c0200000000008110500000254c420400000000000060000000000006000000000a100000000280e201000000080a20100000000000080000000806203000000000e1000000000109105
  | 6, 6 => 0x6102000000000001400000000000020000000109105000000000000d0000020441207000002544020000000304c020000000204802000000000000017000004140220000000050c520000000400c020000000000000170000000000002000000181220200058304c530100000314c120000000000021010000000002100000000000a100000000008110d0000000000017000852044130200000000c51000000025440201000000000e10000000304c020000000314c0200000000180e20300000051052000010920441304
  | 6, 7 => 0x2544020200000304c0200000000000610200000154c02000000021484201000000000000c00000008062030000000000006000582044130400000000c510a00000000000100005820441304000000080e20a000000008110d000004248120400000000c51000000000012100000000180a200000002444020a0000000081113000000000610000000050c5200000000180a2010000000000008000000008111300000250022000000000000005000000000001900059200c5300000000000001600000000000060000000000013
  | 6, 8 => 0x60005820441302000000280e200000000000a10000000314c0200000000000001500000000c510600000008122000000035402200000000000000c000000181220100000204412020000000000001000001408120a00000000c51000000000806202000000001210200018314c130000000104402010000031402200000000000001500058405053030000000000015000002148420a00000354022000000000041100000000000610500000250022000000032481205000000000000b000000180e20200000050c5200
  | 6, 9 => 0x1044020000058204853020000032481205000000080a200000000548420300000000c110d000000180a201000000080e200000000080a2030005820485302000000000e102000000548420000000354022000000021484201000000000210500058204853020000042406203000000548420100000314c4201000003544020000000304c0200000003140220000000000c510000058324c53020000000000017000000280e20400000000000110000000000006000001044020000000314c420100000000c51000000000000013
  | 6, 10 => 0xa101000003000a200000000000000c000000280e200000000500e20000000000c0100000003140220000000000061050000000081105000000000a1010000000812200000000000000f000004000a2000000000000017000000000001400000314c4203000000000210000000000000110000000000006000003140a200000000080e20200000314c020000000314c4201000000000000900000314c420a0010930481303000000180e201000000180e2010000042481203000000008110d0000031485200000000180e200
  | 6, 11 => 0x811020000035041201000004240620300000058c5200000000080a200000004148020000000000c510a000000180e204000000000001900000214812030000000000008000c121481303000000000001900000000000110000010440200000000004110a00000450412020000000000009000000000610100000104402010001821481300000000000001c000000010910c0000035440201000000000610400000000c910c00000000000060000000012100000852044130200000028122020005840505303000000008510c
  | 6, 12 => 0x411070000000000011000000080620a00000324c820100000314c4202000003248120500000400c0200000000000a10000194414813000005842505304000003248120500000000000150000000012101000000000a10000000050c520000000324c8201000000280e202000000000e105000000000001500018314c130000000150c1201000d42050930300000324812050000000806202000000080e200000000000000c000000000000c001093048130400000000c910500000450412010000000000006000000000000f
  | 6, 13 => 0x411000005842505303000000000000d00000354402000000045041201000000000000f00000314c420100000000c010000000050c5200000000000a101000003248120c00000000000020000000000014000000080a200000000000001b000003141220000000354402010000020480200000002148420100000000411000000031484200000000080a20100000050c52000000000000006000000181220000000450412030010930481304000000004010000000000c910c0000000000007000000180a2010000000000017
  | 6, 14 => 0x3248120500000424812040000000006104000000590020000000000c5100000000080e203000003140a200000000001210000000050c5200000000004110d000003248120c000003548420100000000000090000005105200000003144120700000000c510000000001051000000000000018000000180220200000254402010000000000004000000180a2000000000000001000001044020000058204853020000000000017000000000000d000000010510000000450852010000000000006000003140a2000000000000014
  | 6, 15 => 0x1093048130400000150c1201000000000a104000000001210200000000000000000021484201000003248120c0000000000006000000000e103000000000001400000000000210000010440200000003248120500000050c52000000035440201000000548420100000054842010000000012104000000080a20100000304062030000000000016000000180e2040005842505303000000000000600000354022000000010440200000000080e20000000058c52000000025440200000002148420a000000008410200000050c5200
  | 6, 16 => 0x314c42030000031412200000000080a20200000050c52000000010440200000000081220300018314c1300000000080e201000000381220200000154c0200000000000a100000000004110700000250c52000000000006104000000180a201000000004110a000000000000b000000000000100000000121000000000000008000003544020100000000000060000000000002000000000000600109304813030000045085201000000000a1000000000006105000000000000900000050c520000000008062040000000000008
  | 6, 17 => 0xe10200000254402010000000006101000003248120500000304c02000000000806201000000000001500000000000010000021484201000000000a1000000000000014000000080e203000000000001c00000000811130000000041107000000080a20a000000010510700000000c510000000000021010000020441207000003140620000000000000110005840505304000000000e10500000254c520000000450412010000000000008000000000e1020005820485303000000000e10300000350412010000000000006
  | 6, 18 => 0x800000059092030000021481202000000000e10100000000c51000000042402204000000500a2000000000002100000000000001300000000000140000005484201000000000000f0000002812200000004140a20000058425053030000000000015000000281220100000304c020000000058c5200000001044020000000000c5106000000080e2020008520441302000000000001c000003140a200000000000a105000000380620200000314c42010000000806200000002148420100000000000130000042481203
  | 6, 19 => 0x280e2010000000000008000000008110700000314122000000042406203000000008111300000000000130000005105200000002148120c000000180e20000000000000150000001812201000000000001500000000000080000001812200000003140a20000058304c530100000304c020000000000c5100000000500a2000000000000006000000590920300000000000060000000812200000000004010a0000035440201000003140a200000000000000d00000050c520000000000c9105000000000a1010000000000017
  | 6, 20 => 0xd000000180e202000000180a20000000000000150000005484201000000000000c000000000001700000400c020000000314c420400000000000080000000104105000000080a200000000000000600000000021000000000000009000000080a204000000281220000000000c9105000003140a20000000304c0200000000000000000058304c5304000000000a100000003144120700000314c4201000000000000f000000000e1000000035440201000002044120200000314c420300000000000060000000000013
  | 6, 21 => 0x3000a20000000000c9105000000000001500000204802000000000085100000000000610500058204853020000000000011000000000000d00000000c91050000000000016000000000000600000050c5200000002444020a0000000000006000000000a101000000000000900000354022000000000002100000000180e20100000054c420100000000c510600000000021000010930481303000003140a200000000000e1040000000041101000000010910c000000080620100000050c5200000000000001d0000000000017
  | 6, 22 => 0x548420100000244c420a000000080e20a000003544020000000000811020000000000019000000280e20100000000c1100000004240e203000000000610300000150c12010000000000009000000000000b0000000000019000000000000d0000000012105000000000001700058204413020000000812200000000000a10200000354402000000000000017000000000000b00000050c5200000004240e20300000154802000000000000015000000000001500000000000180000000000017000000080a200000003248120c
  | 6, 23 => 0xc51000000000000016000000000000900000054c420100000324c82010000005484201000003140a2000000000000006000000180a2020000000000017000000000001300000000c910500000250c52000000000000017000000000a100000000448420a000002148420a0000025440200000000000000d000000000000b00000000c010000000314c4201000000000000f000000000000d0019442441302000000000000200000314c4201000000000000d0000001812201000000000001600000000000120000000002100
  | 6, 24 => 0x280e2000000000000001000000000000c00058324c530400018314c13000000000000010000001408120a000003140620000000058c020000000000c510a00000000000140000045085201000000000001100000314022000005842505304000000000001a0000032481205000000000000800000008062010000035440200000000000001500000214842010000000000015000000000001c00000000000150000000000009000000000000d000000180a20100000000000130000000000017000000000610200000150c1201
  | 6, 25 => 0x54842020000000000006000000000e1040000001812203000000000000d00000314802000000032481205000000080e2040000000006100000000000000d000000000000000000000c9105000000448420a000003248120500000304c0200000584050530300000050c520000000050c5200000584250530400000314022000000021484201000000008110100000000000090000025041200000584050530400000314c420a00000314c0200000000180e2010000005085200000000000001400000314c42010000000081113
  | 6, 26 => 0x314022000000000000013000000000000d00000000000170000000041101000000000000b0000042481203000000001210500000000021000010930481303000000180e20200000314c420100000314c420100000050c520000000214842010000020480200000000004110700109304813040000000000009000000180a201000000180e20a000002044120d000000000e104000001044020000000314c4201000000008110200000150c120100000050c5200000592008130000000250c520000000000000150001821481300
  | 6, 27 => 0x600000314c4204000584050530300058304c530100000304c020000000000000080000000000018000000000000d000001550020000000000811130000000000001000000000000600000050c52000000000002100000000000000c000000000001400000050c52000000000041100000000000000500194424413020000000000017000000000001c00058304c53020000000006101000000080e20300018314c1300000000280e2020000035402200000000080a20100000000000000000000000014000000008110c
  | 6, 28 => 0xc510a00000000c5100000000010910500000050c520000000244c420a000000004010000058304c5302000000000000f000000000000d00000054c5200000000180e200000000000001700000354402000005820485303000000180e202000004140a200000000000001700000424812040000000041101000000000000b0000000000003000000000000c00000354402000000021484201000000000000b000000180a203000000001210100000000c510600000000c9100000000000000c0000000080100000001540e200
  | 6, 29 => 0xd000582048530300000000000060000031480200000003140a2000000000000008000000000610300000050c52000000025440200000000000000d00000104402000000035440200000002148420100000314062000000000000011000000000002100000050c52000000035440201000000000a1010000003812201000000001210000099310c530400000151092050000000041107000000000000d0000000109105000000510520000000000061040000035440200001142008130000000000021000000000812201
  | 6, 30 => 0x60000000000000000000000000f00000000000170000045085201000000004110a0000000000017000001408120a000000080e201000000080e201000000000001100000054c42010000035440200000000000000d000000280e2010000035440200000000000a1000000000081113000000000000100000304c020000000000000190000000000000000000080a201000000000a100001093048130300000054842010000000000015000000180e203000c52048030000000000000130000002812203000000000000c
  | 6, 31 => 0x17000000000000d00000054c820100000058c52000000000000008000001044020100000008062010008520441304000000004110700000000000010000021484201000004248120300000050c52000000000000013000000000001600000424812040000000000005000000180a20100058324c5302000000000000c00000000000090000045085201000002148420100000028122010000002812202000000000001500000050c520000000054c42030000000000015000000000000d000003544120000000000c5106
  | 6, 32 => 0x3148020000000314062000000000000015000002148420100000051052000000000041100000000380a2020000000000000000000000001700000050c520000058405053040000042402203000000000001400000000000060000000000000000000008510000000314122000000025440200000000000000f000003144020000000058c92000019441481300000000000001000000028122010000000000018000000000000100000214842010000035440200000584250530400058304c53010000042481204000000000000c
  | 6, 33 => 0x180a202000000000000d000003540220000000400c0200000000080a201000000000000d00000000000140005820485304000003141220000000054c4202000000000a10000000400c02000000000000006000000180e203000000004110a000000000000600000051052000000000006100000000000000500000400c020000000000811050000000109105000000080e20100000054c420100000050c52000000020480200000000000000d000000000000600000054c42020000041402200000000000000f0008520441302
  | 6, 34 => 0x45085201000003504120100000400c020000000000c51060000000000017000000000000800000000c110000000050c52000000001812201000000000000d000001408120a0000000081113000c52048030000000051052000000000002105000000000000600058204853040000000000015000000280e20000000154c0200000000548420200000050c520000000000c5100000000180a201000000004010a00000000000060000000000000000002544020000000050c5200000003140a20000000150c12010010920441304
  | 6, 35 => 0x109304813030000000000013000000000001c00000350412010000000006100000000000a100000000000000c000000004010100000038122030000000000015000000180a202000002148120c0000000000006000003141220000000000000060010920441304000000181220300000058c52000005842505303000000180e20100000008062010000000041107000002148420a00000314c4201000000000000d000582048530400000000000110000020441202000003140a200000582048530400000254402000000000000000
  | 6, 36 => 0x1100000000c5106000000000e10400000000000050000000109104000000000a100000002544020100000214842010000000000009000000000000600000104402000000020480200000000500e20000000314c420100000000c9105000000000001400000250c5200000000180e20300000000000170000042481204000000180a20a0000000000014000000000001700000250c520000000150c120100000000000080000000002104000000000610100000450412010000042481203000000180a2010000000041105
  | 6, 37 => 0xa1010000000806200000000000000900000424062040000000006101000000004110a000000000000f000003248120c00000314c420100000214842010000000081102000000500a2000000031412200000000500a200000000000000d000003144120700000054c42010000000000006000000000000600000000c9105000000180e2020005820485303000000000000f0000021484201000003140a200000584050530300000000000060000005484201000000180e20300000314c4201000000000001400000400c0200
  | 6, 38 => 0x80e200000000000000000000000c9105000000000610100000000411130000031402200000000000000700000000000000010520480300000002544020100000054c820100000000411070000035440201000004244120400018314c13000000032481205000000000000d000002148420a000000000a1000000045041201000000180a20200000001041050000020480200000002544020000059200c53000010930481303000000000e100000000000000b000000080620a00000314c4201000000000a100000000000001c
  | 6, 39 => 0x2048020000000000811010000000081113000003248120500000000c5107000002544020000000058852000000000000003000000000000d00000354402010000001812200
  | 7, 0 => 0x400000000811000000045041201000000000000300000000c51030000000041101000000081220400000000000140000042406202000000000000800000000000080000000081105000000000a10500000000851010000015109204000000000610100000000c910c0000000000013000000000e1000000021481204000000008410200000000c5100000000010910400000058c92000000000000007000000548420100000000000010000000006103000000000e102000000000000100000000000050000000000000
  | 7, 1 => 0xc110400000000c9100000000000a10000000000c510100000000061030000000006101000000000000100000000c010000000150c92040000000000013000000000000100000000000050000031402200000000000a103000000000e100000000080e20300000000021010000000000004000000000a100000000000e105000000000a10000000000000010000000006102000000008110a00000000c1100000004508520100000000061030000000080100000001500a20100000000c1102000000000a10200000314c4202
  | 7, 2 => 0x1b0000000000007000000000000d00000000c5100000000000e10200000000c9100000000000000600000000000000000000000011000000000610300000000061010000000041102000000000610000000000851020000000041101000000001210100000214812040000030481203000000000001300000000000140000000105100000000000000d000000000000c00000000121000000000109105000000000610100000424062040000000109103000000080a200000000000000c00000000000170000030481204
  | 7, 3 => 0x281220200000001091030000000006104000000080620000000424412040000000006103000000000e102000000080a203000000000000500000000c41020000000081105000000000000c00000000000130000000000004000000000000c000000000001700000204802000000000000018000000281220200000000c11040000000002104000004140220000000058c52000000000002102000000000e1000000000000006000000000000000000000c51000000000000000000000000a10100000000061040000042406203
  | 7, 4 => 0x35481202000000280e20000000000021000000000080100000000004110a000000000001600000000000170000000000007000000000000d000000180e200000000008110c00000314c42020000000006100000000000000d000000281220200000000c110200000000000150000000105107000000000000600000000811010000000000007000004548520300000000021010000000084101000000000001500000000c11030000000041100000000000e10100000058c920200000000c5100000000008510c00000000c110a
  | 7, 5 => 0x210a000004240e20200000000061050000000000006000000000000c00000000121010000000000005000000000001700000424c12030000000041101000000000610500000000401010000031412200000000000000b000002148120400000000000140000003812204000004240e2020000000000005000000000001500000000c0100000000181220000000000851010000000000003000000000000c00000008062040000005484201000000000a1010000000000001000000000000900000000851050000000000003
  | 7, 6 => 0x4148120000000324c1204000000000000c000000000a10500000155092040000000006105000000004110200000000c5101000003540620200000000851020000042481204000000000610100000000000040000003812202000000000e10200000054c420300000000c1100000000000000b00000314c12000000000084101000000000210200000000000010000000000007000000000a101000000000210100000000121000000000000005000000000000c000000000610200000000c510000000324c52040000000000001
  | 7, 7 => 0xe1020000000000002000000000000500000425052030000000002100000000000e101000000000a101000000000a10100000000061030000000000014000000000610100000424c12020000015081204000000000e104000000010d103000000000000c0000000000007000000000000c00000000c410a00000424022030000000000006000000000a10000000000c910000000314c120100000250c5200000000000e105000000000000b00000000811000000005909203000000000001600000000811020000000000019
  | 7, 8 => 0x61050000000000005000000281220400000000c5104000000010910200000000061030000000101103000000000000000000000000150000000105100000000000000900000000061020000000000005000000280e20200000000c5106000000000000500000000c1102000000010510000000000c1101000000000001300000000c510000000424c1202000000590d203000000000a1000000000000013000000008110200000000811020000000041102000000000e104000004150120300000000c11030000000084102
  | 7, 9 => 0x500000000c510a00000000000020000000041101000000180e204000000000000c000000000000c0000000000017000000000000c00000415012040000000006102000000000a1020000000000005000000000210400000018122010000000081102000000000000c00000000000170000000006100000000010510000000000c510000000000c110000000000000140000042402202000000000001b0000000806200000000280e2020000000000011000000000000d0000000000009000000000000d0000000006100
  | 7, 10 => 0x6000000000610000000000801000000000000001000000000a10200000000c110200000000c910500000000c51000000005085200000000000000c000000000a1010000000006102000000000610a000003140a200000000004110000000000c5107000001500e202000000000000600000000c5100000000000000b00000000811000000000000001000001510920400000000c5100000000180a2000000000006102000000000e102000000280e2020000000000017000000280e20100000000000080000042402202
  | 7, 11 => 0x85107000000000001700000000c910c000000010c10200000000c910100000000000010000005406204000000000001300000000000070000015081202000000000000100000000c1100000000000000c0000000000006000000180a202000000000610500000314c420300000151092040000000000008000000000a10200000314022000000000000014000000000610100000000000130000000000015000000000e102000000000000600000000061040000000000003000000000a10000000000021000000000081102
  | 7, 12 => 0x80e2040000000041101000004504120200000058c5200000000010910400000424c1203000000000000700000000061030000015101204000004240e20300000000c110700000000c110000000000851010000000000006000000000610100000000000070000000000005000001510920300000314c1200000000000000600000214812030000000012100000000000610100000000c4101000000000000d000000000a10a000000010510000000000000020000000000003000000000610400000000851010000000000018
  | 7, 13 => 0x109104000000000a10300000000000060000000812200000000000001600000000851050000000085102000000010910500000000000000000000000008000000000000d00000314c4202000003048120200000254c52000000000041104000001500e2030000000081101000000000000d000003544120200000000061010000000085100000000000000000000000c9100000000001210200000000000090000000000000000000010910300000000000000000000041105000000000610a00000324c1203000000180a204
  | 7, 14 => 0x12100000000010910300000000000010000000084102000000000a104000002148120000000000c4101000000000001500000450c9200000000000e100000000280e20100000000c9101000004140a20000000000c81010000000000004000000000000a0000000000014000000000000100000000000090000000000005000000280e200000000000000700000000841010000000002101000000080e2000000000000015000000180a201000000000000400000324812010000001812201000000000000f0000000000007
  | 7, 15 => 0x841010000000002101000000000e100000004548520400000000c810100000000000150000000006100000000000000c00000000c11040000003812203000000081220300000000000070000000000001000000010510000000000c110300000000000000000000000006000000000e10400000000121040000000080100000000000210a00000000000060000000041102000000000000800000000c5100000000000001a000000000001300000000000070000000081105000000000000a00000000411020000000002103
  | 7, 16 => 0xe1020000000081100000000180a202000000000a100000000000e102000000010410500000000000040000000002103000001550920400000314c4202000000000a100000000000a101000000280e204000000000000e000000000000100000008062020000000000002000000000000900000000000130000000084101000000000e10a0000000012100000000000a1000000030481203000000000001b000000000001600000000c5100000000001210500000000411000000000000007000000000a1020000000000010
  | 7, 17 => 0x8110100000424812040000000000001000000000000400000314c420300000054c4204000000000000d000000000e1020000015509203000000000e102000004240e20300000000000070000000000005000000000e102000001500e2040000000081101000000080e20400000000c51010000000000006000000000000d000000000a1040000002812200000000000000d00000000000050000000085100000004340e204000000000000d000000008410200000000021040000000041107000000004010a0000000002105
  | 7, 18 => 0x3000000000e100000000000000700000000c9100000000000610400000054c4204000000590d2040000000085101000000000e10500000000061030000000081101000000000000c0000000006101000000000a1000000000812201000001500e203000000000a1000000015402200000004250520300000424c1204000000000610a0000025441200000000180a2010000000041102000000080a200000000000000000000000c9100000000000e102000000000000600000324c120200000059092040000000012100
  | 7, 19 => 0xe10500000424022040000000002100000000000000c000000000610100000000021050000000085101000000000e10400000254062030000000100100000000000610a0000000080100000000000a103000000000e103000003148520400000000c9103000000280e200000000000000400000000000050000000000005000000000000400000000c41010000000000006000000180e203000000080620300000000000170000000000002000000000000c0000000000000000000004110100000050c5200000000000a100
  | 7, 20 => 0xd0000000000000000000000e10300000424062040000000002102000000008510000000000c510000000324c12030000015109203000000000000c0000000109104000000000a102000000000e101000000008110000000000c4101000000000e101000000000000d00000000c110700000054c420300000000c9105000000010910200000425052040000000081100000000000210a00000000c91010000000085102000000000000000000000c110200000000000070000000084102000000000000d0000000000007
  | 7, 21 => 0xa1050000000000007000000008010000000354852000000000002100000000000e1000000000002100000000000000c000000000000400000000000170000000041102000000008510100000150c920200000000000020000000000013000000008110000000000811020000000000004000000000000d000000000001700000000000170000000000008000000000e10000000000811010000000006100000000000610100000000c910000000000c9103000000004110a000003041220300000000c510000000000c9100
  | 7, 22 => 0x1051030000000002100000000000a1020000000000008000000000000c000000000210100000038122020000000006101000000008110000000000c9100000000000000c00000304812040000000006105000000000000c000000080a204000000008510000000000000070000000040101000000008410100000000c1100000000000001400000000851020000000085102000000590920400000000c110100000054062020000000000019000000000610100000000000070000000000006000000000210500000058c9204
  | 7, 23 => 0x610400000000411010000000000004000000000000d000000000001500000304812030000003812202000000000000d000000000000c000000080e2000000000000003000000000e1020000000006103000000080a200000000000610300000000c51070000000002103000000080e203000004150120300000000c510100000000c110200000000c0100000000000000300000314c1202000000000a101000000000000800000000000010000000000006000000080a201
  | 7, 24 => 0xc410a000000000000f0000000000019000000000210100000000000010000000002102000000000000b0000035441200000000000a101000000000e101000000000e103000000281220000000000811020000000006101000000000a1000000000000008000000000001700000000061010000000006104000000000610200000000c510000000000c410a0000020441200000000381220200000000411000000000006100000000008110300000000061050000035481200000000000e10100000000000170000000081103
  | 7, 25 => 0xe1020000000002100000000000001c000000280e20400000000c510000000000000050000000000001000000000e100000000000e102000000000000b00000000000050000000000000000000181220200000000c11020000000081100000000000000c00000000000050000000041107000000000000700000000c110300000000c51000000000000015000000008110000000304062030000005406203000000000000f00000000811020000000000017000000000a103000000004110200000000c51010000000109104
  | 7, 26 => 0x1500e2020000000006104000000008510100000000000000000031402200000000000000d00000000000020000000012103000000000610a0000000006105000000000a10000000314c420400000000c910000000000061010000045485203000000000e1030000000002102000001510120300000000c510000000000851000000000081102000000000e10500000424c1202000000000001800000000c010000000000000070000000080100000000000000200000000c5101000000000000000000000000050000000080100
  | 7, 27 => 0x610100000000c41020000000000016000000000000000000000851000000005909204000000000000c00000000061010000000006102000000000000600000000000010000000000006000000000001b0000045081200000001500e202000000000000c00000000000150000000000007000000000000300000000021020000000000002000004144120400000058c52000000000002103000000010910300000000061010000000000017000000000000100000000c5100000000000a102000000000000c000000000a10a
  | 7, 28 => 0x2000000000a10000000000c9102000000000610100000000c510200000059092030000000000017000000000a101000000000000800000000000150000000081107000000500a200000000000e10000000000c11010000000006103000001500e202000004240e204000000000e10100000000c410100000000c5100000000004110500000058c92000000000002103000000000e10000000000c51000000000000011000000000001b000000010c10200000058812000000042406203000000000a1000000003812204
  | 7, 29 => 0x304812020000000000000000000000e102000000590d20300000000c510000000000000040000042406202000000000000d000004140a200000000000000700000000c510200000058c9201000001510920400000000000170000000006102000000180e2020000000041100000000000000200000000811010000000000015000000000000d0000000000005000000004110a000000000610a00000001051000000000000007000000000210000000000401000000000000016000000000000000000000c51000000000000009
  | 7, 30 => 0x6103000000000000700000000061010000000000017000000000000d000000000e10300000000021000000000000006000000000210100000000c110a00000304812020000000012100000000004110100000000c4102000000180e202000000180e200000000008510100000000c5105000000010510000000214812030000000000002000000000000d0000000000007000000000000b00000000000030000001812200000000000210000000000061030000000012105000000000001b00000000c410400000000c1104
  | 7, 31 => 0x8110100000000000170000000084101000000000e1000000000000004000003048120200000000121010000000085100000000000000c000000000e1030000020480200000000004110100000000411020000000109103000000000000b000000000000200000414022000000000000003000000000001a000000000e105000000000a101000000000210100000000c110400000000000070000000000006000000181220300000000000010000000012101000000000e10a000000000000c00000058852000000000000003
  | 7, 32 => 0xc000000000000500000000c5100000000010910300000000000060000000006101000004244120200000000411010000000000015000000004110700000000c51000000000002100000000000610200000058c920300000434c1204000000000210a00000000c1104000000180e204000000000610100000001091030000000085100000000000000c000000001210300000424c520400000000411020000000006104000000000000000000000000010000000085107000000000610000000000000130000000002100
  | 7, 33 => 0x85101000000590d20400000000c9101000000010010000000000811030000025406201000000000000100000008062020000000000001000004240e204000000000e10300000314c12030000042481203000000080a20200000254022000000000000000000000010910300000000c1100000000000210100000001051000000000006102000000000610300000000000070000000006102000003548120300000058c520000000000c9105000000280e20300000000c1101000000000210000000000c51000000000006102
  | 7, 34 => 0x1d000003540620300000000411020000000000003000000008110100000000c9100000000000000c00000000c510100000000811010000000000007000000000e104000000000210100000000c110200000000c51000000000000000000002148120000000000121010000000041102000000000000d00000001051000000000081101000000000e1020000000806202000000004110000000000000070000000000009000000000e104000000000000c0000000041104000000000e1050000000006102000000000000c
  | 7, 35 => 0x2101000000000000d000000000e102000000000e102000001550920400000424062030000000006105000000000000300000000c910a000000000e10000000000000070000000806201000000004010100000000c510000000000c4102000000080620200000001001000000000006103000000000000f000000180a200000000000000200000000000000000000000013000000000000500000324c1202000000080620000000000000070000000012101000000000000100000000000050000000006102000000280e200
  | 7, 36 => 0xc0100000000000000c000000000000c0000000085101000000008510400000000021000000000000003000000000000700000000c0100000000000000700000000c910500000000c51010000000000001000000000a10400000000021000000000000007000000000210100000001091030000000000005000000000210100000000c1100000000000000000000000c510200000000000070000000002102000000000a1030000000080100000000000001600000001051000000000002100000000000610000000000c5100
  | 7, 37 => 0xc110a00000000c5100000000008010000000000000170000000084101000000000a1000000015081202000000000e10400000000c110000000000c110000000000c5101000000004010000000000000000000000012100000000000e101000000000000c000000008510000000324c12020000000000000000000004110200000000061030000000000003000000000a10100000000061030000015509204000000280e2030000000006101000000000a10200000000000000000000081101000000080a2010000000000008
  | 7, 38 => 0xc5102000003144120100000000c110000000000000130000000006104000003140a2000000000080100000000000a10100000000000170000000000005000000000e1010000000006105000000000210100000000c410100000000c110100000000000170000000002101000000000000c00000000c510000000054062020000000085102000004240e2020000000006103000000001210500000000c5100000000000000c0000000041100000000000a1010000000000004000000000a10100000000000130000000000006
  | 7, 39 => 0x80100000000000000900000000c910a0000000085100000000000001800000000061020000000109103000000000610000000000c1101000000000000100000151092040000000002100000000000a101000004240e20400000000c9105000000000610200000000061040000000000013000000080a2000000000100100000000000001700000000000010000041441203000000000000d000000000a10100000058c52000000000000004000000000e102000000000a10000000000c510700000000c51010000000002105
  | 7, 40 => 0x121010000005885202000000000001c00000001091050000000006100000000540620200000000000000000000006101000000000000c000000000000d000000000000600000314c4204000004140a200000000000000700000314c1203000000000a105000000000e1040000000109103000004240e2030000000000000000000004110500000000000130000005406202000000000e103000000000a10100000000401000000000012100000000000000d00000000c110000000000c510000000000c5100000000000000d
  | 7, 41 => 0x2100000000008010000000314c120000000000000010000000002100000000010910c0000000040102000000000000c00000054062020000042505204000000000a105000002148120200000000c410100000314c1204000000000e10000000000851010000041402200000000181220000000000841010000000006101000000000e101000000000e104000000000000300000000c5100000000000a103000000000e100000000180a20000000000811000000000000001000000004010200000000000010000000040100
  | 7, 42 => 0x314c12000000000085100000000000e1020000000041101000003040a20300000058c12000000001812204000003504120100000000c110a00000000021020000000000003000000000001b00000000c0100000000001210200000000401020000000006101000000000000500000000000070000000000001000000000000000000000c81010000000000006000000080e204000000000000c00000000061020000000000017000000000000100000000061010000001812204000000000a100000000000000d000000000a100
  | 7, 43 => 0xa10000000000c51000000000000005000000008110400000000c9105000000000a10500000000c1102000000004110d000000008410a00000000000170000000000002000000000a101000000000000c00000000121010000025402200000000010910300000000061020000000000005000000001210300000000000070000000080100000000000e1020000000006101000000500a20000000000c510000000000c9100000000004010000000000c5100000000001210500000000851000000000012101000000000000c
  | 7, 44 => 0x180000000100100000000000610500000214412020000000105100000000000000d000000000a105000000000e102000000000210000000000000170000045485204000000000610300000000000040000000109103000000000610100000000c510000000150812030000000085100000000000000d00000000000060000000000006000001510920300000000811010000000081100000002044120000000000000020000000000007000000181220300000000000010000000006104000000000001b000000004110a
  | 7, 45 => 0x1300000424c120200000000811070000000000015000000008410100000000000080000000000001000000000210200000000000150000042481203000000004110000000000061030000015509203000000000a101000000000e101000000281220100000000000170000021484201000000008110d000000000a10300000000000010000045485204000000180a200000001500e2040000000000011000000000e1030000000006102000000000a101000000000a10200000000c41020000000081104000000000e102
  | 7, 46 => 0x11000000010d103000000000e10400000001091040000000081101000000000a10000000000061030000000002100000000008110000000000c51000000000000014000000000e101000000000000c0000000000002000000008410200000450812000000005909204000000000610100000314852020000015081203000000000e10200000434c1203000000000e10a000000004110200000000c51010000000041104000000280e2020000000081101000000000000200000000c510000000000c11000000000006104
  | 7, 47 => 0x81220200000000c110400000314c420400000000021020000000000003000000590d204000000000a101000000008510c00000000021010000000081100000000281220300000000c5100000000000e104000000000e10400000000c5100000000000610200000000000050000000006105000004240220200000000000140000000002102000000000000c000000000a10100000000000000000000000003000000000a101000000000000d00000000000070000000002100000000000a10100000000061030000000012104
  | 7, 48 => 0x304812020000000000007000000000e10a0000045041204000000280e204000000000000d00000314c12040000000006104000000000000600000000411030000000000000000000000000e0000000000003000000000001900000054c42020000002812202000000000000f0000000000014000000000000500000000021050000000000002000000000000300000000c5100000000000210000000000061010000000080100000000000001500000000c510100000000c010000000000c110000000000811020000000000009
  | 7, 49 => 0x80a20200000450c520200000000c41010000000006102000000000210200000028122000000000000006000000000a102000000000e1000000000085101000000000a102000001550920300000000c5101000000081220000000000021040000000000007000000000000c00000000000130000000002102000000000000f0000000000009000000000610000000000c510a0000000041105000001500a20100000000061000000000006102000000008510a000000000000c000000000a101000000000001b00000000c9100
  | 7, 50 => 0x17000000010510000000314022000000000006102000000000001500000000c51030000000000015000000000000c0000021481204000000000e100000000080a20200000000000170000000000017000000008110200000000c510000000000c5100000000000a102000000000a1000000000000006000000000000c00000000c91050000000006100000000000000c00000000000030000000000007000000280e200000000000000d0000000109105000000000000d000000000000000000028122010000000084102
  | 7, 51 => 0xe10000000000c110000000000000050000000081101000000000a101000000180a20300000000411000000000000003000000000000000000000000050000000000005000000000000c000000080a2020000000041102000000000000f0000000000002000000080e201000000000000800000000c5100000000000001500000000c51000000000000017000000000000c000000000610400000000061010000000081102000002044120400000000061050000000041100000000008010000000314c4204000000000000c
  | 7, 52 => 0x1812203000000280e2020000000109104000000000001300000000411010000015109203000000001210000000000000080000000109102000000000e103000000180e20100000000061020000000000007000000000000d000000008110a0000042481203000000080e20200000000851000000000000015000000000e10a0000000006100000000000210200000000000060000000000003000000000001700000000000020000000081101000000008410100000314c120000000000c5100000000000000c0000000000007
  | 7, 53 => 0xe1010000021481201000000000000c000000000a105000000080a20000000000c9105000000000001100000000000050000000000008000000001210300000000c910500000000c41020000031441201000001500a201000000000000b00000324c1202000000008410100000314c4202000000000001400000059092040000000081100000000500a200000000000001500000000000070000000000009000000008010000000000411010000000041100000000000610a00000000000150000000000017000000000000c
  | 7, 54 => 0x110000000000019000000080620100000001091030000000000003000000000000f000000000e10400000000c11000000000000015000000000000c000002044120200000000000070000000006101000000180a20000000000c8101000000000e10300000000c01000000000012100000000000000c000001500e203000000000e10100000000c910c000000000e102000000000e103000000000210000000000c510000000000121050000045485203000000000001700000150c1204000000000000c000000000000d
  | 7, 55 => 0x2048020000000000851010000041402200000000000000c00000000401050000000006102000000001210100000000021000000000041100000000000000d0000000006103000000001210100000000c9105000000000a1010000041441204000000000610100000058c12030000000081104000000000e101000000000e10a000000080e201000000000e10100000000000000000000000007000000000e101000000000000f000000000e10000000000000070000000012105000000080e20300000000851020000000085102
  | 7, 56 => 0x210000000424c1203000002148120200000000000040000015081204000000000000100000424062030000000000004000003548420100000000000010000045041203000004240e204000000000000000000000000090000000002100000000000e10200000354802000000000002100000000000e102000000081220300000018122020000000006102000000008110100000000c51000000000081101000000000000c000000000000700000000061010000000006101000004248120400000204802000000000000013
  | 7, 57 => 0x454c4203000000000e10200000000000080000000000005000000000a1000000000012105000000000a10100000000c510000000450c5202000002148120200000054c420300000000c010000000000061020000000006103000000000001b00000000c9105000000000001100000000411030000030481203000000000000b0000000081102000000000a1020000000085101000000001210000000000000020000000006100000000000001400000000c9100000000000e101000000000e101000000008510000000000c1100
  | 7, 58 => 0xc510200000000411000000021481202000000000a1000000042402203000000008010000000000000100000000002102000000000000d000000500a200000000000e102000000000000d000000008110400000000000140000000000017000000000001300000000061010000000000014000000000001700000000c5100000000000610200000000c11000000002812204000000000610200000324c520200000000c5100000004340220400000001051000000045485203000001510120400000000851010000000000003
  | 7, 59 => 0x170000000806201000000280e200000000000e10300000000061010000000000006000000000210000000000c11030000000006102000000004110d00000000000080000031402200000000001210100000001001000000000109103000000000210200000314c1201000000000000500000000c110100000000000140000042505203000000000a10000000000c910c0000000000002000000000610000000000000020000000000006000000081220000000050c5200000000000210000000000000000000000085103
  | 7, 60 => 0x3812202000000000e100000000000000100000000401000000000806203000000000001400000000851050000000000001000000000a101000000000a102000004148120000000059092030000000000005000000004110a0000000000016000004140220000000000c9100000000000210000000000000020000000041102000000000610100000000c1100000000000000500000000c1102000000000e1050000000085100000000000000c00000000c5100000000000000c0000000006101000000000e1040000000000005
  | 7, 61 => 0x314c120400000000c110200000000000010000000105104000004240620200000000411000000000006101000000000610100000000121000000000000005000002144120200000000c110300000000c510000000000c010000000000c510400000000c4103000000180e20200000314022000000000002104000000000000f0000000081101000000000000d000000000001300000054062010000000006105000000000a1020000000000008000000000210300000424812040000000085100000000000a1050000000000000
  | 7, 62 => 0x150c120400000324c1203000000000000700000000c5102000000000210200000150c12010000000000000000000000a1000000000041103000000010910500000000c9102000000000610200000000121040000000080100000000000000700000000c510600000000c11010000015081204000000000210000000250412000000000002105000000590d20300000314c420200000000000050000015081204000000180a204000000000000c00000000c91000000000000007000000000000700000038122030000000000001
  | 7, 63 => 0x4240e2040000000000007000004244120200000000061000000000040102000000008110c00000000000030000000081101000003048520300000000c4103000000001210400000000000070000000000002000000000000500000000c01000000000105103000000010910300000000000070000000012100000000000000200000000c41030000000000004000000000001100000000000000000000000013000000000e102000000180a20400000000000050000000002103000000000000600000000000120000000000017
  | 7, 64 => 0x40101000000180a203000000000000600000000c110000000000c51030000000012102000000000a101000000000610500000000121000000000000009000000540620100000314c120100000000c5101000000008010000000000c4102000000080a200000000000a101000000001210000000000000110000000081103000000004010100000000c110000000000411000000000006104000000000000d00000000000050000000012101000000000000c000000000a10300000000c5100000000000000d000000000a103
  | 7, 65 => 0x109104000000010910500000000c51010000042481204000000000a1000000000041100000000004110000000415012030000000000007000000000000d000000000000500000424c12040000045041202000000000a10100000314c4203000000000210100000054c5200000000000000f000000000e10100000000411010000000000006000000000e10300000008122020000000085105000000008110c0000015480200000000000001b000000000e10000000000c510000000324c5200000000000000c0000030481203
  | 7, 66 => 0xa1000000000006104000000000e10300000000000090000000000005000000181220000000000000140000000000001000001510920300000000021000000005406201000000180e20300000000c510000000008122020000000000000000000000e102000000000000d00000000000170000000002100000000008110100000000000180000000006102000000000e1000000000000007000000000000d000000000a10100000000411000000000812202000000000000c000000008110500000314c420200000000c510a
  | 7, 67 => 0xe103000000000000d0000042406204000000000000100000150c1201000000000000700000000000030000000040100000000001210500000000c910500000000411000000000006101000000008510000000000c010000000000000070000000000002000000010510000000000c110400000000841020000042481204000000000001700000000061040000005841200000000000000500000000061030000000000005000000010510000000000000150000000085101000000000000600000000c11030000000000007
  | 7, 68 => 0x60000000000003000000000000c000000000000700000000061010000005885203000000000a101000000000210500000314c420300000000000050000000085102000001500e20400000424812030000000006101000000180a204000000000610400000000c9105000004140a200000000000000400000000000090000000084102000000000001700000000121000000000000000000000000000500000000801000000003812203000000000000d00000454c42040000005406203000000000000d00000000c9105
  | 7, 69 => 0xc9102000000000a1010000000002100000000000000000000000c510000000000811000000000006101000000000a10100000424c12040000000000008000000000a100000000000610a00000000c110a0000015081203000000000e1020000000000004000000000a10100000050c52000000000084102000000004110000000000c5100000000000000d0000000040101000000000e104000000000000c000000000e10400000000c91000000015101203000000004110400000000c910500000054c52000000000081102
  | 7, 70 => 0x21000000000000017000000281220300000000061010000000000001000000008110100000000c1101000000000000100000000c1100000000000000d00000001091040000000085100000000080e202000000000000c00000000c110000000000c91050000000041100000000001210500000324c120300000054c4204000000000e102000000000e1030000000000005000000000e10200000000000000000000000006000000000000900000050c5200000000000e104000000000a10000000000000150000000081101
  | 7, 71 => 0xc510200000000c910c00000018122040000000000006000000180a2000000000000013000003048120400000000c010000000000811010000000000004000000000e10200000000021000000042505204000000000210000000000061000000000000006000000000000c000004144120300000000c9100000004240220400000000851010000000006101000000080e2020000002812200000000000001d000000000000c0000000000003000000010510000000000c9100000000000e10400000000061010000000812204
  | 7, 72 => 0xc010000000000c5100000003140a20000000008062020000000806200000000000e10a0000000000007000000000000d000000000210000000054c420200000001091020000000000001000001550920300000000021020000000006104000004240e20300000000000050000000085101000000180e203000000000210000000000061010000000006100000000000000600000000c1101000000000000d00000000c9105000000000000000000000000130000000006102000000080e202000000000000c000000000e103
  | 7, 73 => 0xe100000000010510000000000061040000000081102000000000610200000000000080000000105100000000008410500000000000000000000085102000000000000700000314c1204000000000001700000001091020000000080100000000000000d000000000a1010000000000014000000000000c00000000000000000000000013000000000000b00000000000000000000000014000000000a101000000000000f00000314852020000000000015000000000e1030000000085102000000000e1030000000000007
  | 7, 74 => 0xc51030000000000005000000000a10100000000c0100000000000001400000000c510700000000c51060000000000017000003544120000000000851020000000000007000000000000800000000c510000000054c420400000000000050000000806204000000180a20300000000c5100000000000000600000000c1101000000000a102000000000000c000004240e2030000000081101000000000e1020000000084102000000008110500000000411010000000012101000000000000000000000811010000030481202
  | 7, 75 => 0x81101000000000a1020000000000009000004240e202000000008110300000000c0100000000000000700000000061000000000041102000000000000d000000000001700000424022040000000000005000000000a10200000000c5100000000000000100000000021030000000085100000000000a103000003141220000000000c91050000000109102000000000a10200000000c910c000000008410200000000801000000000104105000000080a20300000050c5200000000000000d000000000610a0000000085100
  | 7, 76 => 0x10510400000000401010000000006102000000000210000000254c5200000000000000c000002048020000000000121000000000006100000000000610200000000c91050000000085101000000000e10000000000061010000000000005000000000e10200000450c520200000000c0100000000000001400000314c1202000000008510500000314022000000000006101000000000000600000151092040000000002100000000000610a000000000000d00000000c91050000000041100000002148120200000324c1204
  | 7, 77 => 0x35441200000000000610200000000841010000042406203000000000000c000000588520000000000c1104000000000a101000000000001b0000000000000000000010c102000000000000c000000000000c000000000000c000000000000d0000000000002000000000000600000000801000000000006100000000000e102000000004110400000000c810100000058c520000000000121020000000000007000000000a1020000000000017000000000a102000000000210a00000254412000000041501203000000000a100
  | 7, 78 => 0xc9100000000000000800000000c9105000000000a101000000000e10200000415012040000000000005000000000000f0000000002101000000080a2030000000006104000000000a10000000000c5101000000080e20400000000000180000000006102000000000e10200000058c9200000000000000c000000000e1020000000000013000000000a10100000424c120200000000c510000000000c51000000000002101000000004110a000000000a100000000010c102000000000000c000000000a1000000000105100
  | 7, 79 => 0x84101000000000001800000000c11020000000000007000000000210000000000000090000000041100000000000a10200000424022020000000006104000000000001e0000000006101000000008110100000314c420200000424c12040000000109103000004240620200000000c110100000000000080000000080100000000004110100000000c4102000000000000d0000000000004000000000000d00000000c910c00000000000070000000000005000000000000200000038122040000000002104000000000000d
  | 7, 80 => 0x500000000c410a00000000021010000042402204000000008510200000000c510000000054c4203000000000000500000000c51000000000002100000000000000c000000548420100000000c41010000000000004000000540620400000001051000000000105100000000010910500000000c1104000000000001300000424c1203000002148420100000000021000000035406201000000000e101000004240620200000000c1103000000008110100000000c0100000003540220000000150c92040000000000006
  | 7, 81 => 0x434c12040000031480200000004244120200000000c9100000000000000d00000000c410a000000000a1050000000041107000000000000700000151012040000000085101000000000210300000000021010000000105100000000000000500000000000150000000000000000000000a1000000045406203000000000610100000425052040000000002100000000000000f0000000000007000000000e10300000000411000000015109203000002048020000000000c110400000314c420200000000061010000041402200
  | 7, 82 => 0x4010000000150c1203000000000210400000000c910100000000c910200000000000060000000105100000000000001300000001001000000000084101000000000610200000425052030000000000014000000180e2040000000006102000000000a10100000000c01000000000041102000000000000800000000c1107000001550920400000000c510100000314022000000000002104000000000000d000000000000d000000000001300000424022030000000002100
  | 7, 83 => 0x2100000000000e1030000000000000000000000a100000000000a104000000000000500000424c5202000000590920300000000000000000000000013000000000210000000000c110200000058c52000000000041101000000000000700000000851020000000002102000000280e2030000000000007000000000e103000000000e105000000010910300000000000090000000085105000000000000d00000324812010000000000006000000180e2040000031412200000000000a10200000000000170000000109104
  | 7, 84 => 0xa10200000050c520000000000c5101000000000a1040000000041100000000000000600000314c120200000000411020000000081107000000180e203000000000610a000000000000700000050852000000000085100000000000000d000000008010000000000c110200000000c5105000000000e10200000000c9105000000000a100000000000610100000000c110200000324c52040000000109105000000000210500000050c5200000000000a103000000000e10400000000c910000000000000010000000006101
  | 7, 85 => 0x1000000000a1000000001812203000000000a101000003548520000000000021000000000000016000000590920300000000801000000000000012000000000610100000000851030000000041100000000000000c00000000000150000000081101000000000e104000000000610a000000004110200000000000140000000006102000000000210000000000061010000000000018000000000000700000151092040000000006103000000000001c00000000c410100000000021020000005406203000000010910c
  | 7, 86 => 0x12100000000008110100000000000060000041501204000004248120300000000841010000000080100000000000e1030000000006103000000000000d00000000c510000000000c51030000000085101000000004110000000000c110000000000c1100000000004110200000028122000000000000004000000000e105000000000000c0000015109203000000000001b00000000c51010000021481203000000000610000000000061010000000000013000000000e1020000000006105000000000a10a0000000012100
  | 7, 87 => 0x3510920300000314c12030000000002100000000081220000000000c11040000000000005000000180e204000003248120100000000000130000000812201000003140a200000000000e102000000000e10000000000c9100000000000e100000000000610400000000c510100000000000090000000006105000000000610a000000000000c00000000061000000000000000000000000610300000000021030000000000007000000000e101000000000210100000150812040000000000014000000000000c0000020441202
  | 7, 88 => 0xc0000000000007000000008510100000000c510200000018122010000000041104000000000610500000000c11000000000105100000000004110500000000c5104000002148120000000314c420400000434c12030000000000009000000000210a00000000000080000000006102000000280e203000000000e100000000000e105000000000001500000000000020000000000005000000000001b000000000000d0000000006102000000000e10400000000c5100000000010010000000000000060000000081101
  | 7, 89 => 0xc41010000000006103000000000a101000000500a2000000041402200000000000210400000000121030000003812203000000004010000000000c51050000000000000000000000000600000000c5101000000000000600000000c110a000000010d10400000058c5202000000280e201000000008110000000000c41010000000002105000000000e101000000000a10000000000c11020000000002101000000000a1000000000002104000000001210300000028122040000005484201000000000000a0000000006101
  | 7, 90 => 0x6000000001210100000000000000000000006103000000008510000000000000090000045485204000000000e1000000000002100000000000000200000000c1100000000000000c00000000c510100000000841020000000000017000000000e101000000000a1020000000000017000000000a10000000054c520000000000c110000000000c5101000000000000700000050c5200000004240620400000000411000000031485204000000000000f0000000006105000003148520200000000000170000015109203
  | 7, 91 => 0x80a200000000001210100000001091040000000000007000000080a201000000000000d0000000000002000000000000300000008122010000000000009000000000000100000424c520200000000121010000000000016000000000e103000000001210000000314c1200000000000000400000001051000000015509203000000000000d0000000002100000000000001600000000c1101000000000a100000000000210000000001091030000000000003000000000a101000000000210a000000080a20400000450c9200
  | 7, 92 => 0x8510c0000003812202000000000e102000000180a201000000000001b000000000610100000000000000000000000019000000000610300000000c4102000000180a204000003140a2000000005909204000000000e1030000000000001000000000001f00000000c9100000000010d103000000000a10a000000000000500000000000010000000000001000000000210000000000c4104000000000000600000000c11000000000006105000000008010000000000c1100000000000a100000000000000500000058c5200
  | 7, 93 => 0xb0000000000015000000000e1020000000081105000000000e103000000010910400000001051000000000085103000000000610100000314c12010000035402200000000000000000000000000080000000000013000000000a1020000000000000000000000000c000000590d204000004240e203000000000001b000000000a1010000000081105000004240e204000000008110a0000000084102000000000000800000000c11000000000006103000000180e20300000050c520000000000841010000000000004
  | 7, 94 => 0x17000000000a102000000000001700000000000080000000000013000000008110100000000000050000000000007000000000000f000000000a10100000454c920400000000c910000000000c110100000000c9100000000000e10200000434c1203000000000610100000000061020000000002100000000000001300000000c5107000000080a202000000000000c0000000041101000000000a102000001510920300000000c5101000000000000400000000000000000035441204000000000a1020000000000000
  | 7, 95 => 0x1700000314c4204000000000000d0000000000007000000010910500000424c520400000000061000000000081102000000000000c0000000000003000000000e10100000001091050000000000000000000000a10100000150c12020000000006102000000080a20100000000000050000000000009000000000a10000000000c110a0000020441204000000000e102000000001210500000000851020000000081100000000000a10400000028122000000000000008000000000a100000000000e10200000054c5200
  | 7, 96 => 0x8510100000000c9101000000000210000000000000060000000000017000000000000200000254c4204000000000000300000000411000000000006100000000080e203000000000000c00000001091040000000000008000000000000100000000061020000000000007000000010910500000000c51010000000006101000001500e2020000000002104000004140a200000000000610300000324812010000000002100000000000e10100000434c12040000000000017000000001210400000001091030000000002103
  | 7, 97 => 0x16000000008110100000000000000000000000007000000000000c0000000084101000000000000d000001510920400000001091030000000006101000002148120400000000061030000000000013000004240e20200000058c920100000054c42040000000006102000000000a101000000000000d000000004110200000150c1202000000000e102000000010510000000000000110000000081105000000000000c000000000210a00000000851010000015081202000000008010000000424c12040000000040101
  | 7, 98 => 0x11000000008510000000000c9105000004250520400000324c520000000000000130000000000006000000000e10200000000c5101000000000000100000000811000000000000014000000280e20400000000c410a00000424022040000000006102000000000e1000000035441200000000000000d00000050c52000000000006103000000000001400000000000020000000081102000000000e101000000000210000000000c5100000000000000000000000c4101000000000e10a000000000e1020000041501204
  | 7, 99 => 0x80e200000001508120300000000000150000000000005000000001210100000454c920400000000061010000000000014000000001210000000000000040000045485203000000008510500000434c120300000000c1104000000000210200000000c910c0000000000000000000000000c000000000e104000000000e100000003048120200000000c1100000000000e10500000000c11010000000000013000000000000c00000000000030000000006101000000000610000000000000100000000085101000000500a200
  | 7, 100 => 0x45081200000000000000c00000000c510600000000021030000000041107000000004110500000000061020000000000007000000000e101000000000610100000000c510000000000c5104000000000001c000000008110200000000c510500000058c5200000000000a10300000000000170000021484201000000000e1000000021481202000000000000200000314c1202000000000000700000434c120400000000c11030000000006101000000180e20100000000061040000000000005000000000610200000000c0100
  | 7, 101 => 0xe10300000000021010000005909203000000000210100000000c410200000058c920000000000c510200000000c910000000001091030000000000005000000000a10000000000000070000000000001000000000001900000000c5107000000000a101000000000a10100000000c1100000000000610a000000000e102000000000e1000000000000000000000010510000000000000010000000002100000004140a200000000000e1020000000002104000000000001a00000000000080000021481201000000280e201
  | 7, 102 => 0x414c12030000000105106000000000a1020000000000000000000000a1040000000105100000000000e1010000000006103000000000a10500000000061030000000806202000000000e101000004240e204000000000a103000000008110100000000000140000000002100000000000000d000000000001500000000c5101000000001210100000058c9201000000180a20200000000c01000000000006101000000000e103000000000a103000000000000c0000000081100000000000a10000000058c920100000314c1202
  | 7, 103 => 0xa10100000324c12020000000000002000000000000300000000021050000000000007000004248120300000000851000000035441200000000008510400000000c41020000000000015000000000000500000000061020000000000006000000000000c000000010910c0000000002100000000008110100000000c11070000000000002000000000000a00000000061050000015509204000000000a101000000000000500000018122000000000002100000000280e204000000004110a000000590d2030000020441202
  | 7, 104 => 0x2148420100000000c4101000004348120400000000c11000000000109105000000000000400000000061010000000006101000000000610200000324c120200000204802000000000000001000003148120000000000c510a0000041402200000000000610100000000061010000000081101000000001210300000000c01000000000000003000000000a1010000000041103000000000a102000000000210000000000000060000000000017000000000a1000000000000002000000000e102000000000000d000000000e10a
  | 7, 105 => 0x1500e203000000000001700000314c42030000000084101000000000610000000000c9101000000000000000000000000030000000081102000000000a105000000000210000000424812040000031441201000000000a1030000000000001000000000a10100000000021000000000002101000000000a10000000000c11020000000000009000000000000a0000000000000000000540620400000000000030000000000001000000180a201000000000000d000000000000d000000008110000000000021010000000000002
  | 7, 106 => 0x121010000000006101000000000001100000000c410a000000000e10000000054c42040000015109204000000000000500000000c5107000003141220000000000c51000000000000003000000004110100000000c910500000000c110000000000851000000003812204000000000000700000000c11000000000002100000000000000700000000000050000000105100000003140a20000000000000020000000006104000000000000800000000061050000000000000000000000610200000058c52000000000002101
  | 7, 107 => 0x61010000000081101000000180a200000000000000500000000000170000000006103000000000610200000000c11040000000000003000000000001600000000c110100000000061050000000084101000000000000700000058c920000000050c5200000000000000d00000000c9101000000000e10400000324c12040000000041105000000000610500000000000000000000000006000000000000b0000000000016000000010910500000000121020000000105100000000000a1010000000002102000000080e202
  | 7, 108 => 0x17000000080e200000000000e104000000000a1030000000000003000000000e100000000008110200000054062020000000006103000000008110000000054c4202000000000001300000000000030000000002100000000008110500000424c5202000000081220300000000c4104000000008110100000000811000000000000001000000000e1000000000012102000000004010a000000000000500000000000000000000000004000000000000600000000c5105000000008110100000001001000000035402200
  | 7, 109 => 0xc5101000000008010000000324c52020000031402200000000000000d000000000a10a0000000040102000000008110000000000000010000000002102000000000000c000000000a10000000150c1201000000080e20400000000c51000000000002101000000000a103000000280e20300000000c0100000000000a100000000004010000000000c1100000000000001b000000000210400000000061010000030481203000004548120400000000000150000000006101000000008110300000001051000000000000015
  | 7, 110 => 0x4504120200000424c1203000000000000c000000000000700000000000050000000002102000000000e1000000000080100000000000a1020000000000013000000008510200000000c5101000000180e20400000000c510000000000c510200000204802000000000084101000001540220000000000021020000000002103000000008110000000254c52000000000002102000000000000c000000000610000000000851010000000000006000004148020000000000000140000000000001000000000000c0000000002101
  | 7, 111 => 0x7000000590d2040000000040102000000000000c000000000001800000000021020000000041101000000000a10000000054c4203000000000e102000000000000d0000000000015000000000000d000000000a10100000000c5100000000010010000000000c5102000000000000c0000000000013000000000000800000414412030000000002100000000000a103000003140a2000000000006102000000000000c000000000e10a00000000021000000000006103000000008110c00000314022000000000000013
  | 7, 112 => 0xa101000000000000c00000000000050000000041100000000000000b000000000a103000000008510a0000042505203000000008110100000000c910c00000000021000000000081102000000000000c000000000e102000004240e203000004240220300000000811040000000041102000000000210500000454852040000000806203000000000a1000000000000014000000000a10200000000c11030000000109104000000000001000000000c0100000000000000b0000000109103000000590d2030000005841200
  | 7, 113 => 0xb00000150c920200000000021000000000000006000000001210000000324c1203000000000e100000000008110100000001051030000000081100000000000000700000150812020000000000010000000000610100000058c9200000000000a10100000000061000000000002103000000000000500000000811020000000000001000000000000900000000021030000000000017000000000000d000000000000c000000000000300000000811000000000002100000000000a102000000000a10100000000c4101
  | 7, 114 => 0xa1020000000006101000000000000f000000588120000000000c51000000042481204000004240e202000000000210500000000021000000000006102000000000a10100000150c120200000059092040000035481200000000000000d0000000012101000000000e1040000000000007000000008510200000000c5100000000000000c000000008110200000150812020000000000009000004240e202000000000a1030000000006101000000000000c00000000c91050000000000015000000000000d000000000000c
  | 7, 115 => 0xd00000000c9105000000000000d00000000c11000000000000000000000000a101000004140a200000000590d2040000000000007000000080e200000000000000e00000000c510400000000000070000000000016000000000000500000000c110000000000c510a000000000a100000000000e10200000000000030000000000002000000004010000000000c11020000000002100000001508120200000000c51000000000000017000000588520100000058c1200000003148020000000000000000000000000005
  | 7, 116 => 0xe102000000000000700000000c9102000000000000d0000000006101000000000a1040000000000015000000010910300000000c5105000003140a200000000000e1000000030481204000000000a10000000000c5100000000180e2000000042406202000004150120300000000c51000000000000010000000000000c00000000c5100000000001210100000058c5203000000010c102000000000000c000000000a100000000008510000000000811020000000002100000000181220400000000811010000000006101
  | 7, 117 => 0x610100000000061050000000000007000000000000f000000000000900000000000040000000041100000000000610a000000000210000000000000070000000000001000000000000d0000000000001000001500e202000000000210100000000c41020000000012105000000000000b000000000e1000000000085101000000008110500000000c9101000000004110d00000000c9105000000008110d0000020441200000001500e2040000001812202000000000e1010000000006102000004240620200000000c9105
  | 7, 118 => 0x4000000000000c00000314c4204000000004110000000000c51010000000085101000000004110200000000021000000000081105000000000000000000000c91010000000041101000000000610400000424c120300000000c410200000000c51000000000006102000000000a100000000000000000000000c510000000054062030000000000007000000000000200000000c1100000000000001700000050c52000000000006101000000000000c0000000081100000000000210000000324c52020000000080100
  | 7, 119 => 0xe10a0000000000007000000000e100000000000000f000000000a100000003048120400000000061000000000002100000000000e103000000000a10500000000c51000000000000001000000180a20200000050c52000000000081102000000004110000000000c8101000001510120300000314412010000000812204000000000210000000000c410200000314c120200000250c5200000000000a10100000000000120000000000016000000008110500000000851010000000000006000000180a202
  | 7, 120 => 0x21000000000000017000000000000d000000000a10200000324c12040000000000002000000004010200000000c5103000000004110100000000061000000000006101000004248120300000000c1101000000000a101000003140220000000000000010000000000005000000000000600000008062000000003812203000000180a2020000000000015000000001210500000000c51000000035109203000000004110a000000000610a00000000000070000000000003000000000a1010000045081200000000180e201
  | 7, 121 => 0x210000000000000060000000000004000001510920400000000c4101000000000e10a00000000000070000000006100000000000610100000000c5107000000000000c00000000c1100000000000e103000000008010000000000121000000000085101000000000a101000000000210200000000c010000000000000140000000000013000000000000c000000000e100000001500e20400000000121000000000109103000000180e202000000000000c000000000e10300000000061020000000040100000004140a200
  | 7, 122 => 0xd000000000000c00000000811000000000000002000000000000f00000000121000000000012105000000000e100000000000a10400000000000010000000000001000000000a102000000000e102000000000001b0000002812200000000000000f000000000001800000000000000000021481201000000000e104000000080620400000000000060000000081102000000000001300000000c510300000450c5202000000000001400000000841010000000000008000000000e10400000414412030000000002102
  | 7, 123 => 0x600000204802000000000000002000000000000d0000000080100000000000001700000000021030000031481200000000000610400000001091040000002812201000000000000000000054c520000000000c110100000000c510600000000c1103000000000a100000000000a10500000000c110a000000000210000000000000020000000105107000000008410100000304062030000000081107000000000000d000000000000c00000000c51000000000000007000000000000e00000008062040000000000014
  | 7, 124 => 0xa100000000008110100000000c51000000000806203000000180e2010000042481204000000001210100000314c42040000030481204000000080e200000000000000f000000010d10300000000c1103000000180e20300000000061000000000002105000000000000100000000c91010000000000005000000588520000000000c110d000000008510000000000000050000000000005000000000000c00000000000140000000000002000000000001500000000c9103000000000210300000000c51000000000041102
  | 7, 125 => 0x801000000000000000000000000000d000000008110c00000414412040000001812203000000000000c0000000000005000000000a1020000000000005000000010910300000054c4202000000008510100000000061040000042481203000000000a100000000000000300000000c5100000000004110700000000c510000000000c4101000000000e1000000000000002000000000001400000054c42020000000000019000004240e204000000000a103000000000610100000054c52000000000000015000000000e103
  | 7, 126 => 0xf0000000081101000000000e1050000000012102000000000000c000002148120100000000801000000000080100000000000000300000054c420200000000021000000000002102000000000000d000000000000d000000008110000000000c41010000000041103000000000000c000000000a10000000000c11020000000012104000000000000c000000500a2000000000000017000000000000d00000000c51000000000012103000000000a100000000000000500000000c9101000000000210200000000c4102
  | 7, 127 => 0x610200000314c1203000001500e203000000001210200000000000000000000806204000000000001800000000c110a0000000002102000000000000c0000000812200000000000a102000000001210300000000c5101000001500a20100000000061020000043406204000000000000d00000000c9101000000000a1000000000000011000000010510000000415012040000000006102000000008110500000000c01000000000000001000000000210000000000851050000000000017000000000000f000000000000c
  | 7, 128 => 0x6101000000000000c000000000000d000000000e10000000000c51000000035441202000000010910c0000000000004000000080a2030000000000000000000000e103000000000e10200000000c510000000000000040000000000001000000000610200000050c5200000000000001800000000c5100000000000a10100000000851000000000000006000000000000c00000314c1200000000001210000000000061020000000109105000000000e1030000042406203000000280e2040000000040102000000000000c
  | 7, 129 => 0xa101000000000e10200000008122030000000105100000000000000c0000000000018000000010910400000000c5100000000000e101000000000e1010000000000017000000080e20100000000021000000000000017000000000000c000000004110200000214812030000000012102000000000000000000000c110200000000811050000000806200000000000a101000002048020000000324c120400000050c520000000050c92000000000000013000000540620400000000c91000000000109103000000000e10a
  | 7, 130 => 0xc010000000000121010000015101203000000000a1000000000002100000000000000c00000000000020000015109204000003048120300000000c110000000000c5101000000000000700000000c1101000000008110d00000000c510a00000000000000000000081101000000000000c00000000c9105000000000000d000000000000800000000c51000000000006104000000000000c000000000000d000000000000d00000000811010000000006103000001510120400000001051000000000006101000000080e200
  | 7, 131 => 0xe105000000004110000000000121020000000000014000000180e2000000000081100000000000000d000000000000100000000000060000000000013000000000610100000000c910000000000000050000000080100000000000000b0000000006103000000000000c00000000c11030000000081101000000000000d00000000000010000000000002000000000e1020000000000003000003140a20000000000401000000000041107000000000610200000000061000000000000000000000000a10200000150c9202
  | 7, 132 => 0x8510200000000c5101000000000001500000000000000000000109103000000000210300000000411020000000000014000000000000c00000000801000000000002100000000008110000000424c12030000000000004000000000000500000150c1202000000000210000000000061030000000109102000000000a100000000000000600000028122040000000000004000000000e102000000000a10100000000c5100000000000a101000000000000c000000008510000000000c5101000000000e1030000000000005
  | 7, 133 => 0x411010000035441200000000000000100000000000060000041481200000000008510000000000c510000000008122020000000000002000000000210200000000c51000000000006101000000540620400000000c51000000000806201000000000610000000000c01000000000041100000000001210000000000c11010000001812202000000000000700000000000060000000081100000000000e1000000002812202000000000a10100000000c51000000000012101000000000e103000000004110d0000000000000
  | 7, 134 => 0x8110100000000401000000000012100000000000a1010000000040102000000000000500000425052030000000081101000000008110000000000000020000005509203000000000000c00000018122020000000012105000000000e10400000314c12030000000000013000000000000c0000042402203000000004110a0000000000001000000000001500000018122020000041441203000000000610000000000c4101000000000e1020000000085101000000000a101000000000e10300000008062030000000000007
  | 7, 135 => 0x8410200000000021010000000000014000000000a101000000000210100000000c11000000000012100000000000000800000000c510200000000021020000000040101000000000000c00000000c910500000000c4101000000181220100000000c51040000000081101000000000001700000000c51000000000000017000000000610000000008122000000000006102000000000000c0000000080100000000000a102000000000e100000000000a104000000000000c00000058c520000000054c52000000000000014
  | 7, 136 => 0x61030000000002101000000000e102000000008010000000000000060000000012100000000180a2040000000000003000000008110100000000811050000000006105000001510920300000000c91010000021481203000000000000600000028122010000000000002000000004010000000058c52000000000000007000000000a1010000000012101000000000000f000000000e10400000001051000000000000009000000000000c0000000000013000000000000c0000000012101000000280e2000000000109105
  | 7, 137 => 0xa103000000000a10200000314c120100000000121010000000084102000000000610000000000c1100000003540220000000000c1101000000000000c000000000000200000450c920100000000c510000000058c9200000000000000d000000000000600000000c9105000000000000c000000000001b00000000c51000000000041100000000000e10a00000424c120200000000c510100000000811010000000000006000000004010200000000c11000000000084101000000008110300000000021010000000000000
  | 7, 138 => 0x6102000000000001700000000c5100000004250120300000000000070000042402202000000000000d00000000021010000000000001000000000210000000254062020000001812204000000080e20200000000000150000000081101000000000210000000000121050000021441204000000000000d000000000000f0000000006101000000000a10000000050c52000000041501203000000180e20200000000c5100000000280e2020000042406204000000001210100000000c9105000000000a1010000000085105
  | 7, 139 => 0x10910300000000c910200000000c510000000000000050000000006102000000000000c0000000000005000000001210300000000c0100000000000001300000000c5100000000000a10000000000811000000000085101000000000001500000000c11040000000002102000000008110200000000000150000002812203000000000610100000434c120300000000411020000031481200000000000000f000004240620400000000c5100000000000610a00000000000170000000006100000000180e2020000000000004
  | 7, 140 => 0xe10200000314c120400000424062030000000085101000000000a10200000000000010000000012104000004140a200000000000a10100000000061020000000006102000000000610400000000c51030000000080100000000000a10000000424812030000041402200000000000000c000000180a20100000000401000000005406203000000000000600000000000020000000040100000000080a20000000000801000000000109103000000180e20200000000c51010000005406201000000080a204000000000e100
  | 7, 141 => 0x500000000000050000000000000000004504120200000000000050000000000008000000000000200000000401000000000000002000000000610a0000000085102000000000000700000000411020000000000004000000000a100000001508120300000000c51010000000002105000000180e200000000000e10500000151012030000031412200000000004110100000000c110200000000411070000000000001000000000210000000150c120100000000021040000000041101000000000a101000000000a101
  | 7, 142 => 0x80e2030000000000015000002144120200000000c1101000000000610200000000c01000000000000015000000000000c000000000e101000000000001b000000000a10100000028122030000000085100000000000210200000000c5100000000000e10200000000c510000000038122040000031412200000000000a1020000000000004000000000000300000155092030000000084101000000000e101000000000e1040000000041100000000000e101000000000e1020000000000015000000000001400000000c5104
  | 7, 143 => 0x354412000000000085104000000000a1000000045481203000000000a10200000000c0100000000008110000000424062040000000105104000000000610300000000811010000000000000000000000e101000000000e10100000000021030000000006100000000000000d0000000000003000000000e10a00000000021040000000085102000000180a203000000000000c00000000c0100000000000000700000000811010000000041100000000004110000000000121040000000000005000000000000c0000000080100
  | 7, 144 => 0x140000000000012000000000000b0000035481204000000000a1010000000006104000000000001800000000c510000000000000070000000006102000000000e103000000080a204000000000210400000000061050000000000004000004250520400000000811010000001812200000004144120400000000811030000000812200000004340a2040000000000000000004248120300000000c9101000000000a1010000000000008000000000000d0000000012100000000000000c00000000000130000000081107
  | 7, 145 => 0x610200000000c110000000000061000000000105100000001500e204000003140a200000000000001b0000000012103000001510920300000000000040000000000007000000000210a000000004010000000204412020000000000007000004244120400000001091050000000040101000000080620000000000061010000000006105000000000a1000000000000014000000000e101000000000e1020000000000002000000000000600000000061020000000006103000000000001700000000021000000000000001
  | 7, 146 => 0x434c12040000000006101000000008410100000000000050000000000014000000180a20300000000c910100000000c51000000000109105000000000610500000000801000000000000004000000180e204000000000e100000000000000000000354412020000000000007000000008510100000000c910200000058c5200000000001210000000000000090000000006101000000000000900000000411070000000081100000000001210400000000000010000000000017000000000610200000000000080000000002101
  | 7, 147 => 0x10510000000000000010000000006102000000000000d000003140a20000000000c91020000000002101000000180e200000000000a10000000000000170000000081101
  | 8, 0 => 0xa10300000000c4104000000010510400000001091040000000000004000000000610400000000c5100000000000000200000000c11020000000000000000000000000500000000000020000000000009000000000000000000000c91020000000012100000000000000100000000000020000000041104000000000610300000000811000000000000005000000000e10400000000000030000000000005000000000000300000000000000000000006104000000010d103000000010110300000000c91010000000006104
  | 8, 1 => 0xc410400000000000030000000006101000000000000200000000411000000000002100000000000610200000000c51010000000002100000000000210100000000c510200000000061020000000000008000000000000c00000000000000000000006102000000000a1000000000081101000000000e1030000000000000000000000000d000000000a1010000000012103000000000000d000000000e10100000000811030000000085100000000004110400000000c91030000000000005000000000a1000000000081104
  | 8, 2 => 0x10510000000000c510000000000c5101000000000000700000000c11000000000000001000000000210100000000000010000000000000000000000000200000000c1103000000001210000000000000000000000000001000000004110300000000000020000000101104000000000000200000000411010000000000007000000008110100000000000000000000000002000000000000300000000811000000000109103000000000000000000000061030000000012102000000000000200000000061010000000041102
  | 8, 3 => 0xa1010000000000000000000000e103000000004110000000000c11000000000000002000000000000c000000000210000000000c510300000000000050000000000005000000000a100000000010d10400000000000040000000000000000000008510200000000811020000000000001000000000a10400000000c41030000000000002000000008410100000001091030000000000001000000010910200000000000010000000000011000000000e1020000000105103000000010910400000000021030000000080100
  | 8, 4 => 0x4000000000e10400000000c5103000000000e1030000000000001000000000000c000000001210400000000000010000000000000000000000000c00000000000010000000000000000000000000a0000000000005000000008510000000000c91020000000000007000000000000c000000000a1040000000000004000000000000d000000010910400000000c91020000000101104000000000000c0000000000003000000000000c000000000000400000000c91020000000085103000000008110300000000c1103
  | 8, 5 => 0x400000000000080000000109102000000010d10300000000000070000000000007000000000000200000001091030000000041104000000000610100000000000000000000000002000000000000100000000c510400000000c5100000000000000a00000000000020000000006104000000008410100000000c1101000000000000500000001051040000000002104000000000a1030000000000004000000000000200000000851030000000081104000000010510300000000c110400000000061000000000006104
  | 8, 6 => 0x1000000000000500000000000000000000000009000000000e1020000000000012000000000e1040000000006103000000000000000000000811020000000000002000000000000b00000000c510000000000000000000000006101000000000210000000000000060000000081102000000000000000000000c9100000000000000000000000c510400000000c410400000000000010000000105100000000000000b000000010910400000000811020000000000000000000000000000000000000070000000109102
  | 8, 7 => 0x1210100000000000020000000000000000000000000500000000411020000000000007000000000000c0000000012100000000000e10400000000c510300000000000040000000000005000000000000a0000000085101000000000000300000000021000000000085104000000000610200000000000030000000080100000000000e1030000000000001000000008110000000000121030000000000001000000000000a00000000000100000000000000000000000000300000000c91040000000085104000000000000d
  | 8, 8 => 0xc5104000000000000200000000411000000000000003000000000e10300000000061020000000000001000000000a1010000000000001000000000000e00000000851000000000000003000000000a1040000000000002000000000000000000000000050000000000002000000000a10000000000c41020000000000002000000000000100000000000000000000041103000000000000000000000000000000000000000000000010910400000000000050000000000003000000000610300000000851040000000000001
  | 8, 9 => 0x7000000000e1020000000000002000000000e1020000000000002000000000000300000000851000000000000003000000000000000000001011030000000000011000000000000000000000c4103000000000000200000000000010000000000003000000000000200000000c11000000000000006000000008510300000000c41020000000000001000000000610400000000000010000000000002000000010510400000000c41030000000109103000000000000000000000c9103000000000000100000000c9100
  | 8, 10 => 0xc00000001051000000000000001000000000000000000000061010000000041102000000000210000000000c510400000000061020000000000000000000000000000000000000050000000006102000000000000200000000000080000000000007000000000210200000000000000000000006102000000000a10200000000000010000000000001000000000000a00000000c110200000000000020000000000000000000000a100000000000e10200000000000010000000000004000000000e1000000000000001
  | 8, 11 => 0x10d10400000000c51000000000000002000000000000300000000c410200000001011040000000000002000000000000c00000000c4102000000000000c000000000000200000000811030000000000005000000000e104000000000000100000000c5102000000000000100000000c910400000000000040000000000001000000000000200000000000000000000000000000000004110200000000c11000000000000000000000000000c000000000a1010000000000001000000000000100000000000020000000041102
  | 8, 12 => 0x21000000000109103000000000e100000000000000200000000c510200000000000070000000000000000000000000200000000000020000000000001000000000000100000000c91010000000000002000000000210000000000000000000000105103000000000000c000000000210300000000411000000000085104000000000000f000000010d10400000000000000000000000000000000000000d000000000000200000000c510000000000c1103000000000e10400000000c5100000000008010000000000c4102
  | 8, 13 => 0xc510000000000000050000000006100000000000a102000000000e1010000000000005000000000610400000000000000000000081104000000000a1020000000101103000000010d103000000000a10200000000c1101000000000000d00000000000000000000000004000000000000200000000c1104000000000000100000000c510300000000c9101000000000000000000000c91000000000000000000000001210200000000c410400000000000020000000000001000000000e10400000001091020000000012104
  | 8, 14 => 0xe103000000008510300000000c1104000000004110100000000121030000000002100000000000000c0000000000004000000000a10100000000c41040000000000000000000000a1000000000109104000000000e101000000000e100000000000e1030000000006101000000010510400000000061020000000085102000000000210400000000c910000000000000080000000081102000000000000000000000c1104000000000e102000000000000200000000000000000000000001000000000a101
  | 8, 15 => 0xf000000000a10000000000411010000000000002000000000000400000000000000000000000003000000000e10000000000061030000000000000000000008410100000000000010000000000005000000000610100000000021000000000000009000000000000200000000000020000000085100000000010910300000000000020000000002104000000000000d00000000c91010000000012100000000000000c000000010d1040000000000002000000000000700000000000060000000000000
  | 8, 16 => 0x109103000000001210200000001051030000000012102000000008410100000000c51010000000002100000000000000d0000000002103000000008010000000000000010000000000001000000000210100000000c51000000000012102000000008110000000000c51020000000006103000000000000000000000c110000000000c1103000000008510100000000c51020000000081101000000008110100000000c5102000000010d1040000000000003000000004110300000000000020000000000005000000010d103
  | 8, 17 => 0x200000001051000000000085102000000000a100000000000e1020000000041101000000000000d0000000080100000000000e10400000000c51000000000109104000000000e102000000000000200000000000000000000000007000000001210400000000c9104000000000e1020000000085100000000000000700000000000030000000101104000000000e102000000000a104000000000000500000000c9102000000000000000000000c910200000000c4103000000001210000000001011030000000000001
  | 8, 18 => 0x10000000000004000000000000c0000000000001000000000a1030000000000005000000000e10400000000411040000000000001000000000000200000000000020000000006103000000000a100000000000610000000000c910300000000000050000000000004000000004110400000000c1100000000000610400000001091040000000000003000000000a10300000000061040000000006104000000004110000000000000000000000085102000000000000a000000000610200000000851020000000000006
  | 8, 19 => 0x5000000010510400000000021040000000000000000000000000000000000000000000000000006000000000000d000000000000e00000001011030000000000004000000000610000000000c110400000001051000000000000004000000010910300000000c510100000000000030000000000001000000000000c00000000c5104000000008110200000000000010000000109104000000000610400000000c510000000000c410400000000000030000000000002000000010910400000001091020000000000007
  | 8, 20 => 0x1000000008110000000000000040000000085104000000008510200000000000050000000000001000000000000400000000000000000000000002000000000000a00000000c9104000000000e104000000000000d000000001210100000000061000000000000005000000000000300000000000010000000000002000000000610300000000000070000000041103000000000610100000000000050000000000000000000008510100000000c910000000000021000000000000002000000000000c0000000000002
  | 8, 21 => 0xc000000000a1010000000000002000000000a100000000000210000000000c110300000000811000000000000005000000000a10200000000c91000000000000002000000000000700000000000010000000002102000000000000100000000c1102000000000a100000000000000200000000c9104000000000e100000000000a10100000000121010000000012100000000000000500000000c5103000000000000a000000000a104000000000000300000000811030000000000001000000000000c0000000085101
  | 8, 22 => 0x4000000000e1000000000000003000000000a10000000000801000000000000000000000008110400000000c510000000000000050000000000000000000000e102000000000000d00000000c51000000000085103000000010910400000000c9103000000000000b0000000000001000000000000100000000000010000000041100000000000000000000001051030000000000002000000000000a0000000000000000000000e10300000000021030000000000004000000008510000000000000030000000000002
  | 8, 23 => 0x300000000c410200000000000020000000000001000000000000000000000000030000000000002000000000e10200000000000000000000000007000000000000100000000000030000000000001000000008110400000000021000000000000001000000004110200000000000000000000000005000000000e10300000000000000000000006104000000000000500000000c510400000000c11030000000041100000000000610200000000000010000000000001000000000a1000000000000005000000010d103
  | 8, 24 => 0x2000000000000200000000811030000000085104000000000000100000000021020000000000002000000000000500000000000020000000000005000000000000000000000c11020000000080100000000000210200000000c5100000000000000200000000000030000000000002000000000000000000000000000000000000001000000000000000000000c11020000000000002000000000e10400000000000010000000000004000000000e10300000000c1102000000010510000000000121030000000081100
  | 8, 25 => 0x20000000000001000000000000c0000000000000000000000000700000000c41030000000000001000000000610300000000c1101000000010910300000000000020000000000000000000000a10000000000c91040000000000005000000000000c0000000006102000000000000700000000411030000000000003000000000000300000000000000000000000000000000010910300000000c1100000000000000500000000000020000000006103000000010d104000000000210200000000000030000000006100
  | 8, 26 => 0xc110100000000000020000000000000000000000000500000000c91000000000000000000000000000300000000c9103000000000e10400000000000050000000000002000000001210400000000000010000000000002
  | 9, 0 => 0x30000000000002000000000000400000000000030000000000001000000000000000000000000040000000000004000000000000300000000000000000000000002000000000000000000000000040000000000000000000000000300000000000010000000000000000000000000100000000000040000000000000000000000000200000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_726 roots_726 8 s ws hint
  | 1 => checkCutEntry dom_710 roots_710 8 s ws hint
  | 2 => checkCutEntry dom_566 roots_566 8 s ws hint
  | 3 => checkCutEntry dom_242 roots_242 8 s ws hint
  | 4 => checkCutEntry dom_485 roots_485 8 s ws hint
  | 5 => checkCutEntry dom_674 roots_674 7 s ws hint
  | 6 => checkCutEntry dom_722 roots_722 6 s ws hint
  | 7 => checkCutEntry dom_725 roots_725 6 s ws hint
  | 8 => checkCutEntry dom_705 roots_705 4 s ws hint
  | 9 => checkCutEntry dom_521 roots_521 4 s ws hint
  | 10 => checkCutEntry dom_323 roots_323 7 s ws hint
  | 11 => checkCutEntry dom_708 roots_708 5 s ws hint
  | 12 => checkCutEntry dom_701 roots_701 6 s ws hint
  | 13 => checkCutEntry dom_647 roots_647 6 s ws hint
  | 14 => checkCutEntry dom_564 roots_564 5 s ws hint
  | 15 => checkCutEntry dom_560 roots_560 5 s ws hint
  | 16 => checkCutEntry dom_656 roots_656 5 s ws hint
  | 17 => checkCutEntry dom_548 roots_548 5 s ws hint
  | 18 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 19 => checkCutEntry dom_723 roots_723 5 s ws hint
  | 20 => checkCutEntry dom_645 roots_645 5 s ws hint
  | 21 => checkCutEntry dom_707 roots_707 5 s ws hint
  | 22 => checkCutEntry dom_479 roots_479 5 s ws hint
  | 23 => checkCutEntry dom_683 roots_683 5 s ws hint
  | 24 => checkCutEntry dom_215 roots_215 5 s ws hint
  | 25 => checkCutEntry dom_197 roots_197 4 s ws hint
  | 26 => checkCutEntry dom_413 roots_413 4 s ws hint
  | 27 => checkCutEntry dom_539 roots_539 5 s ws hint
  | 28 => checkCutEntry dom_161 roots_161 5 s ws hint
  | 29 => checkCutEntry dom_305 roots_305 4 s ws hint
  | 30 => checkCutEntry dom_188 roots_188 5 s ws hint
  | 31 => checkCutEntry dom_512 roots_512 4 s ws hint
  | 32 => checkCutEntry dom_159 roots_159 4 s ws hint
  | 33 => checkCutEntry dom_224 roots_224 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_728 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_726 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_710 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_566 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_242 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_674 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_722 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_725 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_705 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_521 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_323 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_708 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_701 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_647 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_564 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_560 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_656 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_723 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_707 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_479 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_683 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_413 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_539 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_159 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_728 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_728 == dom_728) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_728 goalM u ys) : RunD dom_728 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_728 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 73 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 73 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 z6_64))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 323 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 323 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 (range_split z7_160 (range_split z7_176 (range_split z7_192 (range_split z7_208 (range_split z7_224 (range_split z7_240 (range_split z7_256 (range_split z7_272 (range_split z7_288 (range_split z7_304 z7_320))))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 197 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 197 → Z 8 i = true := (range_split z8_0 (range_split z8_16 (range_split z8_32 (range_split z8_48 (range_split z8_64 (range_split z8_80 (range_split z8_96 (range_split z8_112 (range_split z8_128 (range_split z8_144 (range_split z8_160 (range_split z8_176 z8_192))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_728 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_728 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_728 roots_728 goal_728 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_728 goal_728 := by
    have h0 : isConstB dom_728 goal_728 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_728

theorem low_728 : Lower dom_728 roots_728 goal_728 11 := S_728.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_728_bits : ∀ r : Fin 64, roots_728.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_728_lt : ∀ r : Fin 64, dom_728.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_728 T)
    (hlow : Lower dom_728 roots_728 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_728, Avail mask256 roots_728 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_728 hfan 0 roots_728 roots_728 rfl hsup0
  set out := (execN C.gates roots_728).getD C.output 0
  have hout : out &&& dom_728 = T &&& dom_728 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_728_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_728 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_728_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_728).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_728)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_728.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_728 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_728).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd728 : dom_728 &&& mask256 = dom_728 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_728 = T &&& dom_728 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_728, hd728, hout]
  have hnc_m : ¬ IsConst dom_728 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd728]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws728 : ∀ w ∈ ws, Avail dom_728 roots_728 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_728, hd728]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd728 hd728 hnc_m hrun (show NatReach dom_728 roots_728 0 roots_728 from rfl) hws728
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900206753511656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_728.testBit r.val = (18369900206753511656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900206753511656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18369900206753511656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_728 11 hT6 (by unfold IsConst; decide) low_728

end PEqualNP.Outside.V_meta_78680__k11_aux

theorem PEqualNP.Outside.V_meta_78680__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900206753511656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900206753511656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78680__k11_aux.upper, PEqualNP.Outside.V_meta_78680__k11_aux.lower⟩
