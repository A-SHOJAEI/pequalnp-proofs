import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111526__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask64 : Nat := 18446744073709551615

def negD (d w : Nat) : Nat := (w ^^^ mask64) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def opU (d op a b : Nat) : Nat :=
  if op == 0 then andD d a b
  else if op == 1 then orD d a b
  else if op == 2 then andD d a (negD d b)
  else andD d (negD d a) b

def allowedU (u : Bool) (op : Nat) : Prop := op < 2 ∨ (u = true ∧ op < 4)

def flipOpU (op : Nat) : Nat := if op == 2 then 3 else if op == 3 then 2 else op

theorem allowedU_cases {u : Bool} {op : Nat} (h : allowedU u op) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3) := by
  rcases h with h | ⟨hu, h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu, rfl⟩))

theorem opU_flip {u : Bool} {op : Nat} (h : allowedU u op) (d a b : Nat) :
    opU d op a b = opU d (flipOpU op) b a := by
  rcases allowedU_cases h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [opU, flipOpU, andD, orD, Nat.and_comm, Nat.or_comm]

theorem allowedU_flip {u : Bool} {op : Nat} (h : allowedU u op) :
    allowedU u (flipOpU op) := by
  rcases allowedU_cases h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨hu, by decide⟩
  · exact Or.inr ⟨hu, by decide⟩

def nrmU (u : Bool) (d r0 w : Nat) : Nat :=
  let m := w &&& d
  if u && m.testBit r0 then negD d m else m

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunU (u : Bool) (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op : Nat) (ka kb : Bool), allowedU u op →
      opU d op a b ≠ 0 → opU d op a b ≠ d → opU d op a b ∉ (a :: b :: r) →
      P s (opU d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {u : Bool} {d y : Nat}

theorem RunU.done : RunU u d y 0 [y] := fun _ dn _ _ => dn
theorem RunU.perm {s xs zs} (p : List.Perm xs zs) (h : RunU u d y s xs) :
    RunU u d y s zs := fun P dn q b => q p (h P dn q b)
theorem RunU.two {s a b r} (op : Nat) (ka kb : Bool) (hop : allowedU u op)
    (h0 : opU d op a b ≠ 0) (hd : opU d op a b ≠ d) (hm : opU d op a b ∉ (a :: b :: r))
    (h : RunU u d y s (opU d op a b :: kept ka a (kept kb b r))) :
    RunU u d y (s + 1) (a :: b :: r) := fun P dn q v => v op ka kb hop h0 hd hm (h P dn q v)

theorem RunU.fold {P : ∀ t ws, RunU u d y t ws → Prop}
    (done : P 0 [y] RunU.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunU u d y s xs),
      P s xs h → P s zs (RunU.perm hp h))
    (two : ∀ {s a b r} (op : Nat) (ka kb : Bool) (hop : allowedU u op)
      (h0 : opU d op a b ≠ 0) (hd : opU d op a b ≠ d) (hm : opU d op a b ∉ (a :: b :: r))
      (h : RunU u d y s (opU d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (RunU.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunU u d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunU u d y s xs, P s xs h')
    ⟨RunU.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨RunU.perm hp h', perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h', ih⟩ => ⟨RunU.two op ka kb hop h0 hd hm h', two op ka kb hop h0 hd hm h' ih⟩)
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

theorem runU_len {u d y s xs} (h : RunU u d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using RunU.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_doneU {u d y t ws} (h : RunU u d y t ws) :
    t = 0 → ws = [y] := by
  induction h using RunU.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def AvailU (u : Bool) (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d) ∨ (u = true ∧ negD d v = (w &&& d))

def availUB (u : Bool) (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m || (u && negD d v == m))

theorem availUB_iff (u : Bool) (d : Nat) (bank : List Nat) (w : Nat) :
    availUB u d bank w = true ↔ AvailU u d bank w := by
  simp [availUB, AvailU, IsConst, or_assoc]

def NatReachU (u : Bool) (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    ∃ (b : List Nat) (a c : Nat) (op : Bool), bank = binD d op a c :: b ∧ NatReachU u d roots p b ∧
      AvailU u d b a ∧ AvailU u d b c

def LowerU (u : Bool) (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReachU u d roots p bank → AvailU u d bank T → L ≤ p

theorem availU_up {u : Bool} {d : Nat} {bank : List Nat} {w : Nat}
    (h : AvailU false d bank w) : AvailU u d bank w := by
  rcases h with hc | ⟨v, hv, he | ⟨hf, _⟩⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, hv, Or.inl he⟩
  · exact Bool.noConfusion hf

theorem reachU_up {u : Bool} {d : Nat} {roots : List Nat} :
    ∀ {p bank}, NatReachU false d roots p bank → NatReachU u d roots p bank
  | 0, _, h => h
  | _ + 1, _, ⟨b, a, c, op, hbk, hr, ha, hc⟩ =>
    ⟨b, a, c, op, hbk, reachU_up hr, availU_up ha, availU_up hc⟩

theorem lowerU_down {d : Nat} {roots : List Nat} {T L : Nat}
    (h : LowerU true d roots T L) : LowerU false d roots T L :=
  fun p bank hr ha => h p bank (reachU_up hr) (availU_up ha)

theorem mask64_bit (i : Nat) : mask64.testBit i = decide (i < 64) := by
  change (2 ^ 64 - 1).testBit i = decide (i < 64)
  exact Nat.testBit_two_pow_sub_one 64 i

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask64 = d) (hsub : d &&& d1 = d) (a : Nat) :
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

theorem negD_negD {d : Nat} (hd : d &&& mask64 = d) (a : Nat) :
    negD d (negD d a) = a &&& d := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all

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

theorem negD_const {d : Nat} (hd : d &&& mask64 = d) {a : Nat} (hc : IsConst d a) :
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

theorem isConst_negD_iff {d : Nat} (hd : d &&& mask64 = d) (a : Nat) :
    IsConst d (negD d a) ↔ IsConst d a := by
  constructor
  · intro h
    have h2 := negD_const hd h
    rw [negD_negD hd] at h2
    simpa only [IsConst, Nat.and_assoc, Nat.and_self] using h2
  · exact negD_const hd

theorem isConstB_negD {d : Nat} (hd : d &&& mask64 = d) (a : Nat) :
    isConstB d (negD d a) = isConstB d a := by
  apply Bool.eq_iff_iff.2
  rw [isConstB_iff, isConstB_iff]
  exact isConst_negD_iff hd a

theorem availU_cons {u : Bool} {d : Nat} {bank : List Nat} (z w : Nat) (h : AvailU u d bank w) :
    AvailU u d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem availU_of_eq {u : Bool} {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : AvailU u d bank v) : AvailU u d bank w := by
  rcases h with (h0 | h1) | ⟨x, hx, hxe | ⟨hu, hxe⟩⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨x, hx, Or.inl (hxe.trans he)⟩
  · exact Or.inr ⟨x, hx, Or.inr ⟨hu, hxe.trans he⟩⟩

theorem availU_neg {d : Nat} (hd : d &&& mask64 = d) {bank : List Nat} {w : Nat}
    (h : AvailU true d bank w) : AvailU true d bank (negD d w) := by
  rcases h with hc | ⟨v, hv, he | ⟨_, he⟩⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr ⟨v, hv, Or.inr ⟨rfl, ?_⟩⟩
    rw [← negD_mask d v, he, negD_mask d w]
    simp [negD, Nat.and_assoc, Nat.and_self]
  · refine Or.inr ⟨v, hv, Or.inl ?_⟩
    have h1 := congrArg (negD d) he
    rw [negD_negD hd, negD_mask] at h1
    simpa [negD, Nat.and_assoc, Nat.and_self] using h1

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

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem opU_to_binD {u : Bool} {d d1 : Nat} (hd : d &&& mask64 = d) (hsub : d &&& d1 = d)
    {bank : List Nat} {op a b : Nat} (hop : allowedU u op)
    (ha : AvailU u d bank a) (hb : AvailU u d bank b) :
    ∃ (isOr : Bool) (x y : Nat),
      opU d1 op a b &&& d = binD d isOr x y &&& d ∧
      AvailU u d bank x ∧ AvailU u d bank y ∧
      isConstB d x = isConstB d a ∧ isConstB d y = isConstB d b := by
  rcases allowedU_cases hop with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · refine ⟨false, a, b, ?_, ha, hb, rfl, rfl⟩
    simp only [opU, beq_self_eq_true, ite_true, binD, ite_false]
    rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
  · refine ⟨true, a, b, ?_, ha, hb, rfl, rfl⟩
    simp only [opU, binD, ite_true, ite_false, beq_iff_eq, show (1 : Nat) ≠ 0 by decide]
    rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
  · subst hu
    refine ⟨false, a, negD d b, ?_, ha, availU_neg hd hb, rfl, isConstB_negD hd b⟩
    simp only [opU, binD, ite_true, ite_false, beq_iff_eq, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    rw [andD_and_sub hsub]
    have e : negD d1 b &&& d = negD d b := negD_and_sub hd hsub b
    have h1 : andD d a (negD d1 b) = andD d a (negD d b) := by
      rw [← andD_mask d a (negD d1 b), e, ← andD_mask d a (negD d b), negD, Nat.and_assoc, Nat.and_self]
    rw [h1]; simp [andD, Nat.and_assoc, Nat.and_self]
  · subst hu
    refine ⟨false, negD d a, b, ?_, availU_neg hd ha, hb, isConstB_negD hd a, rfl⟩
    simp only [opU, binD, ite_true, ite_false, beq_iff_eq, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
    rw [andD_and_sub hsub]
    have e : negD d1 a &&& d = negD d a := negD_and_sub hd hsub a
    have h1 : andD d (negD d1 a) b = andD d (negD d a) b := by
      rw [← andD_mask d (negD d1 a) b, e, ← andD_mask d (negD d a) b, negD, Nat.and_assoc, Nat.and_self]
    rw [h1]; simp [andD, Nat.and_assoc, Nat.and_self]

theorem contractionU {u : Bool} {d d1 T : Nat} (hd : d &&& mask64 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunU u d1 T s ws) {roots p bank}
    (hp : NatReachU u d roots p bank) (hs : ∀ w ∈ ws, AvailU u d bank w) :
    ∃ q next, NatReachU u d roots q next ∧ AvailU u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using RunU.fold generalizing p bank with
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
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨isOr, x, y, hz_eq, hx, hy, hcx, hcy⟩ := opU_to_binD hd hsub hop ha hb
    set z1 := opU d1 op a b
    set z0 := binD d isOr x y
    by_cases hcxy : IsConst d x ∨ IsConst d y
    · have hz_av : AvailU u d bank z1 := by
        apply availU_of_eq hz_eq.symm
        rcases hcxy with hcx' | hcy'
        · rcases binD_const_left isOr hcx' with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact availU_of_eq he.symm hy
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left isOr hcy' with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact availU_of_eq he.symm hx
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), AvailU u d bank w := by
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
        rw [← hcx, ← hcy]
        rcases hcxy with hcx' | hcy'
        · have hx1 : isConstB d x = true := (isConstB_iff _ _).2 hcx'
          rcases binD_const_left isOr hcx' with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [hx1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [hx1, hz1]; split <;> omega
          · have hzy : isConstB d z1 = isConstB d y := by simp only [isConstB, hz_eq.trans he]
            simp [hx1, hzy]
        · have hy1 : isConstB d y = true := (isConstB_iff _ _).2 hcy'
          have hz_eq' : z1 &&& d = binD d isOr y x &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left isOr hcy' with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hy1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hy1, hz1]; split <;> omega
          · have hzx : isConstB d z1 = isConstB d x := by simp only [isConstB, hz_eq'.trans he]
            simp [hy1, hzx]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        rw [← hcx]
        cases h : isConstB d x with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcxy
      have hnb : isConstB d b = false := by
        rw [← hcy]
        cases h : isConstB d y with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcxy
      have hreach' : NatReachU u d roots (p + 1) (z0 :: bank) := ⟨bank, x, y, isOr, rfl, hp, hx, hy⟩
      have hz_av : AvailU u d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, Or.inl hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), AvailU u d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact availU_cons _ _ ha
          · exact availU_cons _ _ hb
          · exact availU_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem nrmU_false (d r0 w : Nat) : nrmU false d r0 w = w &&& d := by
  simp [nrmU]

theorem nrmU_mask (u : Bool) (d r0 w : Nat) : nrmU u d r0 w &&& d = nrmU u d r0 w := by
  unfold nrmU; dsimp only; split
  · simp [negD, Nat.and_assoc, Nat.and_self]
  · simp [Nat.and_assoc, Nat.and_self]

theorem nrmU_of_eq (u : Bool) (d r0 : Nat) {a b : Nat} (h : a &&& d = b &&& d) :
    nrmU u d r0 a = nrmU u d r0 b := by
  simp only [nrmU, h]

theorem nrmU_negD_true {d r0 : Nat} (hd : d &&& mask64 = d) (hr0 : d.testBit r0 = true) (w : Nat) :
    nrmU true d r0 (negD d w) = nrmU true d r0 w := by
  have hm0 : mask64.testBit r0 = true := by
    have := congrArg (fun v => v.testBit r0) hd; simp [Nat.testBit_and, hr0] at this; exact this
  have hnm : negD d w &&& d = negD d w := by simp [negD, Nat.and_assoc, Nat.and_self]
  unfold nrmU; dsimp only; rw [hnm]
  have hbit : (negD d w).testBit r0 = !(w &&& d).testBit r0 := by
    simp [negD, Nat.testBit_and, Nat.testBit_xor, hr0, hm0]
  rw [hbit]
  cases hb : (w &&& d).testBit r0
  · simp [negD_negD hd]
  · simp [negD_mask]

theorem nrmU_const_iff {u : Bool} {d r0 : Nat} (hd : d &&& mask64 = d) (w : Nat) :
    (nrmU u d r0 w = 0 ∨ nrmU u d r0 w = d) ↔ IsConst d w := by
  unfold nrmU; dsimp only; split
  · have h := isConst_negD_iff hd (w &&& d)
    simpa only [IsConst, negD, Nat.and_assoc, Nat.and_self] using h
  · simp [IsConst]

theorem nrmU_binD {u : Bool} {d r0 : Nat} (hd : d &&& mask64 = d) (hr0 : d.testBit r0 = true)
    (isOr : Bool) (a c : Nat) :
    ∃ e, allowedU u e ∧ nrmU u d r0 (binD d isOr a c) = opU d e (nrmU u d r0 a) (nrmU u d r0 c) := by
  have hm0 : mask64.testBit r0 = true := by
    have := congrArg (fun v => v.testBit r0) hd; simp [Nat.testBit_and, hr0] at this; exact this
  cases u with
  | false =>
    cases isOr with
    | false =>
      refine ⟨0, Or.inl (by decide), ?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      simp only [nrmU_false, binD, opU, andD, Bool.false_eq_true, beq_self_eq_true, ite_true, ite_false, Nat.testBit_and]
      cases d.testBit i <;> cases a.testBit i <;> cases c.testBit i <;> rfl
    | true =>
      refine ⟨1, Or.inl (by decide), ?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      simp only [nrmU_false, binD, opU, orD, beq_self_eq_true, show (1 : Nat) ≠ 0 by decide, beq_iff_eq, ite_true, ite_false, Nat.testBit_and, Nat.testBit_or]
      cases d.testBit i <;> cases a.testBit i <;> cases c.testBit i <;> rfl
  | true =>
    set ba := a.testBit r0
    set bc := c.testBit r0
    let e : Nat :=
      if isOr then (if ba then (if bc then 0 else 2) else (if bc then 3 else 1))
      else (if ba then (if bc then 1 else 3) else (if bc then 2 else 0))
    refine ⟨e, Or.inr ⟨rfl, by dsimp only [e]; cases isOr <;> cases ba <;> cases bc <;> decide⟩, ?_⟩
    apply Nat.eq_of_testBit_eq; intro i
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [Nat.testBit_and] at hdi
    by_cases hdi' : d.testBit i = true
    · simp only [hdi', Bool.true_and] at hdi
      cases isOr <;> cases hba : a.testBit r0 <;> cases hbc : c.testBit r0 <;>
        cases hai : a.testBit i <;> cases hci : c.testBit i <;>
        simp [nrmU, e, ba, bc, binD, opU, negD, andD, orD, hr0, hdi', hdi, hba, hbc, hai, hci]
    · have hdi0 : d.testBit i = false := Bool.eq_false_iff.2 hdi'
      cases isOr <;> cases hba : a.testBit r0 <;> cases hbc : c.testBit r0 <;>
        simp [nrmU, e, ba, bc, binD, opU, negD, andD, orD, hr0, hdi0, hba, hbc]

theorem pull_twoU {u : Bool} {d r0 Y k ws} (hd : d &&& mask64 = d) (hr0 : d.testBit r0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunU u d Y k ws)
    {b : List Nat} {a c : Nat} (isOr : Bool) (ha : AvailU u d b a) (hc : AvailU u d b c)
    (hsub : ∀ w ∈ ws, w ∈ nrmU u d r0 (binD d isOr a c) :: b.map (nrmU u d r0)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (nrmU u d r0)) ∧ RunU u d Y k' ws' := by
  set z := nrmU u d r0 (binD d isOr a c)
  have hz_mask : z &&& d = z := nrmU_mask u d r0 _
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmU u d r0)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have hav_mem : ∀ {w}, AvailU u d b w → ¬ IsConst d w → nrmU u d r0 w ∈ b.map (nrmU u d r0) := by
        intro w hw hnc
        obtain ⟨v, hv, hve | ⟨hu, hve⟩⟩ := hw.resolve_left hnc
        · exact List.mem_map.2 ⟨v, hv, nrmU_of_eq u d r0 hve⟩
        · subst hu
          have e1 : nrmU true d r0 v = nrmU true d r0 (negD d v) := (nrmU_negD_true hd hr0 v).symm
          have e2 : nrmU true d r0 (negD d v) = nrmU true d r0 w :=
            nrmU_of_eq true d r0 (by simpa [negD, Nat.and_assoc, Nat.and_self] using hve)
          exact List.mem_map.2 ⟨v, hv, e1.trans e2⟩
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left isOr hca with h0 | h1 | he
        · rcases (nrmU_const_iff (u := u) (r0 := r0) hd (binD d isOr a c)).2 (Or.inl h0) with hz0 | hzd
          · exact hzp.1 hz0
          · exact hzp.2 hzd
        · rcases (nrmU_const_iff (u := u) (r0 := r0) hd (binD d isOr a c)).2 (Or.inr h1) with hz0 | hzd
          · exact hzp.1 hz0
          · exact hzp.2 hzd
        · have hzc : z = nrmU u d r0 c := nrmU_of_eq u d r0 he
          by_cases hcc : IsConst d c
          · have hcc' := (nrmU_const_iff (u := u) (r0 := r0) hd c).2 hcc
            rw [← hzc] at hcc'
            rcases hcc' with hz0 | hzd
            · exact hzp.1 hz0
            · exact hzp.2 hzd
          · exact hzb (hzc ▸ hav_mem hc hcc)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hcomm : binD d isOr a c = binD d isOr c a := binD_comm d isOr a c
        rcases binD_const_left isOr hcc with h0 | h1 | he
        · rcases (nrmU_const_iff (u := u) (r0 := r0) hd (binD d isOr a c)).2 (Or.inl (hcomm ▸ h0)) with hz0 | hzd
          · exact hzp.1 hz0
          · exact hzp.2 hzd
        · rcases (nrmU_const_iff (u := u) (r0 := r0) hd (binD d isOr a c)).2 (Or.inr (hcomm ▸ h1)) with hz0 | hzd
          · exact hzp.1 hz0
          · exact hzp.2 hzd
        · have hza : z = nrmU u d r0 a := nrmU_of_eq u d r0 (hcomm ▸ he)
          exact hzb (hza ▸ hav_mem ha ha_nc)
      set a' := nrmU u d r0 a
      set c' := nrmU u d r0 c
      have ha'_mem : a' ∈ b.map (nrmU u d r0) := hav_mem ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmU u d r0) := hav_mem hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := by
        have h := mt (nrmU_const_iff (u := u) (r0 := r0) hd a).1 ha_nc
        push Not at h; exact h
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := by
        have h := mt (nrmU_const_iff (u := u) (r0 := r0) hd c).1 hc_nc
        push Not at h; exact h
      obtain ⟨e, he_al, hze⟩ := nrmU_binD (u := u) hd hr0 isOr a c
      have hne_ac : a' ≠ c' := by
        intro heq
        have hze0 : z = opU d e a' c' := hze
        have hze' : z = opU d e a' a' := hze0.trans (by rw [heq])
        rcases allowedU_cases he_al with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have : opU d 0 a' a' = a' := by simp [opU, andD, a', nrmU_mask]
          exact hzb ((hze'.trans this) ▸ ha'_mem)
        · have : opU d 1 a' a' = a' := by simp [opU, orD, a', nrmU_mask]
          exact hzb ((hze'.trans this) ▸ ha'_mem)
        · have : opU d 2 a' a' = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            have hdi := congrArg (fun v => v.testBit i) hd
            simp only [opU, andD, negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
              show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, beq_self_eq_true, beq_iff_eq, ite_true, ite_false] at hdi ⊢
            by_cases hdi' : d.testBit i = true
            · simp only [hdi', Bool.and_true, Bool.true_and] at hdi ⊢
              rw [hdi]; cases a'.testBit i <;> decide
            · simp [Bool.eq_false_iff.2 hdi']
          exact hzp.1 (hze'.trans this)
        · have : opU d 3 a' a' = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            have hdi := congrArg (fun v => v.testBit i) hd
            simp only [opU, andD, negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
              show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, beq_iff_eq, ite_false] at hdi ⊢
            by_cases hdi' : d.testBit i = true
            · simp only [hdi', Bool.and_true, Bool.true_and] at hdi ⊢
              rw [hdi]; cases a'.testBit i <;> decide
            · simp [Bool.eq_false_iff.2 hdi']
          exact hzp.1 (hze'.trans this)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (nrmU u d r0) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have h1 : RunU u d Y k (opU d e a' c' :: rest) := by
        rw [← hze]; exact RunU.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := fun hm => hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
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
      have h2 := RunU.perm (hrest_perm.cons _) h1
      have hne0 : opU d e a' c' ≠ 0 := hze ▸ hzp.1
      have hned : opU d e a' c' ≠ d := hze ▸ hzp.2
      have hnm : opU d e a' c' ∉ (a' :: c' :: tail) := by
        rw [← hze, List.mem_cons, List.mem_cons]; rintro (e1 | e2 | hm)
        · have : z = a' := e1; rw [this] at hzb; exact hzb ha'_mem
        · have : z = c' := e2; rw [this] at hzb; exact hzb hc'_mem
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunU u d Y (k + 1) (a' :: c' :: tail) := RunU.two e ka kb he_al hne0 hned hnm h2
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

theorem reach_to_runU_aux {u : Bool} {d r0 : Nat} {roots : List Nat} {p bank}
    (hd : d &&& mask64 = d) (hr0 : d.testBit r0 = true) (hr : NatReachU u d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (nrmU u d r0)) → RunU u d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (nrmU u d r0)) ∧ RunU u d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b, a, c, isOr, rfl, hrb, ha, hc⟩ := hr
    rw [List.map_cons] at hsub
    obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_twoU hd hr0 hnd hprop hrun isOr ha hc hsub
    obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_runU {u : Bool} {d r0 : Nat} {roots : List Nat} {T : Nat} {p bank}
    (hd : d &&& mask64 = d) (hr0 : d.testBit r0 = true)
    (hnc : ¬ IsConst d T) (hr : NatReachU u d roots p bank) (ha : AvailU u d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (nrmU u d r0)) ∧
      RunU u d (nrmU u d r0 T) s ws := by
  have hmem : nrmU u d r0 T ∈ bank.map (nrmU u d r0) := by
    obtain ⟨v, hv, hve | ⟨hu, hve⟩⟩ := ha.resolve_left hnc
    · exact List.mem_map.2 ⟨v, hv, nrmU_of_eq u d r0 hve⟩
    · subst hu
      have e1 : nrmU true d r0 v = nrmU true d r0 (negD d v) := (nrmU_negD_true hd hr0 v).symm
      have e2 : nrmU true d r0 (negD d v) = nrmU true d r0 T :=
        nrmU_of_eq true d r0 (by simpa [negD, Nat.and_assoc, Nat.and_self] using hve)
      exact List.mem_map.2 ⟨v, hv, e1.trans e2⟩
  have hprop : ∀ w ∈ [nrmU u d r0 T], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    have h := mt (nrmU_const_iff (u := u) (r0 := r0) hd T).1 hnc
    push Not at h; exact h
  have hsub : ∀ w ∈ [nrmU u d r0 T], w ∈ bank.map (nrmU u d r0) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hmem
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ :=
    reach_to_runU_aux hd hr0 hr (List.nodup_singleton _) hprop hsub RunU.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runU_bits {u d y s ws} (hd : d &&& mask64 = d) (h : RunU u d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask64.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask64.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using RunU.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hm
    · rcases allowedU_cases hop with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [opU, andD, orD, negD, ha, hb, hi, hj, hmi, hmj]
    · rw [mem_kept, mem_kept] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem runU_bits_le {d y s ws} (h : RunU false d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using RunU.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hm
    · rcases allowedU_cases hop with rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩
      · simp only [opU, beq_self_eq_true, ite_true, andD, Nat.testBit_and, hi, hj, Bool.and_true]; grind
      · simp only [opU, show (1 : Nat) ≠ 0 by decide, beq_iff_eq, ite_false, ite_true, orD, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true]; grind
      · exact Bool.noConfusion hf
      · exact Bool.noConfusion hf
    · rw [mem_kept, mem_kept] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem lower_nonmonoU {d r0 T L : Nat} {roots : List Nat} (i j : Nat)
    (hd : d &&& mask64 = d) (hr0 : d.testBit r0 = true)
    (hnc : isConstB d T = false)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hTi : T.testBit i = true) (hTj : T.testBit j = false)
    (hmono : roots.all (fun r => !r.testBit i || r.testBit j) = true) :
    LowerU false d roots T L := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s, ws, _, _, hsub, hrun⟩ := reach_to_runU hd hr0 hnc' hr ha
  have hle : (nrmU false d r0 T).testBit i ≤ (nrmU false d r0 T).testBit j := by
    apply runU_bits_le hrun i j hi hj
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hsub w hw)
    have hrm := List.all_eq_true.1 hmono r hr_m
    simp only [nrmU_false, Nat.testBit_and, hi, hj, Bool.and_true]
    cases hri : r.testBit i <;> cases hrj : r.testBit j <;> simp [hri, hrj] at hrm ⊢
  simp only [nrmU_false, Nat.testBit_and, hi, hj, hTi, hTj, Bool.and_true] at hle
  exact absurd hle (by decide)

theorem lowerU_base {u : Bool} {d : Nat} {roots : List Nat} {T : Nat} (h : availUB u d roots T = false) :
    LowerU u d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReachU] at hr; rw [hr] at ha
    have ht := (availUB_iff u d roots T).2 ha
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

def moveOK64 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask64 == mask64)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask64 = mask64 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK64, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h64⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h64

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

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK64, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runU {u : Bool} {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunU u d Y s ws) :
    RunU u d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h64⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hop_eq : ∀ op a b, applyMoves ms (opU d op a b) = opU d op (applyMoves ms a) (applyMoves ms b) := by
    intro op a b; unfold opU
    split_ifs <;> simp only [andD, orD, negD, hand, hor, hxor, h64, hd]
  rw [← hY]
  induction h using RunU.fold with
  | done => exact RunU.done
  | perm hp _ ih => exact RunU.perm (hp.map _) ih
  | @two s a b r op ka kb hop hne0 hned hnm _ ih =>
    have e1 : (opU d op a b :: kept ka a (kept kb b r)).map (applyMoves ms) =
        opU d op (applyMoves ms a) (applyMoves ms b) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, hop_eq]
    rw [e1] at ih
    refine RunU.two op ka kb hop ?_ ?_ ?_ ih
    · intro e; rw [← hop_eq] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hop_eq] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hop_eq, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_movesU {u : Bool} (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true)
    {d1 d2 : Nat} (hd1 : d1 &&& mask64 = d1) (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, AvailU u d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReachU u d2 roots2 p bank →
      ∃ bank', NatReachU u d1 roots1 p bank' ∧ ∀ v ∈ bank, AvailU u d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h64⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, AvailU u d1 b' (applyMoves ms v)) →
      AvailU u d2 b w → AvailU u d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he | ⟨hu, he⟩⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact availU_of_eq hve (hbb v hv)
    · subst hu
      have hneg : negD d1 (applyMoves ms v) &&& d1 = applyMoves ms w &&& d1 := by
        rw [← hd, ← hand, ← he]; simp only [negD, hand, hxor, h64, hd, Nat.and_assoc, Nat.and_self]
      exact availU_of_eq hneg (availU_neg hd1 (hbb v hv))
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    obtain ⟨b, a, c, op, rfl, hrb, ha, hc⟩ := hr
    obtain ⟨b', hrb', hbb⟩ := ih hrb
    have ha' := hav hbb ha; have hc' := hav hbb hc
    refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
      ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
    intro v hv; rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, Or.inl (by
        cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true])⟩
    · exact availU_cons _ _ (hbb v hv)

theorem lower_isoU {u : Bool} {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true)
    (hd1 : d1 &&& mask64 = d1)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availUB u d1 roots1 (applyMoves ms r)) = true)
    (h1 : LowerU u d1 roots1 T1 L) : LowerU u d2 roots2 T2 L := by
  obtain ⟨hand, _, hxor, h0, h64⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, AvailU u d1 roots1 (applyMoves ms r) := fun r hr =>
    (availUB_iff _ _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_movesU ms hok hd1 hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he | ⟨hu, he⟩⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact availU_of_eq hve (hbb v hv)
  · subst hu
    have hneg : negD d1 (applyMoves ms v) &&& d1 = T1 &&& d1 := by
      rw [← hT, ← hd, ← hand, ← he]; simp only [negD, hand, hxor, h64, hd, Nat.and_assoc, Nat.and_self]
    exact availU_of_eq hneg (availU_neg hd1 (hbb v hv))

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

theorem lower_sliceU {u : Bool} {d dSub r0 T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask64 = d) (hdSub : dSub &&& mask64 = dSub) (hsub : dSub &&& d = dSub)
    (hr0 : d.testBit r0 = true)
    (hT : (nrmU u d r0 T) &&& dSub = TSub &&& dSub ∨ (u = true ∧ negD dSub (nrmU u d r0 T) = TSub &&& dSub))
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (fun r => availUB u dSub rootsSub (nrmU u d r0 r)) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (nrmU u d r0 T) (roots.map (nrmU u d r0)) e.1 e.2) = true)
    (hprior : LowerU u dSub rootsSub TSub L) :
    LowerU u d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (nrmU u d r0 T) := by
    intro h
    rcases hT with hT | ⟨_, hT⟩
    · rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (hT.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (hT.symm.trans h1))) (by simp [hncSub])
    · rcases negD_const hdSub h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (hT.symm.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0)))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (hT.symm.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1)))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU hd hr0 hnc' hr ha
  have hws_av : ∀ w ∈ ws, AvailU u dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    exact (availUB_iff _ _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
  obtain ⟨q, next, hq, ht, hle⟩ := contractionU hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : AvailU u dSub next TSub := by
    rcases hT with hT | ⟨hu, hT⟩
    · exact availU_of_eq hT ht
    · subst hu
      exact availU_of_eq (by simpa [negD, Nat.and_assoc, Nat.and_self] using hT) (availU_neg hdSub ht)
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runU_bits hd hrun r1 r2 hr1 hr2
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

def runChoicesU (u : Bool) (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if (u || op < 2) && ia < pool.length && ib < pool.length then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := opU d op a b
      runChoicesU u d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoicesU_sound {u : Bool} {d : Nat} (hd : d &&& mask64 = d) {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReachU u d roots q bank →
      (∀ v ∈ pool, AvailU u d bank v) →
      runChoicesU u d pool p bits = some result →
      ∃ bank', NatReachU u d roots (q + p) bank' ∧ ∀ v ∈ result, AvailU u d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoicesU, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoicesU] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hopu, hia⟩, hib⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      have hop_al : allowedU u op := by
        rcases hopu with rfl | hlt
        · exact Or.inr ⟨rfl, Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
        · exact Or.inl hlt
      have ha : AvailU u d bank a := hsup a (getD_mem hia)
      have hb : AvailU u d bank b := hsup b (getD_mem hib)
      obtain ⟨isOr, x, y, hweq, hx, hy, _, _⟩ := opU_to_binD hd (Nat.and_self d) hop_al ha hb
      set w := opU d op a b
      set z := binD d isOr x y
      have hr1 : NatReachU u d roots (q + 1) (z :: bank) := ⟨bank, x, y, isOr, rfl, hr, hx, hy⟩
      have hsup1 : ∀ v ∈ pool ++ [w], AvailU u d (z :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact availU_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]
          exact Or.inr ⟨z, List.mem_cons_self, Or.inl hweq.symm⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoicesU_sound hd p (bits >>> 10) (q + 1) (z :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntryU (u : Bool) (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoicesU u dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availUB u dSub pool)

theorem checkCutEntryU_sound {u : Bool} {d dSub Y TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask64 = dSub) (hsub : dSub &&& d = dSub)
    (hT : Y &&& dSub = TSub &&& dSub ∨ (u = true ∧ negD dSub Y = TSub &&& dSub))
    (hncSub : isConstB dSub TSub = false)
    (hprior : LowerU u dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntryU u dSub rootsSub LSub s ws hint = true) :
    ¬ RunU u d Y s ws := by
  intro hrun
  simp only [checkCutEntryU, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoicesU u dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, AvailU u dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, Or.inl rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoicesU_sound hdSub _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, AvailU u dSub bank w := by
      intro w hw
      have hav := (availUB_iff _ _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he | ⟨hu, he⟩⟩
      · exact Or.inl hc
      · exact availU_of_eq he (hsb v hv)
      · subst hu
        exact availU_of_eq (by simpa [negD, Nat.and_assoc, Nat.and_self] using he) (availU_neg hdSub (hsb v hv))
    have hnc' : ¬ IsConst dSub Y := by
      intro h
      rcases hT with hT | ⟨_, hT⟩
      · rcases h with h0 | h1
        · exact absurd ((isConstB_iff _ _).2 (Or.inl (hT.symm.trans h0))) (by simp [hncSub])
        · exact absurd ((isConstB_iff _ _).2 (Or.inr (hT.symm.trans h1))) (by simp [hncSub])
      · rcases negD_const hdSub h with h0 | h1
        · exact absurd ((isConstB_iff _ _).2 (Or.inl (hT.symm.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0)))) (by simp [hncSub])
        · exact absurd ((isConstB_iff _ _).2 (Or.inr (hT.symm.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1)))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contractionU hdSub hsub hnc' hrun hrb hws_av
    have hTSub_av : AvailU u dSub next TSub := by
      rcases hT with hT | ⟨hu, hT⟩
      · exact availU_of_eq hT ht
      · subst hu
        exact availU_of_eq (by simpa [negD, Nat.and_assoc, Nat.and_self] using hT) (availU_neg hdSub ht)
    have hL := hprior q next hq hTSub_av
    omega

def coversPU (u : Bool) (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  if !u then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversPU_ok {u : Bool} {d Y s : Nat} (hd : d &&& mask64 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !Y.testBit p.1 && Y.testBit p.2) = true)
    {ws : List Nat} (h : RunU u d Y s ws) : coversPU u pairs ws = true := by
  cases u with
  | false =>
    simp only [coversPU, Bool.not_false, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨a, b⟩ hm
    have hp := List.all_eq_true.1 hpairs (a, b) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runU_bits_le h b a hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases ha : w.testBit a <;> cases hb : w.testBit b <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  | true =>
    simp only [coversPU, Bool.not_true, Bool.false_eq_true, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨a, b⟩ hm
    have hp := List.all_eq_true.1 hpairs (a, b) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runU_bits hd h a b hp.1.1.1 hp.1.1.2 hall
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

theorem projBit_negD {dm : Nat} (hd : dm &&& mask64 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask64.testBit rs[i] = true := by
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

def opProj (mp op a b : Nat) : Nat :=
  if op == 0 then a &&& b
  else if op == 1 then a ||| b
  else if op == 2 then a &&& (b ^^^ mp)
  else (a ^^^ mp) &&& b

theorem projBit_opU {dm : Nat} (hd : dm &&& mask64 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (op a b : Nat) :
    projBit rs (opU dm op a b) = opProj (maskP rs.length) op (projBit rs a) (projBit rs b) := by
  unfold opU opProj
  split_ifs
  · exact projBit_andD hrs a b
  · exact projBit_orD hrs a b
  · rw [projBit_andD hrs, projBit_negD hd hrs]
  · rw [projBit_andD hrs, projBit_negD hd hrs]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def coversDU (u : Bool) (mp : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  dws.foldl (fun acc d => acc ||| colB mp (!u) d.2) 0 == mp

theorem coversDU_eq (u : Bool) (pairs : List (Nat × Nat)) (ws : List Nat) :
    coversDU u (maskP pairs.length) (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversPU u pairs ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversDU coversPU
  cases u with
  | false =>
    simp only [Bool.not_false, ite_true, colB]
    apply Bool.eq_iff_iff.2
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
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, colB]
    apply Bool.eq_iff_iff.2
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

theorem score_boundU {d y s ws} (h : RunU false d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using RunU.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | @two _ a b _ op ka kb hop _ _ _ h ih =>
    have hh := runU_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    rcases allowedU_cases hop with rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩
    · simp only [opU, beq_self_eq_true, ite_true, kept, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons] at ih' ⊢
      have := hand a b; omega
    · simp only [opU, show (1 : Nat) ≠ 0 by decide, beq_iff_eq, ite_false, ite_true, kept, Bool.false_eq_true, List.map_cons, List.sum_cons] at ih' ⊢
      have := hor a b; omega
    · exact Bool.noConfusion hf
    · exact Bool.noConfusion hf

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_boundU {dm y s ws} (h : RunU false dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_boundU h hl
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

theorem scoreCheck_noU {dm y s ws} (h : RunU false dm y s ws) (code : Nat) :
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
    exact (Nat.not_lt_of_ge (eval6_boundU h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scrU (u : Bool) (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  !u && zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scrU_no {u : Bool} {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunU u dm y s zs) : scrU u dm y s pool zs = false := by
  cases u with
  | true => simp [scrU]
  | false =>
    unfold scrU; simp only [Bool.not_false, Bool.true_and]
    rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
    intro x _; rw [scoreCheck_noU h x]; simp

def opsU (u : Bool) : List Nat := if u then [0, 1, 2, 3] else [0, 1]

theorem mem_opsU {u : Bool} {op : Nat} (h : allowedU u op) : op ∈ opsU u := by
  rcases allowedU_cases h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;> cases u <;> simp [opsU, *]

def nextU (u : Bool) (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        (opsU u).any fun op =>
          let w := opU dm op a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextU_two_sorted {u : Bool} {dm y a b rest op} {ka kb : Bool} {s ws}
    (hop : allowedU u op) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opU dm op a b ≠ 0) (hd : opU dm op a b ≠ dm) (hnm : opU dm op a b ∉ (a :: b :: rest))
    (h : RunU u dm y s (opU dm op a b :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunU u dm y s ys → f ys = true) :
    nextU u dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := runU_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opU dm op a b) = false := by
    cases h : ws.contains (opU dm op a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opU dm op a b != 0) = true := bne_iff_ne.2 h0
  have hdb : (opU dm op a b != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨op, mem_opsU hop, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (RunU.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextU_two {u : Bool} {dm y a b rest op} {ka kb : Bool} {s ws}
    (hop : allowedU u op) (p : (a :: b :: rest).Perm ws)
    (h0 : opU dm op a b ≠ 0) (hd : opU dm op a b ≠ dm) (hnm : opU dm op a b ∉ (a :: b :: rest))
    (h : RunU u dm y s (opU dm op a b :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunU u dm y s ys → f ys = true) :
    nextU u dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextU_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opU dm op a b = opU dm (flipOpU op) b a := opU_flip hop dm a b
    have hnm' : opU dm (flipOpU op) b a ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextU_two_sorted (op := flipOpU op) (ka := kb) (kb := ka) (allowedU_flip hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply RunU.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextU_complete {u : Bool} {dm y t ws} (h : RunU u dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunU u dm y s ys → f ys = true) →
      nextU u dm (s + 2 - zs.length) zs f = true := by
  induction h using RunU.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _ =>
    intro s he zs p f hf; cases he; exact nextU_two hop p h0 hd hnm h f hf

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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 42 then 4398046511103 else if w == 52 then 4503599627370495 else if w == 64 then 18446744073709551615 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let a := (((w &&& 4294967295) ^^^ seed) * 2654435761) &&& 4294967295
  let b := ((((w >>> 32) &&& 4294967295) ^^^ (seed + 1)) * 2246822519) &&& 4294967295
  let x := ((a ^^^ (a >>> 13)) + (b ^^^ (b >>> 17))) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextU_decor (u : Bool) (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        (opsU u).any fun op =>
          let w := opU dm op a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := (w, opProj mp op da.2.1 db.2.1, opProj mp op da.2.2 db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextU_decor_gen (u : Bool) (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hop : ∀ op a b, (opU dm op a b, opProj mp op (dec a).2.1 (dec b).2.1, opProj mp op (dec a).2.2 (dec b).2.2) = dec (opU dm op a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextU_decor u dm mp slack (ws.map dec) g = nextU u dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextU_decor nextU
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hop, List.map_cons]

theorem nextU_decor_eq (u : Bool) {dm : Nat} (hd : dm &&& mask64 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextU_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextU u dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextU_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec, projBit_opU hd hr1, projBit_opU hd hr2, List.length_map]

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

theorem cov3_coversDU (u : Bool) (mp : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1 ||| colB mp (!u) dw.2 == mp) = coversDU u mp (dw :: rest) := by
  have e : ((cov3 mp (!u) rest).1 ||| colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp (!u) x.2) 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp (!u) rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x => (colB mp (!u) x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  unfold coversDU
  exact congrArg (· == mp) e

def nextU_cov (u : Bool) (dm mp slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let cov := cov3 mp (!u) dws
  dws.any fun da =>
    let a := da.1
    let ca := colB mp (!u) da.2
    let rem1a := takeOne cov ca
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        let cb := colB mp (!u) db.2
        let rem1b := takeOne cov cb
        let rem2 := takeTwo cov ca cb
        (opsU u).any fun op =>
          let pz := (opProj mp op da.2.1 db.2.1, opProj mp op da.2.2 db.2.2)
          let cz := colB mp (!u) pz
          let ok0 := (rem2 ||| cz) == mp
          let ok1a := slack ≥ 1 && ((rem1b ||| cz) == mp)
          let ok1b := slack ≥ 1 && ((rem1a ||| cz) == mp)
          let ok2 := slack ≥ 2 && ((cov.1 ||| cz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := opU dm op a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) ||
               (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextU_cov_eq (u : Bool) (dm mp slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextU_cov u dm mp slack dws g =
      nextU_decor u dm mp slack dws (fun dzs => coversDU u mp dzs && g dzs) := by
  unfold nextU_cov nextU_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, db, hdb, hab, op, hop, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    refine ⟨da, hda, db, hdb, hab, op, hop, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
    set pz := (opProj mp op da.2.1 db.2.1, opProj mp op da.2.2 db.2.2)
    set dw := (opU dm op da.1 db.1, pz)
    set ra := dws.erase da
    set r := ra.erase db
    have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hcov0 : ((takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2) ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: r) := by
      rw [cov3_perm mp (!u) hp, takeTwo_eq]; exact cov3_coversDU u mp dw r
    have hcov1a : ((takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2) ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: da :: r) := by
      rw [cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _)), takeOne_eq]; exact cov3_coversDU u mp dw (da :: r)
    have hcov1b : ((takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2) ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: db :: r) := by
      rw [cov3_perm mp (!u) hp, takeOne_eq]; exact cov3_coversDU u mp dw (db :: r)
    have hcov2 : (((cov3 mp (!u) dws).1 ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: da :: db :: r) := by
      rw [cov3_perm mp (!u) hp]; exact cov3_coversDU u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0, hf0⟩
    · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a ▸ hu1a, hf1a⟩⟩
    · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b ▸ hu1b, hf1b⟩⟩
    · right; exact ⟨hsl2, hcov2 ▸ hu2, hf2⟩
  · rintro ⟨da, hda, db, hdb, hab, op, hop, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    refine ⟨da, hda, db, hdb, hab, op, hop, ?_⟩
    set pz := (opProj mp op da.2.1 db.2.1, opProj mp op da.2.2 db.2.2)
    set dw := (opU dm op da.1 db.1, pz)
    set ra := dws.erase da
    set r := ra.erase db
    have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hcov0 : ((takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2) ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: r) := by
      rw [cov3_perm mp (!u) hp, takeTwo_eq]; exact cov3_coversDU u mp dw r
    have hcov1a : ((takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2) ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: da :: r) := by
      rw [cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _)), takeOne_eq]; exact cov3_coversDU u mp dw (da :: r)
    have hcov1b : ((takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2) ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: db :: r) := by
      rw [cov3_perm mp (!u) hp, takeOne_eq]; exact cov3_coversDU u mp dw (db :: r)
    have hcov2 : (((cov3 mp (!u) dws).1 ||| colB mp (!u) pz) == mp) =
        coversDU u mp (dw :: da :: db :: r) := by
      rw [cov3_perm mp (!u) hp]; exact cov3_coversDU u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
    · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
    · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
    · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
    · have u2 : ((_ ||| _) == mp) = true := hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def barU (u : Bool) (dm Y : Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextU_cov u dm mp (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scrU u dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem barU_all {u : Bool} {dm Y : Nat} {pairs : List (Nat × Nat)} {r1s r2s : List Nat} {mp : Nat} {SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask64 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !Y.testBit p.1 && Y.testBit p.2) = true)
    (hr : ∀ {k ys}, RunU u dm Y k ys → RunU u dm Y k (ori ys))
    (hcut : ∀ {k ys}, cutHitH k (hk seed ys) ys = true → ¬ RunU u dm Y k ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, barU u dm Y mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunU u dm Y s (S s i) := by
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
    | zero => simp [barU, zero_doneU hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversPU u pairs zs && !(scrU u dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunU u dm Y s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversPU_ok hd pairs hpairs hz, scrU_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (RunU.perm p hcz)
      have hN := nextU_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [barU] at hb
      rw [hSD, List.length_map, nextU_cov_eq, nextU_decor_eq u hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversDU u (maskP pairs.length) (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scrU u dm Y s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversDU_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runU {u : Bool} {dm Y k} (seed : Nat) (orig : List Nat) (h0 : RunU u dm Y k orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK64 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunU u dm Y k best →
      RunU u dm Y k (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runU seed orig h0 rest _ _ hok.2 (applyMoves_runU ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runU seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask64 (w.getD i 0) acc) mask64
  | .or  => g.inputs.foldr (fun i acc => orD mask64 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask64 | i :: _ => negD mask64 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 64)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask64.testBit r = true := by simp [mask64_bit, hr]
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

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 64)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

def isNotGate (g : Gate) : Bool := match g.op with | .not => true | _ => false

theorem execN_reachU (u : Bool) (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hmono : u = false → ∀ g ∈ gs, isNotGate g = false) :
    ∀ (p : Nat) (w bank : List Nat), NatReachU u mask64 roots p bank →
      (∀ v ∈ w, AvailU u mask64 bank v) →
      ∃ p' bank', p' ≤ p + gs.countP (fun g => !isNotGate g) ∧ NatReachU u mask64 roots p' bank' ∧
        ∀ v ∈ execN gs w, AvailU u mask64 bank' v := by
  have hm64 : mask64 &&& mask64 = mask64 := Nat.and_self mask64
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, AvailU u mask64 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + (if !isNotGate g then 1 else 0) ∧ NatReachU u mask64 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], AvailU u mask64 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask64 a mask64 &&& mask64 = a &&& mask64 := fun a => by
        simp [andD]
      have hor_0 : ∀ a, orD mask64 a 0 &&& mask64 = a &&& mask64 := fun a => by
        simp [orD]
      have lift_w : ∀ z, (∀ v ∈ w, AvailU u mask64 (z :: bank) v) := fun z v hv => availU_cons z v (hsup v hv)
      rcases hop with h | h | h
      · have hnn : (!isNotGate g) = true := by simp [isNotGate, h]
        rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by simp [hnn], hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by simp [hnn], hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact availU_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask64 false (w.getD i 0) (w.getD j 0) :: bank, by simp [hnn],
            ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, Or.inl (by simp [binD, andD, Nat.and_assoc])⟩
        · rw [hgi] at hlen; simp at hlen
      · have hnn : (!isNotGate g) = true := by simp [isNotGate, h]
        rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by simp [hnn], hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by simp [hnn], hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact availU_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask64 true (w.getD i 0) (w.getD j 0) :: bank, by simp [hnn],
            ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, Or.inl (by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask64.testBit r <;> simp)⟩
        · rw [hgi] at hlen; simp at hlen
      · cases u with
        | false =>
          have := hmono rfl g List.mem_cons_self
          simp [isNotGate, h] at this
        | true =>
          have hnn : (!isNotGate g) = false := by simp [isNotGate, h]
          rcases hgi : g.inputs with _ | ⟨i, l⟩
          · exact ⟨p, bank, by simp [hnn], hr, fun v hv => by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
          · refine ⟨p, bank, by simp [hnn], hr, fun v hv => ?_⟩
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]
              exact availU_neg hm64 (hav_gd i)
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih
      (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      (fun hu g' hg' => hmono hu g' (List.mem_cons_of_mem _ hg'))
      p1 _ bank1 hr1 hsup1
    rw [List.countP_cons]
    exact ⟨p2, bank2, by omega, hr2, hsup2⟩

def xs64 : List Nat :=
  [0xaaaaaaaaaaaaaaaa,
   0xcccccccccccccccc,
   0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00,
   0xffff0000ffff0000,
   0xffffffff00000000]

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem xs64_bits : ∀ r : Fin 64, xs64.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by
  decide +kernel

theorem lower_to_circuitU (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hmono : LowerU false mask64 xs64 T lb)
    (hnot : LowerU true mask64 xs64 T (lb - 1)) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hout : (execN C.gates xs64).getD C.output 0 &&& mask64 = T &&& mask64 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask64_bit]
    by_cases hlt : r < 64
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs64 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs64_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs64).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs64).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs64)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt6 r))).getD C.output false = f (pt6 r) := hev (pt6 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  by_cases hno : ∀ g ∈ C.gates, isNotGate g = false
  · have hsup0 : ∀ v ∈ xs64, AvailU false mask64 xs64 v := fun v hv => Or.inr ⟨v, hv, Or.inl rfl⟩
    obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reachU false C.gates xs64 hfan (fun _ => hno) 0 xs64 xs64 rfl hsup0
    have hav_out : AvailU false mask64 bank ((execN C.gates xs64).getD C.output 0) := by
      by_cases hi : C.output < (execN C.gates xs64).length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hL := hmono p bank hr (availU_of_eq hout hav_out)
    have hcp := List.countP_le_length (p := fun g => !isNotGate g) (l := C.gates)
    have hcl : C.gates.length ≤ t := hsz
    omega
  · push Not at hno
    obtain ⟨g, hg, hgn⟩ := hno
    have hlt_cp : C.gates.countP (fun q => !isNotGate q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNotGate q)) C.gates.length with h | h
      · exact h
      · have heq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
        simp [hgn] at heq
    have hsup0 : ∀ v ∈ xs64, AvailU true mask64 xs64 v := fun v hv => Or.inr ⟨v, hv, Or.inl rfl⟩
    obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reachU true C.gates xs64 hfan (by simp) 0 xs64 xs64 rfl hsup0
    have hav_out : AvailU true mask64 bank ((execN C.gates xs64).getD C.output 0) := by
      by_cases hi : C.output < (execN C.gates xs64).length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hL := hnot p bank hr (availU_of_eq hout hav_out)
    have hcl : C.gates.length ≤ t := hsz
    omega


def dom_134 : Nat := 0xff000000
def roots_134 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0]
def dom_161 : Nat := 0xffff0000
def roots_161 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_215 : Nat := 0xff00ff00
def roots_215 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_242 : Nat := 0xffffffff
def roots_242 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_620 : Nat := 0xff000000ff000000
def roots_620 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 5 0]
def dom_647 : Nat := 0xffff0000ffff0000
def roots_647 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 5 0]
def dom_659 : Nat := 0x30003000300030
def roots_659 : List Nat := [xs64.getD 0 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_663 : Nat := 0x50005000500050
def roots_663 : List Nat := [xs64.getD 1 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_665 : Nat := 0xf000f000f000f0
def roots_665 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_667 : Nat := 0x22002200220022
def roots_667 : List Nat := [xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_668 : Nat := 0x33003300330033
def roots_668 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_672 : Nat := 0x55005500550055
def roots_672 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_673 : Nat := 0xaa00aa00aa00aa
def roots_673 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_674 : Nat := 0xff00ff00ff00ff
def roots_674 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_701 : Nat := 0xff00ff00ff00ff00
def roots_701 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_709 : Nat := 0xa0a0a0a0a0a0a0a
def roots_709 : List Nat := [xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_710 : Nat := 0xf0f0f0f0f0f0f0f
def roots_710 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_713 : Nat := 0x3030303030303030
def roots_713 : List Nat := [xs64.getD 0 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_717 : Nat := 0x5050505050505050
def roots_717 : List Nat := [xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_719 : Nat := 0xf0f0f0f0f0f0f0f0
def roots_719 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_721 : Nat := 0x2222222222222222
def roots_721 : List Nat := [xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_722 : Nat := 0x3333333333333333
def roots_722 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_726 : Nat := 0x5555555555555555
def roots_726 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_727 : Nat := 0xaaaaaaaaaaaaaaaa
def roots_727 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_728 : Nat := mask64
def roots_728 : List Nat := xs64

def goal_m_709 : Nat := 0xa0a0a0808000000
def goal_m_134 : Nat := 0xe8000000
def goal_m_667 : Nat := 0x22002000200000
def goal_m_673 : Nat := 0xaa00a800a00000
def goal_m_721 : Nat := 0x2222222020200000
def goal_m_727 : Nat := 0xaaaaaaa8a8a00000
def goal_m_710 : Nat := 0xf0f0f0c08000000
def goal_m_161 : Nat := 0xe8e00000
def goal_m_672 : Nat := 0x55004400400000
def goal_m_674 : Nat := 0xff00ec00e00000
def goal_m_659 : Nat := 0x30002000200000
def goal_m_719 : Nat := 0xf0f0f0e0e0e00000
def goal_m_713 : Nat := 0x3030302020200000
def goal_m_701 : Nat := 0xff00ff00e8000000
def goal_m_647 : Nat := 0xffff0000e8e00000
def goal_m_242 : Nat := 0xe8e00000
def goal_m_665 : Nat := 0xf000e000e00000
def goal_m_620 : Nat := 0xff000000e8000000
def goal_m_215 : Nat := 0xe8000000
def goal_m_722 : Nat := 0x3333332020200000
def goal_m_663 : Nat := 0x50004000400000
def goal_m_726 : Nat := 0x5555554440400000
def goal_m_717 : Nat := 0x5050504040400000
def goal_m_668 : Nat := 0x33002000200000
def goal_m_728 : Nat := 0xffffffece8e00000

namespace S_m_709
def pairsG : List (Nat × Nat) := [(25, 27), (19, 27), (11, 27), (3, 35), (9, 41), (11, 43), (17, 49), (19, 51), (25, 57), (33, 35), (33, 41), (33, 49)]
def r1sG : List Nat := [25, 19, 11, 3, 9, 11, 17, 19, 25, 33, 33, 33]
def r2sG : List Nat := [27, 27, 27, 35, 41, 43, 49, 51, 57, 35, 41, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27569951417115, 36331550481187, 36331449424681, 36365674945329]
def xsM : List Nat := roots_709.map (nrmU false dom_709 1)
def goalM : Nat := nrmU false dom_709 1 goal_m_709
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2b9a4c9b1df16cd8
  | 5, 0 => 0x1df16cd8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a000a000a00000000000808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2344288d04
  | 5, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000000000000001c30000000000000135000000000000000000000000000000ae
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff800000000000009c70000000000000537000000000000053000000000000002af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU false dom_709 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU false dom_709 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0000000a00, 8)], [(0x8000800080008, 6)], [(0x8000800080008, 6), (0xa0000000a00, 8)], [(0x80800000808, 14), (0xa0000000a00, 8)], [(0x80800000808, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_709 == dom_709) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU false dom_709 goalM k ys) : RunU false dom_709 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU false dom_709 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU false dom_709 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU false pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunU false dom_709 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU false dom_709 roots_709 goal_m_709 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_709 goal_m_709 := by
    have h0 : isConstB dom_709 goal_m_709 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 1) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_m_709
theorem low_m_709 : LowerU false dom_709 roots_709 goal_m_709 6 := S_m_709.noCircuit

namespace S_m_134
def pairsG : List (Nat × Nat) := [(26, 27), (25, 27), (25, 29), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [26, 25, 25, 26, 28, 28]
def r2sG : List Nat := [27, 27, 29, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [28695148240155]
def xsM : List Nat := roots_134.map (nrmU false dom_134 24)
def goalM : Nat := nrmU false dom_134 24 goal_m_134
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd23c904f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000090000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000002b0000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU false dom_134 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU false dom_134 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc000000, 2)], [(0x22000000, 1)], [(0x22000000, 1), (0xc000000, 2)], [(0xa000000, 3), (0xc000000, 2)], [(0xa000000, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_134 == dom_134) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU false dom_134 goalM k ys) : RunU false dom_134 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU false dom_134 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  let cz := ori xsM; scrU false dom_134 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU false pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunU false dom_134 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := runU_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU false dom_134 roots_134 goal_m_134 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_134 goal_m_134 := by
    have h0 : isConstB dom_134 goal_m_134 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 24) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_m_134
theorem low_m_134 : LowerU false dom_134 roots_134 goal_m_134 4 := S_m_134.noCircuit

def isoMv_m_667 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0xcccc0000cccc, 14), (0xa0a0a0a0a0a0a0a, 3), (0xf0f0f0f0, 28), (0xffff0000ffff, 16)]
theorem low_m_667 : LowerU false dom_667 roots_667 goal_m_667 4 :=
  lower_isoU isoMv_m_667 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_673 : LowerU false dom_673 roots_673 goal_m_673 5 :=
  lower_sliceU (r0 := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 33, 35)] (by decide +kernel) (by decide +kernel) low_m_667

def isoMv_m_721 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6)]
theorem low_m_721 : LowerU false dom_721 roots_721 goal_m_721 5 :=
  lower_isoU isoMv_m_721 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_673

namespace S_m_727
def pairsG : List (Nat × Nat) := [(25, 27), (17, 21), (19, 27), (5, 21), (3, 35), (5, 37), (7, 23), (7, 39), (9, 41), (11, 27), (11, 43), (13, 29), (13, 45), (15, 31), (15, 47), (17, 49), (19, 23), (19, 51), (25, 29), (25, 57), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [25, 17, 19, 5, 3, 5, 7, 7, 9, 11, 11, 13, 13, 15, 15, 17, 19, 19, 25, 25, 33, 33, 33, 33]
def r2sG : List Nat := [27, 21, 27, 21, 35, 37, 23, 39, 41, 27, 43, 29, 45, 31, 47, 49, 23, 51, 29, 57, 35, 37, 41, 49]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [20955702306069, 27569951417115, 36348730350371, 36348629292325, 36348730348837, 36348629293865]
def xsM : List Nat := roots_727.map (nrmU false dom_727 1)
def goalM : Nat := nrmU false dom_727 1 goal_m_727
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x82e9ca2a
  | 5, 0 => 0xd4e126dab55f5bde438efc1a1adad6f2
  | 6, 0 => 0xea2de0174d5068a6023335a900656c7a
  | 7, 0 => 0x7e4c0cbb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa0000aaaaaaaa88888888aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa0000aaaa0000aaaa000000000000aa00aa00aa00aa00a0a0a0a0a0a0a0a08888888888888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb6204
  | 5, 0, 0 => 0xb9521060b3210509741050964205
  | 6, 0, 0 => 0xb94210694321069842106a942106
  | 7, 0, 0 => 0x942105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff80070000000000f366d40000000000f0000000000000000fff0700000000000c7f0100000000000078e800000000000fe6d700000000000f8007000000000000000000000000000c7f0100000000000078e800000000000366d4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff0000000000fbf7f50000000000fad5b00000000000cfff4f0000000000ceff050000000000aff8ea00000000009feedf00000000008faa4f00000000008a800000000000004c7f0500000000002578ea00000000001366d5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def CN : Nat → Nat
  | 5 => 6
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xac9971d3abdf3b83830545877e4c0cbb6be93c2001068503
  | 6, 0 => 0xef58a56ede7e56ccc44f831985cf3edc7e98f8be7e4c0cbb4ff4e16b2b574f9a27ad228a234cf96714b186f50ebd6a1b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000001000003003
  | 6, 0 => 0x2000000000000000001001001000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU false dom_709 roots_709 6 s ws hint
  | 1 => checkCutEntryU false dom_721 roots_721 5 s ws hint
  | 2 => checkCutEntryU false dom_667 roots_667 4 s ws hint
  | 3 => checkCutEntryU false dom_673 roots_673 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU false dom_727 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_709 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_721 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_667 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_673 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU false dom_727 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x88008800880088, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_727 == dom_727) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU false dom_727 goalM k ys) : RunU false dom_727 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU false dom_727 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  let cz := ori xsM; scrU false dom_727 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU false pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunU false dom_727 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU false dom_727 roots_727 goal_m_727 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_727 goal_m_727 := by
    have h0 : isConstB dom_727 goal_m_727 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 1) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_m_727
theorem low_m_727 : LowerU false dom_727 roots_727 goal_m_727 8 := S_m_727.noCircuit

theorem low_m_710 : LowerU false dom_710 roots_710 goal_m_710 7 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 26, 27)] (by decide +kernel) (by decide +kernel) low_m_709

theorem low_m_161 : LowerU false dom_161 roots_161 goal_m_161 5 :=
  lower_sliceU (r0 := 16) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 19, 27)] (by decide +kernel) (by decide +kernel) low_m_134

def isoMv_m_672 : List (Nat × Nat) := [(0xaaaa0000aaaa, 15), (0x2222222222222222, 1), (0xf000f000f000f0, 4), (0xf0f0f0f0, 28), (0xffff0000ffff, 16)]
theorem low_m_672 : LowerU false dom_672 roots_672 goal_m_672 5 :=
  lower_isoU isoMv_m_672 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_161

namespace S_m_674
def pairsG : List (Nat × Nat) := [(20, 21), (20, 22), (17, 21), (5, 21), (2, 34), (3, 35), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 52), (32, 34), (32, 48), (33, 35), (33, 37), (33, 49), (36, 37), (36, 38), (36, 52)]
def r1sG : List Nat := [20, 20, 17, 5, 2, 3, 5, 6, 6, 7, 7, 16, 17, 18, 18, 19, 19, 20, 32, 32, 33, 33, 33, 36, 36, 36]
def r2sG : List Nat := [21, 22, 21, 21, 34, 35, 37, 22, 38, 23, 39, 48, 49, 22, 50, 23, 51, 52, 34, 48, 35, 37, 49, 37, 38, 52]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [20921342502165, 22072393015830, 36314287183394, 36314269488421, 39612822066469]
def xsM : List Nat := roots_674.map (nrmU false dom_674 0)
def goalM : Nat := nrmU false dom_674 0 goal_m_674
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x40fa3fc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc0000000000000003f80700000000038207cb000000000001e7b0000000000071966c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff5d7000000000024bfa8f0000000003a2a7cf000000000115e7b20000000000f1966d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def CN : Nat → Nat
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x480d9e1540fa3fc31512f4d1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU false dom_673 roots_673 5 s ws hint
  | 1 => checkCutEntryU false dom_672 roots_672 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU false dom_674 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_673 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_672 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU false dom_674 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_674 == dom_674) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU false dom_674 goalM k ys) : RunU false dom_674 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU false dom_674 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  let cz := ori xsM; scrU false dom_674 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU false pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunU false dom_674 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU false dom_674 roots_674 goal_m_674 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_674 goal_m_674 := by
    have h0 : isConstB dom_674 goal_m_674 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 0) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_m_674
theorem low_m_674 : LowerU false dom_674 roots_674 goal_m_674 7 := S_m_674.noCircuit

def isoMv_m_659 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xf0f00000f0f0, 12), (0xcccccccc, 30), (0xc0c0c0c0c0c0c0c, 2), (0xff00ff00ff00ff, 8)]
theorem low_m_659 : LowerU false dom_659 roots_659 goal_m_659 4 :=
  lower_isoU isoMv_m_659 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_719 : LowerU false dom_719 roots_719 goal_m_719 6 :=
  lower_sliceU (r0 := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 20, 22), (0xf000f000f000f000, 36, 44)] (by decide +kernel) (by decide +kernel) low_m_659

def isoMv_m_713 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a, 3), (0x2222222222222222, 1), (0xcc00cc00cc00cc, 6), (0x5555555555555555, 1), (0xff00ff00ff00ff, 8)]
theorem low_m_713 : LowerU false dom_713 roots_713 goal_m_713 5 :=
  lower_isoU isoMv_m_713 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_673

theorem low_m_701 : LowerU false dom_701 roots_701 goal_m_701 6 :=
  lower_sliceU (r0 := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 11, 27), (0xff00ff0000000000, 8, 40)] (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_647 : LowerU false dom_647 roots_647 goal_m_647 6 :=
  lower_sliceU (r0 := 16) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 19, 27), (0xffff000000000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_242 : LowerU false dom_242 roots_242 goal_m_242 6 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 19, 27), (0xffff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_665 : LowerU false dom_665 roots_665 goal_m_665 5 :=
  lower_sliceU (r0 := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 20, 22)] (by decide +kernel) (by decide +kernel) low_m_659

theorem low_m_620 : LowerU false dom_620 roots_620 goal_m_620 5 :=
  lower_sliceU (r0 := 24) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 24, 56)] (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_215 : LowerU false dom_215 roots_215 goal_m_215 5 :=
  lower_sliceU (r0 := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 11, 27)] (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_722 : LowerU false dom_722 roots_722 goal_m_722 6 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 17, 21), (0x3300330033003300, 32, 40)] (by decide +kernel) (by decide +kernel) low_m_659

def isoMv_m_663 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xf0f00000f0f0, 12), (0xcccccccc, 30), (0xc0c0c0c0c0c0c0c, 2), (0xff00ff00ff00ff, 8)]
theorem low_m_663 : LowerU false dom_663 roots_663 goal_m_663 4 :=
  lower_isoU isoMv_m_663 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_134

theorem low_m_726 : LowerU false dom_726 roots_726 goal_m_726 6 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 18, 22), (0x5500550055005500, 32, 40)] (by decide +kernel) (by decide +kernel) low_m_663

def isoMv_m_717 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6), (0x5555555555555555, 1), (0xff00ff00ff00ff, 8)]
theorem low_m_717 : LowerU false dom_717 roots_717 goal_m_717 5 :=
  lower_isoU isoMv_m_717 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_m_673

theorem low_m_668 : LowerU false dom_668 roots_668 goal_m_668 5 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 17, 21)] (by decide +kernel) (by decide +kernel) low_m_659

namespace S_m_728
def pairsG : List (Nat × Nat) := [(20, 21), (20, 22), (17, 21), (19, 27), (5, 21), (2, 34), (3, 35), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 40), (9, 41), (10, 42), (11, 27), (11, 43), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 52), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (32, 34), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (36, 37), (36, 38), (36, 44), (36, 52)]
def r1sG : List Nat := [20, 20, 17, 19, 5, 2, 3, 5, 6, 6, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 24, 25, 25, 25, 26, 26, 26, 28, 28, 28, 32, 32, 32, 33, 33, 33, 33, 36, 36, 36, 36]
def r2sG : List Nat := [21, 22, 21, 27, 21, 34, 35, 37, 22, 38, 23, 39, 40, 41, 42, 27, 43, 44, 29, 45, 30, 46, 31, 47, 48, 49, 22, 50, 23, 51, 52, 56, 27, 29, 57, 27, 30, 58, 29, 30, 60, 34, 40, 48, 35, 37, 41, 49, 37, 38, 44, 52]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [20955702240533, 30868351161622, 20955702240534, 28695147713819, 20955702241307, 20955752572955, 36348629226789, 36365741987120, 30868367611157, 20955399329058]
def xsM : List Nat := roots_728.map (nrmU false dom_728 0)
def goalM : Nat := nrmU false dom_728 0 goal_m_728
def NN : Nat → Nat
  | 5 => 4
  | 6 => 7
  | 7 => 22
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfbbb2bab9e91ab8f6305cc9a1d9ba4a9
  | 6, 0 => 0xf50a3172f35a08b5d8dd3c22c8b2244ebed094b75aa4a9a42186d724
  | 7, 0 => 0xeca90e7ce4f9f321d3e8baa9cd929e91c98fd526c562ed61c55e4b53c0510158bcf9d53eb3be2b4cb1e2a184ae734dc0a61a569c9d9581d1843bd4e464cfd240527e006544589a7f3ee7240b2dee76611ab9371104e022c0
  | 8, 0 => 0xe9d924fde922e7a0ac8aee3e96e487986a8c7a74598ce5cf4e7b1b4f4a1cdd6f2a64380b1a46d6100dc570920769550206e45a83
  | 9, 0 => 0xf458568b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff00ff00ff00fffffcfcfcfcfcfcfffff0f0fffff0f0fffff0f0f0f0f0f0ffffccccffffccccffffccccffff0000ffffccccccccccccffffa8a8a8a8a8a8ffff0000ffff0000ffff0000f0f00000ffff0000cccc0000ffff000000000000fff0fff0fff0fff0ffccffccffccffccffccffccff00ff00ff00ff00ff00ff00ff00ff00cc00cc00fcfcfcfcfcfcfcfcfcfcfcfcfcfc0000fcfcfcfcf0f0f0f0fcfc0000fcfc0000f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccc0000cccccccc00000000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaa8a8a8a8a8a8aaaaa0a0aaaaa0a0aaa0aaa0aaa0aaa0a8a8a8a8a8a8a8a8
  | 0, 1 => 0xffffffffffff0000ffffffffff00ff00fffffffffcfc0000fffffffff0f0f0f0ffffffffccccccccffffffffcccc0000ffffffff00000000ffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x85f5ca24068585d028968595d028068595d02836
  | 6, 0, 0 => 0x215d440a240785f5ce28915e17995d028579e15d028901e585740a24578595d038a15e15d034a2457
  | 7, 0, 0 => 0x85744a24569e15d038a245800085740a24160215d540a245700085740a20560238573ca24570008d740a1c5600085f5ca245602165740a24570215d02ca245700085740a240600085a40a245600085740c245600085740a24460215d640a24570008595d02856
  | 7, 0, 1 => 0x85751038a24580009d440a245600085c5d0245602285740a245700085740a242600085b40a1856
  | 8, 0, 0 => 0x215d0289185785740a24715e175740a245785751028915e785740a24578e15d028915e16d740a245785740e28915e485740a24578605d028915e15d340a245785749028915e685740a2457
  | 9, 0, 0 => 0x85740a2456
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 52
  | 8 => 46
  | 9 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff80fff000000f01f87cffcffb000f01fffffe0f9f000f01c040fe0f93000001fffff1cf6f000001ffff00000f000000383cf1cf680000000030cd8cd8000001ffff00000f000001c040000003000000383c0000080000000000000000000f01ffc0ffff93000001ffbcffff68000001ff80fff000000001ff80fff0000000003800f1c000000f01f87cffcffb000f01f87c00000b000f01c040fe0f93000001f87c00000b000f01c040fe0f93000000383cf1cf68000000383c0000080000000000000000000000383c0000080000f00732cdacdc0000f0073200000c0000000030cd8cd80000000732cc0c9c0000000700cdac900000000030cd8cd8
  | 0, 1 => 0xfffffff00000f000fffff80fff000000ffff87c00000b000fffc040fe0f93000ffe383cf1cf68000ffe383c000008000ffe0000000000000001fffffff00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccdffebfff008000fbbffffffcfff000fa9fffffe8f9f000fa9f6fffe0f97000a9bfffff5cf7f000a9bfffff5cf7f000a9bbdfff1cf6a0009b96ffbcd8cdd000889ffff54851f000889f6ff540517000889bdff50850a00088924eb000000000f65ffd4ffff9f000657ffbcffff6a000657ffa8fffa68000445ff80fff008000445bd80fbf008000f33fb7cffcfff000f33fb7cffcfff000f33f27cff4ff7000801fb7c54851f000f21d254fe0f97000212b93cf1cf6a000212b93cf1cf6a0002122028a14a60000000b93c50850a0001f04f32cdacdd0001f04f32cdacdd0001b04f32cd8cdd0001a04f32cc8c9d0001604f10cdac9d0001304b30cd8cdd
  | 0, 1 => 0xfffffffffffff000fffffebfffae8000fffffffffffff000ffff6ffff7ff7000fffbdfffbffea000fffbdfffbffea000fff24ebab7ae0000ccdfffffff51f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 62
  | 7 => 173
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5b18672210084b5e
  | 6, 0 => 0xfe63113bfd8adbe1fb32ae91fb00be8df8e11e78f61a9a90f581bf56f458568bf0a9241cdabd11edd3e8baa9cff41874c9039a97c48a573fb9018181b3e7685cb1e2a184aca0c529ab372873a91c66f5a4b461cea2843e1a9d4e8e2f9adbc2e791ab07f48f47f3b08e65499f8e371e678be991628515080c83b2fd457bd6fc6d786c7fea78658b2d77b8111777204b64750f2f4f698bd4da65bdd5d6650a045d62a085265a69f2e33b8367a13646caf42f04667f2ab504f92a31779f236f44d3236949e61e9012f71a9933331a200f5e148c5b7e1300f48310fcbb470bff02bd07a7286805771e6004e022c0028d0f4301e2e57801812815
  | 7, 0 => 0x603a29e7600d48e65f550bbf5f4803ee5e6b73605e03eea35ca8e1675ac4b62d5955429d588b67f057259bee5599fb4c55681169548aa09c527607165051e7824fba4a414eb8cb354aaec7424a370ba049acb9cc493ebe7c4562b20744be9f854395e4bb432b3f05429a623441d9695b41b4cbaf4196777b4021b2de39232b94361ceb8b3453f86f33b1b520313e53a830472ec12cd694d7299498f22816c56d279c555b26a343892657a4fa258bc213257608c025047e41233d73b322ab15332165b60d1fe5067d1731c61e153840171238103d11e134e9117c18b510df8b7f0e8fe3220e033a800ddb61450938a37e0802592a05ddf34e04c9e7ce0347f7e0
  | 7, 1 => 0xba28dc68b817c053b5038f40b36bbc8cacd7d2bdaa691ed8aa181feda9c40e1da8428749a8021eeea7727791a76c53cda7479165a71b0a21a43fa233a4229a4aa41a681ba20bbcb0a1b41554a163996aa101964e9e05e6dc9e0367959db96c5a9b47f4cc98c12838978547a493ea301393c98c9593b11ce9935a77e3913dafbd913ce70d8d2546a48d0b45ae89a3b25e87126648860ff536860426a984c9b3eb83118e7681c26cd981012cd2803150397da68b167d8e715078ea3844783f7f797674ebb67671b64a74a6210c748126d67434e53a71ffd52271ab5a71700b5cf46ffa4db66d53cf2b6d1644456c6851196a821bb0684592776564ef3e60d953e5
  | 7, 2 => 0xfbdb88acf8f0eff5f5e0484bf598e2c4f51b7ce8f458568bf1645d0def4588c4ef1e5c2dedc5c5eced423222ecf30f63e9dc58e6e934ed3ce8723778e4373d5de34680d8e3000a18e1d1a6c6d70602a0d666ef45d5e0a360d45b5d25d43a10aed1050147d0f8a989d0424b83cfc109b8cf7c6592cf77332ccefbc4c0cd0e0ca8c97cb381c883ac6bc739187cc571f4fcc4a0379dc4596f70c3926956c35cb276c34d2f3ec1a2965cbe82beb8bd64ca75ba945924
  | 8, 0 => 0xfb773688f458568bf2897b87eef89cc1e2eeba09dd4740b1b6a270ee9e304e778a5ad44878cb609d73b82c9d6d125cef5bb81c3356f555cd46c204063ecf6b572acd7265009bbff4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd0004010b
  | 6, 0 => 0xe00000007000000080510d2010008010200000007405002000000000600000003000000080510d201000411000000000b00000005000401010000000c00000007000000060000000500000006000000030000000b000000070000000d000000040550c2000000000b000c01010550c200000000030000000b4350c200
  | 6, 1 => 0xd00085100000000070000000f0008010100000007000000070000000000000007000000041550c2000000000500000002000000070510d200351052000510d20000000004000000070000000c2550c200000000060000000b35105200000000030000000c00040101000000070000000600000003
  | 7, 0 => 0x50000000c000000070000000b000000010010d1000000000100000006000000010000000100000002000000020000000b001051000000000b00000002000c9100000000040000000500000001000000030000000200000006000000000000000600109100000000070000000100000001000000050000000b00000001
  | 7, 1 => 0x10d10000000006000000020000000b000c1100000000070000000800000000000000070000000200000001000c110000081100001051000000000100000000000851000000000500000000000000050000000100000002000000020000000b0000000600000000000000000000000300000005000000070000000700000007
  | 7, 2 => 0x20008510000041100000000030000000500000006000000010004110000000000000000060000000100000005000000020000000900000002000c91000000000700101100000000030000000700000005000000050010d100000000080000000700000005000000010000000b00000000000c91000008110000109102
  | 7, 3 => 0x7001001000010d1010010c100000000030000000b00000003001051000000000300000000000000060000000700000001000000010000000400000006000000020000000600000009000c01000010d102000000020010c100001001000000000100000002000000010000000200000005000c41010000000700000006
  | 7, 4 => 0x100000001000000060010d100000c91020010910000000002000000050000000300000007000000010000000200000002000000020000000c00000000000000000000000700000009000411000000000200000009000000060000000600000005001051000010c1000000000000000002000000020000000200000003
  | 7, 5 => 0xc510000000000000000020000000000000006000000000000000200085100000000060000000b0000000a0000000200000000
  | 8, 0 => 0x2000000000000000000000000000000000000000100000001000000000000000000000000000000020000000200000000000000010000000200000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU false dom_727 roots_727 8 s ws hint
  | 1 => checkCutEntryU false dom_710 roots_710 7 s ws hint
  | 2 => checkCutEntryU false dom_674 roots_674 7 s ws hint
  | 3 => checkCutEntryU false dom_719 roots_719 6 s ws hint
  | 4 => checkCutEntryU false dom_713 roots_713 5 s ws hint
  | 5 => checkCutEntryU false dom_701 roots_701 6 s ws hint
  | 6 => checkCutEntryU false dom_647 roots_647 6 s ws hint
  | 7 => checkCutEntryU false dom_242 roots_242 6 s ws hint
  | 8 => checkCutEntryU false dom_665 roots_665 5 s ws hint
  | 9 => checkCutEntryU false dom_620 roots_620 5 s ws hint
  | 10 => checkCutEntryU false dom_215 roots_215 5 s ws hint
  | 11 => checkCutEntryU false dom_722 roots_722 6 s ws hint
  | 12 => checkCutEntryU false dom_161 roots_161 5 s ws hint
  | 13 => checkCutEntryU false dom_726 roots_726 6 s ws hint
  | 14 => checkCutEntryU false dom_717 roots_717 5 s ws hint
  | 15 => checkCutEntryU false dom_668 roots_668 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 32 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU false dom_728 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_727 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_710 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_674 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_719 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_713 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_701 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_647 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_242 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_665 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_620 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_215 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_722 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_161 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_726 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_717 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_m_668 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU false dom_728 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_728 == dom_728) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU false dom_728 goalM k ys) : RunU false dom_728 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU false dom_728 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU false dom_728 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU false pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunU false dom_728 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := runU_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU false dom_728 roots_728 goal_m_728 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_728 goal_m_728 := by
    have h0 : isConstB dom_728 goal_m_728 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 0) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_m_728
theorem low_m_728 : LowerU false dom_728 roots_728 goal_m_728 10 := S_m_728.noCircuit

def goal_n_709 : Nat := 0xa0a0a0808000000
def goal_n_134 : Nat := 0xe8000000
def goal_n_667 : Nat := 0x22002000200000
def goal_n_673 : Nat := 0xaa00a800a00000
def goal_n_721 : Nat := 0x2222222020200000
def goal_n_727 : Nat := 0xaaaaaaa8a8a00000
def goal_n_728 : Nat := 0xffffffece8e00000

namespace S_n_709
def pairsG : List (Nat × Nat) := [(25, 27), (19, 27), (11, 27), (3, 35), (9, 41), (11, 43), (17, 49), (19, 51), (25, 57), (33, 35), (33, 41), (33, 49)]
def r1sG : List Nat := [25, 19, 11, 3, 9, 11, 17, 19, 25, 33, 33, 33]
def r2sG : List Nat := [27, 27, 27, 35, 41, 43, 49, 51, 57, 35, 41, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_709.map (nrmU true dom_709 1)
def goalM : Nat := nrmU true dom_709 1 goal_n_709
def NN : Nat → Nat
  | 2 => 2
  | 3 => 11
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4d46aeed35934611
  | 3, 0 => 0x68221c7c4caec9d147a08295377b91ad28e01ad81df16cd8138050af111c0d660b5fa6e7050897f50396c7a9
  | 4, 0 => 0x98ebc42c515afdbb46e73bdb3df0c2482b9a4c9b1df16cd80f5ec408040a838b
  | 5, 0 => 0x1df16cd8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a00000a0a0a0a080808080a0a0a0a000000000a0a08080a0a08080a0a08080a0a00000a0a00000a0a00000a0a0000000000000a080a080a080a080a000a080a000a080a000a000a000a000a000a000000000008080808080808080808080808080000080800000808000008000a0008000a00080008000800080002020808020208080202020200000000020200000a0a00000200020002000200000a000a0a000a00000a0000000a000000000a0a0000080800000a0a0000000000000a0000000a00000000000a0a0000000000000a000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2af31e22a3
  | 3, 0, 0 => 0xc55ec4c45e44c562e48bc614d522f4c562f4c564f4c5a2f4c5e2d4c3ca24c45e84
  | 4, 0, 0 => 0xce2b17ae2b17a57158bc0b8ac5eb5c56307a83158bd3159c5eb8ac5e75
  | 5, 0, 0 => 0xc562f4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 19
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc30000000000000eae0000000000000e0000000000000001ef00000000000001c300000000000001c3000000000000000000000000000001bf000000000000013d0000000000000135000000000000000000000000000000ae0000000000000082000000000000008200000000000000340000000000000024000000000000016d0000000000000e0000000000000001c300000000000001110000000000000f3500000000000000c20000000000000e2c0000000000000e00000000000000003400000000000001c30000000000000135
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fff0000000000000ff80000000000000bef0000000000000bef00000000000009c700000000000009c000000000000007bf000000000000073f0000000000000537000000000000053000000000000002af00000000000002af0000000000000087000000000000043700000000000000270000000000000b680000000000000d50000000000000094700000000000005100000000000000acf00000000000008c000000000000006380000000000000638000000000000043000000000000000070000000000000007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_709 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_709 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0000000a00, 8)], [(0x8000800080008, 6)], [(0x8000800080008, 6), (0xa0000000a00, 8)], [(0x80800000808, 14), (0xa0000000a00, 8)], [(0x80800000808, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_709 == dom_709) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_709 goalM k ys) : RunU true dom_709 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_709 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU true dom_709 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunU true dom_709 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_709 roots_709 goal_n_709 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_709 goal_n_709 := by
    have h0 : isConstB dom_709 goal_n_709 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 1) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_n_709
theorem low_n_709 : LowerU true dom_709 roots_709 goal_n_709 6 := S_n_709.noCircuit

namespace S_n_134
def pairsG : List (Nat × Nat) := [(26, 27), (25, 27), (25, 29), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [26, 25, 25, 26, 28, 28]
def r2sG : List Nat := [27, 27, 29, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_134.map (nrmU true dom_134 24)
def goalM : Nat := nrmU true dom_134 24 goal_n_134
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd23c904f
  | 3, 0 => 0xd23c904f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000000000000000090000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c000000000000002b0000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_134 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_134 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc000000, 2)], [(0x22000000, 1)], [(0x22000000, 1), (0xc000000, 2)], [(0xa000000, 3), (0xc000000, 2)], [(0xa000000, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_134 == dom_134) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_134 goalM k ys) : RunU true dom_134 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_134 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  let cz := ori xsM; scrU true dom_134 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunU true dom_134 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := runU_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_134 roots_134 goal_n_134 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_134 goal_n_134 := by
    have h0 : isConstB dom_134 goal_n_134 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 24) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_n_134
theorem low_n_134 : LowerU true dom_134 roots_134 goal_n_134 4 := S_n_134.noCircuit

def isoMv_n_667 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0xcccc0000cccc, 14), (0xa0a0a0a0a0a0a0a, 3), (0xf0f0f0f0, 28), (0xffff0000ffff, 16)]
theorem low_n_667 : LowerU true dom_667 roots_667 goal_n_667 4 :=
  lower_isoU isoMv_n_667 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_134

theorem low_n_673 : LowerU true dom_673 roots_673 goal_n_673 5 :=
  lower_sliceU (r0 := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 33, 35)] (by decide +kernel) (by decide +kernel) low_n_667

def isoMv_n_721 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6)]
theorem low_n_721 : LowerU true dom_721 roots_721 goal_n_721 5 :=
  lower_isoU isoMv_n_721 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_673

namespace S_n_727
def pairsG : List (Nat × Nat) := [(25, 27), (17, 21), (19, 27), (5, 21), (3, 35), (5, 37), (7, 23), (7, 39), (9, 41), (11, 27), (11, 43), (13, 29), (13, 45), (15, 31), (15, 47), (17, 49), (19, 23), (19, 51), (25, 29), (25, 57), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [25, 17, 19, 5, 3, 5, 7, 7, 9, 11, 11, 13, 13, 15, 15, 17, 19, 19, 25, 25, 33, 33, 33, 33]
def r2sG : List Nat := [27, 21, 27, 21, 35, 37, 23, 39, 41, 27, 43, 29, 45, 31, 47, 49, 23, 51, 29, 57, 35, 37, 41, 49]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_727.map (nrmU true dom_727 1)
def goalM : Nat := nrmU true dom_727 1 goal_n_727
def NN : Nat → Nat
  | 2 => 1
  | 3 => 20
  | 4 => 50
  | 5 => 48
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x95ece1fb
  | 3, 0 => 0xc86ba3d7aa1aa4e89460c4e887a302f662bd80165e468b255c25438b5536f935511bd9334a998e7b482cb989425f883737edb9f22dddeec32a57529418c1322b0a525fb6090d6d87063a06ed0163400c
  | 4, 0 => 0xf42c4226ed2805fdcfdec6bab48d0efcb46425ceae0d1913a4f97ebd99544cd496f96aaf953311ca950c17e28be770a183916ae782e9ca2a74706d7e72ca5bc070a027ac6d54f8c068879d8062d8fb73605cb09f593bef4c51ee26154b6bdb5d451df72443b19994420bb1b03900190e384580a433ece50e326814113010f9642f5033252f0d9deb26ea6e49206ee258206dafb319937f0d1911c506162e0e2711cf73a50ba0a1eb0b24ac980a22aa3509dfba6908c52c2d0809f84d07db18dd075cd43c0249a03c
  | 5, 0 => 0xf1be82ebe9df32dde1eee9cedd42fba5dd2b6952d4e126daca019603c6c15056c5c90f5dbe5d0255b55f5bde92d242538630cc238546e4e683b861dc803a5f967c05a03672d0e2fb6c246d2b61b605b7600d2f775e4545045e1fc2a75ca2d1b7596bc33f58c008dd562745c6496004be45fe25db457c929b438efc1a3eae3ea23e2f42503b3abde139d265f039826b4234bf31f030ce9bcd3012ea6e2c88a1c428e68e0926fbbb7d2569267f1b2bc7021adad6f214588c3a129358050ffa4a36
  | 6, 0 => 0xf0a96c08ea2de0176eb87c7c5cde07744d5068a611cc6da7023335a900656c7a
  | 7, 0 => 0x7e4c0cbb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888000088880000aaaa00002222222222220000222222222200220022222222000000002222002222220000222200002222000022220000000000000a0a0a0a0a0a0a000a0a0a0a0a0a00000a0a000a0a0a00000a000a000a000000020202020202000000aa00aa00aa008800aa00aa00aa000000aa00aa0000000000aa000000aa0000008800aa00880088000a000a000a00000000aaaaaaaa00000000aaaa0000aa000000aaaa000000000000aa00aa00aa0000008888888888880000888888880000000022220000000000000a0a0a0a000000000a000a000a00000000aa00aa000000000000aaaa888800000000aaaa00000000000000aa0000
  | 0, 1 => 0xaaaaaaaaaa00aa00aaaaaaaa88888888aaaaaaaa22220000aaaaaaaa00aa0000aaaaaaaa00000000aaaaaaa0aaa0aaa0aaaaaaa0a0a0a0a0aaaaaa8888888888aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaaa0000000000aaaaa8a8a8a8a8a8aaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa888888888888aaaa2222aaaa0000aaaa00aaaaaa0000aaaa0000aaaa0000aaaa0000aa000000aaaa000000000000aa22aa00aa22aa00aa00aaaaaa00aa00aa00aa00aaaaaa00aa00aa00aa00aa00aa00aa00aa000000a2a2a0a0a0a0a0a0a0a0a0a0a0a0a0a088aa888888aa888888aa8888888888888888aaaa000000008888888888aa88888888888888888888
  | 0, 2 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x101d343
  | 3, 0, 0 => 0x80cd01144a80603480a1005480d19a8466a100c45080b0c480d99a0476b898d480e5420476e9a2e4508060544a80609462a128c44e9500c45094607480d98a54
  | 3, 0, 1 => 0x80cd408480cd00444a8088c480cd41f4
  | 4, 0, 0 => 0x509500c14b0142540315dae4058a2c05895009576b941f2caed72540395dae509902bc5c95010580c56284aaed7282c4d602c4e9502b35ca100a576b92a024aedc2e5095603b66a102c066b94205
  | 4, 0, 1 => 0x80ed5a540aed7253e455db35ca042bb5095201580cd62840b0162840595db150940abb5c94e91576cd72008aed42540315db15c944aae509500c576c142532b01db64a815db75a9502bb5ca129a5
  | 4, 0, 2 => 0x76e572840a0142540311fb55c9502c06aa12a05509500c02aedb315c955dae5080bac05895011576b942546aed9a8400556284a80628080cd420476b942542aa12a240055db362b942bb5ca10155
  | 4, 0, 3 => 0x1dae40588abb68cd7285
  | 5, 0, 0 => 0x76d97284a81972c509500a680ed6284a81803b5ca129c580b96284a819dae52a12a0682ed7284a819dae54a12a0676b942540019fbb5ca129c676b96a84a819f3b5ca129b600ed9ae5081403b5ca1016576d972c4a819dae509501e6
  | 5, 0, 1 => 0xed72b4a815daf5ca12a0676b942540099da84a8050167aed7284a819dae4a8080f600ed725404557284a80501676c942540059dae5095011680b94254005a03b509500f676d57284a819da84a80c81600edb2e4a81603b5c9d2a06
  | 5, 0, 2 => 0x7ced92e50959db35cb1420676b9425406180284a80501580ed4254029a03b64a12a0680ed72540459dae509520f676c97284a659dac5095001601016284a815dae58a1288676b942544819dae5095006676b9425402da03b5ca10166
  | 6, 0, 0 => 0x76b94254029a03b5ca12a0676b942540059dae509500f676b96284a819dae509501b676dd7284a819f3b5ca12a06
  | 7, 0, 0 => 0x3b5ca12a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000400000000000f80070000000000fc80030000000000fc19010000000000f000000000000000fc800300000000000c800300000000000000000000000000ff87070000000000ff80070000000000ff800700000000000c00010000000000fc80030000000000f380d60000000000f380060000000000f0000000000000000380060000000000f300d40000000000f380060000000000ff80070000000000f07f000000000000f0000000000000000c7f0100000000000366d400000000000300040000000000f000000000000000ff800700000000000c07010000000000f3800600000000000fe6d700000000000f80070000000000038006
  | 0, 1 => 0xfc7f010000000000f366d40000000000fc80030000000000f380060000000000f0000000000000000c7fe900000000000078e800000000000366d400000000000fff0700000000000c7f0100000000000000000000000000037efc00000000000078e800000000000fe6d700000000000366d40000000000ff80070000000000ff800700000000000f800700000000000c0001000000000000000000000000000cff030000000000fc7f0100000000000fff0700000000000c7f0100000000000c000100000000000078e800000000000078e8000000000003e6d600000000000366d40000000000f00000000000000003e6d600000000000366d4
  | 0, 2 => 0xffff070000000000ff8007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1366d50000000000072a4f0000000000ec992a0000000000ec99200000000000e891200000000000ac882a00000000008c880a00000000008880000000000000da87150000000000da871500000000009a821500000000004807050000000000c881000000000000b380fa0000000000b380fa0000000000b280b0000000000083804a00000000003300f000000000009280100000000000757fff00000000007055b000000000007055b00000000000447f0500000000001166d500000000001166d500000000006011200000000000500715000000000040070500000000003100fa0000000000052a4f0000000000052a4f000000000001004a
  | 0, 1 => 0xfeffb50000000000fbf7f50000000000feddba0000000000fbd5fa0000000000fad5b00000000000efffef0000000000effdea0000000000dbf7d50000000000cfff4f0000000000ceff050000000000cad5000000000000bffeff0000000000aff8ea00000000009feedf00000000009be6d50000000000efbb6f0000000000bfaaff00000000008faa4f00000000008eaa0500000000008a80000000000000ccff0f00000000007c7fb500000000004d7f4f00000000004c7f0500000000004c7f050000000000adf8ea00000000002578ea000000000093e6df000000000093e6d500000000007255b000000000001366df00000000001366d5
  | 0, 2 => 0xffffff0000000000ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 3 => 7
  | 4 => 67
  | 5 => 139
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe2203dc4b4d9faff82e9ca2a630556e94b0cdc31449cb88b30860c58
  | 4, 0 => 0xdd42fba5da18c003d9086dedd785a412c3cde668b7c7e6c9b5ac47e1b55f5bdeac9971d3abdf3b83a1d31c7393bcf7328e22181f8bb2f16f8a08aa2786d9cef4830545877e4c0cbb7433204f72ff4cd16db88c4a6c13746c6be93c206a912aaa6674d12464e2a37d64bb3669642acfab5f664a6c5e1fc2a75b4653165a4db39d593bf9015441be6853b44a395256d8fc5191b5a450d74a2350993bc64ee52b814bdf2913438efc1a40ca4fa03fa74ed439cf574531fe8fed3158593a311d7fcd2ac90fbc280209971f8fdf871c5189b61bccdf8b1b5a9c37195ad973165254dd14cbd9f0130307db0db5fd86071879e50476f5d2023aa67601068503005f9a0e
  | 4, 1 => 0xe2f28aa6dedd9b30dd8fe7a8
  | 5, 0 => 0x3e8d320b3dae90dd3c87eccc3c2d42cc3b9cf7d73a181696397761bf392e4f8936ba796432c2665f315b28cf310c7be5303d734c301808642e6e3def2c36f9742b574f9a2afde5bd2983c4a327ad228a26dabc2126c3d02e2597041c255378372463982a22e3a49621f9b6ef210485811f8fdf871cb0660b1beab9ed1b776c371acb4f2719ea8ca5187b5c75181cc37617c10edf1697aaf8161d9d2a160a965d157c42a815094e1114cbd9f0122caf3a121959aa11cc6da711a4b12e0fa141de0d81ee310b4faacc0970e7220860c3040856165606dc1e8305170857050b76e504da7a5c023335a9021b65b901e537130106850300b2587d00656c7a0016808c
  | 5, 1 => 0xd1b8b135cd6cb17cccc28b3bcc68ac07c9496602c8b340dcc5ed2016c492371cc3cde668c1a8a8f1bd09fe84b2fe1b80ae2a3a9bac9971d3abdf3b83ab38e5f2a62013229c68029a9849e5eb961567a19011e92e8fda47318e22181f8dc56b0386e793be86e2e4be831fe4c2830545877eaae8017e4c0cbb7c5e69d67c0d688a7a95a5827591dc9974955e7072513c266f05687f6eb87c7c6cb0168f6ca269646c7812426c13746c6be93c206b965c556af9dc4366a4a5176626dd73645826ec60e95c015d2af3775cde077456f60a41544ead24542e5a1552b5747351dba02c515c1efb5070f07d5068f6484d9d54a94d5068a64c50e8ad461daa22414df7dc
  | 5, 2 => 0xf6dbd88bf28aff15f0a96c08ede14f75eab179d8ea2de017e518d4b1e3d035dbe231af73e13b40fcde71300d
  | 6, 0 => 0xfa450a17ef58a56eec01fbf1e768d443de7e56ccc44f83198e23134f85cf3edc7e98f8be7e4c0cbb72ff107b4ff4e16b318a8e25315b28cf301808642b574f9a27ad228a234cf9671ecdad8214b186f510d4d6480ebd6a1b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x153324c830054cc9320c0000324c820054cc9320c0153324c8300000c932080153324c8300
  | 4, 0 => 0xcb32880000044872000005232480000044c8200000000000040000000003000113208000000000000000c932080000144c8200000002144040000000003000123148000000000003000c93208000000000000000000000040000000002000c330880000048c52000000030c40c00000811030009131080000044c82000000000000000148c9200000000000040000000003000c932080000000000000005030480000140c9200
  | 4, 1 => 0xcb32880000148c92000000000000400000000020001332080000048c5200000c932080000324c8200000c130080000000000000001121c80000144832000008320880000148c9200000c932080000000c31030001032480000000000000000000000c00000c3103000000000040014c832000008521080000044c82000001121c8000024cc42000000021440400048c92000005230480000148c9200000513208000004cc8200
  | 4, 2 => 0x324c8200000000000000032cca200
  | 5, 0 => 0x400000851000000000000000000c11000000032440000000000000000000000800000000010000000000c00000000010000000000000000871000000030c40000000c31000000000000800000000030000000000400000c91000000032840000000cb1000000000000000000000010000000000400000000000000000000000000851000000000000400000c91000000000000c00000c1100000003044000000081100
  | 5, 1 => 0xc00000811000000000000400000000000000020440000000000010000000000400000c51000000000000400000000030000031840000000000010000000000400000821000000020c40000000c91000000020040000000000000000030c40000000c01000000000000c00000000020000031c40000000000010000000000c00000811030000032040000000000000000000000400000000010000000000000000c9100
  | 5, 2 => 0x400000c91000000021c40000000c91000000032840000000ca1000000000000800000cb1000000000000c00000000030000000000c00000c31000000000000c00000811000000032440000000811000000000000800000871000000021c40000000000030000000000800000000010000020c40000000000000000031c40400000000000000020c40000000c81000000032040000000c3103000000000040000000001
  | 5, 3 => 0x800000000030000000000800000cb1000000032040000000ca1000000032440000000000030000000000400000c11000000032c40000000000000000000000c00000000010000000000000000000000000000000000000c81000000000000400000000020000030c40000000ca1000000000000400000c31000000000000c00000000010000000000800000000010000030440000000000000000030440000000cb100
  | 5, 4 => 0xca1000000032c40000000cb1000000000000c00000ca100000003244000000000002000003204000000000002000000000000000000000
  | 6, 0 => 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000c0000000003000000000040000000001000000000040000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_709 roots_709 6 s ws hint
  | 1 => checkCutEntryU true dom_721 roots_721 5 s ws hint
  | 2 => checkCutEntryU true dom_667 roots_667 4 s ws hint
  | 3 => checkCutEntryU true dom_673 roots_673 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 42 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_727 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_709 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_721 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_667 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_673 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_727 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x88008800880088, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_727 == dom_727) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_727 goalM k ys) : RunU true dom_727 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_727 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 20 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 20 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 z4_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
  let cz := ori xsM; scrU true dom_727 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunU true dom_727 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_727 roots_727 goal_n_727 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_727 goal_n_727 := by
    have h0 : isConstB dom_727 goal_n_727 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 1) (by decide +kernel) (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := RunU.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := coversPU_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_n_727
theorem low_n_727 : LowerU true dom_727 roots_727 goal_n_727 8 := S_n_727.noCircuit

theorem low_n_728 : LowerU true dom_728 roots_728 goal_n_728 9 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 20, 21)] (by decide +kernel) (by decide +kernel) low_n_727

theorem hT6 : ∀ r : Fin 64, (18446743991717199872 : ℕ).testBit r.val = (18446743991717199872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower6 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743991717199872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuitU (fun x : Fin 6 → Bool => (18446743991717199872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 18446743991717199872 10 hT6
    (fun p bank hr ha => Nat.le_trans (by decide : 10 ≤ 10) (low_m_728 p bank hr ha))
    (fun p bank hr ha => Nat.le_trans (by decide : 9 ≤ 9) (low_n_728 p bank hr ha))

namespace Restrict
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

def absorbVal (op : GateOp) : Bool :=
  match op with
  | .or => true
  | _ => false

theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) :
    hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v rest ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v with
      | inl c => simp only [hasConst, ih hr, Bool.or_true]
      | inr idx => simp only [hasConst, ih hr]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g)
    (hm : m.getD u (.inl false) = .inl (absorbVal g.op)) :
    ∃ b : Bool, (stepGate n (gs', m) g).2 = m ++ [.inl b] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    simp only [hop, absorbVal] at hm
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hc : hasConst false (g.inputs.map (fun v => m.getD v (.inl false))) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    simp only [hop, absorbVal] at hm
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hc : hasConst true (g.inputs.map (fun v => m.getD v (.inl false))) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    simp only [hop, absorbVal] at hm
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨true, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]; rfl⟩

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hu : u < acc.2.length) (hm : acc.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) acc).2.getD u (.inl false) = .inl b := by
  induction gs generalizing acc with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n acc g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hu, hm]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).2.length = acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n acc g
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (stepGate n acc g), hv]
    simp; omega

theorem wires_eq_of_unused2 (i j : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g ∧ j ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ i → k ≠ j → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → k ≠ j → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g ∧ j ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 ∧ j ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hki hkj
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hki hkj
      · rfl
      · rfl

theorem split_first_used (i : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, i ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, i ∉ usedInputs g0) ∧ i ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hi : i ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hi⟩
    · have hr : ∃ g0 ∈ rest, i ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, h0⟩
        rcases List.mem_cons.1 hg0 with rfl | hm
        · exact absurd h0 hi
        · exact ⟨g0, hm, h0⟩
      rcases ih hr with ⟨pre, g1, post, hsplit, hpre, hg1⟩
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hm
      · exact hi
      · exact hpre g0 hm

theorem foldl_wires_len (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp; omega

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 : ∀ x : Fin n → Bool,
          SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i false x)))
            (C.gates.foldl (stepGate n) ([], initMap n i.val false)).1
            (C.gates.foldl (stepGate n) ([], initMap n i.val false)).2 := fun x =>
        foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
          (List.ofFn (insertBit i false x)) [] (initMap n i.val false) (initMap_simInv n i false x)
      have hmi0 : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin0 := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false)
        i.val false (by simp [initMap]; omega) hmi0
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1), Circuit.eval, (hsim0 x1).2.2.2 C.output, heq_out, hfin0]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2), Circuit.eval, (hsim0 x2).2.2.2 C.output, heq_out, hfin0]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  rcases split_first_used i.val C.gates hused with ⟨pre, g, post, hsplit, hpre_un, hg_in⟩
  set c := absorbVal g.op
  have hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c
    · exact hnc0
    · exact hnc1
  have hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c
    · exact hsub0
    · exact hsub1
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := fun x => by
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hgs_pre : ∀ g0 ∈ pre, ValidGateOp g0 := fun g0 h0 =>
      hgs g0 (by rw [hsplit]; exact List.mem_append_left _ h0)
    have hgs_g : ValidGateOp g := hgs g (by rw [hsplit]; simp)
    have hgs_post : ∀ g0 ∈ post, ValidGateOp g0 := fun g0 h0 =>
      hgs g0 (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h0))
    set a_pre := pre.foldl (stepGate n) ([], initMap n i.val c) with ha_pre_def
    set a_g := stepGate n a_pre g with ha_g_def
    have hres_eq : res = post.foldl (stepGate n) a_g := by
      rw [hres_def, hsplit, List.foldl_append, List.foldl_cons]
    have ha_pre_len : a_pre.1.length ≤ pre.length := by
      have h := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [ha_pre_def] using h
    have ha_pre_mlen : a_pre.2.length = n + 1 + pre.length := by
      have h := foldl_stepGate_map_len n pre ([], initMap n i.val c)
      simpa [ha_pre_def, initMap] using h
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
    have hmi_pre : a_pre.2.getD i.val (.inl false) = .inl c :=
      foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
    have ha_g_len : a_g.1.length = a_pre.1.length := by
      have h := stepGate_drops_of_const_in n a_pre.1 a_pre.2 g hgs_g i.val hg_in c hmi_pre
      simpa [ha_g_def, Prod.mk.eta] using h
    obtain ⟨b_g, hbg⟩ := stepGate_const_out n a_pre.1 a_pre.2 g hgs_g i.val hg_in hmi_pre
    have ha_g_m : a_g.2 = a_pre.2 ++ [.inl b_g] := by
      simpa [ha_g_def, Prod.mk.eta] using hbg
    set u_g := a_pre.2.length
    have hmi_g : a_g.2.getD i.val (.inl false) = .inl c := by
      rw [ha_g_m, getD_of_lt_append _ _ _ i.val (by omega), hmi_pre]
    have hmu_g : a_g.2.getD u_g (.inl false) = .inl b_g := by
      rw [ha_g_m, list_getD_append_right]
      simp [u_g]
    have hdrop2 : res.1.length + 2 ≤ C.gates.length := by
      by_cases h2 : ∃ g' ∈ post, i.val ∈ usedInputs g'
      · have hd := foldl_stepGate_drops n post hgs_post i.val c a_g.1 a_g.2
          (by rw [ha_g_m]; simp; omega) hmi_g h2
        rw [← Prod.mk.eta (p := a_g), ← hres_eq] at hd
        dsimp only at hd
        have hclen : C.gates.length = pre.length + 1 + post.length := by
          rw [hsplit]; simp; omega
        omega
      · push Not at h2
        have hu_used : ∃ g' ∈ post, u_g ∈ usedInputs g' := by
          by_contra hno_u
          push Not at hno_u
          have hout_ne_i : C.output ≠ i.val := by
            intro heq
            have hfin := foldl_stepGate_preserves_const n post a_g i.val c (by rw [ha_g_m]; simp; omega) hmi_g
            rw [← hres_eq, ← heq, hout] at hfin
            cases hfin
          have hout_ne_u : C.output ≠ u_g := by
            intro heq
            have hfin := foldl_stepGate_preserves_const n post a_g u_g b_g (by rw [ha_g_m]; simp [u_g]) hmu_g
            rw [← hres_eq, ← heq, hout] at hfin
            cases hfin
          rcases hdep with ⟨x0, hne⟩
          let stepW := fun (w0 : List Bool) (g0 : Gate) =>
            w0 ++ [g0.op.eval (g0.inputs.map fun u => w0.getD u false)]
          let w1_pre := pre.foldl stepW (List.ofFn (insertBit i false x0))
          let w2_pre := pre.foldl stepW (List.ofFn (insertBit i true x0))
          have hw1_len : w1_pre.length = u_g := by
            have h := foldl_wires_len pre (List.ofFn (insertBit i false x0))
            simpa [w1_pre, stepW, u_g, ha_pre_mlen] using h
          have hw2_len : w2_pre.length = u_g := by
            have h := foldl_wires_len pre (List.ofFn (insertBit i true x0))
            simpa [w2_pre, stepW, u_g, ha_pre_mlen] using h
          have heq_pre : ∀ k, k ≠ i.val → w1_pre.getD k false = w2_pre.getD k false :=
            wires_eq_of_unused i.val pre hpre_un
              (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
              (by simp) (by simp; omega) (by
                intro k hk
                by_cases hkn : k < n + 1
                · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
                  simp only [List.getElem_ofFn, insertBit, hk, dite_false]
                · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
          have heq_after : ∀ k, k ≠ i.val → k ≠ u_g →
              (stepW w1_pre g).getD k false = (stepW w2_pre g).getD k false := by
            intro k hki hku
            dsimp only [stepW]
            rw [list_getD_append_right, list_getD_append_right, hw1_len, hw2_len]
            by_cases hlt : k < u_g
            · simp only [hlt, ↓reduceIte]; exact heq_pre k hki
            · simp only [hlt, hku, ↓reduceIte]
          have hpost_un : ∀ g0 ∈ post, i.val ∉ usedInputs g0 ∧ u_g ∉ usedInputs g0 :=
            fun g0 h0 => ⟨h2 g0 h0, hno_u g0 h0⟩
          have heq_fin := wires_eq_of_unused2 i.val u_g post hpost_un
            (stepW w1_pre g) (stepW w2_pre g) (by simp [stepW, hw1_len, hw2_len]) heq_after
          have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) := by
            have h1 : C.wires (List.ofFn (insertBit i false x0)) = post.foldl stepW (stepW w1_pre g) := by
              simp only [Circuit.wires, hsplit, List.foldl_append, List.foldl_cons, w1_pre, stepW]
            have h2w : C.wires (List.ofFn (insertBit i true x0)) = post.foldl stepW (stepW w2_pre g) := by
              simp only [Circuit.wires, hsplit, List.foldl_append, List.foldl_cons, w2_pre, stepW]
            unfold Circuit.eval
            rw [h1, h2w]
            exact heq_fin C.output hout_ne_i hout_ne_u
          rw [hev, hev] at hsame_ev
          exact hne hsame_ev
        have hd := foldl_stepGate_drops n post hgs_post u_g b_g a_g.1 a_g.2
          (by rw [ha_g_m]; simp [u_g]) hmu_g hu_used
        rw [← Prod.mk.eta (p := a_g), ← hres_eq] at hd
        dsimp only at hd
        have hclen : C.gates.length = pre.length + 1 + post.length := by
          rw [hsplit]; simp; omega
        omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega
end Restrict

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938050864816000666534150144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446743991717199872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem f_0_eq : (fun x : Fin 6 → Bool => f_0 (Restrict.insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x; revert x; decide +kernel

theorem low_1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 f_1 t → 10 ≤ t := lower6
theorem low_0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 f_0 t → 11 ≤ t :=
  Restrict.size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 6 => (34 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (21 : ℕ).testBit k.val), by decide⟩
    10 (by rw [f_0_eq]; exact low_1)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f_0 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_111526__k11_aux

theorem PEqualNP.Outside.V_meta_111526__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938050864816000666534150144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938050864816000666534150144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111526__k11_aux.upper, PEqualNP.Outside.V_meta_111526__k11_aux.low_0⟩
