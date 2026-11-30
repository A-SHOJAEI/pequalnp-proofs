import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92558_aux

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

def scrU (_u : Bool) (_dm _y _s : Nat) (_pool : List Nat) (_zs : List Nat) : Bool := false

theorem scrU_no {u : Bool} {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (_h : RunU u dm y s zs) : scrU u dm y s pool zs = false := rfl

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


theorem lower_to_table2_notU (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (wit : Circuit) (hwm : Monotone2 wit) (hws : wit.size ≤ lb)
    (hwe : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = f x)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hnot : LowerU true mask64 xs64 T (lb - 1)) :
    ∀ t : ℕ, HasCircuitSize 6 f t →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ t ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x := by
  rintro t ⟨C, hfan, hsz, hev⟩
  by_cases hno : ∀ g ∈ C.gates, isNotGate g = false
  · refine ⟨C, fun g hg => ?_, hsz, hev⟩
    have h1 := hfan g hg
    have h2 := hno g hg
    rcases h1 with ⟨ho, hl⟩
    refine ⟨?_, hl⟩
    cases hgop : g.op <;> simp [isNotGate, hgop] at ho h2 ⊢
  · have hout : (execN C.gates xs64).getD C.output 0 &&& mask64 = T &&& mask64 := by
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
    push Not at hno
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
    exact ⟨wit, hwm, by omega, hwe⟩


def dom_53 : Nat := 0xff00
def roots_53 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0]
def dom_71 : Nat := 0xf0f0
def roots_71 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0]
def dom_77 : Nat := 0xcccc
def roots_77 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_79 : Nat := 0xaaaa
def roots_79 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_80 : Nat := 0xffff
def roots_80 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_161 : Nat := 0xffff0000
def roots_161 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_187 : Nat := 0xaa00aa
def roots_187 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_188 : Nat := 0xff00ff
def roots_188 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_215 : Nat := 0xff00ff00
def roots_215 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_223 : Nat := 0xa0a0a0a
def roots_223 : List Nat := [xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_224 : Nat := 0xf0f0f0f
def roots_224 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_233 : Nat := 0xf0f0f0f0
def roots_233 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_235 : Nat := 0x22222222
def roots_235 : List Nat := [xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_236 : Nat := 0x33333333
def roots_236 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_239 : Nat := 0xcccccccc
def roots_239 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_241 : Nat := 0xaaaaaaaa
def roots_241 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_242 : Nat := 0xffffffff
def roots_242 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_323 : Nat := 0xffff00000000
def roots_323 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_402 : Nat := 0x5555000000000000
def roots_402 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_404 : Nat := 0xffff000000000000
def roots_404 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_431 : Nat := 0xff00ff00000000
def roots_431 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_456 : Nat := 0x5500550000000000
def roots_456 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_458 : Nat := 0xff00ff0000000000
def roots_458 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_467 : Nat := 0xf0f0f0f00000000
def roots_467 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_476 : Nat := 0xf0f0f0f000000000
def roots_476 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_479 : Nat := 0x3333333300000000
def roots_479 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_482 : Nat := 0xcccccccc00000000
def roots_482 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_483 : Nat := 0x5555555500000000
def roots_483 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_485 : Nat := 0xffffffff00000000
def roots_485 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_512 : Nat := 0xff000000ff
def roots_512 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 5 0]
def dom_539 : Nat := 0xff000000ff00
def roots_539 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 5 0]
def dom_566 : Nat := 0xffff0000ffff
def roots_566 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 5 0]
def dom_593 : Nat := 0xff000000ff0000
def roots_593 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 5 0]
def dom_618 : Nat := 0x5500000055000000
def roots_618 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 5 0]
def dom_620 : Nat := 0xff000000ff000000
def roots_620 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 5 0]
def dom_647 : Nat := 0xffff0000ffff0000
def roots_647 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 5 0]
def dom_656 : Nat := 0xf000f000f000f
def roots_656 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_665 : Nat := 0xf000f000f000f0
def roots_665 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_668 : Nat := 0x33003300330033
def roots_668 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_671 : Nat := 0xcc00cc00cc00cc
def roots_671 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_673 : Nat := 0xaa00aa00aa00aa
def roots_673 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_674 : Nat := 0xff00ff00ff00ff
def roots_674 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_683 : Nat := 0xf000f000f000f00
def roots_683 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_695 : Nat := 0x3300330033003300
def roots_695 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_699 : Nat := 0x5500550055005500
def roots_699 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_701 : Nat := 0xff00ff00ff00ff00
def roots_701 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_710 : Nat := 0xf0f0f0f0f0f0f0f
def roots_710 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_719 : Nat := 0xf0f0f0f0f0f0f0f0
def roots_719 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_722 : Nat := 0x3333333333333333
def roots_722 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_725 : Nat := 0xcccccccccccccccc
def roots_725 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0, xs64.getD 5 0]
def dom_728 : Nat := mask64
def roots_728 : List Nat := xs64

def goal_n_161 : Nat := 0xeaa80000
def goal_n_695 : Nat := 0x3200220022002000
def goal_n_683 : Nat := 0xe000a000a000800
def goal_n_53 : Nat := 0xe800
def goal_n_456 : Nat := 0x5400400000000000
def goal_n_699 : Nat := 0x5400400040004000
def goal_n_402 : Nat := 0x5440000000000000
def goal_n_404 : Nat := 0xfeea000000000000
def goal_n_620 : Nat := 0xfe000000ea000000
def goal_n_215 : Nat := 0xea00e800
def goal_n_539 : Nat := 0xea000000e800
def goal_n_618 : Nat := 0x5400000040000000
def goal_n_458 : Nat := 0xfe00ea0000000000
def goal_n_701 : Nat := 0xfe00ea00ea00e800
def goal_n_719 : Nat := 0xf0e0e0a0e0a0e080
def goal_n_235 : Nat := 0x22202000
def goal_n_223 : Nat := 0xa080800
def goal_n_79 : Nat := 0xa880
def goal_n_187 : Nat := 0xa80080
def goal_n_241 : Nat := 0xaaa8a880
def goal_n_673 : Nat := 0xaa00a800a80080
def goal_n_431 : Nat := 0xea00a800000000
def goal_n_593 : Nat := 0xea000000a80000
def goal_n_671 : Nat := 0xc8008800880080
def goal_n_665 : Nat := 0xe000a000a00080
def goal_n_188 : Nat := 0xa80080
def goal_n_668 : Nat := 0x22002000200000
def goal_n_656 : Nat := 0xa000800080000
def goal_n_512 : Nat := 0xa800000080
def goal_n_674 : Nat := 0xea00a800a80080
def goal_n_722 : Nat := 0x3222222022202000
def goal_n_725 : Nat := 0xccc8c888c888c880
def goal_n_710 : Nat := 0xe0a0a080a080800
def goal_n_77 : Nat := 0xc880
def goal_n_71 : Nat := 0xe080
def goal_n_80 : Nat := 0xe880
def goal_n_236 : Nat := 0x22202000
def goal_n_224 : Nat := 0xa080800
def goal_n_239 : Nat := 0xc888c880
def goal_n_233 : Nat := 0xe0a0e080
def goal_n_242 : Nat := 0xeaa8e880
def goal_n_566 : Nat := 0xeaa80000e880
def goal_n_483 : Nat := 0x5440400000000000
def goal_n_479 : Nat := 0x3222222000000000
def goal_n_323 : Nat := 0xeaa800000000
def goal_n_467 : Nat := 0xe0a0a0800000000
def goal_n_482 : Nat := 0xccc8c88800000000
def goal_n_476 : Nat := 0xf0e0e0a000000000
def goal_n_485 : Nat := 0xfeeaeaa800000000
def goal_n_647 : Nat := 0xfeea0000eaa80000
def goal_n_728 : Nat := 0xfeeaeaa8eaa8e880

namespace S_n_161
def pairsG : List (Nat × Nat) := [(18, 19), (17, 19), (17, 21), (17, 25), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [18, 17, 17, 17, 20, 22, 22, 24, 26, 26, 28, 28]
def r2sG : List Nat := [19, 19, 21, 25, 21, 23, 30, 25, 27, 30, 29, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_161.map (nrmU true dom_161 16)
def goalM : Nat := nrmU true dom_161 16 goal_n_161
def NN : Nat → Nat
  | 2 => 2
  | 3 => 11
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1f3637ac11fc211c
  | 3, 0 => 0xb725b3b456e3c3503a957b332935c42226ee6dcc1e804cbe1457f58210ba9b4e099c157b09440d56084c9c99
  | 4, 0 => 0xea544520b725b3b4a7a6060a97b97c4572f1bd8f4d9dc230424a8e1b1d3bca10
  | 5, 0 => 0xb725b3b4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000ffaa000000000000ff88000000000000ff00000000000000fcfc000000000000fafa000000000000fa00000000000000f0f0000000000000f000000000000000cfcc000000000000cccc000000000000cc0c000000000000cc00000000000000aaaa000000000000a0a000000000000088880000000000005f000000000000005a5a000000000000550000000000000033cc00000000000033000000000000000f0a0000000000000a0a00000000000000cc00000000000000aa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2ae39c5653
  | 3, 0, 0 => 0xac5cb4acdca4ac5eb4c41cb4ac5ab48b9684ab96348b8c04945cb48ac814b45cb4
  | 4, 0, 0 => 0xbd62e5a82b172d2b48b96b58b98b5ac5cb4ad62e5996b172c4b58b9615
  | 5, 0, 0 => 0xac5cb4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 19
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f8e0000000000000f800000000000000f800000000000000f710000000000000c7e0000000000000c000000000000000c700000000000000c0000000000000003e1000000000000036100000000000003010000000000000300000000000000000e000000000000000000000000000000000000000000000f800000000000000c7e0000000000000f800000000000000ce10000000000000c80000000000000038e000000000000000e0000000000000061000000000000000e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000fff0000000000000feb0000000000000fc80000000000000f770000000000000fff0000000000000fc80000000000000e740000000000000e400000000000000beb0000000000000b630000000000000b430000000000000b4000000000000005bf000000000000043400000000000001230000000000000bc80000000000000bcb0000000000000a4000000000000004ab0000000000000488000000000000018b000000000000018b00000000000000230000000000000037
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_161 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_161 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf00000, 4)], [(0xc0c0000, 2)], [(0xc0c0000, 2), (0xf00000, 4)], [(0xcc0000, 6), (0xf00000, 4)], [(0xcc0000, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_161 == dom_161) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_161 goalM k ys) : RunU true dom_161 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_161 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  let cz := ori xsM; scrU true dom_161 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunU true dom_161 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_161 roots_161 goal_n_161 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_161 goal_n_161 := by
    have h0 : isConstB dom_161 goal_n_161 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 16) (by decide +kernel) (by decide +kernel) hnc hr ha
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
end S_n_161
theorem low_n_161 : LowerU true dom_161 roots_161 goal_n_161 6 := S_n_161.noCircuit

def isoMv_n_695 : List (Nat × Nat) := [(0xcccc0000cccc, 14), (0xc0c0c0c0c0c0c0c, 2), (0xff00ff00, 24), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_695 : LowerU true dom_695 roots_695 goal_n_695 6 :=
  lower_isoU isoMv_n_695 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_683 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xff00ff00, 24), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_683 : LowerU true dom_683 roots_683 goal_n_683 6 :=
  lower_isoU isoMv_n_683 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

namespace S_n_53
def pairsG : List (Nat × Nat) := [(10, 11), (9, 11), (9, 13), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [10, 9, 9, 10, 12, 12]
def r2sG : List Nat := [11, 11, 13, 14, 13, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_53.map (nrmU true dom_53 8)
def goalM : Nat := nrmU true dom_53 8 goal_n_53
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3335fcd5
  | 3, 0 => 0x3335fcd5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000cc00000000000000aa00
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
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_53 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_53 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc00, 2)], [(0x2200, 1)], [(0x2200, 1), (0xc00, 2)], [(0xa00, 3), (0xc00, 2)], [(0xa00, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_53 goalM k ys) : RunU true dom_53 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_53 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  let cz := ori xsM; scrU true dom_53 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunU true dom_53 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := runU_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_53 roots_53 goal_n_53 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_n_53 := by
    have h0 : isConstB dom_53 goal_n_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 8) (by decide +kernel) (by decide +kernel) hnc hr ha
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
end S_n_53
theorem low_n_53 : LowerU true dom_53 roots_53 goal_n_53 4 := S_n_53.noCircuit

def isoMv_n_456 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12), (0xff00ff00ff00ff, 8), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_456 : LowerU true dom_456 roots_456 goal_n_456 4 :=
  lower_isoU isoMv_n_456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

theorem low_n_699 : LowerU true dom_699 roots_699 goal_n_699 5 :=
  lower_sliceU (r0 := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_n_456

def isoMv_n_402 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xff00ff00ff00ff, 8), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_402 : LowerU true dom_402 roots_402 goal_n_402 4 :=
  lower_isoU isoMv_n_402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

theorem low_n_404 : LowerU true dom_404 roots_404 goal_n_404 5 :=
  lower_sliceU (r0 := 48) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 48, 49)] (by decide +kernel) (by decide +kernel) low_n_402

def isoMv_n_620 : List (Nat × Nat) := [(0xff000000ff00, 8), (0xff00ff00, 24)]
theorem low_n_620 : LowerU true dom_620 roots_620 goal_n_620 5 :=
  lower_isoU isoMv_n_620 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_404

theorem low_n_215 : LowerU true dom_215 roots_215 goal_n_215 5 :=
  lower_sliceU (r0 := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_n_53

def isoMv_n_539 : List (Nat × Nat) := [(0xffff0000, 16)]
theorem low_n_539 : LowerU true dom_539 roots_539 goal_n_539 5 :=
  lower_isoU isoMv_n_539 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_215

def isoMv_n_618 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12), (0xf0f0f0f0, 28), (0xff00ff00ff00ff, 8), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_618 : LowerU true dom_618 roots_618 goal_n_618 4 :=
  lower_isoU isoMv_n_618 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

def isoMv_n_458 : List (Nat × Nat) := [(0xff000000ff00, 8)]
theorem low_n_458 : LowerU true dom_458 roots_458 goal_n_458 5 :=
  lower_isoU isoMv_n_458 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_404

namespace S_n_701
def pairsG : List (Nat × Nat) := [(10, 11), (9, 11), (9, 13), (9, 25), (9, 41), (10, 14), (12, 13), (12, 14), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 9, 9, 9, 9, 10, 12, 12, 24, 26, 26, 26, 28, 28, 28, 40, 42, 42, 42, 44, 44, 44, 56, 56, 56]
def r2sG : List Nat := [11, 11, 13, 25, 41, 14, 13, 14, 25, 27, 30, 58, 29, 30, 60, 41, 43, 46, 58, 45, 46, 60, 57, 58, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_701.map (nrmU true dom_701 8)
def goalM : Nat := nrmU true dom_701 8 goal_n_701
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 73
  | 6 => 51
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8281fea3
  | 4, 0 => 0xed9c3ed0ecac02e3bd041d86a91e3c8f8ebdea6f844623d77df0cf4d7839115f682724ab60ae8b182bd7921c27e77e331e2c04e51a704163
  | 5, 0 => 0xa900cedda6693f06a085ddfb9eac9ce09bc4feed9babdea58dd1b28a8c4672bf8c45b8948b5f57b88274c6f77dc9765a7d7d67617b2e4723784c5b7477d08ef072767ea46e6fdfa46c109c996263302b5b3675614e7c77c04d1a295b4b8a44414aa358dc4a4af23b48878c6e4883fc64484aeaef46618703462d908b4327d2a441e795f141cee3893f2fbb7c3e72d0b039af71bf373a483c35766900321c018d30ab60d72e5e8ac42d9e10b52c4b82532694500324a56d911fc780201dc488f51cd8847719f5a94119e3398f18ca63b4172bb421154a478c1501bf3e118a31020f6cc8f5089d39d1088c1726074b412705552a0e05551554043e90d10041cb3f
  | 5, 1 => 0xda7cb7cfc951fa17c7394485c5f21dfcc085bfe3be0930daaf78d1a9aa39b723a98d4267
  | 6, 0 => 0xdd9bf3bcd83c39f2d3b3fb59d0c87863ca089106c727e426c400012caee4cadd8f75abca8eccb13c8e0c372d7eee3c317c78cee27c2753e77a77d1256a6ed0a663ec071a63de4a696391dab45f2a89d35ee3fe825c6b3cda56bb97d24be441924a61642d4795da933f5e71913e84c4073d5fdbc336540fe0354531303538a654342221d133b65bea30f4d2fc2ecc63522964051f2469565b1ef279f51d5c7abd1d5120e61d1fcade1d00d9081cc7383f108130d81042ae71100e886a09fb68df0758d54306fabe8104225d25
  | 7, 0 => 0xf9434bf6dce6f55ac45a2d92ac52680a98d5257e72290db367c6fbbb59aa087d2b429a652a76b77e27960a9e10e087bc05639d42
  | 8, 0 => 0xf9434bf6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x320032003000300030003200300032000f000f000c000c000f000f000a000a000f000f00000000000f000e000e000e000f000c000f000c000f000a000f000a000e000e000e000e000e000e000c000c000c000c000f000c000b000b000a000a000a000a000a000a0005000500000000000300fc000300fc0003000300000000000300020003000200030000000300000002000200020002000000ff00ff0000000000ff000000aa000000ff00000000000000fe000000fe000000fc00fc00fc000000fc000000fc000000fa00fa00fa000000aa000000aa0000000000ff00aa0000000000ff00000000000000fe00fe0000000000fc00fc0000000000aa00aa00
  | 0, 1 => 0xf000f000f000f000ef00ee00ef00ee00ee00ee00ee00ee00ee00ee00cc00cc00ee00cc00ee00cc00e000e000ee00ee00cf00cf00cc00cc00cf00cc00cf00cc00cc00ee00cc00ee00cc00cc00cc00cc00af00aa00af00aa00aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a800a800a800a800570000005700000056005600560056005500ff000000000055005500aa00aa005500550000000000550050005000500055000000ff00000055000000550000005400fc005400fc0054005400540054004500450044004400330033000000000033003000330030003300300030003000330022002200220033000000330000003200320032003200
  | 0, 2 => 0xff00cc00ff00cc00ff00cc00f000c000ff00cc00cc00cc00ff00aa00ff00aa00ff00aa00ff000000ff00aa00aa00aa00ff00aa0000000000ff00a800ff00a800ff000000ff00fc00ff000000ff000000ff000000aa000000ff00000003000000ff00000000000000fe00fe00fe00fe00fe00fe00fc00fc00fe000000fe000000fc00ff00fc00fc00fc00ff0000000000fc00fc00fe00fe00fc00fc00fc00fc00fc00fc00a800a800fc00fc000000fc00fc00fc0000000000fc005400fc005400fa00fa00fa00fa00fa00fa00f000f000fa000000fa000000f300f300f200f200f300f300f000f000f200f200f200f200f000ff00f000f000f000fa00f000fa00
  | 0, 3 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0003000000ff00ff0000000000ff00fc00fc00fc00ff00fa00fa00fa00ff00f000ff00f000ff00f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa6d121d4
  | 4, 0, 0 => 0x1fb6682412cc7ed9a0c5c8fdb3422ba9fb6682172566880bad07ed9a025cafdb340eb92b36686972567ed97ae4a0d9a175ad31fb65ab92b38685d72566890eae1a6d9a1d5
  | 5, 0, 0 => 0xc95a8bf78d1b2569901b346c959fb6683dab527ed9a026c959fb66859b2567ee9b346c959fb66879b2567ed9a146ad3a63f6cd1b2567ef9b346c95a93f6881b2568cd9a1f6c97ab3f6cd1b25698fdea76c95a93f6c9db25dacfdeb46
  | 5, 0, 1 => 0xc959fb66821b3e1a6fdb346c94263f6cd1b260ad31b346c959fbd70d1b3e0acfdb346c95a23f6cd1b2567ed9a286c95a6476cc5b55398fdb346c96e63f6cd1b2567ed9a266c95a7bf6cd1b464acd9a196c959b34365db256a2fdb346
  | 5, 0, 2 => 0xc941fbd6cd1b35686fdb346c931fb6682db25690fdb346acfdb344a71b4d692fdb3460001fb6683132569919b346c931fb668a9ab4c7ed960060192b4c8ef5725798fdb346c959fb6688db2d698fdb346c94dfb66891b256991deb46
  | 5, 0, 3 => 0xc96ab3f7ad9b25696fdb346c959fbd6881b2568ef5b176c959fb66855ab3f6cd08016c97263f6cc9b24c7ed9a3060002b3f6cb5325498fdb346c95663f6cd1b25694fdb346ad31fb66809b256991da206c98ab3f6cd1b2567ed9a066
  | 5, 0, 4 => 0x3252a0fdb346c98eb3f6cd1b2567ed9a2b6c959fb66889b2569afdb346c95a93f6cc5b2567ed938d6c96263f6cd1a63f6cd05036
  | 6, 0, 0 => 0x192b3f78d9a3000192b3f76d14068ad4dfb668c034567ed9a256c95a63f6cd18b800159fb668114064ad09fb668d92b477ed9a2170192e3f6cd10b00c959fb76cd1b2568efdb3440f92b478afdb3470001fb668281ae4b95a63f6cd1f256a4fdeb668e032567ed9a206
  | 6, 0, 1 => 0xc95a63f6cd14b800166b3f6cd14000acfdb345ca032567ed9ab46c95a63f6cd00380c959fbd6c4d8000cd59fb666ba725698fdb3470192b3f6cd0c300c95a0bf6cd18064acfdcb668d92b477ed9a1270192b4c7ef5a300c95a93f6cd1b256a71dfb668e000647ed94855
  | 6, 0, 2 => 0x192d567ed9a36ac95a63f6cd1f256a731fb668e032567ed9a276c95a6497ed9a3e8c97eb3f6cd1c000d54dfb668a00064b6fdb345c95a63f6cd06be4ad31fb66829f25698fdb3402e032567ed9a246c95a63f6cd073e4ad31fb668cdc064bb59fb668d92b4c7ed9a277
  | 6, 0, 3 => 0xc95a3bf7ad9b2568efdeb668f92b5298fdb347
  | 7, 0, 0 => 0x64acfdb345c959fb66829b2567ed9a336c959fb66801b25698fdb346c959fb6684db25cacfdb346c959fb668b1b25facfdb346d592b3f6cd1b256a6fdb346c959fb66885b2568efdb346
  | 8, 0, 0 => 0x64acfdb345
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3870c000000000003870de0000000001c78e210000000001c7801e0000000001c780000000000001c70e3f0000000001c70f210000000001c00f1e0000000000070e3f0000000000070e210000000000070f210000000001c0801e000000000000001e0000000001c780000000000001ff01e10000000001c080000000000001c0011e0000000001c00100000000000000001e00000000003fff0000000000003f801e00000000003f800000000000003f00ff00000000003f7ee100000000003f00e100000000003870de000000000000001e0000000000007f1e0000000000007f000000000000007eff0000000000007ee1000000000000001e
  | 0, 1 => 0x3870c00000000001c70f3f0000000000070e3f0000000000070e210000000000070e210000000000000e3f0000000001c78e210000000001c70f210000000000070e3f0000000000070e210000000001c00f1e000000000000001e0000000000000000000000000000000000000000000000000000000001c07f0000000000003f7eff0000000001ff80000000000001ff801e0000000001ff80000000000001f870c00000000001c07f000000000001c07f0000000000003f7ee100000000003f7ee10000000001c78e210000000001f880000000000001f871c00000000001f870c00000000001c0001e0000000001c0710000000000003870de
  | 0, 2 => 0x1c77f210000000001c770000000000001c70e210000000001c07f1e0000000001c07f000000000001c0001e0000000001c000000000000001c07f000000000001c07fe10000000001c07f000000000001c000000000000001c001000000000001c0000000000000003f7eff00000000003f7ee10000000000007e0000000000003ffee100000000003f800000000000003f7eff00000000003f7ee100000000003f000000000000003f00e100000000003f000000000000003f7ee100000000003870de00000000003870c000000000000070000000000001f8f0de0000000001f8f0c000000000003870de00000000003ff0c000000000003870de
  | 0, 3 => 0x1ffff000000000001fffee10000000001fff0c00000000001ff8e210000000001ff801e0000000001ff81000000000001ff80000000000001ff7ee10000000001f870de0000000001f87fc00000000001f870c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x168d054000000000128d0540000000000c58a130000000000c58b1b0000000000c588100000000000c58b1b0000000000c50b0b0000000000c58b1b0000000000c58b1b0000000000c58a130000000000850b0b000000000041831b000000000041831b000000000084080000000000005b01ef000000000040801000000000004081180000000000400108000000000040811800000000001bb71800000000001b805700000000001b801000000000001b80f700000000001b36e700000000001b00e700000000001bb7ff0000000000098057000000000000374f000000000000370800000000000037ef00000000000036e7000000000000134f
  | 0, 1 => 0x13a74e40000000000dfbfff0000000000dfbfff0000000000dfaeb30000000000d73fab00000000001a37ef0000000000d7aeb30000000000d72fab00000000009faef70000000000972ea30000000000cd9b5f000000000049935f0000000000498010000000000040130800000000000912470000000001e46d080000000001f6edb80000000001bfc8100000000001b65b4f0000000001b648000000000001b66ca00000000001a47f080000000001a46c000000000001bf6ce70000000001b66ca00000000000962ca0000000000168c010000000000168514c0000000001685044000000000168d15c0000000001605108000000000168d15c
  | 0, 2 => 0x1f77fab0000000001f77ca00000000001f76ea30000000001edff5f0000000001edff180000000001eddb5f0000000001edc8100000000001ed7f4f0000000001e47fef0000000001e47f080000000001e45b080000000001e449080000000001e448000000000001ffffff0000000001fffef70000000001e47f080000000001bffef70000000001bfc8100000000001bf7fef0000000001bf7ee70000000001bf5a470000000001bf48e70000000001bf48000000000001b67ea000000000017bf7ff00000000017bf4f4000000000160770800000000017af5fc00000000017af4f400000000017af5fc00000000013bf4f400000000013bf4f7
  | 0, 3 => 0x1ffff180000000001fffef70000000001fffcf40000000001ffeeb30000000001ffdb5f0000000001ffc9180000000001ffc8100000000001ff7ee70000000001ffffff0000000001fe7fec0000000001fe7ce4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 107 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 107 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 107 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 107 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 3 => 5
  | 4 => 132
  | 5 => 685
  | 6 => 446
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe4af21aba85f8f1c6933ffe3398c1a86346c8baa
  | 4, 0 => 0x2d7ba7292c00cea92bfa31372b158f252af7049b2a8a4ea629c400302966bf6b291755fb28b4421d287926a628533ecc2773c87c26c1b42326153f67250dd3752376d5f52347a7e522f13c06220c73da20e9018d2069f133201d4b9e1ff2c60b1f8ddbd51ec2fe0b1d6c98bd1cf7012c1cca03a71991794f195a7d61192f907e191b6cd318c879fa1833dba5175c01f21751baa6173bce8117275699144630e11309f14411d750a711cbde8b11c79ccf114ac17e1037757b0f999f7d0dade3df0d19e0d30cb3df1b0b546a790aa7dd9b0a59af8a09fe9fee08f3fced08ce6fbf08a5550c083b21ed07e754b803c4ed260170e7e000ff2721008526f10058aac5
  | 4, 1 => 0xd2fd8c80bbb7b87cb8b2d452b1bba72baae687c4aae3e276aa60bdb2a7316cc7a31c4d03a1f951b59f9de1f49de440159a4c85f591c1a81c90054db98f0ec9998c47e14f8a70641a84acd4d383e4fc6d7e8542a37b74fc027afdd50a799ee3d1797957807885136275a518be7503c88472d3c83e6dd210b06caf5b466c69dc176739d1c6634726ac61e258e360c1b8ff5ced3cbd5a5987bc56405c7155e337975598bdf85525d9cb53fb8fd151b83a285184f18b4f7efef94e9dc83e4d0ea9844b23ccef471f1be546eee30e449c1a4344127da23d73f66a3cbc16e43a912dda396af76e390c03433868ec2337d5699a378cfd582fe781502facdc3c2d7d0825
  | 4, 2 => 0xfe486731f9434bf6eb024d31e75c397e
  | 5, 0 => 0x8cde932089d8312087d387a085a508e08393a3b080c612507ba270907b272f9079d558a0778a8d90755adaa07424945073d6684072c249e0708a87c06fc094b06f1f8ea06ec2bb906ccea1706aba7670668ae97064e9855060fae250604581d05c197c005702d0c05639d420546ff040528c2c0051566c6050ab2150507bc9504e86e7604a1690a049733af047798c4046356100454822e0452d4c304225d2503ee371e03d309d603cbfc6d03bd7efc03baceae037bdccf033ed24602b2a36d02a256e8023ae13601fabde601a29db5019c51f70197d95001827b750131880601103594010743a5010455fc00ec6a9d00a3d5580073d5f800489abc00045e73
  | 5, 1 => 0x10b81b441089635010850a5a104fe72f102b7c1e10123c580ff4833e0fcb06990fa9be440f7463920f5afb6d0f52f1550f4490b90ecc93270ebe23e30eab8bf00e9fbdfe0e54d34c0e256df60e0c5cf50e0474390dec43480de713340d997ab00d9525fa0d6057e70d1a27de0d19e0d30d07ae830d0405ee0cc22af00cb75abf0c7b249e0c6e5aed0c66db560c5fbd0e0c5f27400c51d34f0c448fb80c11b1340bc0f2270bbecfb10bbbd4560b783bdb0b638be80b5dd3650b1500780ad77aa60ab38e5b0a84bfd20a2a9af80a1dd4aa0a182fd20a09818d09ea42de09c789dd09bb5a0e09ba603409a9e62109a81b120974efe1092c2b5408f3fced08e30638
  | 5, 2 => 0x1b63fa351b3864df1b146cea1ae698951ae4d98d1aa226c51a9a815d1a2e220b19bdd0b019952f19198fa910196838561942a166193a321f1906728f18d8f15f18c06cc318516ad4183db0d2177c2fcc176770bb171bbb441676ffde1674ca77161bba2b1617e4ca15b8a90215ab89fb15a35311157a899b15743a13154c6f6615144e3914f6231414dd320114d496b014bf090d148ccfa014625955145e494f143b4fe8141f455e13fa52ad13e43b0613d5ec2b139dcf40137a8881133dedaf12bf33bf12b35e2812a33b0b12911e3c1273eda31257877e124dadf212227fec121aa33a11f31a9611c7b75211b065c01135ac171111e88e10e087bc10c949f3
  | 5, 3 => 0x24fd364424de2c762471b167246431f7244ca1cf24206baf23f4e16723ea9b2d23ba56fe237a6acd236dab832367b2a123014b2022e366e922e02dd822dddc28227850872270b5f1225be63b22391af9221c987c2211dc3d22096e6622032b8f21febdf721dc62dc21dc16b021640ffd211fed8c211406b920ff6d3520fc4b0720753d8e2059a35a20362e612032f3961fb975e41f8ddbd51f7f63bc1f4374361f20d8831ecdad251e60922b1e529b0b1dfb2fb41df341b11ddce4331dcf96c41dcf8ed51dbda9f41d32c6dd1d1fcade1d081f781cab2ebb1c89c5ed1c77cecf1c67e15b1c445b471c0a4e891bc750c81bbf00ca1bb0133b1badc63f1b8747cb
  | 5, 4 => 0x30bdd2bf30b1d47630a31767308cd33230500bd52fdc64ff2f7e0ad02f7415d52f43d98a2ef8924c2e9243db2e464daf2e14118a2dba9f9d2db16fd72daaeb452d90e2552d7d66ab2d2146682ce57f982cbf26922cb86ff52c5563812bf129662bea447d2b8b040d2b6cc7dd2b429a652b04a5032ac748e72aad4c3e2a5695e72a4386a82a3e79bb2a0ba38c29fae01e29d45df029afba0b298ab3002971723228bad64828b3edf0287c0926285e27e92844d0cb280582ec27d9f2c727d35a3127cf0b2e27c484b7279ea00e277b98b2273284fe271cc4b026cc114826aa06202696067d262d337e25eca7e925a9cffc257a5dc3256f3bf8253962d725322b76
  | 5, 5 => 0x3e555bfe3d9103743d2c40413cfa30db3ce18bb33cbd5fe73c66b4773bd34c6c3bb7f3b23bb2b14b3ba9dd803b9afb183b381eeb3b328ac33b1e54243ad3d5df3a9d41933a1ae7b239df4e2139db027c399059ff398e8b86398e46573966bc1939581de938b67537386ad2b037ff1f0137b6a4e0379facf5373e0e0537294ae836d81720368eeeb4366bffc436692aef3666d2a236540fe03636611b35c1e01a34d8889834c9797f34860363347f94573443da4e3443aa1b342221d133eb9dc333889cae334c459e33016d0a329b816a327ddd23327cc4bc325882ab32511ad23219d5f231f24e1731c466dc31bc9b323196f67e3151f97331357c0c30efa9db
  | 5, 6 => 0x4c3f42df4c215f1a4c179d6e4be3a1404bcb7c104ba3df8e4b9a6c634b7026da4ad1cc104acb86e74a9742614a61642d4a429cba4a09b539499f3ec1499edbc648c33fbb4832b7de4805218e47b089f94774c44a476cc39d475e98b4475e347d46ebd4f346b8b16a469a096346908e0645d19221457fecb1456484ce454b538144763b58444ab41b4448e5de44413cbe4437c0c443afe126439de0254377280d43212358429a2141425de4f342457cb34191aa974131ae5c411b534140f0995a40d50d2f40c1f2704071d251406442ed404c965340215f99400ee63e3ffaef123fd1745b3fbb99113faa2b4a3f54d4a83f3a75033efbc50c3eb79b893e84c407
  | 5, 7 => 0x5eda5d0c5e8163d95e2a472c5dff9b165dcad27e5d41e19c5cf7a22d5cb1b9245c9e43a25c010d335bfe28d55be756895b647d0f5b31efd15b0a76335b0247c15ae9cfff5a92a4625a5d850b59e5cea259d0b53e594232ff592318c958d95e1b5850907d582f839557c511cc575c9a3056bb97d255f536f155393b655522767754619b8254527999535a8f62533ed95e52539f5a521258a85201607a51f1dd6751f1856b51a10eb95167c9e65137770c50dc5e4750d92536503bf8594f79b3c34f5ce2fc4f1b43924f0df3ea4f04f2714e7abfb24e4d98b24e4403ea4e1c17b34e17f8ac4d38c1e24d37142f4d1004094d0c5c1f4d09f0f94c7ec61f4c73f057
  | 5, 8 => 0x7ed4e4097e4d94e37e3a0fed7e17fe367de001407dcaa1357dad00e77d2a276d7bbfe37f7b7a80c47b74fc027b71948c7b6ce8037a77d12579ad739a779742c176810bd07638212475d048fa75c3df0575b205f674eb536473941c3873219bdb731acd91730a0d4972640f38724dcf0e72290db371ad8c687166e3a96fcd15fd6e67de6b6d98d48d6c8712656bead3ef6aac8a2b69f4dafb69a5a7be694371b26901b04f6811f3ce67ec8a3267c6fbbb6736a32e66bf9109665d06d26651dda96634ccb76625cd9865bb31436412ac4b640d714d63f9e98f637e3c0862e43d4b62b899ef61a54dec60d300dc5f95bb0f5f628d025f26d12b5ee3fe825ee0ef7d
  | 5, 9 => 0xa073775ba060e319a040045f9fcc98099f9de1f49f6e16d89eeb3d5e9e1bad659d95691b9c3857a69b509e029b182b3a9b0219ee9a9c1e4399e477bd997de06699285c1498ddfb3797d4679f9768383f9692b6849541b79a93d27b4e9187dafa91342398912085e3904d38338fbb5a728fa8c6308f8d00f28ed4c9698de1b9878d9ea8628d4a96688d1c6a328bf2dabd8bd4d0ab8b96d5118b83486d8b21d3008a9d9ad589d1cc1e899c376789961b6c88927a1887900a2a877492b3871bb46385708c19851d6f9c83f2342483e0d24383ded310837cb3c382f688c482e12a9c82aa7c2e82826853826d3dfb7fc9254c7f8ddf257f3d85b47f2fde297f145a97
  | 5, 10 => 0xfedb4b17fb763931f9434bf6f036eda6eda11aa1ea986bc6e8d7ecfae4c19972e074041ae05db0d8e019d7b4df5c62a9dded55fddd9bf3bcdd6573a5dc5ec5cadbdfbb04da37786bd9269735d412f265d29f99a1c8d7117ec86c3e92c81ea64ec400012cc1775c4ebe807f6abb29a6b5bb05dc06b9d60715b8dcefa4b034e5d0aeb857b4acb9ea75aca0538bac52680aac3bbde7ab534738aa7189cca8dea574a78e3121a7879406a6dc041da5e9ca2da13f13c9
  | 6, 0 => 0xdf0467a0dee41b70dc2ef010dae7e960d2463930d1a27de0ce889e70cda6e770cd1c37d0cb924910c7b249e0c6aba510c3b801b0bf8ca960b4c2d5d0b39b4020ad846530ab38e5b0aac499a0aabdd4c0a556cd90a43b6b30a097cfe09bc308c097b40940955b51c091bfbca08c753b9088e87ed085018e3080f441907e2ed6307c415130786da18075ae71707170a7c06ec2bb906eb8f0206b2b064069910cc0669ab7606055cb105d550f705c2d79c056f6c0305639d4204ccda4d04a8f5b904365d9c03ffa96e03ee371e03cbfc6d039ef6ce0375c8c2031015900303ca68029dd29701f33d3e01ded2f901c4c6ca01a29db500a733bc00489abc00413c54
  | 6, 1 => 0x1e6d65481e66bd911e58f17c1d65dd111c17101a1b3864df1b057d251ad617cf1ab9e71019b1298319aff3b7196fceaf19591b611942a166193066a718f53991187260171832f0bf16d3dfa716bcbd72168d581c15fddaa415b8a902156031a4155d227e1531f7bd14577b321443da26144270e413fa52ad13e73152138e477a136b8bb3134a6f0112514add122b12121218de5b11f5586611c5f31011befdef11bae73b11b065c01153ad22111243d41111324710e087bc10b4dec5108963501085796f107e53440fe514d20fdbe1710fb902e80fb2705d0f52f1550f52cd240ef8bd240ee643c90ea49b310ea1206b0e5ebd340e2cda3d0e1a60e20e0e157a
  | 6, 2 => 0x2f3a9fb82f1f320b2f1bc2532efeaacf2e951da42e2e757e2e1c60102db16fd72d503f252ce4a98f2cca8c252c82a52d2c5bea472c0fc5842c02e0292b9519322b92e5dc2b52dd2d2b429a652ad553412ac748e72abba5902a76b77e2a2e5b4129d3a05d29cdb89829247cfe28d711e8285e27e9284370a627960a9e26ddc26a26332c1225a9cffc25678f1d253829c724c0ea19246431f7244ca1cf24206baf23dd533d23cfa44a23cbc1b023a71ff82386fa74237dae5d23574b89233f99162253d2d422391af922032b8f216c921321596c522103852720fc4b072071c3b920436f4b203598952032f3961fff6cd21fcf24c91fb975e41f27b1e51e7170fe
  | 6, 3 => 0x44c5de3b44674eb9446548bc445d7ae742e7479a42e2b0cc42b7e24442b2163a423620c9422a3c314213f344412c801a40b1d3c8408461084071d251404ea7b2404663cc40215f993fa95d1e3f8598eb3f3346643e731c2a3df30cc23de7732d3d602b3c3d4db1e13d3fef4f3cfd999d3cb2dcca3c5f816d3c03dad13bb2b14b3b7014d53b4fbec03a9f986b3a51cf67396fd06b392a003a3912ee713896484137294ae836fe38c6369708ca366063e4365d68013656d8b8364a5b7b3636611b36083b77350a798f34d26256347e7935347a9f41338f709d337c19da33123e8133016d0a32dddd573217a4313213657331e4001d305fabac2fe781502f64ff10
  | 6, 4 => 0x693f8773682d441567c6fbbb674fa17c668c7f25637e3c086281bda1628162e062788d6d60af5743603ec8bc5f5cac9f5ed8342a5d80a5e05cf7a22d5ce0b7a45b31fa3d5ac2e8915abfa7cc5a8f747759aa087d592318c958c97626584224665817b55b5726b21d5648438855ccb71754fa9aa754d6b9c8540ce978540ba059535a8f62529f607752823bfa51ad80b950dcd84450bb40ec4ec960b14dc81c274d89da354d02b49a4ba316ea4b7d1e7a4b6aa51f4a6f6e874a03635449ebc5a54972173b48e54e3648955826488ee32d4863f0b748319d9a4805218e47345ec7472e5cde4721e56c46dda7694637e060462be81d45a05d20457fecb14501aa63
  | 6, 5 => 0x8ff6116e8fbb5a728fa8c6308e1533308d5476e28d4b66168bd4d0ab8b4d26928af535558add74058a9881198a96634e88f2bb0887fcc7258792b93e86cc92e1866a7403863deb82852bcae684b35e56848dfaea84899ab183ded310837cb3c381ad4e0a81a9b9887f2b04ba7ef611a67ed4e4097e495eff7dcaa1357d4a267c7cc903707b82d1937aebd03379975c3f787b0ef37776f77f776949a6769af9557657e036765412c275886b687575787c74f698cc744d6502734c6f947345610a7256724572290db37222a6937122422170b57ac46fd9b4016d9160836caf5b466c9868216bd3d4bf6badc22e6b6589ab6ad7284869fd983f6996aea76951e5d1
  | 6, 6 => 0xff1b370bf9434bf6f169b07ee5f11b7ee2605388df5c62a9dd85d392dce6f55adba4f554daa526b2d8c44874d583aebcd3f82dc9d05e4c48d023f4f2c81ea64ec45a2d92c1e77cb8c0dc31b8be87e26abdfb84d8bc58663abb6b6601b9874858b94f8792b8f8b527b5123e98b4edef0db490aa2ab18dcc7eb107fd1aafbf920aad78ac94ac52680aab7d61a0ab534738aa7189cca8105051a7fdd6f6a7812541a59d9f77a4d4692aa3d9ee5aa363a079a35c793ba128d146a0fa8090a096a11ca07bcc5ba01b43599fcc98099d7211b09bc9177c9a85515999ccd77c998606f698d5257e973d0d9f9732ca429231091190a2ddfd90088ac9
  | 7, 0 => 0xaa7189cc8fa8c6307ed4e409637e3c08535a8f620ab38e5b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1531044030054cc1300c0153324c830054c85210c000000000009
  | 4, 0 => 0x2400144ca201000c73188000014cc02000000000000000344802000000000000000000000030009010480153304c03000000000002400000000000000000001000000000060000000000000144c02000000000000000000000070000000000c00244402000008120080000000c1108000921048000024c402000005120080000000000040009331880000000000040000000001400000000000000010440c0000000006
  | 4, 1 => 0x54c81200c040010c42200000000000240000000002000000000200014480200000523048000000000009000000000140000000009000523048000034081201000000000240024440200000cb32880000248412000000000000000000411000005030480000000000080005132c80000000000090000000000000000000060000010040153324c8300000000000240000000002000522048000000000001000000000000000000008
  | 4, 2 => 0x54cc9320c000014ccb2000000000001c0000000009000d321880000000000040000000000400000000000000000000c0034486200000000000040024cc72000000000000c0020441208000000000240020c8220054c81200c0400000000070000000001400000000050008521080153304c0300000000000100010440200000d220480000344862000000000000d53324c8301000000000240000000000000000000080000000002
  | 4, 3 => 0x24041200000901048040000000006000c932080000000000090000000000153324c83000005132c80000000c0104000901048000000000009000513008000000000009000001044000000000002000811048200010c4220054cc9320c000000000000000000000000000040100000d0204800001448020154cc1300c040034c802000009131c8000000000001000000000240024cc7200000000000015320480300
  | 4, 4 => 0x54cc9320c000000000000000000000240000000009
  | 5, 0 => 0x31c40000000841010000021c40400000000020000030440000000000040000000000c00000411000000020040400000c71010000000000000000000020000000001400000000080000000001000000000080000000002000000000050000000001400000811010000000001800000000030000010440400000000050000000001400000ca102000000000140000000005000c932080400000000020000030c4000000000007
  | 5, 1 => 0x800000000000000000001400000000000000010840000348812010000000000000000000060000000000000000811030000000001c00000000020000020040000000ca1010000000000800000c71050000000000800000c01010000000001000000000030000021440400000000010005130080000000801000000000002000000000030000010440000000c11010009330080000148812010000000001c0000000002
  | 5, 2 => 0x10c40000000ca1000000000002000244c0200000000000080034c802000005120080000000411030009130080000000000080000000001400000000020000031c41000000c91040000000001400000000080000031040000348812010000000001000000000060000000000400000c81000000000000800144c02010000000001400000000080000010440000000000020000000000000144c02010000000000c00000c2100
  | 5, 3 => 0x32040400000401000000000001000000000050000020442000340812000000000002400000000050000000000800348812010000000000c00000c41000000030c4200020480200000001044000000000003000000000080000000002000000000080000000000000c932080000000000050000000000c0034c802000008320880000000c11010000000000800000000000000010440c00000000080000000000c0000000000
  | 5, 4 => 0x1800000000050000030440c00000421000000000001c00000000080000000000c00324c82000000000002000144802010000000000000000000090000031441400244c02000000000002000000000060000000001400000000030000000000000000000090000000002000000000040000000000c00000c81020000000002000000c8102000d22048000000083101000000000140000042101000000000000000082101
  | 5, 5 => 0xcb32880000000000000000000000800144ca2000000000001400000000070000032040000000000020000000001800000000020000000000c00000000030000000000000000411000000000001800000000040000000001000000000030000000002000000000090000000001400000000090000000000400000000000000000001800000000030000032c40000000851000000021440000000000020000000001c0024cc0201
  | 5, 6 => 0x1400000000010000000000000000c71000000031c40000000000020000000000c00000000000000000000800000000050000000000800000000090000000000400000000090000000001c0000000008000003004040000000003000000000080000041100000000000000030cc22010000030040000000c81020000000000800000851000000000002400324c8201000000000200020c822010000000000c0014480201
  | 5, 7 => 0x1400000000020009130080400000c01010000000001400000cb1000000000000000000000030000000000c00248c1200000000000200020c822010000000000c00000000050000000001400324c82000000030440000000000050000000001800000c21010000000001400000000020000000000400000000010000020040000000000030000021440000000871000000032441400000c21010008120080000000ca100
  | 5, 8 => 0x2400000000050000010840400000c81020000000000800000000020000010442000000000060000000001000000000080000030840400000821010000000002000000000020000000000400000000020000000000c00000411000000000000400000000010000000000000000000090000000001400000000040009230480000000000020000032840800000c81010000010440000304c02000000000000c00324c8201
  | 5, 9 => 0xc00000000080009330080000340812000000000000800000c5105000000000200000000002000000000080000000004000003204080000000003000d320080000000000070000021840000000000060000000000800000c81020000030440c00000000080005120080000000411000000030440c0000042100000000000140000000000000003104000000000000000000000080000042100000002144040000000009
  | 5, 10 => 0x1000000000040000031840000000000040000000001000000c71000000020840400000000020000000000c00304c02010000000000800000c81020000000000400000000020000010440000000421000000000000c0020c822000000021840000000000050009330080400000000090000000001c00304c02010000000001400000000080000000000c00000000060000032040800000cb101000000000200000000005
  | 5, 11 => 0x1800000c81020000000000800240c12000000000002000340812000000000000800000c71000000000001400000c81010000000002400000000050000020c40c00000cb100000d02048040000000007000000000040000000003000000000100000000009000000000080000000001000000000240000000003000000000180000000002000000000100000000006000512008000000000008000003044000000081100
  | 5, 12 => 0x2400000000070000000000c00000000030000020c40000000c81000000000001c00000871000000000001400000c81020000030040400000431010000000000c00000c51000000000000800000811030000000000c00000411000000010c40000000ca1000000000002000000000020000030c40c00324c82000000000001400000000030000000000c00000000020009130080000000000020000000000c0000081101
  | 5, 13 => 0x40000000005000d020480400000000050000020440000000000030000000002400000000020000000000c0000087101000000000080000042100000000000080000000005000d02048040034c802010000000001000000000020000032040400000000050000000000c00000000020000000001400000431000000000001400000411010000032040800000c91000000020040400000000050000032c4080000000008
  | 5, 14 => 0x800000000050000000000000000411000000000001400000000050000000001800000000010000000002000000000030000000000800000c71050000000001400000000060000010440000000000080000000001000000861000000000001800000000080000000001000000411010000000000800144c02010000000000c00000000020000010440400000c81020000030440c0000000000000000000000000000006
  | 5, 15 => 0x800000000020000000000c00000000000000000001000000000030000032c4040000000002000000000240000000002000000000140030cc22000000000001000000c7101000000000040000000004000c130080000000c11030000000001400000421000000000002400000000020000000000800000000080000000000800000000020000000000c0000000002000002044040000000003000d12008000000000008
  | 5, 16 => 0x180032cca2000000020840400000000080009130080000000000040000000000800000000020000000001400000000000000000000800000811000000000000800000000080000000000000000000050000032040800000000040000031c4040032cca2000000000001400000000080000031840000248c12010000000001000000000060000000000800344802010000010440000000000050000000000c0000000008
  | 5, 17 => 0x30000000000800000000030000000000800000401000009230480000000000030000000000800000000050000000000400000000010000000001400000851000000000000c00000000000000032040400000000030000010440400000c31000000000000800000ca1010000000001000000000020000000001c0000000004000c93208040000000002000001084000000041100000000000080000000003
  | 5, 18 => 0x30c40c00000000020000000000800000000060000000000c00000000040000000001400204802000000021440000144c0200000003204040000000005000c330880000000000020000000001400000000080000031c4000000000003000000000240000081100000003244040000081101000003244140000000006000000000000000000000000c330880000000000010000032c4080000000004000903048000000000000
  | 5, 19 => 0x140032cca2010000010040400000c51000000000001400204802000000000000c00000c01010000000001000000431000000000001400000cb1020000032040000000c11030000010040000000421000000000000c00000000050000000000800000000030000000001400000000030000000002000000000030000000000800000c8100000000000080000000005000001004000032cca200000000000000000000001
  | 5, 20 => 0x10440000000000050000000000800000000010000000001400000000040000000000c00000000050000000000c00000c2100000000000200000043100000000000080000041100000cb32880000000000000000000001400000000020000032c4080000041101000003204080000000003000003084000000000000000002144000000000000000001044040000041100000001044040000000000000000000080000000004
  | 5, 21 => 0x30000010840000000000000000000002400000000050000000000c00000000010000000001400000c0100000000000080000043100000001084000000000003
  | 6, 0 => 0xc00000000010000000002000000c91000000000000800000000070000000000400000000000000030840000000c81010000000002400000000040000032040000000000010000000002400000811000000032040000000000080000000001400000000000000000000c00000000040000000000400000871010000000000000000000000000000000800000ca1010000000000c0000083100000000000100000085101
  | 6, 1 => 0xc00000000010000000001800000000050000000000c00000000020000000000800000000000000000002000000000020000000000400000000030000031440400000000000000000001400000000030000030c40000000000010000000000400000000000000000001000000000030000000000800000000080000000000000000000010000000000000000000010000000000400000c91000000021c4000000000000
  | 6, 2 => 0x400000411010000032040400000000010000000002000000000070000000002000000000000000000000400000000050000000000c00000000010000031c40400000000000000000001c00000000010000000002000000000060000031c40000000000080000020040000000000080000000001000000c71010000000000c00000000030000031440000000000030000000002400000000030000000000c00000c9101
  | 6, 3 => 0x10840400000851010000000000800000000000000000000800000000020000000000000000000020000020c40000000000040000032840400000000000000000002000000811000000000000c00000000010000000000400000421010000030840400000000000000000001000000421010000000000000000c91010000000002000000000050000031c4040000000000000000000200000000000
  | 6, 4 => 0x40000000000800000000020000000000800000000020000000001400000000030000000000000000000040000000002400000000000000000000800000000090000010840000000000020000000000c00000000020000000000400000000030000000001400000000030000000002000000000050000000000c00000000000000000001000000000090000000000400000000040000000000000000c0100
  | 6, 5 => 0x400000c51000000000000c00000000090000030040400000000040000000000c00000000010000000002400000000070000000000000000000070000000002000000000070000000000000000000020000000000000000c31000000000000000000000000000000000800000000080000000000c00000000020000020c40400000000040000000001000000851000000000000c0000000002000000000140000000001
  | 6, 6 => 0x2000000c51000000000001800000000000000020440000000c21010000000000000000c11000000000000c00000cb1000000000001800000000020000000000c00000411010000030c40000000000020000021440000000000020000000000c00000000060000000000800000c71010000000000c00000000030000000000c00000000020000020840400000000000000030840000000c7100000000000000000000000
  | 6, 7 => 0x400000811000000030c40400000000010000010840400000000000000030840400000000080000000000800000000040000000000c00000000090000000000800000cb100000000000040000000004000000000000000000002000000000180000082101000000000140000000002000001044040000000008000000000080000000004000000000080000000002000002144040000000007000000000200000000005
  | 6, 8 => 0x50000020440400000000000000000000c00000000080000010840000000000010000000000400000000060000000002000000000020000000000c00000000000000000000000000c01000000000000400000000020000000001000000000030000000000800000000010000000001400000801010000000000800000cb1010000030c4040000000002000000000040000081100000000000140000000002
  | 6, 9 => 0x31c40000000000030000000000c00000000000000000000c00000000010000000002000000411010000032c40000000000040000000002000000000010000000000c00000c21000000000000c00000000000000000002000000000060000030040400000ca1010000000001000000000020000000000c0000000002000000000080000000005000000000200000000006000002044040000000001000000000140000000009
  | 6, 10 => 0x800000000010000000000800000000030000000000000000411000000000000800000c01010000000001400000000090000030040000000000000000000000800000000050000032c40400000000060000000000400000000010000000000c00000000090000000000400000000040000000000000000000000000000000c00000c1100000000000000000000007000000000040000000000000000000040000000009
  | 6, 11 => 0x2000000000050000000000400000cb1000000000000000000000040000000000c00000000040000010440000000000080000000000800000421010000030840000000000040000000001000000000050000000001400000000010000000000800000000040000032440000000000060000000000c0000000003000003204000000000005000000000080000000008000000000000000000001000000000080000000000
  | 6, 12 => 0x800000000060000000001000000000020000000000c00000000030000000000000000000020000000001000000000020000000000800000000090000000000c00000000080000000001800000000010000030040000000c31000000000001800000000010000000002000000831000000000000400000000030000000001000000c2101000000000000000000000000000000080000000005000000000240000000002
  | 6, 13 => 0x1400000000000000000000c00000000020000000001000000000020000000002000000000030000032440000000000080000032040000000000000000000000c00000000020000000000000000000080000000000800000000020000032440400000c91000000032040400000c11000000000002000000cb1000000010440400000000050000000000c00000000020000032040400000c0101
  | 7, 0 => 0x1000000000000000000001000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_695 roots_695 6 s ws hint
  | 1 => checkCutEntryU true dom_683 roots_683 6 s ws hint
  | 2 => checkCutEntryU true dom_699 roots_699 5 s ws hint
  | 3 => checkCutEntryU true dom_620 roots_620 5 s ws hint
  | 4 => checkCutEntryU true dom_215 roots_215 5 s ws hint
  | 5 => checkCutEntryU true dom_539 roots_539 5 s ws hint
  | 6 => checkCutEntryU true dom_618 roots_618 4 s ws hint
  | 7 => checkCutEntryU true dom_456 roots_456 4 s ws hint
  | 8 => checkCutEntryU true dom_458 roots_458 5 s ws hint
  | 9 => checkCutEntryU true dom_53 roots_53 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 42 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_701 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_695 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_683 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_699 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_620 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_215 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_539 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_618 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_456 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_458 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_53 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_701 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000, 16)], [(0xc000c000c000c00, 2)], [(0xc000c000c000c00, 2), (0xff000000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_701 == dom_701) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_701 goalM k ys) : RunU true dom_701 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_701 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 73 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 z5_64))))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 51 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 51 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU true dom_701 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunU true dom_701 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_701 roots_701 goal_n_701 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_701 goal_n_701 := by
    have h0 : isConstB dom_701 goal_n_701 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 8) (by decide +kernel) (by decide +kernel) hnc hr ha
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
end S_n_701
theorem low_n_701 : LowerU true dom_701 roots_701 goal_n_701 9 := S_n_701.noCircuit

def isoMv_n_719 : List (Nat × Nat) := [(0xf000f000f000f0, 4)]
theorem low_n_719 : LowerU true dom_719 roots_719 goal_n_719 9 :=
  lower_isoU isoMv_n_719 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_701

def isoMv_n_235 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0xcccc0000cccc, 14), (0xa0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_235 : LowerU true dom_235 roots_235 goal_n_235 4 :=
  lower_isoU isoMv_n_235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

def isoMv_n_223 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xf0f00000f0f0, 12)]
theorem low_n_223 : LowerU true dom_223 roots_223 goal_n_223 4 :=
  lower_isoU isoMv_n_223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

def isoMv_n_79 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_79 : LowerU true dom_79 roots_79 goal_n_79 4 :=
  lower_isoU isoMv_n_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

def isoMv_n_187 : List (Nat × Nat) := [(0xaa00aa00aa00aa, 7), (0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)]
theorem low_n_187 : LowerU true dom_187 roots_187 goal_n_187 4 :=
  lower_isoU isoMv_n_187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

namespace S_n_241
def pairsG : List (Nat × Nat) := [(5, 7), (3, 7), (3, 11), (3, 19), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (17, 19), (17, 21), (17, 25)]
def r1sG : List Nat := [5, 3, 3, 3, 5, 5, 9, 9, 9, 17, 17, 17]
def r2sG : List Nat := [7, 7, 11, 19, 13, 21, 11, 13, 25, 19, 21, 25]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_241.map (nrmU true dom_241 1)
def goalM : Nat := nrmU true dom_241 1 goal_n_241
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x75bb308514586bd2
  | 4, 0 => 0x59b700d1457f403a438f22b2412882373b9e61391eee0dce
  | 5, 0 => 0x48134f8b1788d5b305613623
  | 6, 0 => 0x1788d5b3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaa0000000000aaaaa8a800000000aaaaa0a000000000aaaa888800000000aaaa000000000000aaa0aaa000000000aa00aa0000000000a8a8a8a800000000a0a0a0a00000000088888888000000000a0a0a080000000000aa00a0000000000000aa88
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa965486324
  | 4, 0, 0 => 0x986545c96435876535864315864305b86435
  | 5, 0, 0 => 0xc86435086434986435
  | 6, 0, 0 => 0x86434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000e3f0000000000000e310000000000000e0e0000000000000e0000000000000001f100000000000001c0000000000000003f0000000000000031000000000000000e0000000000000fce0000000000000e3100000000000001ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000fff0000000000000fbb0000000000000f6f0000000000000f280000000000000df700000000000009d400000000000006ff00000000000004b3000000000000024f0000000000000b4c000000000000062b00000000000000d7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 2 => 2
  | 3 => 6
  | 4 => 26
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x133881231166159d
  | 3, 0 => 0x2903029f20bd12ca1869341b1788d5b3062b980c0156e170
  | 4, 0 => 0x9705a2ae7583c87c691599db5f7dff075a26b25458d62b9750e64e5f4908b17848134f8b47444e3d46e50af2407ea4b62f57cd912e34e30b25962b92204b108c20245cb61f5ff4f01788d5b313b029b30e916b6b0d412ee80d3ea4b10cf32150056136230247d30a
  | 5, 0 => 0x7583c87c58d62b97407ea4b62f57cd9120245cb61f5ff4f0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x3000002000000001
  | 4, 0 => 0x2002000000001001002002000001001000001002002000000000002001003003000002
  | 5, 0 => 0x1003001003002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_235 roots_235 4 s ws hint
  | 1 => checkCutEntryU true dom_223 roots_223 4 s ws hint
  | 2 => checkCutEntryU true dom_79 roots_79 4 s ws hint
  | 3 => checkCutEntryU true dom_187 roots_187 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_241 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_235 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_223 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_79 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_187 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_241 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaa00, 8)], [(0xa000a0, 4)], [(0xa000a0, 4), (0xaa00, 8)], [(0xa0a0, 12), (0xaa00, 8)], [(0xa0a0, 12)], [(0x8080808, 2)], [(0x8080808, 2), (0xaa00, 8)], [(0x8080808, 2), (0xa000a0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_241 == dom_241) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_241 goalM k ys) : RunU true dom_241 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_241 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  let cz := ori xsM; scrU true dom_241 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunU true dom_241 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_241 roots_241 goal_n_241 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_241 goal_n_241 := by
    have h0 : isConstB dom_241 goal_n_241 = false := by decide +kernel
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
end S_n_241
theorem low_n_241 : LowerU true dom_241 roots_241 goal_n_241 7 := S_n_241.noCircuit

def isoMv_n_673 : List (Nat × Nat) := [(0xff00ff00, 24), (0xff000000ff00, 8)]
theorem low_n_673 : LowerU true dom_673 roots_673 goal_n_673 7 :=
  lower_isoU isoMv_n_673 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_241

def isoMv_n_431 : List (Nat × Nat) := [(0xff000000ff00, 8), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_431 : LowerU true dom_431 roots_431 goal_n_431 6 :=
  lower_isoU isoMv_n_431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_593 : List (Nat × Nat) := [(0xff000000ff00, 8), (0xff00ff00, 24), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_593 : LowerU true dom_593 roots_593 goal_n_593 6 :=
  lower_isoU isoMv_n_593 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_671 : List (Nat × Nat) := [(0xcccc0000cccc, 14), (0xc0c0c0c0c0c0c0c, 2), (0xff00ff00, 24)]
theorem low_n_671 : LowerU true dom_671 roots_671 goal_n_671 6 :=
  lower_isoU isoMv_n_671 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_665 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xff00ff00, 24)]
theorem low_n_665 : LowerU true dom_665 roots_665 goal_n_665 6 :=
  lower_isoU isoMv_n_665 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

theorem low_n_188 : LowerU true dom_188 roots_188 goal_n_188 5 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 6, 7)] (by decide +kernel) (by decide +kernel) low_n_187

def isoMv_n_668 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c, 2), (0xf0f0f0f0, 28), (0xf0f00000f0f0, 12)]
theorem low_n_668 : LowerU true dom_668 roots_668 goal_n_668 5 :=
  lower_isoU isoMv_n_668 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_188

def isoMv_n_656 : List (Nat × Nat) := [(0xf000f000f000f0, 4), (0xf0f0f0f0, 28), (0xf0f00000f0f0, 12)]
theorem low_n_656 : LowerU true dom_656 roots_656 goal_n_656 5 :=
  lower_isoU isoMv_n_656 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_188

def isoMv_n_512 : List (Nat × Nat) := [(0xffff0000, 16)]
theorem low_n_512 : LowerU true dom_512 roots_512 goal_n_512 5 :=
  lower_isoU isoMv_n_512 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_188

namespace S_n_674
def pairsG : List (Nat × Nat) := [(6, 7), (5, 7), (3, 7), (3, 19), (3, 35), (5, 21), (5, 37), (17, 19), (17, 21), (17, 49), (18, 19), (20, 21), (22, 23), (22, 54), (33, 35), (33, 37), (33, 49), (34, 35), (36, 37), (38, 39), (38, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [6, 5, 3, 3, 3, 5, 5, 17, 17, 17, 18, 20, 22, 22, 33, 33, 33, 34, 36, 38, 38, 48, 50, 50, 52, 52]
def r2sG : List Nat := [7, 7, 7, 19, 35, 21, 37, 19, 21, 49, 19, 21, 23, 54, 35, 37, 49, 35, 37, 39, 54, 49, 51, 54, 53, 54]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_674.map (nrmU true dom_674 0)
def goalM : Nat := nrmU true dom_674 0 goal_n_674
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7768de2f
  | 6, 0 => 0x40dc6588
  | 7, 0 => 0x5d2b81a524ab23a6
  | 8, 0 => 0x40fa3fc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000ff00000000000000fc00f000cc000000f000f000f000f000cc00cc00cc00cc00c000c000c000c000aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3e8d06
  | 6, 0, 0 => 0x1f56887
  | 7, 0, 0 => 0xfab41be6886
  | 8, 0, 0 => 0x7cd05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 22
  | 6 => 25
  | 7 => 22
  | 8 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0000000000003e03f800000000003e000000000000003dc340000000000031c38630000000000da341d0000000000183001000000000001c3fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe2500000000003f13fa80000000003f122000000000003dcb4c800000000039cb9670000000002da749f000000000298300700000000016fdfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
  | 4 => 1
  | 5 => 10
  | 6 => 89
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x40fa3fc3
  | 5, 0 => 0xf8236ad786d17cdf40fa3fc33a13e5d339383fe32bbbf1132939ad9a23762aa41722d1bd11d4ea3c
  | 6, 0 => 0x41d5558241ccce7740fa3fc3406ec67c3e50f52c3c917c75399c8573395e5db2387bcfaa37bfbb7234061eaf3394191d31a30c8030853d502ecb03e92beaafdb25ce1fe325bafd3225a6732b24e8d9d624a42afa2400f51b2248e38422148320212f3d132068c9f21f7861031e3262ae1c0f1d681a6dbf6d1810948417f1800916dc7a5815b7781a14fc60c614ca14a9149254ba1437e34613957923133fc1a811eae538112e8d8310fbc14210db360710da76830f9b93be0f3e8a810efa5cf10c100e440ac84f9c0a9ce93f087a2d640856718107cc66be0789c47506a4aec80692657a0650df1a059c0bff046d390903471f21033d1e5f01e89f2300ea1263
  | 6, 1 => 0xd482731e886270f4865baa507f8d21a27dad08107bd33e0c7a4d2c767a38cd5276cacc3c71f1b5b471debbb17170f6b26c9b6d6b60f959435f8421ef5eff5d465c124da25b3708ef56be30445288d4aa523baebe4aec743e476a87a7467ac1d743ace809
  | 7, 0 => 0x6fe24c06690e8b7d608b5d3f55ad79cf5454235540fa3fc33d10893f27176bb91f8c3a7c10db360703471f21
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x14c810200000000002210408000070000140000600002000003
  | 6, 0 => 0x800000310408c01000000148010000000484100320408c01000000148210021040000005200400c010000000400003210400c0100310404c810032040000008000018c4102000004c410121840040100000010c8104
  | 6, 1 => 0x1004000000300000000001100400c410000000040100310400c410020040000007000004c8102310400000053104000000200001c000040000048010000000880100210410c41020000080000421040400002000004c4100
  | 6, 2 => 0x84100000004c4100320404000011004000000121040000002320408c810000000c801000000104010000002084100000000c01001004000000700001c0000021040000004
  | 7, 0 => 0x1000000000020000000000000000c0000000000800002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_673 roots_673 7 s ws hint
  | 1 => checkCutEntryU true dom_431 roots_431 6 s ws hint
  | 2 => checkCutEntryU true dom_593 roots_593 6 s ws hint
  | 3 => checkCutEntryU true dom_671 roots_671 6 s ws hint
  | 4 => checkCutEntryU true dom_665 roots_665 6 s ws hint
  | 5 => checkCutEntryU true dom_668 roots_668 5 s ws hint
  | 6 => checkCutEntryU true dom_656 roots_656 5 s ws hint
  | 7 => checkCutEntryU true dom_512 roots_512 5 s ws hint
  | 8 => checkCutEntryU true dom_188 roots_188 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 22 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_674 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_673 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_431 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_593 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_671 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_665 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_668 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_656 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_512 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_188 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_674 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff0000, 16)], [(0xf0000000f0, 12)], [(0xf0000000f0, 12), (0xff0000, 16)], [(0xf000f0, 28), (0xff0000, 16)], [(0xf000f0, 28)], [(0xc000c000c000c, 2)], [(0xc000c000c000c, 2), (0xff0000, 16)], [(0xc000c000c000c, 2), (0xf0000000f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_674 == dom_674) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_674 goalM k ys) : RunU true dom_674 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_674 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU true dom_674 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunU true dom_674 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_674 roots_674 goal_n_674 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_674 goal_n_674 := by
    have h0 : isConstB dom_674 goal_n_674 = false := by decide +kernel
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
end S_n_674
theorem low_n_674 : LowerU true dom_674 roots_674 goal_n_674 9 := S_n_674.noCircuit

def isoMv_n_722 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_722 : LowerU true dom_722 roots_722 goal_n_722 9 :=
  lower_isoU isoMv_n_722 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_674

def isoMv_n_725 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_725 : LowerU true dom_725 roots_725 goal_n_725 9 :=
  lower_isoU isoMv_n_725 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_701

def isoMv_n_710 : List (Nat × Nat) := [(0xf000f000f000f0, 4)]
theorem low_n_710 : LowerU true dom_710 roots_710 goal_n_710 9 :=
  lower_isoU isoMv_n_710 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_674

def isoMv_n_77 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_77 : LowerU true dom_77 roots_77 goal_n_77 4 :=
  lower_isoU isoMv_n_77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

def isoMv_n_71 : List (Nat × Nat) := [(0xf000f000f000f0, 4)]
theorem low_n_71 : LowerU true dom_71 roots_71 goal_n_71 4 :=
  lower_isoU isoMv_n_71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_53

namespace S_n_80
def pairsG : List (Nat × Nat) := [(6, 7), (5, 7), (3, 7), (3, 11), (5, 13), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [6, 5, 3, 3, 5, 6, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [7, 7, 7, 11, 13, 14, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_80.map (nrmU true dom_80 0)
def goalM : Nat := nrmU true dom_80 0 goal_n_80
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5e355ac80bf3101a
  | 4, 0 => 0x53733d972c53863229e036c2269ae3ac07a70cae02c3d1f2
  | 5, 0 => 0x70603d9053f79b8c2e4173a1
  | 6, 0 => 0x70603d90
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000f000000000000000cccc000000000000cc00000000000000c0c0000000000000aaaa000000000000aa00000000000000a0a000000000000088000000000000007f0000000000000044cc0000000000002a2a0000000000000ccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb9874ca734
  | 4, 0, 0 => 0xdca655dca705dca715dca745dba755dca725
  | 5, 0, 0 => 0xdca74dcba75dca755
  | 6, 0, 0 => 0xdca74
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000c330000000000000c00000000000000032d0000000000000300000000000000002100000000000000de00000000000000c0000000000000001200000000000000000000000000000fc0000000000000032d00000000000000de000000000000032d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff80000000000000eb70000000000000eb00000000000000b6f0000000000000b680000000000000a2700000000000005df00000000000005d8000000000000049700000000000001480000000000000ff80000000000000a2700000000000005d8000000000000014f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 22
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x32eaa7e
  | 3, 0 => 0x7107a63570603d90360c61b9120b039c11cc81100d6ece8c076e4702
  | 4, 0 => 0x70603d905fb76a7a5f5a2ab75e20bbd353f79b8c4b07bdb446780feb3736b8b7372892ed2f9fdecc2e4448ea2e4173a11d13a3c817345de01480b7b213099bd90b5a28ea06638bbf0635952f046a320603c1154a01e17f1b
  | 5, 0 => 0x5f5a2ab75e20bbd33736b8b71d13a3c80b5a28ea
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1
  | 3, 0 => 0x3000003000003002000
  | 4, 0 => 0x1000003003003001000000000002000001003003000001003000000003002
  | 5, 0 => 0x2000001001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_79 roots_79 4 s ws hint
  | 1 => checkCutEntryU true dom_77 roots_77 4 s ws hint
  | 2 => checkCutEntryU true dom_53 roots_53 4 s ws hint
  | 3 => checkCutEntryU true dom_71 roots_71 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_80 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_79 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_77 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_53 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_71 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_80 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0, 4)], [(0xc0c, 2)], [(0xc0c, 2), (0xf0, 4)], [(0xcc, 6), (0xf0, 4)], [(0xcc, 6)], [(0x2222, 1)], [(0x2222, 1), (0xf0, 4)], [(0x2222, 1), (0xc0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_80 == dom_80) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_80 goalM k ys) : RunU true dom_80 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_80 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  let cz := ori xsM; scrU true dom_80 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunU true dom_80 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_80 roots_80 goal_n_80 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_80 goal_n_80 := by
    have h0 : isConstB dom_80 goal_n_80 = false := by decide +kernel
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
end S_n_80
theorem low_n_80 : LowerU true dom_80 roots_80 goal_n_80 7 := S_n_80.noCircuit

def isoMv_n_236 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_236 : LowerU true dom_236 roots_236 goal_n_236 5 :=
  lower_isoU isoMv_n_236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_188

def isoMv_n_224 : List (Nat × Nat) := [(0xf000f000f000f0, 4)]
theorem low_n_224 : LowerU true dom_224 roots_224 goal_n_224 5 :=
  lower_isoU isoMv_n_224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_188

def isoMv_n_239 : List (Nat × Nat) := [(0xcc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c, 2)]
theorem low_n_239 : LowerU true dom_239 roots_239 goal_n_239 5 :=
  lower_isoU isoMv_n_239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_215

def isoMv_n_233 : List (Nat × Nat) := [(0xf000f000f000f0, 4)]
theorem low_n_233 : LowerU true dom_233 roots_233 goal_n_233 5 :=
  lower_isoU isoMv_n_233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_215

namespace S_n_242
def pairsG : List (Nat × Nat) := [(6, 7), (5, 7), (3, 7), (3, 11), (3, 19), (5, 13), (5, 21), (6, 14), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [6, 5, 3, 3, 3, 5, 5, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def r2sG : List Nat := [7, 7, 7, 11, 19, 13, 21, 14, 11, 13, 25, 11, 14, 13, 14, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_242.map (nrmU true dom_242 0)
def goalM : Nat := nrmU true dom_242 0 goal_n_242
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x13c23b47
  | 3, 0 => 0x6d94b53516ef0d28
  | 4, 0 => 0x7fa6b1a96afb8bb9327103ac1c0a0506
  | 5, 0 => 0xd750024
  | 6, 0 => 0x2729fe8213143faf
  | 7, 0 => 0x651b29a11af8f9ee088c319b
  | 8, 0 => 0xee03a24e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000fff0fff000000000ffccffcc00000000ff3cff3c00000000ff00ff0000000000f3fcf3fc00000000f0f0f0f000000000f000f00000000000cccccccc00000000c33cc33c00000000c0c0c0c000000000c030c03000000000aaaaaaaa000000003c3c3c3c0000000033cc33cc0000000030c030c00000000030303030000000000ff00ff0000000000f000f00000000000cc00cc0000000000c0c0c0c00000000030c030c00000000003c003c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x59aa3
  | 3, 0, 0 => 0xb2d414b45474
  | 4, 0, 0 => 0xb39451ada725256d05a90b6929205
  | 5, 0, 0 => 0xb39454
  | 6, 0, 0 => 0x2d25184b6abdca5
  | 7, 0, 0 => 0x2d4941ca6b4a0e629ad2839446
  | 8, 0, 0 => 0x16941ca5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 19
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | 6 => 29
  | 7 => 34
  | 8 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80000000000007f87fe30000000007f47f9d0000000007cc7f7e0000000007c07f0000000000067c67ff00000000063860e300000000060060000000000001b4189d00000000004c077e00000000003000810000000000080062000000000003877e00000000078c787e000000000674679d000000000630608100000000060860620000000001f81fe30000000001c01f000000000001b01881000000000184181c000000000044071c00000000000c007e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff84500000000007fb7fef0000000007f6ffbf0000000007effff80000000007e27fa800000000077ff6f700000000073972e700000000072072a00000000005b4d99f00000000056fd4d0000000000530508700000000052950c00000000002dfaf7f00000000028dab78000000000256a637000000000210222700000000020922600000000000db0d4f0000000000c20d08000000000090090f0000000000848918000000000046841000000000000d8050
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 3 => 4
  | 4 => 23
  | 5 => 74
  | 6 => 174
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7f0f02a77d3866ed4d9cd16514a0c547
  | 4, 0 => 0xee03a24ea318517e9472fe9d80309bae7ad7837e4fa73d1341f93f2a3d6f724d3c4509e437563f452f4257302c3753ca2b7ed1e4235196ba19ee58e4195a30f91865827a15ef9c2514adc7ba0cd6316d0a40722408ece97103bcb2b8
  | 5, 0 => 0x89b227be831fcb077b48767e758b841c6901309f64c1f45f6082cab35e9f4dc05df36b255bb5af01542985ce4fab77874e4b4bd54c862a164c4f5c324a63a4684a525f5748b8258f487dfc5945774b2d3a74335e391a9c3536584a9735acf24332d7295132342e392e9b95922c8b4d3f2bfecf482a7ae79827f5de162551c8bd2385f7801f6189331f389fa21ef970841e3b36f11e04c2051a29e0ee19431eae17966e431753ec72171edd8816d7836516924056163ca3a2132acdfa0e7449290e3920780d73acea0cea4e260a93bb8f08e65a5008c1eaf80788b82907055ddb06f88bff04d8f9e60380af700316137201f813f400d725e30051758800477ed4
  | 5, 1 => 0xee03a24ed6b752bdc2f02176b69bf84cb061e4fea97836d3a83662689e0989419c75841f97454d66
  | 6, 0 => 0x1be1a56e1b20820b1af8f9ee1aac53eb1a85c9e7182a45b517c64920178a62a51753f6391708394a16f97151162e291c15f99bfe15a50ce8157d73b41552e1ae14b7d8c114b3c667141f41e1137cb3f11328fffe12bdf68a125cf3b0120a325d1147ad36113d48341022aaf50fdc31720fb866f60f5aae370dc68bf00d2390d80bf043dc0bbb17d00b6569af0b4dae740b0da0d50afacdb10a9dd0680a2f8f890a12a52409eaa0610967507a093a6dd1093a3c39091d04bd088c319b0819019407eb5f6106fd5da50643c0e405ff4f4605ecf5a305d29a2c058eca4204eafa3603c76da503750c4a0374ac52022b51ec01f3555800eef1f3007d6a32001514fb
  | 6, 1 => 0x45c3b2394579e34844e6f21144c16162447fcb34440b4d77436bef7942f7e32e4014e6583fdce9c43e8a66eb3ceec5cc3c9426383bf23cf63bd5f05c3ba84f6d3b9a48133b807082389d4c0737c6f0df37416010356bd37f3506ba2432ebab46315c12b231345422305319b4301667b32f322ba32f18e86d2f0e6eb72ef0e3aa2df057382ddb0d1f2c361d052b74a3722b0438942ac43e2b2955910e293b77b02811d53b27faab2627eac9c627e58c2b26ec0330267516ed260f140525ba36f3252abedd24644eb3243b40c423e069d123a79ca022559462224bdf45222f78ef216065a920a753031f78f9c61f4e8c551ebb10001e8e613a1def65011cff4236
  | 6, 2 => 0xee03a24ec029d8bdb2e0e95aade29724a498f5bc9f3fdd8c9732d6a196e28cfa969081199619cf0190b794dc8d5f07308cba1af48bda306d88fd8da88533ea007ab8a11379951fb2783eb861775e80ea6bbc5331651b29a16513e89f64c1274c6423c335632f14b661d7cc5b5f8f889e5e1c5e9e55879962551cfd64548803875419b8aa529d5ad35119abea508bcb8a4fa28c224e8463984e5bd4574e0ea8844d56269e4d4442a34a213b4248abb9b74884e6ae4750e4e6
  | 7, 0 => 0xee03a24ede70120fd16d5f5bce625bf5cda9da0fb81aa450ab17f19c9ee214ab8697745577a39e1c69ed355a64e32d0d572069d634e274bb098af831
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x54c85210c19532148430154c85210c1953324c8301
  | 4, 0 => 0x54c41100c01532148430054c41100c01531044030054c41100c0153324c830154c85210c05532048030054cc5310c05532048030054c81200c0153314c430154c81200c0153324c830154cc9320c05532148430054c81200c0153314c430154c41100c01532148430154c81200c015320480300
  | 5, 0 => 0x800000000080008320880000324c82010008721880400214842000008120080000000000070004310880000314c42010008120080000000000070000000000800214842010000000001c0020480200000812008000000000002000852108040010c422000000000001c0021c862000004310880000214842000008421480000000000050008521080000324c8201000812008000020480200000000000140000000007
  | 5, 1 => 0x8721880400104402000008421480400324c8201000832088000000000002000812008000021484201000000000080021c86200000000000200010440200000c53108040010440200000872188040010c42200000411008000000000007000832088000031cc6201000cb3288040032cca201000c93208040010041200000c93208040021484200000852108000000000005000842148000021c86200000c53108040010041200
  | 5, 2 => 0x324c82010000000001c0021c862000000000000c0020c82200000c73188040021c86201000832088000020c82200
  | 6, 0 => 0x31c40400000871010000010040000000841000000000000800000841010000000001c00000000020000000002000000851000000000001c00000401000000021c40000000841000000021c40000000cb1010000000002000000431000000031840400000000070000000001400000841000000000000400000c41010000000000c00000000020000031c40400000000070000021c40400000861000000000001000000c5101
  | 6, 1 => 0x32040400000421000000010040000000841010000021040400000811000000020040000000000070000020c40000000000010000021c40000000841010000020440000000871000000000000c00000841000000010c40000000431000000021c40000000871000000000000400000cb1010000000001400000841010000032440400000000000000021040000000c91010000000001c0000043100000000000040000000000
  | 6, 2 => 0x31440400000000000000020040000000c91010000000000800000821000000000002000000871010000010040000000861010000020c40000000000070000000000c00000861010000032040400000c51010000021040400000841010000020040000000851000000021c40400000841000000032440400000811000000010c4000000000007000002044000000000007000000000080000082100000003204040000081100
  | 6, 3 => 0x1c00000811000000021440000000c51010000020840000000801000000021440000000431000000000001000000c91010000000001000000411000000020440000000431000000032040400000841000000000000400000c61010000021040000000821000000000001c00000000020000031040400000c51010000000000c0000086101000002044000000086100000002044000000000002000002104000000000000
  | 6, 4 => 0x31440400000000050000000001c00000c61010000000001800000841000000000001c00000811000000000001000000c61010000032040400000841000000021040400000000050000020840000000811000000031440400000851010000000000400000851000000020840000000861010000000000c00000861000000000001c00000821000000031840400000851000000010840000000cb101000002044000000000003
  | 6, 5 => 0x7000000000080000000000000001004000000040100000003144040000040100000002044000000080100000001044000000000001000000000080000000000
  | 7, 0 => 0x1000000000000000000000000000000000000000001000000000000000000000000000000040000000000000000000040000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_241 roots_241 7 s ws hint
  | 1 => checkCutEntryU true dom_80 roots_80 7 s ws hint
  | 2 => checkCutEntryU true dom_236 roots_236 5 s ws hint
  | 3 => checkCutEntryU true dom_188 roots_188 5 s ws hint
  | 4 => checkCutEntryU true dom_215 roots_215 5 s ws hint
  | 5 => checkCutEntryU true dom_224 roots_224 5 s ws hint
  | 6 => checkCutEntryU true dom_161 roots_161 6 s ws hint
  | 7 => checkCutEntryU true dom_239 roots_239 5 s ws hint
  | 8 => checkCutEntryU true dom_233 roots_233 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 42 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_242 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_241 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_80 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_236 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_188 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_215 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_224 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_161 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_239 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_233 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_242 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f0, 4)], [(0xc0c0c0c, 2)], [(0xc0c0c0c, 2), (0xf000f0, 4)], [(0xcc00cc, 6), (0xf000f0, 4)], [(0xcc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_242 == dom_242) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_242 goalM k ys) : RunU true dom_242 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_242 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 3 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU true dom_242 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunU true dom_242 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_242 roots_242 goal_n_242 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_242 goal_n_242 := by
    have h0 : isConstB dom_242 goal_n_242 = false := by decide +kernel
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
end S_n_242
theorem low_n_242 : LowerU true dom_242 roots_242 goal_n_242 9 := S_n_242.noCircuit

def isoMv_n_566 : List (Nat × Nat) := [(0xffff0000, 16)]
theorem low_n_566 : LowerU true dom_566 roots_566 goal_n_566 9 :=
  lower_isoU isoMv_n_566 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_242

def isoMv_n_483 : List (Nat × Nat) := [(0xaaaa0000aaaa, 15), (0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4), (0xffffffff, 32)]
theorem low_n_483 : LowerU true dom_483 roots_483 goal_n_483 7 :=
  lower_isoU isoMv_n_483 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_80

def isoMv_n_479 : List (Nat × Nat) := [(0xcccc0000cccc, 14), (0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_479 : LowerU true dom_479 roots_479 goal_n_479 6 :=
  lower_isoU isoMv_n_479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_323 : List (Nat × Nat) := [(0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_323 : LowerU true dom_323 roots_323 goal_n_323 6 :=
  lower_isoU isoMv_n_323 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_467 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xf000f000f000f0, 4), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_467 : LowerU true dom_467 roots_467 goal_n_467 6 :=
  lower_isoU isoMv_n_467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_161

def isoMv_n_482 : List (Nat × Nat) := [(0xcccc0000cccc, 14), (0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)]
theorem low_n_482 : LowerU true dom_482 roots_482 goal_n_482 5 :=
  lower_isoU isoMv_n_482 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_404

def isoMv_n_476 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xf000f000f000f0, 4)]
theorem low_n_476 : LowerU true dom_476 roots_476 goal_n_476 5 :=
  lower_isoU isoMv_n_476 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_404

namespace S_n_485
def pairsG : List (Nat × Nat) := [(34, 35), (33, 35), (33, 37), (33, 41), (33, 49), (36, 37), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [34, 33, 33, 33, 33, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [35, 35, 37, 41, 49, 37, 39, 46, 54, 41, 43, 46, 58, 45, 46, 60, 49, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_485.map (nrmU true dom_485 32)
def goalM : Nat := nrmU true dom_485 32 goal_n_485
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf32ad2d
  | 6, 0 => 0x30077fc
  | 7, 0 => 0x7e28fbab666a3089
  | 8, 0 => 0x192c0f99
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff0000000000fffff0f000000000ffffcccc00000000ffff000000000000ffccf0c000000000ff00ff0000000000fcfcfcfc00000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x6542106
  | 6, 0, 0 => 0x96432107
  | 7, 0, 0 => 0x76421068642106
  | 8, 0, 0 => 0x642105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 32
  | 7 => 28
  | 8 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffe000000000003ffe1e00000000003ff1dc10000000003ff000000000000038ee1c0000000000380fe0000000000007efde1000000000070e1e000000000000e1dc1000000000000001e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffff980000000003fff9f40000000003ffddd30000000003ff91100000000003eef9c00000000003c8fe8800000000037efde7000000000274e9e400000000012e5dc3000000000093267f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | 6 => 78
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x192c0f99
  | 5, 0 => 0xd14e2d848314121f5815234d2b5ba06f27673fef1c8ad184192c0f9911cdb398118bc759041b720e013f2624
  | 6, 0 => 0x507ad1634fe9f8e84e265c1e4d55468b4a4aa554466d372345522e6d430a83873d62d9ba3a2cecd63a0a652536fbbe6f35e4317c356e8c74355d517b34f23619340d5a3b320f57f7318112252f4c2b4d2ed4f63a2e0df7022cd540d029be16e628608bee27c95dc4278a117a2781d4db251b6d7f227a5971220af87521e4102d21d9c909214f83c52026e7c41d64a85d1cd390a11b74e29b1b02bf791977635c192c0f9916ee097b16968ac61650c1041560581514f6d70f14e7649512677f1210cf12c30fcb46580f5607470d3d15330bb23f310a9f58980a0e941a09c11d8009061cc7072b6611056c51e10547aed504c30bb504452659027d600b003c3295
  | 6, 1 => 0xa5b2cfb98ebb02f888a32f2e8523d3d6829b726b7a7aaadb7871b0287452f35970cc64265ed605135ad6bb5e583900fd57bf386b53be68ce
  | 7, 0 => 0xb82e30f17992cc205f2f85f7355d517b2a9c51fe29be16e61b02bf79192c0f991533935f068047de02abd7f80017259b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x5000014c9101000014851030000080000000001c0000100000400006
  | 6, 0 => 0x48510400000000007324404c910030c40000008000000811003244088510100000c0000300001c00004104400c510000000c00003324400000030000048510121440081100314404851003244008110000001881100
  | 6, 1 => 0x10c5100000008c510021440000004324410c51010000100000100001041100314400c510032c400c9100000008c5100314400c51000000048510432440042100000004c91043044000000300000c0000500000c00005
  | 6, 2 => 0x21440000001204400c11000000084110000000cc51030000140000521440000000214404c5100
  | 7, 0 => 0x4000000000000000200000c00001000008000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_483 roots_483 7 s ws hint
  | 1 => checkCutEntryU true dom_479 roots_479 6 s ws hint
  | 2 => checkCutEntryU true dom_323 roots_323 6 s ws hint
  | 3 => checkCutEntryU true dom_431 roots_431 6 s ws hint
  | 4 => checkCutEntryU true dom_467 roots_467 6 s ws hint
  | 5 => checkCutEntryU true dom_482 roots_482 5 s ws hint
  | 6 => checkCutEntryU true dom_476 roots_476 5 s ws hint
  | 7 => checkCutEntryU true dom_404 roots_404 5 s ws hint
  | 8 => checkCutEntryU true dom_458 roots_458 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 22 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_485 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_483 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_479 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_323 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_431 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_467 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_482 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_476 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_404 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_458 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_485 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff0000000000, 8)], [(0xf000f000000000, 4)], [(0xf000f000000000, 4), (0xff0000000000, 8)], [(0xf0f000000000, 12), (0xff0000000000, 8)], [(0xf0f000000000, 12)], [(0xc0c0c0c00000000, 2)], [(0xc0c0c0c00000000, 2), (0xff0000000000, 8)], [(0xc0c0c0c00000000, 2), (0xf000f000000000, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_485 == dom_485) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_485 goalM k ys) : RunU true dom_485 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_485 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU true dom_485 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunU true dom_485 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_485 roots_485 goal_n_485 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_485 goal_n_485 := by
    have h0 : isConstB dom_485 goal_n_485 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 32) (by decide +kernel) (by decide +kernel) hnc hr ha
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
end S_n_485
theorem low_n_485 : LowerU true dom_485 roots_485 goal_n_485 9 := S_n_485.noCircuit

def isoMv_n_647 : List (Nat × Nat) := [(0xffff0000, 16)]
theorem low_n_647 : LowerU true dom_647 roots_647 goal_n_647 9 :=
  lower_isoU isoMv_n_647 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_485

namespace S_n_728
def pairsG : List (Nat × Nat) := [(6, 7), (5, 7), (3, 7), (3, 11), (3, 19), (3, 35), (5, 13), (5, 21), (5, 37), (6, 14), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [6, 5, 3, 3, 3, 3, 5, 5, 5, 6, 9, 9, 9, 9, 10, 10, 12, 12, 17, 17, 17, 17, 18, 20, 22, 22, 22, 24, 26, 26, 26, 28, 28, 28, 33, 33, 33, 33, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [7, 7, 7, 11, 19, 35, 13, 21, 37, 14, 11, 13, 25, 41, 11, 14, 13, 14, 19, 21, 25, 49, 19, 21, 23, 30, 54, 25, 27, 30, 58, 29, 30, 60, 35, 37, 41, 49, 35, 37, 39, 46, 54, 41, 43, 46, 58, 45, 46, 60, 49, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_728.map (nrmU true dom_728 0)
def goalM : Nat := nrmU true dom_728 0 goal_n_728
def NN : Nat → Nat
  | 10 => 1
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 10, 0 => 0xf458568b
  | 11, 0 => 0xf458568b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 10, 0, 0 => 0x2c6886
  | 11, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 10 => 22
  | 11 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc000000000ffc0003fffc00000e03f803f803fc0001c38783878303c3003877407740c23d0000003c003c3dfe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffe442021200ffe4423fffc10900f23fa13fa13fe4809d3a78ba78b8bc704b977457746c63f024c99fc99fd7dff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 19
  | 10 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf458568b
  | 6, 0 => 0xf458568b
  | 7, 0 => 0xf458568b
  | 8, 0 => 0xf458568b
  | 9, 0 => 0xf458568bb6a270eeb354133e97e5dd5296e4879873b82c9d6d125cef6a8c7a7456f555cd563c2f6f4d407ed645d521092daa33372acd72651aadc44a14acaf700769550206e45a83009bbff4
  | 10, 0 => 0xb6a270eeb354133e97e5dd5296e4879873b82c9d6d125cef6a8c7a7456f555cd563c2f6f4d407ed645d521092daa33372acd72651aadc44a14acaf700769550206e45a83009bbff4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 8, 0 => 0x0
  | 9, 0 => 0x1008003008006001008003008003000000003008006003008006
  | 10, 0 => 0x2007003008005001006005008003000004001005006003003006
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_719 roots_719 9 s ws hint
  | 1 => checkCutEntryU true dom_722 roots_722 9 s ws hint
  | 2 => checkCutEntryU true dom_725 roots_725 9 s ws hint
  | 3 => checkCutEntryU true dom_701 roots_701 9 s ws hint
  | 4 => checkCutEntryU true dom_710 roots_710 9 s ws hint
  | 5 => checkCutEntryU true dom_566 roots_566 9 s ws hint
  | 6 => checkCutEntryU true dom_647 roots_647 9 s ws hint
  | 7 => checkCutEntryU true dom_485 roots_485 9 s ws hint
  | 8 => checkCutEntryU true dom_242 roots_242 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_728 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_719 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_722 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_725 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_701 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_710 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_566 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_647 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_485 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_242 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_728 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_728 == dom_728) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_728 goalM k ys) : RunU true dom_728 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_728 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
private theorem z8 : ∀ i, 0 ≤ i → i < 0 → Z 8 i = true := by omega
private theorem z9 : ∀ i, 0 ≤ i → i < 0 → Z 9 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  let cz := ori xsM; scrU true dom_728 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunU true dom_728 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := runU_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_728 roots_728 goal_n_728 12 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_728 goal_n_728 := by
    have h0 : isConstB dom_728 goal_n_728 = false := by decide +kernel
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
end S_n_728
theorem low_n_728 : LowerU true dom_728 roots_728 goal_n_728 12 := S_n_728.noCircuit

def targetF (x : Fin 6 → Bool) : Bool := Nat.testBit (4276808360 * 2 ^ 32 + 3936938112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 14]⟩], 18⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

set_option maxRecDepth 40000 in
theorem wit_eval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = targetF x := by
  decide +kernel

theorem hT6 : ∀ r : Fin 64, (18368752041396332672 : ℕ).testBit r.val = targetF (pt6 r.val) := by decide +kernel

theorem solve (s : ℕ) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 targetF s) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = targetF x :=
  lower_to_table2_notU targetF 18368752041396332672 13 wit wit_mono (by decide) wit_eval hT6
    (fun p bank hr ha => Nat.le_trans (by decide : 12 ≤ 12) (low_n_728 p bank hr ha)) s hs

end PEqualNP.Outside.L_meta_92558_aux

theorem PEqualNP.Outside.L_meta_92558 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808360 * 2 ^ 32 + 3936938112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808360 * 2 ^ 32 + 3936938112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92558_aux.solve
