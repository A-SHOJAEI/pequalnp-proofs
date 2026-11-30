import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92785_aux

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


def dom_155 : Nat := 0x33330000
def roots_155 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_209 : Nat := 0x33003300
def roots_209 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_227 : Nat := 0x30303030
def roots_227 : List Nat := [xs64.getD 0 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_235 : Nat := 0x22222222
def roots_235 : List Nat := [xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_236 : Nat := 0x33333333
def roots_236 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_296 : Nat := 0xff0000000000
def roots_296 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0]
def dom_314 : Nat := 0xf0f000000000
def roots_314 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0]
def dom_323 : Nat := 0xffff00000000
def roots_323 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_350 : Nat := 0xff000000000000
def roots_350 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0]
def dom_386 : Nat := 0xf0f000000000000
def roots_386 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0]
def dom_398 : Nat := 0x3333000000000000
def roots_398 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_402 : Nat := 0x5555000000000000
def roots_402 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_404 : Nat := 0xffff000000000000
def roots_404 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0]
def dom_422 : Nat := 0xf000f000000000
def roots_422 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 4 0]
def dom_431 : Nat := 0xff00ff00000000
def roots_431 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_440 : Nat := 0xf000f0000000000
def roots_440 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 4 0]
def dom_452 : Nat := 0x3300330000000000
def roots_452 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_456 : Nat := 0x5500550000000000
def roots_456 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_458 : Nat := 0xff00ff0000000000
def roots_458 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 4 0]
def dom_467 : Nat := 0xf0f0f0f00000000
def roots_467 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_476 : Nat := 0xf0f0f0f000000000
def roots_476 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_478 : Nat := 0x2222222200000000
def roots_478 : List Nat := [xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_479 : Nat := 0x3333333300000000
def roots_479 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_480 : Nat := 0x4444444400000000
def roots_480 : List Nat := [xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_482 : Nat := 0xcccccccc00000000
def roots_482 : List Nat := [xs64.getD 0 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_483 : Nat := 0x5555555500000000
def roots_483 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_484 : Nat := 0xaaaaaaaa00000000
def roots_484 : List Nat := [xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_485 : Nat := 0xffffffff00000000
def roots_485 : List Nat := [xs64.getD 0 0, xs64.getD 1 0, xs64.getD 2 0, xs64.getD 3 0, xs64.getD 4 0]
def dom_728 : Nat := mask64
def roots_728 : List Nat := xs64

def goal_n_155 : Nat := 0x32200000
def goal_n_235 : Nat := 0x22202000
def goal_n_227 : Nat := 0x30202000
def goal_n_209 : Nat := 0x32002000
def goal_n_236 : Nat := 0x32202000
def goal_n_483 : Nat := 0x5440400000000000
def goal_n_479 : Nat := 0x3220200000000000
def goal_n_402 : Nat := 0x5440000000000000
def goal_n_386 : Nat := 0xe08000000000000
def goal_n_350 : Nat := 0xe8000000000000
def goal_n_398 : Nat := 0x3220000000000000
def goal_n_404 : Nat := 0xfee8000000000000
def goal_n_458 : Nat := 0xfe00e80000000000
def goal_n_476 : Nat := 0xf0e0e08000000000
def goal_n_480 : Nat := 0x4440400000000000
def goal_n_482 : Nat := 0xccc8c88800000000
def goal_n_484 : Nat := 0xaaa8a88800000000
def goal_n_296 : Nat := 0xe80000000000
def goal_n_323 : Nat := 0xe88800000000
def goal_n_456 : Nat := 0x5400400000000000
def goal_n_452 : Nat := 0x3200200000000000
def goal_n_431 : Nat := 0xe8008800000000
def goal_n_422 : Nat := 0xe0008000000000
def goal_n_467 : Nat := 0xe08080800000000
def goal_n_314 : Nat := 0xe08000000000
def goal_n_440 : Nat := 0xe00080000000000
def goal_n_478 : Nat := 0x2220200000000000
def goal_n_485 : Nat := 0xfee8e88800000000
def goal_n_728 : Nat := 0xfee8e888fee0e000

namespace S_n_155
def pairsG : List (Nat × Nat) := [(20, 21), (17, 21), (17, 25), (20, 28), (24, 25), (24, 28)]
def r1sG : List Nat := [20, 17, 17, 20, 24, 24]
def r2sG : List Nat := [21, 21, 25, 28, 25, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_155.map (nrmU true dom_155 16)
def goalM : Nat := nrmU true dom_155 16 goal_n_155
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x791a1bcc
  | 3, 0 => 0x791a1bcc
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000000000303000000000000022220000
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
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_155 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_155 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x300000, 4)], [(0x2020000, 3)], [(0x2020000, 3), (0x300000, 4)], [(0x220000, 7), (0x300000, 4)], [(0x220000, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_155 == dom_155) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_155 goalM k ys) : RunU true dom_155 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_155 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  let cz := ori xsM; scrU true dom_155 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunU true dom_155 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := runU_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_155 roots_155 goal_n_155 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_155 goal_n_155 := by
    have h0 : isConstB dom_155 goal_n_155 = false := by decide +kernel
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
end S_n_155
theorem low_n_155 : LowerU true dom_155 roots_155 goal_n_155 4 := S_n_155.noCircuit

def isoMv_n_235 : List (Nat × Nat) := [(0x2222222222222222, 1), (0xaaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4), (0x3333333333333333, 2), (0xffff0000ffff, 16)]
theorem low_n_235 : LowerU true dom_235 roots_235 goal_n_235 4 :=
  lower_isoU isoMv_n_235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_227 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xf000f000f000f0, 4)]
theorem low_n_227 : LowerU true dom_227 roots_227 goal_n_227 4 :=
  lower_isoU isoMv_n_227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_209 : List (Nat × Nat) := [(0xff000000ff00, 8)]
theorem low_n_209 : LowerU true dom_209 roots_209 goal_n_209 4 :=
  lower_isoU isoMv_n_209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

namespace S_n_236
def pairsG : List (Nat × Nat) := [(12, 13), (9, 13), (5, 13), (5, 21), (9, 25), (12, 28), (17, 21), (17, 25), (20, 21), (20, 28), (24, 25), (24, 28)]
def r1sG : List Nat := [12, 9, 5, 5, 9, 12, 17, 17, 20, 20, 24, 24]
def r2sG : List Nat := [13, 13, 13, 21, 25, 28, 21, 25, 21, 28, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_236.map (nrmU true dom_236 0)
def goalM : Nat := nrmU true dom_236 0 goal_n_236
def NN : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x951ac4087f421b3605abf3cd
  | 4, 0 => 0x91b0730e69c198483a455cfa383ea28b0f12aa200382d2c6013f52d200aa0bfe
  | 5, 0 => 0x601057dc38ba5562332ba754
  | 6, 0 => 0x601057dc
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000000000003300330000000000330000000000000030303030000000003030000000000000300030000000000030000000000000002222222200000000222200000000000022002200000000002020202000000000200020000000000013330000000000001100330000000000030033000000000002222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xec834fec04eb754
  | 4, 0, 0 => 0xfec845fec765feba85ecb875fec985edcb85fec825fec815
  | 5, 0, 0 => 0xfec84fec865fedc85
  | 6, 0, 0 => 0xfec84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000c330000000000000c00000000000000032d00000000000003000000000000000021000000000000000000000000000000de00000000000000c00000000000000012000000000000000c00000000000000000000000000000fc00000000000000c330000000000000c3300000000000000de
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff80000000000000eb70000000000000eb00000000000000b6f0000000000000b680000000000000a270000000000000a2000000000000005df00000000000005d80000000000000497000000000000014f00000000000000070000000000000ff80000000000000a27000000000000049700000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 24
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8d20815
  | 3, 0 => 0x668587cd601057dc3106c4bf2dab1ddb2557b87b14abf1691071ea5b06d7596a
  | 4, 0 => 0xb399e6e18f415d196a422333601057dc5d11debe50aa0f2c433750583962320c38ba5562332ba7543131a1cf304e59852986ee1d27872b5b24385eaa1d471918123dde09120e8be70e7f50cc0ddb42e00d9798de0d4dbe360cf310360cc3be14
  | 5, 0 => 0x6a4223333962320c0d9798de0cf310360cc3be14
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x1000001000000003003003
  | 4, 0 => 0x1000001000000001000000000003003002003000000000003002001002000002003001
  | 5, 0 => 0x1001000003002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_235 roots_235 4 s ws hint
  | 1 => checkCutEntryU true dom_227 roots_227 4 s ws hint
  | 2 => checkCutEntryU true dom_155 roots_155 4 s ws hint
  | 3 => checkCutEntryU true dom_209 roots_209 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_236 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_235 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_227 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_155 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_209 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_236 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x3300, 8)], [(0x300030, 4)], [(0x300030, 4), (0x3300, 8)], [(0x3030, 12), (0x3300, 8)], [(0x3030, 12)], [(0x2020202, 3)], [(0x2020202, 3), (0x3300, 8)], [(0x2020202, 3), (0x300030, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_236 == dom_236) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_236 goalM k ys) : RunU true dom_236 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_236 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  let cz := ori xsM; scrU true dom_236 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunU true dom_236 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_236 roots_236 goal_n_236 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_236 goal_n_236 := by
    have h0 : isConstB dom_236 goal_n_236 = false := by decide +kernel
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
end S_n_236
theorem low_n_236 : LowerU true dom_236 roots_236 goal_n_236 7 := S_n_236.noCircuit

def isoMv_n_483 : List (Nat × Nat) := [(0x2222222222222222, 1), (0xffffffff, 32)]
theorem low_n_483 : LowerU true dom_483 roots_483 goal_n_483 7 :=
  lower_isoU isoMv_n_483 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_236

def isoMv_n_479 : List (Nat × Nat) := [(0xffffffff, 32)]
theorem low_n_479 : LowerU true dom_479 roots_479 goal_n_479 7 :=
  lower_isoU isoMv_n_479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_236

def isoMv_n_402 : List (Nat × Nat) := [(0x2222222222222222, 1), (0xffffffff, 32)]
theorem low_n_402 : LowerU true dom_402 roots_402 goal_n_402 4 :=
  lower_isoU isoMv_n_402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_386 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0xffffffff, 32)]
theorem low_n_386 : LowerU true dom_386 roots_386 goal_n_386 4 :=
  lower_isoU isoMv_n_386 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_350 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6), (0xffffffff, 32)]
theorem low_n_350 : LowerU true dom_350 roots_350 goal_n_350 4 :=
  lower_isoU isoMv_n_350 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_398 : List (Nat × Nat) := [(0xffffffff, 32)]
theorem low_n_398 : LowerU true dom_398 roots_398 goal_n_398 4 :=
  lower_isoU isoMv_n_398 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

namespace S_n_404
def pairsG : List (Nat × Nat) := [(50, 51), (49, 51), (49, 53), (49, 57), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [50, 49, 49, 49, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [51, 51, 53, 57, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_404.map (nrmU true dom_404 48)
def goalM : Nat := nrmU true dom_404 48 goal_n_404
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x559fc0d41d65d0431b1f7f5f
  | 4, 0 => 0x1c8c4d1b164758a50eae9aef0b523d6e07ca7cb90128e4dd
  | 5, 0 => 0x4f1bef8145ccb54929134fcc119948bb
  | 6, 0 => 0x4f1bef81
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000ffee000000000000ffcc000000000000ffaa000000000000ff00000000000000fcfc000000000000fafa000000000000f0f0000000000000eeee000000000000cccc000000000000aaaa000000000000554400000000000033320000000000003232000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xba654db83496314
  | 4, 0, 0 => 0x976545c96435964305964325b98635ba6435
  | 5, 0, 0 => 0x96434d96435976435965435
  | 6, 0, 0 => 0x96434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000e3f0000000000000e310000000000000e0e0000000000000e0000000000000001f100000000000001ce00000000000001c0000000000000003f0000000000000031000000000000000e0000000000000e310000000000000fce00000000000001ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000fff0000000000000fbb0000000000000f6f0000000000000f280000000000000df70000000000000bdf00000000000009d400000000000006ff00000000000004b3000000000000024f0000000000000db00000000000000b4c0000000000000b4c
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
  | 2 => 3
  | 3 => 8
  | 4 => 25
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x2665949621d3a41616f378ed
  | 3, 0 => 0x8cba841b4f1bef81438c347d32880a4e1e9929441490a0b304e0e688008ddd91
  | 4, 0 => 0x6d37e560605d5e7c5e6f1a2b590693fb4f1bef814a04b91145ccb5494326951e3bc9bf09333e173032d3cb6b2d8b41942b6e9c0c29134fcc28bb659c25e66b71204b31cc1f7719bc1c468332194fdfc5190914fc17018fee122c0098119948bb0c554001
  | 5, 0 => 0x6d37e560605d5e7c590693fb3bc9bf092d8b4194
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3000003
  | 3, 0 => 0x3000000002003001002003
  | 4, 0 => 0x2000003000000002002000002002002002000001000000001000001000003003000003
  | 5, 0 => 0x1001000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_402 roots_402 4 s ws hint
  | 1 => checkCutEntryU true dom_386 roots_386 4 s ws hint
  | 2 => checkCutEntryU true dom_350 roots_350 4 s ws hint
  | 3 => checkCutEntryU true dom_398 roots_398 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 12 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_404 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_402 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_386 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_350 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_398 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_404 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0000000000000, 4)], [(0xc0c000000000000, 2)], [(0xc0c000000000000, 2), (0xf0000000000000, 4)], [(0xcc000000000000, 6), (0xf0000000000000, 4)], [(0xcc000000000000, 6)], [(0x2222000000000000, 1)], [(0x2222000000000000, 1), (0xf0000000000000, 4)], [(0x2222000000000000, 1), (0xc0c000000000000, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_404 == dom_404) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_404 goalM k ys) : RunU true dom_404 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_404 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  let cz := ori xsM; scrU true dom_404 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunU true dom_404 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := runU_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_404 roots_404 goal_n_404 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_404 goal_n_404 := by
    have h0 : isConstB dom_404 goal_n_404 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_runU (r0 := 48) (by decide +kernel) (by decide +kernel) hnc hr ha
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
end S_n_404
theorem low_n_404 : LowerU true dom_404 roots_404 goal_n_404 7 := S_n_404.noCircuit

def isoMv_n_458 : List (Nat × Nat) := [(0xff000000ff00, 8)]
theorem low_n_458 : LowerU true dom_458 roots_458 goal_n_458 7 :=
  lower_isoU isoMv_n_458 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_404

def isoMv_n_476 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xf000f000f000f0, 4)]
theorem low_n_476 : LowerU true dom_476 roots_476 goal_n_476 7 :=
  lower_isoU isoMv_n_476 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_404

def isoMv_n_480 : List (Nat × Nat) := [(0x2222222222222222, 1), (0xaaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4), (0xffffffff, 32)]
theorem low_n_480 : LowerU true dom_480 roots_480 goal_n_480 4 :=
  lower_isoU isoMv_n_480 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

theorem low_n_482 : LowerU true dom_482 roots_482 goal_n_482 5 :=
  lower_sliceU (r0 := 34) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_n_480

def isoMv_n_484 : List (Nat × Nat) := [(0x2222222222222222, 1)]
theorem low_n_484 : LowerU true dom_484 roots_484 goal_n_484 5 :=
  lower_isoU isoMv_n_484 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_482

def isoMv_n_296 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc, 6), (0x3333333333333333, 2), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_296 : LowerU true dom_296 roots_296 goal_n_296 4 :=
  lower_isoU isoMv_n_296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

theorem low_n_323 : LowerU true dom_323 roots_323 goal_n_323 5 :=
  lower_sliceU (r0 := 32) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 37, 45)] (by decide +kernel) (by decide +kernel) low_n_296

def isoMv_n_456 : List (Nat × Nat) := [(0x2222222222222222, 1), (0xff000000ff00, 8), (0xffffffff, 32)]
theorem low_n_456 : LowerU true dom_456 roots_456 goal_n_456 4 :=
  lower_isoU isoMv_n_456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_452 : List (Nat × Nat) := [(0xff000000ff00, 8), (0xffffffff, 32)]
theorem low_n_452 : LowerU true dom_452 roots_452 goal_n_452 4 :=
  lower_isoU isoMv_n_452 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_431 : List (Nat × Nat) := [(0xff000000ff00, 8)]
theorem low_n_431 : LowerU true dom_431 roots_431 goal_n_431 5 :=
  lower_isoU isoMv_n_431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_323

def isoMv_n_422 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0xff000000ff00, 8), (0x3333333333333333, 2), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_422 : LowerU true dom_422 roots_422 goal_n_422 4 :=
  lower_isoU isoMv_n_422 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_467 : List (Nat × Nat) := [(0xf0f00000f0f0, 12), (0xf000f000f000f0, 4)]
theorem low_n_467 : LowerU true dom_467 roots_467 goal_n_467 5 :=
  lower_isoU isoMv_n_467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_323

def isoMv_n_314 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0x3333333333333333, 2), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_314 : LowerU true dom_314 roots_314 goal_n_314 4 :=
  lower_isoU isoMv_n_314 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_440 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c, 2), (0xff000000ff00, 8), (0xffffffff, 32)]
theorem low_n_440 : LowerU true dom_440 roots_440 goal_n_440 4 :=
  lower_isoU isoMv_n_440 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

def isoMv_n_478 : List (Nat × Nat) := [(0x2222222222222222, 1), (0xaaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4), (0x3333333333333333, 2), (0xffff0000ffff, 16), (0xffffffff, 32)]
theorem low_n_478 : LowerU true dom_478 roots_478 goal_n_478 4 :=
  lower_isoU isoMv_n_478 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n_155

namespace S_n_485
def pairsG : List (Nat × Nat) := [(34, 35), (33, 35), (41, 45), (37, 45), (37, 53), (37, 39), (38, 39), (38, 46), (38, 54), (41, 43), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [34, 33, 41, 37, 37, 37, 38, 38, 38, 41, 41, 42, 42, 42, 44, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [35, 35, 45, 45, 53, 39, 39, 46, 54, 43, 57, 43, 46, 58, 45, 46, 60, 51, 53, 57, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_485.map (nrmU true dom_485 32)
def goalM : Nat := nrmU true dom_485 32 goal_n_485
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 17
  | 7 => 17
  | 8 => 5
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x340d7da8
  | 5, 0 => 0xd630620fbcdedeeb8642480961ce12e00fa6b5b50ee7c606
  | 6, 0 => 0xe12a4dbf900ebe9e86ff8b1a723449096bc34fca48b6f0cd46fba4a3469a4b4542aada1f3035a35c220bd03c13346bd10b3e02f00af2a6ad0996eb930992bcaa0241c426
  | 7, 0 => 0xf79b61acc259de624f7f10904b34644e475c87d73b0ee8ba38540cfd2c557fb625901aa924d132192316b4131d0a52501ccee02113756d83122004740ff762f60cb20719
  | 8, 0 => 0x6a479eba4207f1db2a9c51fe1b02bf79192c0f99
  | 9, 0 => 0x192c0f99
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfccccc00000000fcccfccc00000000fafaaaaa00000000faaafaaa00000000faaaaaaa00000000f0f0f0f000000000f0f0000000000000f000f00000000000f000000000000000eeeeeeee00000000ee00ee0000000000ee00000000000000e0e0e0e000000000ddccddcc00000000dcdcdcdc00000000cf00cf0000000000cccccccc00000000aaaaaaaa000000005544444400000000550055000000000033330000000000003300330000000000303030300000000030300000000000001fff0000000000001f001f000000000011110000000000000fff0000000000000f00ff00000000000eeeeeee000000000e0eeeee0000000000eeeeee00000000
  | 0, 1 => 0xffff000000000000ffcccccc00000000ffaaaaaa00000000ff00ff0000000000ff00000000000000feeefeee00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2160f3815
  | 5, 0, 0 => 0x96268f38268596163ce69585533ce69627dd696696260f381689a58f3876
  | 6, 0, 0 => 0x2589a3ce018002589b68f59626954cf39c00216583ce596269758f39e589a64f381796269650f39e585a6163ce79626564cf39e589a58f38479626963ce19e589e71a3ce79638a16963de58a06983ce796285a3ce35e589a6523ce7
  | 6, 0, 1 => 0x2589a58f3807
  | 7, 0, 0 => 0x2589a4cf39809626923ce602589a3ce0d809626583ce602568f38c29809626913ce69626993ce31e589a3ce309702589a40f398096268f388696269958f39c096489a3ce69626964cf39e589f6993ce70258e268f398096268f3856
  | 7, 0, 1 => 0x9626973ce6
  | 8, 0, 0 => 0x9626963ce696268f38a69626983ce696268f38b602589a3ce5
  | 9, 0, 0 => 0x2589a3ce5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f039c1000000000071f9c100000000038e063e00000000000fc63e00000000000e063e000000000381c1f80000000003800000000000000001c000000000000000000000000000007e3fff0000000000003e04000000000000000000000000000001f8000000001c71f9c10000000003f1f9c1000000001c003e0400000000007039c100000000000e063e000000001c7039c1000000001c01f800000000001f8e0000000000001c01c604000000000381c0380000000003800000000000001ffe0000000000001c01fe04000000001f800000000000001ffe0000000000001c01fe0400000000007e3fff00000000007e3fff00000000007e3fff
  | 0, 1 => 0x1ffe0000000000001c7039c1000000001c0e063e000000001c01fe04000000001c00000000000000007fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bf7bbf3000000001b73fbef0000000017bf4f7f00000000169fdeff00000000169f4e7f0000000013a5d1fc0000000013a50110000000001201d08c0000000012010000000000000dfeffff000000000c48fe8c000000000c4824000000000001a4d1fc000000001b73bbe3000000001b73bbe3000000000c48be80000000000972bbe300000000049e4e7f000000001b61b180000000001a41b08000000000168d0410000000001609440c000000001285401c0000000012850010000000001fff2510000000001e492e000000000012010000000000000dfe2510000000000c48fe8c000000000dfeffff000000000c5afeef0000000001b6dbff
  | 0, 1 => 0x1fff2510000000001f7bbfe3000000001edf6e7f000000001e49fe8c000000001e492400000000001fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
  | 4 => 16
  | 5 => 132
  | 6 => 641
  | 7 => 119
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xed0259937f84cdd66f12c12461b5010e602c21bb5a8abf7a3f0b40ae2f2eb7102edb94c923ddd4cb1ffb713019c33dad192c0f990b11a9e50653dcb700ce36c0
  | 5, 0 => 0x1ff2929d1f25db8d1f0db8c71daf766b1ca8d9051c39be5a1beac79d1b7af6a71b271bda1ae152181adf72be1aaf8e731a466dca1a279f9d19f0e929196cffd319478504192c0f9918eb1d3a189199a61856db0517ea4e6f174a2afe1742520c16f1364c15246599151b15a4139602fd13441ef7114dc86711387d09100dc17e0f5d10b70f2fe9ac0f2fcd3b0e7bc8900e51ae940d96addb0d1311df0cb207190b51fa3a0ac82f570ac6b2b80ac587e90a9381af0a56e49009b511c50995a401096f3059087f89c507c545d007285b6505d9df2105b53ead0506436904ba9c0a0456fb9703aa3e7303615419035a851c02a182450251bc8b013ba1ee010bca0e
  | 5, 1 => 0x900ebe9e8cf80b1b89d70d147fcf96407ea582747d04bec578da6b7576bdc5ed768f574572ce54c7701d06946f662052691d296f676b3f5f6612f0f362bc9359628ea327627415925d489e9f5d4766a05b01ce475917880f58c53df8569a996454a2b4cc5439fc0b534bbe3b5286bfa6522f4ae44f895f494f42428e4edb36684e8b9a684d1e69ec4a32a1dd477aa5dd4675cd0d43abda2b410094063be61166387773ac378f3ca936fbbe6f3623f787349e56dc340f820733a7ac8b32fcd9a332512c992e93481e2cf914612c1265ef2ac8a94a29c9f66d281ea48c2812281b27a53d4e2601ac7225dda5b02392b3bc2316b41321ea078e21bed4a9210e87f4
  | 5, 2 => 0xdf4aee6bd4dca3cda7a6d9dca257c3b1
  | 6, 0 => 0x4b2ec3c04a5c89004a4a20a04a1196204854b1504839aa6048287d8045facd4044ff334044fa9c5042949da040d659a03d507c303b9f62303b3fa4e03b29f5303a61a1a0397e49b036aee990351ecfc034e00fc034496570332a3af032be4dd03255790031cd7f5031cba7e0319baad02f86e3602bf4d6d02bb17fc02abd7f802a76d8f0221524b0215c9a40200128c01f30cc101edf84e01cecf4b01cca9c001c5cd8701c12b5901aa1025018b6d43017b8b9501718517016ec5cc016e864e016de1c601665192011666990106650e00fcb9b400cfb4cc00b84e41007289850068b833005a1749003c3295003464f90017259b00168afb001318820005e088
  | 6, 1 => 0xa01ca1509fc277b09e21f8b09da068209b126be099fd1910981ebb4097e81be097a1797097483f9096fb83d0960e255095e339209532b940949c012091f05c9090ba41108f7eb6e08c4c0d308be66ad08b98adf08b2126c08a22b5e088e85f8087b4fce0874db7d0873cb42085d54c0083b8838082d68f9082c34890819f2f1080e612608087ce407e1e9db07c010e60772684007698a4e0740cccd071c74610703d8b506ee268406c74b7306c0617806ba5d7706afa74f069bc06c0690f626068047de0620be5705ffe42905f736af05ec3c7f05b3213405af8c93058ee8110567354f056097d70544e27604f3131704f0360004e0ad1704d438b304b50f03
  | 6, 2 => 0xef6bf910ef397930eee10160eec4d5f0ed736f80ed5bf3d0eadbec10e88b6f90e5b34720e5494740e50fa780df9a6e10df2c9450dd173f60dcb94de0dc08ce00d8596a40d5af05e0d44de370d063b860d0017800cd362210cc146a70cc09c7f0cb30da90cb207190c967c720c7de4940c707cbb0c45276d0c15f6c10c12c94f0c0f6e610c0dbd290bfee6bc0bfdcfd30bfb6f3e0bf5e11e0becbbf30bcd3c700bc823800bbc481b0bb0520b0b7e48e30b72952c0b6e2e570b5a9f670b3510ff0b31035d0b07c64f0affb9c70ace85bd0ac587e90ab8419a0a895e450a73481c0a6b7f270a5415d10a4ca2bb0a4394830a3d34780a2318660a1344a50a0987ec
  | 6, 3 => 0x1533935f14f45ffb14e9f46a14cc58bf14c6ffeb14c6024514c5726714c44b52147f467514786bcc141c1a5d13f42c6613eb33ba13d8c36613cca38e13cc301d13b62bdf13aa39a613a2e27213756d83132903921329004012f8d7cf12f318c712db5bce12d2bc5e12d26b2b12c3398c12b72a82129f0a781280800112736973125f2b0f1259780c123fc788123f6e37122004741212b69212099c6411fe61ee11ce12d6118ebb7311876800114a771a110c4dc61107537310f755db10cf12c3108921b71075de21106aec58106762b00ff762f60ff312df0fdb543c0fc979250fab1b8d0f97ff520f96f7670f5607470f4393020f1a6b240f09f09e0f08295c
  | 6, 4 => 0x1ca643a31c98a0d71c8a53371c71ab091c4b44e61c4191701c38e2251c35ca4e1c0ffb981bf7b6611bbc32111b8bcfd11b74a85a1b3f35a81b0335ca1af0a2dd1aaf8e731a99105f1a95f22c1a3dd4131a38c0391a2cb1de19fba1f019ee1a7d19e2b5ae198f8e5219732ddc192c0f9918f0245c18d663e71894ed781886e316185713971856db05184bbb0f1808a57618016aa917f686ef17f08a431779f1e716f977bc16f3b77916dfb98f169dc0b516900e521669aa061666732b165d3b20164b45ea1649496916449b301632a23b15fdcbf415f7b35e15d5f50715d41bb715ce632715bb6d9315a4733f158326c81565e01c155db01215588751154f2610
  | 6, 5 => 0x25ca2d9c258c3e09255f76992513bab324efc97724d13219248eb119248a7bad244ee67c2401838d23d17acc23a097c423705e0f2316b41322fafc4322cfdac122cb844122c9905822c09ae922803d9f226c8fa12239634e222e2fb422287e4022080e3f21f9febc21d2b7a22194c4d22167a55b2103d21220f378ba20ea009a20d8b5df20d5b870209ddb9520896a43207de41b207743ee205f309f202d7530202d579e201357ea200a9e4a20084dc820007a431ffb71301fce698a1f3f22ff1f2e02841f2c233f1f25db8d1f0de3c31ea590011e47c31d1e4696d51e432d991e2e620b1e22497e1dee26f91dda2ba81d841fdd1d6f74a51d20b71c1ca8d905
  | 6, 6 => 0x3156fda231427ec9311315e630ebaf4130ddb42d30dad09230cc01fc30a6c7a3309ed056304e65d92fc77ec52f96721b2f8063532f349a3d2ed80db22eadcc6c2e643ae42e61acc92e479dd92e223d2c2ddc6cf52d5ed7892d5dea5d2d4260042cd133252ca32f462c05767a2bab2ae32ba8cfe32b799f772b6de47b2aa9f3a32aa88c022a9099812a7ee5672a6d7e942a5c91952a1d46a229f7257b29d581cc29a3b661298ef56528e8f22928e778c328e682de27f1eeff27d8126627cd696827a57df327a1fea0279abddd27768c0f27628705276088642756ca742711c9de270d214026f1a0fc26a3d5c4262423ab2604832c25d348d025cf99bd25cbd9ea
  | 6, 7 => 0x3f3f0b013ece2cc23e54fe3f3ddf29793dc93fde3dc7a30a3db1f0c13d9ed80a3d98d2f23d805e923d62d9ba3d58322e3ce168f83cbfe8803c8a33c23c7b9cd13c62a0413c5e6cec3c13062f3b6d51a93b65e2c43b3f79073af3e7a63a9bd9333a398b0b3a2f9b5f3a2abcdd39c0ecff3896565938889c93387d99d5386ff9473863794038540cfd37eac86c37b8576436fbbe6f369c29c9363169093624926d35c4ceb5359fd0bd355e8056355d517b352eb7a43500495e34fef6a834b42cad34b0c01c349c0f263486f678347c0a03345b90c332f760b232edbaa732b0c05932884dca321f7a5031fc585631d0fdf731a1a0c431899db7316f7926315a1bf6
  | 6, 8 => 0x59fbab3c58c53df8585bdb3856845f5655da3f4e5575b7ce5572a72f55004c9c5323f0c152b57d775220a5b5516972bb4f9a22bd4f7f10904f6a24374f42428e4efa3d714e80a4274e7dd52d4e6616924e06c8204ded968a4d2dccf84d0b8a7f4ca361244bb8eb984bb20bea4b34644e4af3ee9c4a270f7b4a20a0ee49c0b0694942384f493337b748e6144a486c00d4482b139147fdb2b147abffda476025a44735f5d2472b8c4346a999ad462329c045d553e645704d3544d9829c44a0d402449b48fa446f6b8144632052444e6ee0444b76c444092f524398e82b4300fa42419a7c8841624dbb40b3beec40b2376b4097b139407ef0653fb91a493f665763
  | 6, 9 => 0xd0ff9d1dd0f98a6fd0e69143c28d2568c259de62bf214438af55e356abb42871a8c65dffa55926cba0fc777b9ac9c23b969d830491afe7248b1bc2988a8296da896f9c1e831bc15b7dbebe677c569bb67bd778157bc92dd67b890db57b37a4f67a5156ea785af2d277e2dbc57732dbbf7636fca07442dba4719f08216f24db026d4ab9fd6c9abfe36c8d43f86c816e756bbaf4316ac4d9da69726a266925932f69190df66857c9616830277d66d49896666a3089664f2280657fbfb3656edd2d64ff5ade62044c55615bffba6112f2175f58e5195f2f85f75e79ac945dcd963a5d489e9f5d13a9545ca4a6b35c984dbe5c905d995bf0cce45b5821525a0bb6f9
  | 6, 10 => 0xf79b61ac
  | 7, 0 => 0x2a264a342781d4db2760886426d1034d26a3d5c4262423ab25ab9b3f251b6d7f23b9805a22f3e1ef21e9abfe218e78102110cf011ede23741ea844d91cd769ec1b74a85a1b02bf79192c0f991856db0517f08a4317822ad8170a433f1644ed431533935f1521f7f3141c1a5d13a8b48912677f1211876800110c4dc61107537310feeebe0fab1b8d0f089a880e88b6f90e3ffb620e3a8a3e0dc047870d3d15330d36efa20d063b860b2cd4800ace85bd0a9f58980949c012090ba41108fd6e910856f7be0740cccd073ca4fc068047de0637b14605d9df2104c30bb5048287d8038f6f2402ff45ef02abd7f80279435401edd57b009ae5c9003c32950017259b
  | 7, 1 => 0xc28d2568b82e30f19a6b19628d82449f754fd8fe7361701571db37246c1e4e9a6a5f0b976a479eba69726a26666a3089664f22806018a8385f2f85f75f299cac5dcd963a58ef10a658a9bf0e585bdb385810d58e579bd6ff5755d4d55565c85953c767195132b4bc4f42428e4a79c4844a4aa55447933aaa46d89bde45522e6d43dea1bb4207f1db3e0f75a13d62d9ba3d58322e3b3f79073a0a652537eac86c375cef0036fbbe6f355e8056355d517b342c9dc932b0c059320aa9c22ed4f63a2d96685a2d4260042b2277a52a9ce9282a9c51fe2a6d7e942a3e307c
  | 8, 0 => 0xc28d2568b82e30f1666a30895f2f85f7355d517b1533935f068047de02abd7f80017259b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x320c4210c00000008410000000000014c53044130300000000010c8140c930035c90100c00c43004030031010314c00000000000c05cd0210c0000000c810a00000000000850448430305cd0210c0094304c0300
  | 5, 0 => 0x5320880000144c820300000000008c831084300000d021080415340843000000000001c00000c3100000000000140034c40200000000000300004c84200000000000280000041102000d110480cc8310843000000000000c00000c810a0000000002800044c82030000000000000000c810a0001121080400000c810c0000000002800000411040001132081000000000050001132080c000000000a00000000014c831084301
  | 5, 1 => 0x11310800002108220000000104410003144120300000000000153408430000000000000000000000d0005132080800144c82030000000000c003404020000000000028000000000a0005132080c00000421030009010480000000000000000032040000000c810a0000030840000000000050000030c40400000411020005130c808c831084300000000000140000084101000000000040004cc8200000c82008000024041204
  | 5, 2 => 0x1331c80000000000050000032040c00000000050000032841000000000000000000003c00000c81030000000001400040c92000000010440000140c9200000d210480c00000000070000000000c00044c82040009010480c000000000c0000000000000144c82030000000001c0000000000000000000180000000003000921048101534084301000133208000000000005000d010c80000000000070000000000000000c4100
  | 5, 3 => 0x133208000000000001000c530480c00048c52030001131080400000c8103000d02108000034080200000000000080032084200054d0210c0000000c810a0000000000800144c82040000000001400144c82020000032042800000c810300011310800153408430000051320810c831084301000d210080000000c81040001132080800000c81020000032040c00144c8202000d3210800000000000b00000000000000000000f
  | 5, 4 => 0x14000000000a000002104000020040200
  | 6, 0 => 0x14003208420100011310800000448720400090104808000000000a0000010c40c0000000009000003204100020c872020000000002800000811040000032040400000871030000000000400000000020001121c80c0032084200000c83108000030cc72030000010c40400340832010009330c80000000c51030000010c40000000000070000020440000000411030000000000000000841030000020c40400000c8103
  | 6, 1 => 0x21c4040024cc32000000031440c00000861010000030040400000c810a0000030c4000024cc72020000031c4100000000005000d010c80400000c71000000010440c00000c51020000032041000000c810400000000010000000000a0000010440000000000070000021040000000c41020000021c4080000043100000000000280000041104000000000300034087203000003104040000043100000000000040000000000
  | 6, 2 => 0x30c4000000000002000000000140000084101000d021080000000000030000031040000000831000000021040000000841010000000002800000411020000021c40800340832030000021040800000c31000000000000000044872020000031040000144832020000000000c00000c71030000000001000000c41000009330c80800000c41040005320c800000000000400000000008000000000a0000021c40c0000083100
  | 6, 3 => 0x21c40800000411020000032840800000c71010000020c40000000c31030000000001400000c41040000031c40800000871030000010440800000c81040000032840c00000ca103000003004000034c432000000032040c0014c832010000021c40c00044c42000000030c4000030cc72020000000001400000c81030000000003c0000087103000c331c80c00000401000000000003c00340842010000021440c0000000000
  | 6, 4 => 0x21840000000871040000032040000340832000000000001400000000030000010c404000000000a000113208080034c8720200000000000000008610000000000014000000000500000310404000000000c0000020440800000000010000010441000000861000000000000400000c41040000032840800000000050000020440800000801000000030440000000ca1030000021040000000c81010000020c4000000000000
  | 6, 5 => 0x32040800000431000000030c41400000000020000010440c00000c41000000030c40c00000c31000000031040c00000000070000021c40c00000431030000000000000240412030000032040800000000030000020c40000000841010000000001c00000c810300000000000000000000a0000000001400000c31010000021440c00000c3100000d021c80c00000000070008321c80c0000087103000000000040000000005
  | 6, 6 => 0x280000000012000d021c81000000411030000031040400000c11010000021040400000000040000030440800000c71000000021040000000c81030000020c40000000c41000008321c80c000004110000000000028000000000c0000031040400000000050000032040000000801000000020040c00000c31000000032840c00240412020000000000800000c5103000003204040000000002000002004000000000001
  | 6, 7 => 0x4310100000000014000000000c0000031040000000000010000010c40000144832030000032040000240432010000021040000340432000000000001000000411030000032040c00000000100001121080400044c4200000d021c81000000401000001121080000000801000000031440c0024c412030000031040400000000030000021040c00000c41000005330c80000000831000000010c40c0031084200
  | 6, 8 => 0x5120c80c00000c21000000010441000000811030000032c40c00000c4100000002104000024c41203000000000000034c84200000000000300000085103000003144100034c872030000000000000044c8200000933108000000000010000d010480800000000070000032840c0000083100000002184000020c872030000030c40400320842010000031c40c00000ca101000d320c80800000c31040000032040400000c8102
  | 6, 9 => 0x320408000000000a0000030041000000c31000000000000000000c41010000020c40000000841010000032040000144832020000021040400000000040000032840c00000000050000000000000000831010000000001c00000000050000020440000000c1103000933108000000000005000d320c80000000c71000000030c40400044c82020000000001400000000000000010c40400044c8200000003004000000000002
  | 6, 10 => 0x9310c80000000c31030000000001400044c82010000021840000000c81030001131080400000000020000030440000000c81030001121080000000c01000000000003000000000010000032040000000411000000000001400000851020000000000c00000c1101000003204040030cc72030000000001c002404120300000320408000000000e0000000004000000c31030000020c40000000c8102000000000080000000000
  | 6, 11 => 0x21440c00000000050000021441000000cb1010000010440c00000871030000020c40000000c81010000010c40000000401000000000002800044c42010009010480c00000c41010000032040000000000040000020c40c00000c31010000010040000000000020000000000000000411030000000001c00000c71030000020c40400000831000000021040400000000010000030440c00000c3101000003044100000040101
  | 6, 12 => 0x2400000801030000031040400000000030001121080000000000050000032040800000000070000032040c00000421020000021040400144c82040000000001400000c41000000032040c0000041104000c821080000000000060000021c408000008510200000204408000008410300000100404000000000a00000000048000000000a0000021040000000c41000000000000800000431020000020c40000000c8103
  | 6, 13 => 0x32c40c00000871000000031040000000c4101000001044000000000005000003204100000000000000533208040000084100000000000280000083100000d321080400000000070000032040c00000871000000010440c00044c42000000032040800000811020005320c80000000c11020000000002800000431000000000002800000000050000010040400000c810400000210400000000000c0000031c40c00000c4100
  | 6, 14 => 0x10040000000411000000031840000000c81030000010440000000c7102000000000480034c412020000010c40000000000110000000000000000cb1000000000003000000c31000000000004000000c8103000c421080400000841000000031c41000044c82020000010440000000c5103000d010c80000000401000000032c40400000cb1020001132080c00240412030000010440c00000c81000000000004000000c8103
  | 6, 15 => 0x310404000000000a0000020440400000000000000030c400000000000c0000021c40c003408420000093104810000004310000000318404000008410300000000008003404120300000310400000000000a0000010440c00000c81020000000000800000401000000032040c00000431000000030040400000cb1040000030040400000431000000010c404000000000a000003204040024cc42010000010440c0000040100
  | 6, 16 => 0x1400000c81020000010c40400000000040000010440000000000020000031440c00000841010000031840000000000050000000000800000c710300000000024000000000400000320408000000000a000d010c8040000042102000c831080000000000100000030c40000000c51030000010040000000851020000010441000000000000000010c40800000431000000032040c00000411040000030440400000c7102
  | 6, 17 => 0x30c4000000000002000003104000000083101000001004000014483203000d021080000044c82030000021c40c00000c31000005132081000000871020000031040c00000811000000000002800000000000000031040000000000070000000001000000c8103000003004000000041101000003104000024cc42000000000002800000000050005332080400000c8103000003104040000041104000002104000000085102
  | 6, 18 => 0x32840c00000000130000021440c00000c81020000010040000000431000000030840000000c81030000000001000000000010000010c400000000000400000314400000000000000000000000000000000a0000000000c00000c41000000010040400000c81000009310481000000000000000010c41000000c31000000000001400000000100000032040c00000c81020000030c40000000000050000000001c0000043102
  | 6, 19 => 0x28000000000a000000000040000000000000001004000000000010000d021080400000c31010000030c404000000000a000d02108000000041101000d021080400144c8204000d021080000000801010000010440000000411010000000001400000401010000020c400000000000d0000010440c00000c3100000d321080000000421030000020440c00000431010000010440c00320842010000032040000144c8202
  | 6, 20 => 0xc8103
  | 7, 0 => 0x10c40000000c71020000000000400000000070000000000c00000000000000000000800000000030000032040800000000020000010c40000000000080000000000c00000000010000000002800000000000000000000400000000050000000000c00000000000000000000000000000000000030c40c00000c71030000000000800000000030000000000000000000040000000000800000831040000030c40c0000000000
  | 7, 1 => 0x400000000030000032040400000000040000021040000000c41000000000000c00000000030000000000400000000000000000000400000c71020000000000000000000000000000000c00000411020000000002c00000000010000000000000000000020000021040400000000090000030c40000000000010000000000000000000020000000000c00000000000000021c40800000c81020000020c4000000000005
  | 7, 2 => 0x31c40c00000000000000000000000000000000000000000c00000411030000031040400000c81020000021c40c00000000010000000000c00000831000000000000800000000010000000001000000000040000010440800000000020000000001000000000000000000000c00000c81000000000000400000000030000000000400000000040000000001800000000030000000001000000000030000000000c00000c3102
  | 7, 3 => 0x400000000000000032040000000c41000000000000000000431000000000000400000000030000000000000000411020000000000800000000000000000000400000000000000000000c00000000050000000000c00000431000000000001c00000c81010000000000000000c8100
  | 8, 0 => 0x400000000020000000000000000000030000000000000000000010000000000c0000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntryU true dom_483 roots_483 7 s ws hint
  | 1 => checkCutEntryU true dom_479 roots_479 7 s ws hint
  | 2 => checkCutEntryU true dom_404 roots_404 7 s ws hint
  | 3 => checkCutEntryU true dom_458 roots_458 7 s ws hint
  | 4 => checkCutEntryU true dom_476 roots_476 7 s ws hint
  | 5 => checkCutEntryU true dom_484 roots_484 5 s ws hint
  | 6 => checkCutEntryU true dom_480 roots_480 4 s ws hint
  | 7 => checkCutEntryU true dom_323 roots_323 5 s ws hint
  | 8 => checkCutEntryU true dom_456 roots_456 4 s ws hint
  | 9 => checkCutEntryU true dom_452 roots_452 4 s ws hint
  | 10 => checkCutEntryU true dom_431 roots_431 5 s ws hint
  | 11 => checkCutEntryU true dom_422 roots_422 4 s ws hint
  | 12 => checkCutEntryU true dom_467 roots_467 5 s ws hint
  | 13 => checkCutEntryU true dom_350 roots_350 4 s ws hint
  | 14 => checkCutEntryU true dom_296 roots_296 4 s ws hint
  | 15 => checkCutEntryU true dom_482 roots_482 5 s ws hint
  | 16 => checkCutEntryU true dom_386 roots_386 4 s ws hint
  | 17 => checkCutEntryU true dom_314 roots_314 4 s ws hint
  | 18 => checkCutEntryU true dom_440 roots_440 4 s ws hint
  | 19 => checkCutEntryU true dom_478 roots_478 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 42 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {k ys} (h : cutHitH k (hk 0 ys) ys = true) : ¬ RunU true dom_485 goalM k ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_483 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_479 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_404 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_458 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_476 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_484 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_480 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_323 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_456 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_452 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_431 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_422 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_467 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_350 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_296 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_482 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_386 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_314 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_440 _ hc
  · exact checkCutEntryU_sound (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) low_n_478 _ hc
  · contradiction
theorem cutHit_sound {k ys} (h : cutHit k ys = true) : ¬ RunU true dom_485 goalM k ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff0000000000, 8)], [(0xf000f000000000, 4)], [(0xf000f000000000, 4), (0xff0000000000, 8)], [(0xf0f000000000, 12), (0xff0000000000, 8)], [(0xf0f000000000, 12)], [(0x2222222200000000, 1)], [(0x2222222200000000, 1), (0xff0000000000, 8)], [(0x2222222200000000, 1), (0xf000f000000000, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_485 == dom_485) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {k ys} (h : RunU true dom_485 goalM k ys) : RunU true dom_485 goalM k (ori ys) :=
  pickMin_runU 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := barU true dom_485 goalM mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 5 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 0 = true)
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
  let cz := ori xsM; scrU true dom_485 goalM s pool6G xsM || cutHit s cz || foundH SS NN htAt idxH s (hk 0 cz) cz
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → coversPU true pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunU true dom_485 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := runU_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; dsimp only at hr
  rw [scrU_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barU_all (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1.1 (RunU.perm hf.2 (ori_ok h))
theorem noCircuit : LowerU true dom_485 roots_485 goal_n_485 10 := by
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
theorem low_n_485 : LowerU true dom_485 roots_485 goal_n_485 10 := S_n_485.noCircuit

theorem low_n_728 : LowerU true dom_728 roots_728 goal_n_728 11 :=
  lower_sliceU (r0 := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_n_485

def targetF (x : Fin 6 → Bool) : Bool := Nat.testBit (4276676744 * 2 ^ 32 + 4276150272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩], 16⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

set_option maxRecDepth 40000 in
theorem wit_eval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = targetF x := by
  decide +kernel

theorem hT6 : ∀ r : Fin 64, (18368186755319914496 : ℕ).testBit r.val = targetF (pt6 r.val) := by decide +kernel

theorem solve (s : ℕ) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 targetF s) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = targetF x :=
  lower_to_table2_notU targetF 18368186755319914496 11 wit wit_mono (by decide) wit_eval hT6
    (fun p bank hr ha => Nat.le_trans (by decide : 10 ≤ 11) (low_n_728 p bank hr ha)) s hs

end PEqualNP.Outside.L_meta_92785_aux

theorem PEqualNP.Outside.L_meta_92785 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676744 * 2 ^ 32 + 4276150272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676744 * 2 ^ 32 + 4276150272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92785_aux.solve
