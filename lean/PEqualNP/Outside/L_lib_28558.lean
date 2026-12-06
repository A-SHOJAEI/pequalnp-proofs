import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28558_aux

def RingF : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def ClsF : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def ClsN : List (Finset (ℕ × Bool)) := [
  ({(0, true)} : Finset (ℕ × Bool)),
  ({(1, false)} : Finset (ℕ × Bool)),
  ({(0, false), (1, true), (14, true)} : Finset (ℕ × Bool)),
  ({(1, false), (2, true)} : Finset (ℕ × Bool)),
  ({(2, false), (3, true), (16, true)} : Finset (ℕ × Bool)),
  ({(3, false), (4, true)} : Finset (ℕ × Bool)),
  ({(4, false), (5, true), (18, true)} : Finset (ℕ × Bool)),
  ({(5, false), (6, true)} : Finset (ℕ × Bool)),
  ({(6, false), (7, true), (20, true)} : Finset (ℕ × Bool)),
  ({(7, false), (8, true)} : Finset (ℕ × Bool)),
  ({(8, false), (9, true), (22, true)} : Finset (ℕ × Bool)),
  ({(9, false), (10, true)} : Finset (ℕ × Bool)),
  ({(10, false), (11, true), (24, true)} : Finset (ℕ × Bool)),
  ({(11, false), (12, true)} : Finset (ℕ × Bool)),
  ({(12, false), (13, true), (26, true)} : Finset (ℕ × Bool)),
  ({(0, true), (13, false)} : Finset (ℕ × Bool)),
  ({(14, false), (15, true), (28, true)} : Finset (ℕ × Bool)),
  ({(1, true), (15, false), (16, true)} : Finset (ℕ × Bool)),
  ({(16, false), (17, true), (30, true)} : Finset (ℕ × Bool)),
  ({(3, true), (17, false), (18, true)} : Finset (ℕ × Bool)),
  ({(18, false), (19, true), (32, true)} : Finset (ℕ × Bool)),
  ({(5, true), (19, false), (20, true)} : Finset (ℕ × Bool)),
  ({(20, false), (21, true), (34, true)} : Finset (ℕ × Bool)),
  ({(7, true), (21, false), (22, true)} : Finset (ℕ × Bool)),
  ({(22, false), (23, true), (36, true)} : Finset (ℕ × Bool)),
  ({(9, true), (23, false), (24, true)} : Finset (ℕ × Bool)),
  ({(24, false), (25, true), (38, true)} : Finset (ℕ × Bool)),
  ({(11, true), (25, false), (26, true)} : Finset (ℕ × Bool)),
  ({(26, false), (27, true), (40, true)} : Finset (ℕ × Bool)),
  ({(13, true), (14, true), (27, false)} : Finset (ℕ × Bool)),
  ({(28, false), (29, true), (42, true)} : Finset (ℕ × Bool)),
  ({(15, true), (29, false), (30, true)} : Finset (ℕ × Bool)),
  ({(30, false), (31, true), (44, true)} : Finset (ℕ × Bool)),
  ({(17, true), (31, false), (32, true)} : Finset (ℕ × Bool)),
  ({(32, false), (33, true), (46, true)} : Finset (ℕ × Bool)),
  ({(19, true), (33, false), (34, true)} : Finset (ℕ × Bool)),
  ({(34, false), (35, true), (48, true)} : Finset (ℕ × Bool)),
  ({(21, true), (35, false), (36, true)} : Finset (ℕ × Bool)),
  ({(36, false), (37, true), (50, true)} : Finset (ℕ × Bool)),
  ({(23, true), (37, false), (38, true)} : Finset (ℕ × Bool)),
  ({(38, false), (39, true), (52, true)} : Finset (ℕ × Bool)),
  ({(25, true), (39, false), (40, true)} : Finset (ℕ × Bool)),
  ({(40, false), (41, true), (54, true)} : Finset (ℕ × Bool)),
  ({(27, true), (28, true), (41, false)} : Finset (ℕ × Bool)),
  ({(42, false), (43, true), (56, true)} : Finset (ℕ × Bool)),
  ({(29, true), (43, false), (44, true)} : Finset (ℕ × Bool)),
  ({(44, false), (45, true), (58, true)} : Finset (ℕ × Bool)),
  ({(31, true), (45, false), (46, true)} : Finset (ℕ × Bool)),
  ({(46, false), (47, true), (60, true)} : Finset (ℕ × Bool)),
  ({(33, true), (47, false), (48, true)} : Finset (ℕ × Bool)),
  ({(48, false), (49, true), (62, true)} : Finset (ℕ × Bool)),
  ({(35, true), (49, false), (50, true)} : Finset (ℕ × Bool)),
  ({(50, false), (51, true), (64, true)} : Finset (ℕ × Bool)),
  ({(37, true), (51, false), (52, true)} : Finset (ℕ × Bool)),
  ({(52, false), (53, true), (66, true)} : Finset (ℕ × Bool)),
  ({(39, true), (53, false), (54, true)} : Finset (ℕ × Bool)),
  ({(54, false), (55, true), (68, true)} : Finset (ℕ × Bool)),
  ({(41, true), (42, true), (55, false)} : Finset (ℕ × Bool)),
  ({(56, false), (57, true), (70, true)} : Finset (ℕ × Bool)),
  ({(43, true), (57, false), (58, true)} : Finset (ℕ × Bool)),
  ({(58, false), (59, true), (72, true)} : Finset (ℕ × Bool)),
  ({(45, true), (59, false), (60, true)} : Finset (ℕ × Bool)),
  ({(60, false), (61, true), (74, true)} : Finset (ℕ × Bool)),
  ({(47, true), (61, false), (62, true)} : Finset (ℕ × Bool)),
  ({(62, false), (63, true), (76, true)} : Finset (ℕ × Bool)),
  ({(49, true), (63, false), (64, true)} : Finset (ℕ × Bool)),
  ({(64, false), (65, true), (78, true)} : Finset (ℕ × Bool)),
  ({(51, true), (65, false), (66, true)} : Finset (ℕ × Bool)),
  ({(66, false), (67, true), (80, true)} : Finset (ℕ × Bool)),
  ({(53, true), (67, false), (68, true)} : Finset (ℕ × Bool)),
  ({(68, false), (69, true), (82, true)} : Finset (ℕ × Bool)),
  ({(55, true), (56, true), (69, false)} : Finset (ℕ × Bool)),
  ({(70, false), (71, true), (84, true)} : Finset (ℕ × Bool)),
  ({(57, true), (71, false), (72, true)} : Finset (ℕ × Bool)),
  ({(72, false), (73, true), (86, true)} : Finset (ℕ × Bool)),
  ({(59, true), (73, false), (74, true)} : Finset (ℕ × Bool)),
  ({(74, false), (75, true), (88, true)} : Finset (ℕ × Bool)),
  ({(61, true), (75, false), (76, true)} : Finset (ℕ × Bool)),
  ({(76, false), (77, true), (90, true)} : Finset (ℕ × Bool)),
  ({(63, true), (77, false), (78, true)} : Finset (ℕ × Bool)),
  ({(78, false), (79, true), (92, true)} : Finset (ℕ × Bool)),
  ({(65, true), (79, false), (80, true)} : Finset (ℕ × Bool)),
  ({(80, false), (81, true), (94, true)} : Finset (ℕ × Bool)),
  ({(67, true), (81, false), (82, true)} : Finset (ℕ × Bool)),
  ({(82, false), (83, true), (96, true)} : Finset (ℕ × Bool)),
  ({(69, true), (70, true), (83, false)} : Finset (ℕ × Bool)),
  ({(84, false), (85, true)} : Finset (ℕ × Bool)),
  ({(71, true), (85, false), (86, true)} : Finset (ℕ × Bool)),
  ({(86, false), (87, true)} : Finset (ℕ × Bool)),
  ({(73, true), (87, false), (88, true)} : Finset (ℕ × Bool)),
  ({(88, false), (89, true)} : Finset (ℕ × Bool)),
  ({(75, true), (89, false), (90, true)} : Finset (ℕ × Bool)),
  ({(90, false), (91, true)} : Finset (ℕ × Bool)),
  ({(77, true), (91, false), (92, true)} : Finset (ℕ × Bool)),
  ({(92, false), (93, true)} : Finset (ℕ × Bool)),
  ({(79, true), (93, false), (94, true)} : Finset (ℕ × Bool)),
  ({(94, false), (95, true)} : Finset (ℕ × Bool)),
  ({(81, true), (95, false), (96, true)} : Finset (ℕ × Bool)),
  ({(96, false), (97, true)} : Finset (ℕ × Bool)),
  ({(83, true), (84, true), (97, false)} : Finset (ℕ × Bool)),
  ({(0, true), (1, false), (14, false)} : Finset (ℕ × Bool)),
  ({(1, true), (2, false)} : Finset (ℕ × Bool)),
  ({(2, true), (3, false), (16, false)} : Finset (ℕ × Bool)),
  ({(3, true), (4, false)} : Finset (ℕ × Bool)),
  ({(4, true), (5, false), (18, false)} : Finset (ℕ × Bool)),
  ({(5, true), (6, false)} : Finset (ℕ × Bool)),
  ({(6, true), (7, false), (20, false)} : Finset (ℕ × Bool)),
  ({(7, true), (8, false)} : Finset (ℕ × Bool)),
  ({(8, true), (9, false), (22, false)} : Finset (ℕ × Bool)),
  ({(9, true), (10, false)} : Finset (ℕ × Bool)),
  ({(10, true), (11, false), (24, false)} : Finset (ℕ × Bool)),
  ({(11, true), (12, false)} : Finset (ℕ × Bool)),
  ({(12, true), (13, false), (26, false)} : Finset (ℕ × Bool)),
  ({(0, false), (13, true)} : Finset (ℕ × Bool)),
  ({(14, true), (15, false), (28, false)} : Finset (ℕ × Bool)),
  ({(1, false), (15, true), (16, false)} : Finset (ℕ × Bool)),
  ({(16, true), (17, false), (30, false)} : Finset (ℕ × Bool)),
  ({(3, false), (17, true), (18, false)} : Finset (ℕ × Bool)),
  ({(18, true), (19, false), (32, false)} : Finset (ℕ × Bool)),
  ({(5, false), (19, true), (20, false)} : Finset (ℕ × Bool)),
  ({(20, true), (21, false), (34, false)} : Finset (ℕ × Bool)),
  ({(7, false), (21, true), (22, false)} : Finset (ℕ × Bool)),
  ({(22, true), (23, false), (36, false)} : Finset (ℕ × Bool)),
  ({(9, false), (23, true), (24, false)} : Finset (ℕ × Bool)),
  ({(24, true), (25, false), (38, false)} : Finset (ℕ × Bool)),
  ({(11, false), (25, true), (26, false)} : Finset (ℕ × Bool)),
  ({(26, true), (27, false), (40, false)} : Finset (ℕ × Bool)),
  ({(13, false), (14, false), (27, true)} : Finset (ℕ × Bool)),
  ({(28, true), (29, false), (42, false)} : Finset (ℕ × Bool)),
  ({(15, false), (29, true), (30, false)} : Finset (ℕ × Bool)),
  ({(30, true), (31, false), (44, false)} : Finset (ℕ × Bool)),
  ({(17, false), (31, true), (32, false)} : Finset (ℕ × Bool)),
  ({(32, true), (33, false), (46, false)} : Finset (ℕ × Bool)),
  ({(19, false), (33, true), (34, false)} : Finset (ℕ × Bool)),
  ({(34, true), (35, false), (48, false)} : Finset (ℕ × Bool)),
  ({(21, false), (35, true), (36, false)} : Finset (ℕ × Bool)),
  ({(36, true), (37, false), (50, false)} : Finset (ℕ × Bool)),
  ({(23, false), (37, true), (38, false)} : Finset (ℕ × Bool)),
  ({(38, true), (39, false), (52, false)} : Finset (ℕ × Bool)),
  ({(25, false), (39, true), (40, false)} : Finset (ℕ × Bool)),
  ({(40, true), (41, false), (54, false)} : Finset (ℕ × Bool)),
  ({(27, false), (28, false), (41, true)} : Finset (ℕ × Bool)),
  ({(42, true), (43, false), (56, false)} : Finset (ℕ × Bool)),
  ({(29, false), (43, true), (44, false)} : Finset (ℕ × Bool)),
  ({(44, true), (45, false), (58, false)} : Finset (ℕ × Bool)),
  ({(31, false), (45, true), (46, false)} : Finset (ℕ × Bool)),
  ({(46, true), (47, false), (60, false)} : Finset (ℕ × Bool)),
  ({(33, false), (47, true), (48, false)} : Finset (ℕ × Bool)),
  ({(48, true), (49, false), (62, false)} : Finset (ℕ × Bool)),
  ({(35, false), (49, true), (50, false)} : Finset (ℕ × Bool)),
  ({(50, true), (51, false), (64, false)} : Finset (ℕ × Bool)),
  ({(37, false), (51, true), (52, false)} : Finset (ℕ × Bool)),
  ({(52, true), (53, false), (66, false)} : Finset (ℕ × Bool)),
  ({(39, false), (53, true), (54, false)} : Finset (ℕ × Bool)),
  ({(54, true), (55, false), (68, false)} : Finset (ℕ × Bool)),
  ({(41, false), (42, false), (55, true)} : Finset (ℕ × Bool)),
  ({(56, true), (57, false), (70, false)} : Finset (ℕ × Bool)),
  ({(43, false), (57, true), (58, false)} : Finset (ℕ × Bool)),
  ({(58, true), (59, false), (72, false)} : Finset (ℕ × Bool)),
  ({(45, false), (59, true), (60, false)} : Finset (ℕ × Bool)),
  ({(60, true), (61, false), (74, false)} : Finset (ℕ × Bool)),
  ({(47, false), (61, true), (62, false)} : Finset (ℕ × Bool)),
  ({(62, true), (63, false), (76, false)} : Finset (ℕ × Bool)),
  ({(49, false), (63, true), (64, false)} : Finset (ℕ × Bool)),
  ({(64, true), (65, false), (78, false)} : Finset (ℕ × Bool)),
  ({(51, false), (65, true), (66, false)} : Finset (ℕ × Bool)),
  ({(66, true), (67, false), (80, false)} : Finset (ℕ × Bool)),
  ({(53, false), (67, true), (68, false)} : Finset (ℕ × Bool)),
  ({(68, true), (69, false), (82, false)} : Finset (ℕ × Bool)),
  ({(55, false), (56, false), (69, true)} : Finset (ℕ × Bool)),
  ({(70, true), (71, false), (84, false)} : Finset (ℕ × Bool)),
  ({(57, false), (71, true), (72, false)} : Finset (ℕ × Bool)),
  ({(72, true), (73, false), (86, false)} : Finset (ℕ × Bool)),
  ({(59, false), (73, true), (74, false)} : Finset (ℕ × Bool)),
  ({(74, true), (75, false), (88, false)} : Finset (ℕ × Bool)),
  ({(61, false), (75, true), (76, false)} : Finset (ℕ × Bool)),
  ({(76, true), (77, false), (90, false)} : Finset (ℕ × Bool)),
  ({(63, false), (77, true), (78, false)} : Finset (ℕ × Bool)),
  ({(78, true), (79, false), (92, false)} : Finset (ℕ × Bool)),
  ({(65, false), (79, true), (80, false)} : Finset (ℕ × Bool)),
  ({(80, true), (81, false), (94, false)} : Finset (ℕ × Bool)),
  ({(67, false), (81, true), (82, false)} : Finset (ℕ × Bool)),
  ({(82, true), (83, false), (96, false)} : Finset (ℕ × Bool)),
  ({(69, false), (70, false), (83, true)} : Finset (ℕ × Bool)),
  ({(84, true), (85, false)} : Finset (ℕ × Bool)),
  ({(71, false), (85, true), (86, false)} : Finset (ℕ × Bool)),
  ({(86, true), (87, false)} : Finset (ℕ × Bool)),
  ({(73, false), (87, true), (88, false)} : Finset (ℕ × Bool)),
  ({(88, true), (89, false)} : Finset (ℕ × Bool)),
  ({(75, false), (89, true), (90, false)} : Finset (ℕ × Bool)),
  ({(90, true), (91, false)} : Finset (ℕ × Bool)),
  ({(77, false), (91, true), (92, false)} : Finset (ℕ × Bool)),
  ({(92, true), (93, false)} : Finset (ℕ × Bool)),
  ({(79, false), (93, true), (94, false)} : Finset (ℕ × Bool)),
  ({(94, true), (95, false)} : Finset (ℕ × Bool)),
  ({(81, false), (95, true), (96, false)} : Finset (ℕ × Bool)),
  ({(96, true), (97, false)} : Finset (ℕ × Bool)),
  ({(83, false), (84, false), (97, true)} : Finset (ℕ × Bool))]

lemma cls_eq : ClsF (RingF 7 14) 0 1 = ClsN := by decide

def Clo (R : Finset (ℕ × Bool) → Prop) : Prop :=
  ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 6 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))

lemma st {R : Finset (ℕ × Bool) → Prop} (hres : Clo R) {C1 C2 C : Finset (ℕ × Bool)}
    (h1 : R C1) (h2 : R C2) (x : ℕ)
    (h : (x, true) ∈ C1 ∧ (x, false) ∈ C2 ∧ C1.erase (x, true) ∪ C2.erase (x, false) = C ∧
      (∀ p ∈ C, (p.1, !p.2) ∉ C) ∧ C.card ≤ 6) : R C := by
  obtain ⟨a, b, e, nt, c⟩ := h
  have := hres C1 C2 x h1 h2 a b (by rw [e]; rintro ⟨y, hy1, hy2⟩; exact nt _ hy1 hy2)
    (by rw [e]; exact c)
  rwa [e] at this

section steps
variable (R : Finset (ℕ × Bool) → Prop) (hF : ∀ D ∈ ClsN, R D) (hres : Clo R)
include hF hres

lemma c0 : R {(1, false)} := hF _ (by decide)
lemma c1 : R {(1, true), (2, false)} := hF _ (by decide)
lemma c2 : R {(2, false)} :=
  st hres (c1 R hF hres) (c0 R hF hres) 1 (by decide)
lemma c3 : R {(2, true), (3, false), (16, false)} := hF _ (by decide)
lemma c4 : R {(3, false), (16, false)} :=
  st hres (c3 R hF hres) (c2 R hF hres) 2 (by decide)
lemma c5 : R {(16, true), (17, false), (30, false)} := hF _ (by decide)
lemma c6 : R {(3, false), (17, false), (30, false)} :=
  st hres (c5 R hF hres) (c4 R hF hres) 16 (by decide)
lemma c7 : R {(3, true), (4, false)} := hF _ (by decide)
lemma c8 : R {(4, true), (5, false), (18, false)} := hF _ (by decide)
lemma c9 : R {(5, true), (6, false)} := hF _ (by decide)
lemma c10 : R {(6, true), (7, false), (20, false)} := hF _ (by decide)
lemma c11 : R {(7, true), (8, false)} := hF _ (by decide)
lemma c12 : R {(8, true), (9, false), (22, false)} := hF _ (by decide)
lemma c13 : R {(9, true), (10, false)} := hF _ (by decide)
lemma c14 : R {(10, true), (11, false), (24, false)} := hF _ (by decide)
lemma c15 : R {(11, true), (12, false)} := hF _ (by decide)
lemma c16 : R {(12, true), (13, false), (26, false)} := hF _ (by decide)
lemma c17 : R {(0, false), (13, true)} := hF _ (by decide)
lemma c18 : R {(0, true)} := hF _ (by decide)
lemma c19 : R {(13, true)} :=
  st hres (c18 R hF hres) (c17 R hF hres) 0 (by decide)
lemma c20 : R {(12, true), (26, false)} :=
  st hres (c19 R hF hres) (c16 R hF hres) 13 (by decide)
lemma c21 : R {(11, true), (26, false)} :=
  st hres (c20 R hF hres) (c15 R hF hres) 12 (by decide)
lemma c22 : R {(11, true), (25, false), (26, true)} := hF _ (by decide)
lemma c23 : R {(11, true), (25, false)} :=
  st hres (c22 R hF hres) (c21 R hF hres) 26 (by decide)
lemma c24 : R {(11, false), (25, true), (26, false)} := hF _ (by decide)
lemma c25 : R {(25, true), (26, false)} :=
  st hres (c21 R hF hres) (c24 R hF hres) 11 (by decide)
lemma c26 : R {(26, true), (27, false), (40, false)} := hF _ (by decide)
lemma c27 : R {(13, false), (14, false), (27, true)} := hF _ (by decide)
lemma c28 : R {(14, false), (27, true)} :=
  st hres (c19 R hF hres) (c27 R hF hres) 13 (by decide)
lemma c29 : R {(0, false), (1, true), (14, true)} := hF _ (by decide)
lemma c30 : R {(0, false), (14, true)} :=
  st hres (c29 R hF hres) (c0 R hF hres) 1 (by decide)
lemma c31 : R {(14, true)} :=
  st hres (c18 R hF hres) (c30 R hF hres) 0 (by decide)
lemma c32 : R {(27, true)} :=
  st hres (c31 R hF hres) (c28 R hF hres) 14 (by decide)
lemma c33 : R {(26, true), (40, false)} :=
  st hres (c32 R hF hres) (c26 R hF hres) 27 (by decide)
lemma c34 : R {(25, true), (40, false)} :=
  st hres (c33 R hF hres) (c25 R hF hres) 26 (by decide)
lemma c35 : R {(25, true), (39, false), (40, true)} := hF _ (by decide)
lemma c36 : R {(25, true), (39, false)} :=
  st hres (c35 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c37 : R {(11, true), (39, false)} :=
  st hres (c36 R hF hres) (c23 R hF hres) 25 (by decide)
lemma c38 : R {(10, true), (24, false), (39, false)} :=
  st hres (c37 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c39 : R {(24, true), (25, false), (38, false)} := hF _ (by decide)
lemma c40 : R {(24, true), (38, false), (39, false)} :=
  st hres (c36 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c41 : R {(38, true), (39, false), (52, false)} := hF _ (by decide)
lemma c42 : R {(24, true), (39, false), (52, false)} :=
  st hres (c41 R hF hres) (c40 R hF hres) 38 (by decide)
lemma c43 : R {(10, true), (39, false), (52, false)} :=
  st hres (c42 R hF hres) (c38 R hF hres) 24 (by decide)
lemma c44 : R {(25, false), (39, true), (40, false)} := hF _ (by decide)
lemma c45 : R {(39, true), (40, false)} :=
  st hres (c34 R hF hres) (c44 R hF hres) 25 (by decide)
lemma c46 : R {(40, true), (41, false), (54, false)} := hF _ (by decide)
lemma c47 : R {(27, false), (28, false), (41, true)} := hF _ (by decide)
lemma c48 : R {(28, false), (41, true)} :=
  st hres (c32 R hF hres) (c47 R hF hres) 27 (by decide)
lemma c49 : R {(28, true), (29, false), (42, false)} := hF _ (by decide)
lemma c50 : R {(42, true), (43, false), (56, false)} := hF _ (by decide)
lemma c51 : R {(28, true), (29, false), (43, false), (56, false)} :=
  st hres (c50 R hF hres) (c49 R hF hres) 42 (by decide)
lemma c52 : R {(15, false), (29, true), (30, false)} := hF _ (by decide)
lemma c53 : R {(30, true), (31, false), (44, false)} := hF _ (by decide)
lemma c54 : R {(44, true), (45, false), (58, false)} := hF _ (by decide)
lemma c55 : R {(30, true), (31, false), (45, false), (58, false)} :=
  st hres (c54 R hF hres) (c53 R hF hres) 44 (by decide)
lemma c56 : R {(17, false), (31, true), (32, false)} := hF _ (by decide)
lemma c57 : R {(32, true), (33, false), (46, false)} := hF _ (by decide)
lemma c58 : R {(19, false), (33, true), (34, false)} := hF _ (by decide)
lemma c59 : R {(34, true), (35, false), (48, false)} := hF _ (by decide)
lemma c60 : R {(21, false), (35, true), (36, false)} := hF _ (by decide)
lemma c61 : R {(36, true), (37, false), (50, false)} := hF _ (by decide)
lemma c62 : R {(23, false), (37, true), (38, false)} := hF _ (by decide)
lemma c63 : R {(10, true), (24, false), (25, false)} :=
  st hres (c23 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c64 : R {(24, false), (25, true), (38, true)} := hF _ (by decide)
lemma c65 : R {(10, true), (24, false), (38, true)} :=
  st hres (c64 R hF hres) (c63 R hF hres) 25 (by decide)
lemma c66 : R {(9, true), (24, false), (38, true)} :=
  st hres (c65 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c67 : R {(9, true), (23, false), (24, true)} := hF _ (by decide)
lemma c68 : R {(9, true), (23, false), (38, true)} :=
  st hres (c67 R hF hres) (c66 R hF hres) 24 (by decide)
lemma c69 : R {(9, true), (23, false), (37, true)} :=
  st hres (c68 R hF hres) (c62 R hF hres) 38 (by decide)
lemma c70 : R {(22, false), (23, true), (36, true)} := hF _ (by decide)
lemma c71 : R {(9, true), (22, false), (36, true), (37, true)} :=
  st hres (c70 R hF hres) (c69 R hF hres) 23 (by decide)
lemma c72 : R {(8, true), (22, false), (36, true), (37, true)} :=
  st hres (c71 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c73 : R {(8, true), (22, false), (36, true), (50, false)} :=
  st hres (c72 R hF hres) (c61 R hF hres) 37 (by decide)
lemma c74 : R {(7, false), (8, true)} := hF _ (by decide)
lemma c75 : R {(7, true), (21, false), (22, true)} := hF _ (by decide)
lemma c76 : R {(8, true), (21, false), (22, true)} :=
  st hres (c75 R hF hres) (c74 R hF hres) 7 (by decide)
lemma c77 : R {(8, true), (21, false), (36, true), (50, false)} :=
  st hres (c76 R hF hres) (c73 R hF hres) 22 (by decide)
lemma c78 : R {(7, true), (21, false), (36, true), (50, false)} :=
  st hres (c77 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c79 : R {(7, true), (21, false), (35, true), (50, false)} :=
  st hres (c78 R hF hres) (c60 R hF hres) 36 (by decide)
lemma c80 : R {(35, true), (49, false), (50, true)} := hF _ (by decide)
lemma c81 : R {(7, true), (21, false), (35, true), (49, false)} :=
  st hres (c80 R hF hres) (c79 R hF hres) 50 (by decide)
lemma c82 : R {(35, false), (49, true), (50, false)} := hF _ (by decide)
lemma c83 : R {(21, false), (36, false), (49, true), (50, false)} :=
  st hres (c60 R hF hres) (c82 R hF hres) 35 (by decide)
lemma c84 : R {(7, true), (21, false), (49, true), (50, false)} :=
  st hres (c78 R hF hres) (c83 R hF hres) 36 (by decide)
lemma c85 : R {(50, true), (51, false), (64, false)} := hF _ (by decide)
lemma c86 : R {(37, false), (51, true), (52, false)} := hF _ (by decide)
lemma c87 : R {(10, true), (25, false), (38, false)} :=
  st hres (c39 R hF hres) (c63 R hF hres) 24 (by decide)
lemma c88 : R {(38, false), (39, true), (52, true)} := hF _ (by decide)
lemma c89 : R {(25, true), (38, false), (52, true)} :=
  st hres (c88 R hF hres) (c36 R hF hres) 39 (by decide)
lemma c90 : R {(10, true), (38, false), (52, true)} :=
  st hres (c89 R hF hres) (c87 R hF hres) 25 (by decide)
lemma c91 : R {(9, true), (38, false), (52, true)} :=
  st hres (c90 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c92 : R {(23, true), (37, false), (38, true)} := hF _ (by decide)
lemma c93 : R {(9, true), (37, false), (38, true)} :=
  st hres (c92 R hF hres) (c68 R hF hres) 23 (by decide)
lemma c94 : R {(9, true), (37, false), (52, true)} :=
  st hres (c93 R hF hres) (c91 R hF hres) 38 (by decide)
lemma c95 : R {(9, true), (37, false), (51, true)} :=
  st hres (c94 R hF hres) (c86 R hF hres) 52 (by decide)
lemma c96 : R {(9, true), (37, false), (50, true), (64, false)} :=
  st hres (c95 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c97 : R {(36, false), (37, true), (50, true)} := hF _ (by decide)
lemma c98 : R {(22, false), (23, true), (37, true), (50, true)} :=
  st hres (c70 R hF hres) (c97 R hF hres) 36 (by decide)
lemma c99 : R {(9, true), (22, false), (37, true), (50, true)} :=
  st hres (c98 R hF hres) (c69 R hF hres) 23 (by decide)
lemma c100 : R {(9, true), (22, false), (50, true), (64, false)} :=
  st hres (c99 R hF hres) (c96 R hF hres) 37 (by decide)
lemma c101 : R {(8, true), (22, false), (50, true), (64, false)} :=
  st hres (c100 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c102 : R {(8, true), (21, false), (50, true), (64, false)} :=
  st hres (c76 R hF hres) (c101 R hF hres) 22 (by decide)
lemma c103 : R {(7, true), (21, false), (50, true), (64, false)} :=
  st hres (c102 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c104 : R {(7, true), (21, false), (49, true), (64, false)} :=
  st hres (c103 R hF hres) (c84 R hF hres) 50 (by decide)
lemma c105 : R {(49, true), (63, false), (64, true)} := hF _ (by decide)
lemma c106 : R {(7, true), (21, false), (49, true), (63, false)} :=
  st hres (c105 R hF hres) (c104 R hF hres) 64 (by decide)
lemma c107 : R {(7, true), (21, false), (35, true), (63, false)} :=
  st hres (c106 R hF hres) (c81 R hF hres) 49 (by decide)
lemma c108 : R {(7, true), (21, false), (34, true), (48, false), (63, false)} :=
  st hres (c107 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c109 : R {(48, true), (49, false), (62, false)} := hF _ (by decide)
lemma c110 : R {(62, true), (63, false), (76, false)} := hF _ (by decide)
lemma c111 : R {(48, true), (49, false), (63, false), (76, false)} :=
  st hres (c110 R hF hres) (c109 R hF hres) 62 (by decide)
lemma c112 : R {(7, true), (21, false), (48, true), (63, false), (76, false)} :=
  st hres (c106 R hF hres) (c111 R hF hres) 49 (by decide)
lemma c113 : R {(7, true), (21, false), (34, true), (63, false), (76, false)} :=
  st hres (c112 R hF hres) (c108 R hF hres) 48 (by decide)
lemma c114 : R {(49, false), (63, true), (64, false)} := hF _ (by decide)
lemma c115 : R {(8, true), (21, false), (49, true), (50, false)} :=
  st hres (c77 R hF hres) (c83 R hF hres) 36 (by decide)
lemma c116 : R {(8, true), (21, false), (49, true), (64, false)} :=
  st hres (c102 R hF hres) (c115 R hF hres) 50 (by decide)
lemma c117 : R {(8, true), (21, false), (63, true), (64, false)} :=
  st hres (c116 R hF hres) (c114 R hF hres) 49 (by decide)
lemma c118 : R {(64, true), (65, false), (78, false)} := hF _ (by decide)
lemma c119 : R {(51, false), (65, true), (66, false)} := hF _ (by decide)
lemma c120 : R {(66, true), (67, false), (80, false)} := hF _ (by decide)
lemma c121 : R {(53, false), (67, true), (68, false)} := hF _ (by decide)
lemma c122 : R {(68, true), (69, false), (82, false)} := hF _ (by decide)
lemma c123 : R {(55, false), (56, false), (69, true)} := hF _ (by decide)
lemma c124 : R {(56, true), (57, false), (70, false)} := hF _ (by decide)
lemma c125 : R {(43, false), (57, true), (58, false)} := hF _ (by decide)
lemma c126 : R {(58, true), (59, false), (72, false)} := hF _ (by decide)
lemma c127 : R {(72, true), (73, false), (86, false)} := hF _ (by decide)
lemma c128 : R {(86, true), (87, false)} := hF _ (by decide)
lemma c129 : R {(72, true), (73, false), (87, false)} :=
  st hres (c128 R hF hres) (c127 R hF hres) 86 (by decide)
lemma c130 : R {(58, true), (59, false), (73, false), (87, false)} :=
  st hres (c129 R hF hres) (c126 R hF hres) 72 (by decide)
lemma c131 : R {(45, false), (59, true), (60, false)} := hF _ (by decide)
lemma c132 : R {(60, true), (61, false), (74, false)} := hF _ (by decide)
lemma c133 : R {(47, false), (61, true), (62, false)} := hF _ (by decide)
lemma c134 : R {(6, true), (20, false), (21, false), (35, true), (49, false)} :=
  st hres (c81 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c135 : R {(20, false), (21, true), (34, true)} := hF _ (by decide)
lemma c136 : R {(6, true), (20, false), (34, true), (35, true), (49, false)} :=
  st hres (c135 R hF hres) (c134 R hF hres) 21 (by decide)
lemma c137 : R {(6, true), (20, false), (34, true), (48, false), (49, false)} :=
  st hres (c136 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c138 : R {(48, false), (49, true), (62, true)} := hF _ (by decide)
lemma c139 : R {(6, true), (20, false), (34, true), (48, false), (62, true)} :=
  st hres (c138 R hF hres) (c137 R hF hres) 49 (by decide)
lemma c140 : R {(5, false), (6, true)} := hF _ (by decide)
lemma c141 : R {(5, true), (19, false), (20, true)} := hF _ (by decide)
lemma c142 : R {(6, true), (19, false), (20, true)} :=
  st hres (c141 R hF hres) (c140 R hF hres) 5 (by decide)
lemma c143 : R {(6, true), (19, false), (34, true), (48, false), (62, true)} :=
  st hres (c142 R hF hres) (c139 R hF hres) 20 (by decide)
lemma c144 : R {(6, true), (19, false), (33, true), (48, false), (62, true)} :=
  st hres (c143 R hF hres) (c58 R hF hres) 34 (by decide)
lemma c145 : R {(33, true), (47, false), (48, true)} := hF _ (by decide)
lemma c146 : R {(6, true), (19, false), (33, true), (47, false), (62, true)} :=
  st hres (c145 R hF hres) (c144 R hF hres) 48 (by decide)
lemma c147 : R {(5, true), (19, false), (33, true), (47, false), (62, true)} :=
  st hres (c146 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c148 : R {(5, true), (19, false), (33, true), (47, false), (61, true)} :=
  st hres (c147 R hF hres) (c133 R hF hres) 62 (by decide)
lemma c149 : R {(46, false), (47, true), (60, true)} := hF _ (by decide)
lemma c150 : R {(5, true), (19, false), (33, true), (46, false), (60, true), (61, true)} :=
  st hres (c149 R hF hres) (c148 R hF hres) 47 (by decide)
lemma c151 : R {(5, true), (19, false), (32, true), (46, false), (60, true), (61, true)} :=
  st hres (c150 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c152 : R {(5, true), (19, false), (32, true), (46, false), (60, true), (74, false)} :=
  st hres (c151 R hF hres) (c132 R hF hres) 61 (by decide)
lemma c153 : R {(18, false), (19, true), (32, true)} := hF _ (by decide)
lemma c154 : R {(5, true), (18, false), (32, true), (46, false), (60, true), (74, false)} :=
  st hres (c153 R hF hres) (c152 R hF hres) 19 (by decide)
lemma c155 : R {(4, true), (18, false), (32, true), (46, false), (60, true), (74, false)} :=
  st hres (c154 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c156 : R {(3, false), (4, true)} := hF _ (by decide)
lemma c157 : R {(3, true), (17, false), (18, true)} := hF _ (by decide)
lemma c158 : R {(4, true), (17, false), (18, true)} :=
  st hres (c157 R hF hres) (c156 R hF hres) 3 (by decide)
lemma c159 : R {(4, true), (17, false), (32, true), (46, false), (60, true), (74, false)} :=
  st hres (c158 R hF hres) (c155 R hF hres) 18 (by decide)
lemma c160 : R {(4, true), (17, false), (31, true), (46, false), (60, true), (74, false)} :=
  st hres (c159 R hF hres) (c56 R hF hres) 32 (by decide)
lemma c161 : R {(3, true), (17, false), (31, true), (46, false), (60, true), (74, false)} :=
  st hres (c160 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c162 : R {(31, true), (45, false), (46, true)} := hF _ (by decide)
lemma c163 : R {(3, true), (17, false), (31, true), (45, false), (60, true), (74, false)} :=
  st hres (c162 R hF hres) (c161 R hF hres) 46 (by decide)
lemma c164 : R {(3, true), (17, false), (31, true), (45, false), (59, true), (74, false)} :=
  st hres (c163 R hF hres) (c131 R hF hres) 60 (by decide)
lemma c165 : R {(59, true), (73, false), (74, true)} := hF _ (by decide)
lemma c166 : R {(3, true), (17, false), (31, true), (45, false), (59, true), (73, false)} :=
  st hres (c165 R hF hres) (c164 R hF hres) 74 (by decide)
lemma c167 : R {(16, false), (17, false), (31, true), (45, false), (59, true), (73, false)} :=
  st hres (c166 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c168 : R {(16, false), (17, true), (30, true)} := hF _ (by decide)
lemma c169 : R {(16, false), (30, true), (31, true), (45, false), (59, true), (73, false)} :=
  st hres (c168 R hF hres) (c167 R hF hres) 17 (by decide)
lemma c170 : R {(16, false), (30, true), (44, false), (45, false), (59, true), (73, false)} :=
  st hres (c169 R hF hres) (c53 R hF hres) 31 (by decide)
lemma c171 : R {(44, false), (45, true), (58, true)} := hF _ (by decide)
lemma c172 : R {(16, false), (30, true), (44, false), (58, true), (59, true), (73, false)} :=
  st hres (c171 R hF hres) (c170 R hF hres) 45 (by decide)
lemma c173 : R {(16, false), (30, true), (44, false), (58, true), (73, false), (87, false)} :=
  st hres (c172 R hF hres) (c130 R hF hres) 59 (by decide)
lemma c174 : R {(59, false), (73, true), (74, false)} := hF _ (by decide)
lemma c175 : R {(45, false), (60, false), (73, true), (74, false)} :=
  st hres (c131 R hF hres) (c174 R hF hres) 59 (by decide)
lemma c176 : R {(3, true), (17, false), (31, true), (45, false), (73, true), (74, false)} :=
  st hres (c163 R hF hres) (c175 R hF hres) 60 (by decide)
lemma c177 : R {(74, true), (75, false), (88, false)} := hF _ (by decide)
lemma c178 : R {(61, false), (75, true), (76, false)} := hF _ (by decide)
lemma c179 : R {(34, true), (35, false), (49, false), (62, false)} :=
  st hres (c109 R hF hres) (c59 R hF hres) 48 (by decide)
lemma c180 : R {(7, true), (21, false), (34, true), (49, false), (62, false)} :=
  st hres (c81 R hF hres) (c179 R hF hres) 35 (by decide)
lemma c181 : R {(62, false), (63, true), (76, true)} := hF _ (by decide)
lemma c182 : R {(7, true), (21, false), (49, true), (62, false), (76, true)} :=
  st hres (c181 R hF hres) (c106 R hF hres) 63 (by decide)
lemma c183 : R {(7, true), (21, false), (34, true), (62, false), (76, true)} :=
  st hres (c182 R hF hres) (c180 R hF hres) 49 (by decide)
lemma c184 : R {(7, true), (20, false), (34, true), (62, false), (76, true)} :=
  st hres (c135 R hF hres) (c183 R hF hres) 21 (by decide)
lemma c185 : R {(6, true), (20, false), (34, true), (62, false), (76, true)} :=
  st hres (c184 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c186 : R {(6, true), (19, false), (34, true), (62, false), (76, true)} :=
  st hres (c142 R hF hres) (c185 R hF hres) 20 (by decide)
lemma c187 : R {(6, true), (19, false), (33, true), (62, false), (76, true)} :=
  st hres (c186 R hF hres) (c58 R hF hres) 34 (by decide)
lemma c188 : R {(5, true), (19, false), (33, true), (62, false), (76, true)} :=
  st hres (c187 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c189 : R {(47, true), (61, false), (62, true)} := hF _ (by decide)
lemma c190 : R {(33, true), (48, true), (61, false), (62, true)} :=
  st hres (c189 R hF hres) (c145 R hF hres) 47 (by decide)
lemma c191 : R {(6, true), (19, false), (33, true), (61, false), (62, true)} :=
  st hres (c190 R hF hres) (c144 R hF hres) 48 (by decide)
lemma c192 : R {(5, true), (19, false), (33, true), (61, false), (62, true)} :=
  st hres (c191 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c193 : R {(5, true), (19, false), (33, true), (61, false), (76, true)} :=
  st hres (c192 R hF hres) (c188 R hF hres) 62 (by decide)
lemma c194 : R {(5, true), (19, false), (33, true), (61, false), (75, true)} :=
  st hres (c193 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c195 : R {(5, true), (19, false), (33, true), (61, false), (74, true), (88, false)} :=
  st hres (c194 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c196 : R {(60, false), (61, true), (74, true)} := hF _ (by decide)
lemma c197 : R {(46, false), (47, true), (61, true), (74, true)} :=
  st hres (c149 R hF hres) (c196 R hF hres) 60 (by decide)
lemma c198 : R {(5, true), (19, false), (33, true), (46, false), (61, true), (74, true)} :=
  st hres (c197 R hF hres) (c148 R hF hres) 47 (by decide)
lemma c199 : R {(5, true), (19, false), (33, true), (46, false), (74, true), (88, false)} :=
  st hres (c198 R hF hres) (c195 R hF hres) 61 (by decide)
lemma c200 : R {(5, true), (19, false), (32, true), (46, false), (74, true), (88, false)} :=
  st hres (c199 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c201 : R {(5, true), (18, false), (32, true), (46, false), (74, true), (88, false)} :=
  st hres (c153 R hF hres) (c200 R hF hres) 19 (by decide)
lemma c202 : R {(4, true), (18, false), (32, true), (46, false), (74, true), (88, false)} :=
  st hres (c201 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c203 : R {(4, true), (17, false), (32, true), (46, false), (74, true), (88, false)} :=
  st hres (c158 R hF hres) (c202 R hF hres) 18 (by decide)
lemma c204 : R {(4, true), (17, false), (31, true), (46, false), (74, true), (88, false)} :=
  st hres (c203 R hF hres) (c56 R hF hres) 32 (by decide)
lemma c205 : R {(3, true), (17, false), (31, true), (46, false), (74, true), (88, false)} :=
  st hres (c204 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c206 : R {(3, true), (17, false), (31, true), (45, false), (74, true), (88, false)} :=
  st hres (c162 R hF hres) (c205 R hF hres) 46 (by decide)
lemma c207 : R {(3, true), (17, false), (31, true), (45, false), (73, true), (88, false)} :=
  st hres (c206 R hF hres) (c176 R hF hres) 74 (by decide)
lemma c208 : R {(73, true), (87, false), (88, true)} := hF _ (by decide)
lemma c209 : R {(3, true), (17, false), (31, true), (45, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c207 R hF hres) 88 (by decide)
lemma c210 : R {(16, false), (17, false), (31, true), (45, false), (73, true), (87, false)} :=
  st hres (c209 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c211 : R {(16, false), (30, true), (31, true), (45, false), (73, true), (87, false)} :=
  st hres (c168 R hF hres) (c210 R hF hres) 17 (by decide)
lemma c212 : R {(16, false), (30, true), (44, false), (45, false), (73, true), (87, false)} :=
  st hres (c211 R hF hres) (c53 R hF hres) 31 (by decide)
lemma c213 : R {(16, false), (30, true), (44, false), (58, true), (73, true), (87, false)} :=
  st hres (c171 R hF hres) (c212 R hF hres) 45 (by decide)
lemma c214 : R {(16, false), (30, true), (44, false), (58, true), (87, false)} :=
  st hres (c213 R hF hres) (c173 R hF hres) 73 (by decide)
lemma c215 : R {(86, false), (87, true)} := hF _ (by decide)
lemma c216 : R {(16, false), (30, true), (44, false), (58, true), (86, false)} :=
  st hres (c215 R hF hres) (c214 R hF hres) 87 (by decide)
lemma c217 : R {(16, false), (30, true), (44, false), (58, true), (72, false), (73, false)} :=
  st hres (c172 R hF hres) (c126 R hF hres) 59 (by decide)
lemma c218 : R {(72, false), (73, true), (86, true)} := hF _ (by decide)
lemma c219 : R {(16, false), (30, true), (44, false), (58, true), (72, false), (86, true)} :=
  st hres (c218 R hF hres) (c217 R hF hres) 73 (by decide)
lemma c220 : R {(16, false), (30, true), (44, false), (58, true), (72, false)} :=
  st hres (c219 R hF hres) (c216 R hF hres) 86 (by decide)
lemma c221 : R {(1, true), (15, false), (16, true)} := hF _ (by decide)
lemma c222 : R {(15, false), (16, true)} :=
  st hres (c221 R hF hres) (c0 R hF hres) 1 (by decide)
lemma c223 : R {(15, false), (30, true), (44, false), (58, true), (72, false)} :=
  st hres (c222 R hF hres) (c220 R hF hres) 16 (by decide)
lemma c224 : R {(15, false), (29, true), (44, false), (58, true), (72, false)} :=
  st hres (c223 R hF hres) (c52 R hF hres) 30 (by decide)
lemma c225 : R {(29, true), (43, false), (44, true)} := hF _ (by decide)
lemma c226 : R {(15, false), (29, true), (43, false), (58, true), (72, false)} :=
  st hres (c225 R hF hres) (c224 R hF hres) 44 (by decide)
lemma c227 : R {(15, false), (29, true), (43, false), (57, true), (72, false)} :=
  st hres (c226 R hF hres) (c125 R hF hres) 58 (by decide)
lemma c228 : R {(57, true), (71, false), (72, true)} := hF _ (by decide)
lemma c229 : R {(15, false), (29, true), (43, false), (57, true), (71, false)} :=
  st hres (c228 R hF hres) (c227 R hF hres) 72 (by decide)
lemma c230 : R {(14, false), (15, true), (28, true)} := hF _ (by decide)
lemma c231 : R {(15, true), (28, true)} :=
  st hres (c31 R hF hres) (c230 R hF hres) 14 (by decide)
lemma c232 : R {(28, true), (29, true), (43, false), (57, true), (71, false)} :=
  st hres (c231 R hF hres) (c229 R hF hres) 15 (by decide)
lemma c233 : R {(28, true), (42, false), (43, false), (57, true), (71, false)} :=
  st hres (c232 R hF hres) (c49 R hF hres) 29 (by decide)
lemma c234 : R {(42, false), (43, true), (56, true)} := hF _ (by decide)
lemma c235 : R {(28, true), (42, false), (56, true), (57, true), (71, false)} :=
  st hres (c234 R hF hres) (c233 R hF hres) 43 (by decide)
lemma c236 : R {(28, true), (42, false), (56, true), (70, false), (71, false)} :=
  st hres (c235 R hF hres) (c124 R hF hres) 57 (by decide)
lemma c237 : R {(57, false), (71, true), (72, false)} := hF _ (by decide)
lemma c238 : R {(16, false), (30, true), (45, false), (58, false), (73, true), (87, false)} :=
  st hres (c211 R hF hres) (c55 R hF hres) 31 (by decide)
lemma c239 : R {(16, false), (30, true), (45, false), (58, false), (72, true), (87, false)} :=
  st hres (c238 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c240 : R {(31, false), (45, true), (46, false)} := hF _ (by decide)
lemma c241 : R {(17, false), (32, false), (45, true), (46, false)} :=
  st hres (c56 R hF hres) (c240 R hF hres) 31 (by decide)
lemma c242 : R {(4, true), (17, false), (45, true), (46, false), (74, true), (88, false)} :=
  st hres (c203 R hF hres) (c241 R hF hres) 32 (by decide)
lemma c243 : R {(3, true), (17, false), (45, true), (46, false), (74, true), (88, false)} :=
  st hres (c242 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c244 : R {(46, true), (47, false), (60, false)} := hF _ (by decide)
lemma c245 : R {(33, false), (47, true), (48, false)} := hF _ (by decide)
lemma c246 : R {(20, true), (21, false), (34, false)} := hF _ (by decide)
lemma c247 : R {(6, true), (7, false), (21, false), (34, false)} :=
  st hres (c246 R hF hres) (c10 R hF hres) 20 (by decide)
lemma c248 : R {(6, true), (21, false), (34, false), (49, true), (63, false)} :=
  st hres (c106 R hF hres) (c247 R hF hres) 7 (by decide)
lemma c249 : R {(7, false), (21, true), (22, false)} := hF _ (by decide)
lemma c250 : R {(8, false), (21, true), (22, false)} :=
  st hres (c11 R hF hres) (c249 R hF hres) 7 (by decide)
lemma c251 : R {(21, true), (22, false), (50, true), (64, false)} :=
  st hres (c101 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c252 : R {(22, true), (23, false), (36, false)} := hF _ (by decide)
lemma c253 : R {(9, false), (23, true), (24, false)} := hF _ (by decide)
lemma c254 : R {(10, false), (23, true), (24, false)} :=
  st hres (c13 R hF hres) (c253 R hF hres) 9 (by decide)
lemma c255 : R {(24, false), (25, true), (52, true)} :=
  st hres (c64 R hF hres) (c89 R hF hres) 38 (by decide)
lemma c256 : R {(10, true), (24, false), (52, true)} :=
  st hres (c255 R hF hres) (c63 R hF hres) 25 (by decide)
lemma c257 : R {(23, true), (24, false), (52, true)} :=
  st hres (c256 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c258 : R {(24, true), (38, false), (52, true)} :=
  st hres (c89 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c259 : R {(23, true), (38, false), (52, true)} :=
  st hres (c258 R hF hres) (c257 R hF hres) 24 (by decide)
lemma c260 : R {(23, true), (37, false), (52, true)} :=
  st hres (c92 R hF hres) (c259 R hF hres) 38 (by decide)
lemma c261 : R {(23, true), (37, false), (51, true)} :=
  st hres (c260 R hF hres) (c86 R hF hres) 52 (by decide)
lemma c262 : R {(22, true), (36, false), (37, false), (51, true)} :=
  st hres (c261 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c263 : R {(22, true), (36, false), (50, true), (51, true)} :=
  st hres (c97 R hF hres) (c262 R hF hres) 37 (by decide)
lemma c264 : R {(22, true), (36, false), (50, true), (64, false)} :=
  st hres (c263 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c265 : R {(21, true), (36, false), (50, true), (64, false)} :=
  st hres (c264 R hF hres) (c251 R hF hres) 22 (by decide)
lemma c266 : R {(21, true), (35, false), (36, true)} := hF _ (by decide)
lemma c267 : R {(21, true), (35, false), (50, true), (64, false)} :=
  st hres (c266 R hF hres) (c265 R hF hres) 36 (by decide)
lemma c268 : R {(21, true), (35, false), (49, true), (64, false)} :=
  st hres (c267 R hF hres) (c82 R hF hres) 50 (by decide)
lemma c269 : R {(21, true), (35, false), (49, true), (63, false)} :=
  st hres (c105 R hF hres) (c268 R hF hres) 64 (by decide)
lemma c270 : R {(34, false), (35, true), (48, true)} := hF _ (by decide)
lemma c271 : R {(21, true), (34, false), (48, true), (49, true), (63, false)} :=
  st hres (c270 R hF hres) (c269 R hF hres) 35 (by decide)
lemma c272 : R {(6, true), (34, false), (48, true), (49, true), (63, false)} :=
  st hres (c271 R hF hres) (c248 R hF hres) 21 (by decide)
lemma c273 : R {(6, true), (34, false), (48, true), (62, false), (63, false)} :=
  st hres (c272 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c274 : R {(6, true), (34, false), (48, true), (62, false), (76, true)} :=
  st hres (c181 R hF hres) (c273 R hF hres) 63 (by decide)
lemma c275 : R {(19, true), (33, false), (34, true)} := hF _ (by decide)
lemma c276 : R {(6, true), (20, true), (33, false), (34, true)} :=
  st hres (c275 R hF hres) (c142 R hF hres) 19 (by decide)
lemma c277 : R {(6, true), (33, false), (34, true), (62, false), (76, true)} :=
  st hres (c276 R hF hres) (c185 R hF hres) 20 (by decide)
lemma c278 : R {(6, true), (33, false), (48, true), (62, false), (76, true)} :=
  st hres (c277 R hF hres) (c274 R hF hres) 34 (by decide)
lemma c279 : R {(6, true), (33, false), (47, true), (62, false), (76, true)} :=
  st hres (c278 R hF hres) (c245 R hF hres) 48 (by decide)
lemma c280 : R {(5, true), (33, false), (47, true), (62, false), (76, true)} :=
  st hres (c279 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c281 : R {(5, true), (33, false), (47, true), (61, false), (76, true)} :=
  st hres (c189 R hF hres) (c280 R hF hres) 62 (by decide)
lemma c282 : R {(5, true), (33, false), (47, true), (61, false), (75, true)} :=
  st hres (c281 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c283 : R {(5, true), (33, false), (46, true), (60, false), (61, false), (75, true)} :=
  st hres (c282 R hF hres) (c244 R hF hres) 47 (by decide)
lemma c284 : R {(32, false), (33, true), (46, true)} := hF _ (by decide)
lemma c285 : R {(18, false), (19, true), (33, true), (46, true)} :=
  st hres (c153 R hF hres) (c284 R hF hres) 32 (by decide)
lemma c286 : R {(5, true), (18, false), (33, true), (46, true), (61, false), (75, true)} :=
  st hres (c285 R hF hres) (c194 R hF hres) 19 (by decide)
lemma c287 : R {(5, true), (18, false), (46, true), (60, false), (61, false), (75, true)} :=
  st hres (c286 R hF hres) (c283 R hF hres) 33 (by decide)
lemma c288 : R {(5, true), (18, false), (46, true), (60, false), (74, true), (75, true)} :=
  st hres (c196 R hF hres) (c287 R hF hres) 61 (by decide)
lemma c289 : R {(5, true), (18, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c288 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c290 : R {(4, true), (18, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c289 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c291 : R {(4, true), (17, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c158 R hF hres) (c290 R hF hres) 18 (by decide)
lemma c292 : R {(3, true), (17, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c291 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c293 : R {(3, true), (17, false), (45, true), (60, false), (74, true), (88, false)} :=
  st hres (c292 R hF hres) (c243 R hF hres) 46 (by decide)
lemma c294 : R {(45, true), (59, false), (60, true)} := hF _ (by decide)
lemma c295 : R {(3, true), (17, false), (45, true), (59, false), (74, true), (88, false)} :=
  st hres (c294 R hF hres) (c293 R hF hres) 60 (by decide)
lemma c296 : R {(3, true), (17, false), (45, true), (59, false), (73, true), (88, false)} :=
  st hres (c295 R hF hres) (c174 R hF hres) 74 (by decide)
lemma c297 : R {(3, true), (17, false), (45, true), (59, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c296 R hF hres) 88 (by decide)
lemma c298 : R {(16, false), (17, false), (45, true), (59, false), (73, true), (87, false)} :=
  st hres (c297 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c299 : R {(16, false), (30, true), (45, true), (59, false), (73, true), (87, false)} :=
  st hres (c168 R hF hres) (c298 R hF hres) 17 (by decide)
lemma c300 : R {(16, false), (30, true), (45, true), (59, false), (72, true), (87, false)} :=
  st hres (c299 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c301 : R {(58, false), (59, true), (72, true)} := hF _ (by decide)
lemma c302 : R {(16, false), (30, true), (45, true), (58, false), (72, true), (87, false)} :=
  st hres (c301 R hF hres) (c300 R hF hres) 59 (by decide)
lemma c303 : R {(16, false), (30, true), (58, false), (72, true), (87, false)} :=
  st hres (c302 R hF hres) (c239 R hF hres) 45 (by decide)
lemma c304 : R {(16, false), (30, true), (58, false), (72, true), (86, false)} :=
  st hres (c215 R hF hres) (c303 R hF hres) 87 (by decide)
lemma c305 : R {(15, false), (30, true), (58, false), (72, true), (86, false)} :=
  st hres (c222 R hF hres) (c304 R hF hres) 16 (by decide)
lemma c306 : R {(15, false), (29, true), (58, false), (72, true), (86, false)} :=
  st hres (c305 R hF hres) (c52 R hF hres) 30 (by decide)
lemma c307 : R {(15, false), (30, true), (44, false), (58, true), (86, false)} :=
  st hres (c222 R hF hres) (c216 R hF hres) 16 (by decide)
lemma c308 : R {(15, false), (29, true), (44, false), (58, true), (86, false)} :=
  st hres (c307 R hF hres) (c52 R hF hres) 30 (by decide)
lemma c309 : R {(43, true), (57, false), (58, true)} := hF _ (by decide)
lemma c310 : R {(29, true), (44, true), (57, false), (58, true)} :=
  st hres (c309 R hF hres) (c225 R hF hres) 43 (by decide)
lemma c311 : R {(15, false), (29, true), (57, false), (58, true), (86, false)} :=
  st hres (c310 R hF hres) (c308 R hF hres) 44 (by decide)
lemma c312 : R {(15, false), (29, true), (57, false), (72, true), (86, false)} :=
  st hres (c311 R hF hres) (c306 R hF hres) 58 (by decide)
lemma c313 : R {(15, false), (29, true), (57, false), (71, true), (86, false)} :=
  st hres (c312 R hF hres) (c237 R hF hres) 72 (by decide)
lemma c314 : R {(15, false), (29, true), (43, false), (58, true), (86, false)} :=
  st hres (c225 R hF hres) (c308 R hF hres) 44 (by decide)
lemma c315 : R {(15, false), (29, true), (43, false), (57, true), (86, false)} :=
  st hres (c314 R hF hres) (c125 R hF hres) 58 (by decide)
lemma c316 : R {(15, false), (29, true), (43, false), (71, true), (86, false)} :=
  st hres (c315 R hF hres) (c313 R hF hres) 57 (by decide)
lemma c317 : R {(71, true), (85, false), (86, true)} := hF _ (by decide)
lemma c318 : R {(15, false), (29, true), (43, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c316 R hF hres) 86 (by decide)
lemma c319 : R {(84, false), (85, true)} := hF _ (by decide)
lemma c320 : R {(70, false), (71, true), (84, true)} := hF _ (by decide)
lemma c321 : R {(70, false), (71, true), (85, true)} :=
  st hres (c320 R hF hres) (c319 R hF hres) 84 (by decide)
lemma c322 : R {(15, false), (29, true), (43, false), (70, false), (71, true)} :=
  st hres (c321 R hF hres) (c318 R hF hres) 85 (by decide)
lemma c323 : R {(28, true), (29, true), (43, false), (70, false), (71, true)} :=
  st hres (c231 R hF hres) (c322 R hF hres) 15 (by decide)
lemma c324 : R {(28, true), (42, false), (43, false), (70, false), (71, true)} :=
  st hres (c323 R hF hres) (c49 R hF hres) 29 (by decide)
lemma c325 : R {(28, true), (42, false), (56, true), (70, false), (71, true)} :=
  st hres (c234 R hF hres) (c324 R hF hres) 43 (by decide)
lemma c326 : R {(28, true), (42, false), (56, true), (70, false)} :=
  st hres (c325 R hF hres) (c236 R hF hres) 71 (by decide)
lemma c327 : R {(41, true), (42, false), (56, true), (70, false)} :=
  st hres (c326 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c328 : R {(41, true), (42, true), (55, false)} := hF _ (by decide)
lemma c329 : R {(41, true), (55, false), (56, true), (70, false)} :=
  st hres (c328 R hF hres) (c327 R hF hres) 42 (by decide)
lemma c330 : R {(41, true), (55, false), (69, true), (70, false)} :=
  st hres (c329 R hF hres) (c123 R hF hres) 56 (by decide)
lemma c331 : R {(69, true), (70, true), (83, false)} := hF _ (by decide)
lemma c332 : R {(41, true), (55, false), (69, true), (83, false)} :=
  st hres (c331 R hF hres) (c330 R hF hres) 70 (by decide)
lemma c333 : R {(69, false), (70, false), (83, true)} := hF _ (by decide)
lemma c334 : R {(55, false), (56, false), (70, false), (83, true)} :=
  st hres (c123 R hF hres) (c333 R hF hres) 69 (by decide)
lemma c335 : R {(41, true), (55, false), (70, false), (83, true)} :=
  st hres (c329 R hF hres) (c334 R hF hres) 56 (by decide)
lemma c336 : R {(70, true), (71, false), (84, false)} := hF _ (by decide)
lemma c337 : R {(84, true), (85, false)} := hF _ (by decide)
lemma c338 : R {(70, true), (71, false), (85, false)} :=
  st hres (c337 R hF hres) (c336 R hF hres) 84 (by decide)
lemma c339 : R {(15, false), (29, true), (43, false), (70, true), (85, false)} :=
  st hres (c318 R hF hres) (c338 R hF hres) 71 (by decide)
lemma c340 : R {(28, true), (29, true), (43, false), (70, true), (85, false)} :=
  st hres (c231 R hF hres) (c339 R hF hres) 15 (by decide)
lemma c341 : R {(28, true), (42, false), (43, false), (70, true), (85, false)} :=
  st hres (c340 R hF hres) (c49 R hF hres) 29 (by decide)
lemma c342 : R {(15, false), (29, true), (57, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c313 R hF hres) 86 (by decide)
lemma c343 : R {(15, false), (29, true), (57, false), (70, true), (85, false)} :=
  st hres (c342 R hF hres) (c338 R hF hres) 71 (by decide)
lemma c344 : R {(28, true), (29, true), (57, false), (70, true), (85, false)} :=
  st hres (c231 R hF hres) (c343 R hF hres) 15 (by decide)
lemma c345 : R {(28, true), (42, false), (57, false), (70, true), (85, false)} :=
  st hres (c344 R hF hres) (c49 R hF hres) 29 (by decide)
lemma c346 : R {(56, false), (57, true), (70, true)} := hF _ (by decide)
lemma c347 : R {(42, false), (43, true), (57, true), (70, true)} :=
  st hres (c234 R hF hres) (c346 R hF hres) 56 (by decide)
lemma c348 : R {(28, true), (42, false), (43, true), (70, true), (85, false)} :=
  st hres (c347 R hF hres) (c345 R hF hres) 57 (by decide)
lemma c349 : R {(28, true), (42, false), (70, true), (85, false)} :=
  st hres (c348 R hF hres) (c341 R hF hres) 43 (by decide)
lemma c350 : R {(28, true), (42, false), (70, true), (84, false)} :=
  st hres (c319 R hF hres) (c349 R hF hres) 85 (by decide)
lemma c351 : R {(41, true), (42, false), (70, true), (84, false)} :=
  st hres (c350 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c352 : R {(41, true), (55, false), (70, true), (84, false)} :=
  st hres (c328 R hF hres) (c351 R hF hres) 42 (by decide)
lemma c353 : R {(83, true), (84, true), (97, false)} := hF _ (by decide)
lemma c354 : R {(41, true), (55, false), (70, true), (83, true), (97, false)} :=
  st hres (c353 R hF hres) (c352 R hF hres) 84 (by decide)
lemma c355 : R {(41, true), (55, false), (83, true), (97, false)} :=
  st hres (c354 R hF hres) (c335 R hF hres) 70 (by decide)
lemma c356 : R {(96, false), (97, true)} := hF _ (by decide)
lemma c357 : R {(82, false), (83, true), (96, true)} := hF _ (by decide)
lemma c358 : R {(82, false), (83, true), (97, true)} :=
  st hres (c357 R hF hres) (c356 R hF hres) 96 (by decide)
lemma c359 : R {(41, true), (55, false), (82, false), (83, true)} :=
  st hres (c358 R hF hres) (c355 R hF hres) 97 (by decide)
lemma c360 : R {(41, true), (55, false), (69, true), (82, false)} :=
  st hres (c359 R hF hres) (c332 R hF hres) 83 (by decide)
lemma c361 : R {(41, true), (55, false), (68, true), (82, false)} :=
  st hres (c360 R hF hres) (c122 R hF hres) 69 (by decide)
lemma c362 : R {(54, false), (55, true), (68, true)} := hF _ (by decide)
lemma c363 : R {(41, true), (54, false), (68, true), (82, false)} :=
  st hres (c362 R hF hres) (c361 R hF hres) 55 (by decide)
lemma c364 : R {(40, true), (54, false), (68, true), (82, false)} :=
  st hres (c363 R hF hres) (c46 R hF hres) 41 (by decide)
lemma c365 : R {(39, true), (54, false), (68, true), (82, false)} :=
  st hres (c364 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c366 : R {(39, true), (53, false), (54, true)} := hF _ (by decide)
lemma c367 : R {(39, true), (53, false), (68, true), (82, false)} :=
  st hres (c366 R hF hres) (c365 R hF hres) 54 (by decide)
lemma c368 : R {(39, true), (53, false), (67, true), (82, false)} :=
  st hres (c367 R hF hres) (c121 R hF hres) 68 (by decide)
lemma c369 : R {(67, true), (81, false), (82, true)} := hF _ (by decide)
lemma c370 : R {(39, true), (53, false), (67, true), (81, false)} :=
  st hres (c369 R hF hres) (c368 R hF hres) 82 (by decide)
lemma c371 : R {(67, false), (81, true), (82, false)} := hF _ (by decide)
lemma c372 : R {(53, false), (68, false), (81, true), (82, false)} :=
  st hres (c121 R hF hres) (c371 R hF hres) 67 (by decide)
lemma c373 : R {(54, true), (55, false), (68, false)} := hF _ (by decide)
lemma c374 : R {(40, true), (41, false), (55, false), (68, false)} :=
  st hres (c373 R hF hres) (c46 R hF hres) 54 (by decide)
lemma c375 : R {(82, true), (83, false), (96, false)} := hF _ (by decide)
lemma c376 : R {(41, true), (55, false), (69, false), (83, true), (97, false)} :=
  st hres (c354 R hF hres) (c333 R hF hres) 70 (by decide)
lemma c377 : R {(41, true), (55, false), (69, false), (83, true), (96, false)} :=
  st hres (c356 R hF hres) (c376 R hF hres) 97 (by decide)
lemma c378 : R {(41, true), (55, false), (69, false), (82, true), (96, false)} :=
  st hres (c377 R hF hres) (c375 R hF hres) 83 (by decide)
lemma c379 : R {(68, false), (69, true), (82, true)} := hF _ (by decide)
lemma c380 : R {(41, true), (55, false), (68, false), (82, true), (96, false)} :=
  st hres (c379 R hF hres) (c378 R hF hres) 69 (by decide)
lemma c381 : R {(40, true), (55, false), (68, false), (82, true), (96, false)} :=
  st hres (c380 R hF hres) (c374 R hF hres) 41 (by decide)
lemma c382 : R {(41, false), (42, false), (55, true)} := hF _ (by decide)
lemma c383 : R {(28, false), (42, false), (55, true)} :=
  st hres (c48 R hF hres) (c382 R hF hres) 41 (by decide)
lemma c384 : R {(42, false), (55, true), (70, true), (84, false)} :=
  st hres (c350 R hF hres) (c383 R hF hres) 28 (by decide)
lemma c385 : R {(29, false), (43, true), (44, false)} := hF _ (by decide)
lemma c386 : R {(17, false), (30, false), (45, true), (59, false), (73, true), (87, false)} :=
  st hres (c297 R hF hres) (c6 R hF hres) 3 (by decide)
lemma c387 : R {(17, false), (30, false), (45, true), (59, false), (72, true), (87, false)} :=
  st hres (c386 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c388 : R {(17, false), (30, false), (45, true), (58, false), (72, true), (87, false)} :=
  st hres (c301 R hF hres) (c387 R hF hres) 59 (by decide)
lemma c389 : R {(17, false), (30, false), (44, true), (58, false), (72, true), (87, false)} :=
  st hres (c388 R hF hres) (c54 R hF hres) 45 (by decide)
lemma c390 : R {(3, false), (17, true), (18, false)} := hF _ (by decide)
lemma c391 : R {(4, false), (17, true), (18, false)} :=
  st hres (c7 R hF hres) (c390 R hF hres) 3 (by decide)
lemma c392 : R {(17, true), (18, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c290 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c393 : R {(18, true), (19, false), (32, false)} := hF _ (by decide)
lemma c394 : R {(5, false), (19, true), (20, false)} := hF _ (by decide)
lemma c395 : R {(6, false), (19, true), (20, false)} :=
  st hres (c9 R hF hres) (c394 R hF hres) 5 (by decide)
lemma c396 : R {(6, true), (20, false), (21, false), (49, true), (63, false)} :=
  st hres (c106 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c397 : R {(20, false), (21, true), (35, true), (48, true)} :=
  st hres (c135 R hF hres) (c270 R hF hres) 34 (by decide)
lemma c398 : R {(20, false), (21, true), (48, true), (49, true), (63, false)} :=
  st hres (c397 R hF hres) (c269 R hF hres) 35 (by decide)
lemma c399 : R {(6, true), (20, false), (48, true), (49, true), (63, false)} :=
  st hres (c398 R hF hres) (c396 R hF hres) 21 (by decide)
lemma c400 : R {(6, true), (20, false), (48, true), (62, false), (63, false)} :=
  st hres (c399 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c401 : R {(6, true), (20, false), (48, true), (62, false), (76, true)} :=
  st hres (c181 R hF hres) (c400 R hF hres) 63 (by decide)
lemma c402 : R {(19, true), (20, false), (48, true), (62, false), (76, true)} :=
  st hres (c401 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c403 : R {(21, true), (35, false), (48, true), (62, false), (63, false)} :=
  st hres (c269 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c404 : R {(21, true), (35, false), (48, true), (62, false), (76, true)} :=
  st hres (c181 R hF hres) (c403 R hF hres) 63 (by decide)
lemma c405 : R {(21, true), (34, false), (48, true), (62, false), (76, true)} :=
  st hres (c270 R hF hres) (c404 R hF hres) 35 (by decide)
lemma c406 : R {(20, true), (34, false), (48, true), (62, false), (76, true)} :=
  st hres (c405 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c407 : R {(19, true), (34, false), (48, true), (62, false), (76, true)} :=
  st hres (c406 R hF hres) (c402 R hF hres) 20 (by decide)
lemma c408 : R {(19, true), (33, false), (48, true), (62, false), (76, true)} :=
  st hres (c275 R hF hres) (c407 R hF hres) 34 (by decide)
lemma c409 : R {(19, true), (33, false), (47, true), (62, false), (76, true)} :=
  st hres (c408 R hF hres) (c245 R hF hres) 48 (by decide)
lemma c410 : R {(19, true), (33, false), (47, true), (61, false), (76, true)} :=
  st hres (c189 R hF hres) (c409 R hF hres) 62 (by decide)
lemma c411 : R {(19, true), (33, false), (47, true), (61, false), (75, true)} :=
  st hres (c410 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c412 : R {(19, true), (33, false), (46, true), (60, false), (61, false), (75, true)} :=
  st hres (c411 R hF hres) (c244 R hF hres) 47 (by decide)
lemma c413 : R {(19, true), (32, false), (46, true), (60, false), (61, false), (75, true)} :=
  st hres (c284 R hF hres) (c412 R hF hres) 33 (by decide)
lemma c414 : R {(19, true), (32, false), (46, true), (60, false), (74, true), (75, true)} :=
  st hres (c196 R hF hres) (c413 R hF hres) 61 (by decide)
lemma c415 : R {(18, true), (32, false), (46, true), (60, false), (74, true), (75, true)} :=
  st hres (c414 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c416 : R {(18, true), (32, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c415 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c417 : R {(17, true), (32, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c416 R hF hres) (c392 R hF hres) 18 (by decide)
lemma c418 : R {(17, true), (31, false), (32, true)} := hF _ (by decide)
lemma c419 : R {(17, true), (31, false), (46, true), (60, false), (74, true), (88, false)} :=
  st hres (c418 R hF hres) (c417 R hF hres) 32 (by decide)
lemma c420 : R {(17, true), (31, false), (45, true), (60, false), (74, true), (88, false)} :=
  st hres (c419 R hF hres) (c240 R hF hres) 46 (by decide)
lemma c421 : R {(17, true), (31, false), (45, true), (59, false), (74, true), (88, false)} :=
  st hres (c294 R hF hres) (c420 R hF hres) 60 (by decide)
lemma c422 : R {(17, true), (31, false), (45, true), (59, false), (73, true), (88, false)} :=
  st hres (c421 R hF hres) (c174 R hF hres) 74 (by decide)
lemma c423 : R {(17, true), (31, false), (45, true), (59, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c422 R hF hres) 88 (by decide)
lemma c424 : R {(17, true), (31, false), (45, true), (59, false), (72, true), (87, false)} :=
  st hres (c423 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c425 : R {(17, true), (31, false), (45, true), (58, false), (72, true), (87, false)} :=
  st hres (c301 R hF hres) (c424 R hF hres) 59 (by decide)
lemma c426 : R {(17, true), (31, false), (44, true), (58, false), (72, true), (87, false)} :=
  st hres (c425 R hF hres) (c54 R hF hres) 45 (by decide)
lemma c427 : R {(30, false), (31, true), (44, true)} := hF _ (by decide)
lemma c428 : R {(17, true), (30, false), (44, true), (58, false), (72, true), (87, false)} :=
  st hres (c427 R hF hres) (c426 R hF hres) 31 (by decide)
lemma c429 : R {(30, false), (44, true), (58, false), (72, true), (87, false)} :=
  st hres (c428 R hF hres) (c389 R hF hres) 17 (by decide)
lemma c430 : R {(30, false), (44, true), (58, false), (72, true), (86, false)} :=
  st hres (c215 R hF hres) (c429 R hF hres) 87 (by decide)
lemma c431 : R {(15, true), (29, false), (30, true)} := hF _ (by decide)
lemma c432 : R {(16, true), (29, false), (30, true)} :=
  st hres (c431 R hF hres) (c222 R hF hres) 15 (by decide)
lemma c433 : R {(29, false), (30, true), (58, false), (72, true), (86, false)} :=
  st hres (c432 R hF hres) (c304 R hF hres) 16 (by decide)
lemma c434 : R {(29, false), (44, true), (58, false), (72, true), (86, false)} :=
  st hres (c433 R hF hres) (c430 R hF hres) 30 (by decide)
lemma c435 : R {(29, false), (43, true), (58, false), (72, true), (86, false)} :=
  st hres (c434 R hF hres) (c385 R hF hres) 44 (by decide)
lemma c436 : R {(29, false), (43, true), (57, false), (72, true), (86, false)} :=
  st hres (c309 R hF hres) (c435 R hF hres) 58 (by decide)
lemma c437 : R {(29, false), (43, true), (57, false), (71, true), (86, false)} :=
  st hres (c436 R hF hres) (c237 R hF hres) 72 (by decide)
lemma c438 : R {(29, false), (43, true), (57, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c437 R hF hres) 86 (by decide)
lemma c439 : R {(29, false), (43, true), (57, false), (70, true), (85, false)} :=
  st hres (c438 R hF hres) (c338 R hF hres) 71 (by decide)
lemma c440 : R {(28, false), (29, true), (42, true)} := hF _ (by decide)
lemma c441 : R {(15, true), (29, true), (42, true)} :=
  st hres (c231 R hF hres) (c440 R hF hres) 28 (by decide)
lemma c442 : R {(29, true), (42, true), (57, false), (70, true), (85, false)} :=
  st hres (c441 R hF hres) (c343 R hF hres) 15 (by decide)
lemma c443 : R {(42, true), (43, true), (57, false), (70, true), (85, false)} :=
  st hres (c442 R hF hres) (c439 R hF hres) 29 (by decide)
lemma c444 : R {(42, true), (56, false), (57, false), (70, true), (85, false)} :=
  st hres (c443 R hF hres) (c50 R hF hres) 43 (by decide)
lemma c445 : R {(42, true), (56, false), (70, true), (85, false)} :=
  st hres (c346 R hF hres) (c444 R hF hres) 57 (by decide)
lemma c446 : R {(42, true), (56, false), (70, true), (84, false)} :=
  st hres (c319 R hF hres) (c445 R hF hres) 85 (by decide)
lemma c447 : R {(55, true), (56, false), (70, true), (84, false)} :=
  st hres (c446 R hF hres) (c384 R hF hres) 42 (by decide)
lemma c448 : R {(55, true), (56, true), (69, false)} := hF _ (by decide)
lemma c449 : R {(55, true), (69, false), (70, true), (84, false)} :=
  st hres (c448 R hF hres) (c447 R hF hres) 56 (by decide)
lemma c450 : R {(55, true), (69, false), (83, true), (84, false)} :=
  st hres (c449 R hF hres) (c333 R hF hres) 70 (by decide)
lemma c451 : R {(55, true), (69, false), (83, true), (97, false)} :=
  st hres (c353 R hF hres) (c450 R hF hres) 84 (by decide)
lemma c452 : R {(55, true), (69, false), (83, true), (96, false)} :=
  st hres (c356 R hF hres) (c451 R hF hres) 97 (by decide)
lemma c453 : R {(55, true), (69, false), (82, true), (96, false)} :=
  st hres (c452 R hF hres) (c375 R hF hres) 83 (by decide)
lemma c454 : R {(55, true), (68, false), (82, true), (96, false)} :=
  st hres (c379 R hF hres) (c453 R hF hres) 69 (by decide)
lemma c455 : R {(40, true), (68, false), (82, true), (96, false)} :=
  st hres (c454 R hF hres) (c381 R hF hres) 55 (by decide)
lemma c456 : R {(39, true), (68, false), (82, true), (96, false)} :=
  st hres (c455 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c457 : R {(39, true), (53, false), (68, false), (81, true), (96, false)} :=
  st hres (c456 R hF hres) (c372 R hF hres) 82 (by decide)
lemma c458 : R {(68, true), (69, false), (83, false), (96, false)} :=
  st hres (c375 R hF hres) (c122 R hF hres) 82 (by decide)
lemma c459 : R {(41, true), (55, false), (68, true), (69, false), (96, false)} :=
  st hres (c377 R hF hres) (c458 R hF hres) 83 (by decide)
lemma c460 : R {(69, true), (70, true), (84, true), (97, false)} :=
  st hres (c353 R hF hres) (c331 R hF hres) 83 (by decide)
lemma c461 : R {(41, true), (55, false), (69, true), (70, true), (97, false)} :=
  st hres (c460 R hF hres) (c352 R hF hres) 84 (by decide)
lemma c462 : R {(41, true), (55, false), (69, true), (97, false)} :=
  st hres (c461 R hF hres) (c330 R hF hres) 70 (by decide)
lemma c463 : R {(41, true), (55, false), (69, true), (96, false)} :=
  st hres (c356 R hF hres) (c462 R hF hres) 97 (by decide)
lemma c464 : R {(41, true), (55, false), (68, true), (96, false)} :=
  st hres (c463 R hF hres) (c459 R hF hres) 69 (by decide)
lemma c465 : R {(41, true), (54, false), (68, true), (96, false)} :=
  st hres (c362 R hF hres) (c464 R hF hres) 55 (by decide)
lemma c466 : R {(40, true), (54, false), (68, true), (96, false)} :=
  st hres (c465 R hF hres) (c46 R hF hres) 41 (by decide)
lemma c467 : R {(39, true), (54, false), (68, true), (96, false)} :=
  st hres (c466 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c468 : R {(39, true), (53, false), (68, true), (96, false)} :=
  st hres (c366 R hF hres) (c467 R hF hres) 54 (by decide)
lemma c469 : R {(39, true), (53, false), (81, true), (96, false)} :=
  st hres (c468 R hF hres) (c457 R hF hres) 68 (by decide)
lemma c470 : R {(81, true), (95, false), (96, true)} := hF _ (by decide)
lemma c471 : R {(39, true), (53, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c469 R hF hres) 96 (by decide)
lemma c472 : R {(94, false), (95, true)} := hF _ (by decide)
lemma c473 : R {(80, false), (81, true), (94, true)} := hF _ (by decide)
lemma c474 : R {(80, false), (81, true), (95, true)} :=
  st hres (c473 R hF hres) (c472 R hF hres) 94 (by decide)
lemma c475 : R {(39, true), (53, false), (80, false), (81, true)} :=
  st hres (c474 R hF hres) (c471 R hF hres) 95 (by decide)
lemma c476 : R {(39, true), (53, false), (67, true), (80, false)} :=
  st hres (c475 R hF hres) (c370 R hF hres) 81 (by decide)
lemma c477 : R {(39, true), (53, false), (66, true), (80, false)} :=
  st hres (c476 R hF hres) (c120 R hF hres) 67 (by decide)
lemma c478 : R {(52, false), (53, true), (66, true)} := hF _ (by decide)
lemma c479 : R {(39, true), (52, false), (66, true), (80, false)} :=
  st hres (c478 R hF hres) (c477 R hF hres) 53 (by decide)
lemma c480 : R {(10, true), (52, false), (66, true), (80, false)} :=
  st hres (c479 R hF hres) (c43 R hF hres) 39 (by decide)
lemma c481 : R {(9, true), (52, false), (66, true), (80, false)} :=
  st hres (c480 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c482 : R {(37, true), (51, false), (52, true)} := hF _ (by decide)
lemma c483 : R {(9, true), (51, false), (52, true)} :=
  st hres (c482 R hF hres) (c94 R hF hres) 37 (by decide)
lemma c484 : R {(9, true), (51, false), (66, true), (80, false)} :=
  st hres (c483 R hF hres) (c481 R hF hres) 52 (by decide)
lemma c485 : R {(9, true), (51, false), (65, true), (80, false)} :=
  st hres (c484 R hF hres) (c119 R hF hres) 66 (by decide)
lemma c486 : R {(65, true), (79, false), (80, true)} := hF _ (by decide)
lemma c487 : R {(9, true), (51, false), (65, true), (79, false)} :=
  st hres (c486 R hF hres) (c485 R hF hres) 80 (by decide)
lemma c488 : R {(65, false), (79, true), (80, false)} := hF _ (by decide)
lemma c489 : R {(80, true), (81, false), (94, false)} := hF _ (by decide)
lemma c490 : R {(94, true), (95, false)} := hF _ (by decide)
lemma c491 : R {(80, true), (81, false), (95, false)} :=
  st hres (c490 R hF hres) (c489 R hF hres) 94 (by decide)
lemma c492 : R {(39, true), (53, false), (80, true), (95, false)} :=
  st hres (c471 R hF hres) (c491 R hF hres) 81 (by decide)
lemma c493 : R {(39, false), (53, true), (54, false)} := hF _ (by decide)
lemma c494 : R {(54, true), (68, false), (82, true), (96, false)} :=
  st hres (c454 R hF hres) (c373 R hF hres) 55 (by decide)
lemma c495 : R {(39, false), (53, true), (68, false), (82, true), (96, false)} :=
  st hres (c494 R hF hres) (c493 R hF hres) 54 (by decide)
lemma c496 : R {(53, true), (68, false), (82, true), (96, false)} :=
  st hres (c456 R hF hres) (c495 R hF hres) 39 (by decide)
lemma c497 : R {(53, true), (67, false), (68, true)} := hF _ (by decide)
lemma c498 : R {(53, true), (67, false), (82, true), (96, false)} :=
  st hres (c497 R hF hres) (c496 R hF hres) 68 (by decide)
lemma c499 : R {(53, true), (67, false), (81, true), (96, false)} :=
  st hres (c498 R hF hres) (c371 R hF hres) 82 (by decide)
lemma c500 : R {(53, true), (67, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c499 R hF hres) 96 (by decide)
lemma c501 : R {(53, true), (67, false), (80, true), (95, false)} :=
  st hres (c500 R hF hres) (c491 R hF hres) 81 (by decide)
lemma c502 : R {(66, false), (67, true), (80, true)} := hF _ (by decide)
lemma c503 : R {(52, false), (53, true), (67, true), (80, true)} :=
  st hres (c478 R hF hres) (c502 R hF hres) 66 (by decide)
lemma c504 : R {(52, false), (53, true), (80, true), (95, false)} :=
  st hres (c503 R hF hres) (c501 R hF hres) 67 (by decide)
lemma c505 : R {(39, true), (52, false), (80, true), (95, false)} :=
  st hres (c504 R hF hres) (c492 R hF hres) 53 (by decide)
lemma c506 : R {(10, true), (52, false), (80, true), (95, false)} :=
  st hres (c505 R hF hres) (c43 R hF hres) 39 (by decide)
lemma c507 : R {(10, true), (52, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c506 R hF hres) 95 (by decide)
lemma c508 : R {(9, true), (52, false), (80, true), (94, false)} :=
  st hres (c507 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c509 : R {(52, true), (53, false), (66, false)} := hF _ (by decide)
lemma c510 : R {(53, true), (66, false), (80, true), (95, false)} :=
  st hres (c502 R hF hres) (c501 R hF hres) 67 (by decide)
lemma c511 : R {(52, true), (66, false), (80, true), (95, false)} :=
  st hres (c510 R hF hres) (c509 R hF hres) 53 (by decide)
lemma c512 : R {(52, true), (66, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c511 R hF hres) 95 (by decide)
lemma c513 : R {(51, true), (65, false), (66, true)} := hF _ (by decide)
lemma c514 : R {(9, true), (52, true), (65, false), (66, true)} :=
  st hres (c513 R hF hres) (c483 R hF hres) 51 (by decide)
lemma c515 : R {(9, true), (52, true), (65, false), (80, true), (94, false)} :=
  st hres (c514 R hF hres) (c512 R hF hres) 66 (by decide)
lemma c516 : R {(9, true), (65, false), (80, true), (94, false)} :=
  st hres (c515 R hF hres) (c508 R hF hres) 52 (by decide)
lemma c517 : R {(9, true), (65, false), (79, true), (94, false)} :=
  st hres (c516 R hF hres) (c488 R hF hres) 80 (by decide)
lemma c518 : R {(66, true), (67, false), (81, false), (95, false)} :=
  st hres (c491 R hF hres) (c120 R hF hres) 80 (by decide)
lemma c519 : R {(41, true), (55, false), (82, true), (96, false)} :=
  st hres (c463 R hF hres) (c378 R hF hres) 69 (by decide)
lemma c520 : R {(54, false), (55, true), (69, true), (82, true)} :=
  st hres (c362 R hF hres) (c379 R hF hres) 68 (by decide)
lemma c521 : R {(54, false), (55, true), (82, true), (96, false)} :=
  st hres (c520 R hF hres) (c453 R hF hres) 69 (by decide)
lemma c522 : R {(41, true), (54, false), (82, true), (96, false)} :=
  st hres (c521 R hF hres) (c519 R hF hres) 55 (by decide)
lemma c523 : R {(40, true), (54, false), (82, true), (96, false)} :=
  st hres (c522 R hF hres) (c46 R hF hres) 41 (by decide)
lemma c524 : R {(39, true), (54, false), (82, true), (96, false)} :=
  st hres (c523 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c525 : R {(39, true), (54, true), (67, false), (68, true)} :=
  st hres (c497 R hF hres) (c366 R hF hres) 53 (by decide)
lemma c526 : R {(39, true), (54, true), (67, false), (82, true), (96, false)} :=
  st hres (c525 R hF hres) (c494 R hF hres) 68 (by decide)
lemma c527 : R {(39, true), (67, false), (82, true), (96, false)} :=
  st hres (c526 R hF hres) (c524 R hF hres) 54 (by decide)
lemma c528 : R {(39, true), (67, false), (81, true), (96, false)} :=
  st hres (c527 R hF hres) (c371 R hF hres) 82 (by decide)
lemma c529 : R {(39, true), (67, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c528 R hF hres) 96 (by decide)
lemma c530 : R {(39, true), (66, true), (67, false), (95, false)} :=
  st hres (c529 R hF hres) (c518 R hF hres) 81 (by decide)
lemma c531 : R {(39, true), (66, true), (67, false), (94, false)} :=
  st hres (c472 R hF hres) (c530 R hF hres) 95 (by decide)
lemma c532 : R {(39, true), (53, false), (81, true), (94, false)} :=
  st hres (c472 R hF hres) (c471 R hF hres) 95 (by decide)
lemma c533 : R {(39, true), (53, false), (67, true), (94, false)} :=
  st hres (c532 R hF hres) (c370 R hF hres) 81 (by decide)
lemma c534 : R {(39, true), (53, false), (66, true), (94, false)} :=
  st hres (c533 R hF hres) (c531 R hF hres) 67 (by decide)
lemma c535 : R {(39, true), (52, false), (66, true), (94, false)} :=
  st hres (c478 R hF hres) (c534 R hF hres) 53 (by decide)
lemma c536 : R {(10, true), (52, false), (66, true), (94, false)} :=
  st hres (c535 R hF hres) (c43 R hF hres) 39 (by decide)
lemma c537 : R {(9, true), (52, false), (66, true), (94, false)} :=
  st hres (c536 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c538 : R {(9, true), (51, false), (66, true), (94, false)} :=
  st hres (c483 R hF hres) (c537 R hF hres) 52 (by decide)
lemma c539 : R {(9, true), (51, false), (65, true), (94, false)} :=
  st hres (c538 R hF hres) (c119 R hF hres) 66 (by decide)
lemma c540 : R {(9, true), (51, false), (79, true), (94, false)} :=
  st hres (c539 R hF hres) (c517 R hF hres) 65 (by decide)
lemma c541 : R {(79, true), (93, false), (94, true)} := hF _ (by decide)
lemma c542 : R {(9, true), (51, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c540 R hF hres) 94 (by decide)
lemma c543 : R {(92, false), (93, true)} := hF _ (by decide)
lemma c544 : R {(78, false), (79, true), (92, true)} := hF _ (by decide)
lemma c545 : R {(78, false), (79, true), (93, true)} :=
  st hres (c544 R hF hres) (c543 R hF hres) 92 (by decide)
lemma c546 : R {(9, true), (51, false), (78, false), (79, true)} :=
  st hres (c545 R hF hres) (c542 R hF hres) 93 (by decide)
lemma c547 : R {(9, true), (51, false), (65, true), (78, false)} :=
  st hres (c546 R hF hres) (c487 R hF hres) 79 (by decide)
lemma c548 : R {(9, true), (51, false), (64, true), (78, false)} :=
  st hres (c547 R hF hres) (c118 R hF hres) 65 (by decide)
lemma c549 : R {(50, false), (51, true), (64, true)} := hF _ (by decide)
lemma c550 : R {(36, false), (37, true), (51, true), (64, true)} :=
  st hres (c97 R hF hres) (c549 R hF hres) 50 (by decide)
lemma c551 : R {(9, true), (36, false), (51, true), (64, true)} :=
  st hres (c550 R hF hres) (c95 R hF hres) 37 (by decide)
lemma c552 : R {(9, true), (23, false), (51, true)} :=
  st hres (c69 R hF hres) (c95 R hF hres) 37 (by decide)
lemma c553 : R {(9, true), (22, false), (36, true), (51, true)} :=
  st hres (c70 R hF hres) (c552 R hF hres) 23 (by decide)
lemma c554 : R {(9, true), (22, false), (51, true), (64, true)} :=
  st hres (c553 R hF hres) (c551 R hF hres) 36 (by decide)
lemma c555 : R {(9, true), (22, false), (64, true), (78, false)} :=
  st hres (c554 R hF hres) (c548 R hF hres) 51 (by decide)
lemma c556 : R {(8, true), (22, false), (64, true), (78, false)} :=
  st hres (c555 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c557 : R {(8, true), (21, false), (64, true), (78, false)} :=
  st hres (c76 R hF hres) (c556 R hF hres) 22 (by decide)
lemma c558 : R {(8, true), (21, false), (63, true), (78, false)} :=
  st hres (c557 R hF hres) (c117 R hF hres) 64 (by decide)
lemma c559 : R {(7, true), (21, false), (63, true), (78, false)} :=
  st hres (c558 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c560 : R {(63, true), (77, false), (78, true)} := hF _ (by decide)
lemma c561 : R {(7, true), (21, false), (63, true), (77, false)} :=
  st hres (c560 R hF hres) (c559 R hF hres) 78 (by decide)
lemma c562 : R {(63, false), (77, true), (78, false)} := hF _ (by decide)
lemma c563 : R {(49, false), (64, false), (77, true), (78, false)} :=
  st hres (c114 R hF hres) (c562 R hF hres) 63 (by decide)
lemma c564 : R {(8, true), (21, false), (64, false), (77, true), (78, false)} :=
  st hres (c116 R hF hres) (c563 R hF hres) 49 (by decide)
lemma c565 : R {(8, true), (21, false), (77, true), (78, false)} :=
  st hres (c557 R hF hres) (c564 R hF hres) 64 (by decide)
lemma c566 : R {(7, true), (21, false), (77, true), (78, false)} :=
  st hres (c565 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c567 : R {(78, true), (79, false), (92, false)} := hF _ (by decide)
lemma c568 : R {(92, true), (93, false)} := hF _ (by decide)
lemma c569 : R {(78, true), (79, false), (93, false)} :=
  st hres (c568 R hF hres) (c567 R hF hres) 92 (by decide)
lemma c570 : R {(9, true), (65, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c517 R hF hres) 94 (by decide)
lemma c571 : R {(9, true), (65, false), (78, true), (93, false)} :=
  st hres (c570 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c572 : R {(64, false), (65, true), (78, true)} := hF _ (by decide)
lemma c573 : R {(9, true), (64, false), (78, true), (93, false)} :=
  st hres (c572 R hF hres) (c571 R hF hres) 65 (by decide)
lemma c574 : R {(9, true), (64, false), (78, true), (92, false)} :=
  st hres (c543 R hF hres) (c573 R hF hres) 93 (by decide)
lemma c575 : R {(64, true), (65, false), (79, false), (93, false)} :=
  st hres (c569 R hF hres) (c118 R hF hres) 78 (by decide)
lemma c576 : R {(9, true), (64, true), (65, false), (93, false)} :=
  st hres (c570 R hF hres) (c575 R hF hres) 79 (by decide)
lemma c577 : R {(9, true), (51, false), (65, true), (93, false)} :=
  st hres (c542 R hF hres) (c487 R hF hres) 79 (by decide)
lemma c578 : R {(9, true), (51, false), (64, true), (93, false)} :=
  st hres (c577 R hF hres) (c576 R hF hres) 65 (by decide)
lemma c579 : R {(9, true), (51, false), (64, true), (92, false)} :=
  st hres (c543 R hF hres) (c578 R hF hres) 93 (by decide)
lemma c580 : R {(9, true), (22, false), (64, true), (92, false)} :=
  st hres (c554 R hF hres) (c579 R hF hres) 51 (by decide)
lemma c581 : R {(9, true), (22, false), (78, true), (92, false)} :=
  st hres (c580 R hF hres) (c574 R hF hres) 64 (by decide)
lemma c582 : R {(8, true), (22, false), (78, true), (92, false)} :=
  st hres (c581 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c583 : R {(8, true), (21, false), (78, true), (92, false)} :=
  st hres (c76 R hF hres) (c582 R hF hres) 22 (by decide)
lemma c584 : R {(7, true), (21, false), (78, true), (92, false)} :=
  st hres (c583 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c585 : R {(7, true), (21, false), (77, true), (92, false)} :=
  st hres (c584 R hF hres) (c566 R hF hres) 78 (by decide)
lemma c586 : R {(77, true), (91, false), (92, true)} := hF _ (by decide)
lemma c587 : R {(7, true), (21, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c585 R hF hres) 92 (by decide)
lemma c588 : R {(90, false), (91, true)} := hF _ (by decide)
lemma c589 : R {(76, false), (77, true), (90, true)} := hF _ (by decide)
lemma c590 : R {(76, false), (77, true), (91, true)} :=
  st hres (c589 R hF hres) (c588 R hF hres) 90 (by decide)
lemma c591 : R {(7, true), (21, false), (76, false), (77, true)} :=
  st hres (c590 R hF hres) (c587 R hF hres) 91 (by decide)
lemma c592 : R {(7, true), (21, false), (63, true), (76, false)} :=
  st hres (c591 R hF hres) (c561 R hF hres) 77 (by decide)
lemma c593 : R {(7, true), (21, false), (34, true), (76, false)} :=
  st hres (c592 R hF hres) (c113 R hF hres) 63 (by decide)
lemma c594 : R {(7, true), (20, false), (34, true), (76, false)} :=
  st hres (c135 R hF hres) (c593 R hF hres) 21 (by decide)
lemma c595 : R {(6, true), (20, false), (34, true), (76, false)} :=
  st hres (c594 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c596 : R {(6, true), (19, false), (34, true), (76, false)} :=
  st hres (c142 R hF hres) (c595 R hF hres) 20 (by decide)
lemma c597 : R {(6, true), (19, false), (33, true), (76, false)} :=
  st hres (c596 R hF hres) (c58 R hF hres) 34 (by decide)
lemma c598 : R {(7, true), (21, false), (34, true), (48, false), (49, false)} :=
  st hres (c81 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c599 : R {(48, false), (49, true), (63, true), (76, true)} :=
  st hres (c138 R hF hres) (c181 R hF hres) 62 (by decide)
lemma c600 : R {(7, true), (21, false), (48, false), (49, true), (76, true)} :=
  st hres (c599 R hF hres) (c106 R hF hres) 63 (by decide)
lemma c601 : R {(7, true), (21, false), (34, true), (48, false), (76, true)} :=
  st hres (c600 R hF hres) (c598 R hF hres) 49 (by decide)
lemma c602 : R {(7, true), (20, false), (34, true), (48, false), (76, true)} :=
  st hres (c135 R hF hres) (c601 R hF hres) 21 (by decide)
lemma c603 : R {(6, true), (20, false), (34, true), (48, false), (76, true)} :=
  st hres (c602 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c604 : R {(6, true), (19, false), (34, true), (48, false), (76, true)} :=
  st hres (c142 R hF hres) (c603 R hF hres) 20 (by decide)
lemma c605 : R {(6, true), (19, false), (33, true), (48, false), (76, true)} :=
  st hres (c604 R hF hres) (c58 R hF hres) 34 (by decide)
lemma c606 : R {(6, true), (19, false), (33, true), (47, false), (76, true)} :=
  st hres (c145 R hF hres) (c605 R hF hres) 48 (by decide)
lemma c607 : R {(6, true), (19, false), (33, true), (47, false)} :=
  st hres (c606 R hF hres) (c597 R hF hres) 76 (by decide)
lemma c608 : R {(5, true), (19, false), (33, true), (47, false)} :=
  st hres (c607 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c609 : R {(19, false), (34, false), (47, true), (48, false)} :=
  st hres (c58 R hF hres) (c245 R hF hres) 33 (by decide)
lemma c610 : R {(9, true), (23, false), (36, true), (50, false)} :=
  st hres (c69 R hF hres) (c61 R hF hres) 37 (by decide)
lemma c611 : R {(9, true), (23, false), (50, true), (64, false)} :=
  st hres (c552 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c612 : R {(9, true), (23, false), (36, true), (64, false)} :=
  st hres (c611 R hF hres) (c610 R hF hres) 50 (by decide)
lemma c613 : R {(9, true), (23, false), (36, true), (65, false), (78, false)} :=
  st hres (c118 R hF hres) (c612 R hF hres) 64 (by decide)
lemma c614 : R {(9, true), (23, false), (65, true), (66, false)} :=
  st hres (c552 R hF hres) (c119 R hF hres) 51 (by decide)
lemma c615 : R {(11, true), (40, false)} :=
  st hres (c33 R hF hres) (c21 R hF hres) 26 (by decide)
lemma c616 : R {(11, true), (54, false), (68, true), (82, false)} :=
  st hres (c364 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c617 : R {(11, true), (53, false), (54, true)} :=
  st hres (c366 R hF hres) (c37 R hF hres) 39 (by decide)
lemma c618 : R {(11, true), (53, false), (68, true), (82, false)} :=
  st hres (c617 R hF hres) (c616 R hF hres) 54 (by decide)
lemma c619 : R {(11, true), (53, false), (67, true), (82, false)} :=
  st hres (c618 R hF hres) (c121 R hF hres) 68 (by decide)
lemma c620 : R {(11, true), (53, false), (67, true), (81, false)} :=
  st hres (c369 R hF hres) (c619 R hF hres) 82 (by decide)
lemma c621 : R {(11, true), (68, false), (82, true), (96, false)} :=
  st hres (c455 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c622 : R {(11, true), (53, false), (68, false), (81, true), (96, false)} :=
  st hres (c621 R hF hres) (c372 R hF hres) 82 (by decide)
lemma c623 : R {(11, true), (54, false), (68, true), (96, false)} :=
  st hres (c466 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c624 : R {(11, true), (53, false), (68, true), (96, false)} :=
  st hres (c617 R hF hres) (c623 R hF hres) 54 (by decide)
lemma c625 : R {(11, true), (53, false), (81, true), (96, false)} :=
  st hres (c624 R hF hres) (c622 R hF hres) 68 (by decide)
lemma c626 : R {(11, true), (53, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c625 R hF hres) 96 (by decide)
lemma c627 : R {(11, true), (53, false), (80, false), (81, true)} :=
  st hres (c474 R hF hres) (c626 R hF hres) 95 (by decide)
lemma c628 : R {(11, true), (53, false), (67, true), (80, false)} :=
  st hres (c627 R hF hres) (c620 R hF hres) 81 (by decide)
lemma c629 : R {(11, true), (53, false), (66, true), (80, false)} :=
  st hres (c628 R hF hres) (c120 R hF hres) 67 (by decide)
lemma c630 : R {(11, true), (38, false), (52, true)} :=
  st hres (c88 R hF hres) (c37 R hF hres) 39 (by decide)
lemma c631 : R {(11, true), (24, false), (38, true)} :=
  st hres (c64 R hF hres) (c23 R hF hres) 25 (by decide)
lemma c632 : R {(11, true), (24, false), (52, true)} :=
  st hres (c631 R hF hres) (c630 R hF hres) 38 (by decide)
lemma c633 : R {(11, true), (24, false), (53, true), (66, true)} :=
  st hres (c632 R hF hres) (c478 R hF hres) 52 (by decide)
lemma c634 : R {(11, true), (24, false), (66, true), (80, false)} :=
  st hres (c633 R hF hres) (c629 R hF hres) 53 (by decide)
lemma c635 : R {(10, true), (24, false), (66, true), (80, false)} :=
  st hres (c634 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c636 : R {(9, true), (24, false), (66, true), (80, false)} :=
  st hres (c635 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c637 : R {(9, true), (23, false), (66, true), (80, false)} :=
  st hres (c67 R hF hres) (c636 R hF hres) 24 (by decide)
lemma c638 : R {(9, true), (23, false), (65, true), (80, false)} :=
  st hres (c637 R hF hres) (c614 R hF hres) 66 (by decide)
lemma c639 : R {(9, true), (23, false), (65, true), (79, false)} :=
  st hres (c486 R hF hres) (c638 R hF hres) 80 (by decide)
lemma c640 : R {(11, true), (54, false), (82, true), (96, false)} :=
  st hres (c523 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c641 : R {(11, true), (54, true), (67, false), (68, true)} :=
  st hres (c497 R hF hres) (c617 R hF hres) 53 (by decide)
lemma c642 : R {(11, true), (54, true), (67, false), (82, true), (96, false)} :=
  st hres (c641 R hF hres) (c494 R hF hres) 68 (by decide)
lemma c643 : R {(11, true), (67, false), (82, true), (96, false)} :=
  st hres (c642 R hF hres) (c640 R hF hres) 54 (by decide)
lemma c644 : R {(11, true), (67, false), (81, true), (96, false)} :=
  st hres (c643 R hF hres) (c371 R hF hres) 82 (by decide)
lemma c645 : R {(11, true), (67, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c644 R hF hres) 96 (by decide)
lemma c646 : R {(11, true), (66, true), (67, false), (95, false)} :=
  st hres (c645 R hF hres) (c518 R hF hres) 81 (by decide)
lemma c647 : R {(11, true), (66, true), (67, false), (94, false)} :=
  st hres (c472 R hF hres) (c646 R hF hres) 95 (by decide)
lemma c648 : R {(11, true), (53, false), (81, true), (94, false)} :=
  st hres (c472 R hF hres) (c626 R hF hres) 95 (by decide)
lemma c649 : R {(11, true), (53, false), (67, true), (94, false)} :=
  st hres (c648 R hF hres) (c620 R hF hres) 81 (by decide)
lemma c650 : R {(11, true), (53, false), (66, true), (94, false)} :=
  st hres (c649 R hF hres) (c647 R hF hres) 67 (by decide)
lemma c651 : R {(11, true), (24, false), (66, true), (94, false)} :=
  st hres (c633 R hF hres) (c650 R hF hres) 53 (by decide)
lemma c652 : R {(10, true), (24, false), (66, true), (94, false)} :=
  st hres (c651 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c653 : R {(9, true), (24, false), (66, true), (94, false)} :=
  st hres (c652 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c654 : R {(9, true), (23, false), (66, true), (94, false)} :=
  st hres (c67 R hF hres) (c653 R hF hres) 24 (by decide)
lemma c655 : R {(9, true), (23, false), (65, true), (94, false)} :=
  st hres (c654 R hF hres) (c614 R hF hres) 66 (by decide)
lemma c656 : R {(9, true), (23, false), (79, true), (94, false)} :=
  st hres (c655 R hF hres) (c517 R hF hres) 65 (by decide)
lemma c657 : R {(9, true), (23, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c656 R hF hres) 94 (by decide)
lemma c658 : R {(9, true), (23, false), (78, false), (79, true)} :=
  st hres (c545 R hF hres) (c657 R hF hres) 93 (by decide)
lemma c659 : R {(9, true), (23, false), (65, true), (78, false)} :=
  st hres (c658 R hF hres) (c639 R hF hres) 79 (by decide)
lemma c660 : R {(9, true), (23, false), (36, true), (78, false)} :=
  st hres (c659 R hF hres) (c613 R hF hres) 65 (by decide)
lemma c661 : R {(9, true), (22, false), (36, true), (78, false)} :=
  st hres (c70 R hF hres) (c660 R hF hres) 23 (by decide)
lemma c662 : R {(8, true), (22, false), (36, true), (78, false)} :=
  st hres (c661 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c663 : R {(8, true), (21, false), (36, true), (78, false)} :=
  st hres (c76 R hF hres) (c662 R hF hres) 22 (by decide)
lemma c664 : R {(7, true), (21, false), (36, true), (78, false)} :=
  st hres (c663 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c665 : R {(7, true), (21, false), (35, true), (78, false)} :=
  st hres (c664 R hF hres) (c60 R hF hres) 36 (by decide)
lemma c666 : R {(7, true), (21, false), (35, true), (77, false), (78, true)} :=
  st hres (c560 R hF hres) (c107 R hF hres) 63 (by decide)
lemma c667 : R {(7, true), (21, false), (35, true), (77, false)} :=
  st hres (c666 R hF hres) (c665 R hF hres) 78 (by decide)
lemma c668 : R {(7, true), (21, false), (35, true), (76, false)} :=
  st hres (c591 R hF hres) (c667 R hF hres) 77 (by decide)
lemma c669 : R {(7, true), (21, false), (35, true), (48, false), (76, true)} :=
  st hres (c600 R hF hres) (c81 R hF hres) 49 (by decide)
lemma c670 : R {(7, true), (21, false), (35, true), (48, false)} :=
  st hres (c669 R hF hres) (c668 R hF hres) 76 (by decide)
lemma c671 : R {(7, true), (21, false), (34, true), (48, false)} :=
  st hres (c670 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c672 : R {(7, true), (20, false), (34, true), (48, false)} :=
  st hres (c135 R hF hres) (c671 R hF hres) 21 (by decide)
lemma c673 : R {(6, true), (20, false), (34, true), (48, false)} :=
  st hres (c672 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c674 : R {(6, true), (19, false), (34, true), (48, false)} :=
  st hres (c142 R hF hres) (c673 R hF hres) 20 (by decide)
lemma c675 : R {(6, true), (19, false), (47, true), (48, false)} :=
  st hres (c674 R hF hres) (c609 R hF hres) 34 (by decide)
lemma c676 : R {(8, true), (9, false), (23, false), (36, false)} :=
  st hres (c252 R hF hres) (c12 R hF hres) 22 (by decide)
lemma c677 : R {(8, true), (23, false), (36, false), (51, true)} :=
  st hres (c552 R hF hres) (c676 R hF hres) 9 (by decide)
lemma c678 : R {(23, true), (36, false), (50, true), (51, true)} :=
  st hres (c97 R hF hres) (c261 R hF hres) 37 (by decide)
lemma c679 : R {(8, true), (36, false), (50, true), (51, true)} :=
  st hres (c678 R hF hres) (c677 R hF hres) 23 (by decide)
lemma c680 : R {(8, true), (36, false), (50, true), (64, false)} :=
  st hres (c679 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c681 : R {(7, true), (36, false), (50, true), (64, false)} :=
  st hres (c680 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c682 : R {(36, true), (37, false), (51, false), (64, false)} :=
  st hres (c85 R hF hres) (c61 R hF hres) 50 (by decide)
lemma c683 : R {(9, true), (36, true), (37, false), (64, false)} :=
  st hres (c95 R hF hres) (c682 R hF hres) 51 (by decide)
lemma c684 : R {(9, true), (22, false), (36, true), (64, false)} :=
  st hres (c71 R hF hres) (c683 R hF hres) 37 (by decide)
lemma c685 : R {(8, true), (22, false), (36, true), (64, false)} :=
  st hres (c684 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c686 : R {(8, true), (22, true), (35, false), (36, true)} :=
  st hres (c266 R hF hres) (c76 R hF hres) 21 (by decide)
lemma c687 : R {(8, true), (35, false), (36, true), (64, false)} :=
  st hres (c686 R hF hres) (c685 R hF hres) 22 (by decide)
lemma c688 : R {(7, true), (35, false), (36, true), (64, false)} :=
  st hres (c687 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c689 : R {(7, true), (35, false), (50, true), (64, false)} :=
  st hres (c688 R hF hres) (c681 R hF hres) 36 (by decide)
lemma c690 : R {(7, true), (35, false), (49, true), (64, false)} :=
  st hres (c689 R hF hres) (c82 R hF hres) 50 (by decide)
lemma c691 : R {(7, true), (35, false), (49, true), (63, false)} :=
  st hres (c105 R hF hres) (c690 R hF hres) 64 (by decide)
lemma c692 : R {(7, true), (35, false), (48, true), (63, false), (76, false)} :=
  st hres (c691 R hF hres) (c111 R hF hres) 49 (by decide)
lemma c693 : R {(35, false), (50, false), (63, true), (64, false)} :=
  st hres (c82 R hF hres) (c114 R hF hres) 49 (by decide)
lemma c694 : R {(7, true), (35, false), (63, true), (64, false)} :=
  st hres (c689 R hF hres) (c693 R hF hres) 50 (by decide)
lemma c695 : R {(7, true), (22, false), (64, true), (78, false)} :=
  st hres (c556 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c696 : R {(23, true), (24, false), (66, true), (80, false)} :=
  st hres (c635 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c697 : R {(24, true), (52, false), (66, true), (80, false)} :=
  st hres (c479 R hF hres) (c42 R hF hres) 39 (by decide)
lemma c698 : R {(23, true), (52, false), (66, true), (80, false)} :=
  st hres (c697 R hF hres) (c696 R hF hres) 24 (by decide)
lemma c699 : R {(23, true), (51, false), (52, true)} :=
  st hres (c482 R hF hres) (c260 R hF hres) 37 (by decide)
lemma c700 : R {(23, true), (51, false), (66, true), (80, false)} :=
  st hres (c699 R hF hres) (c698 R hF hres) 52 (by decide)
lemma c701 : R {(23, true), (51, false), (65, true), (80, false)} :=
  st hres (c700 R hF hres) (c119 R hF hres) 66 (by decide)
lemma c702 : R {(23, true), (51, false), (65, true), (79, false)} :=
  st hres (c486 R hF hres) (c701 R hF hres) 80 (by decide)
lemma c703 : R {(11, true), (53, false), (80, true), (95, false)} :=
  st hres (c626 R hF hres) (c491 R hF hres) 81 (by decide)
lemma c704 : R {(11, true), (24, false), (53, true), (67, true), (80, true)} :=
  st hres (c632 R hF hres) (c503 R hF hres) 52 (by decide)
lemma c705 : R {(11, true), (24, false), (53, true), (80, true), (95, false)} :=
  st hres (c704 R hF hres) (c501 R hF hres) 67 (by decide)
lemma c706 : R {(11, true), (24, false), (80, true), (95, false)} :=
  st hres (c705 R hF hres) (c703 R hF hres) 53 (by decide)
lemma c707 : R {(10, true), (24, false), (80, true), (95, false)} :=
  st hres (c706 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c708 : R {(10, true), (24, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c707 R hF hres) 95 (by decide)
lemma c709 : R {(23, true), (24, false), (80, true), (94, false)} :=
  st hres (c708 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c710 : R {(24, true), (52, false), (80, true), (95, false)} :=
  st hres (c505 R hF hres) (c42 R hF hres) 39 (by decide)
lemma c711 : R {(24, true), (52, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c710 R hF hres) 95 (by decide)
lemma c712 : R {(23, true), (52, false), (80, true), (94, false)} :=
  st hres (c711 R hF hres) (c709 R hF hres) 24 (by decide)
lemma c713 : R {(23, true), (52, true), (65, false), (66, true)} :=
  st hres (c513 R hF hres) (c699 R hF hres) 51 (by decide)
lemma c714 : R {(23, true), (52, true), (65, false), (80, true), (94, false)} :=
  st hres (c713 R hF hres) (c512 R hF hres) 66 (by decide)
lemma c715 : R {(23, true), (65, false), (80, true), (94, false)} :=
  st hres (c714 R hF hres) (c712 R hF hres) 52 (by decide)
lemma c716 : R {(23, true), (65, false), (79, true), (94, false)} :=
  st hres (c715 R hF hres) (c488 R hF hres) 80 (by decide)
lemma c717 : R {(23, true), (24, false), (66, true), (94, false)} :=
  st hres (c652 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c718 : R {(24, true), (52, false), (66, true), (94, false)} :=
  st hres (c535 R hF hres) (c42 R hF hres) 39 (by decide)
lemma c719 : R {(23, true), (52, false), (66, true), (94, false)} :=
  st hres (c718 R hF hres) (c717 R hF hres) 24 (by decide)
lemma c720 : R {(23, true), (51, false), (66, true), (94, false)} :=
  st hres (c699 R hF hres) (c719 R hF hres) 52 (by decide)
lemma c721 : R {(23, true), (51, false), (65, true), (94, false)} :=
  st hres (c720 R hF hres) (c119 R hF hres) 66 (by decide)
lemma c722 : R {(23, true), (51, false), (79, true), (94, false)} :=
  st hres (c721 R hF hres) (c716 R hF hres) 65 (by decide)
lemma c723 : R {(23, true), (51, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c722 R hF hres) 94 (by decide)
lemma c724 : R {(23, true), (51, false), (78, false), (79, true)} :=
  st hres (c545 R hF hres) (c723 R hF hres) 93 (by decide)
lemma c725 : R {(23, true), (51, false), (65, true), (78, false)} :=
  st hres (c724 R hF hres) (c702 R hF hres) 79 (by decide)
lemma c726 : R {(23, true), (51, false), (64, true), (78, false)} :=
  st hres (c725 R hF hres) (c118 R hF hres) 65 (by decide)
lemma c727 : R {(23, true), (36, false), (51, true), (64, true)} :=
  st hres (c550 R hF hres) (c261 R hF hres) 37 (by decide)
lemma c728 : R {(23, true), (36, false), (64, true), (78, false)} :=
  st hres (c727 R hF hres) (c726 R hF hres) 51 (by decide)
lemma c729 : R {(22, true), (36, false), (64, true), (78, false)} :=
  st hres (c728 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c730 : R {(7, true), (36, false), (64, true), (78, false)} :=
  st hres (c729 R hF hres) (c695 R hF hres) 22 (by decide)
lemma c731 : R {(8, true), (35, false), (36, true), (78, false)} :=
  st hres (c686 R hF hres) (c662 R hF hres) 22 (by decide)
lemma c732 : R {(7, true), (35, false), (36, true), (78, false)} :=
  st hres (c731 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c733 : R {(7, true), (35, false), (64, true), (78, false)} :=
  st hres (c732 R hF hres) (c730 R hF hres) 36 (by decide)
lemma c734 : R {(7, true), (35, false), (63, true), (78, false)} :=
  st hres (c733 R hF hres) (c694 R hF hres) 64 (by decide)
lemma c735 : R {(7, true), (35, false), (63, true), (77, false)} :=
  st hres (c560 R hF hres) (c734 R hF hres) 78 (by decide)
lemma c736 : R {(7, true), (35, false), (64, false), (77, true), (78, false)} :=
  st hres (c690 R hF hres) (c563 R hF hres) 49 (by decide)
lemma c737 : R {(7, true), (35, false), (77, true), (78, false)} :=
  st hres (c733 R hF hres) (c736 R hF hres) 64 (by decide)
lemma c738 : R {(7, true), (22, false), (78, true), (92, false)} :=
  st hres (c582 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c739 : R {(23, true), (65, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c716 R hF hres) 94 (by decide)
lemma c740 : R {(23, true), (65, false), (78, true), (93, false)} :=
  st hres (c739 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c741 : R {(23, true), (64, false), (78, true), (93, false)} :=
  st hres (c572 R hF hres) (c740 R hF hres) 65 (by decide)
lemma c742 : R {(23, true), (64, false), (78, true), (92, false)} :=
  st hres (c543 R hF hres) (c741 R hF hres) 93 (by decide)
lemma c743 : R {(23, true), (64, true), (65, false), (93, false)} :=
  st hres (c739 R hF hres) (c575 R hF hres) 79 (by decide)
lemma c744 : R {(23, true), (51, false), (65, true), (93, false)} :=
  st hres (c723 R hF hres) (c702 R hF hres) 79 (by decide)
lemma c745 : R {(23, true), (51, false), (64, true), (93, false)} :=
  st hres (c744 R hF hres) (c743 R hF hres) 65 (by decide)
lemma c746 : R {(23, true), (51, false), (64, true), (92, false)} :=
  st hres (c543 R hF hres) (c745 R hF hres) 93 (by decide)
lemma c747 : R {(23, true), (36, false), (64, true), (92, false)} :=
  st hres (c727 R hF hres) (c746 R hF hres) 51 (by decide)
lemma c748 : R {(23, true), (36, false), (78, true), (92, false)} :=
  st hres (c747 R hF hres) (c742 R hF hres) 64 (by decide)
lemma c749 : R {(22, true), (36, false), (78, true), (92, false)} :=
  st hres (c748 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c750 : R {(7, true), (36, false), (78, true), (92, false)} :=
  st hres (c749 R hF hres) (c738 R hF hres) 22 (by decide)
lemma c751 : R {(9, true), (23, false), (65, true), (93, false)} :=
  st hres (c657 R hF hres) (c639 R hF hres) 79 (by decide)
lemma c752 : R {(9, true), (23, false), (64, true), (93, false)} :=
  st hres (c751 R hF hres) (c576 R hF hres) 65 (by decide)
lemma c753 : R {(9, true), (23, false), (36, true), (93, false)} :=
  st hres (c752 R hF hres) (c612 R hF hres) 64 (by decide)
lemma c754 : R {(9, true), (23, false), (36, true), (92, false)} :=
  st hres (c543 R hF hres) (c753 R hF hres) 93 (by decide)
lemma c755 : R {(9, true), (22, false), (36, true), (92, false)} :=
  st hres (c70 R hF hres) (c754 R hF hres) 23 (by decide)
lemma c756 : R {(8, true), (22, false), (36, true), (92, false)} :=
  st hres (c755 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c757 : R {(8, true), (35, false), (36, true), (92, false)} :=
  st hres (c686 R hF hres) (c756 R hF hres) 22 (by decide)
lemma c758 : R {(7, true), (35, false), (36, true), (92, false)} :=
  st hres (c757 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c759 : R {(7, true), (35, false), (78, true), (92, false)} :=
  st hres (c758 R hF hres) (c750 R hF hres) 36 (by decide)
lemma c760 : R {(7, true), (35, false), (77, true), (92, false)} :=
  st hres (c759 R hF hres) (c737 R hF hres) 78 (by decide)
lemma c761 : R {(7, true), (35, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c760 R hF hres) 92 (by decide)
lemma c762 : R {(7, true), (35, false), (76, false), (77, true)} :=
  st hres (c590 R hF hres) (c761 R hF hres) 91 (by decide)
lemma c763 : R {(7, true), (35, false), (63, true), (76, false)} :=
  st hres (c762 R hF hres) (c735 R hF hres) 77 (by decide)
lemma c764 : R {(7, true), (35, false), (48, true), (76, false)} :=
  st hres (c763 R hF hres) (c692 R hF hres) 63 (by decide)
lemma c765 : R {(7, true), (34, false), (48, true), (76, false)} :=
  st hres (c270 R hF hres) (c764 R hF hres) 35 (by decide)
lemma c766 : R {(7, true), (20, false), (48, true), (76, false)} :=
  st hres (c594 R hF hres) (c765 R hF hres) 34 (by decide)
lemma c767 : R {(6, true), (20, false), (48, true), (76, false)} :=
  st hres (c766 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c768 : R {(6, true), (19, false), (48, true), (76, false)} :=
  st hres (c142 R hF hres) (c767 R hF hres) 20 (by decide)
lemma c769 : R {(6, true), (19, false), (47, true), (76, false)} :=
  st hres (c768 R hF hres) (c675 R hF hres) 48 (by decide)
lemma c770 : R {(6, true), (19, false), (47, true), (48, false), (76, true)} :=
  st hres (c604 R hF hres) (c609 R hF hres) 34 (by decide)
lemma c771 : R {(6, true), (19, false), (48, true), (62, false), (76, true)} :=
  st hres (c142 R hF hres) (c401 R hF hres) 20 (by decide)
lemma c772 : R {(6, true), (19, false), (47, true), (62, false), (76, true)} :=
  st hres (c771 R hF hres) (c770 R hF hres) 48 (by decide)
lemma c773 : R {(6, true), (19, false), (47, true), (61, false), (76, true)} :=
  st hres (c189 R hF hres) (c772 R hF hres) 62 (by decide)
lemma c774 : R {(6, true), (19, false), (47, true), (61, false)} :=
  st hres (c773 R hF hres) (c769 R hF hres) 76 (by decide)
lemma c775 : R {(5, true), (19, false), (47, true), (61, false)} :=
  st hres (c774 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c776 : R {(50, true), (51, false), (65, false), (78, false)} :=
  st hres (c118 R hF hres) (c85 R hF hres) 64 (by decide)
lemma c777 : R {(9, true), (37, false), (50, true), (65, false), (78, false)} :=
  st hres (c95 R hF hres) (c776 R hF hres) 51 (by decide)
lemma c778 : R {(9, false), (10, true)} := hF _ (by decide)
lemma c779 : R {(10, true), (23, false), (24, true)} :=
  st hres (c67 R hF hres) (c778 R hF hres) 9 (by decide)
lemma c780 : R {(10, true), (23, false), (38, true)} :=
  st hres (c779 R hF hres) (c65 R hF hres) 24 (by decide)
lemma c781 : R {(10, true), (37, false), (38, true)} :=
  st hres (c92 R hF hres) (c780 R hF hres) 23 (by decide)
lemma c782 : R {(10, true), (37, false), (52, true)} :=
  st hres (c781 R hF hres) (c90 R hF hres) 38 (by decide)
lemma c783 : R {(10, true), (37, false), (51, true)} :=
  st hres (c782 R hF hres) (c86 R hF hres) 52 (by decide)
lemma c784 : R {(10, true), (37, false), (65, true), (66, false)} :=
  st hres (c783 R hF hres) (c119 R hF hres) 51 (by decide)
lemma c785 : R {(25, true), (54, false), (68, true), (82, false)} :=
  st hres (c364 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c786 : R {(25, true), (53, false), (54, true)} :=
  st hres (c366 R hF hres) (c36 R hF hres) 39 (by decide)
lemma c787 : R {(25, true), (53, false), (68, true), (82, false)} :=
  st hres (c786 R hF hres) (c785 R hF hres) 54 (by decide)
lemma c788 : R {(25, true), (53, false), (67, true), (82, false)} :=
  st hres (c787 R hF hres) (c121 R hF hres) 68 (by decide)
lemma c789 : R {(25, true), (53, false), (67, true), (81, false)} :=
  st hres (c369 R hF hres) (c788 R hF hres) 82 (by decide)
lemma c790 : R {(25, true), (68, false), (82, true), (96, false)} :=
  st hres (c455 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c791 : R {(25, true), (53, false), (68, false), (81, true), (96, false)} :=
  st hres (c790 R hF hres) (c372 R hF hres) 82 (by decide)
lemma c792 : R {(25, true), (54, false), (68, true), (96, false)} :=
  st hres (c466 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c793 : R {(25, true), (53, false), (68, true), (96, false)} :=
  st hres (c786 R hF hres) (c792 R hF hres) 54 (by decide)
lemma c794 : R {(25, true), (53, false), (81, true), (96, false)} :=
  st hres (c793 R hF hres) (c791 R hF hres) 68 (by decide)
lemma c795 : R {(25, true), (53, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c794 R hF hres) 96 (by decide)
lemma c796 : R {(25, true), (53, false), (80, false), (81, true)} :=
  st hres (c474 R hF hres) (c795 R hF hres) 95 (by decide)
lemma c797 : R {(25, true), (53, false), (67, true), (80, false)} :=
  st hres (c796 R hF hres) (c789 R hF hres) 81 (by decide)
lemma c798 : R {(25, true), (53, false), (66, true), (80, false)} :=
  st hres (c797 R hF hres) (c120 R hF hres) 67 (by decide)
lemma c799 : R {(25, true), (38, false), (53, true), (66, true)} :=
  st hres (c89 R hF hres) (c478 R hF hres) 52 (by decide)
lemma c800 : R {(25, true), (38, false), (66, true), (80, false)} :=
  st hres (c799 R hF hres) (c798 R hF hres) 53 (by decide)
lemma c801 : R {(10, true), (38, false), (66, true), (80, false)} :=
  st hres (c800 R hF hres) (c87 R hF hres) 25 (by decide)
lemma c802 : R {(10, true), (37, false), (66, true), (80, false)} :=
  st hres (c781 R hF hres) (c801 R hF hres) 38 (by decide)
lemma c803 : R {(10, true), (37, false), (65, true), (80, false)} :=
  st hres (c802 R hF hres) (c784 R hF hres) 66 (by decide)
lemma c804 : R {(10, true), (37, false), (65, true), (79, false)} :=
  st hres (c486 R hF hres) (c803 R hF hres) 80 (by decide)
lemma c805 : R {(9, true), (37, false), (65, true), (79, false)} :=
  st hres (c804 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c806 : R {(10, true), (51, false), (52, true)} :=
  st hres (c482 R hF hres) (c782 R hF hres) 37 (by decide)
lemma c807 : R {(10, true), (52, true), (65, false), (66, true)} :=
  st hres (c513 R hF hres) (c806 R hF hres) 51 (by decide)
lemma c808 : R {(10, true), (52, true), (65, false), (80, true), (94, false)} :=
  st hres (c807 R hF hres) (c512 R hF hres) 66 (by decide)
lemma c809 : R {(10, true), (65, false), (80, true), (94, false)} :=
  st hres (c808 R hF hres) (c507 R hF hres) 52 (by decide)
lemma c810 : R {(10, true), (65, false), (79, true), (94, false)} :=
  st hres (c809 R hF hres) (c488 R hF hres) 80 (by decide)
lemma c811 : R {(25, true), (54, false), (82, true), (96, false)} :=
  st hres (c523 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c812 : R {(25, true), (54, true), (67, false), (68, true)} :=
  st hres (c497 R hF hres) (c786 R hF hres) 53 (by decide)
lemma c813 : R {(25, true), (54, true), (67, false), (82, true), (96, false)} :=
  st hres (c812 R hF hres) (c494 R hF hres) 68 (by decide)
lemma c814 : R {(25, true), (67, false), (82, true), (96, false)} :=
  st hres (c813 R hF hres) (c811 R hF hres) 54 (by decide)
lemma c815 : R {(25, true), (67, false), (81, true), (96, false)} :=
  st hres (c814 R hF hres) (c371 R hF hres) 82 (by decide)
lemma c816 : R {(25, true), (67, false), (81, true), (95, false)} :=
  st hres (c470 R hF hres) (c815 R hF hres) 96 (by decide)
lemma c817 : R {(25, true), (66, true), (67, false), (95, false)} :=
  st hres (c816 R hF hres) (c518 R hF hres) 81 (by decide)
lemma c818 : R {(25, true), (66, true), (67, false), (94, false)} :=
  st hres (c472 R hF hres) (c817 R hF hres) 95 (by decide)
lemma c819 : R {(25, true), (53, false), (81, true), (94, false)} :=
  st hres (c472 R hF hres) (c795 R hF hres) 95 (by decide)
lemma c820 : R {(25, true), (53, false), (67, true), (94, false)} :=
  st hres (c819 R hF hres) (c789 R hF hres) 81 (by decide)
lemma c821 : R {(25, true), (53, false), (66, true), (94, false)} :=
  st hres (c820 R hF hres) (c818 R hF hres) 67 (by decide)
lemma c822 : R {(25, true), (38, false), (66, true), (94, false)} :=
  st hres (c799 R hF hres) (c821 R hF hres) 53 (by decide)
lemma c823 : R {(10, true), (38, false), (66, true), (94, false)} :=
  st hres (c822 R hF hres) (c87 R hF hres) 25 (by decide)
lemma c824 : R {(10, true), (37, false), (66, true), (94, false)} :=
  st hres (c781 R hF hres) (c823 R hF hres) 38 (by decide)
lemma c825 : R {(10, true), (37, false), (65, true), (94, false)} :=
  st hres (c824 R hF hres) (c784 R hF hres) 66 (by decide)
lemma c826 : R {(10, true), (37, false), (79, true), (94, false)} :=
  st hres (c825 R hF hres) (c810 R hF hres) 65 (by decide)
lemma c827 : R {(10, true), (37, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c826 R hF hres) 94 (by decide)
lemma c828 : R {(9, true), (37, false), (79, true), (93, false)} :=
  st hres (c827 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c829 : R {(9, true), (37, false), (78, false), (79, true)} :=
  st hres (c545 R hF hres) (c828 R hF hres) 93 (by decide)
lemma c830 : R {(9, true), (37, false), (65, true), (78, false)} :=
  st hres (c829 R hF hres) (c805 R hF hres) 79 (by decide)
lemma c831 : R {(9, true), (37, false), (50, true), (78, false)} :=
  st hres (c830 R hF hres) (c777 R hF hres) 65 (by decide)
lemma c832 : R {(9, true), (22, false), (50, true), (78, false)} :=
  st hres (c99 R hF hres) (c831 R hF hres) 37 (by decide)
lemma c833 : R {(8, true), (22, false), (50, true), (78, false)} :=
  st hres (c832 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c834 : R {(7, true), (22, false), (50, true), (78, false)} :=
  st hres (c833 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c835 : R {(23, true), (37, false), (50, true), (65, false), (78, false)} :=
  st hres (c261 R hF hres) (c776 R hF hres) 51 (by decide)
lemma c836 : R {(23, true), (37, false), (65, true), (66, false)} :=
  st hres (c261 R hF hres) (c119 R hF hres) 51 (by decide)
lemma c837 : R {(24, true), (38, false), (66, true), (80, false)} :=
  st hres (c800 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c838 : R {(23, true), (38, false), (66, true), (80, false)} :=
  st hres (c837 R hF hres) (c696 R hF hres) 24 (by decide)
lemma c839 : R {(23, true), (37, false), (66, true), (80, false)} :=
  st hres (c92 R hF hres) (c838 R hF hres) 38 (by decide)
lemma c840 : R {(23, true), (37, false), (65, true), (80, false)} :=
  st hres (c839 R hF hres) (c836 R hF hres) 66 (by decide)
lemma c841 : R {(23, true), (37, false), (65, true), (79, false)} :=
  st hres (c486 R hF hres) (c840 R hF hres) 80 (by decide)
lemma c842 : R {(24, true), (38, false), (66, true), (94, false)} :=
  st hres (c822 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c843 : R {(23, true), (38, false), (66, true), (94, false)} :=
  st hres (c842 R hF hres) (c717 R hF hres) 24 (by decide)
lemma c844 : R {(23, true), (37, false), (66, true), (94, false)} :=
  st hres (c92 R hF hres) (c843 R hF hres) 38 (by decide)
lemma c845 : R {(23, true), (37, false), (65, true), (94, false)} :=
  st hres (c844 R hF hres) (c836 R hF hres) 66 (by decide)
lemma c846 : R {(23, true), (37, false), (79, true), (94, false)} :=
  st hres (c845 R hF hres) (c716 R hF hres) 65 (by decide)
lemma c847 : R {(23, true), (37, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c846 R hF hres) 94 (by decide)
lemma c848 : R {(23, true), (37, false), (78, false), (79, true)} :=
  st hres (c545 R hF hres) (c847 R hF hres) 93 (by decide)
lemma c849 : R {(23, true), (37, false), (65, true), (78, false)} :=
  st hres (c848 R hF hres) (c841 R hF hres) 79 (by decide)
lemma c850 : R {(23, true), (37, false), (50, true), (78, false)} :=
  st hres (c849 R hF hres) (c835 R hF hres) 65 (by decide)
lemma c851 : R {(23, true), (36, false), (50, true), (78, false)} :=
  st hres (c97 R hF hres) (c850 R hF hres) 37 (by decide)
lemma c852 : R {(22, true), (36, false), (50, true), (78, false)} :=
  st hres (c851 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c853 : R {(7, true), (36, false), (50, true), (78, false)} :=
  st hres (c852 R hF hres) (c834 R hF hres) 22 (by decide)
lemma c854 : R {(7, true), (35, false), (50, true), (78, false)} :=
  st hres (c732 R hF hres) (c853 R hF hres) 36 (by decide)
lemma c855 : R {(7, true), (35, false), (49, true), (78, false)} :=
  st hres (c854 R hF hres) (c82 R hF hres) 50 (by decide)
lemma c856 : R {(49, true), (64, true), (77, false), (78, true)} :=
  st hres (c560 R hF hres) (c105 R hF hres) 63 (by decide)
lemma c857 : R {(7, true), (35, false), (49, true), (77, false), (78, true)} :=
  st hres (c856 R hF hres) (c690 R hF hres) 64 (by decide)
lemma c858 : R {(7, true), (35, false), (49, true), (77, false)} :=
  st hres (c857 R hF hres) (c855 R hF hres) 78 (by decide)
lemma c859 : R {(7, true), (35, false), (49, true), (76, false)} :=
  st hres (c762 R hF hres) (c858 R hF hres) 77 (by decide)
lemma c860 : R {(7, true), (35, false), (49, true), (62, false), (76, true)} :=
  st hres (c181 R hF hres) (c691 R hF hres) 63 (by decide)
lemma c861 : R {(7, true), (35, false), (49, true), (62, false)} :=
  st hres (c860 R hF hres) (c859 R hF hres) 76 (by decide)
lemma c862 : R {(7, true), (35, false), (48, true), (62, false)} :=
  st hres (c861 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c863 : R {(7, true), (34, false), (48, true), (62, false)} :=
  st hres (c270 R hF hres) (c862 R hF hres) 35 (by decide)
lemma c864 : R {(8, true), (21, false), (50, true), (78, false)} :=
  st hres (c76 R hF hres) (c833 R hF hres) 22 (by decide)
lemma c865 : R {(8, true), (21, false), (49, true), (78, false)} :=
  st hres (c864 R hF hres) (c115 R hF hres) 50 (by decide)
lemma c866 : R {(7, true), (21, false), (49, true), (78, false)} :=
  st hres (c865 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c867 : R {(7, true), (21, false), (49, true), (77, false), (78, true)} :=
  st hres (c856 R hF hres) (c104 R hF hres) 64 (by decide)
lemma c868 : R {(7, true), (21, false), (49, true), (77, false)} :=
  st hres (c867 R hF hres) (c866 R hF hres) 78 (by decide)
lemma c869 : R {(7, true), (21, false), (49, true), (76, false)} :=
  st hres (c591 R hF hres) (c868 R hF hres) 77 (by decide)
lemma c870 : R {(7, true), (21, false), (49, true), (62, false)} :=
  st hres (c182 R hF hres) (c869 R hF hres) 76 (by decide)
lemma c871 : R {(7, true), (21, false), (34, true), (62, false)} :=
  st hres (c870 R hF hres) (c180 R hF hres) 49 (by decide)
lemma c872 : R {(7, true), (20, false), (34, true), (62, false)} :=
  st hres (c135 R hF hres) (c871 R hF hres) 21 (by decide)
lemma c873 : R {(7, true), (20, false), (48, true), (62, false)} :=
  st hres (c872 R hF hres) (c863 R hF hres) 34 (by decide)
lemma c874 : R {(6, true), (20, false), (48, true), (62, false)} :=
  st hres (c873 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c875 : R {(6, true), (19, false), (48, true), (62, false)} :=
  st hres (c142 R hF hres) (c874 R hF hres) 20 (by decide)
lemma c876 : R {(6, true), (19, false), (47, true), (62, false)} :=
  st hres (c875 R hF hres) (c675 R hF hres) 48 (by decide)
lemma c877 : R {(6, true), (19, false), (61, true), (62, false)} :=
  st hres (c876 R hF hres) (c133 R hF hres) 47 (by decide)
lemma c878 : R {(5, true), (19, false), (61, true), (62, false)} :=
  st hres (c877 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c879 : R {(37, true), (38, false), (66, true), (80, false)} :=
  st hres (c838 R hF hres) (c62 R hF hres) 23 (by decide)
lemma c880 : R {(38, true), (52, false), (66, true), (80, false)} :=
  st hres (c479 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c881 : R {(37, true), (52, false), (66, true), (80, false)} :=
  st hres (c880 R hF hres) (c879 R hF hres) 38 (by decide)
lemma c882 : R {(37, true), (51, false), (66, true), (80, false)} :=
  st hres (c482 R hF hres) (c881 R hF hres) 52 (by decide)
lemma c883 : R {(37, true), (51, false), (65, true), (80, false)} :=
  st hres (c882 R hF hres) (c119 R hF hres) 66 (by decide)
lemma c884 : R {(37, true), (51, false), (65, true), (79, false)} :=
  st hres (c486 R hF hres) (c883 R hF hres) 80 (by decide)
lemma c885 : R {(25, true), (53, false), (80, true), (95, false)} :=
  st hres (c795 R hF hres) (c491 R hF hres) 81 (by decide)
lemma c886 : R {(25, true), (38, false), (53, true), (67, true), (80, true)} :=
  st hres (c89 R hF hres) (c503 R hF hres) 52 (by decide)
lemma c887 : R {(25, true), (38, false), (53, true), (80, true), (95, false)} :=
  st hres (c886 R hF hres) (c501 R hF hres) 67 (by decide)
lemma c888 : R {(25, true), (38, false), (80, true), (95, false)} :=
  st hres (c887 R hF hres) (c885 R hF hres) 53 (by decide)
lemma c889 : R {(24, true), (38, false), (80, true), (95, false)} :=
  st hres (c888 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c890 : R {(24, true), (38, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c889 R hF hres) 95 (by decide)
lemma c891 : R {(23, true), (38, false), (80, true), (94, false)} :=
  st hres (c890 R hF hres) (c709 R hF hres) 24 (by decide)
lemma c892 : R {(37, true), (38, false), (80, true), (94, false)} :=
  st hres (c891 R hF hres) (c62 R hF hres) 23 (by decide)
lemma c893 : R {(38, true), (52, false), (80, true), (95, false)} :=
  st hres (c505 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c894 : R {(38, true), (52, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c893 R hF hres) 95 (by decide)
lemma c895 : R {(37, true), (52, false), (80, true), (94, false)} :=
  st hres (c894 R hF hres) (c892 R hF hres) 38 (by decide)
lemma c896 : R {(37, true), (52, true), (65, false), (66, true)} :=
  st hres (c513 R hF hres) (c482 R hF hres) 51 (by decide)
lemma c897 : R {(37, true), (52, true), (65, false), (80, true), (94, false)} :=
  st hres (c896 R hF hres) (c512 R hF hres) 66 (by decide)
lemma c898 : R {(37, true), (65, false), (80, true), (94, false)} :=
  st hres (c897 R hF hres) (c895 R hF hres) 52 (by decide)
lemma c899 : R {(37, true), (65, false), (79, true), (94, false)} :=
  st hres (c898 R hF hres) (c488 R hF hres) 80 (by decide)
lemma c900 : R {(37, true), (38, false), (66, true), (94, false)} :=
  st hres (c843 R hF hres) (c62 R hF hres) 23 (by decide)
lemma c901 : R {(38, true), (52, false), (66, true), (94, false)} :=
  st hres (c535 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c902 : R {(37, true), (52, false), (66, true), (94, false)} :=
  st hres (c901 R hF hres) (c900 R hF hres) 38 (by decide)
lemma c903 : R {(37, true), (51, false), (66, true), (94, false)} :=
  st hres (c482 R hF hres) (c902 R hF hres) 52 (by decide)
lemma c904 : R {(37, true), (51, false), (65, true), (94, false)} :=
  st hres (c903 R hF hres) (c119 R hF hres) 66 (by decide)
lemma c905 : R {(37, true), (51, false), (79, true), (94, false)} :=
  st hres (c904 R hF hres) (c899 R hF hres) 65 (by decide)
lemma c906 : R {(37, true), (51, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c905 R hF hres) 94 (by decide)
lemma c907 : R {(37, true), (51, false), (78, false), (79, true)} :=
  st hres (c545 R hF hres) (c906 R hF hres) 93 (by decide)
lemma c908 : R {(37, true), (51, false), (65, true), (78, false)} :=
  st hres (c907 R hF hres) (c884 R hF hres) 79 (by decide)
lemma c909 : R {(37, true), (51, false), (64, true), (78, false)} :=
  st hres (c908 R hF hres) (c118 R hF hres) 65 (by decide)
lemma c910 : R {(37, true), (50, false), (64, true), (78, false)} :=
  st hres (c549 R hF hres) (c909 R hF hres) 51 (by decide)
lemma c911 : R {(36, true), (50, false), (64, true), (78, false)} :=
  st hres (c910 R hF hres) (c61 R hF hres) 37 (by decide)
lemma c912 : R {(7, true), (50, false), (64, true), (78, false)} :=
  st hres (c911 R hF hres) (c730 R hF hres) 36 (by decide)
lemma c913 : R {(7, true), (49, false), (50, true), (78, false)} :=
  st hres (c80 R hF hres) (c854 R hF hres) 35 (by decide)
lemma c914 : R {(7, true), (49, false), (64, true), (78, false)} :=
  st hres (c913 R hF hres) (c912 R hF hres) 50 (by decide)
lemma c915 : R {(7, true), (49, false), (63, true), (78, false)} :=
  st hres (c914 R hF hres) (c114 R hF hres) 64 (by decide)
lemma c916 : R {(7, true), (49, false), (63, true), (77, false)} :=
  st hres (c560 R hF hres) (c915 R hF hres) 78 (by decide)
lemma c917 : R {(7, true), (49, false), (77, true), (78, false)} :=
  st hres (c914 R hF hres) (c563 R hF hres) 64 (by decide)
lemma c918 : R {(37, true), (51, false), (78, true), (93, false)} :=
  st hres (c906 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c919 : R {(37, true), (51, false), (78, true), (92, false)} :=
  st hres (c543 R hF hres) (c918 R hF hres) 93 (by decide)
lemma c920 : R {(37, false), (51, true), (66, false), (80, true), (94, false)} :=
  st hres (c512 R hF hres) (c86 R hF hres) 52 (by decide)
lemma c921 : R {(38, true), (39, false), (53, false), (66, false)} :=
  st hres (c509 R hF hres) (c41 R hF hres) 52 (by decide)
lemma c922 : R {(38, true), (39, false), (66, false), (80, true), (95, false)} :=
  st hres (c510 R hF hres) (c921 R hF hres) 53 (by decide)
lemma c923 : R {(39, true), (67, false), (80, true), (95, false)} :=
  st hres (c529 R hF hres) (c491 R hF hres) 81 (by decide)
lemma c924 : R {(39, true), (66, false), (80, true), (95, false)} :=
  st hres (c502 R hF hres) (c923 R hF hres) 67 (by decide)
lemma c925 : R {(38, true), (66, false), (80, true), (95, false)} :=
  st hres (c924 R hF hres) (c922 R hF hres) 39 (by decide)
lemma c926 : R {(38, true), (66, false), (80, true), (94, false)} :=
  st hres (c472 R hF hres) (c925 R hF hres) 95 (by decide)
lemma c927 : R {(37, true), (66, false), (80, true), (94, false)} :=
  st hres (c926 R hF hres) (c892 R hF hres) 38 (by decide)
lemma c928 : R {(51, true), (66, false), (80, true), (94, false)} :=
  st hres (c927 R hF hres) (c920 R hF hres) 37 (by decide)
lemma c929 : R {(51, true), (65, false), (80, true), (94, false)} :=
  st hres (c513 R hF hres) (c928 R hF hres) 66 (by decide)
lemma c930 : R {(51, true), (65, false), (79, true), (94, false)} :=
  st hres (c929 R hF hres) (c488 R hF hres) 80 (by decide)
lemma c931 : R {(51, true), (65, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c930 R hF hres) 94 (by decide)
lemma c932 : R {(51, true), (65, false), (78, true), (93, false)} :=
  st hres (c931 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c933 : R {(50, false), (51, true), (65, true), (78, true)} :=
  st hres (c549 R hF hres) (c572 R hF hres) 64 (by decide)
lemma c934 : R {(50, false), (51, true), (78, true), (93, false)} :=
  st hres (c933 R hF hres) (c932 R hF hres) 65 (by decide)
lemma c935 : R {(50, false), (51, true), (78, true), (92, false)} :=
  st hres (c543 R hF hres) (c934 R hF hres) 93 (by decide)
lemma c936 : R {(37, true), (50, false), (78, true), (92, false)} :=
  st hres (c935 R hF hres) (c919 R hF hres) 51 (by decide)
lemma c937 : R {(36, true), (50, false), (78, true), (92, false)} :=
  st hres (c936 R hF hres) (c61 R hF hres) 37 (by decide)
lemma c938 : R {(22, true), (50, false), (78, true), (92, false)} :=
  st hres (c937 R hF hres) (c749 R hF hres) 36 (by decide)
lemma c939 : R {(7, true), (50, false), (78, true), (92, false)} :=
  st hres (c938 R hF hres) (c738 R hF hres) 22 (by decide)
lemma c940 : R {(9, true), (64, true), (65, false), (92, false)} :=
  st hres (c543 R hF hres) (c576 R hF hres) 93 (by decide)
lemma c941 : R {(10, true), (37, false), (65, true), (93, false)} :=
  st hres (c827 R hF hres) (c804 R hF hres) 79 (by decide)
lemma c942 : R {(9, true), (37, false), (65, true), (93, false)} :=
  st hres (c941 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c943 : R {(9, true), (37, false), (65, true), (92, false)} :=
  st hres (c543 R hF hres) (c942 R hF hres) 93 (by decide)
lemma c944 : R {(9, true), (37, false), (64, true), (92, false)} :=
  st hres (c943 R hF hres) (c940 R hF hres) 65 (by decide)
lemma c945 : R {(9, true), (37, false), (50, true), (92, false)} :=
  st hres (c944 R hF hres) (c96 R hF hres) 64 (by decide)
lemma c946 : R {(9, true), (22, false), (50, true), (92, false)} :=
  st hres (c99 R hF hres) (c945 R hF hres) 37 (by decide)
lemma c947 : R {(8, true), (22, false), (50, true), (92, false)} :=
  st hres (c946 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c948 : R {(7, true), (22, false), (50, true), (92, false)} :=
  st hres (c947 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c949 : R {(23, true), (37, false), (50, true), (64, false)} :=
  st hres (c261 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c950 : R {(23, true), (37, false), (65, true), (93, false)} :=
  st hres (c847 R hF hres) (c841 R hF hres) 79 (by decide)
lemma c951 : R {(23, true), (37, false), (64, true), (93, false)} :=
  st hres (c950 R hF hres) (c743 R hF hres) 65 (by decide)
lemma c952 : R {(23, true), (37, false), (50, true), (93, false)} :=
  st hres (c951 R hF hres) (c949 R hF hres) 64 (by decide)
lemma c953 : R {(23, true), (36, false), (50, true), (93, false)} :=
  st hres (c97 R hF hres) (c952 R hF hres) 37 (by decide)
lemma c954 : R {(22, true), (36, false), (50, true), (93, false)} :=
  st hres (c953 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c955 : R {(22, true), (36, false), (50, true), (92, false)} :=
  st hres (c543 R hF hres) (c954 R hF hres) 93 (by decide)
lemma c956 : R {(7, true), (36, false), (50, true), (92, false)} :=
  st hres (c955 R hF hres) (c948 R hF hres) 22 (by decide)
lemma c957 : R {(7, true), (35, false), (50, true), (92, false)} :=
  st hres (c758 R hF hres) (c956 R hF hres) 36 (by decide)
lemma c958 : R {(7, true), (49, false), (50, true), (92, false)} :=
  st hres (c80 R hF hres) (c957 R hF hres) 35 (by decide)
lemma c959 : R {(7, true), (49, false), (78, true), (92, false)} :=
  st hres (c958 R hF hres) (c939 R hF hres) 50 (by decide)
lemma c960 : R {(7, true), (49, false), (77, true), (92, false)} :=
  st hres (c959 R hF hres) (c917 R hF hres) 78 (by decide)
lemma c961 : R {(7, true), (49, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c960 R hF hres) 92 (by decide)
lemma c962 : R {(7, true), (49, false), (76, false), (77, true)} :=
  st hres (c590 R hF hres) (c961 R hF hres) 91 (by decide)
lemma c963 : R {(7, true), (49, false), (63, true), (76, false)} :=
  st hres (c962 R hF hres) (c916 R hF hres) 77 (by decide)
lemma c964 : R {(7, true), (49, false), (62, true), (76, false)} :=
  st hres (c963 R hF hres) (c110 R hF hres) 63 (by decide)
lemma c965 : R {(7, true), (48, false), (62, true), (76, false)} :=
  st hres (c138 R hF hres) (c964 R hF hres) 49 (by decide)
lemma c966 : R {(7, true), (20, false), (62, true), (76, false)} :=
  st hres (c766 R hF hres) (c965 R hF hres) 48 (by decide)
lemma c967 : R {(6, true), (20, false), (62, true), (76, false)} :=
  st hres (c966 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c968 : R {(6, true), (19, false), (62, true), (76, false)} :=
  st hres (c142 R hF hres) (c967 R hF hres) 20 (by decide)
lemma c969 : R {(5, true), (19, false), (62, true), (76, false)} :=
  st hres (c968 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c970 : R {(5, true), (19, false), (61, true), (76, false)} :=
  st hres (c969 R hF hres) (c878 R hF hres) 62 (by decide)
lemma c971 : R {(61, true), (75, false), (76, true)} := hF _ (by decide)
lemma c972 : R {(5, true), (19, false), (61, true), (75, false)} :=
  st hres (c971 R hF hres) (c970 R hF hres) 76 (by decide)
lemma c973 : R {(5, true), (19, false), (75, true), (76, false)} :=
  st hres (c970 R hF hres) (c178 R hF hres) 61 (by decide)
lemma c974 : R {(76, true), (77, false), (90, false)} := hF _ (by decide)
lemma c975 : R {(21, true), (22, false), (78, true), (92, false)} :=
  st hres (c582 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c976 : R {(21, true), (36, false), (78, true), (92, false)} :=
  st hres (c749 R hF hres) (c975 R hF hres) 22 (by decide)
lemma c977 : R {(35, true), (36, false), (78, true), (92, false)} :=
  st hres (c976 R hF hres) (c60 R hF hres) 21 (by decide)
lemma c978 : R {(52, true), (65, false), (66, false), (79, true), (94, false)} :=
  st hres (c512 R hF hres) (c488 R hF hres) 80 (by decide)
lemma c979 : R {(51, true), (52, true), (65, false), (79, true), (94, false)} :=
  st hres (c513 R hF hres) (c978 R hF hres) 66 (by decide)
lemma c980 : R {(37, false), (51, true), (65, false), (79, true), (94, false)} :=
  st hres (c979 R hF hres) (c86 R hF hres) 52 (by decide)
lemma c981 : R {(37, false), (51, true), (65, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c980 R hF hres) 94 (by decide)
lemma c982 : R {(37, false), (51, true), (65, false), (78, true), (93, false)} :=
  st hres (c981 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c983 : R {(37, false), (51, true), (64, false), (78, true), (93, false)} :=
  st hres (c572 R hF hres) (c982 R hF hres) 65 (by decide)
lemma c984 : R {(37, false), (51, true), (64, false), (78, true), (92, false)} :=
  st hres (c543 R hF hres) (c983 R hF hres) 93 (by decide)
lemma c985 : R {(36, true), (37, false), (64, false), (78, true), (92, false)} :=
  st hres (c984 R hF hres) (c682 R hF hres) 51 (by decide)
lemma c986 : R {(37, true), (65, false), (79, true), (93, false)} :=
  st hres (c541 R hF hres) (c899 R hF hres) 94 (by decide)
lemma c987 : R {(37, true), (65, false), (78, true), (93, false)} :=
  st hres (c986 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c988 : R {(37, true), (64, false), (78, true), (93, false)} :=
  st hres (c572 R hF hres) (c987 R hF hres) 65 (by decide)
lemma c989 : R {(37, true), (64, false), (78, true), (92, false)} :=
  st hres (c543 R hF hres) (c988 R hF hres) 93 (by decide)
lemma c990 : R {(36, true), (64, false), (78, true), (92, false)} :=
  st hres (c989 R hF hres) (c985 R hF hres) 37 (by decide)
lemma c991 : R {(35, true), (64, false), (78, true), (92, false)} :=
  st hres (c990 R hF hres) (c977 R hF hres) 36 (by decide)
lemma c992 : R {(8, true), (22, false), (64, true), (92, false)} :=
  st hres (c580 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c993 : R {(21, true), (22, false), (64, true), (92, false)} :=
  st hres (c992 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c994 : R {(22, true), (36, false), (64, true), (92, false)} :=
  st hres (c747 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c995 : R {(21, true), (36, false), (64, true), (92, false)} :=
  st hres (c994 R hF hres) (c993 R hF hres) 22 (by decide)
lemma c996 : R {(35, true), (36, false), (64, true), (92, false)} :=
  st hres (c995 R hF hres) (c60 R hF hres) 21 (by decide)
lemma c997 : R {(37, true), (64, true), (65, false), (93, false)} :=
  st hres (c986 R hF hres) (c575 R hF hres) 79 (by decide)
lemma c998 : R {(37, true), (51, false), (65, true), (93, false)} :=
  st hres (c906 R hF hres) (c884 R hF hres) 79 (by decide)
lemma c999 : R {(37, true), (51, false), (64, true), (93, false)} :=
  st hres (c998 R hF hres) (c997 R hF hres) 65 (by decide)
lemma c1000 : R {(37, true), (51, false), (64, true), (92, false)} :=
  st hres (c543 R hF hres) (c999 R hF hres) 93 (by decide)
lemma c1001 : R {(37, true), (50, false), (64, true), (92, false)} :=
  st hres (c549 R hF hres) (c1000 R hF hres) 51 (by decide)
lemma c1002 : R {(36, true), (50, false), (64, true), (92, false)} :=
  st hres (c1001 R hF hres) (c61 R hF hres) 37 (by decide)
lemma c1003 : R {(35, true), (50, false), (64, true), (92, false)} :=
  st hres (c1002 R hF hres) (c996 R hF hres) 36 (by decide)
lemma c1004 : R {(35, true), (50, true), (63, false), (64, true)} :=
  st hres (c105 R hF hres) (c80 R hF hres) 49 (by decide)
lemma c1005 : R {(35, true), (63, false), (64, true), (92, false)} :=
  st hres (c1004 R hF hres) (c1003 R hF hres) 50 (by decide)
lemma c1006 : R {(35, true), (63, false), (78, true), (92, false)} :=
  st hres (c1005 R hF hres) (c991 R hF hres) 64 (by decide)
lemma c1007 : R {(7, true), (63, false), (78, true), (92, false)} :=
  st hres (c1006 R hF hres) (c759 R hF hres) 35 (by decide)
lemma c1008 : R {(7, true), (63, false), (77, true), (92, false)} :=
  st hres (c1007 R hF hres) (c562 R hF hres) 78 (by decide)
lemma c1009 : R {(7, true), (63, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1008 R hF hres) 92 (by decide)
lemma c1010 : R {(7, true), (63, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c1009 R hF hres) 91 (by decide)
lemma c1011 : R {(7, true), (63, false), (76, true), (90, false)} :=
  st hres (c1010 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1012 : R {(7, true), (62, false), (76, true), (90, false)} :=
  st hres (c181 R hF hres) (c1011 R hF hres) 63 (by decide)
lemma c1013 : R {(7, true), (49, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c961 R hF hres) 91 (by decide)
lemma c1014 : R {(7, true), (49, false), (76, true), (90, false)} :=
  st hres (c1013 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1015 : R {(7, true), (49, false), (62, true), (90, false)} :=
  st hres (c1014 R hF hres) (c964 R hF hres) 76 (by decide)
lemma c1016 : R {(7, true), (48, false), (62, true), (90, false)} :=
  st hres (c138 R hF hres) (c1015 R hF hres) 49 (by decide)
lemma c1017 : R {(7, true), (35, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c761 R hF hres) 91 (by decide)
lemma c1018 : R {(7, true), (35, false), (76, true), (90, false)} :=
  st hres (c1017 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1019 : R {(7, true), (35, false), (48, true), (90, false)} :=
  st hres (c1018 R hF hres) (c764 R hF hres) 76 (by decide)
lemma c1020 : R {(7, true), (34, false), (48, true), (90, false)} :=
  st hres (c270 R hF hres) (c1019 R hF hres) 35 (by decide)
lemma c1021 : R {(7, true), (21, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c587 R hF hres) 91 (by decide)
lemma c1022 : R {(7, true), (21, false), (76, true), (90, false)} :=
  st hres (c1021 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1023 : R {(7, true), (21, false), (34, true), (90, false)} :=
  st hres (c1022 R hF hres) (c593 R hF hres) 76 (by decide)
lemma c1024 : R {(7, true), (20, false), (34, true), (90, false)} :=
  st hres (c135 R hF hres) (c1023 R hF hres) 21 (by decide)
lemma c1025 : R {(7, true), (20, false), (48, true), (90, false)} :=
  st hres (c1024 R hF hres) (c1020 R hF hres) 34 (by decide)
lemma c1026 : R {(7, true), (20, false), (62, true), (90, false)} :=
  st hres (c1025 R hF hres) (c1016 R hF hres) 48 (by decide)
lemma c1027 : R {(7, true), (20, false), (76, true), (90, false)} :=
  st hres (c1026 R hF hres) (c1012 R hF hres) 62 (by decide)
lemma c1028 : R {(6, true), (20, false), (76, true), (90, false)} :=
  st hres (c1027 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c1029 : R {(6, true), (19, false), (76, true), (90, false)} :=
  st hres (c142 R hF hres) (c1028 R hF hres) 20 (by decide)
lemma c1030 : R {(5, true), (19, false), (76, true), (90, false)} :=
  st hres (c1029 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1031 : R {(5, true), (19, false), (75, true), (90, false)} :=
  st hres (c1030 R hF hres) (c973 R hF hres) 76 (by decide)
lemma c1032 : R {(75, true), (89, false), (90, true)} := hF _ (by decide)
lemma c1033 : R {(5, true), (19, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1031 R hF hres) 90 (by decide)
lemma c1034 : R {(88, false), (89, true)} := hF _ (by decide)
lemma c1035 : R {(74, false), (75, true), (88, true)} := hF _ (by decide)
lemma c1036 : R {(74, false), (75, true), (89, true)} :=
  st hres (c1035 R hF hres) (c1034 R hF hres) 88 (by decide)
lemma c1037 : R {(5, true), (19, false), (74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c1033 R hF hres) 89 (by decide)
lemma c1038 : R {(5, true), (19, false), (61, true), (74, false)} :=
  st hres (c1037 R hF hres) (c972 R hF hres) 75 (by decide)
lemma c1039 : R {(5, true), (19, false), (60, false), (61, true)} :=
  st hres (c196 R hF hres) (c1038 R hF hres) 74 (by decide)
lemma c1040 : R {(5, true), (19, false), (47, true), (60, false)} :=
  st hres (c1039 R hF hres) (c775 R hF hres) 61 (by decide)
lemma c1041 : R {(5, true), (19, false), (46, false), (47, true)} :=
  st hres (c149 R hF hres) (c1040 R hF hres) 60 (by decide)
lemma c1042 : R {(5, true), (19, false), (33, true), (46, false)} :=
  st hres (c1041 R hF hres) (c608 R hF hres) 47 (by decide)
lemma c1043 : R {(5, true), (19, false), (32, true), (46, false)} :=
  st hres (c1042 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c1044 : R {(5, true), (18, false), (32, true), (46, false)} :=
  st hres (c153 R hF hres) (c1043 R hF hres) 19 (by decide)
lemma c1045 : R {(4, true), (18, false), (32, true), (46, false)} :=
  st hres (c1044 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1046 : R {(4, true), (17, false), (32, true), (46, false)} :=
  st hres (c158 R hF hres) (c1045 R hF hres) 18 (by decide)
lemma c1047 : R {(4, true), (17, false), (31, true), (46, false)} :=
  st hres (c1046 R hF hres) (c56 R hF hres) 32 (by decide)
lemma c1048 : R {(3, true), (17, false), (31, true), (46, false)} :=
  st hres (c1047 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1049 : R {(3, true), (17, false), (31, true), (45, false)} :=
  st hres (c162 R hF hres) (c1048 R hF hres) 46 (by decide)
lemma c1050 : R {(16, false), (17, false), (31, true), (45, false)} :=
  st hres (c1049 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1051 : R {(16, false), (30, true), (31, true), (45, false)} :=
  st hres (c168 R hF hres) (c1050 R hF hres) 17 (by decide)
lemma c1052 : R {(16, false), (30, true), (45, false), (58, false)} :=
  st hres (c1051 R hF hres) (c55 R hF hres) 31 (by decide)
lemma c1053 : R {(4, true), (17, false), (45, true), (46, false)} :=
  st hres (c1046 R hF hres) (c241 R hF hres) 32 (by decide)
lemma c1054 : R {(3, true), (17, false), (45, true), (46, false)} :=
  st hres (c1053 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1055 : R {(5, true), (19, false), (46, true), (60, false)} :=
  st hres (c1040 R hF hres) (c244 R hF hres) 47 (by decide)
lemma c1056 : R {(19, true), (20, false), (48, true), (76, false)} :=
  st hres (c767 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c1057 : R {(21, true), (35, false), (48, true), (63, false), (76, false)} :=
  st hres (c269 R hF hres) (c111 R hF hres) 49 (by decide)
lemma c1058 : R {(21, true), (35, false), (63, true), (64, false)} :=
  st hres (c267 R hF hres) (c693 R hF hres) 50 (by decide)
lemma c1059 : R {(21, true), (22, false), (64, true), (78, false)} :=
  st hres (c556 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c1060 : R {(21, true), (36, false), (64, true), (78, false)} :=
  st hres (c729 R hF hres) (c1059 R hF hres) 22 (by decide)
lemma c1061 : R {(21, true), (35, false), (64, true), (78, false)} :=
  st hres (c266 R hF hres) (c1060 R hF hres) 36 (by decide)
lemma c1062 : R {(21, true), (35, false), (63, true), (78, false)} :=
  st hres (c1061 R hF hres) (c1058 R hF hres) 64 (by decide)
lemma c1063 : R {(21, true), (35, false), (63, true), (77, false)} :=
  st hres (c560 R hF hres) (c1062 R hF hres) 78 (by decide)
lemma c1064 : R {(21, true), (35, false), (64, false), (77, true), (78, false)} :=
  st hres (c268 R hF hres) (c563 R hF hres) 49 (by decide)
lemma c1065 : R {(21, true), (35, false), (77, true), (78, false)} :=
  st hres (c1061 R hF hres) (c1064 R hF hres) 64 (by decide)
lemma c1066 : R {(21, true), (35, false), (78, true), (92, false)} :=
  st hres (c266 R hF hres) (c976 R hF hres) 36 (by decide)
lemma c1067 : R {(21, true), (35, false), (77, true), (92, false)} :=
  st hres (c1066 R hF hres) (c1065 R hF hres) 78 (by decide)
lemma c1068 : R {(21, true), (35, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1067 R hF hres) 92 (by decide)
lemma c1069 : R {(21, true), (35, false), (76, false), (77, true)} :=
  st hres (c590 R hF hres) (c1068 R hF hres) 91 (by decide)
lemma c1070 : R {(21, true), (35, false), (63, true), (76, false)} :=
  st hres (c1069 R hF hres) (c1063 R hF hres) 77 (by decide)
lemma c1071 : R {(21, true), (35, false), (48, true), (76, false)} :=
  st hres (c1070 R hF hres) (c1057 R hF hres) 63 (by decide)
lemma c1072 : R {(21, true), (34, false), (48, true), (76, false)} :=
  st hres (c270 R hF hres) (c1071 R hF hres) 35 (by decide)
lemma c1073 : R {(20, true), (34, false), (48, true), (76, false)} :=
  st hres (c1072 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c1074 : R {(19, true), (34, false), (48, true), (76, false)} :=
  st hres (c1073 R hF hres) (c1056 R hF hres) 20 (by decide)
lemma c1075 : R {(19, true), (33, false), (48, true), (76, false)} :=
  st hres (c275 R hF hres) (c1074 R hF hres) 34 (by decide)
lemma c1076 : R {(19, true), (33, false), (47, true), (76, false)} :=
  st hres (c1075 R hF hres) (c245 R hF hres) 48 (by decide)
lemma c1077 : R {(19, true), (33, false), (47, true), (61, false)} :=
  st hres (c410 R hF hres) (c1076 R hF hres) 76 (by decide)
lemma c1078 : R {(33, false), (48, false), (61, true), (62, false)} :=
  st hres (c245 R hF hres) (c133 R hF hres) 47 (by decide)
lemma c1079 : R {(19, true), (20, false), (48, true), (62, false)} :=
  st hres (c874 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c1080 : R {(21, true), (22, false), (50, true), (78, false)} :=
  st hres (c833 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c1081 : R {(21, true), (36, false), (50, true), (78, false)} :=
  st hres (c852 R hF hres) (c1080 R hF hres) 22 (by decide)
lemma c1082 : R {(21, true), (35, false), (50, true), (78, false)} :=
  st hres (c266 R hF hres) (c1081 R hF hres) 36 (by decide)
lemma c1083 : R {(21, true), (35, false), (49, true), (78, false)} :=
  st hres (c1082 R hF hres) (c82 R hF hres) 50 (by decide)
lemma c1084 : R {(21, true), (35, false), (49, true), (77, false), (78, true)} :=
  st hres (c856 R hF hres) (c268 R hF hres) 64 (by decide)
lemma c1085 : R {(21, true), (35, false), (49, true), (77, false)} :=
  st hres (c1084 R hF hres) (c1083 R hF hres) 78 (by decide)
lemma c1086 : R {(21, true), (35, false), (49, true), (76, false)} :=
  st hres (c1069 R hF hres) (c1085 R hF hres) 77 (by decide)
lemma c1087 : R {(21, true), (35, false), (49, true), (62, false), (76, true)} :=
  st hres (c181 R hF hres) (c269 R hF hres) 63 (by decide)
lemma c1088 : R {(21, true), (35, false), (49, true), (62, false)} :=
  st hres (c1087 R hF hres) (c1086 R hF hres) 76 (by decide)
lemma c1089 : R {(21, true), (35, false), (48, true), (62, false)} :=
  st hres (c1088 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c1090 : R {(21, true), (34, false), (48, true), (62, false)} :=
  st hres (c270 R hF hres) (c1089 R hF hres) 35 (by decide)
lemma c1091 : R {(20, true), (34, false), (48, true), (62, false)} :=
  st hres (c1090 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c1092 : R {(19, true), (34, false), (48, true), (62, false)} :=
  st hres (c1091 R hF hres) (c1079 R hF hres) 20 (by decide)
lemma c1093 : R {(19, true), (33, false), (48, true), (62, false)} :=
  st hres (c275 R hF hres) (c1092 R hF hres) 34 (by decide)
lemma c1094 : R {(19, true), (33, false), (61, true), (62, false)} :=
  st hres (c1093 R hF hres) (c1078 R hF hres) 48 (by decide)
lemma c1095 : R {(19, true), (20, false), (62, true), (76, false)} :=
  st hres (c967 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c1096 : R {(21, true), (50, false), (64, true), (78, false)} :=
  st hres (c911 R hF hres) (c1060 R hF hres) 36 (by decide)
lemma c1097 : R {(21, true), (36, true), (49, false), (50, true)} :=
  st hres (c80 R hF hres) (c266 R hF hres) 35 (by decide)
lemma c1098 : R {(21, true), (49, false), (50, true), (78, false)} :=
  st hres (c1097 R hF hres) (c1081 R hF hres) 36 (by decide)
lemma c1099 : R {(21, true), (49, false), (64, true), (78, false)} :=
  st hres (c1098 R hF hres) (c1096 R hF hres) 50 (by decide)
lemma c1100 : R {(21, true), (49, false), (63, true), (78, false)} :=
  st hres (c1099 R hF hres) (c114 R hF hres) 64 (by decide)
lemma c1101 : R {(21, true), (49, false), (63, true), (77, false)} :=
  st hres (c560 R hF hres) (c1100 R hF hres) 78 (by decide)
lemma c1102 : R {(21, true), (49, false), (77, true), (78, false)} :=
  st hres (c1099 R hF hres) (c563 R hF hres) 64 (by decide)
lemma c1103 : R {(21, true), (50, false), (78, true), (92, false)} :=
  st hres (c938 R hF hres) (c975 R hF hres) 22 (by decide)
lemma c1104 : R {(21, true), (22, false), (50, true), (92, false)} :=
  st hres (c947 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c1105 : R {(21, true), (36, false), (50, true), (92, false)} :=
  st hres (c955 R hF hres) (c1104 R hF hres) 22 (by decide)
lemma c1106 : R {(21, true), (49, false), (50, true), (92, false)} :=
  st hres (c1097 R hF hres) (c1105 R hF hres) 36 (by decide)
lemma c1107 : R {(21, true), (49, false), (78, true), (92, false)} :=
  st hres (c1106 R hF hres) (c1103 R hF hres) 50 (by decide)
lemma c1108 : R {(21, true), (49, false), (77, true), (92, false)} :=
  st hres (c1107 R hF hres) (c1102 R hF hres) 78 (by decide)
lemma c1109 : R {(21, true), (49, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1108 R hF hres) 92 (by decide)
lemma c1110 : R {(21, true), (49, false), (76, false), (77, true)} :=
  st hres (c590 R hF hres) (c1109 R hF hres) 91 (by decide)
lemma c1111 : R {(21, true), (49, false), (63, true), (76, false)} :=
  st hres (c1110 R hF hres) (c1101 R hF hres) 77 (by decide)
lemma c1112 : R {(21, true), (49, false), (62, true), (76, false)} :=
  st hres (c1111 R hF hres) (c110 R hF hres) 63 (by decide)
lemma c1113 : R {(21, true), (48, false), (62, true), (76, false)} :=
  st hres (c138 R hF hres) (c1112 R hF hres) 49 (by decide)
lemma c1114 : R {(21, true), (34, false), (62, true), (76, false)} :=
  st hres (c1072 R hF hres) (c1113 R hF hres) 48 (by decide)
lemma c1115 : R {(20, true), (34, false), (62, true), (76, false)} :=
  st hres (c1114 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c1116 : R {(19, true), (34, false), (62, true), (76, false)} :=
  st hres (c1115 R hF hres) (c1095 R hF hres) 20 (by decide)
lemma c1117 : R {(19, true), (33, false), (62, true), (76, false)} :=
  st hres (c275 R hF hres) (c1116 R hF hres) 34 (by decide)
lemma c1118 : R {(19, true), (33, false), (61, true), (76, false)} :=
  st hres (c1117 R hF hres) (c1094 R hF hres) 62 (by decide)
lemma c1119 : R {(19, true), (33, false), (61, true), (75, false)} :=
  st hres (c971 R hF hres) (c1118 R hF hres) 76 (by decide)
lemma c1120 : R {(47, false), (62, false), (75, true), (76, false)} :=
  st hres (c133 R hF hres) (c178 R hF hres) 61 (by decide)
lemma c1121 : R {(35, true), (36, false), (64, true), (78, false)} :=
  st hres (c1060 R hF hres) (c60 R hF hres) 21 (by decide)
lemma c1122 : R {(35, true), (50, false), (64, true), (78, false)} :=
  st hres (c911 R hF hres) (c1121 R hF hres) 36 (by decide)
lemma c1123 : R {(35, true), (49, false), (64, true), (78, false)} :=
  st hres (c80 R hF hres) (c1122 R hF hres) 50 (by decide)
lemma c1124 : R {(35, true), (49, false), (63, true), (78, false)} :=
  st hres (c1123 R hF hres) (c114 R hF hres) 64 (by decide)
lemma c1125 : R {(35, true), (49, false), (63, true), (77, false)} :=
  st hres (c560 R hF hres) (c1124 R hF hres) 78 (by decide)
lemma c1126 : R {(35, true), (49, false), (77, true), (78, false)} :=
  st hres (c1123 R hF hres) (c563 R hF hres) 64 (by decide)
lemma c1127 : R {(35, true), (50, false), (78, true), (92, false)} :=
  st hres (c937 R hF hres) (c977 R hF hres) 36 (by decide)
lemma c1128 : R {(35, true), (49, false), (78, true), (92, false)} :=
  st hres (c80 R hF hres) (c1127 R hF hres) 50 (by decide)
lemma c1129 : R {(35, true), (49, false), (77, true), (92, false)} :=
  st hres (c1128 R hF hres) (c1126 R hF hres) 78 (by decide)
lemma c1130 : R {(35, true), (49, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1129 R hF hres) 92 (by decide)
lemma c1131 : R {(35, true), (49, false), (76, false), (77, true)} :=
  st hres (c590 R hF hres) (c1130 R hF hres) 91 (by decide)
lemma c1132 : R {(35, true), (49, false), (63, true), (76, false)} :=
  st hres (c1131 R hF hres) (c1125 R hF hres) 77 (by decide)
lemma c1133 : R {(35, true), (49, false), (62, true), (76, false)} :=
  st hres (c1132 R hF hres) (c110 R hF hres) 63 (by decide)
lemma c1134 : R {(35, true), (48, false), (62, true), (76, false)} :=
  st hres (c138 R hF hres) (c1133 R hF hres) 49 (by decide)
lemma c1135 : R {(34, true), (48, false), (62, true), (76, false)} :=
  st hres (c1134 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c1136 : R {(20, true), (48, false), (62, true), (76, false)} :=
  st hres (c1135 R hF hres) (c1115 R hF hres) 34 (by decide)
lemma c1137 : R {(19, true), (48, false), (62, true), (76, false)} :=
  st hres (c1136 R hF hres) (c1095 R hF hres) 20 (by decide)
lemma c1138 : R {(19, true), (34, true), (47, false), (48, true)} :=
  st hres (c145 R hF hres) (c275 R hF hres) 33 (by decide)
lemma c1139 : R {(19, true), (47, false), (48, true), (76, false)} :=
  st hres (c1138 R hF hres) (c1074 R hF hres) 34 (by decide)
lemma c1140 : R {(19, true), (47, false), (62, true), (76, false)} :=
  st hres (c1139 R hF hres) (c1137 R hF hres) 48 (by decide)
lemma c1141 : R {(19, true), (47, false), (75, true), (76, false)} :=
  st hres (c1140 R hF hres) (c1120 R hF hres) 62 (by decide)
lemma c1142 : R {(19, true), (33, false), (75, true), (76, false)} :=
  st hres (c1076 R hF hres) (c1141 R hF hres) 47 (by decide)
lemma c1143 : R {(19, true), (20, false), (76, true), (90, false)} :=
  st hres (c1028 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c1144 : R {(22, true), (64, false), (78, true), (92, false)} :=
  st hres (c990 R hF hres) (c749 R hF hres) 36 (by decide)
lemma c1145 : R {(21, true), (64, false), (78, true), (92, false)} :=
  st hres (c1144 R hF hres) (c975 R hF hres) 22 (by decide)
lemma c1146 : R {(21, true), (50, false), (64, true), (92, false)} :=
  st hres (c1002 R hF hres) (c995 R hF hres) 36 (by decide)
lemma c1147 : R {(21, true), (49, false), (64, true), (92, false)} :=
  st hres (c1106 R hF hres) (c1146 R hF hres) 50 (by decide)
lemma c1148 : R {(21, true), (63, false), (64, true), (92, false)} :=
  st hres (c105 R hF hres) (c1147 R hF hres) 49 (by decide)
lemma c1149 : R {(21, true), (63, false), (78, true), (92, false)} :=
  st hres (c1148 R hF hres) (c1145 R hF hres) 64 (by decide)
lemma c1150 : R {(21, true), (63, false), (77, true), (92, false)} :=
  st hres (c1149 R hF hres) (c562 R hF hres) 78 (by decide)
lemma c1151 : R {(21, true), (63, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1150 R hF hres) 92 (by decide)
lemma c1152 : R {(21, true), (63, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c1151 R hF hres) 91 (by decide)
lemma c1153 : R {(21, true), (63, false), (76, true), (90, false)} :=
  st hres (c1152 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1154 : R {(21, true), (62, false), (76, true), (90, false)} :=
  st hres (c181 R hF hres) (c1153 R hF hres) 63 (by decide)
lemma c1155 : R {(21, true), (35, false), (62, true), (76, false)} :=
  st hres (c1070 R hF hres) (c110 R hF hres) 63 (by decide)
lemma c1156 : R {(21, true), (35, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c1068 R hF hres) 91 (by decide)
lemma c1157 : R {(21, true), (35, false), (76, true), (90, false)} :=
  st hres (c1156 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1158 : R {(21, true), (35, false), (62, true), (90, false)} :=
  st hres (c1157 R hF hres) (c1155 R hF hres) 76 (by decide)
lemma c1159 : R {(62, true), (63, false), (77, false), (90, false)} :=
  st hres (c974 R hF hres) (c110 R hF hres) 76 (by decide)
lemma c1160 : R {(35, true), (63, false), (77, true), (92, false)} :=
  st hres (c1006 R hF hres) (c562 R hF hres) 78 (by decide)
lemma c1161 : R {(35, true), (63, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1160 R hF hres) 92 (by decide)
lemma c1162 : R {(35, true), (63, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c1161 R hF hres) 91 (by decide)
lemma c1163 : R {(35, true), (62, true), (63, false), (90, false)} :=
  st hres (c1162 R hF hres) (c1159 R hF hres) 77 (by decide)
lemma c1164 : R {(35, true), (49, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c1130 R hF hres) 91 (by decide)
lemma c1165 : R {(35, true), (49, false), (63, true), (90, false)} :=
  st hres (c1164 R hF hres) (c1125 R hF hres) 77 (by decide)
lemma c1166 : R {(35, true), (49, false), (62, true), (90, false)} :=
  st hres (c1165 R hF hres) (c1163 R hF hres) 63 (by decide)
lemma c1167 : R {(34, false), (35, true), (49, true), (62, true)} :=
  st hres (c270 R hF hres) (c138 R hF hres) 48 (by decide)
lemma c1168 : R {(34, false), (35, true), (62, true), (90, false)} :=
  st hres (c1167 R hF hres) (c1166 R hF hres) 49 (by decide)
lemma c1169 : R {(21, true), (34, false), (62, true), (90, false)} :=
  st hres (c1168 R hF hres) (c1158 R hF hres) 35 (by decide)
lemma c1170 : R {(21, true), (34, false), (76, true), (90, false)} :=
  st hres (c1169 R hF hres) (c1154 R hF hres) 62 (by decide)
lemma c1171 : R {(20, true), (34, false), (76, true), (90, false)} :=
  st hres (c1170 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c1172 : R {(19, true), (34, false), (76, true), (90, false)} :=
  st hres (c1171 R hF hres) (c1143 R hF hres) 20 (by decide)
lemma c1173 : R {(19, true), (33, false), (76, true), (90, false)} :=
  st hres (c275 R hF hres) (c1172 R hF hres) 34 (by decide)
lemma c1174 : R {(19, true), (33, false), (75, true), (90, false)} :=
  st hres (c1173 R hF hres) (c1142 R hF hres) 76 (by decide)
lemma c1175 : R {(19, true), (33, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1174 R hF hres) 90 (by decide)
lemma c1176 : R {(19, true), (33, false), (74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c1175 R hF hres) 89 (by decide)
lemma c1177 : R {(19, true), (33, false), (61, true), (74, false)} :=
  st hres (c1176 R hF hres) (c1119 R hF hres) 75 (by decide)
lemma c1178 : R {(19, true), (33, false), (60, false), (61, true)} :=
  st hres (c196 R hF hres) (c1177 R hF hres) 74 (by decide)
lemma c1179 : R {(19, true), (33, false), (47, true), (60, false)} :=
  st hres (c1178 R hF hres) (c1077 R hF hres) 61 (by decide)
lemma c1180 : R {(19, true), (33, false), (46, true), (60, false)} :=
  st hres (c1179 R hF hres) (c244 R hF hres) 47 (by decide)
lemma c1181 : R {(18, false), (19, true), (46, true), (60, false)} :=
  st hres (c285 R hF hres) (c1180 R hF hres) 33 (by decide)
lemma c1182 : R {(5, true), (18, false), (46, true), (60, false)} :=
  st hres (c1181 R hF hres) (c1055 R hF hres) 19 (by decide)
lemma c1183 : R {(4, true), (18, false), (46, true), (60, false)} :=
  st hres (c1182 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1184 : R {(4, true), (17, false), (46, true), (60, false)} :=
  st hres (c158 R hF hres) (c1183 R hF hres) 18 (by decide)
lemma c1185 : R {(3, true), (17, false), (46, true), (60, false)} :=
  st hres (c1184 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1186 : R {(3, true), (17, false), (45, true), (60, false)} :=
  st hres (c1185 R hF hres) (c1054 R hF hres) 46 (by decide)
lemma c1187 : R {(3, true), (17, false), (45, true), (59, false)} :=
  st hres (c294 R hF hres) (c1186 R hF hres) 60 (by decide)
lemma c1188 : R {(16, false), (17, false), (45, true), (59, false)} :=
  st hres (c1187 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1189 : R {(16, false), (30, true), (45, true), (59, false)} :=
  st hres (c168 R hF hres) (c1188 R hF hres) 17 (by decide)
lemma c1190 : R {(16, false), (30, true), (58, false), (59, false)} :=
  st hres (c1189 R hF hres) (c1052 R hF hres) 45 (by decide)
lemma c1191 : R {(16, false), (30, true), (59, false), (72, false)} :=
  st hres (c126 R hF hres) (c1190 R hF hres) 58 (by decide)
lemma c1192 : R {(5, true), (20, false), (62, true), (76, false)} :=
  st hres (c967 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1193 : R {(5, true), (48, false), (62, true), (76, false)} :=
  st hres (c1136 R hF hres) (c1192 R hF hres) 20 (by decide)
lemma c1194 : R {(6, true), (34, false), (48, true), (76, false)} :=
  st hres (c1073 R hF hres) (c767 R hF hres) 20 (by decide)
lemma c1195 : R {(5, true), (34, false), (48, true), (76, false)} :=
  st hres (c1194 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1196 : R {(6, true), (33, false), (34, true), (76, false)} :=
  st hres (c276 R hF hres) (c595 R hF hres) 20 (by decide)
lemma c1197 : R {(5, true), (33, false), (34, true), (76, false)} :=
  st hres (c1196 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1198 : R {(5, true), (33, false), (48, true), (76, false)} :=
  st hres (c1197 R hF hres) (c1195 R hF hres) 34 (by decide)
lemma c1199 : R {(5, true), (47, false), (48, true), (76, false)} :=
  st hres (c145 R hF hres) (c1198 R hF hres) 33 (by decide)
lemma c1200 : R {(5, true), (47, false), (62, true), (76, false)} :=
  st hres (c1199 R hF hres) (c1193 R hF hres) 48 (by decide)
lemma c1201 : R {(5, true), (47, false), (61, true), (76, false)} :=
  st hres (c1200 R hF hres) (c133 R hF hres) 62 (by decide)
lemma c1202 : R {(5, true), (47, false), (61, true), (75, false)} :=
  st hres (c971 R hF hres) (c1201 R hF hres) 76 (by decide)
lemma c1203 : R {(5, true), (47, false), (75, true), (76, false)} :=
  st hres (c1200 R hF hres) (c1120 R hF hres) 62 (by decide)
lemma c1204 : R {(5, true), (20, false), (76, true), (90, false)} :=
  st hres (c1028 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1205 : R {(35, true), (63, false), (76, true), (90, false)} :=
  st hres (c1162 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1206 : R {(35, true), (62, false), (76, true), (90, false)} :=
  st hres (c181 R hF hres) (c1205 R hF hres) 63 (by decide)
lemma c1207 : R {(35, true), (48, false), (62, true), (90, false)} :=
  st hres (c138 R hF hres) (c1166 R hF hres) 49 (by decide)
lemma c1208 : R {(35, true), (48, false), (76, true), (90, false)} :=
  st hres (c1207 R hF hres) (c1206 R hF hres) 62 (by decide)
lemma c1209 : R {(34, true), (48, false), (76, true), (90, false)} :=
  st hres (c1208 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c1210 : R {(20, true), (48, false), (76, true), (90, false)} :=
  st hres (c1209 R hF hres) (c1171 R hF hres) 34 (by decide)
lemma c1211 : R {(5, true), (48, false), (76, true), (90, false)} :=
  st hres (c1210 R hF hres) (c1204 R hF hres) 20 (by decide)
lemma c1212 : R {(6, true), (20, false), (48, true), (90, false)} :=
  st hres (c1025 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c1213 : R {(21, true), (35, false), (48, true), (90, false)} :=
  st hres (c1157 R hF hres) (c1071 R hF hres) 76 (by decide)
lemma c1214 : R {(21, true), (34, false), (48, true), (90, false)} :=
  st hres (c270 R hF hres) (c1213 R hF hres) 35 (by decide)
lemma c1215 : R {(20, true), (34, false), (48, true), (90, false)} :=
  st hres (c1214 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c1216 : R {(6, true), (34, false), (48, true), (90, false)} :=
  st hres (c1215 R hF hres) (c1212 R hF hres) 20 (by decide)
lemma c1217 : R {(5, true), (34, false), (48, true), (90, false)} :=
  st hres (c1216 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1218 : R {(6, true), (20, false), (34, true), (90, false)} :=
  st hres (c1024 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c1219 : R {(6, true), (33, false), (34, true), (90, false)} :=
  st hres (c276 R hF hres) (c1218 R hF hres) 20 (by decide)
lemma c1220 : R {(5, true), (33, false), (34, true), (90, false)} :=
  st hres (c1219 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1221 : R {(5, true), (33, false), (48, true), (90, false)} :=
  st hres (c1220 R hF hres) (c1217 R hF hres) 34 (by decide)
lemma c1222 : R {(5, true), (47, false), (48, true), (90, false)} :=
  st hres (c145 R hF hres) (c1221 R hF hres) 33 (by decide)
lemma c1223 : R {(5, true), (47, false), (76, true), (90, false)} :=
  st hres (c1222 R hF hres) (c1211 R hF hres) 48 (by decide)
lemma c1224 : R {(5, true), (47, false), (75, true), (90, false)} :=
  st hres (c1223 R hF hres) (c1203 R hF hres) 76 (by decide)
lemma c1225 : R {(5, true), (47, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1224 R hF hres) 90 (by decide)
lemma c1226 : R {(5, true), (47, false), (74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c1225 R hF hres) 89 (by decide)
lemma c1227 : R {(5, true), (47, false), (61, true), (74, false)} :=
  st hres (c1226 R hF hres) (c1202 R hF hres) 75 (by decide)
lemma c1228 : R {(5, true), (47, false), (60, true), (74, false)} :=
  st hres (c1227 R hF hres) (c132 R hF hres) 61 (by decide)
lemma c1229 : R {(5, true), (46, false), (60, true), (74, false)} :=
  st hres (c149 R hF hres) (c1228 R hF hres) 47 (by decide)
lemma c1230 : R {(46, true), (47, false), (61, false), (74, false)} :=
  st hres (c132 R hF hres) (c244 R hF hres) 60 (by decide)
lemma c1231 : R {(5, true), (46, true), (47, false), (74, false)} :=
  st hres (c1227 R hF hres) (c1230 R hF hres) 61 (by decide)
lemma c1232 : R {(47, true), (62, true), (75, false), (76, true)} :=
  st hres (c971 R hF hres) (c189 R hF hres) 61 (by decide)
lemma c1233 : R {(6, true), (19, false), (47, true), (75, false), (76, true)} :=
  st hres (c1232 R hF hres) (c772 R hF hres) 62 (by decide)
lemma c1234 : R {(6, true), (19, false), (47, true), (75, false)} :=
  st hres (c1233 R hF hres) (c769 R hF hres) 76 (by decide)
lemma c1235 : R {(5, true), (19, false), (47, true), (75, false)} :=
  st hres (c1234 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1236 : R {(5, true), (19, false), (47, true), (74, false)} :=
  st hres (c1037 R hF hres) (c1235 R hF hres) 75 (by decide)
lemma c1237 : R {(5, true), (19, false), (46, true), (74, false)} :=
  st hres (c1236 R hF hres) (c1231 R hF hres) 47 (by decide)
lemma c1238 : R {(19, true), (47, false), (61, true), (76, false)} :=
  st hres (c1140 R hF hres) (c133 R hF hres) 62 (by decide)
lemma c1239 : R {(19, true), (47, false), (61, true), (75, false)} :=
  st hres (c971 R hF hres) (c1238 R hF hres) 76 (by decide)
lemma c1240 : R {(19, true), (48, false), (76, true), (90, false)} :=
  st hres (c1210 R hF hres) (c1143 R hF hres) 20 (by decide)
lemma c1241 : R {(19, true), (20, false), (48, true), (90, false)} :=
  st hres (c1212 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c1242 : R {(19, true), (34, false), (48, true), (90, false)} :=
  st hres (c1215 R hF hres) (c1241 R hF hres) 20 (by decide)
lemma c1243 : R {(19, true), (47, false), (48, true), (90, false)} :=
  st hres (c1138 R hF hres) (c1242 R hF hres) 34 (by decide)
lemma c1244 : R {(19, true), (47, false), (76, true), (90, false)} :=
  st hres (c1243 R hF hres) (c1240 R hF hres) 48 (by decide)
lemma c1245 : R {(19, true), (47, false), (75, true), (90, false)} :=
  st hres (c1244 R hF hres) (c1141 R hF hres) 76 (by decide)
lemma c1246 : R {(19, true), (47, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1245 R hF hres) 90 (by decide)
lemma c1247 : R {(19, true), (47, false), (74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c1246 R hF hres) 89 (by decide)
lemma c1248 : R {(19, true), (47, false), (61, true), (74, false)} :=
  st hres (c1247 R hF hres) (c1239 R hF hres) 75 (by decide)
lemma c1249 : R {(19, true), (46, true), (47, false), (74, false)} :=
  st hres (c1248 R hF hres) (c1230 R hF hres) 61 (by decide)
lemma c1250 : R {(19, true), (33, false), (47, true), (75, false), (76, true)} :=
  st hres (c1232 R hF hres) (c409 R hF hres) 62 (by decide)
lemma c1251 : R {(19, true), (33, false), (47, true), (75, false)} :=
  st hres (c1250 R hF hres) (c1076 R hF hres) 76 (by decide)
lemma c1252 : R {(19, true), (33, false), (47, true), (74, false)} :=
  st hres (c1176 R hF hres) (c1251 R hF hres) 75 (by decide)
lemma c1253 : R {(19, true), (33, false), (46, true), (74, false)} :=
  st hres (c1252 R hF hres) (c1249 R hF hres) 47 (by decide)
lemma c1254 : R {(18, false), (19, true), (46, true), (74, false)} :=
  st hres (c285 R hF hres) (c1253 R hF hres) 33 (by decide)
lemma c1255 : R {(5, true), (18, false), (46, true), (74, false)} :=
  st hres (c1254 R hF hres) (c1237 R hF hres) 19 (by decide)
lemma c1256 : R {(5, true), (18, false), (60, true), (74, false)} :=
  st hres (c1255 R hF hres) (c1229 R hF hres) 46 (by decide)
lemma c1257 : R {(4, true), (18, false), (60, true), (74, false)} :=
  st hres (c1256 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1258 : R {(19, true), (47, false), (60, true), (74, false)} :=
  st hres (c1248 R hF hres) (c132 R hF hres) 61 (by decide)
lemma c1259 : R {(19, true), (46, false), (60, true), (74, false)} :=
  st hres (c149 R hF hres) (c1258 R hF hres) 47 (by decide)
lemma c1260 : R {(19, true), (32, false), (46, true), (74, false)} :=
  st hres (c284 R hF hres) (c1253 R hF hres) 33 (by decide)
lemma c1261 : R {(19, true), (32, false), (60, true), (74, false)} :=
  st hres (c1260 R hF hres) (c1259 R hF hres) 46 (by decide)
lemma c1262 : R {(18, true), (32, false), (60, true), (74, false)} :=
  st hres (c1261 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c1263 : R {(33, true), (34, false), (62, true), (76, false)} :=
  st hres (c1116 R hF hres) (c58 R hF hres) 19 (by decide)
lemma c1264 : R {(33, true), (48, false), (62, true), (76, false)} :=
  st hres (c1135 R hF hres) (c1263 R hF hres) 34 (by decide)
lemma c1265 : R {(33, true), (47, false), (62, true), (76, false)} :=
  st hres (c145 R hF hres) (c1264 R hF hres) 48 (by decide)
lemma c1266 : R {(33, true), (47, false), (61, true), (76, false)} :=
  st hres (c1265 R hF hres) (c133 R hF hres) 62 (by decide)
lemma c1267 : R {(33, true), (47, false), (61, true), (75, false)} :=
  st hres (c971 R hF hres) (c1266 R hF hres) 76 (by decide)
lemma c1268 : R {(33, true), (47, false), (75, true), (76, false)} :=
  st hres (c1265 R hF hres) (c1120 R hF hres) 62 (by decide)
lemma c1269 : R {(33, true), (34, false), (76, true), (90, false)} :=
  st hres (c1172 R hF hres) (c58 R hF hres) 19 (by decide)
lemma c1270 : R {(33, true), (48, false), (76, true), (90, false)} :=
  st hres (c1209 R hF hres) (c1269 R hF hres) 34 (by decide)
lemma c1271 : R {(33, true), (47, false), (76, true), (90, false)} :=
  st hres (c145 R hF hres) (c1270 R hF hres) 48 (by decide)
lemma c1272 : R {(33, true), (47, false), (75, true), (90, false)} :=
  st hres (c1271 R hF hres) (c1268 R hF hres) 76 (by decide)
lemma c1273 : R {(33, true), (47, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1272 R hF hres) 90 (by decide)
lemma c1274 : R {(33, true), (47, false), (74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c1273 R hF hres) 89 (by decide)
lemma c1275 : R {(33, true), (47, false), (61, true), (74, false)} :=
  st hres (c1274 R hF hres) (c1267 R hF hres) 75 (by decide)
lemma c1276 : R {(33, true), (47, false), (60, true), (74, false)} :=
  st hres (c1275 R hF hres) (c132 R hF hres) 61 (by decide)
lemma c1277 : R {(33, true), (46, false), (60, true), (74, false)} :=
  st hres (c149 R hF hres) (c1276 R hF hres) 47 (by decide)
lemma c1278 : R {(32, true), (46, false), (60, true), (74, false)} :=
  st hres (c1277 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c1279 : R {(18, true), (46, false), (60, true), (74, false)} :=
  st hres (c1278 R hF hres) (c1262 R hF hres) 32 (by decide)
lemma c1280 : R {(4, true), (46, false), (60, true), (74, false)} :=
  st hres (c1279 R hF hres) (c1257 R hF hres) 18 (by decide)
lemma c1281 : R {(3, true), (46, false), (60, true), (74, false)} :=
  st hres (c1280 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1282 : R {(4, true), (18, false), (46, true), (74, false)} :=
  st hres (c1255 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1283 : R {(4, true), (17, false), (46, true), (74, false)} :=
  st hres (c158 R hF hres) (c1282 R hF hres) 18 (by decide)
lemma c1284 : R {(3, true), (17, false), (46, true), (74, false)} :=
  st hres (c1283 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1285 : R {(17, true), (18, false), (46, true), (74, false)} :=
  st hres (c1282 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c1286 : R {(18, true), (32, false), (46, true), (74, false)} :=
  st hres (c1260 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c1287 : R {(17, true), (32, false), (46, true), (74, false)} :=
  st hres (c1286 R hF hres) (c1285 R hF hres) 18 (by decide)
lemma c1288 : R {(17, true), (32, true), (45, false), (46, true)} :=
  st hres (c162 R hF hres) (c418 R hF hres) 31 (by decide)
lemma c1289 : R {(17, true), (45, false), (46, true), (74, false)} :=
  st hres (c1288 R hF hres) (c1287 R hF hres) 32 (by decide)
lemma c1290 : R {(3, true), (45, false), (46, true), (74, false)} :=
  st hres (c1289 R hF hres) (c1284 R hF hres) 17 (by decide)
lemma c1291 : R {(3, true), (45, false), (60, true), (74, false)} :=
  st hres (c1290 R hF hres) (c1281 R hF hres) 46 (by decide)
lemma c1292 : R {(3, true), (45, false), (59, true), (74, false)} :=
  st hres (c1291 R hF hres) (c131 R hF hres) 60 (by decide)
lemma c1293 : R {(4, true), (32, false), (46, true), (74, false)} :=
  st hres (c1286 R hF hres) (c1282 R hF hres) 18 (by decide)
lemma c1294 : R {(5, true), (33, false), (47, true), (76, false)} :=
  st hres (c1198 R hF hres) (c245 R hF hres) 48 (by decide)
lemma c1295 : R {(5, true), (33, false), (47, true), (75, false), (76, true)} :=
  st hres (c1232 R hF hres) (c280 R hF hres) 62 (by decide)
lemma c1296 : R {(5, true), (33, false), (47, true), (75, false)} :=
  st hres (c1295 R hF hres) (c1294 R hF hres) 76 (by decide)
lemma c1297 : R {(6, true), (34, false), (48, true), (62, false)} :=
  st hres (c1091 R hF hres) (c874 R hF hres) 20 (by decide)
lemma c1298 : R {(5, true), (34, false), (48, true), (62, false)} :=
  st hres (c1297 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1299 : R {(6, true), (20, false), (34, true), (62, false)} :=
  st hres (c872 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c1300 : R {(6, true), (33, false), (34, true), (62, false)} :=
  st hres (c276 R hF hres) (c1299 R hF hres) 20 (by decide)
lemma c1301 : R {(5, true), (33, false), (34, true), (62, false)} :=
  st hres (c1300 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1302 : R {(5, true), (33, false), (48, true), (62, false)} :=
  st hres (c1301 R hF hres) (c1298 R hF hres) 34 (by decide)
lemma c1303 : R {(5, true), (33, false), (61, true), (62, false)} :=
  st hres (c1302 R hF hres) (c1078 R hF hres) 48 (by decide)
lemma c1304 : R {(6, true), (34, false), (62, true), (76, false)} :=
  st hres (c1115 R hF hres) (c967 R hF hres) 20 (by decide)
lemma c1305 : R {(5, true), (34, false), (62, true), (76, false)} :=
  st hres (c1304 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1306 : R {(5, true), (33, false), (62, true), (76, false)} :=
  st hres (c1197 R hF hres) (c1305 R hF hres) 34 (by decide)
lemma c1307 : R {(5, true), (33, false), (61, true), (76, false)} :=
  st hres (c1306 R hF hres) (c1303 R hF hres) 62 (by decide)
lemma c1308 : R {(5, true), (33, false), (75, true), (76, false)} :=
  st hres (c1307 R hF hres) (c178 R hF hres) 61 (by decide)
lemma c1309 : R {(6, true), (34, false), (76, true), (90, false)} :=
  st hres (c1171 R hF hres) (c1028 R hF hres) 20 (by decide)
lemma c1310 : R {(5, true), (34, false), (76, true), (90, false)} :=
  st hres (c1309 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1311 : R {(5, true), (33, false), (76, true), (90, false)} :=
  st hres (c1220 R hF hres) (c1310 R hF hres) 34 (by decide)
lemma c1312 : R {(5, true), (33, false), (75, true), (90, false)} :=
  st hres (c1311 R hF hres) (c1308 R hF hres) 76 (by decide)
lemma c1313 : R {(5, true), (33, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1312 R hF hres) 90 (by decide)
lemma c1314 : R {(5, true), (33, false), (74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c1313 R hF hres) 89 (by decide)
lemma c1315 : R {(5, true), (33, false), (47, true), (74, false)} :=
  st hres (c1314 R hF hres) (c1296 R hF hres) 75 (by decide)
lemma c1316 : R {(5, true), (33, false), (46, true), (74, false)} :=
  st hres (c1315 R hF hres) (c1231 R hF hres) 47 (by decide)
lemma c1317 : R {(5, true), (32, true), (33, false), (74, false)} :=
  st hres (c1316 R hF hres) (c57 R hF hres) 46 (by decide)
lemma c1318 : R {(6, true), (19, false), (33, true), (61, false), (76, true)} :=
  st hres (c191 R hF hres) (c187 R hF hres) 62 (by decide)
lemma c1319 : R {(6, true), (19, false), (33, true), (75, false), (76, true)} :=
  st hres (c971 R hF hres) (c1318 R hF hres) 61 (by decide)
lemma c1320 : R {(6, true), (19, false), (33, true), (75, false)} :=
  st hres (c1319 R hF hres) (c597 R hF hres) 76 (by decide)
lemma c1321 : R {(5, true), (19, false), (33, true), (75, false)} :=
  st hres (c1320 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1322 : R {(5, true), (19, false), (33, true), (74, false)} :=
  st hres (c1037 R hF hres) (c1321 R hF hres) 75 (by decide)
lemma c1323 : R {(5, true), (19, false), (32, true), (74, false)} :=
  st hres (c1322 R hF hres) (c1317 R hF hres) 33 (by decide)
lemma c1324 : R {(5, true), (18, false), (32, true), (74, false)} :=
  st hres (c153 R hF hres) (c1323 R hF hres) 19 (by decide)
lemma c1325 : R {(4, true), (18, false), (32, true), (74, false)} :=
  st hres (c1324 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1326 : R {(4, true), (18, true), (31, false), (32, true)} :=
  st hres (c418 R hF hres) (c158 R hF hres) 17 (by decide)
lemma c1327 : R {(4, true), (31, false), (32, true), (74, false)} :=
  st hres (c1326 R hF hres) (c1325 R hF hres) 18 (by decide)
lemma c1328 : R {(4, true), (31, false), (46, true), (74, false)} :=
  st hres (c1327 R hF hres) (c1293 R hF hres) 32 (by decide)
lemma c1329 : R {(4, true), (31, false), (45, true), (74, false)} :=
  st hres (c1328 R hF hres) (c240 R hF hres) 46 (by decide)
lemma c1330 : R {(4, true), (17, false), (32, true), (74, false)} :=
  st hres (c158 R hF hres) (c1325 R hF hres) 18 (by decide)
lemma c1331 : R {(4, true), (17, false), (31, true), (74, false)} :=
  st hres (c1330 R hF hres) (c56 R hF hres) 32 (by decide)
lemma c1332 : R {(4, true), (17, false), (45, true), (74, false)} :=
  st hres (c1331 R hF hres) (c1329 R hF hres) 31 (by decide)
lemma c1333 : R {(3, true), (17, false), (45, true), (74, false)} :=
  st hres (c1332 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1334 : R {(3, true), (17, false), (59, true), (74, false)} :=
  st hres (c1333 R hF hres) (c1292 R hF hres) 45 (by decide)
lemma c1335 : R {(3, true), (17, false), (59, true), (73, false)} :=
  st hres (c165 R hF hres) (c1334 R hF hres) 74 (by decide)
lemma c1336 : R {(16, false), (17, false), (59, true), (73, false)} :=
  st hres (c1335 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1337 : R {(16, false), (30, true), (59, true), (73, false)} :=
  st hres (c168 R hF hres) (c1336 R hF hres) 17 (by decide)
lemma c1338 : R {(16, false), (30, true), (72, false), (73, false)} :=
  st hres (c1337 R hF hres) (c1191 R hF hres) 59 (by decide)
lemma c1339 : R {(3, true), (45, false), (73, true), (74, false)} :=
  st hres (c1291 R hF hres) (c175 R hF hres) 60 (by decide)
lemma c1340 : R {(49, true), (50, false), (78, true), (92, false)} :=
  st hres (c1127 R hF hres) (c82 R hF hres) 35 (by decide)
lemma c1341 : R {(37, false), (50, true), (64, false), (78, true), (92, false)} :=
  st hres (c984 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c1342 : R {(50, true), (64, false), (78, true), (92, false)} :=
  st hres (c989 R hF hres) (c1341 R hF hres) 37 (by decide)
lemma c1343 : R {(49, true), (64, false), (78, true), (92, false)} :=
  st hres (c1342 R hF hres) (c1340 R hF hres) 50 (by decide)
lemma c1344 : R {(49, true), (63, false), (78, true), (92, false)} :=
  st hres (c105 R hF hres) (c1343 R hF hres) 64 (by decide)
lemma c1345 : R {(49, true), (63, false), (77, true), (92, false)} :=
  st hres (c1344 R hF hres) (c562 R hF hres) 78 (by decide)
lemma c1346 : R {(49, true), (63, false), (77, true), (91, false)} :=
  st hres (c586 R hF hres) (c1345 R hF hres) 92 (by decide)
lemma c1347 : R {(49, true), (63, false), (77, true), (90, false)} :=
  st hres (c588 R hF hres) (c1346 R hF hres) 91 (by decide)
lemma c1348 : R {(49, true), (63, false), (76, true), (90, false)} :=
  st hres (c1347 R hF hres) (c974 R hF hres) 77 (by decide)
lemma c1349 : R {(49, true), (62, false), (76, true), (90, false)} :=
  st hres (c181 R hF hres) (c1348 R hF hres) 63 (by decide)
lemma c1350 : R {(48, true), (62, false), (76, true), (90, false)} :=
  st hres (c1349 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c1351 : R {(34, true), (62, false), (76, true), (90, false)} :=
  st hres (c1350 R hF hres) (c1209 R hF hres) 48 (by decide)
lemma c1352 : R {(20, true), (62, false), (76, true), (90, false)} :=
  st hres (c1351 R hF hres) (c1171 R hF hres) 34 (by decide)
lemma c1353 : R {(5, true), (62, false), (76, true), (90, false)} :=
  st hres (c1352 R hF hres) (c1204 R hF hres) 20 (by decide)
lemma c1354 : R {(6, true), (20, false), (62, true), (90, false)} :=
  st hres (c1026 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c1355 : R {(5, true), (20, false), (62, true), (90, false)} :=
  st hres (c1354 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c1356 : R {(20, true), (34, false), (62, true), (90, false)} :=
  st hres (c1169 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c1357 : R {(34, true), (48, false), (62, true), (90, false)} :=
  st hres (c1207 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c1358 : R {(20, true), (48, false), (62, true), (90, false)} :=
  st hres (c1357 R hF hres) (c1356 R hF hres) 34 (by decide)
lemma c1359 : R {(5, true), (48, false), (62, true), (90, false)} :=
  st hres (c1358 R hF hres) (c1355 R hF hres) 20 (by decide)
lemma c1360 : R {(5, true), (47, false), (62, true), (90, false)} :=
  st hres (c1222 R hF hres) (c1359 R hF hres) 48 (by decide)
lemma c1361 : R {(5, true), (61, false), (62, true), (90, false)} :=
  st hres (c189 R hF hres) (c1360 R hF hres) 47 (by decide)
lemma c1362 : R {(5, true), (61, false), (76, true), (90, false)} :=
  st hres (c1361 R hF hres) (c1353 R hF hres) 62 (by decide)
lemma c1363 : R {(5, true), (61, false), (75, true), (90, false)} :=
  st hres (c1362 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c1364 : R {(5, true), (61, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1363 R hF hres) 90 (by decide)
lemma c1365 : R {(5, true), (61, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1364 R hF hres) 89 (by decide)
lemma c1366 : R {(5, true), (61, false), (74, true), (88, false)} :=
  st hres (c1365 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c1367 : R {(5, true), (60, false), (74, true), (88, false)} :=
  st hres (c196 R hF hres) (c1366 R hF hres) 61 (by decide)
lemma c1368 : R {(5, true), (47, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1225 R hF hres) 89 (by decide)
lemma c1369 : R {(5, true), (47, false), (74, true), (88, false)} :=
  st hres (c1368 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c1370 : R {(5, true), (47, false), (60, true), (88, false)} :=
  st hres (c1369 R hF hres) (c1228 R hF hres) 74 (by decide)
lemma c1371 : R {(5, true), (46, false), (60, true), (88, false)} :=
  st hres (c149 R hF hres) (c1370 R hF hres) 47 (by decide)
lemma c1372 : R {(5, true), (46, false), (74, true), (88, false)} :=
  st hres (c1371 R hF hres) (c1367 R hF hres) 60 (by decide)
lemma c1373 : R {(5, true), (46, true), (47, false), (88, false)} :=
  st hres (c1369 R hF hres) (c1231 R hF hres) 74 (by decide)
lemma c1374 : R {(5, true), (19, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1033 R hF hres) 89 (by decide)
lemma c1375 : R {(5, true), (19, false), (47, true), (88, false)} :=
  st hres (c1374 R hF hres) (c1235 R hF hres) 75 (by decide)
lemma c1376 : R {(5, true), (19, false), (46, true), (88, false)} :=
  st hres (c1375 R hF hres) (c1373 R hF hres) 47 (by decide)
lemma c1377 : R {(19, true), (47, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1246 R hF hres) 89 (by decide)
lemma c1378 : R {(19, true), (47, false), (74, true), (88, false)} :=
  st hres (c1377 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c1379 : R {(19, true), (46, true), (47, false), (88, false)} :=
  st hres (c1378 R hF hres) (c1249 R hF hres) 74 (by decide)
lemma c1380 : R {(19, true), (33, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1175 R hF hres) 89 (by decide)
lemma c1381 : R {(19, true), (33, false), (47, true), (88, false)} :=
  st hres (c1380 R hF hres) (c1251 R hF hres) 75 (by decide)
lemma c1382 : R {(19, true), (33, false), (46, true), (88, false)} :=
  st hres (c1381 R hF hres) (c1379 R hF hres) 47 (by decide)
lemma c1383 : R {(18, false), (19, true), (46, true), (88, false)} :=
  st hres (c285 R hF hres) (c1382 R hF hres) 33 (by decide)
lemma c1384 : R {(5, true), (18, false), (46, true), (88, false)} :=
  st hres (c1383 R hF hres) (c1376 R hF hres) 19 (by decide)
lemma c1385 : R {(5, true), (18, false), (74, true), (88, false)} :=
  st hres (c1384 R hF hres) (c1372 R hF hres) 46 (by decide)
lemma c1386 : R {(4, true), (18, false), (74, true), (88, false)} :=
  st hres (c1385 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1387 : R {(19, true), (62, false), (76, true), (90, false)} :=
  st hres (c1352 R hF hres) (c1143 R hF hres) 20 (by decide)
lemma c1388 : R {(19, true), (20, false), (62, true), (90, false)} :=
  st hres (c1354 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c1389 : R {(19, true), (48, false), (62, true), (90, false)} :=
  st hres (c1358 R hF hres) (c1388 R hF hres) 20 (by decide)
lemma c1390 : R {(19, true), (47, false), (62, true), (90, false)} :=
  st hres (c1243 R hF hres) (c1389 R hF hres) 48 (by decide)
lemma c1391 : R {(19, true), (61, false), (62, true), (90, false)} :=
  st hres (c189 R hF hres) (c1390 R hF hres) 47 (by decide)
lemma c1392 : R {(19, true), (61, false), (76, true), (90, false)} :=
  st hres (c1391 R hF hres) (c1387 R hF hres) 62 (by decide)
lemma c1393 : R {(19, true), (61, false), (75, true), (90, false)} :=
  st hres (c1392 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c1394 : R {(19, true), (61, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1393 R hF hres) 90 (by decide)
lemma c1395 : R {(19, true), (61, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1394 R hF hres) 89 (by decide)
lemma c1396 : R {(19, true), (61, false), (74, true), (88, false)} :=
  st hres (c1395 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c1397 : R {(19, true), (60, false), (74, true), (88, false)} :=
  st hres (c196 R hF hres) (c1396 R hF hres) 61 (by decide)
lemma c1398 : R {(60, true), (61, false), (75, false), (88, false)} :=
  st hres (c177 R hF hres) (c132 R hF hres) 74 (by decide)
lemma c1399 : R {(19, true), (60, true), (61, false), (88, false)} :=
  st hres (c1395 R hF hres) (c1398 R hF hres) 75 (by decide)
lemma c1400 : R {(19, true), (47, false), (61, true), (88, false)} :=
  st hres (c1377 R hF hres) (c1239 R hF hres) 75 (by decide)
lemma c1401 : R {(19, true), (47, false), (60, true), (88, false)} :=
  st hres (c1400 R hF hres) (c1399 R hF hres) 61 (by decide)
lemma c1402 : R {(19, true), (46, false), (60, true), (88, false)} :=
  st hres (c149 R hF hres) (c1401 R hF hres) 47 (by decide)
lemma c1403 : R {(19, true), (46, false), (74, true), (88, false)} :=
  st hres (c1402 R hF hres) (c1397 R hF hres) 60 (by decide)
lemma c1404 : R {(19, true), (32, false), (46, true), (88, false)} :=
  st hres (c284 R hF hres) (c1382 R hF hres) 33 (by decide)
lemma c1405 : R {(19, true), (32, false), (74, true), (88, false)} :=
  st hres (c1404 R hF hres) (c1403 R hF hres) 46 (by decide)
lemma c1406 : R {(18, true), (32, false), (74, true), (88, false)} :=
  st hres (c1405 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c1407 : R {(33, true), (62, false), (76, true), (90, false)} :=
  st hres (c1351 R hF hres) (c1269 R hF hres) 34 (by decide)
lemma c1408 : R {(19, true), (34, false), (62, true), (90, false)} :=
  st hres (c1356 R hF hres) (c1388 R hF hres) 20 (by decide)
lemma c1409 : R {(33, true), (34, false), (62, true), (90, false)} :=
  st hres (c1408 R hF hres) (c58 R hF hres) 19 (by decide)
lemma c1410 : R {(33, true), (48, false), (62, true), (90, false)} :=
  st hres (c1357 R hF hres) (c1409 R hF hres) 34 (by decide)
lemma c1411 : R {(33, true), (61, false), (62, true), (90, false)} :=
  st hres (c190 R hF hres) (c1410 R hF hres) 48 (by decide)
lemma c1412 : R {(33, true), (61, false), (76, true), (90, false)} :=
  st hres (c1411 R hF hres) (c1407 R hF hres) 62 (by decide)
lemma c1413 : R {(33, true), (61, false), (75, true), (90, false)} :=
  st hres (c1412 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c1414 : R {(33, true), (61, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1413 R hF hres) 90 (by decide)
lemma c1415 : R {(33, true), (61, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1414 R hF hres) 89 (by decide)
lemma c1416 : R {(33, true), (61, false), (74, true), (88, false)} :=
  st hres (c1415 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c1417 : R {(33, true), (60, false), (74, true), (88, false)} :=
  st hres (c196 R hF hres) (c1416 R hF hres) 61 (by decide)
lemma c1418 : R {(33, true), (60, true), (61, false), (88, false)} :=
  st hres (c1415 R hF hres) (c1398 R hF hres) 75 (by decide)
lemma c1419 : R {(33, true), (47, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1273 R hF hres) 89 (by decide)
lemma c1420 : R {(33, true), (47, false), (61, true), (88, false)} :=
  st hres (c1419 R hF hres) (c1267 R hF hres) 75 (by decide)
lemma c1421 : R {(33, true), (47, false), (60, true), (88, false)} :=
  st hres (c1420 R hF hres) (c1418 R hF hres) 61 (by decide)
lemma c1422 : R {(33, true), (46, false), (60, true), (88, false)} :=
  st hres (c149 R hF hres) (c1421 R hF hres) 47 (by decide)
lemma c1423 : R {(33, true), (46, false), (74, true), (88, false)} :=
  st hres (c1422 R hF hres) (c1417 R hF hres) 60 (by decide)
lemma c1424 : R {(32, true), (46, false), (74, true), (88, false)} :=
  st hres (c1423 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c1425 : R {(18, true), (46, false), (74, true), (88, false)} :=
  st hres (c1424 R hF hres) (c1406 R hF hres) 32 (by decide)
lemma c1426 : R {(4, true), (46, false), (74, true), (88, false)} :=
  st hres (c1425 R hF hres) (c1386 R hF hres) 18 (by decide)
lemma c1427 : R {(3, true), (46, false), (74, true), (88, false)} :=
  st hres (c1426 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1428 : R {(4, true), (18, false), (46, true), (88, false)} :=
  st hres (c1384 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1429 : R {(4, true), (17, false), (46, true), (88, false)} :=
  st hres (c158 R hF hres) (c1428 R hF hres) 18 (by decide)
lemma c1430 : R {(3, true), (17, false), (46, true), (88, false)} :=
  st hres (c1429 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c1431 : R {(17, true), (18, false), (46, true), (88, false)} :=
  st hres (c1428 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c1432 : R {(18, true), (32, false), (46, true), (88, false)} :=
  st hres (c1404 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c1433 : R {(17, true), (32, false), (46, true), (88, false)} :=
  st hres (c1432 R hF hres) (c1431 R hF hres) 18 (by decide)
lemma c1434 : R {(17, true), (45, false), (46, true), (88, false)} :=
  st hres (c1288 R hF hres) (c1433 R hF hres) 32 (by decide)
lemma c1435 : R {(3, true), (45, false), (46, true), (88, false)} :=
  st hres (c1434 R hF hres) (c1430 R hF hres) 17 (by decide)
lemma c1436 : R {(3, true), (45, false), (74, true), (88, false)} :=
  st hres (c1435 R hF hres) (c1427 R hF hres) 46 (by decide)
lemma c1437 : R {(3, true), (45, false), (73, true), (88, false)} :=
  st hres (c1436 R hF hres) (c1339 R hF hres) 74 (by decide)
lemma c1438 : R {(3, true), (17, false), (45, true), (88, false)} :=
  st hres (c1430 R hF hres) (c1054 R hF hres) 46 (by decide)
lemma c1439 : R {(3, true), (17, false), (73, true), (88, false)} :=
  st hres (c1438 R hF hres) (c1437 R hF hres) 45 (by decide)
lemma c1440 : R {(3, true), (17, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1439 R hF hres) 88 (by decide)
lemma c1441 : R {(72, false), (73, true), (87, true)} :=
  st hres (c218 R hF hres) (c215 R hF hres) 86 (by decide)
lemma c1442 : R {(3, true), (17, false), (72, false), (73, true)} :=
  st hres (c1441 R hF hres) (c1440 R hF hres) 87 (by decide)
lemma c1443 : R {(16, false), (17, false), (72, false), (73, true)} :=
  st hres (c1442 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1444 : R {(16, false), (30, true), (72, false), (73, true)} :=
  st hres (c168 R hF hres) (c1443 R hF hres) 17 (by decide)
lemma c1445 : R {(16, false), (30, true), (72, false)} :=
  st hres (c1444 R hF hres) (c1338 R hF hres) 73 (by decide)
lemma c1446 : R {(16, false), (30, true), (58, false), (72, true)} :=
  st hres (c301 R hF hres) (c1190 R hF hres) 59 (by decide)
lemma c1447 : R {(16, false), (30, true), (58, false)} :=
  st hres (c1446 R hF hres) (c1445 R hF hres) 72 (by decide)
lemma c1448 : R {(16, false), (30, true), (44, false), (45, false)} :=
  st hres (c1051 R hF hres) (c53 R hF hres) 31 (by decide)
lemma c1449 : R {(16, false), (30, true), (44, false), (58, true)} :=
  st hres (c171 R hF hres) (c1448 R hF hres) 45 (by decide)
lemma c1450 : R {(16, false), (30, true), (44, false)} :=
  st hres (c1449 R hF hres) (c1447 R hF hres) 58 (by decide)
lemma c1451 : R {(15, false), (30, true), (44, false)} :=
  st hres (c222 R hF hres) (c1450 R hF hres) 16 (by decide)
lemma c1452 : R {(15, false), (29, true), (44, false)} :=
  st hres (c1451 R hF hres) (c52 R hF hres) 30 (by decide)
lemma c1453 : R {(15, false), (29, true), (43, false)} :=
  st hres (c225 R hF hres) (c1452 R hF hres) 44 (by decide)
lemma c1454 : R {(28, true), (29, true), (43, false)} :=
  st hres (c231 R hF hres) (c1453 R hF hres) 15 (by decide)
lemma c1455 : R {(28, true), (43, false), (56, false)} :=
  st hres (c1454 R hF hres) (c51 R hF hres) 29 (by decide)
lemma c1456 : R {(15, false), (30, false), (43, true), (44, false)} :=
  st hres (c52 R hF hres) (c385 R hF hres) 29 (by decide)
lemma c1457 : R {(15, false), (43, true), (44, false)} :=
  st hres (c1451 R hF hres) (c1456 R hF hres) 30 (by decide)
lemma c1458 : R {(44, true), (45, false), (59, false), (72, false)} :=
  st hres (c126 R hF hres) (c54 R hF hres) 58 (by decide)
lemma c1459 : R {(17, false), (30, false), (45, true), (59, false)} :=
  st hres (c1187 R hF hres) (c6 R hF hres) 3 (by decide)
lemma c1460 : R {(17, true), (18, false), (46, true), (60, false)} :=
  st hres (c1183 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c1461 : R {(19, true), (32, false), (46, true), (60, false)} :=
  st hres (c284 R hF hres) (c1180 R hF hres) 33 (by decide)
lemma c1462 : R {(18, true), (32, false), (46, true), (60, false)} :=
  st hres (c1461 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c1463 : R {(17, true), (32, false), (46, true), (60, false)} :=
  st hres (c1462 R hF hres) (c1460 R hF hres) 18 (by decide)
lemma c1464 : R {(17, true), (31, false), (46, true), (60, false)} :=
  st hres (c418 R hF hres) (c1463 R hF hres) 32 (by decide)
lemma c1465 : R {(17, true), (31, false), (45, true), (60, false)} :=
  st hres (c1464 R hF hres) (c240 R hF hres) 46 (by decide)
lemma c1466 : R {(17, true), (31, false), (45, true), (59, false)} :=
  st hres (c294 R hF hres) (c1465 R hF hres) 60 (by decide)
lemma c1467 : R {(30, false), (31, false), (45, true), (59, false)} :=
  st hres (c1466 R hF hres) (c1459 R hF hres) 17 (by decide)
lemma c1468 : R {(30, false), (44, true), (45, true), (59, false)} :=
  st hres (c427 R hF hres) (c1467 R hF hres) 31 (by decide)
lemma c1469 : R {(30, false), (44, true), (59, false), (72, false)} :=
  st hres (c1468 R hF hres) (c1458 R hF hres) 45 (by decide)
lemma c1470 : R {(17, false), (30, false), (59, true), (73, false)} :=
  st hres (c1335 R hF hres) (c6 R hF hres) 3 (by decide)
lemma c1471 : R {(17, true), (18, false), (60, true), (74, false)} :=
  st hres (c1257 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c1472 : R {(17, true), (46, false), (60, true), (74, false)} :=
  st hres (c1279 R hF hres) (c1471 R hF hres) 18 (by decide)
lemma c1473 : R {(17, true), (45, false), (60, true), (74, false)} :=
  st hres (c1289 R hF hres) (c1472 R hF hres) 46 (by decide)
lemma c1474 : R {(17, true), (45, false), (59, true), (74, false)} :=
  st hres (c1473 R hF hres) (c131 R hF hres) 60 (by decide)
lemma c1475 : R {(17, true), (31, false), (46, true), (74, false)} :=
  st hres (c418 R hF hres) (c1287 R hF hres) 32 (by decide)
lemma c1476 : R {(17, true), (31, false), (45, true), (74, false)} :=
  st hres (c1475 R hF hres) (c240 R hF hres) 46 (by decide)
lemma c1477 : R {(17, true), (31, false), (59, true), (74, false)} :=
  st hres (c1476 R hF hres) (c1474 R hF hres) 45 (by decide)
lemma c1478 : R {(17, true), (31, false), (59, true), (73, false)} :=
  st hres (c165 R hF hres) (c1477 R hF hres) 74 (by decide)
lemma c1479 : R {(30, false), (31, false), (59, true), (73, false)} :=
  st hres (c1478 R hF hres) (c1470 R hF hres) 17 (by decide)
lemma c1480 : R {(30, false), (44, true), (59, true), (73, false)} :=
  st hres (c427 R hF hres) (c1479 R hF hres) 31 (by decide)
lemma c1481 : R {(30, false), (44, true), (72, false), (73, false)} :=
  st hres (c1480 R hF hres) (c1469 R hF hres) 59 (by decide)
lemma c1482 : R {(17, false), (30, false), (72, false), (73, true)} :=
  st hres (c1442 R hF hres) (c6 R hF hres) 3 (by decide)
lemma c1483 : R {(17, true), (45, false), (73, true), (74, false)} :=
  st hres (c1473 R hF hres) (c175 R hF hres) 60 (by decide)
lemma c1484 : R {(17, true), (18, false), (74, true), (88, false)} :=
  st hres (c1386 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c1485 : R {(17, true), (46, false), (74, true), (88, false)} :=
  st hres (c1425 R hF hres) (c1484 R hF hres) 18 (by decide)
lemma c1486 : R {(17, true), (45, false), (74, true), (88, false)} :=
  st hres (c1434 R hF hres) (c1485 R hF hres) 46 (by decide)
lemma c1487 : R {(17, true), (45, false), (73, true), (88, false)} :=
  st hres (c1486 R hF hres) (c1483 R hF hres) 74 (by decide)
lemma c1488 : R {(17, true), (31, false), (46, true), (88, false)} :=
  st hres (c418 R hF hres) (c1433 R hF hres) 32 (by decide)
lemma c1489 : R {(17, true), (31, false), (45, true), (88, false)} :=
  st hres (c1488 R hF hres) (c240 R hF hres) 46 (by decide)
lemma c1490 : R {(17, true), (31, false), (73, true), (88, false)} :=
  st hres (c1489 R hF hres) (c1487 R hF hres) 45 (by decide)
lemma c1491 : R {(17, true), (31, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1490 R hF hres) 88 (by decide)
lemma c1492 : R {(17, true), (31, false), (72, false), (73, true)} :=
  st hres (c1441 R hF hres) (c1491 R hF hres) 87 (by decide)
lemma c1493 : R {(30, false), (31, false), (72, false), (73, true)} :=
  st hres (c1492 R hF hres) (c1482 R hF hres) 17 (by decide)
lemma c1494 : R {(30, false), (44, true), (72, false), (73, true)} :=
  st hres (c427 R hF hres) (c1493 R hF hres) 31 (by decide)
lemma c1495 : R {(30, false), (44, true), (72, false)} :=
  st hres (c1494 R hF hres) (c1481 R hF hres) 73 (by decide)
lemma c1496 : R {(30, false), (44, true), (58, false), (59, false)} :=
  st hres (c1468 R hF hres) (c54 R hF hres) 45 (by decide)
lemma c1497 : R {(30, false), (44, true), (58, false), (72, true)} :=
  st hres (c301 R hF hres) (c1496 R hF hres) 59 (by decide)
lemma c1498 : R {(30, false), (44, true), (58, false)} :=
  st hres (c1497 R hF hres) (c1495 R hF hres) 72 (by decide)
lemma c1499 : R {(15, false), (30, true), (58, false)} :=
  st hres (c222 R hF hres) (c1447 R hF hres) 16 (by decide)
lemma c1500 : R {(15, false), (44, true), (58, false)} :=
  st hres (c1499 R hF hres) (c1498 R hF hres) 30 (by decide)
lemma c1501 : R {(15, false), (43, true), (58, false)} :=
  st hres (c1500 R hF hres) (c1457 R hF hres) 44 (by decide)
lemma c1502 : R {(15, false), (43, true), (57, false)} :=
  st hres (c309 R hF hres) (c1501 R hF hres) 58 (by decide)
lemma c1503 : R {(28, true), (43, true), (57, false)} :=
  st hres (c231 R hF hres) (c1502 R hF hres) 15 (by decide)
lemma c1504 : R {(28, true), (56, false), (57, false)} :=
  st hres (c1503 R hF hres) (c1455 R hF hres) 43 (by decide)
lemma c1505 : R {(28, true), (57, false), (70, false)} :=
  st hres (c124 R hF hres) (c1504 R hF hres) 56 (by decide)
lemma c1506 : R {(15, false), (57, true), (58, false)} :=
  st hres (c1501 R hF hres) (c125 R hF hres) 43 (by decide)
lemma c1507 : R {(3, true), (45, false), (59, true), (73, false)} :=
  st hres (c165 R hF hres) (c1292 R hF hres) 74 (by decide)
lemma c1508 : R {(16, false), (45, false), (59, true), (73, false)} :=
  st hres (c1507 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1509 : R {(3, true), (45, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1437 R hF hres) 88 (by decide)
lemma c1510 : R {(3, true), (45, false), (72, false), (73, true)} :=
  st hres (c1441 R hF hres) (c1509 R hF hres) 87 (by decide)
lemma c1511 : R {(16, false), (45, false), (72, false), (73, true)} :=
  st hres (c1510 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1512 : R {(16, false), (45, false), (59, true), (72, false)} :=
  st hres (c1511 R hF hres) (c1508 R hF hres) 73 (by decide)
lemma c1513 : R {(16, false), (45, false), (58, true), (72, false)} :=
  st hres (c1512 R hF hres) (c126 R hF hres) 59 (by decide)
lemma c1514 : R {(16, false), (44, false), (58, true), (72, false)} :=
  st hres (c171 R hF hres) (c1513 R hF hres) 45 (by decide)
lemma c1515 : R {(16, false), (44, true), (45, false), (72, false)} :=
  st hres (c1512 R hF hres) (c1458 R hF hres) 59 (by decide)
lemma c1516 : R {(16, false), (17, false), (45, true), (73, false)} :=
  st hres (c1336 R hF hres) (c1188 R hF hres) 59 (by decide)
lemma c1517 : R {(16, false), (17, false), (45, true), (72, false)} :=
  st hres (c1443 R hF hres) (c1516 R hF hres) 73 (by decide)
lemma c1518 : R {(16, false), (17, false), (44, true), (72, false)} :=
  st hres (c1517 R hF hres) (c1515 R hF hres) 45 (by decide)
lemma c1519 : R {(17, true), (45, false), (59, true), (73, false)} :=
  st hres (c165 R hF hres) (c1474 R hF hres) 74 (by decide)
lemma c1520 : R {(17, true), (45, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1487 R hF hres) 88 (by decide)
lemma c1521 : R {(17, true), (45, false), (72, false), (73, true)} :=
  st hres (c1441 R hF hres) (c1520 R hF hres) 87 (by decide)
lemma c1522 : R {(17, true), (45, false), (59, true), (72, false)} :=
  st hres (c1521 R hF hres) (c1519 R hF hres) 73 (by decide)
lemma c1523 : R {(17, true), (44, true), (45, false), (72, false)} :=
  st hres (c1522 R hF hres) (c1458 R hF hres) 59 (by decide)
lemma c1524 : R {(17, true), (31, false), (45, true), (73, false)} :=
  st hres (c1478 R hF hres) (c1466 R hF hres) 59 (by decide)
lemma c1525 : R {(17, true), (31, false), (45, true), (72, false)} :=
  st hres (c1492 R hF hres) (c1524 R hF hres) 73 (by decide)
lemma c1526 : R {(17, true), (31, false), (44, true), (72, false)} :=
  st hres (c1525 R hF hres) (c1523 R hF hres) 45 (by decide)
lemma c1527 : R {(16, false), (17, true), (31, true), (44, true)} :=
  st hres (c168 R hF hres) (c427 R hF hres) 30 (by decide)
lemma c1528 : R {(16, false), (17, true), (44, true), (72, false)} :=
  st hres (c1527 R hF hres) (c1526 R hF hres) 31 (by decide)
lemma c1529 : R {(16, false), (44, true), (72, false)} :=
  st hres (c1528 R hF hres) (c1518 R hF hres) 17 (by decide)
lemma c1530 : R {(16, false), (58, true), (72, false)} :=
  st hres (c1529 R hF hres) (c1514 R hF hres) 44 (by decide)
lemma c1531 : R {(15, false), (58, true), (72, false)} :=
  st hres (c222 R hF hres) (c1530 R hF hres) 16 (by decide)
lemma c1532 : R {(15, false), (57, true), (72, false)} :=
  st hres (c1531 R hF hres) (c1506 R hF hres) 58 (by decide)
lemma c1533 : R {(15, false), (57, true), (71, false)} :=
  st hres (c228 R hF hres) (c1532 R hF hres) 72 (by decide)
lemma c1534 : R {(28, true), (57, true), (71, false)} :=
  st hres (c231 R hF hres) (c1533 R hF hres) 15 (by decide)
lemma c1535 : R {(28, true), (70, false), (71, false)} :=
  st hres (c1534 R hF hres) (c1505 R hF hres) 57 (by decide)
lemma c1536 : R {(28, true), (71, false), (85, false)} :=
  st hres (c338 R hF hres) (c1535 R hF hres) 70 (by decide)
lemma c1537 : R {(15, false), (71, true), (72, false)} :=
  st hres (c1532 R hF hres) (c237 R hF hres) 57 (by decide)
lemma c1538 : R {(17, false), (30, false), (73, true), (87, false)} :=
  st hres (c1440 R hF hres) (c6 R hF hres) 3 (by decide)
lemma c1539 : R {(17, false), (30, false), (72, true), (87, false)} :=
  st hres (c1538 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1540 : R {(47, true), (48, false), (76, true), (90, false)} :=
  st hres (c1270 R hF hres) (c245 R hF hres) 33 (by decide)
lemma c1541 : R {(47, true), (62, false), (76, true), (90, false)} :=
  st hres (c1350 R hF hres) (c1540 R hF hres) 48 (by decide)
lemma c1542 : R {(47, true), (61, false), (76, true), (90, false)} :=
  st hres (c189 R hF hres) (c1541 R hF hres) 62 (by decide)
lemma c1543 : R {(47, true), (61, false), (75, true), (90, false)} :=
  st hres (c1542 R hF hres) (c178 R hF hres) 76 (by decide)
lemma c1544 : R {(47, true), (61, false), (75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c1543 R hF hres) 90 (by decide)
lemma c1545 : R {(47, true), (61, false), (75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c1544 R hF hres) 89 (by decide)
lemma c1546 : R {(47, true), (61, false), (74, true), (88, false)} :=
  st hres (c1545 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c1547 : R {(47, true), (60, false), (74, true), (88, false)} :=
  st hres (c196 R hF hres) (c1546 R hF hres) 61 (by decide)
lemma c1548 : R {(46, true), (60, false), (74, true), (88, false)} :=
  st hres (c1547 R hF hres) (c244 R hF hres) 47 (by decide)
lemma c1549 : R {(32, true), (60, false), (74, true), (88, false)} :=
  st hres (c1548 R hF hres) (c1424 R hF hres) 46 (by decide)
lemma c1550 : R {(18, true), (60, false), (74, true), (88, false)} :=
  st hres (c1549 R hF hres) (c1406 R hF hres) 32 (by decide)
lemma c1551 : R {(17, true), (60, false), (74, true), (88, false)} :=
  st hres (c1550 R hF hres) (c1484 R hF hres) 18 (by decide)
lemma c1552 : R {(5, true), (18, false), (60, true), (88, false)} :=
  st hres (c1384 R hF hres) (c1371 R hF hres) 46 (by decide)
lemma c1553 : R {(4, true), (18, false), (60, true), (88, false)} :=
  st hres (c1552 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c1554 : R {(17, true), (18, false), (60, true), (88, false)} :=
  st hres (c1553 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c1555 : R {(19, true), (33, false), (61, true), (88, false)} :=
  st hres (c1380 R hF hres) (c1119 R hF hres) 75 (by decide)
lemma c1556 : R {(19, true), (33, false), (60, true), (88, false)} :=
  st hres (c1555 R hF hres) (c1399 R hF hres) 61 (by decide)
lemma c1557 : R {(32, false), (33, true), (47, true), (60, true)} :=
  st hres (c284 R hF hres) (c149 R hF hres) 46 (by decide)
lemma c1558 : R {(32, false), (33, true), (60, true), (88, false)} :=
  st hres (c1557 R hF hres) (c1421 R hF hres) 47 (by decide)
lemma c1559 : R {(19, true), (32, false), (60, true), (88, false)} :=
  st hres (c1558 R hF hres) (c1556 R hF hres) 33 (by decide)
lemma c1560 : R {(18, true), (32, false), (60, true), (88, false)} :=
  st hres (c1559 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c1561 : R {(32, true), (46, false), (60, true), (88, false)} :=
  st hres (c1422 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c1562 : R {(18, true), (46, false), (60, true), (88, false)} :=
  st hres (c1561 R hF hres) (c1560 R hF hres) 32 (by decide)
lemma c1563 : R {(17, true), (46, false), (60, true), (88, false)} :=
  st hres (c1562 R hF hres) (c1554 R hF hres) 18 (by decide)
lemma c1564 : R {(17, true), (45, false), (60, true), (88, false)} :=
  st hres (c1434 R hF hres) (c1563 R hF hres) 46 (by decide)
lemma c1565 : R {(17, true), (59, false), (60, true), (88, false)} :=
  st hres (c294 R hF hres) (c1564 R hF hres) 45 (by decide)
lemma c1566 : R {(17, true), (59, false), (74, true), (88, false)} :=
  st hres (c1565 R hF hres) (c1551 R hF hres) 60 (by decide)
lemma c1567 : R {(17, true), (59, false), (73, true), (88, false)} :=
  st hres (c1566 R hF hres) (c174 R hF hres) 74 (by decide)
lemma c1568 : R {(17, true), (59, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1567 R hF hres) 88 (by decide)
lemma c1569 : R {(17, true), (59, false), (72, true), (87, false)} :=
  st hres (c1568 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1570 : R {(17, true), (58, false), (72, true), (87, false)} :=
  st hres (c301 R hF hres) (c1569 R hF hres) 59 (by decide)
lemma c1571 : R {(30, false), (58, false), (72, true), (87, false)} :=
  st hres (c1570 R hF hres) (c1539 R hF hres) 17 (by decide)
lemma c1572 : R {(30, false), (59, false), (73, true), (87, false)} :=
  st hres (c1568 R hF hres) (c1538 R hF hres) 17 (by decide)
lemma c1573 : R {(30, false), (58, true), (59, false), (87, false)} :=
  st hres (c1572 R hF hres) (c130 R hF hres) 73 (by decide)
lemma c1574 : R {(30, false), (45, false), (59, true), (73, false)} :=
  st hres (c1519 R hF hres) (c1470 R hF hres) 17 (by decide)
lemma c1575 : R {(30, false), (45, false), (73, true), (87, false)} :=
  st hres (c1520 R hF hres) (c1538 R hF hres) 17 (by decide)
lemma c1576 : R {(30, false), (45, false), (59, true), (87, false)} :=
  st hres (c1575 R hF hres) (c1574 R hF hres) 73 (by decide)
lemma c1577 : R {(30, false), (45, false), (58, true), (87, false)} :=
  st hres (c1576 R hF hres) (c1573 R hF hres) 59 (by decide)
lemma c1578 : R {(30, false), (31, false), (45, true), (73, false)} :=
  st hres (c1479 R hF hres) (c1467 R hF hres) 59 (by decide)
lemma c1579 : R {(30, false), (31, false), (73, true), (87, false)} :=
  st hres (c1491 R hF hres) (c1538 R hF hres) 17 (by decide)
lemma c1580 : R {(30, false), (31, false), (45, true), (87, false)} :=
  st hres (c1579 R hF hres) (c1578 R hF hres) 73 (by decide)
lemma c1581 : R {(30, false), (31, true), (45, true), (58, true)} :=
  st hres (c427 R hF hres) (c171 R hF hres) 44 (by decide)
lemma c1582 : R {(30, false), (45, true), (58, true), (87, false)} :=
  st hres (c1581 R hF hres) (c1580 R hF hres) 31 (by decide)
lemma c1583 : R {(30, false), (58, true), (87, false)} :=
  st hres (c1582 R hF hres) (c1577 R hF hres) 45 (by decide)
lemma c1584 : R {(30, false), (72, true), (87, false)} :=
  st hres (c1583 R hF hres) (c1571 R hF hres) 58 (by decide)
lemma c1585 : R {(30, false), (72, true), (86, false)} :=
  st hres (c215 R hF hres) (c1584 R hF hres) 87 (by decide)
lemma c1586 : R {(16, false), (17, false), (73, true), (87, false)} :=
  st hres (c1440 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c1587 : R {(16, false), (17, false), (72, true), (87, false)} :=
  st hres (c1586 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1588 : R {(16, false), (30, true), (72, true), (87, false)} :=
  st hres (c168 R hF hres) (c1587 R hF hres) 17 (by decide)
lemma c1589 : R {(16, false), (30, true), (87, false)} :=
  st hres (c1588 R hF hres) (c1445 R hF hres) 72 (by decide)
lemma c1590 : R {(16, false), (30, true), (86, false)} :=
  st hres (c215 R hF hres) (c1589 R hF hres) 87 (by decide)
lemma c1591 : R {(15, false), (30, true), (86, false)} :=
  st hres (c222 R hF hres) (c1590 R hF hres) 16 (by decide)
lemma c1592 : R {(15, false), (72, true), (86, false)} :=
  st hres (c1591 R hF hres) (c1585 R hF hres) 30 (by decide)
lemma c1593 : R {(15, false), (71, true), (86, false)} :=
  st hres (c1592 R hF hres) (c1537 R hF hres) 72 (by decide)
lemma c1594 : R {(15, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c1593 R hF hres) 86 (by decide)
lemma c1595 : R {(15, false), (28, true), (85, false)} :=
  st hres (c1594 R hF hres) (c1536 R hF hres) 71 (by decide)
lemma c1596 : R {(28, true), (85, false)} :=
  st hres (c231 R hF hres) (c1595 R hF hres) 15 (by decide)
lemma c1597 : R {(28, true), (84, false)} :=
  st hres (c319 R hF hres) (c1596 R hF hres) 85 (by decide)
lemma c1598 : R {(41, true), (84, false)} :=
  st hres (c1597 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c1599 : R {(28, true), (70, false), (84, true)} :=
  st hres (c320 R hF hres) (c1535 R hF hres) 71 (by decide)
lemma c1600 : R {(41, true), (70, false), (84, true)} :=
  st hres (c1599 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c1601 : R {(28, true), (56, false), (70, true)} :=
  st hres (c346 R hF hres) (c1504 R hF hres) 57 (by decide)
lemma c1602 : R {(41, true), (56, false), (70, true)} :=
  st hres (c1601 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c1603 : R {(28, true), (42, false), (43, false)} :=
  st hres (c1454 R hF hres) (c49 R hF hres) 29 (by decide)
lemma c1604 : R {(28, true), (42, false), (56, true)} :=
  st hres (c234 R hF hres) (c1603 R hF hres) 43 (by decide)
lemma c1605 : R {(41, true), (42, false), (56, true)} :=
  st hres (c1604 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c1606 : R {(41, true), (42, true), (56, true), (69, false)} :=
  st hres (c448 R hF hres) (c328 R hF hres) 55 (by decide)
lemma c1607 : R {(41, true), (56, true), (69, false)} :=
  st hres (c1606 R hF hres) (c1605 R hF hres) 42 (by decide)
lemma c1608 : R {(41, true), (69, false), (70, true)} :=
  st hres (c1607 R hF hres) (c1602 R hF hres) 56 (by decide)
lemma c1609 : R {(41, true), (70, true), (83, false)} :=
  st hres (c331 R hF hres) (c1608 R hF hres) 69 (by decide)
lemma c1610 : R {(41, true), (83, false), (84, true)} :=
  st hres (c1609 R hF hres) (c1600 R hF hres) 70 (by decide)
lemma c1611 : R {(41, true), (84, true), (97, false)} :=
  st hres (c353 R hF hres) (c1610 R hF hres) 83 (by decide)
lemma c1612 : R {(41, true), (97, false)} :=
  st hres (c1611 R hF hres) (c1598 R hF hres) 84 (by decide)
lemma c1613 : R {(83, false), (84, false), (97, true)} := hF _ (by decide)
lemma c1614 : R {(41, true), (83, false), (97, true)} :=
  st hres (c1610 R hF hres) (c1613 R hF hres) 84 (by decide)
lemma c1615 : R {(41, true), (82, false), (97, true)} :=
  st hres (c358 R hF hres) (c1614 R hF hres) 83 (by decide)
lemma c1616 : R {(96, true), (97, false)} := hF _ (by decide)
lemma c1617 : R {(82, true), (83, false), (97, false)} :=
  st hres (c1616 R hF hres) (c375 R hF hres) 96 (by decide)
lemma c1618 : R {(28, true), (29, true), (56, false), (70, true), (85, false)} :=
  st hres (c346 R hF hres) (c344 R hF hres) 57 (by decide)
lemma c1619 : R {(28, true), (43, false), (56, false), (70, true), (85, false)} :=
  st hres (c1618 R hF hres) (c51 R hF hres) 29 (by decide)
lemma c1620 : R {(16, false), (30, true), (44, false), (72, true), (86, false)} :=
  st hres (c216 R hF hres) (c304 R hF hres) 58 (by decide)
lemma c1621 : R {(15, false), (30, true), (44, false), (72, true), (86, false)} :=
  st hres (c222 R hF hres) (c1620 R hF hres) 16 (by decide)
lemma c1622 : R {(15, false), (43, true), (44, false), (72, true), (86, false)} :=
  st hres (c1621 R hF hres) (c1456 R hF hres) 30 (by decide)
lemma c1623 : R {(15, false), (44, true), (58, false), (72, true), (86, false)} :=
  st hres (c305 R hF hres) (c430 R hF hres) 30 (by decide)
lemma c1624 : R {(15, false), (43, true), (58, false), (72, true), (86, false)} :=
  st hres (c1623 R hF hres) (c1622 R hF hres) 44 (by decide)
lemma c1625 : R {(15, false), (43, true), (57, false), (72, true), (86, false)} :=
  st hres (c309 R hF hres) (c1624 R hF hres) 58 (by decide)
lemma c1626 : R {(15, false), (43, true), (57, false), (71, true), (86, false)} :=
  st hres (c1625 R hF hres) (c237 R hF hres) 72 (by decide)
lemma c1627 : R {(15, false), (43, true), (57, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c1626 R hF hres) 86 (by decide)
lemma c1628 : R {(15, false), (43, true), (57, false), (70, true), (85, false)} :=
  st hres (c1627 R hF hres) (c338 R hF hres) 71 (by decide)
lemma c1629 : R {(28, true), (43, true), (57, false), (70, true), (85, false)} :=
  st hres (c231 R hF hres) (c1628 R hF hres) 15 (by decide)
lemma c1630 : R {(28, true), (56, false), (57, false), (70, true), (85, false)} :=
  st hres (c1629 R hF hres) (c1619 R hF hres) 43 (by decide)
lemma c1631 : R {(28, true), (56, false), (70, true), (85, false)} :=
  st hres (c346 R hF hres) (c1630 R hF hres) 57 (by decide)
lemma c1632 : R {(28, true), (56, false), (70, true), (84, false)} :=
  st hres (c319 R hF hres) (c1631 R hF hres) 85 (by decide)
lemma c1633 : R {(41, true), (56, false), (70, true), (84, false)} :=
  st hres (c1632 R hF hres) (c48 R hF hres) 28 (by decide)
lemma c1634 : R {(41, true), (56, true), (69, false), (70, true), (84, false)} :=
  st hres (c1606 R hF hres) (c351 R hF hres) 42 (by decide)
lemma c1635 : R {(41, true), (69, false), (70, true), (84, false)} :=
  st hres (c1634 R hF hres) (c1633 R hF hres) 56 (by decide)
lemma c1636 : R {(41, true), (69, false), (83, true), (84, false)} :=
  st hres (c1635 R hF hres) (c333 R hF hres) 70 (by decide)
lemma c1637 : R {(41, true), (69, false), (83, true), (97, false)} :=
  st hres (c353 R hF hres) (c1636 R hF hres) 84 (by decide)
lemma c1638 : R {(41, true), (69, false), (82, true), (97, false)} :=
  st hres (c1637 R hF hres) (c1617 R hF hres) 83 (by decide)
lemma c1639 : R {(69, false), (70, false), (84, false), (97, true)} :=
  st hres (c333 R hF hres) (c1613 R hF hres) 83 (by decide)
lemma c1640 : R {(41, true), (69, false), (84, false), (97, true)} :=
  st hres (c1635 R hF hres) (c1639 R hF hres) 70 (by decide)
lemma c1641 : R {(41, true), (69, false), (84, true)} :=
  st hres (c1608 R hF hres) (c1600 R hF hres) 70 (by decide)
lemma c1642 : R {(41, true), (69, false), (97, true)} :=
  st hres (c1641 R hF hres) (c1640 R hF hres) 84 (by decide)
lemma c1643 : R {(41, true), (69, false), (82, true)} :=
  st hres (c1642 R hF hres) (c1638 R hF hres) 97 (by decide)
lemma c1644 : R {(41, true), (68, false), (82, true)} :=
  st hres (c379 R hF hres) (c1643 R hF hres) 69 (by decide)
lemma c1645 : R {(41, true), (68, false), (97, true)} :=
  st hres (c1644 R hF hres) (c1615 R hF hres) 82 (by decide)
lemma c1646 : R {(68, true), (69, false), (83, false), (97, false)} :=
  st hres (c1617 R hF hres) (c122 R hF hres) 82 (by decide)
lemma c1647 : R {(41, true), (55, false), (68, true), (69, false), (97, false)} :=
  st hres (c376 R hF hres) (c1646 R hF hres) 83 (by decide)
lemma c1648 : R {(41, true), (55, false), (68, true), (97, false)} :=
  st hres (c462 R hF hres) (c1647 R hF hres) 69 (by decide)
lemma c1649 : R {(55, false), (56, false), (70, false), (84, false), (97, true)} :=
  st hres (c334 R hF hres) (c1613 R hF hres) 83 (by decide)
lemma c1650 : R {(41, true), (55, false), (56, false), (84, false), (97, true)} :=
  st hres (c352 R hF hres) (c1649 R hF hres) 70 (by decide)
lemma c1651 : R {(41, true), (55, false), (56, true), (84, false)} :=
  st hres (c352 R hF hres) (c329 R hF hres) 70 (by decide)
lemma c1652 : R {(41, true), (55, false), (84, false), (97, true)} :=
  st hres (c1651 R hF hres) (c1650 R hF hres) 56 (by decide)
lemma c1653 : R {(41, true), (55, false), (56, true)} :=
  st hres (c328 R hF hres) (c1605 R hF hres) 42 (by decide)
lemma c1654 : R {(41, true), (55, false), (70, true)} :=
  st hres (c1653 R hF hres) (c1602 R hF hres) 56 (by decide)
lemma c1655 : R {(41, true), (55, false), (84, true)} :=
  st hres (c1654 R hF hres) (c1600 R hF hres) 70 (by decide)
lemma c1656 : R {(41, true), (55, false), (97, true)} :=
  st hres (c1655 R hF hres) (c1652 R hF hres) 84 (by decide)
lemma c1657 : R {(41, true), (55, false), (68, true)} :=
  st hres (c1656 R hF hres) (c1648 R hF hres) 97 (by decide)
lemma c1658 : R {(41, true), (54, false), (68, true)} :=
  st hres (c362 R hF hres) (c1657 R hF hres) 55 (by decide)
lemma c1659 : R {(41, true), (54, false), (97, true)} :=
  st hres (c1658 R hF hres) (c1645 R hF hres) 68 (by decide)
lemma c1660 : R {(41, true), (54, false)} :=
  st hres (c1659 R hF hres) (c1612 R hF hres) 97 (by decide)
lemma c1661 : R {(40, true), (54, false)} :=
  st hres (c1660 R hF hres) (c46 R hF hres) 41 (by decide)
lemma c1662 : R {(39, true), (54, false)} :=
  st hres (c1661 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c1663 : R {(28, true), (70, false), (85, true)} :=
  st hres (c321 R hF hres) (c1535 R hF hres) 71 (by decide)
lemma c1664 : R {(28, true), (42, false), (70, true)} :=
  st hres (c1604 R hF hres) (c1601 R hF hres) 56 (by decide)
lemma c1665 : R {(28, true), (42, false), (85, true)} :=
  st hres (c1664 R hF hres) (c1663 R hF hres) 70 (by decide)
lemma c1666 : R {(28, true), (42, false)} :=
  st hres (c1665 R hF hres) (c1596 R hF hres) 85 (by decide)
lemma c1667 : R {(42, false), (55, true)} :=
  st hres (c1666 R hF hres) (c383 R hF hres) 28 (by decide)
lemma c1668 : R {(42, true), (43, false), (57, false), (70, false)} :=
  st hres (c124 R hF hres) (c50 R hF hres) 56 (by decide)
lemma c1669 : R {(29, false), (30, true), (58, false)} :=
  st hres (c432 R hF hres) (c1447 R hF hres) 16 (by decide)
lemma c1670 : R {(29, false), (44, true), (58, false)} :=
  st hres (c1669 R hF hres) (c1498 R hF hres) 30 (by decide)
lemma c1671 : R {(29, false), (43, true), (58, false)} :=
  st hres (c1670 R hF hres) (c385 R hF hres) 44 (by decide)
lemma c1672 : R {(29, false), (43, true), (57, false)} :=
  st hres (c309 R hF hres) (c1671 R hF hres) 58 (by decide)
lemma c1673 : R {(15, false), (29, true), (57, false)} :=
  st hres (c1502 R hF hres) (c1453 R hF hres) 43 (by decide)
lemma c1674 : R {(29, true), (42, true), (57, false)} :=
  st hres (c441 R hF hres) (c1673 R hF hres) 15 (by decide)
lemma c1675 : R {(42, true), (43, true), (57, false)} :=
  st hres (c1674 R hF hres) (c1672 R hF hres) 29 (by decide)
lemma c1676 : R {(42, true), (57, false), (70, false)} :=
  st hres (c1675 R hF hres) (c1668 R hF hres) 43 (by decide)
lemma c1677 : R {(29, false), (44, false), (57, true), (58, false)} :=
  st hres (c385 R hF hres) (c125 R hF hres) 43 (by decide)
lemma c1678 : R {(29, false), (57, true), (58, false)} :=
  st hres (c1670 R hF hres) (c1677 R hF hres) 44 (by decide)
lemma c1679 : R {(17, false), (30, false), (59, true), (72, false)} :=
  st hres (c1482 R hF hres) (c1470 R hF hres) 73 (by decide)
lemma c1680 : R {(17, false), (30, false), (58, true), (72, false)} :=
  st hres (c1679 R hF hres) (c126 R hF hres) 59 (by decide)
lemma c1681 : R {(17, true), (45, false), (58, true), (72, false)} :=
  st hres (c1522 R hF hres) (c126 R hF hres) 59 (by decide)
lemma c1682 : R {(17, true), (44, false), (58, true), (72, false)} :=
  st hres (c171 R hF hres) (c1681 R hF hres) 45 (by decide)
lemma c1683 : R {(17, true), (30, false), (44, true), (72, false)} :=
  st hres (c427 R hF hres) (c1526 R hF hres) 31 (by decide)
lemma c1684 : R {(17, true), (30, false), (58, true), (72, false)} :=
  st hres (c1683 R hF hres) (c1682 R hF hres) 44 (by decide)
lemma c1685 : R {(30, false), (58, true), (72, false)} :=
  st hres (c1684 R hF hres) (c1680 R hF hres) 17 (by decide)
lemma c1686 : R {(29, false), (30, true), (72, false)} :=
  st hres (c432 R hF hres) (c1445 R hF hres) 16 (by decide)
lemma c1687 : R {(29, false), (58, true), (72, false)} :=
  st hres (c1686 R hF hres) (c1685 R hF hres) 30 (by decide)
lemma c1688 : R {(29, false), (57, true), (72, false)} :=
  st hres (c1687 R hF hres) (c1678 R hF hres) 58 (by decide)
lemma c1689 : R {(29, false), (57, true), (71, false)} :=
  st hres (c228 R hF hres) (c1688 R hF hres) 72 (by decide)
lemma c1690 : R {(15, false), (29, true), (71, false)} :=
  st hres (c1533 R hF hres) (c1673 R hF hres) 57 (by decide)
lemma c1691 : R {(29, true), (42, true), (71, false)} :=
  st hres (c441 R hF hres) (c1690 R hF hres) 15 (by decide)
lemma c1692 : R {(42, true), (57, true), (71, false)} :=
  st hres (c1691 R hF hres) (c1689 R hF hres) 29 (by decide)
lemma c1693 : R {(42, true), (70, false), (71, false)} :=
  st hres (c1692 R hF hres) (c1676 R hF hres) 57 (by decide)
lemma c1694 : R {(42, true), (71, false), (85, false)} :=
  st hres (c338 R hF hres) (c1693 R hF hres) 70 (by decide)
lemma c1695 : R {(29, false), (71, true), (72, false)} :=
  st hres (c1688 R hF hres) (c237 R hF hres) 57 (by decide)
lemma c1696 : R {(29, false), (30, true), (86, false)} :=
  st hres (c432 R hF hres) (c1590 R hF hres) 16 (by decide)
lemma c1697 : R {(29, false), (72, true), (86, false)} :=
  st hres (c1696 R hF hres) (c1585 R hF hres) 30 (by decide)
lemma c1698 : R {(29, false), (71, true), (86, false)} :=
  st hres (c1697 R hF hres) (c1695 R hF hres) 72 (by decide)
lemma c1699 : R {(29, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c1698 R hF hres) 86 (by decide)
lemma c1700 : R {(15, false), (29, true), (85, false)} :=
  st hres (c1594 R hF hres) (c1690 R hF hres) 71 (by decide)
lemma c1701 : R {(29, true), (42, true), (85, false)} :=
  st hres (c441 R hF hres) (c1700 R hF hres) 15 (by decide)
lemma c1702 : R {(42, true), (71, true), (85, false)} :=
  st hres (c1701 R hF hres) (c1699 R hF hres) 29 (by decide)
lemma c1703 : R {(42, true), (85, false)} :=
  st hres (c1702 R hF hres) (c1694 R hF hres) 71 (by decide)
lemma c1704 : R {(42, true), (70, false), (85, true)} :=
  st hres (c321 R hF hres) (c1693 R hF hres) 71 (by decide)
lemma c1705 : R {(42, true), (70, false)} :=
  st hres (c1704 R hF hres) (c1703 R hF hres) 85 (by decide)
lemma c1706 : R {(55, true), (70, false)} :=
  st hres (c1705 R hF hres) (c1667 R hF hres) 42 (by decide)
lemma c1707 : R {(42, false), (55, true), (70, true)} :=
  st hres (c1664 R hF hres) (c383 R hF hres) 28 (by decide)
lemma c1708 : R {(42, true), (56, false), (57, false)} :=
  st hres (c1675 R hF hres) (c50 R hF hres) 43 (by decide)
lemma c1709 : R {(42, true), (56, false), (70, true)} :=
  st hres (c346 R hF hres) (c1708 R hF hres) 57 (by decide)
lemma c1710 : R {(55, true), (56, false), (70, true)} :=
  st hres (c1709 R hF hres) (c1707 R hF hres) 42 (by decide)
lemma c1711 : R {(55, true), (56, true), (70, true), (83, false)} :=
  st hres (c331 R hF hres) (c448 R hF hres) 69 (by decide)
lemma c1712 : R {(55, true), (70, true), (83, false)} :=
  st hres (c1711 R hF hres) (c1710 R hF hres) 56 (by decide)
lemma c1713 : R {(55, true), (83, false)} :=
  st hres (c1712 R hF hres) (c1706 R hF hres) 70 (by decide)
lemma c1714 : R {(42, true), (84, false)} :=
  st hres (c319 R hF hres) (c1703 R hF hres) 85 (by decide)
lemma c1715 : R {(55, true), (84, false)} :=
  st hres (c1714 R hF hres) (c1667 R hF hres) 42 (by decide)
lemma c1716 : R {(55, true), (83, true), (97, false)} :=
  st hres (c353 R hF hres) (c1715 R hF hres) 84 (by decide)
lemma c1717 : R {(55, true), (97, false)} :=
  st hres (c1716 R hF hres) (c1713 R hF hres) 83 (by decide)
lemma c1718 : R {(55, true), (96, false)} :=
  st hres (c356 R hF hres) (c1717 R hF hres) 97 (by decide)
lemma c1719 : R {(55, true), (82, false), (96, true)} :=
  st hres (c357 R hF hres) (c1713 R hF hres) 83 (by decide)
lemma c1720 : R {(55, true), (82, false)} :=
  st hres (c1719 R hF hres) (c1718 R hF hres) 96 (by decide)
lemma c1721 : R {(55, true), (69, false), (70, true)} :=
  st hres (c448 R hF hres) (c1710 R hF hres) 56 (by decide)
lemma c1722 : R {(55, true), (69, false)} :=
  st hres (c1721 R hF hres) (c1706 R hF hres) 70 (by decide)
lemma c1723 : R {(55, true), (68, false), (82, true)} :=
  st hres (c379 R hF hres) (c1722 R hF hres) 69 (by decide)
lemma c1724 : R {(55, true), (68, false)} :=
  st hres (c1723 R hF hres) (c1720 R hF hres) 82 (by decide)
lemma c1725 : R {(54, true), (68, false)} :=
  st hres (c1724 R hF hres) (c373 R hF hres) 55 (by decide)
lemma c1726 : R {(39, true), (68, false)} :=
  st hres (c1725 R hF hres) (c1662 R hF hres) 54 (by decide)
lemma c1727 : R {(40, true), (54, false), (68, true)} :=
  st hres (c1658 R hF hres) (c46 R hF hres) 41 (by decide)
lemma c1728 : R {(39, true), (54, false), (68, true)} :=
  st hres (c1727 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c1729 : R {(39, true), (67, false), (68, true)} :=
  st hres (c525 R hF hres) (c1728 R hF hres) 54 (by decide)
lemma c1730 : R {(39, true), (67, false)} :=
  st hres (c1729 R hF hres) (c1726 R hF hres) 68 (by decide)
lemma c1731 : R {(10, true), (52, false), (67, false)} :=
  st hres (c1730 R hF hres) (c43 R hF hres) 39 (by decide)
lemma c1732 : R {(52, true), (53, false), (67, false), (80, false)} :=
  st hres (c120 R hF hres) (c509 R hF hres) 66 (by decide)
lemma c1733 : R {(40, false), (53, true), (54, false)} :=
  st hres (c45 R hF hres) (c493 R hF hres) 39 (by decide)
lemma c1734 : R {(53, true), (54, false)} :=
  st hres (c1661 R hF hres) (c1733 R hF hres) 40 (by decide)
lemma c1735 : R {(53, true), (68, false)} :=
  st hres (c1725 R hF hres) (c1734 R hF hres) 54 (by decide)
lemma c1736 : R {(53, true), (67, false)} :=
  st hres (c497 R hF hres) (c1735 R hF hres) 68 (by decide)
lemma c1737 : R {(52, true), (67, false), (80, false)} :=
  st hres (c1736 R hF hres) (c1732 R hF hres) 53 (by decide)
lemma c1738 : R {(10, true), (67, false), (80, false)} :=
  st hres (c1737 R hF hres) (c1731 R hF hres) 52 (by decide)
lemma c1739 : R {(40, false), (54, false), (67, true), (68, false)} :=
  st hres (c1733 R hF hres) (c121 R hF hres) 53 (by decide)
lemma c1740 : R {(54, false), (67, true), (68, false)} :=
  st hres (c1661 R hF hres) (c1739 R hF hres) 40 (by decide)
lemma c1741 : R {(67, true), (68, false)} :=
  st hres (c1725 R hF hres) (c1740 R hF hres) 54 (by decide)
lemma c1742 : R {(28, false), (42, false), (56, false), (69, true)} :=
  st hres (c383 R hF hres) (c123 R hF hres) 55 (by decide)
lemma c1743 : R {(28, true), (56, false), (85, true)} :=
  st hres (c1601 R hF hres) (c1663 R hF hres) 70 (by decide)
lemma c1744 : R {(28, true), (56, false)} :=
  st hres (c1743 R hF hres) (c1596 R hF hres) 85 (by decide)
lemma c1745 : R {(42, false), (56, false), (69, true)} :=
  st hres (c1744 R hF hres) (c1742 R hF hres) 28 (by decide)
lemma c1746 : R {(42, true), (56, false)} :=
  st hres (c1709 R hF hres) (c1705 R hF hres) 70 (by decide)
lemma c1747 : R {(56, false), (69, true)} :=
  st hres (c1746 R hF hres) (c1745 R hF hres) 42 (by decide)
lemma c1748 : R {(17, true), (32, false), (60, true), (74, false)} :=
  st hres (c1262 R hF hres) (c1471 R hF hres) 18 (by decide)
lemma c1749 : R {(31, true), (32, false), (60, true), (74, false)} :=
  st hres (c1748 R hF hres) (c56 R hF hres) 17 (by decide)
lemma c1750 : R {(31, true), (46, false), (60, true), (74, false)} :=
  st hres (c1278 R hF hres) (c1749 R hF hres) 32 (by decide)
lemma c1751 : R {(31, true), (45, false), (60, true), (74, false)} :=
  st hres (c162 R hF hres) (c1750 R hF hres) 46 (by decide)
lemma c1752 : R {(31, true), (45, false), (59, true), (74, false)} :=
  st hres (c1751 R hF hres) (c131 R hF hres) 60 (by decide)
lemma c1753 : R {(31, true), (45, false), (59, true), (73, false)} :=
  st hres (c165 R hF hres) (c1752 R hF hres) 74 (by decide)
lemma c1754 : R {(31, true), (45, false), (73, true), (74, false)} :=
  st hres (c1751 R hF hres) (c175 R hF hres) 60 (by decide)
lemma c1755 : R {(17, true), (32, false), (74, true), (88, false)} :=
  st hres (c1406 R hF hres) (c1484 R hF hres) 18 (by decide)
lemma c1756 : R {(31, true), (32, false), (74, true), (88, false)} :=
  st hres (c1755 R hF hres) (c56 R hF hres) 17 (by decide)
lemma c1757 : R {(31, true), (46, false), (74, true), (88, false)} :=
  st hres (c1424 R hF hres) (c1756 R hF hres) 32 (by decide)
lemma c1758 : R {(31, true), (45, false), (74, true), (88, false)} :=
  st hres (c162 R hF hres) (c1757 R hF hres) 46 (by decide)
lemma c1759 : R {(31, true), (45, false), (73, true), (88, false)} :=
  st hres (c1758 R hF hres) (c1754 R hF hres) 74 (by decide)
lemma c1760 : R {(31, true), (45, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1759 R hF hres) 88 (by decide)
lemma c1761 : R {(31, true), (45, false), (72, false), (73, true)} :=
  st hres (c1441 R hF hres) (c1760 R hF hres) 87 (by decide)
lemma c1762 : R {(31, true), (45, false), (59, true), (72, false)} :=
  st hres (c1761 R hF hres) (c1753 R hF hres) 73 (by decide)
lemma c1763 : R {(31, true), (45, false), (58, true), (72, false)} :=
  st hres (c1762 R hF hres) (c126 R hF hres) 59 (by decide)
lemma c1764 : R {(31, true), (44, false), (58, true), (72, false)} :=
  st hres (c171 R hF hres) (c1763 R hF hres) 45 (by decide)
lemma c1765 : R {(30, true), (44, false), (58, true), (72, false)} :=
  st hres (c1764 R hF hres) (c53 R hF hres) 31 (by decide)
lemma c1766 : R {(44, false), (58, true), (72, false)} :=
  st hres (c1765 R hF hres) (c1685 R hF hres) 30 (by decide)
lemma c1767 : R {(29, false), (44, true), (72, false)} :=
  st hres (c1686 R hF hres) (c1495 R hF hres) 30 (by decide)
lemma c1768 : R {(43, false), (44, true), (72, false)} :=
  st hres (c225 R hF hres) (c1767 R hF hres) 29 (by decide)
lemma c1769 : R {(43, false), (58, true), (72, false)} :=
  st hres (c1768 R hF hres) (c1766 R hF hres) 44 (by decide)
lemma c1770 : R {(43, false), (57, true), (72, false)} :=
  st hres (c1769 R hF hres) (c125 R hF hres) 58 (by decide)
lemma c1771 : R {(43, false), (57, true), (71, false)} :=
  st hres (c228 R hF hres) (c1770 R hF hres) 72 (by decide)
lemma c1772 : R {(31, false), (44, false), (73, true), (87, false)} :=
  st hres (c53 R hF hres) (c1579 R hF hres) 30 (by decide)
lemma c1773 : R {(31, false), (44, false), (72, true), (87, false)} :=
  st hres (c1772 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1774 : R {(31, true), (60, false), (74, true), (88, false)} :=
  st hres (c1549 R hF hres) (c1756 R hF hres) 32 (by decide)
lemma c1775 : R {(17, true), (32, false), (60, true), (88, false)} :=
  st hres (c1560 R hF hres) (c1554 R hF hres) 18 (by decide)
lemma c1776 : R {(31, true), (32, false), (60, true), (88, false)} :=
  st hres (c1775 R hF hres) (c56 R hF hres) 17 (by decide)
lemma c1777 : R {(31, true), (46, false), (60, true), (88, false)} :=
  st hres (c1561 R hF hres) (c1776 R hF hres) 32 (by decide)
lemma c1778 : R {(31, true), (46, true), (59, false), (60, true)} :=
  st hres (c294 R hF hres) (c162 R hF hres) 45 (by decide)
lemma c1779 : R {(31, true), (59, false), (60, true), (88, false)} :=
  st hres (c1778 R hF hres) (c1777 R hF hres) 46 (by decide)
lemma c1780 : R {(31, true), (59, false), (74, true), (88, false)} :=
  st hres (c1779 R hF hres) (c1774 R hF hres) 60 (by decide)
lemma c1781 : R {(31, true), (59, false), (73, true), (88, false)} :=
  st hres (c1780 R hF hres) (c174 R hF hres) 74 (by decide)
lemma c1782 : R {(31, true), (59, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1781 R hF hres) 88 (by decide)
lemma c1783 : R {(31, true), (59, false), (72, true), (87, false)} :=
  st hres (c1782 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1784 : R {(31, true), (58, false), (72, true), (87, false)} :=
  st hres (c301 R hF hres) (c1783 R hF hres) 59 (by decide)
lemma c1785 : R {(31, true), (58, true), (59, false), (87, false)} :=
  st hres (c1782 R hF hres) (c130 R hF hres) 73 (by decide)
lemma c1786 : R {(31, true), (45, false), (59, true), (87, false)} :=
  st hres (c1760 R hF hres) (c1753 R hF hres) 73 (by decide)
lemma c1787 : R {(31, true), (45, false), (58, true), (87, false)} :=
  st hres (c1786 R hF hres) (c1785 R hF hres) 59 (by decide)
lemma c1788 : R {(31, true), (44, false), (58, true), (87, false)} :=
  st hres (c171 R hF hres) (c1787 R hF hres) 45 (by decide)
lemma c1789 : R {(31, true), (44, false), (72, true), (87, false)} :=
  st hres (c1788 R hF hres) (c1784 R hF hres) 58 (by decide)
lemma c1790 : R {(44, false), (72, true), (87, false)} :=
  st hres (c1789 R hF hres) (c1773 R hF hres) 31 (by decide)
lemma c1791 : R {(45, true), (46, false), (74, true), (88, false)} :=
  st hres (c1757 R hF hres) (c240 R hF hres) 31 (by decide)
lemma c1792 : R {(45, true), (60, false), (74, true), (88, false)} :=
  st hres (c1548 R hF hres) (c1791 R hF hres) 46 (by decide)
lemma c1793 : R {(45, true), (59, false), (74, true), (88, false)} :=
  st hres (c294 R hF hres) (c1792 R hF hres) 60 (by decide)
lemma c1794 : R {(45, true), (59, false), (73, true), (88, false)} :=
  st hres (c1793 R hF hres) (c174 R hF hres) 74 (by decide)
lemma c1795 : R {(45, true), (59, false), (73, true), (87, false)} :=
  st hres (c208 R hF hres) (c1794 R hF hres) 88 (by decide)
lemma c1796 : R {(45, true), (59, false), (72, true), (87, false)} :=
  st hres (c1795 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1797 : R {(45, true), (58, false), (72, true), (87, false)} :=
  st hres (c301 R hF hres) (c1796 R hF hres) 59 (by decide)
lemma c1798 : R {(44, true), (58, false), (72, true), (87, false)} :=
  st hres (c1797 R hF hres) (c54 R hF hres) 45 (by decide)
lemma c1799 : R {(58, false), (72, true), (87, false)} :=
  st hres (c1798 R hF hres) (c1790 R hF hres) 44 (by decide)
lemma c1800 : R {(58, false), (72, true), (86, false)} :=
  st hres (c215 R hF hres) (c1799 R hF hres) 87 (by decide)
lemma c1801 : R {(30, true), (44, false), (58, true), (87, false)} :=
  st hres (c1788 R hF hres) (c53 R hF hres) 31 (by decide)
lemma c1802 : R {(44, false), (58, true), (87, false)} :=
  st hres (c1801 R hF hres) (c1583 R hF hres) 30 (by decide)
lemma c1803 : R {(44, false), (58, true), (86, false)} :=
  st hres (c215 R hF hres) (c1802 R hF hres) 87 (by decide)
lemma c1804 : R {(30, false), (44, true), (73, true), (87, false)} :=
  st hres (c427 R hF hres) (c1579 R hF hres) 31 (by decide)
lemma c1805 : R {(30, false), (44, true), (72, true), (87, false)} :=
  st hres (c1804 R hF hres) (c129 R hF hres) 73 (by decide)
lemma c1806 : R {(30, false), (44, true), (87, false)} :=
  st hres (c1805 R hF hres) (c1495 R hF hres) 72 (by decide)
lemma c1807 : R {(30, false), (44, true), (86, false)} :=
  st hres (c215 R hF hres) (c1806 R hF hres) 87 (by decide)
lemma c1808 : R {(29, false), (44, true), (86, false)} :=
  st hres (c1696 R hF hres) (c1807 R hF hres) 30 (by decide)
lemma c1809 : R {(43, false), (44, true), (86, false)} :=
  st hres (c225 R hF hres) (c1808 R hF hres) 29 (by decide)
lemma c1810 : R {(43, false), (58, true), (86, false)} :=
  st hres (c1809 R hF hres) (c1803 R hF hres) 44 (by decide)
lemma c1811 : R {(57, false), (58, true), (86, false)} :=
  st hres (c309 R hF hres) (c1810 R hF hres) 43 (by decide)
lemma c1812 : R {(57, false), (72, true), (86, false)} :=
  st hres (c1811 R hF hres) (c1800 R hF hres) 58 (by decide)
lemma c1813 : R {(57, false), (71, true), (86, false)} :=
  st hres (c1812 R hF hres) (c237 R hF hres) 72 (by decide)
lemma c1814 : R {(43, false), (57, true), (86, false)} :=
  st hres (c1810 R hF hres) (c125 R hF hres) 58 (by decide)
lemma c1815 : R {(43, false), (71, true), (86, false)} :=
  st hres (c1814 R hF hres) (c1813 R hF hres) 57 (by decide)
lemma c1816 : R {(43, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c1815 R hF hres) 86 (by decide)
lemma c1817 : R {(43, false), (70, false), (71, true)} :=
  st hres (c321 R hF hres) (c1816 R hF hres) 85 (by decide)
lemma c1818 : R {(43, false), (57, true), (70, false)} :=
  st hres (c1817 R hF hres) (c1771 R hF hres) 71 (by decide)
lemma c1819 : R {(43, false), (56, true), (70, false)} :=
  st hres (c1818 R hF hres) (c124 R hF hres) 57 (by decide)
lemma c1820 : R {(43, true), (56, true), (70, false)} :=
  st hres (c1705 R hF hres) (c234 R hF hres) 42 (by decide)
lemma c1821 : R {(56, true), (70, false)} :=
  st hres (c1820 R hF hres) (c1819 R hF hres) 43 (by decide)
lemma c1822 : R {(69, true), (70, false)} :=
  st hres (c1821 R hF hres) (c1747 R hF hres) 56 (by decide)
lemma c1823 : R {(69, true), (83, false)} :=
  st hres (c331 R hF hres) (c1822 R hF hres) 70 (by decide)
lemma c1824 : R {(56, false), (70, false), (83, true)} :=
  st hres (c1706 R hF hres) (c334 R hF hres) 55 (by decide)
lemma c1825 : R {(57, false), (71, true), (85, false)} :=
  st hres (c317 R hF hres) (c1813 R hF hres) 86 (by decide)
lemma c1826 : R {(57, false), (71, true), (84, false)} :=
  st hres (c319 R hF hres) (c1825 R hF hres) 85 (by decide)
lemma c1827 : R {(57, false), (70, true), (84, false)} :=
  st hres (c1826 R hF hres) (c336 R hF hres) 71 (by decide)
lemma c1828 : R {(56, false), (70, true), (84, false)} :=
  st hres (c346 R hF hres) (c1827 R hF hres) 57 (by decide)
lemma c1829 : R {(56, false), (83, true), (84, false)} :=
  st hres (c1828 R hF hres) (c1824 R hF hres) 70 (by decide)
lemma c1830 : R {(56, true), (57, false), (71, false), (85, false)} :=
  st hres (c338 R hF hres) (c124 R hF hres) 70 (by decide)
lemma c1831 : R {(56, true), (57, false), (85, false)} :=
  st hres (c1825 R hF hres) (c1830 R hF hres) 71 (by decide)
lemma c1832 : R {(43, false), (57, true), (85, false)} :=
  st hres (c1816 R hF hres) (c1771 R hF hres) 71 (by decide)
lemma c1833 : R {(43, true), (56, true), (85, false)} :=
  st hres (c1703 R hF hres) (c234 R hF hres) 42 (by decide)
lemma c1834 : R {(56, true), (57, true), (85, false)} :=
  st hres (c1833 R hF hres) (c1832 R hF hres) 43 (by decide)
lemma c1835 : R {(56, true), (85, false)} :=
  st hres (c1834 R hF hres) (c1831 R hF hres) 57 (by decide)
lemma c1836 : R {(56, true), (84, false)} :=
  st hres (c319 R hF hres) (c1835 R hF hres) 85 (by decide)
lemma c1837 : R {(83, true), (84, false)} :=
  st hres (c1836 R hF hres) (c1829 R hF hres) 56 (by decide)
lemma c1838 : R {(83, true), (97, false)} :=
  st hres (c353 R hF hres) (c1837 R hF hres) 84 (by decide)
lemma c1839 : R {(82, false), (83, true)} :=
  st hres (c358 R hF hres) (c1838 R hF hres) 97 (by decide)
lemma c1840 : R {(69, true), (82, false)} :=
  st hres (c1839 R hF hres) (c1823 R hF hres) 83 (by decide)
lemma c1841 : R {(68, true), (82, false)} :=
  st hres (c1840 R hF hres) (c122 R hF hres) 69 (by decide)
lemma c1842 : R {(67, true), (82, false)} :=
  st hres (c1841 R hF hres) (c1741 R hF hres) 68 (by decide)
lemma c1843 : R {(67, true), (81, false)} :=
  st hres (c369 R hF hres) (c1842 R hF hres) 82 (by decide)
lemma c1844 : R {(68, false), (81, true), (82, false)} :=
  st hres (c1735 R hF hres) (c372 R hF hres) 53 (by decide)
lemma c1845 : R {(43, false), (70, true), (85, false)} :=
  st hres (c1816 R hF hres) (c338 R hF hres) 71 (by decide)
lemma c1846 : R {(57, false), (70, true), (85, false)} :=
  st hres (c1825 R hF hres) (c338 R hF hres) 71 (by decide)
lemma c1847 : R {(56, false), (70, true), (85, false)} :=
  st hres (c346 R hF hres) (c1846 R hF hres) 57 (by decide)
lemma c1848 : R {(43, true), (70, true), (85, false)} :=
  st hres (c1833 R hF hres) (c1847 R hF hres) 56 (by decide)
lemma c1849 : R {(70, true), (85, false)} :=
  st hres (c1848 R hF hres) (c1845 R hF hres) 43 (by decide)
lemma c1850 : R {(70, true), (84, false)} :=
  st hres (c319 R hF hres) (c1849 R hF hres) 85 (by decide)
lemma c1851 : R {(69, false), (83, true), (84, false)} :=
  st hres (c1850 R hF hres) (c333 R hF hres) 70 (by decide)
lemma c1852 : R {(69, false), (83, true), (97, false)} :=
  st hres (c353 R hF hres) (c1851 R hF hres) 84 (by decide)
lemma c1853 : R {(69, false), (83, true), (96, false)} :=
  st hres (c356 R hF hres) (c1852 R hF hres) 97 (by decide)
lemma c1854 : R {(69, false), (82, true), (96, false)} :=
  st hres (c1853 R hF hres) (c375 R hF hres) 83 (by decide)
lemma c1855 : R {(68, false), (82, true), (96, false)} :=
  st hres (c379 R hF hres) (c1854 R hF hres) 69 (by decide)
lemma c1856 : R {(68, false), (81, true), (96, false)} :=
  st hres (c1855 R hF hres) (c1844 R hF hres) 82 (by decide)
lemma c1857 : R {(68, true), (69, false), (96, false)} :=
  st hres (c1853 R hF hres) (c458 R hF hres) 83 (by decide)
lemma c1858 : R {(83, true), (96, false)} :=
  st hres (c356 R hF hres) (c1838 R hF hres) 97 (by decide)
lemma c1859 : R {(69, true), (96, false)} :=
  st hres (c1858 R hF hres) (c1823 R hF hres) 83 (by decide)
lemma c1860 : R {(68, true), (96, false)} :=
  st hres (c1859 R hF hres) (c1857 R hF hres) 69 (by decide)
lemma c1861 : R {(81, true), (96, false)} :=
  st hres (c1860 R hF hres) (c1856 R hF hres) 68 (by decide)
lemma c1862 : R {(81, true), (95, false)} :=
  st hres (c470 R hF hres) (c1861 R hF hres) 96 (by decide)
lemma c1863 : R {(80, false), (81, true)} :=
  st hres (c474 R hF hres) (c1862 R hF hres) 95 (by decide)
lemma c1864 : R {(67, true), (80, false)} :=
  st hres (c1863 R hF hres) (c1843 R hF hres) 81 (by decide)
lemma c1865 : R {(10, true), (80, false)} :=
  st hres (c1864 R hF hres) (c1738 R hF hres) 67 (by decide)
lemma c1866 : R {(10, true), (39, false), (53, false), (66, false)} :=
  st hres (c509 R hF hres) (c43 R hF hres) 52 (by decide)
lemma c1867 : R {(39, true), (53, false)} :=
  st hres (c366 R hF hres) (c1662 R hF hres) 54 (by decide)
lemma c1868 : R {(10, true), (53, false), (66, false)} :=
  st hres (c1867 R hF hres) (c1866 R hF hres) 39 (by decide)
lemma c1869 : R {(53, true), (66, false), (80, true)} :=
  st hres (c502 R hF hres) (c1736 R hF hres) 67 (by decide)
lemma c1870 : R {(10, true), (66, false), (80, true)} :=
  st hres (c1869 R hF hres) (c1868 R hF hres) 53 (by decide)
lemma c1871 : R {(11, true), (53, false), (67, true), (95, false)} :=
  st hres (c626 R hF hres) (c620 R hF hres) 81 (by decide)
lemma c1872 : R {(11, true), (53, false), (66, true), (95, false)} :=
  st hres (c1871 R hF hres) (c646 R hF hres) 67 (by decide)
lemma c1873 : R {(81, false), (95, true), (96, false)} := hF _ (by decide)
lemma c1874 : R {(53, false), (68, false), (82, false), (95, true), (96, false)} :=
  st hres (c372 R hF hres) (c1873 R hF hres) 81 (by decide)
lemma c1875 : R {(11, true), (53, false), (68, false), (95, true), (96, false)} :=
  st hres (c621 R hF hres) (c1874 R hF hres) 82 (by decide)
lemma c1876 : R {(11, true), (53, false), (95, true), (96, false)} :=
  st hres (c624 R hF hres) (c1875 R hF hres) 68 (by decide)
lemma c1877 : R {(41, true), (82, false), (96, true)} :=
  st hres (c1615 R hF hres) (c1616 R hF hres) 97 (by decide)
lemma c1878 : R {(41, true), (54, false), (82, true)} :=
  st hres (c1658 R hF hres) (c1644 R hF hres) 68 (by decide)
lemma c1879 : R {(41, true), (54, false), (96, true)} :=
  st hres (c1878 R hF hres) (c1877 R hF hres) 82 (by decide)
lemma c1880 : R {(40, true), (54, false), (96, true)} :=
  st hres (c1879 R hF hres) (c46 R hF hres) 41 (by decide)
lemma c1881 : R {(11, true), (54, false), (96, true)} :=
  st hres (c1880 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c1882 : R {(11, true), (53, false), (96, true)} :=
  st hres (c617 R hF hres) (c1881 R hF hres) 54 (by decide)
lemma c1883 : R {(11, true), (53, false), (95, true)} :=
  st hres (c1882 R hF hres) (c1876 R hF hres) 96 (by decide)
lemma c1884 : R {(11, true), (53, false), (66, true)} :=
  st hres (c1883 R hF hres) (c1872 R hF hres) 95 (by decide)
lemma c1885 : R {(11, true), (24, false), (66, true)} :=
  st hres (c633 R hF hres) (c1884 R hF hres) 53 (by decide)
lemma c1886 : R {(10, true), (24, false), (66, true)} :=
  st hres (c1885 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c1887 : R {(10, true), (23, false), (66, true)} :=
  st hres (c779 R hF hres) (c1886 R hF hres) 24 (by decide)
lemma c1888 : R {(10, true), (23, false), (80, true)} :=
  st hres (c1887 R hF hres) (c1870 R hF hres) 66 (by decide)
lemma c1889 : R {(10, true), (23, false)} :=
  st hres (c1888 R hF hres) (c1865 R hF hres) 80 (by decide)
lemma c1890 : R {(9, true), (23, false)} :=
  st hres (c1889 R hF hres) (c13 R hF hres) 10 (by decide)
lemma c1891 : R {(11, true), (54, false)} :=
  st hres (c1661 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c1892 : R {(11, true), (68, false)} :=
  st hres (c1725 R hF hres) (c1891 R hF hres) 54 (by decide)
lemma c1893 : R {(11, true), (82, false)} :=
  st hres (c1841 R hF hres) (c1892 R hF hres) 68 (by decide)
lemma c1894 : R {(11, true), (54, false), (68, true)} :=
  st hres (c1727 R hF hres) (c615 R hF hres) 40 (by decide)
lemma c1895 : R {(11, true), (67, false), (68, true)} :=
  st hres (c641 R hF hres) (c1894 R hF hres) 54 (by decide)
lemma c1896 : R {(11, true), (67, false)} :=
  st hres (c1895 R hF hres) (c1892 R hF hres) 68 (by decide)
lemma c1897 : R {(11, true), (81, false), (82, true)} :=
  st hres (c369 R hF hres) (c1896 R hF hres) 67 (by decide)
lemma c1898 : R {(11, true), (81, false)} :=
  st hres (c1897 R hF hres) (c1893 R hF hres) 82 (by decide)
lemma c1899 : R {(11, true), (80, false)} :=
  st hres (c1863 R hF hres) (c1898 R hF hres) 81 (by decide)
lemma c1900 : R {(11, true), (66, false), (80, true)} :=
  st hres (c502 R hF hres) (c1896 R hF hres) 67 (by decide)
lemma c1901 : R {(11, true), (24, false), (80, true)} :=
  st hres (c1885 R hF hres) (c1900 R hF hres) 66 (by decide)
lemma c1902 : R {(11, true), (24, false)} :=
  st hres (c1901 R hF hres) (c1899 R hF hres) 80 (by decide)
lemma c1903 : R {(10, true), (24, false)} :=
  st hres (c1902 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c1904 : R {(23, true), (24, false)} :=
  st hres (c1903 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c1905 : R {(24, true), (52, false), (67, false)} :=
  st hres (c1730 R hF hres) (c42 R hF hres) 39 (by decide)
lemma c1906 : R {(24, true), (67, false), (80, false)} :=
  st hres (c1737 R hF hres) (c1905 R hF hres) 52 (by decide)
lemma c1907 : R {(24, true), (80, false)} :=
  st hres (c1864 R hF hres) (c1906 R hF hres) 67 (by decide)
lemma c1908 : R {(23, true), (80, false)} :=
  st hres (c1907 R hF hres) (c1904 R hF hres) 24 (by decide)
lemma c1909 : R {(10, true), (24, false), (80, true)} :=
  st hres (c1901 R hF hres) (c14 R hF hres) 11 (by decide)
lemma c1910 : R {(23, true), (24, false), (80, true)} :=
  st hres (c1909 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c1911 : R {(24, true), (39, false), (53, false), (66, false)} :=
  st hres (c509 R hF hres) (c42 R hF hres) 52 (by decide)
lemma c1912 : R {(24, true), (53, false), (66, false)} :=
  st hres (c1867 R hF hres) (c1911 R hF hres) 39 (by decide)
lemma c1913 : R {(24, true), (66, false), (80, true)} :=
  st hres (c1869 R hF hres) (c1912 R hF hres) 53 (by decide)
lemma c1914 : R {(23, true), (66, false), (80, true)} :=
  st hres (c1913 R hF hres) (c1910 R hF hres) 24 (by decide)
lemma c1915 : R {(23, true), (24, false), (66, true)} :=
  st hres (c1886 R hF hres) (c254 R hF hres) 10 (by decide)
lemma c1916 : R {(25, true), (53, false), (67, true), (95, false)} :=
  st hres (c795 R hF hres) (c789 R hF hres) 81 (by decide)
lemma c1917 : R {(25, true), (53, false), (66, true), (95, false)} :=
  st hres (c1916 R hF hres) (c817 R hF hres) 67 (by decide)
lemma c1918 : R {(25, true), (53, false), (68, false), (95, true), (96, false)} :=
  st hres (c790 R hF hres) (c1874 R hF hres) 82 (by decide)
lemma c1919 : R {(25, true), (53, false), (95, true), (96, false)} :=
  st hres (c793 R hF hres) (c1918 R hF hres) 68 (by decide)
lemma c1920 : R {(25, true), (54, false), (96, true)} :=
  st hres (c1880 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c1921 : R {(25, true), (53, false), (96, true)} :=
  st hres (c786 R hF hres) (c1920 R hF hres) 54 (by decide)
lemma c1922 : R {(25, true), (53, false), (95, true)} :=
  st hres (c1921 R hF hres) (c1919 R hF hres) 96 (by decide)
lemma c1923 : R {(25, true), (53, false), (66, true)} :=
  st hres (c1922 R hF hres) (c1917 R hF hres) 95 (by decide)
lemma c1924 : R {(25, true), (38, false), (66, true)} :=
  st hres (c799 R hF hres) (c1923 R hF hres) 53 (by decide)
lemma c1925 : R {(24, true), (38, false), (66, true)} :=
  st hres (c1924 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c1926 : R {(23, true), (38, false), (66, true)} :=
  st hres (c1925 R hF hres) (c1915 R hF hres) 24 (by decide)
lemma c1927 : R {(23, true), (37, false), (66, true)} :=
  st hres (c92 R hF hres) (c1926 R hF hres) 38 (by decide)
lemma c1928 : R {(23, true), (37, false), (80, true)} :=
  st hres (c1927 R hF hres) (c1914 R hF hres) 66 (by decide)
lemma c1929 : R {(23, true), (37, false)} :=
  st hres (c1928 R hF hres) (c1908 R hF hres) 80 (by decide)
lemma c1930 : R {(25, true), (54, false)} :=
  st hres (c1661 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c1931 : R {(25, true), (68, false)} :=
  st hres (c1725 R hF hres) (c1930 R hF hres) 54 (by decide)
lemma c1932 : R {(25, true), (82, false)} :=
  st hres (c1841 R hF hres) (c1931 R hF hres) 68 (by decide)
lemma c1933 : R {(25, true), (54, false), (68, true)} :=
  st hres (c1727 R hF hres) (c34 R hF hres) 40 (by decide)
lemma c1934 : R {(25, true), (67, false), (68, true)} :=
  st hres (c812 R hF hres) (c1933 R hF hres) 54 (by decide)
lemma c1935 : R {(25, true), (67, false)} :=
  st hres (c1934 R hF hres) (c1931 R hF hres) 68 (by decide)
lemma c1936 : R {(25, true), (81, false), (82, true)} :=
  st hres (c369 R hF hres) (c1935 R hF hres) 67 (by decide)
lemma c1937 : R {(25, true), (81, false)} :=
  st hres (c1936 R hF hres) (c1932 R hF hres) 82 (by decide)
lemma c1938 : R {(25, true), (80, false)} :=
  st hres (c1863 R hF hres) (c1937 R hF hres) 81 (by decide)
lemma c1939 : R {(25, true), (66, false), (80, true)} :=
  st hres (c502 R hF hres) (c1935 R hF hres) 67 (by decide)
lemma c1940 : R {(25, true), (38, false), (80, true)} :=
  st hres (c1924 R hF hres) (c1939 R hF hres) 66 (by decide)
lemma c1941 : R {(25, true), (38, false)} :=
  st hres (c1940 R hF hres) (c1938 R hF hres) 80 (by decide)
lemma c1942 : R {(24, true), (38, false)} :=
  st hres (c1941 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c1943 : R {(23, true), (38, false)} :=
  st hres (c1942 R hF hres) (c1904 R hF hres) 24 (by decide)
lemma c1944 : R {(37, true), (38, false)} :=
  st hres (c1943 R hF hres) (c62 R hF hres) 23 (by decide)
lemma c1945 : R {(38, true), (52, false), (67, false)} :=
  st hres (c1730 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c1946 : R {(38, true), (67, false), (80, false)} :=
  st hres (c1737 R hF hres) (c1945 R hF hres) 52 (by decide)
lemma c1947 : R {(38, true), (80, false)} :=
  st hres (c1864 R hF hres) (c1946 R hF hres) 67 (by decide)
lemma c1948 : R {(37, true), (80, false)} :=
  st hres (c1947 R hF hres) (c1944 R hF hres) 38 (by decide)
lemma c1949 : R {(24, true), (38, false), (80, true)} :=
  st hres (c1940 R hF hres) (c39 R hF hres) 25 (by decide)
lemma c1950 : R {(23, true), (38, false), (80, true)} :=
  st hres (c1949 R hF hres) (c1910 R hF hres) 24 (by decide)
lemma c1951 : R {(37, true), (38, false), (80, true)} :=
  st hres (c1950 R hF hres) (c62 R hF hres) 23 (by decide)
lemma c1952 : R {(38, true), (53, false), (66, false)} :=
  st hres (c1867 R hF hres) (c921 R hF hres) 39 (by decide)
lemma c1953 : R {(38, true), (66, false), (80, true)} :=
  st hres (c1869 R hF hres) (c1952 R hF hres) 53 (by decide)
lemma c1954 : R {(37, true), (66, false), (80, true)} :=
  st hres (c1953 R hF hres) (c1951 R hF hres) 38 (by decide)
lemma c1955 : R {(37, true), (38, false), (66, true)} :=
  st hres (c1926 R hF hres) (c62 R hF hres) 23 (by decide)
lemma c1956 : R {(39, true), (53, false), (67, true), (95, false)} :=
  st hres (c471 R hF hres) (c370 R hF hres) 81 (by decide)
lemma c1957 : R {(39, true), (53, false), (66, true), (95, false)} :=
  st hres (c1956 R hF hres) (c530 R hF hres) 67 (by decide)
lemma c1958 : R {(39, true), (53, false), (68, false), (95, true), (96, false)} :=
  st hres (c456 R hF hres) (c1874 R hF hres) 82 (by decide)
lemma c1959 : R {(39, true), (53, false), (95, true), (96, false)} :=
  st hres (c468 R hF hres) (c1958 R hF hres) 68 (by decide)
lemma c1960 : R {(39, true), (54, false), (96, true)} :=
  st hres (c1880 R hF hres) (c45 R hF hres) 40 (by decide)
lemma c1961 : R {(39, true), (53, false), (96, true)} :=
  st hres (c366 R hF hres) (c1960 R hF hres) 54 (by decide)
lemma c1962 : R {(39, true), (53, false), (95, true)} :=
  st hres (c1961 R hF hres) (c1959 R hF hres) 96 (by decide)
lemma c1963 : R {(39, true), (53, false), (66, true)} :=
  st hres (c1962 R hF hres) (c1957 R hF hres) 95 (by decide)
lemma c1964 : R {(39, true), (52, false), (66, true)} :=
  st hres (c478 R hF hres) (c1963 R hF hres) 53 (by decide)
lemma c1965 : R {(38, true), (52, false), (66, true)} :=
  st hres (c1964 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c1966 : R {(37, true), (52, false), (66, true)} :=
  st hres (c1965 R hF hres) (c1955 R hF hres) 38 (by decide)
lemma c1967 : R {(37, true), (51, false), (66, true)} :=
  st hres (c482 R hF hres) (c1966 R hF hres) 52 (by decide)
lemma c1968 : R {(37, true), (51, false), (80, true)} :=
  st hres (c1967 R hF hres) (c1954 R hF hres) 66 (by decide)
lemma c1969 : R {(37, true), (51, false)} :=
  st hres (c1968 R hF hres) (c1948 R hF hres) 80 (by decide)
lemma c1970 : R {(39, true), (82, false)} :=
  st hres (c1841 R hF hres) (c1726 R hF hres) 68 (by decide)
lemma c1971 : R {(39, true), (81, false), (82, true)} :=
  st hres (c369 R hF hres) (c1730 R hF hres) 67 (by decide)
lemma c1972 : R {(39, true), (81, false)} :=
  st hres (c1971 R hF hres) (c1970 R hF hres) 82 (by decide)
lemma c1973 : R {(39, true), (80, false)} :=
  st hres (c1863 R hF hres) (c1972 R hF hres) 81 (by decide)
lemma c1974 : R {(39, true), (66, false), (80, true)} :=
  st hres (c502 R hF hres) (c1730 R hF hres) 67 (by decide)
lemma c1975 : R {(39, true), (52, false), (80, true)} :=
  st hres (c1964 R hF hres) (c1974 R hF hres) 66 (by decide)
lemma c1976 : R {(39, true), (52, false)} :=
  st hres (c1975 R hF hres) (c1973 R hF hres) 80 (by decide)
lemma c1977 : R {(38, true), (52, false)} :=
  st hres (c1976 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c1978 : R {(37, true), (52, false)} :=
  st hres (c1977 R hF hres) (c1944 R hF hres) 38 (by decide)
lemma c1979 : R {(51, true), (52, false)} :=
  st hres (c1978 R hF hres) (c86 R hF hres) 37 (by decide)
lemma c1980 : R {(52, true), (80, false)} :=
  st hres (c1864 R hF hres) (c1737 R hF hres) 67 (by decide)
lemma c1981 : R {(51, true), (80, false)} :=
  st hres (c1980 R hF hres) (c1979 R hF hres) 52 (by decide)
lemma c1982 : R {(38, true), (52, false), (53, false)} :=
  st hres (c1867 R hF hres) (c41 R hF hres) 39 (by decide)
lemma c1983 : R {(52, false), (53, true), (80, true)} :=
  st hres (c503 R hF hres) (c1736 R hF hres) 67 (by decide)
lemma c1984 : R {(38, true), (52, false), (80, true)} :=
  st hres (c1983 R hF hres) (c1982 R hF hres) 53 (by decide)
lemma c1985 : R {(37, true), (52, false), (80, true)} :=
  st hres (c1984 R hF hres) (c1951 R hF hres) 38 (by decide)
lemma c1986 : R {(51, true), (52, false), (80, true)} :=
  st hres (c1985 R hF hres) (c86 R hF hres) 37 (by decide)
lemma c1987 : R {(52, true), (66, false), (80, true)} :=
  st hres (c1869 R hF hres) (c509 R hF hres) 53 (by decide)
lemma c1988 : R {(51, true), (66, false), (80, true)} :=
  st hres (c1987 R hF hres) (c1986 R hF hres) 52 (by decide)
lemma c1989 : R {(51, true), (65, false), (80, true)} :=
  st hres (c513 R hF hres) (c1988 R hF hres) 66 (by decide)
lemma c1990 : R {(51, true), (65, false)} :=
  st hres (c1989 R hF hres) (c1981 R hF hres) 80 (by decide)
lemma c1991 : R {(53, true), (82, false)} :=
  st hres (c1841 R hF hres) (c1735 R hF hres) 68 (by decide)
lemma c1992 : R {(53, true), (68, true), (81, false), (82, true)} :=
  st hres (c369 R hF hres) (c497 R hF hres) 67 (by decide)
lemma c1993 : R {(53, true), (81, false), (82, true)} :=
  st hres (c1992 R hF hres) (c1735 R hF hres) 68 (by decide)
lemma c1994 : R {(53, true), (81, false)} :=
  st hres (c1993 R hF hres) (c1991 R hF hres) 82 (by decide)
lemma c1995 : R {(53, true), (80, false)} :=
  st hres (c1863 R hF hres) (c1994 R hF hres) 81 (by decide)
lemma c1996 : R {(53, true), (66, false)} :=
  st hres (c1869 R hF hres) (c1995 R hF hres) 80 (by decide)
lemma c1997 : R {(52, true), (66, false)} :=
  st hres (c1996 R hF hres) (c509 R hF hres) 53 (by decide)
lemma c1998 : R {(51, true), (66, false)} :=
  st hres (c1997 R hF hres) (c1979 R hF hres) 52 (by decide)
lemma c1999 : R {(65, true), (66, false)} :=
  st hres (c1998 R hF hres) (c119 R hF hres) 51 (by decide)
lemma c2000 : R {(66, true), (80, false)} :=
  st hres (c1864 R hF hres) (c120 R hF hres) 67 (by decide)
lemma c2001 : R {(65, true), (80, false)} :=
  st hres (c2000 R hF hres) (c1999 R hF hres) 66 (by decide)
lemma c2002 : R {(65, true), (79, false)} :=
  st hres (c486 R hF hres) (c2001 R hF hres) 80 (by decide)
lemma c2003 : R {(79, true), (80, false)} :=
  st hres (c2001 R hF hres) (c488 R hF hres) 65 (by decide)
lemma c2004 : R {(81, true), (94, false)} :=
  st hres (c472 R hF hres) (c1862 R hF hres) 95 (by decide)
lemma c2005 : R {(80, true), (94, false)} :=
  st hres (c2004 R hF hres) (c489 R hF hres) 81 (by decide)
lemma c2006 : R {(79, true), (94, false)} :=
  st hres (c2005 R hF hres) (c2003 R hF hres) 80 (by decide)
lemma c2007 : R {(79, true), (93, false)} :=
  st hres (c541 R hF hres) (c2006 R hF hres) 94 (by decide)
lemma c2008 : R {(78, false), (79, true)} :=
  st hres (c545 R hF hres) (c2007 R hF hres) 93 (by decide)
lemma c2009 : R {(65, true), (78, false)} :=
  st hres (c2008 R hF hres) (c2002 R hF hres) 79 (by decide)
lemma c2010 : R {(64, false), (65, true)} :=
  st hres (c572 R hF hres) (c2009 R hF hres) 78 (by decide)
lemma c2011 : R {(51, true), (64, false)} :=
  st hres (c2010 R hF hres) (c1990 R hF hres) 65 (by decide)
lemma c2012 : R {(50, false), (51, true)} :=
  st hres (c549 R hF hres) (c2011 R hF hres) 64 (by decide)
lemma c2013 : R {(37, true), (50, false)} :=
  st hres (c2012 R hF hres) (c1969 R hF hres) 51 (by decide)
lemma c2014 : R {(36, false), (37, true)} :=
  st hres (c97 R hF hres) (c2013 R hF hres) 50 (by decide)
lemma c2015 : R {(23, true), (36, false)} :=
  st hres (c2014 R hF hres) (c1929 R hF hres) 37 (by decide)
lemma c2016 : R {(22, false), (23, true)} :=
  st hres (c70 R hF hres) (c2015 R hF hres) 36 (by decide)
lemma c2017 : R {(9, true), (22, false)} :=
  st hres (c2016 R hF hres) (c1890 R hF hres) 23 (by decide)
lemma c2018 : R {(8, true), (22, false)} :=
  st hres (c2017 R hF hres) (c12 R hF hres) 9 (by decide)
lemma c2019 : R {(8, true), (21, false)} :=
  st hres (c76 R hF hres) (c2018 R hF hres) 22 (by decide)
lemma c2020 : R {(7, true), (21, false)} :=
  st hres (c2019 R hF hres) (c11 R hF hres) 8 (by decide)
lemma c2021 : R {(21, true), (22, false)} :=
  st hres (c2018 R hF hres) (c250 R hF hres) 8 (by decide)
lemma c2022 : R {(22, true), (36, false)} :=
  st hres (c2015 R hF hres) (c252 R hF hres) 23 (by decide)
lemma c2023 : R {(21, true), (36, false)} :=
  st hres (c2022 R hF hres) (c2021 R hF hres) 22 (by decide)
lemma c2024 : R {(21, true), (35, false)} :=
  st hres (c266 R hF hres) (c2023 R hF hres) 36 (by decide)
lemma c2025 : R {(35, true), (36, false)} :=
  st hres (c2023 R hF hres) (c60 R hF hres) 21 (by decide)
lemma c2026 : R {(36, true), (50, false)} :=
  st hres (c2013 R hF hres) (c61 R hF hres) 37 (by decide)
lemma c2027 : R {(35, true), (50, false)} :=
  st hres (c2026 R hF hres) (c2025 R hF hres) 36 (by decide)
lemma c2028 : R {(35, true), (49, false)} :=
  st hres (c80 R hF hres) (c2027 R hF hres) 50 (by decide)
lemma c2029 : R {(49, true), (50, false)} :=
  st hres (c2027 R hF hres) (c82 R hF hres) 35 (by decide)
lemma c2030 : R {(50, true), (64, false)} :=
  st hres (c2011 R hF hres) (c85 R hF hres) 51 (by decide)
lemma c2031 : R {(49, true), (64, false)} :=
  st hres (c2030 R hF hres) (c2029 R hF hres) 50 (by decide)
lemma c2032 : R {(49, true), (63, false)} :=
  st hres (c105 R hF hres) (c2031 R hF hres) 64 (by decide)
lemma c2033 : R {(63, true), (64, false)} :=
  st hres (c2031 R hF hres) (c114 R hF hres) 49 (by decide)
lemma c2034 : R {(64, true), (78, false)} :=
  st hres (c2009 R hF hres) (c118 R hF hres) 65 (by decide)
lemma c2035 : R {(63, true), (78, false)} :=
  st hres (c2034 R hF hres) (c2033 R hF hres) 64 (by decide)
lemma c2036 : R {(63, true), (77, false)} :=
  st hres (c560 R hF hres) (c2035 R hF hres) 78 (by decide)
lemma c2037 : R {(77, true), (78, false)} :=
  st hres (c2035 R hF hres) (c562 R hF hres) 63 (by decide)
lemma c2038 : R {(78, true), (93, false)} :=
  st hres (c2007 R hF hres) (c569 R hF hres) 79 (by decide)
lemma c2039 : R {(78, true), (92, false)} :=
  st hres (c543 R hF hres) (c2038 R hF hres) 93 (by decide)
lemma c2040 : R {(77, true), (92, false)} :=
  st hres (c2039 R hF hres) (c2037 R hF hres) 78 (by decide)
lemma c2041 : R {(77, true), (91, false)} :=
  st hres (c586 R hF hres) (c2040 R hF hres) 92 (by decide)
lemma c2042 : R {(76, false), (77, true)} :=
  st hres (c590 R hF hres) (c2041 R hF hres) 91 (by decide)
lemma c2043 : R {(63, true), (76, false)} :=
  st hres (c2042 R hF hres) (c2036 R hF hres) 77 (by decide)
lemma c2044 : R {(62, false), (63, true)} :=
  st hres (c181 R hF hres) (c2043 R hF hres) 76 (by decide)
lemma c2045 : R {(49, true), (62, false)} :=
  st hres (c2044 R hF hres) (c2032 R hF hres) 63 (by decide)
lemma c2046 : R {(48, false), (49, true)} :=
  st hres (c138 R hF hres) (c2045 R hF hres) 62 (by decide)
lemma c2047 : R {(35, true), (48, false)} :=
  st hres (c2046 R hF hres) (c2028 R hF hres) 49 (by decide)
lemma c2048 : R {(34, false), (35, true)} :=
  st hres (c270 R hF hres) (c2047 R hF hres) 48 (by decide)
lemma c2049 : R {(21, true), (34, false)} :=
  st hres (c2048 R hF hres) (c2024 R hF hres) 35 (by decide)
lemma c2050 : R {(20, false), (21, true)} :=
  st hres (c135 R hF hres) (c2049 R hF hres) 34 (by decide)
lemma c2051 : R {(7, true), (20, false)} :=
  st hres (c2050 R hF hres) (c2020 R hF hres) 21 (by decide)
lemma c2052 : R {(6, true), (20, false)} :=
  st hres (c2051 R hF hres) (c10 R hF hres) 7 (by decide)
lemma c2053 : R {(6, true), (19, false)} :=
  st hres (c142 R hF hres) (c2052 R hF hres) 20 (by decide)
lemma c2054 : R {(5, true), (19, false)} :=
  st hres (c2053 R hF hres) (c9 R hF hres) 6 (by decide)
lemma c2055 : R {(19, true), (20, false)} :=
  st hres (c2052 R hF hres) (c395 R hF hres) 6 (by decide)
lemma c2056 : R {(20, true), (34, false)} :=
  st hres (c2049 R hF hres) (c246 R hF hres) 21 (by decide)
lemma c2057 : R {(19, true), (34, false)} :=
  st hres (c2056 R hF hres) (c2055 R hF hres) 20 (by decide)
lemma c2058 : R {(19, true), (33, false)} :=
  st hres (c275 R hF hres) (c2057 R hF hres) 34 (by decide)
lemma c2059 : R {(33, true), (34, false)} :=
  st hres (c2057 R hF hres) (c58 R hF hres) 19 (by decide)
lemma c2060 : R {(34, true), (48, false)} :=
  st hres (c2047 R hF hres) (c59 R hF hres) 35 (by decide)
lemma c2061 : R {(33, true), (48, false)} :=
  st hres (c2060 R hF hres) (c2059 R hF hres) 34 (by decide)
lemma c2062 : R {(33, true), (47, false)} :=
  st hres (c145 R hF hres) (c2061 R hF hres) 48 (by decide)
lemma c2063 : R {(47, true), (48, false)} :=
  st hres (c2061 R hF hres) (c245 R hF hres) 33 (by decide)
lemma c2064 : R {(48, true), (62, false)} :=
  st hres (c2045 R hF hres) (c109 R hF hres) 49 (by decide)
lemma c2065 : R {(47, true), (62, false)} :=
  st hres (c2064 R hF hres) (c2063 R hF hres) 48 (by decide)
lemma c2066 : R {(47, true), (61, false)} :=
  st hres (c189 R hF hres) (c2065 R hF hres) 62 (by decide)
lemma c2067 : R {(61, true), (62, false)} :=
  st hres (c2065 R hF hres) (c133 R hF hres) 47 (by decide)
lemma c2068 : R {(62, true), (76, false)} :=
  st hres (c2043 R hF hres) (c110 R hF hres) 63 (by decide)
lemma c2069 : R {(61, true), (76, false)} :=
  st hres (c2068 R hF hres) (c2067 R hF hres) 62 (by decide)
lemma c2070 : R {(61, true), (75, false)} :=
  st hres (c971 R hF hres) (c2069 R hF hres) 76 (by decide)
lemma c2071 : R {(75, true), (76, false)} :=
  st hres (c2069 R hF hres) (c178 R hF hres) 61 (by decide)
lemma c2072 : R {(90, true), (91, false)} := hF _ (by decide)
lemma c2073 : R {(76, true), (77, false), (91, false)} :=
  st hres (c2072 R hF hres) (c974 R hF hres) 90 (by decide)
lemma c2074 : R {(76, true), (91, false)} :=
  st hres (c2041 R hF hres) (c2073 R hF hres) 77 (by decide)
lemma c2075 : R {(76, true), (90, false)} :=
  st hres (c588 R hF hres) (c2074 R hF hres) 91 (by decide)
lemma c2076 : R {(75, true), (90, false)} :=
  st hres (c2075 R hF hres) (c2071 R hF hres) 76 (by decide)
lemma c2077 : R {(75, true), (89, false)} :=
  st hres (c1032 R hF hres) (c2076 R hF hres) 90 (by decide)
lemma c2078 : R {(74, false), (75, true)} :=
  st hres (c1036 R hF hres) (c2077 R hF hres) 89 (by decide)
lemma c2079 : R {(61, true), (74, false)} :=
  st hres (c2078 R hF hres) (c2070 R hF hres) 75 (by decide)
lemma c2080 : R {(60, false), (61, true)} :=
  st hres (c196 R hF hres) (c2079 R hF hres) 74 (by decide)
lemma c2081 : R {(47, true), (60, false)} :=
  st hres (c2080 R hF hres) (c2066 R hF hres) 61 (by decide)
lemma c2082 : R {(46, false), (47, true)} :=
  st hres (c149 R hF hres) (c2081 R hF hres) 60 (by decide)
lemma c2083 : R {(33, true), (46, false)} :=
  st hres (c2082 R hF hres) (c2062 R hF hres) 47 (by decide)
lemma c2084 : R {(32, false), (33, true)} :=
  st hres (c284 R hF hres) (c2083 R hF hres) 46 (by decide)
lemma c2085 : R {(19, true), (32, false)} :=
  st hres (c2084 R hF hres) (c2058 R hF hres) 33 (by decide)
lemma c2086 : R {(18, false), (19, true)} :=
  st hres (c153 R hF hres) (c2085 R hF hres) 32 (by decide)
lemma c2087 : R {(5, true), (18, false)} :=
  st hres (c2086 R hF hres) (c2054 R hF hres) 19 (by decide)
lemma c2088 : R {(4, true), (18, false)} :=
  st hres (c2087 R hF hres) (c8 R hF hres) 5 (by decide)
lemma c2089 : R {(4, true), (17, false)} :=
  st hres (c158 R hF hres) (c2088 R hF hres) 18 (by decide)
lemma c2090 : R {(3, true), (17, false)} :=
  st hres (c2089 R hF hres) (c7 R hF hres) 4 (by decide)
lemma c2091 : R {(17, false), (30, false)} :=
  st hres (c2090 R hF hres) (c6 R hF hres) 3 (by decide)
lemma c2092 : R {(17, true), (18, false)} :=
  st hres (c2088 R hF hres) (c391 R hF hres) 4 (by decide)
lemma c2093 : R {(18, true), (32, false)} :=
  st hres (c2085 R hF hres) (c393 R hF hres) 19 (by decide)
lemma c2094 : R {(17, true), (32, false)} :=
  st hres (c2093 R hF hres) (c2092 R hF hres) 18 (by decide)
lemma c2095 : R {(17, true), (31, false)} :=
  st hres (c418 R hF hres) (c2094 R hF hres) 32 (by decide)
lemma c2096 : R {(30, false), (31, false)} :=
  st hres (c2095 R hF hres) (c2091 R hF hres) 17 (by decide)
lemma c2097 : R {(31, false), (44, false)} :=
  st hres (c53 R hF hres) (c2096 R hF hres) 30 (by decide)
lemma c2098 : R {(31, true), (32, false)} :=
  st hres (c2094 R hF hres) (c56 R hF hres) 17 (by decide)
lemma c2099 : R {(32, true), (46, false)} :=
  st hres (c2083 R hF hres) (c57 R hF hres) 33 (by decide)
lemma c2100 : R {(31, true), (46, false)} :=
  st hres (c2099 R hF hres) (c2098 R hF hres) 32 (by decide)
lemma c2101 : R {(31, true), (45, false)} :=
  st hres (c162 R hF hres) (c2100 R hF hres) 46 (by decide)
lemma c2102 : R {(44, false), (45, false)} :=
  st hres (c2101 R hF hres) (c2097 R hF hres) 31 (by decide)
lemma c2103 : R {(45, false), (58, false)} :=
  st hres (c54 R hF hres) (c2102 R hF hres) 44 (by decide)
lemma c2104 : R {(45, true), (46, false)} :=
  st hres (c2100 R hF hres) (c240 R hF hres) 31 (by decide)
lemma c2105 : R {(46, true), (60, false)} :=
  st hres (c2081 R hF hres) (c244 R hF hres) 47 (by decide)
lemma c2106 : R {(45, true), (60, false)} :=
  st hres (c2105 R hF hres) (c2104 R hF hres) 46 (by decide)
lemma c2107 : R {(45, true), (59, false)} :=
  st hres (c294 R hF hres) (c2106 R hF hres) 60 (by decide)
lemma c2108 : R {(58, false), (59, false)} :=
  st hres (c2107 R hF hres) (c2103 R hF hres) 45 (by decide)
lemma c2109 : R {(59, false), (72, false)} :=
  st hres (c126 R hF hres) (c2108 R hF hres) 58 (by decide)
lemma c2110 : R {(59, true), (60, false)} :=
  st hres (c2106 R hF hres) (c131 R hF hres) 45 (by decide)
lemma c2111 : R {(60, true), (74, false)} :=
  st hres (c2079 R hF hres) (c132 R hF hres) 61 (by decide)
lemma c2112 : R {(59, true), (74, false)} :=
  st hres (c2111 R hF hres) (c2110 R hF hres) 60 (by decide)
lemma c2113 : R {(59, true), (73, false)} :=
  st hres (c165 R hF hres) (c2112 R hF hres) 74 (by decide)
lemma c2114 : R {(72, false), (73, false)} :=
  st hres (c2113 R hF hres) (c2109 R hF hres) 59 (by decide)
lemma c2115 : R {(73, false), (87, false)} :=
  st hres (c129 R hF hres) (c2114 R hF hres) 72 (by decide)
lemma c2116 : R {(73, true), (74, false)} :=
  st hres (c2112 R hF hres) (c174 R hF hres) 59 (by decide)
lemma c2117 : R {(75, true), (88, false)} :=
  st hres (c1034 R hF hres) (c2077 R hF hres) 89 (by decide)
lemma c2118 : R {(74, true), (88, false)} :=
  st hres (c2117 R hF hres) (c177 R hF hres) 75 (by decide)
lemma c2119 : R {(73, true), (88, false)} :=
  st hres (c2118 R hF hres) (c2116 R hF hres) 74 (by decide)
lemma c2120 : R {(73, true), (87, false)} :=
  st hres (c208 R hF hres) (c2119 R hF hres) 88 (by decide)
lemma c2121 : R {(87, false)} :=
  st hres (c2120 R hF hres) (c2115 R hF hres) 73 (by decide)
lemma c2122 : R {(86, false)} :=
  st hres (c215 R hF hres) (c2121 R hF hres) 87 (by decide)
lemma c2123 : R {(72, false), (86, true)} :=
  st hres (c218 R hF hres) (c2114 R hF hres) 73 (by decide)
lemma c2124 : R {(72, false)} :=
  st hres (c2123 R hF hres) (c2122 R hF hres) 86 (by decide)
lemma c2125 : R {(58, false), (72, true)} :=
  st hres (c301 R hF hres) (c2108 R hF hres) 59 (by decide)
lemma c2126 : R {(44, false), (58, true)} :=
  st hres (c171 R hF hres) (c2102 R hF hres) 45 (by decide)
lemma c2127 : R {(30, false), (44, true)} :=
  st hres (c427 R hF hres) (c2096 R hF hres) 31 (by decide)
lemma c2128 : R {(16, false), (17, false)} :=
  st hres (c2090 R hF hres) (c4 R hF hres) 3 (by decide)
lemma c2129 : R {(16, false), (30, true)} :=
  st hres (c168 R hF hres) (c2128 R hF hres) 17 (by decide)
lemma c2130 : R {(29, false), (30, true)} :=
  st hres (c432 R hF hres) (c2129 R hF hres) 16 (by decide)
lemma c2131 : R {(29, false), (44, true)} :=
  st hres (c2130 R hF hres) (c2127 R hF hres) 30 (by decide)
lemma c2132 : R {(43, false), (44, true)} :=
  st hres (c225 R hF hres) (c2131 R hF hres) 29 (by decide)
lemma c2133 : R {(43, false), (58, true)} :=
  st hres (c2132 R hF hres) (c2126 R hF hres) 44 (by decide)
lemma c2134 : R {(57, false), (58, true)} :=
  st hres (c309 R hF hres) (c2133 R hF hres) 43 (by decide)
lemma c2135 : R {(57, false), (72, true)} :=
  st hres (c2134 R hF hres) (c2125 R hF hres) 58 (by decide)
lemma c2136 : R {(71, false), (72, true)} :=
  st hres (c228 R hF hres) (c2135 R hF hres) 57 (by decide)
lemma c2137 : R {(71, false)} :=
  st hres (c2136 R hF hres) (c2124 R hF hres) 72 (by decide)
lemma c2138 : R {(73, false), (87, true), (88, false)} := hF _ (by decide)
lemma c2139 : R {(87, true), (88, false)} :=
  st hres (c2119 R hF hres) (c2138 R hF hres) 73 (by decide)
lemma c2140 : R {(88, false)} :=
  st hres (c2139 R hF hres) (c2121 R hF hres) 87 (by decide)
lemma c2141 : R {(88, true), (89, false)} := hF _ (by decide)
lemma c2142 : R {(89, false)} :=
  st hres (c2141 R hF hres) (c2140 R hF hres) 88 (by decide)
lemma c2143 : R {(75, false), (89, true), (90, false)} := hF _ (by decide)
lemma c2144 : R {(89, true), (90, false)} :=
  st hres (c2076 R hF hres) (c2143 R hF hres) 75 (by decide)
lemma c2145 : R {(90, false)} :=
  st hres (c2144 R hF hres) (c2142 R hF hres) 89 (by decide)
lemma c2146 : R {(91, false)} :=
  st hres (c2072 R hF hres) (c2145 R hF hres) 90 (by decide)
lemma c2147 : R {(77, false), (91, true), (92, false)} := hF _ (by decide)
lemma c2148 : R {(91, true), (92, false)} :=
  st hres (c2040 R hF hres) (c2147 R hF hres) 77 (by decide)
lemma c2149 : R {(92, false)} :=
  st hres (c2148 R hF hres) (c2146 R hF hres) 91 (by decide)
lemma c2150 : R {(93, false)} :=
  st hres (c568 R hF hres) (c2149 R hF hres) 92 (by decide)
lemma c2151 : R {(79, false), (93, true), (94, false)} := hF _ (by decide)
lemma c2152 : R {(93, true), (94, false)} :=
  st hres (c2006 R hF hres) (c2151 R hF hres) 79 (by decide)
lemma c2153 : R {(94, false)} :=
  st hres (c2152 R hF hres) (c2150 R hF hres) 93 (by decide)
lemma c2154 : R {(95, false)} :=
  st hres (c490 R hF hres) (c2153 R hF hres) 94 (by decide)
lemma c2155 : R {(68, false), (95, true), (96, false)} :=
  st hres (c1856 R hF hres) (c1873 R hF hres) 81 (by decide)
lemma c2156 : R {(95, true), (96, false)} :=
  st hres (c1860 R hF hres) (c2155 R hF hres) 68 (by decide)
lemma c2157 : R {(96, false)} :=
  st hres (c2156 R hF hres) (c2154 R hF hres) 95 (by decide)
lemma c2158 : R {(97, false)} :=
  st hres (c1616 R hF hres) (c2157 R hF hres) 96 (by decide)
lemma c2159 : R {(56, false), (84, false), (97, true)} :=
  st hres (c1829 R hF hres) (c1613 R hF hres) 83 (by decide)
lemma c2160 : R {(84, false), (97, true)} :=
  st hres (c1836 R hF hres) (c2159 R hF hres) 56 (by decide)
lemma c2161 : R {(84, false)} :=
  st hres (c2160 R hF hres) (c2158 R hF hres) 97 (by decide)
lemma c2162 : R {(70, false), (71, true)} :=
  st hres (c320 R hF hres) (c2161 R hF hres) 84 (by decide)
lemma c2163 : R {(70, false)} :=
  st hres (c2162 R hF hres) (c2137 R hF hres) 71 (by decide)
lemma c2164 : R {(57, false)} :=
  st hres (c2135 R hF hres) (c2124 R hF hres) 72 (by decide)
lemma c2165 : R {(43, false), (57, true)} :=
  st hres (c2133 R hF hres) (c125 R hF hres) 58 (by decide)
lemma c2166 : R {(29, false), (43, true)} :=
  st hres (c2131 R hF hres) (c385 R hF hres) 44 (by decide)
lemma c2167 : R {(15, false), (30, true)} :=
  st hres (c222 R hF hres) (c2129 R hF hres) 16 (by decide)
lemma c2168 : R {(15, false), (29, true)} :=
  st hres (c2167 R hF hres) (c52 R hF hres) 30 (by decide)
lemma c2169 : R {(29, true), (42, true)} :=
  st hres (c441 R hF hres) (c2168 R hF hres) 15 (by decide)
lemma c2170 : R {(42, true), (43, true)} :=
  st hres (c2169 R hF hres) (c2166 R hF hres) 29 (by decide)
lemma c2171 : R {(43, true), (56, true)} :=
  st hres (c2170 R hF hres) (c234 R hF hres) 42 (by decide)
lemma c2172 : R {(56, true), (57, true)} :=
  st hres (c2171 R hF hres) (c2165 R hF hres) 43 (by decide)
lemma c2173 : R {(57, true), (70, true)} :=
  st hres (c2172 R hF hres) (c346 R hF hres) 56 (by decide)
lemma c2174 : R {(70, true)} :=
  st hres (c2173 R hF hres) (c2164 R hF hres) 57 (by decide)
lemma c2175 : R ∅ :=
  st hres (c2174 R hF hres) (c2163 R hF hres) 70 (by decide)

end steps

lemma refute (R : Finset (ℕ × Bool) → Prop) (hF : ∀ D ∈ ClsN, R D) (hres : Clo R) :
    R ∅ := c2175 R hF hres

end PEqualNP.Outside.L_lib_28558_aux

theorem PEqualNP.Outside.L_lib_28558 :
(¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
¬ Der (Cls (Ring 7 14) 0 1) 6 ∅)) := by
  intro h
  apply h
  intro R hF hres
  exact PEqualNP.Outside.L_lib_28558_aux.refute R
    (fun D hD => hF D (show D ∈ PEqualNP.Outside.L_lib_28558_aux.ClsF (PEqualNP.Outside.L_lib_28558_aux.RingF 7 14) 0 1 from PEqualNP.Outside.L_lib_28558_aux.cls_eq ▸ hD)) hres
