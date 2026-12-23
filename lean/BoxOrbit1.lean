/-
Proposition 7.2 (the 1 x 1 x 2 box and the cube have no closed saddle connection):
the finite computation with the square-tiled cover, checked by the Lean kernel.

What is formalized.  An origami with `n` squares is a pair of permutations `r`, `u`
of `Fin n` (right and upper neighbour) with a label `lab x ∈ {0,…,7}` (the box vertex at
the bottom-left corner of square `x`) or `8` (a regular point).  The shears act by
`τ₁ : (r, u) ↦ (r, u ∘ r⁻¹)`, `τ₂ : (r, u) ↦ (r ∘ u⁻¹, u)` and their inverses
`(r, u ∘ r)`, `(r ∘ u, u)` (`shear 0 … 3`); squares keep their labels.  Two labelled
origamis are isomorphic (`Iso`) if a permutation of the squares carries `r`, `u` and the
labels of one to those of the other; `IsoU` ignores the labels.  The bottom-left
corners of `x` and `y` are the same point iff `y` is in the orbit of `x` under the
commutator `comm = u ∘ r ∘ u⁻¹ ∘ r⁻¹`; the corner of `x` is singular iff `comm x ≠ x`.
The horizontal saddle connection leaving the corner of a singular square `x` runs
through `r x, r² x, …` to the first square `hEnd x` with a singular corner; it is closed
iff `hEnd x` has the same corner as `x`.  `NoClosed O`: no horizontal saddle connection
of `O` is closed (and every one ends at a singular point).

Data.  The covers `X1`, `X2`, `X3` of the boxes of height `d = 1, 2, 3` (24, 40, 56
squares), the representatives of the orbits, the isomorphisms and the spanning words
below are data produced by the construction of `programs/box_orbit.py`
(`cover(d)`: adjacency of the unit squares of the box surface).  Lean does not verify
that `Xd` is the translation cover of the box surface, nor the reduction of closed
saddle connections of the box to horizontal saddle connections of the origamis in the
orbit (Section 7 of the paper); it verifies everything about the finite objects.
-/
import Mathlib

namespace GG91.Box

structure Ori (n : ℕ) where
  r : Equiv.Perm (Fin n)
  u : Equiv.Perm (Fin n)
  lab : Fin n → ℕ

variable {n : ℕ}

/-- `shear 0 = τ₁`, `shear 1 = τ₂`, `shear 2 = τ₁⁻¹`, `shear 3 = τ₂⁻¹` (on `(r, u)`). -/
def shear (s : Fin 4) (O : Ori n) : Ori n :=
  match s.val with
  | 0 => ⟨O.r, O.u * O.r⁻¹, O.lab⟩
  | 1 => ⟨O.r * O.u⁻¹, O.u, O.lab⟩
  | 2 => ⟨O.r, O.u * O.r, O.lab⟩
  | _ => ⟨O.r * O.u, O.u, O.lab⟩

/-- Apply a word of shears, first letter first. -/
def applyWord : List (Fin 4) → Ori n → Ori n
  | [], O => O
  | s :: w, O => applyWord w (shear s O)

/-- Follow a word in `r` (`true`) and `u` (`false`) from the square `x`. -/
def eval (O : Ori n) : List Bool → Fin n → Fin n
  | [], x => x
  | b :: w, x => eval O w (if b then O.r x else O.u x)

/-- `f` carries `A` to `B` (labels, `r`, `u`). -/
abbrev Intertw (A B : Ori n) (f : Fin n → Fin n) : Prop :=
  ∀ y, B.lab (f y) = A.lab y ∧ B.r (f y) = f (A.r y) ∧ B.u (f y) = f (A.u y)

/-- `f` carries `A` to `B` (`r`, `u`; labels ignored). -/
abbrev IntertwU (A B : Ori n) (f : Fin n → Fin n) : Prop :=
  ∀ y, B.r (f y) = f (A.r y) ∧ B.u (f y) = f (A.u y)

/-- Isomorphism of labelled origamis (relabelling of the squares). -/
def Iso (A B : Ori n) : Prop := ∃ π : Equiv.Perm (Fin n), Intertw A B π

/-- Isomorphism of origamis, labels ignored. -/
def IsoU (A B : Ori n) : Prop := ∃ π : Equiv.Perm (Fin n), IntertwU A B π

theorem Intertw.toU {A B : Ori n} {f : Fin n → Fin n} (h : Intertw A B f) : IntertwU A B f :=
  fun y => ⟨(h y).2.1, (h y).2.2⟩

theorem Iso.toU {A B : Ori n} (h : Iso A B) : IsoU A B :=
  let ⟨π, hπ⟩ := h; ⟨π, hπ.toU⟩

theorem eval_comm {A B : Ori n} {f : Fin n → Fin n} (h : IntertwU A B f) (w : List Bool)
    (x : Fin n) : eval B w (f x) = f (eval A w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => cases b <;> simp [eval, (h x).1, (h x).2, ih]

theorem inv_comm {g g' π : Equiv.Perm (Fin n)} (h : ∀ y, g' (π y) = π (g y)) (x : Fin n) :
    g'⁻¹ (π x) = π (g⁻¹ x) := by
  rw [Equiv.Perm.inv_eq_iff_eq, h]; simp

theorem inv_comm' {g g' π : Equiv.Perm (Fin n)} (h : ∀ y, g' (π y) = π (g y)) (y : Fin n) :
    g (π⁻¹ y) = π⁻¹ (g' y) := by
  rw [Equiv.Perm.eq_inv_iff_eq, ← h]; simp

theorem shear_commU {A B : Ori n} {π : Equiv.Perm (Fin n)} (h : IntertwU A B π) (s : Fin 4) :
    IntertwU (shear s A) (shear s B) π := by
  have hr : ∀ y, B.r (π y) = π (A.r y) := fun y => (h y).1
  have hu : ∀ y, B.u (π y) = π (A.u y) := fun y => (h y).2
  match s with
  | ⟨0, _⟩ =>
    show IntertwU ⟨A.r, A.u * A.r⁻¹, A.lab⟩ ⟨B.r, B.u * B.r⁻¹, B.lab⟩ π
    intro y; constructor <;> simp only [Equiv.Perm.mul_apply, inv_comm hr, hr, hu]
  | ⟨1, _⟩ =>
    show IntertwU ⟨A.r * A.u⁻¹, A.u, A.lab⟩ ⟨B.r * B.u⁻¹, B.u, B.lab⟩ π
    intro y; constructor <;> simp only [Equiv.Perm.mul_apply, inv_comm hu, hr, hu]
  | ⟨2, _⟩ =>
    show IntertwU ⟨A.r, A.u * A.r, A.lab⟩ ⟨B.r, B.u * B.r, B.lab⟩ π
    intro y; constructor <;> simp only [Equiv.Perm.mul_apply, hr, hu]
  | ⟨3, _⟩ =>
    show IntertwU ⟨A.r * A.u, A.u, A.lab⟩ ⟨B.r * B.u, B.u, B.lab⟩ π
    intro y; constructor <;> simp only [Equiv.Perm.mul_apply, hr, hu]

theorem shear_lab (s : Fin 4) (O : Ori n) : (shear s O).lab = O.lab := by
  match s with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem Iso.shear {A B : Ori n} (h : Iso A B) (s : Fin 4) : Iso (shear s A) (shear s B) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π, fun y => ⟨?_, (shear_commU hπ.toU s y).1, (shear_commU hπ.toU s y).2⟩⟩
  rw [shear_lab, shear_lab]; exact (hπ y).1

theorem Iso.trans {A B C : Ori n} (h1 : Iso A B) (h2 : Iso B C) : Iso A C := by
  obtain ⟨π, hπ⟩ := h1
  obtain ⟨ρ, hρ⟩ := h2
  refine ⟨π.trans ρ, fun y => ?_⟩
  simp only [Equiv.trans_apply]
  exact ⟨by rw [(hρ _).1, (hπ y).1], by rw [(hρ _).2.1, (hπ y).2.1],
    by rw [(hρ _).2.2, (hπ y).2.2]⟩

theorem Iso.symm {A B : Ori n} (h : Iso A B) : Iso B A := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π⁻¹, fun y => ⟨?_, inv_comm' (fun y => (hπ y).2.1) y,
    inv_comm' (fun y => (hπ y).2.2) y⟩⟩
  have := (hπ (π⁻¹ y)).1
  rw [show π (π⁻¹ y) = y by simp] at this
  exact this.symm

theorem IsoU.symm {A B : Ori n} (h : IsoU A B) : IsoU B A := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π⁻¹, fun y => ⟨inv_comm' (fun y => (hπ y).1) y, inv_comm' (fun y => (hπ y).2) y⟩⟩

theorem applyWord_append (w : List (Fin 4)) (s : Fin 4) (O : Ori n) :
    applyWord (w ++ [s]) O = shear s (applyWord w O) := by
  induction w generalizing O with
  | nil => rfl
  | cons t w ih => exact ih (shear t O)

/-- If `A` is reached from `X` up to isomorphism and `shear s A ≅ Os j` with `j = i`,
then `Os i` is reached from `X` up to isomorphism. -/
theorem reach_step {m : ℕ} {X A : Ori n} {Os : Fin m → Ori n} {s : Fin 4} {j i : Fin m}
    (hr : ∃ w, Iso (applyWord w X) A) (hiso : Iso (shear s A) (Os j)) (hj : j = i) :
    ∃ w, Iso (applyWord w X) (Os i) := by
  obtain ⟨w, hw⟩ := hr
  refine ⟨w ++ [s], ?_⟩
  rw [applyWord_append, ← hj]
  exact (hw.shear s).trans hiso

/-- A family `Os` containing `X` (up to isomorphism) and closed under the four shears
(up to isomorphism) contains, up to isomorphism, every origami reached from `X`. -/
theorem orbit_all {m : ℕ} (X : Ori n) (Os : Fin m → Ori n) (i0 : Fin m) (h0 : Iso X (Os i0))
    (hcl : ∀ i s, ∃ j, Iso (shear s (Os i)) (Os j)) :
    ∀ w, ∃ i, Iso (applyWord w X) (Os i) := by
  suffices H : ∀ w (O : Ori n) (i : Fin m), Iso O (Os i) → ∃ j, Iso (applyWord w O) (Os j) from
    fun w => H w X i0 h0
  intro w
  induction w with
  | nil => exact fun O i h => ⟨i, h⟩
  | cons s w ih =>
    intro O i h
    obtain ⟨j, hj⟩ := hcl i s
    exact ih (shear s O) j ((h.shear s).trans hj)

/-! ### Building permutations from tables -/

/-- Entry `x` of a table, as an element of `Fin n`. -/
def ofL [NeZero n] (l : List ℕ) (x : Fin n) : Fin n :=
  ⟨l.getD x.val 0 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- The tables `l`, `l'` are mutually inverse permutations of `Fin n`. -/
abbrev PermOK (n : ℕ) [NeZero n] (l l' : List ℕ) : Prop :=
  ∀ x : Fin n, ofL l' (ofL l x) = x ∧ ofL l (ofL l' x) = x

def mkPerm [NeZero n] (l l' : List ℕ) (h : PermOK n l l') : Equiv.Perm (Fin n) :=
  ⟨ofL l, ofL l', fun x => (h x).1, fun x => (h x).2⟩

/-- The tables `p`, `q` give an isomorphism `A ≅ B`. -/
abbrev IsoByL [NeZero n] (A B : Ori n) (p q : List ℕ) : Prop :=
  PermOK n p q ∧ Intertw A B (ofL p)

abbrev IsoByLU [NeZero n] (A B : Ori n) (p q : List ℕ) : Prop :=
  PermOK n p q ∧ IntertwU A B (ofL p)

theorem IsoByL.iso [NeZero n] {A B : Ori n} {p q : List ℕ} (h : IsoByL A B p q) : Iso A B :=
  ⟨mkPerm p q h.1, h.2⟩

theorem IsoByLU.iso [NeZero n] {A B : Ori n} {p q : List ℕ} (h : IsoByLU A B p q) : IsoU A B :=
  ⟨mkPerm p q h.1, h.2⟩

/-! ### Corners and horizontal saddle connections -/

/-- The commutator `u ∘ r ∘ u⁻¹ ∘ r⁻¹`: the square turned around the bottom-left corner. -/
def comm (O : Ori n) (x : Fin n) : Fin n := O.u (O.r (O.u⁻¹ (O.r⁻¹ x)))

/-- Walk to the right until a square with a singular bottom-left corner (fuel `k`). -/
def walk (O : Ori n) : ℕ → Fin n → Fin n
  | 0, y => y
  | k + 1, y => if comm O y ≠ y then y else walk O k (O.r y)

/-- End square of the horizontal saddle connection leaving the corner of `x`. -/
def hEnd (O : Ori n) (x : Fin n) : Fin n := walk O n (O.r x)

/-- Every horizontal saddle connection (from the corner of every singular square `x`) ends at a
singular corner and not at the corner of `x`. -/
abbrev NoClosed (O : Ori n) : Prop :=
  ∀ x : Fin n, comm O x ≠ x →
    comm O (hEnd O x) ≠ hEnd O x ∧ ∀ k : Fin n, (comm O)^[k.val] x ≠ hEnd O x

theorem comm_comm {A B : Ori n} {π : Equiv.Perm (Fin n)} (h : IntertwU A B π) (x : Fin n) :
    comm B (π x) = π (comm A x) := by
  have hr : ∀ y, B.r (π y) = π (A.r y) := fun y => (h y).1
  have hu : ∀ y, B.u (π y) = π (A.u y) := fun y => (h y).2
  unfold comm; rw [inv_comm hr, inv_comm hu, hr, hu]

theorem walk_comm {A B : Ori n} {π : Equiv.Perm (Fin n)} (h : IntertwU A B π) (k : ℕ)
    (y : Fin n) : walk B k (π y) = π (walk A k y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [walk, comm_comm h, ne_eq, π.injective.eq_iff, (h y).1, ih]
    split_ifs <;> rfl

theorem noClosed_of_iso {A B : Ori n} (h : IsoU A B) (hB : NoClosed B) : NoClosed A := by
  obtain ⟨π, hπ⟩ := h
  have he : ∀ x, hEnd B (π x) = π (hEnd A x) := fun x => by
    unfold hEnd; rw [(hπ x).1, walk_comm hπ]
  have hsc : Function.Semiconj π (comm A) (comm B) := fun x => (comm_comm hπ x).symm
  intro x hx
  have hx' : comm B (π x) ≠ π x := by rw [comm_comm hπ]; exact fun e => hx (π.injective e)
  obtain ⟨h1, h2⟩ := hB (π x) hx'
  rw [he, comm_comm hπ] at h1
  refine ⟨fun e => h1 (congrArg π e), fun k e => h2 k ?_⟩
  rw [he, ← e, hsc.iterate_right k x]

/-! ### Non-isomorphism from a spanning family of words -/

/-- Word `W y` leads from `x0` to `y`, for every square `y`. -/
abbrev SpanOK (A : Ori n) (x0 : Fin n) (W : List (List Bool)) : Prop :=
  ∀ y : Fin n, eval A (W.getD y.val []) x0 = y

/-- An isomorphism `π : A ≅ B` is determined by `π x0`: it is `y ↦ eval B (W y) (π x0)`, and
`π x0` has the label of `x0`.  So if no candidate `t` works, `A` and `B` are not isomorphic. -/
theorem not_iso_of_span {A B : Ori n} {x0 : Fin n} {W : List (List Bool)} (hs : SpanOK A x0 W)
    (h : ∀ t : Fin n, B.lab t ≠ A.lab x0 ∨
      ¬ Intertw A B (fun y => eval B (W.getD y.val []) t)) : ¬ Iso A B := by
  rintro ⟨π, hπ⟩
  have e : (fun y => eval B (W.getD y.val []) (π x0)) = π := by
    funext y; rw [eval_comm hπ.toU, hs y]
  rcases h (π x0) with h1 | h1
  · exact h1 (hπ x0).1
  · rw [e] at h1; exact h1 hπ

/-- Unlabelled version; `π x0` is singular when `x0` is. -/
theorem not_isoU_of_span {A B : Ori n} {x0 : Fin n} {W : List (List Bool)} (hs : SpanOK A x0 W)
    (hx0 : comm A x0 ≠ x0)
    (h : ∀ t : Fin n, comm B t = t ∨
      ¬ IntertwU A B (fun y => eval B (W.getD y.val []) t)) : ¬ IsoU A B := by
  rintro ⟨π, hπ⟩
  have e : (fun y => eval B (W.getD y.val []) (π x0)) = π := by
    funext y; rw [eval_comm hπ, hs y]
  rcases h (π x0) with h1 | h1
  · rw [comm_comm hπ] at h1; exact hx0 (π.injective h1)
  · rw [e] at h1; exact h1 hπ

/-- Transfer to the whole orbit. -/
theorem noClosed_all {m : ℕ} (X : Ori n) (Os : Fin m → Ori n)
    (hall : ∀ w, ∃ i, Iso (applyWord w X) (Os i)) (hno : ∀ i, NoClosed (Os i)) :
    ∀ w, NoClosed (applyWord w X) := fun w =>
  let ⟨i, hi⟩ := hall w; noClosed_of_iso hi.toU (hno i)


/-! ## Box of height 1: 24 squares, 9 labelled origamis in the orbit -/

namespace S1

/-- Tables `r` of the orbit representatives; row 0 is the cover `X1`. -/
def RT : List (List ℕ) := [
  [20, 8, 19, 15, 13, 17, 10, 22, 4, 16, 3, 23, 21, 1, 18, 6, 12, 0, 11, 7, 5, 9, 2, 14],
  [20, 8, 19, 15, 13, 17, 10, 22, 4, 16, 3, 23, 21, 1, 18, 6, 12, 0, 11, 7, 5, 9, 2, 14],
  [23, 11, 18, 14, 12, 16, 9, 21, 7, 19, 2, 22, 20, 0, 17, 5, 15, 3, 10, 6, 4, 8, 1, 13],
  [20, 8, 19, 15, 13, 17, 10, 22, 4, 16, 3, 23, 21, 1, 18, 6, 12, 0, 11, 7, 5, 9, 2, 14],
  [21, 9, 16, 12, 14, 18, 11, 23, 5, 17, 0, 20, 22, 2, 19, 7, 13, 1, 8, 4, 6, 10, 3, 15],
  [20, 8, 19, 15, 13, 17, 10, 22, 4, 16, 3, 23, 21, 1, 18, 6, 12, 0, 11, 7, 5, 9, 2, 14],
  [14, 23, 11, 18, 21, 12, 16, 9, 22, 7, 19, 2, 5, 20, 0, 17, 6, 15, 3, 10, 13, 4, 8, 1],
  [23, 11, 18, 14, 12, 16, 9, 21, 7, 19, 2, 22, 20, 0, 17, 5, 15, 3, 10, 6, 4, 8, 1, 13],
  [22, 10, 17, 13, 15, 19, 8, 20, 6, 18, 1, 21, 23, 3, 16, 4, 14, 2, 9, 5, 7, 11, 0, 12]]
def RIT : List (List ℕ) := [
  [17, 13, 22, 10, 8, 20, 15, 19, 1, 21, 6, 18, 16, 4, 23, 3, 9, 5, 14, 2, 0, 12, 7, 11],
  [17, 13, 22, 10, 8, 20, 15, 19, 1, 21, 6, 18, 16, 4, 23, 3, 9, 5, 14, 2, 0, 12, 7, 11],
  [13, 22, 10, 17, 20, 15, 19, 8, 21, 6, 18, 1, 4, 23, 3, 16, 5, 14, 2, 9, 12, 7, 11, 0],
  [17, 13, 22, 10, 8, 20, 15, 19, 1, 21, 6, 18, 16, 4, 23, 3, 9, 5, 14, 2, 0, 12, 7, 11],
  [10, 17, 13, 22, 19, 8, 20, 15, 18, 1, 21, 6, 3, 16, 4, 23, 2, 9, 5, 14, 11, 0, 12, 7],
  [17, 13, 22, 10, 8, 20, 15, 19, 1, 21, 6, 18, 16, 4, 23, 3, 9, 5, 14, 2, 0, 12, 7, 11],
  [14, 23, 11, 18, 21, 12, 16, 9, 22, 7, 19, 2, 5, 20, 0, 17, 6, 15, 3, 10, 13, 4, 8, 1],
  [13, 22, 10, 17, 20, 15, 19, 8, 21, 6, 18, 1, 4, 23, 3, 16, 5, 14, 2, 9, 12, 7, 11, 0],
  [22, 10, 17, 13, 15, 19, 8, 20, 6, 18, 1, 21, 23, 3, 16, 4, 14, 2, 9, 5, 7, 11, 0, 12]]
def UT : List (List ℕ) := [
  [12, 21, 9, 16, 23, 14, 18, 11, 20, 5, 17, 0, 7, 22, 2, 19, 4, 13, 1, 8, 15, 6, 10, 3],
  [13, 22, 10, 17, 20, 15, 19, 8, 21, 6, 18, 1, 4, 23, 3, 16, 5, 14, 2, 9, 12, 7, 11, 0],
  [12, 21, 9, 16, 23, 14, 18, 11, 20, 5, 17, 0, 7, 22, 2, 19, 4, 13, 1, 8, 15, 6, 10, 3],
  [15, 20, 8, 19, 22, 13, 17, 10, 23, 4, 16, 3, 6, 21, 1, 18, 7, 12, 0, 11, 14, 5, 9, 2],
  [12, 21, 9, 16, 23, 14, 18, 11, 20, 5, 17, 0, 7, 22, 2, 19, 4, 13, 1, 8, 15, 6, 10, 3],
  [14, 23, 11, 18, 21, 12, 16, 9, 22, 7, 19, 2, 5, 20, 0, 17, 6, 15, 3, 10, 13, 4, 8, 1],
  [13, 22, 10, 17, 20, 15, 19, 8, 21, 6, 18, 1, 4, 23, 3, 16, 5, 14, 2, 9, 12, 7, 11, 0],
  [22, 10, 17, 13, 15, 19, 8, 20, 6, 18, 1, 21, 23, 3, 16, 4, 14, 2, 9, 5, 7, 11, 0, 12],
  [12, 21, 9, 16, 23, 14, 18, 11, 20, 5, 17, 0, 7, 22, 2, 19, 4, 13, 1, 8, 15, 6, 10, 3]]
def UIT : List (List ℕ) := [
  [11, 18, 14, 23, 16, 9, 21, 12, 19, 2, 22, 7, 0, 17, 5, 20, 3, 10, 6, 15, 8, 1, 13, 4],
  [23, 11, 18, 14, 12, 16, 9, 21, 7, 19, 2, 22, 20, 0, 17, 5, 15, 3, 10, 6, 4, 8, 1, 13],
  [11, 18, 14, 23, 16, 9, 21, 12, 19, 2, 22, 7, 0, 17, 5, 20, 3, 10, 6, 15, 8, 1, 13, 4],
  [18, 14, 23, 11, 9, 21, 12, 16, 2, 22, 7, 19, 17, 5, 20, 0, 10, 6, 15, 3, 1, 13, 4, 8],
  [11, 18, 14, 23, 16, 9, 21, 12, 19, 2, 22, 7, 0, 17, 5, 20, 3, 10, 6, 15, 8, 1, 13, 4],
  [14, 23, 11, 18, 21, 12, 16, 9, 22, 7, 19, 2, 5, 20, 0, 17, 6, 15, 3, 10, 13, 4, 8, 1],
  [23, 11, 18, 14, 12, 16, 9, 21, 7, 19, 2, 22, 20, 0, 17, 5, 15, 3, 10, 6, 4, 8, 1, 13],
  [22, 10, 17, 13, 15, 19, 8, 20, 6, 18, 1, 21, 23, 3, 16, 4, 14, 2, 9, 5, 7, 11, 0, 12],
  [11, 18, 14, 23, 16, 9, 21, 12, 19, 2, 22, 7, 0, 17, 5, 20, 3, 10, 6, 15, 8, 1, 13, 4]]
/-- Labels: box vertex `0…7` at the bottom-left corner, `8` for a regular point. -/
def LT : List (List ℕ) := [
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5],
  [0, 2, 3, 1, 4, 5, 7, 6, 0, 1, 5, 4, 2, 6, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5]]
theorem perm_ok_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 6 →
    PermOK 24 (RT.getD i.val []) (RIT.getD i.val []) ∧ PermOK 24 (UT.getD i.val []) (UIT.getD i.val []) := by
  decide +kernel

theorem perm_ok_c1 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 9 →
    PermOK 24 (RT.getD i.val []) (RIT.getD i.val []) ∧ PermOK 24 (UT.getD i.val []) (UIT.getD i.val []) := by
  decide +kernel

theorem perm_ok : ∀ i : Fin 9,
    PermOK 24 (RT.getD i.val []) (RIT.getD i.val []) ∧ PermOK 24 (UT.getD i.val []) (UIT.getD i.val []) := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 6
  · exact perm_ok_c0 i (by omega) h0
  exact perm_ok_c1 i (by omega) (by omega)


/-- The `9` representatives. -/
def Os (i : Fin 9) : Ori 24 :=
  ⟨mkPerm _ _ (perm_ok i).1, mkPerm _ _ (perm_ok i).2, fun x => (LT.getD i.val []).getD x.val 8⟩

/-- Image table: `shear s (Os i) ≅ Os (J i s)`. -/
def JT : List (List ℕ) := [
  [1, 2, 3, 4],
  [5, 6, 0, 3],
  [7, 8, 4, 0],
  [0, 1, 5, 6],
  [2, 0, 7, 8],
  [3, 7, 1, 7],
  [8, 3, 8, 1],
  [4, 5, 2, 5],
  [6, 4, 6, 2]]
def PT : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]
def QT : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [16, 12, 21, 9, 11, 23, 14, 18, 0, 20, 5, 17, 19, 7, 22, 2, 8, 4, 13, 1, 3, 15, 6, 10],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [8, 19, 15, 20, 17, 10, 22, 13, 16, 3, 23, 4, 1, 18, 6, 21, 0, 11, 7, 12, 9, 2, 14, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]

def Jf (i : Fin 9) (s : Fin 4) : Fin 9 :=
  ⟨(JT.getD i.val []).getD s.val 0 % 9, Nat.mod_lt _ (by norm_num)⟩


theorem closure_check_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 6 →
    ∀ s : Fin 4, IsoByL (shear s (Os i)) (Os (Jf i s)) (PT.getD (4 * i.val + s.val) []) (QT.getD (4 * i.val + s.val) []) := by
  decide +kernel

theorem closure_check_c1 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 9 →
    ∀ s : Fin 4, IsoByL (shear s (Os i)) (Os (Jf i s)) (PT.getD (4 * i.val + s.val) []) (QT.getD (4 * i.val + s.val) []) := by
  decide +kernel

/-- Closure under the four shears, with explicit isomorphisms (kernel check). -/
theorem closure_check : ∀ i : Fin 9,
    ∀ s : Fin 4, IsoByL (shear s (Os i)) (Os (Jf i s)) (PT.getD (4 * i.val + s.val) []) (QT.getD (4 * i.val + s.val) []) := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 6
  · exact closure_check_c0 i (by omega) h0
  exact closure_check_c1 i (by omega) (by omega)

def X0T : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0]
def SpanT : List (List (List Bool)) := [
  [[], [true, true, true, false, true], [true, true, false, false], [true, false, true, true, true], [true, false, false, false, true], [true, true], [true, false, true], [false, false], [true, false, false, false], [false, true, true], [true, false, true, true], [false, false, false], [false], [true, true, true, false], [true, true, false], [true, false], [false, true, true, true], [true, true, true], [true, true, false, true], [true, false, false], [true], [false, true], [false, false, true], [false, false, false, true]],
  [[], [false, true], [false, true, false, true], [false, false, true, false], [true, false, false], [true, true], [true, true, false, true], [true, false, true, false], [false, true, true], [true, false, true, true], [true, true, false, true, true], [false, true, false, false], [true, false], [false], [false, false, true], [true, true, false], [true, true, false, false], [true, true, true], [false, false, true, true], [true, true, false, true, false], [true], [true, false, true], [false, true, false], [false, false]],
  [[], [true, true, false, true], [true, false, true, false], [true, false], [false, true, true], [false, true, false, true], [false, false, true, false], [false, false], [false, false, true, true], [true, false, true, false, false], [true, true, false, false], [false, false, false], [false], [true, true], [true, false, true], [false, true, false], [true, false, false], [true, false, true, true], [true, false, true, false, true], [false, true, false, false], [false, true], [false, false, true], [true, true, false], [true]],
  [[], [true, false, false], [false, false, true, true, false], [false, true, true, true], [true, false, false, true, true], [true, true], [false, true], [false, true, true, false, false], [true, false, false, true], [true, true, false, false, true], [false, true, true], [false, false, true], [true, true, true, false], [true, true, false], [true, false], [false], [false, true, true, false], [true, true, true], [false, false], [false, true, true, true, false], [true], [true, true, false, false], [true, false, false, true, true, false], [false, false, true, true]],
  [[], [true, true, false, true], [true, true, false, false, true], [false, true, true], [false, true, true, false, false], [true, false, false, true, true], [true, false], [false, false], [true, false, false, true], [true, true, false, true, true], [true, true], [true, false, true], [false], [true, true, false, false], [true, false, false, true, true, false], [false, false, true, true], [false, true, true, false], [true, true, false], [true, false, false], [false, false, true, true, false], [true, false, true, true], [true], [false, true], [false, false, true]],
  [[], [true, false, true], [false, true, true, false], [false, true, false], [true, true, false, true, false], [true, true], [true, true, true, false, true], [true, true, false, true, true, false], [true, false, true, true], [true, true, false, true, true], [true, true, true, false, true, true], [false, true, true], [true, true, false], [true, false], [false], [true, true, true, false], [true, true, true, false, true, false], [true, true, true], [false, true], [false, true, true, false, true], [true], [true, true, false, true], [true, false, true, true, false], [true, false, true, false]],
  [[], [false, false, true], [true, false, true, false], [true, false], [false, true, false, false], [false, true, false, true], [true, false, false, true, false, true], [false, true, false, false, true, false], [false, false, true, false, true], [true, false, true, false, false, true, false], [true, false, true, false, false], [true, false, true, false, true], [false, true, false], [false], [true], [true, false, false, true], [true, false, false, true, false], [true, false, false], [true, false, true], [true, false, true, false, false, true], [false, true], [false, true, false, false, true], [false, false, true, false], [false, false]],
  [[], [false, true], [false, true, false, true], [true, true, false], [true, false, true, true], [true, false, true, true, false, true], [false, true, true, false, true, false], [true, false, true, false], [false, true, true, false, true], [false, true, false, true, true, false], [false, true, false], [false, true, true], [true, false], [true, true], [true, true, false, true], [true, false, true, true, false], [true, true, false, true, false], [true, true, false, true, true], [false, true, false, true, true], [true, false, true, true, false, true, false], [true, false, true], [false, true, true, false], [false], [true]],
  [[], [true, false, true], [true, false, false, true], [false, true, false], [false, true, false, false, false], [true, false, false, true, false, false], [true, false, true, false, false], [false, false], [true, false, true, false, false, true], [true, false, false, true, false], [true, false], [false, false, false], [false], [true, false, false, false], [false, true, false, false, true], [false, false, true, false], [false, true, false, false], [true, false, false], [true, false, true, false, false, false], [false, false, true, false, false], [false, false, true], [true, false, true, false], [true], [false, true]]]

def x0 (i : Fin 9) : Fin 24 := ⟨X0T.getD i.val 0 % 24, Nat.mod_lt _ (by norm_num)⟩


theorem span_check_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 6 →
    SpanOK (Os i) (x0 i) (SpanT.getD i.val []) := by
  decide +kernel

theorem span_check_c1 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 9 →
    SpanOK (Os i) (x0 i) (SpanT.getD i.val []) := by
  decide +kernel

theorem span_check : ∀ i : Fin 9,
    SpanOK (Os i) (x0 i) (SpanT.getD i.val []) := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 6
  · exact span_check_c0 i (by omega) h0
  exact span_check_c1 i (by omega) (by omega)

theorem x0_sing_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 6 →
    comm (Os i) (x0 i) ≠ x0 i := by
  decide +kernel

theorem x0_sing_c1 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 9 →
    comm (Os i) (x0 i) ≠ x0 i := by
  decide +kernel

theorem x0_sing : ∀ i : Fin 9,
    comm (Os i) (x0 i) ≠ x0 i := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 6
  · exact x0_sing_c0 i (by omega) h0
  exact x0_sing_c1 i (by omega) (by omega)

theorem distinct_check_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 1 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c1 : ∀ i : Fin 9, 1 ≤ i.val → i.val < 2 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c2 : ∀ i : Fin 9, 2 ≤ i.val → i.val < 3 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c3 : ∀ i : Fin 9, 3 ≤ i.val → i.val < 4 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c4 : ∀ i : Fin 9, 4 ≤ i.val → i.val < 5 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c5 : ∀ i : Fin 9, 5 ≤ i.val → i.val < 6 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c6 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 7 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c7 : ∀ i : Fin 9, 7 ≤ i.val → i.val < 8 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check_c8 : ∀ i : Fin 9, 8 ≤ i.val → i.val < 9 →
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  decide +kernel

theorem distinct_check : ∀ i : Fin 9,
    ∀ j : Fin 9, i < j → ∀ t : Fin 24, (Os j).lab t ≠ (Os i).lab (x0 i) ∨ ¬ Intertw (Os i) (Os j) (fun y => eval (Os j) ((SpanT.getD i.val []).getD y.val []) t) := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 1
  · exact distinct_check_c0 i (by omega) h0
  by_cases h1 : i.val < 2
  · exact distinct_check_c1 i (by omega) h1
  by_cases h2 : i.val < 3
  · exact distinct_check_c2 i (by omega) h2
  by_cases h3 : i.val < 4
  · exact distinct_check_c3 i (by omega) h3
  by_cases h4 : i.val < 5
  · exact distinct_check_c4 i (by omega) h4
  by_cases h5 : i.val < 6
  · exact distinct_check_c5 i (by omega) h5
  by_cases h6 : i.val < 7
  · exact distinct_check_c6 i (by omega) h6
  by_cases h7 : i.val < 8
  · exact distinct_check_c7 i (by omega) h7
  exact distinct_check_c8 i (by omega) (by omega)

/-- Representatives of the classes up to relabelling. -/
def RepT : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def UJT : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def UPT : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]
def UQT : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]

def rep (k : Fin 9) : Fin 9 := ⟨RepT.getD k.val 0 % 9, Nat.mod_lt _ (by norm_num)⟩
def UJ (i : Fin 9) : Fin 9 := ⟨UJT.getD i.val 0 % 9, Nat.mod_lt _ (by norm_num)⟩

/-- The cover `X1` of the box of height 1 (row 0 of the tables). -/
def X : Ori 24 := Os 0

/-- The singular corners of `X1` are exactly the corners carrying a box-vertex label. -/
theorem X_singular : ∀ x : Fin 24, (comm X x ≠ x ↔ X.lab x ≠ 8) := by decide +kernel

theorem unl_check_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 6 →
    IsoByLU (Os i) (Os (rep (UJ i))) (UPT.getD i.val []) (UQT.getD i.val []) := by
  decide +kernel

theorem unl_check_c1 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 9 →
    IsoByLU (Os i) (Os (rep (UJ i))) (UPT.getD i.val []) (UQT.getD i.val []) := by
  decide +kernel

theorem unl_check : ∀ i : Fin 9,
    IsoByLU (Os i) (Os (rep (UJ i))) (UPT.getD i.val []) (UQT.getD i.val []) := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 6
  · exact unl_check_c0 i (by omega) h0
  exact unl_check_c1 i (by omega) (by omega)

theorem unl_distinct_check_c0 : ∀ k : Fin 9, 0 ≤ k.val → k.val < 1 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c1 : ∀ k : Fin 9, 1 ≤ k.val → k.val < 2 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c2 : ∀ k : Fin 9, 2 ≤ k.val → k.val < 3 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c3 : ∀ k : Fin 9, 3 ≤ k.val → k.val < 4 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c4 : ∀ k : Fin 9, 4 ≤ k.val → k.val < 5 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c5 : ∀ k : Fin 9, 5 ≤ k.val → k.val < 6 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c6 : ∀ k : Fin 9, 6 ≤ k.val → k.val < 7 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c7 : ∀ k : Fin 9, 7 ≤ k.val → k.val < 8 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check_c8 : ∀ k : Fin 9, 8 ≤ k.val → k.val < 9 →
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  decide +kernel

theorem unl_distinct_check : ∀ k : Fin 9,
    ∀ k' : Fin 9, k < k' → ∀ t : Fin 24, comm (Os (rep k')) t = t ∨ ¬ IntertwU (Os (rep k)) (Os (rep k')) (fun y => eval (Os (rep k')) ((SpanT.getD (rep k).val []).getD y.val []) t) := by
  intro k
  have hlt := k.isLt
  by_cases h0 : k.val < 1
  · exact unl_distinct_check_c0 k (by omega) h0
  by_cases h1 : k.val < 2
  · exact unl_distinct_check_c1 k (by omega) h1
  by_cases h2 : k.val < 3
  · exact unl_distinct_check_c2 k (by omega) h2
  by_cases h3 : k.val < 4
  · exact unl_distinct_check_c3 k (by omega) h3
  by_cases h4 : k.val < 5
  · exact unl_distinct_check_c4 k (by omega) h4
  by_cases h5 : k.val < 6
  · exact unl_distinct_check_c5 k (by omega) h5
  by_cases h6 : k.val < 7
  · exact unl_distinct_check_c6 k (by omega) h6
  by_cases h7 : k.val < 8
  · exact unl_distinct_check_c7 k (by omega) h7
  exact unl_distinct_check_c8 k (by omega) (by omega)

theorem noClosed_check_c0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 6 →
    NoClosed (Os i) := by
  decide +kernel

theorem noClosed_check_c1 : ∀ i : Fin 9, 6 ≤ i.val → i.val < 9 →
    NoClosed (Os i) := by
  decide +kernel

/-- Every horizontal saddle connection of every representative ends at a singular corner
different from its starting corner (kernel check). -/
theorem noClosed_check : ∀ i : Fin 9,
    NoClosed (Os i) := by
  intro i
  have hlt := i.isLt
  by_cases h0 : i.val < 6
  · exact noClosed_check_c0 i (by omega) h0
  exact noClosed_check_c1 i (by omega) (by omega)

theorem reach_all : ∀ i : Fin 9, ∃ w, Iso (applyWord w X) (Os i) := by
  have r0 : ∃ w, Iso (applyWord w X) (Os 0) := ⟨[], ⟨1, fun y => ⟨rfl, rfl, rfl⟩⟩⟩
  have r1 : ∃ w, Iso (applyWord w X) (Os 1) :=
    reach_step r0 (IsoByL.iso (closure_check 0 0)) (by decide)
  have r2 : ∃ w, Iso (applyWord w X) (Os 2) :=
    reach_step r0 (IsoByL.iso (closure_check 0 1)) (by decide)
  have r3 : ∃ w, Iso (applyWord w X) (Os 3) :=
    reach_step r0 (IsoByL.iso (closure_check 0 2)) (by decide)
  have r4 : ∃ w, Iso (applyWord w X) (Os 4) :=
    reach_step r0 (IsoByL.iso (closure_check 0 3)) (by decide)
  have r5 : ∃ w, Iso (applyWord w X) (Os 5) :=
    reach_step r1 (IsoByL.iso (closure_check 1 0)) (by decide)
  have r6 : ∃ w, Iso (applyWord w X) (Os 6) :=
    reach_step r1 (IsoByL.iso (closure_check 1 1)) (by decide)
  have r7 : ∃ w, Iso (applyWord w X) (Os 7) :=
    reach_step r2 (IsoByL.iso (closure_check 2 0)) (by decide)
  have r8 : ∃ w, Iso (applyWord w X) (Os 8) :=
    reach_step r2 (IsoByL.iso (closure_check 2 1)) (by decide)
  intro i; fin_cases i
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8]

theorem closed_under : ∀ (i : Fin 9) (s : Fin 4), ∃ j, Iso (shear s (Os i)) (Os j) :=
  fun i s => ⟨Jf i s, IsoByL.iso (closure_check i s)⟩

/-- **The orbit.** Every origami obtained from `X1` by a word in `τ₁, τ₂, τ₁⁻¹, τ₂⁻¹` is
isomorphic (with labels) to one of the `9` representatives, each representative is
obtained in this way, and no two representatives are isomorphic. -/
theorem orbit :
    (∀ w : List (Fin 4), ∃ i, Iso (applyWord w X) (Os i)) ∧
    (∀ i, ∃ w : List (Fin 4), Iso (applyWord w X) (Os i)) ∧
    (∀ i j, i ≠ j → ¬ Iso (Os i) (Os j)) := by
  refine ⟨orbit_all X Os 0 ⟨1, fun y => ⟨rfl, rfl, rfl⟩⟩ closed_under, reach_all, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact not_iso_of_span (span_check i) (distinct_check i j h)
  · exact fun hiso => not_iso_of_span (span_check j) (distinct_check j i h) hiso.symm

/-- **Up to relabelling.** The `9` representatives fall into exactly `9` classes of
`IsoU` (isomorphism ignoring the labels): every one is `IsoU` to some `Os (rep k)`, and the
`Os (rep k)` are pairwise not `IsoU`. -/
theorem orbit_unlabelled :
    (∀ i, ∃ k : Fin 9, IsoU (Os i) (Os (rep k))) ∧
    (∀ k k' : Fin 9, k ≠ k' → ¬ IsoU (Os (rep k)) (Os (rep k'))) := by
  refine ⟨fun i => ⟨UJ i, IsoByLU.iso (unl_check i)⟩, ?_⟩
  intro k k' hk
  rcases lt_or_gt_of_ne hk with h | h
  · exact not_isoU_of_span (span_check (rep k)) (x0_sing (rep k)) (unl_distinct_check k k' h)
  · exact fun hiso => not_isoU_of_span (span_check (rep k')) (x0_sing (rep k')) (unl_distinct_check k' k h) hiso.symm

/-- **No closed horizontal saddle connection** in any origami of the orbit of `X1`. -/
theorem noClosed_orbit : ∀ w : List (Fin 4), NoClosed (applyWord w X) :=
  noClosed_all X Os orbit.1 noClosed_check

end S1

/-! ## Box of height 3: a positive control (56 squares) -/

namespace S3

def R3 : List ℕ := [4, 24, 51, 39, 8, 28, 2, 43, 52, 32, 6, 47, 37, 49, 26, 19, 41, 13, 30, 23, 45, 17, 34, 54, 12, 48, 3, 31, 16, 25, 7, 35, 20, 29, 11, 55, 40, 1, 50, 14, 44, 5, 38, 18, 53, 9, 42, 22, 36, 0, 27, 15, 21, 33, 10, 46]
def RI3 : List ℕ := [49, 37, 6, 26, 0, 41, 10, 30, 4, 45, 54, 34, 24, 17, 39, 51, 28, 21, 43, 15, 32, 52, 47, 19, 1, 29, 14, 50, 5, 33, 18, 27, 9, 53, 22, 31, 48, 12, 42, 3, 36, 16, 46, 7, 40, 20, 55, 11, 25, 13, 38, 2, 8, 44, 23, 35]
def U3 : List ℕ := [36, 5, 25, 48, 40, 9, 29, 3, 44, 53, 33, 7, 16, 38, 50, 27, 20, 42, 14, 31, 55, 46, 18, 35, 28, 13, 49, 0, 32, 17, 26, 4, 52, 21, 30, 8, 15, 41, 2, 51, 19, 45, 6, 39, 23, 54, 10, 43, 12, 37, 1, 24, 47, 22, 34, 11]
def UI3 : List ℕ := [27, 50, 38, 7, 31, 1, 42, 11, 35, 5, 46, 55, 48, 25, 18, 36, 12, 29, 22, 40, 16, 33, 53, 44, 51, 2, 30, 15, 24, 6, 34, 19, 28, 10, 54, 23, 0, 49, 13, 43, 4, 37, 17, 47, 8, 41, 21, 52, 3, 26, 14, 39, 32, 9, 45, 20]
def L3 : List ℕ := [0, 2, 8, 8, 8, 8, 8, 8, 8, 8, 3, 1, 4, 8, 8, 6, 8, 8, 8, 8, 8, 5, 7, 8, 0, 8, 8, 4, 8, 8, 8, 8, 8, 1, 5, 8, 2, 6, 8, 8, 8, 8, 8, 8, 8, 8, 7, 3, 0, 4, 6, 2, 1, 3, 7, 5]

theorem perm_ok3 : PermOK 56 R3 RI3 ∧ PermOK 56 U3 UI3 := by decide +kernel

/-- The cover `X3` of the box of height 3. -/
def X : Ori 56 := ⟨mkPerm _ _ perm_ok3.1, mkPerm _ _ perm_ok3.2, fun x => L3.getD x.val 8⟩

/-- Some origami in the orbit of `X3` has a closed horizontal saddle connection. -/
theorem closed_exists : ¬ NoClosed (applyWord [0, 0, 0, 1, 1] X) := by decide +kernel

end S3


end GG91.Box

#print axioms GG91.Box.eval_comm
#print axioms GG91.Box.shear_commU
#print axioms GG91.Box.Iso.trans
#print axioms GG91.Box.Iso.symm
#print axioms GG91.Box.orbit_all
#print axioms GG91.Box.not_iso_of_span
#print axioms GG91.Box.not_isoU_of_span
#print axioms GG91.Box.walk_comm
#print axioms GG91.Box.noClosed_of_iso
#print axioms GG91.Box.noClosed_all
#print axioms GG91.Box.S1.X_singular
#print axioms GG91.Box.S1.orbit
#print axioms GG91.Box.S1.orbit_unlabelled
#print axioms GG91.Box.S1.noClosed_orbit
#print axioms GG91.Box.S3.closed_exists
