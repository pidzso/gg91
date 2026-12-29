/-
Section 3 (small heights: Proposition 3.1, Lemma 3.3, Theorem 3.4) and Section 5
(Lemma 5.1) of "Closed saddle connections on right prisms over regular polygons".

Scope.  The vertex positions of the developments of `O = B, S_m, T, S_0` (proof of
Proposition 3.1) and of `F_m` (Table 1, Lemma 3.2) are taken as DEFINITIONS, written with
real parameters `s, c, η, κ` and the relations of the paper (`s = sin θ`, `c = cos θ`,
`η = (1+c)/(2s)`, `κ = cot θ`, `σ = 2sc`, `γ = 1 - 2s²`).  That they are the developments,
and Lemma 2.1 (the criterion), are not formalized.  A point is a pair `(x, y) : ℝ × ℝ` and
`Δ(p, q) = p.1 q.2 - p.2 q.1`; "works" means condition (1) of Lemma 2.1 at every glued
edge, with the sign values computed from the defined positions (here `A = (0,0)`).
-/
import Mathlib

open Real

namespace GG91.Small

noncomputable section

/-- `Δ(p, q) = p_x q_y - p_y q_x`. -/
def Δ (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

theorem quad_neg_iff {p B C x : ℝ} (hp : 0 < p) (hC : C ≤ 0) (hx : 0 < x) :
    p * x ^ 2 + B * x + C < 0 ↔ x < (-B + √(B ^ 2 - 4 * p * C)) / (2 * p) := by
  set s := √(B ^ 2 - 4 * p * C) with hs_def
  have hs : s ^ 2 = B ^ 2 - 4 * p * C := Real.sq_sqrt (by nlinarith)
  have hsB : -B ≤ s := le_trans (neg_le_abs B) (Real.abs_le_sqrt (by nlinarith))
  have key : 4 * p * (p * x ^ 2 + B * x + C) = (2 * p * x + B - s) * (2 * p * x + B + s) := by
    linear_combination hs
  have hpos : 0 < 2 * p * x + B + s := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · intro hQ
    by_contra hc
    have h1 : 0 ≤ 2 * p * x + B - s := by linarith
    have h2 := mul_nonneg h1 hpos.le
    nlinarith
  · intro hx'
    have h1 : (2 * p * x + B - s) * (2 * p * x + B + s) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpos
    nlinarith

theorem neg_mul_lt_iff {a b : ℝ} (ha : a < 0) : a * b < 0 ↔ 0 < b := by
  constructor
  · intro h; by_contra hb; push Not at hb; nlinarith
  · intro hb; nlinarith

theorem mul_neg_lt_iff {a b : ℝ} (hb : b < 0) : a * b < 0 ↔ 0 < a := by
  rw [mul_comm]; exact neg_mul_lt_iff hb

/-! ## Proposition 3.1: the family `O`, odd `n` -/

/-- `D = (-hs, h(1+c) + 2η)`. -/
def OD (s c η h : ℝ) : ℝ × ℝ := (-h * s, h * (1 + c) + 2 * η)

/-- Condition (1) at `e₁ = b_m b_{m+1}`, `e₂ = t_m t_{m+1}`, `e₃ = t_0 t_1`, with
`b_m = (-1/2, η)`, `b_{m+1} = (1/2, η)`, `t_m = (-1/2, η+h)`, `t_{m+1} = (1/2, η+h)`,
`t_0 = (0, 2η+h)`, `t_1 = (-c, 2η+h-s)`. -/
def WorksO (s c η h : ℝ) : Prop :=
  Δ (OD s c η h) (-1 / 2, η) * Δ (OD s c η h) (1 / 2, η) < 0 ∧
    Δ (OD s c η h) (-1 / 2, η + h) * Δ (OD s c η h) (1 / 2, η + h) < 0 ∧
    Δ (OD s c η h) (0, 2 * η + h) * Δ (OD s c η h) (-c, 2 * η + h - s) < 0

/-- The six sign values of `O`. -/
theorem O_values {s c η h : ℝ} (hη : 2 * s * η = 1 + c) (hu : s ^ 2 + c ^ 2 = 1) :
    Δ (OD s c η h) (-1 / 2, η) = η ∧
    Δ (OD s c η h) (1 / 2, η) = -h * s * η - (h * (1 + c) + 2 * η) / 2 ∧
    Δ (OD s c η h) (-1 / 2, η + h) = η - h ^ 2 * s ∧
    Δ (OD s c η h) (1 / 2, η + h) = -h * s * (η + h) - (h * (1 + c) + 2 * η) / 2 ∧
    Δ (OD s c η h) (-c, 2 * η + h - s) = 2 * η * c - h ^ 2 * s ∧
    Δ (OD s c η h) (0, 2 * η + h) = -h * s * (2 * η + h) := by
  simp only [Δ, OD]
  refine ⟨by linear_combination (-h / 2) * hη, by ring, by linear_combination (-h / 2) * hη,
    by ring, by linear_combination (-h) * hη + h * hu, by ring⟩

/-- **Proposition 3.1 (algebra).** For `s > 0`, `c ≥ 1/2`, `s² + c² = 1`, `2sη = 1 + c` and
`h > 0`: `O` works iff `2h²(1 - c) < 1`. -/
theorem O_works {s c η h : ℝ} (hs : 0 < s) (hc : 1 / 2 ≤ c) (hη : 2 * s * η = 1 + c)
    (hu : s ^ 2 + c ^ 2 = 1) (hh : 0 < h) : WorksO s c η h ↔ 2 * h ^ 2 * (1 - c) < 1 := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := O_values (h := h) hη hu
  have hηp : 0 < η := by nlinarith
  have hc1 : c < 1 := by nlinarith
  unfold WorksO
  rw [v1, v2, v3, v4, v5, v6]
  have n2 : -h * s * η - (h * (1 + c) + 2 * η) / 2 < 0 := by nlinarith [mul_pos hh hs]
  have n4 : -h * s * (η + h) - (h * (1 + c) + 2 * η) / 2 < 0 := by
    nlinarith [mul_pos hh hs, mul_pos (mul_pos hh hs) hh]
  have n6 : -h * s * (2 * η + h) < 0 := by
    have : 0 < h * s * (2 * η + h) := by positivity
    linarith
  rw [mul_neg_lt_iff n2, mul_neg_lt_iff n4, neg_mul_lt_iff n6]
  -- `h²s < η ⟺ 2h²(1-c) < 1` and `h²s < 2ηc` follows (`c ≥ 1/2`)
  have key : h ^ 2 * s < η ↔ 2 * h ^ 2 * (1 - c) < 1 := by
    have e : 2 * s * (h ^ 2 * s) = 2 * h ^ 2 * (1 - c) * (1 + c) := by
      linear_combination (2 * h ^ 2) * hu
    constructor
    · intro hlt
      have : 2 * s * (h ^ 2 * s) < 2 * s * η := by nlinarith
      rw [e, hη] at this
      nlinarith
    · intro hlt
      have : 2 * s * (h ^ 2 * s) < 2 * s * η := by
        rw [e, hη]; nlinarith
      nlinarith
  constructor
  · rintro ⟨-, h2, -⟩; exact key.mp (by linarith)
  · intro hlt
    have h2 := key.mpr hlt
    refine ⟨hηp, by linarith, ?_⟩
    nlinarith

/-- **Proposition 3.1.** For `n ≥ 3`, `θ = π/n` and `h > 0`, the family `O` (positions with
`s = sin θ`, `c = cos θ`, `η = (1+c)/(2s)`) works iff `h < 1/(2 sin(π/(2n)))`. -/
theorem O_works_n (n : ℕ) (hn : 3 ≤ n) {h : ℝ} (hh : 0 < h) :
    WorksO (sin (π / n)) (cos (π / n)) ((1 + cos (π / n)) / (2 * sin (π / n))) h ↔
      h < 1 / (2 * sin (π / (2 * n))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < π / n := by positivity
  have hθ3 : π / n ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'
  have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hc : 1 / 2 ≤ cos (π / n) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [pi_pos]) hθ3
  have hη : 2 * sin (π / n) * ((1 + cos (π / n)) / (2 * sin (π / n))) = 1 + cos (π / n) := by
    field_simp
  rw [O_works hs hc hη (sin_sq_add_cos_sq _) hh]
  set t := π / (2 * n)
  have ht : π / n = 2 * t := by simp only [t]; field_simp
  have hts : 0 < sin t := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    simp only [t]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hcos : 1 - cos (π / n) = 2 * sin t ^ 2 := by
    rw [ht, cos_two_mul]; nlinarith [sin_sq_add_cos_sq t]
  rw [hcos, lt_div_iff₀ (by positivity)]
  constructor
  · intro h1; nlinarith [mul_pos hh hts]
  · intro h1
    have h0 : 0 < h * (2 * sin t) := by positivity
    nlinarith

/-! ## Lemma 3.3 and Theorem 3.4: the family `F_m`, even `n` -/

/-- `D = (2 + hσ, 6κ + 5h + hγ)`, `σ = 2sc`, `γ = 1 - 2s²` (Lemma 3.2). -/
def FD (s c h κ : ℝ) : ℝ × ℝ :=
  (2 + h * (2 * s * c), 6 * κ + 5 * h + h * (1 - 2 * s ^ 2))

/-- `F_m` works: condition (1) at the twelve glued edges `e_1, …, e_12`, with the positions of
Table 1. -/
def WorksF (s c h κ : ℝ) : Prop :=
  Δ (FD s c h κ) (1, κ) * Δ (FD s c h κ) (0, κ) < 0 ∧
  Δ (FD s c h κ) (1, κ + h) * Δ (FD s c h κ) (0, κ + h) < 0 ∧
  Δ (FD s c h κ) (1, 2 * κ + h) * Δ (FD s c h κ) (0, 2 * κ + h) < 0 ∧
  Δ (FD s c h κ) (1, 2 * κ + 2 * h) * Δ (FD s c h κ) (0, 2 * κ + 2 * h) < 0 ∧
  Δ (FD s c h κ) (1 + (1 - 2 * s ^ 2), 3 * κ + 2 * h - (2 * s * c)) * Δ (FD s c h κ) (1, 3 * κ + 2 * h) < 0 ∧
  Δ (FD s c h κ) (1 + h * (2 * s * c), 3 * κ + 2 * h + h * (1 - 2 * s ^ 2)) * Δ (FD s c h κ) (1, 3 * κ + 2 * h) < 0 ∧
  Δ (FD s c h κ) (1 + h * (2 * s * c), 3 * κ + 2 * h + h * (1 - 2 * s ^ 2)) * Δ (FD s c h κ) (1 + h * (2 * s * c) - (1 - 2 * s ^ 2), 3 * κ + 2 * h + h * (1 - 2 * s ^ 2) + (2 * s * c)) < 0 ∧
  Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2))) * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2))) < 0 ∧
  Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h) * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h) < 0 ∧
  Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h + κ) * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h + κ) < 0 ∧
  Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + κ) * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + κ) < 0 ∧
  Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + 2 * κ) * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + 2 * κ) < 0

/-- The critical condition (2) of Lemma 3.3: `D_x (2κ + 3h) < D_y`, that is, the segment `AE`
passes to the right of the endpoint `t_1` of `e_8`. -/
def Fcrit (s c h κ : ℝ) : Prop :=
  (FD s c h κ).1 * (2 * κ + 3 * h) < (FD s c h κ).2

/-- A horizontal edge from abscissa `0` to `1` at height `y > 0` (the first column,
`e_1, …, e_4`): condition (1) holds if `X y < Y`. -/
theorem first_column {X Y y : ℝ} (hX : 0 < X) (hy : 0 < y) (h1 : X * y < Y) :
    Δ (X, Y) (1, y) * Δ (X, Y) (0, y) < 0 := by
  simp only [Δ]
  exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith [mul_pos hX hy])

/-- A horizontal edge from abscissa `X - 1` to `X`, at distance `d` below the end `(X, Y)` of the
segment (the last column, `e_8, …, e_12`): condition (1) holds iff `X d < Y`. -/
theorem last_column {X Y d : ℝ} (hX : 0 < X) (hd : 0 < d) :
    Δ (X, Y) (X, Y - d) * Δ (X, Y) (X - 1, Y - d) < 0 ↔ X * d < Y := by
  have h1 : Δ (X, Y) (X, Y - d) = -(X * d) := by simp only [Δ]; ring
  have h2 : Δ (X, Y) (X - 1, Y - d) = Y - X * d := by simp only [Δ]; ring
  rw [h1, h2, neg_mul_lt_iff (by linarith [mul_pos hX hd]), sub_pos]

/-- **Lemma 3.3 (the critical vertex).** For `s, c > 0`, `s² + c² = 1`, `γ = 1 - 2s² ≥ 0`,
`sκ = c` and `h > 0`: `F_m` works iff the critical condition holds. -/
theorem F_critical {s c h κ : ℝ} (hs : 0 < s) (hc : 0 < c) (hk : s * κ = c)
    (hu : s ^ 2 + c ^ 2 = 1) (hγ : 0 ≤ 1 - 2 * s ^ 2) (hh : 0 < h) :
    WorksF s c h κ ↔ Fcrit s c h κ := by
  have hκ : 0 < κ := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hn)]
  -- `σ = 2sc`, `γ = 1 - 2s²`, `σκ = 1 + γ`, `σ = κ(1 - γ)`, `D = (X, Y)`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * s * c := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = 1 - 2 * s ^ 2 := ⟨_, rfl⟩
  have hσp : 0 < σ := by rw [hσ]; positivity
  have hσκ : σ * κ = 1 + γ := by rw [hσ, hγd]; linear_combination (2 * c) * hk + 2 * hu
  have hσγ : σ = κ * (1 - γ) := by rw [hσ, hγd]; linear_combination (-2 * s) * hk
  unfold WorksF Fcrit FD
  rw [← hσ, ← hγd]
  rw [← hγd] at hγ
  obtain ⟨X, hX⟩ : ∃ X, X = 2 + h * σ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 6 * κ + 5 * h + h * γ := ⟨_, rfl⟩
  have hXp : 0 < X := by rw [hX]; positivity
  -- the positions of the last column, seen from `E = (X, Y)`
  have q8 : 4 * κ + 2 * h + h * γ = Y - (2 * κ + 3 * h) := by rw [hY]; ring
  have q9 : 4 * κ + 2 * h + h * γ + h = Y - (2 * κ + 2 * h) := by rw [hY]; ring
  have q10 : 4 * κ + 2 * h + h * γ + h + κ = Y - (κ + 2 * h) := by rw [hY]; ring
  have q11 : 4 * κ + 2 * h + h * γ + 2 * h + κ = Y - (κ + h) := by rw [hY]; ring
  have q12 : 4 * κ + 2 * h + h * γ + 2 * h + 2 * κ = Y - h := by rw [hY]; ring
  have qx : 1 + h * σ = X - 1 := by rw [hX]; ring
  rw [q12, q11, q10, q9, q8, qx, ← hX, ← hY]
  constructor
  · rintro ⟨-, -, -, -, -, -, -, h8, -⟩
    exact (last_column hXp (by positivity)).1 h8
  · intro hcr
    -- less rise, less sideways motion
    have low : ∀ y, y ≤ 2 * κ + 3 * h → X * y < Y := fun y hy =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy hXp.le) hcr
    -- the turn
    have key : X * (3 * κ + 2 * h) - Y = 2 * (1 + γ) * h + 2 * σ * h ^ 2 := by
      rw [hX, hY]; linear_combination (3 * h) * hσκ
    have key' : 0 < X * (3 * κ + 2 * h) - Y := by rw [key]; positivity
    have hXh : 0 < X * h := mul_pos hXp hh
    have five : X * (3 * κ + 3 * h - σ) < Y * (1 + γ) := by
      have e : (1 + γ) * (2 * κ + 3 * h) = 3 * κ + 3 * h - σ + γ * (κ + 3 * h) := by
        rw [hσγ]; ring
      have a : X * (2 * κ + 3 * h) * (1 + γ) < Y * (1 + γ) :=
        mul_lt_mul_of_pos_right hcr (by linarith)
      have b : 0 ≤ X * (γ * (κ + 3 * h)) := by positivity
      nlinarith
    have vb : Δ (X, Y) (1, 3 * κ + 2 * h) = X * (3 * κ + 2 * h) - Y := by simp only [Δ]; ring
    have vb1 : Δ (X, Y) (1 + γ, 3 * κ + 2 * h - σ) = X * (3 * κ + 2 * h - σ) - Y * (1 + γ) := by
      simp only [Δ]
    have vt : Δ (X, Y) (X - 1, 3 * κ + 2 * h + h * γ) = Y - X * (3 * κ + 3 * h) := by
      simp only [Δ]; linear_combination (-X) * hY
    have vt1 : Δ (X, Y) (X - 1 - γ, 3 * κ + 2 * h + h * γ + σ)
        = Y * (1 + γ) - X * (3 * κ + 3 * h - σ) := by
      simp only [Δ]; linear_combination (-X) * hY
    have pb : 0 < Δ (X, Y) (1, 3 * κ + 2 * h) := by rw [vb]; exact key'
    have nb : Δ (X, Y) (1 + γ, 3 * κ + 2 * h - σ) < 0 := by rw [vb1]; nlinarith
    have nt : Δ (X, Y) (X - 1, 3 * κ + 2 * h + h * γ) < 0 := by rw [vt]; nlinarith
    have pt : 0 < Δ (X, Y) (X - 1 - γ, 3 * κ + 2 * h + h * γ + σ) := by rw [vt1]; linarith
    exact ⟨first_column hXp hκ (low _ (by linarith)),
      first_column hXp (by positivity) (low _ (by linarith)),
      first_column hXp (by positivity) (low _ (by linarith)),
      first_column hXp (by positivity) (low _ (by linarith)),
      mul_neg_of_neg_of_pos nb pb, mul_neg_of_neg_of_pos nt pb, mul_neg_of_neg_of_pos nt pt,
      (last_column hXp (by positivity)).2 hcr,
      (last_column hXp (by positivity)).2 (low _ (by linarith)),
      (last_column hXp (by positivity)).2 (low _ (by linarith)),
      (last_column hXp (by positivity)).2 (low _ (by linarith)),
      (last_column hXp hh).2 (low _ (by linarith))⟩

/-- `x_F = (√((1+c²)² + 12c²) - (1+c²))/(6c)`, the positive root of `Q`. -/
def xF (c : ℝ) : ℝ := (√((1 + c ^ 2) ^ 2 + 12 * c ^ 2) - (1 + c ^ 2)) / (6 * c)

/-- `Q(x) = 3cx² + (1+c²)x - c` is negative iff `x < x_F` (for `x > 0`). -/
theorem Q_neg_iff {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    3 * c * x ^ 2 + (1 + c ^ 2) * x - c < 0 ↔ x < xF c := by
  have := quad_neg_iff (p := 3 * c) (B := 1 + c ^ 2) (C := -c) (x := x) (by positivity)
    (by linarith) hx
  rw [show 3 * c * x ^ 2 + (1 + c ^ 2) * x - c = 3 * c * x ^ 2 + (1 + c ^ 2) * x + -c by ring, this]
  unfold xF
  rw [show (1 + c ^ 2) ^ 2 - 4 * (3 * c) * -c = (1 + c ^ 2) ^ 2 + 12 * c ^ 2 by ring,
    show 2 * (3 * c) = 6 * c by ring, neg_add_eq_sub]

/-- **Theorem 3.4 (algebra).** The critical condition holds iff `s h < x_F`. -/
theorem Fcrit_iff {s c h κ : ℝ} (hs : 0 < s) (hc : 0 < c) (hk : s * κ = c)
    (hu : s ^ 2 + c ^ 2 = 1) (hh : 0 < h) : Fcrit s c h κ ↔ s * h < xF c := by
  rw [← Q_neg_iff hc (mul_pos hs hh)]
  have e : s * ((FD s c h κ).1 * (2 * κ + 3 * h) - (FD s c h κ).2)
      = 2 * (3 * c * (s * h) ^ 2 + (1 + c ^ 2) * (s * h) - c) := by
    simp only [FD]
    linear_combination (-2 + 4 * s * c * h) * hk + (2 * s * h) * hu
  unfold Fcrit
  constructor
  · intro h1
    have := mul_neg_of_pos_of_neg hs (sub_neg.2 h1)
    linarith
  · intro h1
    by_contra h2; push Not at h2
    have := mul_nonneg hs.le (sub_nonneg.2 h2)
    linarith

/-- `h_F(n) = x_F / sin(π/n)` with `c = cos(π/n)` (Theorem 3.4). -/
def hF (n : ℕ) : ℝ := xF (cos (π / n)) / sin (π / n)

/-- **Theorem 3.4.** For `n ≥ 4` (parity is not used in the algebra) and `h > 0`, `F_m`
(positions of Table 1 with `s = sin(π/n)`, `c = cos(π/n)`, `κ = c/s`) works iff `h < h_F(n)`. -/
theorem F_works_n (n : ℕ) (hn : 4 ≤ n) {h : ℝ} (hh : 0 < h) :
    WorksF (sin (π / n)) (cos (π / n)) h (cos (π / n) / sin (π / n)) ↔ h < hF n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < π / n := by positivity
  have hθ4 : π / n ≤ π / 4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'
  have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hc : 0 < cos (π / n) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hu := sin_sq_add_cos_sq (π / n)
  have hk : sin (π / n) * (cos (π / n) / sin (π / n)) = cos (π / n) := by field_simp
  have hγ : 0 ≤ 1 - 2 * sin (π / n) ^ 2 := by
    have h2 : 0 ≤ cos (2 * (π / n)) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [cos_two_mul] at h2; linarith
  rw [F_critical hs hc hk hu hγ hh, Fcrit_iff hs hc hk hu hh, hF, lt_div_iff₀ hs, mul_comm]

/-- `x_F > 0.3316` for `c² ≥ 3/4`, `c ≤ 1` (proof of Theorem 3.4). -/
theorem xF_gt {c : ℝ} (hc2 : 3 / 4 ≤ c ^ 2) (hc0 : 0 < c) (hc1 : c ≤ 1) : 0.3316 < xF c := by
  rw [← Q_neg_iff hc0 (by norm_num)]
  have ha : 0.8660254 ≤ c := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc1)]

/-! ## Lemma 5.1 -/

/-- **Lemma 5.1, odd part.** For `n ≥ 19`: `h_*(n) = 1/(2 sin(π/(2n))) > H_n = (n-1) sin(2π/n)`
(the parity of `n` is not used). -/
theorem glue_odd (n : ℕ) (hn : 19 ≤ n) :
    (n - 1 : ℝ) * sin (2 * π / n) < 1 / (2 * sin (π / (2 * n))) := by
  have hn' : (19 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_lt_d2
  have hp' := pi_pos
  have ha : 0 < π / (2 * n) := by positivity
  have hsa : sin (π / (2 * n)) < π / (2 * n) := sin_lt ha
  have hsa0 : 0 < sin (π / (2 * n)) := by
    apply sin_pos_of_pos_of_lt_pi ha
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hb : 0 < 2 * π / n := by positivity
  have hsb : sin (2 * π / n) < 2 * π / n := sin_lt hb
  -- `1/(2 sin(π/2n)) > n/π` and `(n-1) sin(2π/n) < 2π(n-1)/n ≤ n/π`
  have h1 : (n : ℝ) / π < 1 / (2 * sin (π / (2 * n))) := by
    rw [div_lt_div_iff₀ hp' (by positivity)]
    have : 2 * sin (π / (2 * n)) * n < π := by
      have := mul_lt_mul_of_pos_right hsa (show (0:ℝ) < 2 * n by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    linarith
  have h2 : (n - 1 : ℝ) * sin (2 * π / n) ≤ (n - 1) * (2 * π / n) :=
    mul_le_mul_of_nonneg_left hsb.le (by linarith)
  have h3 : (n - 1 : ℝ) * (2 * π / n) ≤ n / π := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hp']
    have hp2 : π * π < 9.9225 := by nlinarith
    have := mul_le_mul_of_nonneg_left hp2.le (show (0:ℝ) ≤ n - 1 by linarith)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n - 19 by linarith) (show (0:ℝ) ≤ n - 19 by linarith)]
  linarith

/-- **Lemma 5.1, even part.** For `n ≥ 60`: `h_F(n) > 0.3316 n/π > H_n` (parity not used). -/
theorem glue_even (n : ℕ) (hn : 60 ≤ n) : (n - 1 : ℝ) * sin (2 * π / n) < hF n := by
  have hn' : (60 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_lt_d2
  have hp' := pi_pos
  have hθ : 0 < π / n := by positivity
  have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi hθ (by
    rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have hsl : sin (π / n) < π / n := sin_lt hθ
  have hc : 0 < cos (π / n) := cos_pos_of_mem_Ioo ⟨by linarith, by
    rw [div_lt_iff₀ (by positivity)]; nlinarith⟩
  have hc2 : 3 / 4 ≤ cos (π / n) ^ 2 := by
    have h6 : π / n ≤ π / 6 := div_le_div_of_nonneg_left hp'.le (by norm_num) (by linarith)
    have : cos (π / 6) ≤ cos (π / n) := cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith) h6
    rw [cos_pi_div_six] at this
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hx := xF_gt hc2 hc (cos_le_one _)
  have h1 : 0.3316 * n / π < hF n := by
    unfold hF
    rw [div_lt_div_iff₀ hp' hs]
    have : sin (π / n) * n < π := by
      have := mul_lt_mul_of_pos_right hsl (show (0:ℝ) < n by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have hb : 0 < 2 * π / n := by positivity
  have h2 : (n - 1 : ℝ) * sin (2 * π / n) ≤ (n - 1) * (2 * π / n) :=
    mul_le_mul_of_nonneg_left (sin_lt hb).le (by linarith)
  have h3 : (n - 1 : ℝ) * (2 * π / n) ≤ 0.3316 * n / π := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hp']
    have hp2 : π * π < 9.9225 := by nlinarith
    have := mul_le_mul_of_nonneg_left hp2.le (show (0:ℝ) ≤ n - 1 by linarith)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n - 60 by linarith) (show (0:ℝ) ≤ n - 60 by linarith)]
  linarith

end

end GG91.Small

#print axioms GG91.Small.quad_neg_iff
#print axioms GG91.Small.O_values
#print axioms GG91.Small.O_works
#print axioms GG91.Small.O_works_n
#print axioms GG91.Small.first_column
#print axioms GG91.Small.last_column
#print axioms GG91.Small.F_critical
#print axioms GG91.Small.Q_neg_iff
#print axioms GG91.Small.Fcrit_iff
#print axioms GG91.Small.F_works_n
#print axioms GG91.Small.xF_gt
#print axioms GG91.Small.glue_odd
#print axioms GG91.Small.glue_even
