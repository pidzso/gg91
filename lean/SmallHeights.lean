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

theorem pos_mul_lt_iff {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
  constructor
  · intro h; by_contra hb; push Not at hb; nlinarith
  · intro hb; nlinarith

theorem mul_neg_lt_iff {a b : ℝ} (hb : b < 0) : a * b < 0 ↔ 0 < a := by
  rw [mul_comm]; exact neg_mul_lt_iff hb

theorem mul_pos_lt_iff {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 := by
  rw [mul_comm]; exact pos_mul_lt_iff hb

/-- Condition (1) is unchanged when both sign values are multiplied by `s > 0`. -/
theorem sep_iff {s u v U V : ℝ} (hs : 0 < s) (hu : s * u = U) (hv : s * v = V) :
    u * v < 0 ↔ U * V < 0 := by
  rw [← hu, ← hv, show s * u * (s * v) = s ^ 2 * (u * v) by ring]
  have : 0 < s ^ 2 := by positivity
  exact (pos_mul_lt_iff this).symm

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

/-- The six sign values of the proof of Proposition 3.1. -/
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
Table 1 (first and second endpoint as in Table 2). -/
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

/-- **Lemma 3.3 (Table 2).** Given the positions of Table 1, `s · Δ(D, v)` equals the entry of
Table 2 for each of the 24 endpoints (using `sκ = c` and `s² + c² = 1`). -/
theorem F_values {s c h κ : ℝ} (hk : s * κ = c) (hu : s ^ 2 + c ^ 2 = 1) :
    s * Δ (FD s c h κ) (1, κ) = -4*c-4*s*h ∧
    s * Δ (FD s c h κ) (0, κ) = 2*c+2*s*c^2*h ∧
    s * Δ (FD s c h κ) (1, κ + h) = -4*c-2*s*h+2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (0, κ + h) = 2*c+2*(1+c^2)*s*h+2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1, 2 * κ + h) = -2*c-2*s^3*h+2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (0, 2 * κ + h) = 4*c+2*((1 - 2 * s ^ 2)+2)*s*h+2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1, 2 * κ + 2 * h) = -2*c+2*s*c^2*h+4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (0, 2 * κ + 2 * h) = 4*c+4*(1+c^2)*s*h+4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + (1 - 2 * s ^ 2), 3 * κ + 2 * h - (2 * s * c)) = -2*c*(1+2*(1 - 2 * s ^ 2))+2*s*(3*s^2-1)*h+4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1, 3 * κ + 2 * h) = 4*s*c^2*h+4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), 3 * κ + 2 * h + h * (1 - 2 * s ^ 2)) = 2*s*(2*s^2-3)*h-6*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1, 3 * κ + 2 * h) = 4*s*c^2*h+4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), 3 * κ + 2 * h + h * (1 - 2 * s ^ 2)) = 2*s*(2*s^2-3)*h-6*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c) - (1 - 2 * s ^ 2), 3 * κ + 2 * h + h * (1 - 2 * s ^ 2) + (2 * s * c)) = 2*c*(1+2*(1 - 2 * s ^ 2))-6*s^3*h-6*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2))) = -4*c+2*s*(2*s^2-5)*h-6*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2))) = 2*c-2*s*(1+c^2)*h-6*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h) = -4*c-4*s*(1+c^2)*h-4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h) = 2*c-2*s*c^2*h-4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h + κ) = -2*c+2*s*(s^2-3)*h-4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + h + κ) = 4*c-4*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + κ) = -2*c-2*s*(1+c^2)*h-2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + κ) = 4*c+2*s*h-2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (2 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + 2 * κ) = -2*s*h-2*s^2*c*h^2 ∧
    s * Δ (FD s c h κ) (1 + h * (2 * s * c), (4 * κ + 2 * h + h * (1 - 2 * s ^ 2)) + 2 * h + 2 * κ) = 6*c+2*(1+c^2)*s*h-2*s^2*c*h^2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Δ, FD]
  · linear_combination ((-4) + (2) * s * c * h) * hk + ((2) * s * h) * hu
  · linear_combination ((2) + (2) * s * c * h) * hk
  · linear_combination ((-4) + (2) * s * c * h) * hk + ((2) * s * h) * hu
  · linear_combination ((2) + (2) * s * c * h) * hk
  · linear_combination ((-2) + (4) * s * c * h) * hk + ((4) * s * h) * hu
  · linear_combination ((4) + (4) * s * c * h) * hk + ((4) * s * h) * hu
  · linear_combination ((-2) + (4) * s * c * h) * hk + ((2) * s * h) * hu
  · linear_combination ((4) + (4) * s * c * h) * hk
  · linear_combination ((-6) + (6) * s * c * h + (12) * s ^ 2) * hk + ((6) * s * h + (-4) * s ^ 3 * h) * hu
  · linear_combination ((6) * s * c * h) * hk + ((2) * s * h) * hu
  · linear_combination ((-6) * s * c * h) * hk + ((-6) * s * h) * hu
  · linear_combination ((6) * s * c * h) * hk + ((2) * s * h) * hu
  · linear_combination ((-6) * s * c * h) * hk + ((-6) * s * h) * hu
  · linear_combination ((6) + (-6) * s * c * h + (-12) * s ^ 2) * hk + ((-6) * s * h + (4) * s ^ 3 * h) * hu
  · linear_combination ((-4) + (-4) * s * c * h) * hk + ((-4) * s * h) * hu
  · linear_combination ((2) + (-4) * s * c * h) * hk + ((-2) * s * h) * hu
  · linear_combination ((-4) + (-4) * s * c * h) * hk
  · linear_combination ((2) + (-4) * s * c * h) * hk + ((-2) * s * h) * hu
  · linear_combination ((-2) + (-2) * s * c * h) * hk + ((-2) * s * h) * hu
  · linear_combination ((4) + (-2) * s * c * h) * hk + ((-2) * s * h) * hu
  · linear_combination ((-2) + (-2) * s * c * h) * hk
  · linear_combination ((4) + (-2) * s * c * h) * hk + ((-2) * s * h) * hu
  · ring
  · linear_combination ((6)) * hk + ((-2) * s * h) * hu

/-- The eight conditions of Theorem 3.4, with `x = s h`, `γ = 1 - 2s²`. -/
def Fconds (s c h : ℝ) : Prop :=
  c * (s * h) ^ 2 - s * h - 2 * c < 0 ∧ c * (s * h) ^ 2 - s ^ 2 * (s * h) - c < 0 ∧
    2 * (s * h) ^ 2 + c * (s * h) - 1 < 0 ∧
    4 * c * (s * h) ^ 2 + 2 * (3 * s ^ 2 - 1) * (s * h) - 2 * c * (1 + 2 * (1 - 2 * s ^ 2)) < 0 ∧
    3 * c * (s * h) ^ 2 + 3 * s ^ 2 * (s * h) - c * (1 + 2 * (1 - 2 * s ^ 2)) < 0 ∧
    3 * c * (s * h) ^ 2 + (1 + c ^ 2) * (s * h) - c < 0 ∧ s * h < 1 ∧
    c * (s * h) ^ 2 - (1 + c ^ 2) * (s * h) - 3 * c < 0

/-- **Theorem 3.4, first statement.** For `s, c > 0`, `s² + c² = 1`, `sκ = c` and `h > 0`,
`F_m` works iff `C_2, C_3, C_4, C_5, C_7, C_8, C_10, C_12` hold. -/
theorem F_works {s c h κ : ℝ} (hs : 0 < s) (hc : 0 < c) (hk : s * κ = c)
    (hu : s ^ 2 + c ^ 2 = 1) (hh : 0 < h) : WorksF s c h κ ↔ Fconds s c h := by
  have hs1 : s ^ 2 ≤ 1 := by nlinarith
  have hsh : 0 < s * h := mul_pos hs hh
  have hsc : 0 < s ^ 2 * c * h ^ 2 := by positivity
  -- the twelve endpoints of constant sign
  have p1 : 0 < 2*c+2*s*c^2*h := by positivity
  have p2 : 0 < 2*c+2*(1+c^2)*s*h+2*s^2*c*h^2 := by positivity
  have p3 : 0 < 4*c+2*((1 - 2 * s ^ 2)+2)*s*h+2*s^2*c*h^2 := by
    have h3 : 0 < (1 - 2 * s ^ 2) + 2 := by linarith
    have := mul_pos (mul_pos (mul_pos (two_pos (α := ℝ)) h3) hs) hh
    nlinarith
  have p4 : 0 < 4*c+4*(1+c^2)*s*h+4*s^2*c*h^2 := by positivity
  have p5 : 0 < 4*s*c^2*h+4*s^2*c*h^2 := by positivity
  have n1 : -4*c-4*s*h < 0 := by nlinarith
  have n6 : 2*s*(2*s^2-3)*h-6*s^2*c*h^2 < 0 := by nlinarith
  have n8 : -4*c+2*s*(2*s^2-5)*h-6*s^2*c*h^2 < 0 := by nlinarith
  have n9 : -4*c-4*s*(1+c^2)*h-4*s^2*c*h^2 < 0 := by nlinarith [mul_pos hsh (by positivity : (0:ℝ) < 1 + c^2)]
  have n10 : -2*c+2*s*(s^2-3)*h-4*s^2*c*h^2 < 0 := by nlinarith
  have n11 : -2*c-2*s*(1+c^2)*h-2*s^2*c*h^2 < 0 := by nlinarith [mul_pos hsh (by positivity : (0:ℝ) < 1 + c^2)]
  have n12 : -2*s*h-2*s^2*c*h^2 < 0 := by nlinarith
  have e10 : 0 < 4*c-4*s^2*c*h^2 ↔ s * h < 1 := by
    rw [show 4*c-4*s^2*c*h^2 = 4*c*((1 - s*h)*(1 + s*h)) by ring]
    constructor
    · intro h1; by_contra h2; push Not at h2
      have h3 : (1 - s*h)*(1 + s*h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 4*c) h3
      linarith
    · intro h1; exact mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  obtain ⟨a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10,
    a11, b11, a12, b12⟩ := F_values (h := h) hk hu
  unfold WorksF Fconds
  rw [sep_iff hs a1 b1, sep_iff hs a2 b2, sep_iff hs a3 b3, sep_iff hs a4 b4, sep_iff hs a5 b5,
    sep_iff hs a6 b6, sep_iff hs a7 b7, sep_iff hs a8 b8, sep_iff hs a9 b9, sep_iff hs a10 b10,
    sep_iff hs a11 b11, sep_iff hs a12 b12]
  clear a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10 a11 b11 a12 b12
  rw [neg_mul_lt_iff n1, mul_pos_lt_iff p2, mul_pos_lt_iff p3, mul_pos_lt_iff p4,
    mul_pos_lt_iff p5, neg_mul_lt_iff n6, neg_mul_lt_iff n6, neg_mul_lt_iff n8, neg_mul_lt_iff n9,
    neg_mul_lt_iff n10, neg_mul_lt_iff n11, neg_mul_lt_iff n12]
  rw [e10]
  clear p2 p3 p4 n1 n6 n8 n9 n10 n11 n12 e10 hsc hs1 hk
  constructor
  · rintro ⟨-, c2, c3, c4, c5, -, c7, c8, c9, c10, c11, c12⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      c10, by nlinarith⟩
  · rintro ⟨q2, q3, q4, q5, q7, q8, q10, q12⟩
    refine ⟨p1, by nlinarith, by nlinarith, by nlinarith, by nlinarith, p5, by nlinarith,
      by nlinarith, by nlinarith, q10, by nlinarith, by nlinarith⟩

/-- `x_8 = (√((1+c²)² + 12c²) - (1+c²))/(6c)`, the positive root of `C_8`. -/
def x8 (c : ℝ) : ℝ := (√((1 + c ^ 2) ^ 2 + 12 * c ^ 2) - (1 + c ^ 2)) / (6 * c)

theorem C8_iff {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    3 * c * x ^ 2 + (1 + c ^ 2) * x - c < 0 ↔ x < x8 c := by
  have := quad_neg_iff (p := 3 * c) (B := 1 + c ^ 2) (C := -c) (x := x) (by positivity)
    (by linarith) hx
  rw [show 3 * c * x ^ 2 + (1 + c ^ 2) * x - c = 3 * c * x ^ 2 + (1 + c ^ 2) * x + -c by ring, this]
  unfold x8
  rw [show (1 + c ^ 2) ^ 2 - 4 * (3 * c) * -c = (1 + c ^ 2) ^ 2 + 12 * c ^ 2 by ring,
    show 2 * (3 * c) = 6 * c by ring, neg_add_eq_sub]

/-- **Theorem 3.4, binding condition.** If moreover `c² ≥ 3/4` (`n ≥ 6`) or `c² = 1/2`
(`n = 4`), the eight conditions hold iff `C_8` holds, i.e. iff `s h < x_8`. -/
theorem F_binding {s c h : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : s ^ 2 + c ^ 2 = 1) (hh : 0 < h)
    (hcase : 3 / 4 ≤ c ^ 2 ∨ c ^ 2 = 1 / 2) : Fconds s c h ↔ s * h < x8 c := by
  rw [← C8_iff hc (mul_pos hs hh)]
  set x := s * h with hx_def
  have hx : 0 < x := mul_pos hs hh
  have hc1 : c ≤ 1 := by nlinarith
  unfold Fconds
  constructor
  · rintro ⟨-, -, -, -, -, h8, -, -⟩; exact h8
  · intro h8
    have h13 : x < 1 / 3 := by
      by_contra hn; push Not at hn
      nlinarith [mul_le_mul hn hn (by norm_num) hx.le]
    have hxx : x * x < x / 3 := by nlinarith
    rcases hcase with hc2 | hc2
    · have hs2 : s ^ 2 ≤ 1 / 4 := by linarith
      have hc0 : 0.86 < c := by nlinarith
      refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, h8, by linarith, by nlinarith⟩
      · nlinarith [mul_pos hx hc, mul_le_mul_of_nonneg_left hs2 hc.le]
      · nlinarith [mul_pos hx hc, mul_le_mul_of_nonneg_left hs2 hc.le,
          mul_le_mul_of_nonneg_left hs2 hx.le]
    · have hs2 : s ^ 2 = 1 / 2 := by linarith
      have hc0 : 0.7 < c := by nlinarith
      refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, h8, by linarith, by nlinarith⟩
      · rw [hs2]; nlinarith [mul_pos hx hc]
      · have : 3 * c * x ^ 2 + 3 * s ^ 2 * x - c * (1 + 2 * (1 - 2 * s ^ 2))
            = 3 * c * x ^ 2 + (1 + c ^ 2) * x - c := by
          linear_combination (3 * x + 4 * c) * hs2 - x * hc2
        rw [this]; exact h8

/-- `h_F(n) = x_8 / sin(π/n)` with `c = cos(π/n)` (Theorem 3.4). -/
def hF (n : ℕ) : ℝ := x8 (cos (π / n)) / sin (π / n)

/-- **Theorem 3.4.** For `n = 4` or even `n ≥ 6` (the algebra needs only `n = 4` or
`n ≥ 6`) and `h > 0`, `F_m` (positions of Table 1 with `s = sin(π/n)`, `c = cos(π/n)`,
`κ = c/s`) works iff `h < h_F(n)`. -/
theorem F_works_n (n : ℕ) (hn : n = 4 ∨ 6 ≤ n) {h : ℝ} (hh : 0 < h) :
    WorksF (sin (π / n)) (cos (π / n)) h (cos (π / n) / sin (π / n)) ↔ h < hF n := by
  have hn' : (4 : ℝ) ≤ n := by rcases hn with rfl | hn <;> [norm_num; exact_mod_cast (by omega : 4 ≤ n)]
  have hθ : 0 < π / n := by positivity
  have hθ4 : π / n ≤ π / 4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'
  have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hc : 0 < cos (π / n) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hu := sin_sq_add_cos_sq (π / n)
  have hk : sin (π / n) * (cos (π / n) / sin (π / n)) = cos (π / n) := by field_simp
  have hcase : 3 / 4 ≤ cos (π / n) ^ 2 ∨ cos (π / n) ^ 2 = 1 / 2 := by
    rcases hn with rfl | hn
    · right; push_cast; rw [cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · left
      have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
      have h6 : π / n ≤ π / 6 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn6
      have : cos (π / 6) ≤ cos (π / n) :=
        cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [pi_pos]) h6
      rw [cos_pi_div_six] at this
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
  rw [F_works hs hc hk hu hh, F_binding hs hc hu hh hcase, hF, lt_div_iff₀ hs, mul_comm]

/-- `x_8 > 0.3316` for `c² ≥ 3/4`, `c ≤ 1` (proof of Theorem 3.4). -/
theorem x8_gt {c : ℝ} (hc2 : 3 / 4 ≤ c ^ 2) (hc0 : 0 < c) (hc1 : c ≤ 1) : 0.3316 < x8 c := by
  rw [← C8_iff hc0 (by norm_num)]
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
  have hx := x8_gt hc2 hc (cos_le_one _)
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
#print axioms GG91.Small.F_values
#print axioms GG91.Small.F_works
#print axioms GG91.Small.C8_iff
#print axioms GG91.Small.F_binding
#print axioms GG91.Small.F_works_n
#print axioms GG91.Small.x8_gt
#print axioms GG91.Small.glue_odd
#print axioms GG91.Small.glue_even
