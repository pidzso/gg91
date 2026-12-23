/-
The unit-height family of Section 10 (remark "Lengths at unit height") of
"Closed saddle connections on right prisms over regular polygons":
the face sequence `B, S_{2k+1}, T, S_{4k+2}, S_{4k+3}, B` on `P(6k+4, 1)`, `k ≥ 1`.

Scope.  The vertex positions of the development of this face sequence at `h = 1`
(with `A = b_0 = 0`) and the endpoint `D` are taken as DEFINITIONS below (`b1`, ..., `b44`,
`D`), as functions of `u = (2k+1)π/(6k+4)`.  That they are the positions of the
development, and Lemma 2.1 of the paper (the criterion), are not formalized.
Given these positions, the file proves: the ten sign values `Δ(D, v)` at the
endpoints of the five glued edges factor as `sin²u / (4 sin 3u)` times explicit
trigonometric products (`sign_values`), each of constant sign for `π/4 < u < π/3`
(`value_signs`), so condition (1) of Lemma 2.1 holds at every glued edge
(`glued_edges_sep`), in particular for `u = (2k+1)π/(6k+4)`, `k ≥ 1`
(`works_unit_height`).
Notation: `s_k = sin (k*u)`, `c_k = cos (k*u)`.
-/
import Mathlib

open Real

namespace GG91

/-! ## Trigonometric identities (valid for all real `u`) -/

theorem sin_four (u : ℝ) : sin (4 * u) = 2 * (2 * sin u * cos u) * (2 * cos u ^ 2 - 1) := by
  rw [show 4 * u = 2 * (2 * u) by ring, sin_two_mul, sin_two_mul, cos_two_mul]

theorem cos_four (u : ℝ) : cos (4 * u) = 2 * (2 * cos u ^ 2 - 1) ^ 2 - 1 := by
  rw [show 4 * u = 2 * (2 * u) by ring, cos_two_mul, cos_two_mul]

/-- Proves a polynomial identity between `sin (k*u)`, `cos (k*u)` (`k ≤ 4`) and
`sin`/`cos` of `u ± π/4`, `2u + π/4`, by reduction to `sin u`, `cos u`, `√2`. -/
macro "trig" u:term : tactic => `(tactic| (
  simp only [sin_add, sin_sub, cos_add, cos_sub, cos_pi_div_four, sin_pi_div_four,
    sin_four, cos_four, sin_three_mul, cos_three_mul, sin_two_mul, cos_two_mul]
  have hsc := sin_sq_add_cos_sq $u
  have hrt := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  grind))

section basic
variable (u : ℝ)

/-- `s₃ = s₁(1 + 2c₂)`. -/
theorem s3_eq : sin (3 * u) = sin u * (1 + 2 * cos (2 * u)) := by trig u
/-- `1 - c₂ = 2s₁²`. -/
theorem one_sub_c2 : 1 - cos (2 * u) = 2 * sin u ^ 2 := by trig u
/-- `c₁s₂ - s₁c₂ = s₁`. -/
theorem c1s2_sub_s1c2 : cos u * sin (2 * u) - sin u * cos (2 * u) = sin u := by trig u
/-- `c₂ - c₄ = 2s₁s₃`. -/
theorem c2_sub_c4 : cos (2 * u) - cos (4 * u) = 2 * sin u * sin (3 * u) := by trig u
/-- `s₃ + s₁ = 4s₁c₁²`. -/
theorem s3_add_s1 : sin (3 * u) + sin u = 4 * sin u * cos u ^ 2 := by trig u
/-- `1 - c₂ + s₂ = 2s₁(s₁ + c₁)`. -/
theorem one_sub_c2_add_s2 :
    1 - cos (2 * u) + sin (2 * u) = 2 * sin u * (sin u + cos u) := by trig u
/-- `s₁s₂ = 2s₁²c₁`. -/
theorem s1s2 : sin u * sin (2 * u) = 2 * sin u ^ 2 * cos u := by trig u
/-- `c₁s₂ = 2s₁c₁²`. -/
theorem c1s2 : cos u * sin (2 * u) = 2 * sin u * cos u ^ 2 := by trig u
/-- `c₁s₂ = s₁(1 + c₂)`. -/
theorem c1s2' : cos u * sin (2 * u) = sin u * (1 + cos (2 * u)) := by trig u
/-- `8c₁³ - 6c₁ = 2c₃`. -/
theorem app_c3 : 8 * cos u ^ 3 - 6 * cos u = 2 * cos (3 * u) := by trig u
/-- `8c₁²s₁ - 2s₃ = 8s₁ - 8s₁³ - 2(3s₁ - 4s₁³) = 2s₁`. -/
theorem app_s1 : 8 * cos u ^ 2 * sin u - 2 * sin (3 * u) = 2 * sin u ∧
    8 * cos u ^ 2 * sin u - 2 * sin (3 * u)
      = 8 * sin u - 8 * sin u ^ 3 - 2 * (3 * sin u - 4 * sin u ^ 3) := by
  constructor <;> trig u
/-- `s₄ = 2s₂c₂`. -/
theorem s4_eq : sin (4 * u) = 2 * sin (2 * u) * cos (2 * u) := by
  rw [show 4 * u = 2 * (2 * u) by ring, sin_two_mul]
/-- `c₄ = 2c₂² - 1`. -/
theorem c4_eq : cos (4 * u) = 2 * cos (2 * u) ^ 2 - 1 := by
  rw [show 4 * u = 2 * (2 * u) by ring, cos_two_mul]
/-- `2s₁s₃ = (1 - c₂)(1 + 2c₂)`. -/
theorem two_s1s3 : 2 * sin u * sin (3 * u) = (1 - cos (2 * u)) * (1 + 2 * cos (2 * u)) := by
  trig u
/-- `s₂ - 2s₁² = s₂ + c₂ - 1`. -/
theorem s2_sub : sin (2 * u) - 2 * sin u ^ 2 = sin (2 * u) + cos (2 * u) - 1 := by trig u
/-- `1 - c₂ - s₂ = 2s₁(s₁ - c₁)`. -/
theorem one_sub_c2_sub_s2 :
    1 - cos (2 * u) - sin (2 * u) = 2 * sin u * (sin u - cos u) := by trig u
/-- `1 - c₂ - s₂ + 6s₂c₂ = -(1 - c₂ - s₂)(2 + 3s₂ + 3c₂)`. -/
theorem app_factor : 1 - cos (2 * u) - sin (2 * u) + 6 * sin (2 * u) * cos (2 * u)
    = -(1 - cos (2 * u) - sin (2 * u)) * (2 + 3 * sin (2 * u) + 3 * cos (2 * u)) := by trig u

/-! ### Conversions to the closed forms `F_v`  -/

/-- `√2 sin(u + π/4) = s₁ + c₁`. -/
theorem conv_add : √2 * sin (u + π / 4) = sin u + cos u := by trig u
/-- `√2 sin(u - π/4) = s₁ - c₁`. -/
theorem conv_sub : √2 * sin (u - π / 4) = sin u - cos u := by trig u
/-- `√2 sin(2u + π/4) = s₂ + c₂`. -/
theorem conv_two : √2 * sin (2 * u + π / 4) = sin (2 * u) + cos (2 * u) := by trig u
/-- `16 sin(u + π/4) sin(2u + π/4) = 8(c₁ + s₃)`. -/
theorem conv_b1 :
    16 * sin (u + π / 4) * sin (2 * u + π / 4) = 8 * (cos u + sin (3 * u)) := by trig u
/-- `-16 sin(u - π/4) sin(2u + π/4) = 8(s₁ + c₃)`. -/
theorem conv_t2 :
    -16 * sin (u - π / 4) * sin (2 * u + π / 4) = 8 * (sin u + cos (3 * u)) := by trig u
/-- `2 sin(u - π/4) sin(u + π/4) = -c₂`. -/
theorem conv_c2 : 2 * sin (u - π / 4) * sin (u + π / 4) = -cos (2 * u) := by trig u

/-! ### The general formula for `s₃ f(φ)` and its four special values -/

/-- `G u φ = sin 3u · Δ(D, e^{iφ})`, written out (see `s3_f`). -/
noncomputable def G (u φ : ℝ) : ℝ :=
  2 * sin u * sin (φ + 4 * u - 4 * π / 3) + sin (3 * u) * sin (φ + 2 * u - 5 * π / 6)
    + sin (2 * u) * sin (φ + u - π / 3) + sin (3 * u) * sin (φ + π / 6)

/-- `s₃ f(π/3 - 2u) = -2s₁s₂ - s₃ - s₁s₂ + s₃c₂`. -/
theorem G_a : G u (π / 3 - 2 * u)
    = -2 * sin u * sin (2 * u) - sin (3 * u) - sin u * sin (2 * u)
      + sin (3 * u) * cos (2 * u) := by
  unfold G
  rw [show π / 3 - 2 * u + 4 * u - 4 * π / 3 = 2 * u - π by ring,
    show π / 3 - 2 * u + 2 * u - 5 * π / 6 = -(π / 2) by ring,
    show π / 3 - 2 * u + u - π / 3 = -u by ring,
    show π / 3 - 2 * u + π / 6 = π / 2 - 2 * u by ring,
    sin_sub_pi, sin_neg, sin_neg, sin_pi_div_two, sin_pi_div_two_sub]
  ring

/-- `… = -3s₁s₂ - 2s₁²s₃`. -/
theorem G_a' : G u (π / 3 - 2 * u)
    = -3 * sin u * sin (2 * u) - 2 * sin u ^ 2 * sin (3 * u) := by
  rw [G_a]; trig u

/-- `s₃ f(5π/6 - 2u) = -2s₁c₂ + c₁s₂ + s₃s₂`. -/
theorem G_b : G u (5 * π / 6 - 2 * u)
    = -2 * sin u * cos (2 * u) + cos u * sin (2 * u) + sin (3 * u) * sin (2 * u) := by
  unfold G
  rw [show 5 * π / 6 - 2 * u + 4 * u - 4 * π / 3 = 2 * u - π / 2 by ring,
    show 5 * π / 6 - 2 * u + 2 * u - 5 * π / 6 = 0 by ring,
    show 5 * π / 6 - 2 * u + u - π / 3 = π / 2 - u by ring,
    show 5 * π / 6 - 2 * u + π / 6 = π - 2 * u by ring,
    sin_sub_pi_div_two, sin_zero, sin_pi_div_two_sub, sin_pi_sub]
  ring

/-- `… = s₁ - s₁c₂ + s₃s₂`. -/
theorem G_b' : G u (5 * π / 6 - 2 * u)
    = sin u - sin u * cos (2 * u) + sin (3 * u) * sin (2 * u) := by
  rw [G_b]; trig u

/-- `s₃ f(-π/6) = 2s₁c₄ - s₃s₂ - c₁s₂`. -/
theorem G_c : G u (-(π / 6))
    = 2 * sin u * cos (4 * u) - sin (3 * u) * sin (2 * u) - cos u * sin (2 * u) := by
  unfold G
  rw [show -(π / 6) + 4 * u - 4 * π / 3 = (4 * u + π / 2) - 2 * π by ring,
    show -(π / 6) + 2 * u - 5 * π / 6 = 2 * u - π by ring,
    show -(π / 6) + u - π / 3 = u - π / 2 by ring,
    show -(π / 6) + π / 6 = 0 by ring,
    sin_sub_two_pi, sin_add_pi_div_two, sin_sub_pi, sin_sub_pi_div_two, sin_zero]
  ring

/-- `s₃ f(π/3) = -2s₁s₄ - s₃c₂ + s₁s₂ + s₃`. -/
theorem G_d : G u (π / 3)
    = -2 * sin u * sin (4 * u) - sin (3 * u) * cos (2 * u) + sin u * sin (2 * u)
      + sin (3 * u) := by
  unfold G
  rw [show π / 3 + 4 * u - 4 * π / 3 = 4 * u - π by ring,
    show π / 3 + 2 * u - 5 * π / 6 = 2 * u - π / 2 by ring,
    show π / 3 + u - π / 3 = u by ring,
    show π / 3 + π / 6 = π / 2 by ring,
    sin_sub_pi, sin_sub_pi_div_two, sin_pi_div_two]
  ring

/-- `… = -2s₁s₄ + 2s₁²s₃ + s₁s₂`. -/
theorem G_d' : G u (π / 3)
    = -2 * sin u * sin (4 * u) + 2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u) := by
  rw [G_d]; trig u

/-- Value used for `X`: `s₃ f(4π/3 - 4u) = s₃(c₂ + s₂ - c₄)` (the first term gives `sin 0`). -/
theorem G_X : G u (4 * (π / 3 - u))
    = sin (3 * u) * (cos (2 * u) + sin (2 * u) - cos (4 * u)) := by
  unfold G
  rw [show 4 * (π / 3 - u) + 4 * u - 4 * π / 3 = 0 by ring,
    show 4 * (π / 3 - u) + 2 * u - 5 * π / 6 = π / 2 - 2 * u by ring,
    show 4 * (π / 3 - u) + u - π / 3 = π - 3 * u by ring,
    show 4 * (π / 3 - u) + π / 6 = (π / 2 - 4 * u) + π by ring,
    sin_zero, sin_pi_div_two_sub, sin_pi_sub, sin_add_pi, sin_pi_div_two_sub]
  ring

/-- `s₃X = 2s₁²s₃ + s₁s₂`, in the form `s₁(c₂ + s₂ - c₄) = 2s₁²s₃ + s₁s₂`
(here `s₃X = σ·s₃·(c₂ + σ's₃ - c₄)` with `σ s₃ = s₁`, `σ' s₃ = s₂`). -/
theorem X_trig : sin u * (cos (2 * u) + sin (2 * u) - cos (4 * u))
    = 2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u) := by trig u

/-! ### The eight combined values, as identities in `s_k`, `c_k`

`Xv = 2s₁²s₃ + s₁s₂` stands for `s₃X`; `Ga', Gb', Gc, Gd'` for the four values above. -/

/-- `b_{2k+1}`: `s₃X = 2s₁²(s₃ + c₁)`. -/
theorem comb_b1 : 2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u)
    = 2 * sin u ^ 2 * (sin (3 * u) + cos u) := by trig u

/-- `b_{2k+2}`: `s₃X + s₃f(π/3-2u) = -2s₁s₂ = -4s₁²c₁`. -/
theorem comb_b2 :
    (2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u))
      + (-3 * sin u * sin (2 * u) - 2 * sin u ^ 2 * sin (3 * u)) = -2 * sin u * sin (2 * u) ∧
    -2 * sin u * sin (2 * u) = -4 * sin u ^ 2 * cos u := by
  constructor <;> trig u

/-- `b_{4k+4}`: `-s₃X + s₃f(π/3) = -2s₁s₄ = -8s₁²c₁c₂`. -/
theorem comb_b44 :
    -(2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u))
      + (-2 * sin u * sin (4 * u) + 2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u))
      = -2 * sin u * sin (4 * u) ∧
    -2 * sin u * sin (4 * u) = -8 * sin u ^ 2 * cos u * cos (2 * u) := by
  constructor <;> trig u

/-- `t_{2k+1}`: `s₃X + s₃f(5π/6-2u) = (s₃+s₁)(1-c₂+s₂) = 8s₁²c₁²(s₁+c₁)`. -/
theorem comb_t1 :
    (2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u))
      + (sin u - sin u * cos (2 * u) + sin (3 * u) * sin (2 * u))
      = (sin (3 * u) + sin u) * (1 - cos (2 * u) + sin (2 * u)) ∧
    (sin (3 * u) + sin u) * (1 - cos (2 * u) + sin (2 * u))
      = 8 * sin u ^ 2 * cos u ^ 2 * (sin u + cos u) := by
  constructor <;> trig u

/-- Vertex `t_{2k+2}`:
`8s₁²c₁²(s₁+c₁) - 3s₁s₂ - 2s₁²s₃ = s₁²(8c₁²s₁ + 8c₁³ - 6c₁ - 2s₃) = 2s₁²(s₁ + c₃)`. -/
theorem app_t2 :
    8 * sin u ^ 2 * cos u ^ 2 * (sin u + cos u) - 3 * sin u * sin (2 * u)
        - 2 * sin u ^ 2 * sin (3 * u)
      = sin u ^ 2 * (8 * cos u ^ 2 * sin u + 8 * cos u ^ 3 - 6 * cos u - 2 * sin (3 * u)) ∧
    sin u ^ 2 * (8 * cos u ^ 2 * sin u + 8 * cos u ^ 3 - 6 * cos u - 2 * sin (3 * u))
      = 2 * sin u ^ 2 * (sin u + cos (3 * u)) := by
  constructor <;> trig u

/-- Vertex `t_{4k+3}`: `-s₃X - s₃f(-π/6)` equals
`s₃(s₂ - 2s₁²) - s₁s₂ - 2s₁c₄ + c₁s₂`, which equals
`s₁[(1+2c₂)(s₂+c₂-1) - s₂ + 1 + c₂ - 2(2c₂²-1)] = s₁(2 - 2c₂² + 2s₂c₂) = 2s₁s₂(s₂+c₂)
 = 4s₁²c₁(s₂+c₂)`. -/
theorem app_t43 :
    -(2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u))
        - (2 * sin u * cos (4 * u) - sin (3 * u) * sin (2 * u) - cos u * sin (2 * u))
      = sin (3 * u) * (sin (2 * u) - 2 * sin u ^ 2) - sin u * sin (2 * u)
        - 2 * sin u * cos (4 * u) + cos u * sin (2 * u) ∧
    sin (3 * u) * (sin (2 * u) - 2 * sin u ^ 2) - sin u * sin (2 * u)
        - 2 * sin u * cos (4 * u) + cos u * sin (2 * u)
      = sin u * ((1 + 2 * cos (2 * u)) * (sin (2 * u) + cos (2 * u) - 1) - sin (2 * u) + 1
          + cos (2 * u) - 2 * (2 * cos (2 * u) ^ 2 - 1)) ∧
    sin u * ((1 + 2 * cos (2 * u)) * (sin (2 * u) + cos (2 * u) - 1) - sin (2 * u) + 1
          + cos (2 * u) - 2 * (2 * cos (2 * u) ^ 2 - 1))
      = sin u * (2 - 2 * cos (2 * u) ^ 2 + 2 * sin (2 * u) * cos (2 * u)) ∧
    sin u * (2 - 2 * cos (2 * u) ^ 2 + 2 * sin (2 * u) * cos (2 * u))
      = 2 * sin u * sin (2 * u) * (sin (2 * u) + cos (2 * u)) ∧
    2 * sin u * sin (2 * u) * (sin (2 * u) + cos (2 * u))
      = 4 * sin u ^ 2 * cos u * (sin (2 * u) + cos (2 * u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> trig u

/-- Vertex `t_{4k+2}`: `s₃Δ(D,t_{4k+3}) - s₃f(π/3)` equals
`2s₁s₂(s₂+c₂) + 2s₁s₄ - 2s₁²s₃ - s₁s₂ = s₁[2s₂² + 6s₂c₂ - (1-c₂)(1+2c₂) - s₂]
 = s₁(1 - c₂ - s₂ + 6s₂c₂) = -2s₁²(s₁-c₁)(2+3s₂+3c₂)`. -/
theorem app_t42 :
    4 * sin u ^ 2 * cos u * (sin (2 * u) + cos (2 * u))
        - (-2 * sin u * sin (4 * u) + 2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u))
      = 2 * sin u * sin (2 * u) * (sin (2 * u) + cos (2 * u)) + 2 * sin u * sin (4 * u)
        - 2 * sin u ^ 2 * sin (3 * u) - sin u * sin (2 * u) ∧
    2 * sin u * sin (2 * u) * (sin (2 * u) + cos (2 * u)) + 2 * sin u * sin (4 * u)
        - 2 * sin u ^ 2 * sin (3 * u) - sin u * sin (2 * u)
      = sin u * (2 * sin (2 * u) ^ 2 + 6 * sin (2 * u) * cos (2 * u)
          - (1 - cos (2 * u)) * (1 + 2 * cos (2 * u)) - sin (2 * u)) ∧
    sin u * (2 * sin (2 * u) ^ 2 + 6 * sin (2 * u) * cos (2 * u)
          - (1 - cos (2 * u)) * (1 + 2 * cos (2 * u)) - sin (2 * u))
      = sin u * (1 - cos (2 * u) - sin (2 * u) + 6 * sin (2 * u) * cos (2 * u)) ∧
    sin u * (1 - cos (2 * u) - sin (2 * u) + 6 * sin (2 * u) * cos (2 * u))
      = -2 * sin u ^ 2 * (sin u - cos u) * (2 + 3 * sin (2 * u) + 3 * cos (2 * u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> trig u

end basic

/-! ## The development (taken as definitions) and the sign values -/

/-- `Δ(z,w) = Im (conj z * w)` (Section 2 of the paper; the sign value of `w` is `Δ(D, w - A)`). -/
noncomputable def Δ (z w : ℂ) : ℝ := ((starRingEnd ℂ) z * w).im

/-- `e φ = exp(iφ)`. -/
noncomputable def e (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

/-- `σ = sin u / sin 3u`. -/
noncomputable def σ (u : ℝ) : ℝ := sin u / sin (3 * u)
/-- `σ' = sin 2u / sin 3u`. -/
noncomputable def σ' (u : ℝ) : ℝ := sin (2 * u) / sin (3 * u)
/-- `τ = π/3 - u`. -/
noncomputable def τ (u : ℝ) : ℝ := π / 3 - u
/-- `ψ = π/3 - 2u`, the direction of the edge `e₁`. -/
noncomputable def ψ (u : ℝ) : ℝ := π / 3 - 2 * u

/-- The endpoint (definition): `D = 2σ e^{4iτ} + σ' e^{iτ} + e^{i(5π/6-2u)} + e^{-iπ/6}`. -/
noncomputable def D (u : ℝ) : ℂ :=
  ((2 * σ u : ℝ) : ℂ) * e (4 * τ u) + ((σ' u : ℝ) : ℂ) * e (τ u) + e (5 * π / 6 - 2 * u)
    + e (-(π / 6))

/-- `b_{2k+1} = σ e^{4iτ}`. -/
noncomputable def b1 (u : ℝ) : ℂ := ((σ u : ℝ) : ℂ) * e (4 * τ u)
/-- `b_{2k+2} = b_{2k+1} + e^{iψ}`. -/
noncomputable def b2 (u : ℝ) : ℂ := b1 u + e (ψ u)
/-- `t_{2k+1} = b_{2k+1} + i e^{iψ}`. -/
noncomputable def t1 (u : ℝ) : ℂ := b1 u + Complex.I * e (ψ u)
/-- `t_{2k+2} = t_{2k+1} + e^{iψ}`. -/
noncomputable def t2 (u : ℝ) : ℂ := t1 u + e (ψ u)
/-- `t_{4k+3} = t_{2k+1} + σ' e^{iτ}`. -/
noncomputable def t43 (u : ℝ) : ℂ := t1 u + ((σ' u : ℝ) : ℂ) * e (τ u)
/-- `t_{4k+2} = t_{4k+3} - e^{iπ/3}`. -/
noncomputable def t42 (u : ℝ) : ℂ := t43 u - e (π / 3)
/-- `b_{4k+3} = t_{4k+3} + e^{-iπ/6}`. -/
noncomputable def b43 (u : ℝ) : ℂ := t43 u + e (-(π / 6))
/-- `b_{4k+4} = b_{4k+3} + e^{iπ/3}`. -/
noncomputable def b44 (u : ℝ) : ℂ := b43 u + e (π / 3)
/-- `E = b_{4k+3} + σ e^{4iτ}`. -/
noncomputable def E (u : ℝ) : ℂ := b43 u + ((σ u : ℝ) : ℂ) * e (4 * τ u)

/-- The eight closed forms `F_v` of the sign values. -/
noncomputable def F_b1 (u : ℝ) : ℝ := 16 * sin (u + π / 4) * sin (2 * u + π / 4)
noncomputable def F_b2 (u : ℝ) : ℝ := -16 * cos u
noncomputable def F_t1 (u : ℝ) : ℝ := 32 * √2 * cos u ^ 2 * sin (u + π / 4)
noncomputable def F_t2 (u : ℝ) : ℝ := -16 * sin (u - π / 4) * sin (2 * u + π / 4)
noncomputable def F_t42 (u : ℝ) : ℝ :=
  -16 * sin (u - π / 4) * (√2 + 3 * sin (2 * u + π / 4))
noncomputable def F_t43 (u : ℝ) : ℝ := 16 * √2 * cos u * sin (2 * u + π / 4)
noncomputable def F_b43 (u : ℝ) : ℝ := -16 * sin (u + π / 4) * sin (2 * u + π / 4)
noncomputable def F_b44 (u : ℝ) : ℝ := 64 * cos u * sin (u - π / 4) * sin (u + π / 4)

theorem Δ_eq (z w : ℂ) : Δ z w = z.re * w.im - z.im * w.re := by
  simp [Δ]; ring

theorem e_re (φ : ℝ) : (e φ).re = cos φ := Complex.exp_ofReal_mul_I_re φ
theorem e_im (φ : ℝ) : (e φ).im = sin φ := Complex.exp_ofReal_mul_I_im φ

theorem Δ_add_right (z w w' : ℂ) : Δ z (w + w') = Δ z w + Δ z w' := by
  simp [Δ_eq]; ring
theorem Δ_sub_right (z w w' : ℂ) : Δ z (w - w') = Δ z w - Δ z w' := by
  simp [Δ_eq]; ring
theorem Δ_add_left (z z' w : ℂ) : Δ (z + z') w = Δ z w + Δ z' w := by
  simp [Δ_eq]; ring
theorem Δ_smul_right (r : ℝ) (z w : ℂ) : Δ z ((r : ℂ) * w) = r * Δ z w := by
  simp [Δ_eq]; ring
theorem Δ_smul_left (r : ℝ) (z w : ℂ) : Δ ((r : ℂ) * z) w = r * Δ z w := by
  simp [Δ_eq]; ring
theorem Δ_self (z : ℂ) : Δ z z = 0 := by
  simp [Δ_eq]; ring

/-- `Δ(e^{iγ}, e^{iφ}) = sin(φ - γ)`. -/
theorem Δ_e_e (γ φ : ℝ) : Δ (e γ) (e φ) = sin (φ - γ) := by
  rw [Δ_eq, e_re, e_im, e_re, e_im, sin_sub]; ring

/-- `i e^{iφ} = e^{i(φ + π/2)}`. -/
theorem I_mul_e (φ : ℝ) : Complex.I * e φ = e (φ + π / 2) := by
  apply Complex.ext
  · simp [e_re, e_im, cos_add_pi_div_two]
  · simp [e_re, e_im, sin_add_pi_div_two]

/-- The general formula: `s₃ f(φ) = s₃ Δ(D, e^{iφ})` equals the displayed sum. -/
theorem s3_f (u φ : ℝ) (h : sin (3 * u) ≠ 0) : sin (3 * u) * Δ (D u) (e φ) = G u φ := by
  unfold D G
  simp only [Δ_add_left, Δ_smul_left, Δ_e_e]
  unfold σ σ' τ
  rw [show φ + 4 * u - 4 * π / 3 = φ - 4 * (π / 3 - u) by ring,
    show φ + 2 * u - 5 * π / 6 = φ - (5 * π / 6 - 2 * u) by ring,
    show φ + u - π / 3 = φ - (π / 3 - u) by ring,
    show φ + π / 6 = φ - -(π / 6) by ring]
  field_simp
  ring

/-- `D = E`: the endpoint `E` reached along the listed positions equals the closed form `D`. -/
theorem E_eq_D (u : ℝ) : E u = D u := by
  unfold E b43 t43 t1 b1 D
  rw [I_mul_e, show ψ u + π / 2 = 5 * π / 6 - 2 * u by unfold ψ; ring]
  push_cast
  ring

theorem b43_eq (u : ℝ) : b43 u = D u - b1 u := by
  rw [← E_eq_D]; unfold E b1; ring

/-- `s₃ X = 2s₁²s₃ + s₁s₂`, where `X = Δ(D, b_{2k+1})`. -/
theorem s3_X (u : ℝ) (h : sin (3 * u) ≠ 0) :
    sin (3 * u) * Δ (D u) (b1 u) = 2 * sin u ^ 2 * sin (3 * u) + sin u * sin (2 * u) := by
  have h1 : sin (3 * u) * Δ (D u) (b1 u) = σ u * G u (4 * (π / 3 - u)) := by
    rw [← s3_f u _ h]; unfold b1 τ; rw [Δ_smul_right]; ring
  rw [h1, G_X, ← X_trig]
  unfold σ
  field_simp

section values
variable (u : ℝ) (h : sin (3 * u) ≠ 0)
include h

/-- `s₃Δ(D,b_{2k+1}) = 2s₁²(s₃ + c₁)`. -/
theorem val_b1 : sin (3 * u) * Δ (D u) (b1 u) = 2 * sin u ^ 2 * (sin (3 * u) + cos u) := by
  rw [s3_X u h, comb_b1]

/-- `s₃Δ(D,b_{4k+3}) = -2s₁²(s₃ + c₁)`. -/
theorem val_b43 :
    sin (3 * u) * Δ (D u) (b43 u) = -2 * sin u ^ 2 * (sin (3 * u) + cos u) := by
  rw [b43_eq, Δ_sub_right, Δ_self, zero_sub, mul_neg, val_b1 u h]; ring

/-- `s₃Δ(D,b_{2k+2}) = -4s₁²c₁`. -/
theorem val_b2 : sin (3 * u) * Δ (D u) (b2 u) = -4 * sin u ^ 2 * cos u := by
  unfold b2 ψ
  rw [Δ_add_right, mul_add, s3_X u h, s3_f u _ h, G_a', (comb_b2 u).1, (comb_b2 u).2]

/-- `s₃Δ(D,t_{2k+1}) = 8s₁²c₁²(s₁ + c₁)`. -/
theorem val_t1 :
    sin (3 * u) * Δ (D u) (t1 u) = 8 * sin u ^ 2 * cos u ^ 2 * (sin u + cos u) := by
  unfold t1
  rw [I_mul_e, show ψ u + π / 2 = 5 * π / 6 - 2 * u by unfold ψ; ring,
    Δ_add_right, mul_add, s3_X u h, s3_f u _ h, G_b', (comb_t1 u).1, (comb_t1 u).2]

/-- `s₃Δ(D,t_{2k+2}) = 2s₁²(s₁ + c₃)`. -/
theorem val_t2 : sin (3 * u) * Δ (D u) (t2 u) = 2 * sin u ^ 2 * (sin u + cos (3 * u)) := by
  unfold t2 ψ
  rw [Δ_add_right, mul_add, val_t1 u h, s3_f u _ h, G_a', ← (app_t2 u).2, ← (app_t2 u).1]
  ring

/-- `s₃Δ(D,t_{4k+3}) = 4s₁²c₁(s₂ + c₂)`. -/
theorem val_t43 :
    sin (3 * u) * Δ (D u) (t43 u) = 4 * sin u ^ 2 * cos u * (sin (2 * u) + cos (2 * u)) := by
  have e1 : t43 u = b43 u - e (-(π / 6)) := by unfold b43; ring
  have a := app_t43 u
  rw [e1, Δ_sub_right, mul_sub, val_b43 u h, s3_f u _ h, G_c]
  linarith [a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, comb_b1 u]

/-- `s₃Δ(D,t_{4k+2}) = -2s₁²(s₁ - c₁)(2 + 3s₂ + 3c₂)`. -/
theorem val_t42 : sin (3 * u) * Δ (D u) (t42 u)
    = -2 * sin u ^ 2 * (sin u - cos u) * (2 + 3 * sin (2 * u) + 3 * cos (2 * u)) := by
  have a := app_t42 u
  unfold t42
  rw [Δ_sub_right, mul_sub, val_t43 u h, s3_f u _ h, G_d',
    ← a.2.2.2, ← a.2.2.1, ← a.2.1, ← a.1]

/-- `s₃Δ(D,b_{4k+4}) = -8s₁²c₁c₂`. -/
theorem val_b44 :
    sin (3 * u) * Δ (D u) (b44 u) = -8 * sin u ^ 2 * cos u * cos (2 * u) := by
  unfold b44
  rw [Δ_add_right, mul_add, val_b43 u h, s3_f u _ h, G_d']
  linarith [(comb_b44 u).1, (comb_b44 u).2, comb_b1 u]

/-- **Sign values.** Given the positions defined above: `4 sin 3u · Δ(D,v) = sin²u · F_v(u)` for the eight endpoints `v`. -/
theorem sign_values :
    4 * sin (3 * u) * Δ (D u) (b1 u) = sin u ^ 2 * F_b1 u ∧
    4 * sin (3 * u) * Δ (D u) (b2 u) = sin u ^ 2 * F_b2 u ∧
    4 * sin (3 * u) * Δ (D u) (t1 u) = sin u ^ 2 * F_t1 u ∧
    4 * sin (3 * u) * Δ (D u) (t2 u) = sin u ^ 2 * F_t2 u ∧
    4 * sin (3 * u) * Δ (D u) (t42 u) = sin u ^ 2 * F_t42 u ∧
    4 * sin (3 * u) * Δ (D u) (t43 u) = sin u ^ 2 * F_t43 u ∧
    4 * sin (3 * u) * Δ (D u) (b43 u) = sin u ^ 2 * F_b43 u ∧
    4 * sin (3 * u) * Δ (D u) (b44 u) = sin u ^ 2 * F_b44 u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, val_b1 u h]; unfold F_b1; trig u
  · rw [mul_assoc, val_b2 u h]; unfold F_b2; ring
  · rw [mul_assoc, val_t1 u h]; unfold F_t1; trig u
  · rw [mul_assoc, val_t2 u h]; unfold F_t2; trig u
  · rw [mul_assoc, val_t42 u h]; unfold F_t42; trig u
  · rw [mul_assoc, val_t43 u h]; unfold F_t43; trig u
  · rw [mul_assoc, val_b43 u h]; unfold F_b43; trig u
  · rw [mul_assoc, val_b44 u h]; unfold F_b44; trig u

end values

/-! ## The sign analysis -/

/-- For `n = 6k+4`, `k ≥ 1`, `u = (2k+1)π/n`: `3u = π - π/n` and
`3π/10 ≤ u < π/3`. -/
theorem u_range (k : ℕ) (hk : 1 ≤ k) :
    3 * ((2 * k + 1) * π / (6 * k + 4)) = π - π / (6 * k + 4) ∧
    3 * π / 10 ≤ (2 * k + 1) * π / (6 * k + 4) ∧ (2 * k + 1) * π / (6 * k + 4) < π / 3 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 6 * k + 4 := by positivity
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith [pi_pos, mul_le_mul_of_nonneg_right hk' pi_pos.le]
  · rw [div_lt_div_iff₀ hpos (by norm_num)]
    nlinarith [pi_pos]

section signs
variable (u : ℝ) (h1 : π / 4 < u) (h2 : u < π / 3)
include h1 h2

/-- Elementary sign facts for `π/4 < u < π/3`. -/
theorem sign_facts :
    0 < cos u ∧ 0 < sin (u + π / 4) ∧ 0 < sin (u - π / 4) ∧ 0 < sin (2 * u + π / 4) ∧
    0 < sin (3 * u) ∧ 0 < sin u := by
  have hp := pi_pos
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

/-- `3π/4 < 2u + π/4 < 11π/12`. -/
theorem angle_range : 3 * π / 4 < 2 * u + π / 4 ∧ 2 * u + π / 4 < 11 * π / 12 := by
  constructor <;> linarith

/-- Signs of the eight closed forms `F_v`. -/
theorem F_signs :
    0 < F_b1 u ∧ F_b2 u < 0 ∧ 0 < F_t1 u ∧ F_t2 u < 0 ∧
    F_t42 u < 0 ∧ 0 < F_t43 u ∧ F_b43 u < 0 ∧ 0 < F_b44 u := by
  obtain ⟨hc, ha, hs, hb, -, -⟩ := sign_facts u h1 h2
  have hr : (0 : ℝ) < √2 := by positivity
  unfold F_b1 F_b2 F_t1 F_t2 F_t42 F_t43 F_b43 F_b44
  refine ⟨by positivity, by linarith, by positivity, ?_, ?_, by positivity, ?_, by positivity⟩
  · nlinarith [mul_pos hs hb]
  · nlinarith [mul_pos hs (show 0 < √2 + 3 * sin (2 * u + π / 4) by positivity)]
  · nlinarith [mul_pos ha hb]

omit h1 h2 in
private theorem pos_of {a x r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a * x = r) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hx)]

omit h1 h2 in
private theorem neg_of {a x r : ℝ} (ha : 0 < a) (hr : r < 0) (h : a * x = r) : x < 0 := by
  by_contra hx
  rw [not_lt] at hx
  nlinarith [mul_nonneg ha.le hx]

/-- **Signs.** For `π/4 < u < π/3`, `Δ(D,v)` is positive for
`v = b_{2k+1}, t_{2k+1}, t_{4k+3}, b_{4k+4}` and negative for
`v = b_{2k+2}, t_{2k+2}, t_{4k+2}, b_{4k+3}`. -/
theorem value_signs :
    0 < Δ (D u) (b1 u) ∧ 0 < Δ (D u) (t1 u) ∧ 0 < Δ (D u) (t43 u) ∧ 0 < Δ (D u) (b44 u) ∧
    Δ (D u) (b2 u) < 0 ∧ Δ (D u) (t2 u) < 0 ∧ Δ (D u) (t42 u) < 0 ∧ Δ (D u) (b43 u) < 0 := by
  obtain ⟨-, -, -, -, h3, hs⟩ := sign_facts u h1 h2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := F_signs u h1 h2
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := sign_values u h3.ne'
  have h4 : 0 < 4 * sin (3 * u) := by positivity
  have hs2 : 0 < sin u ^ 2 := by positivity
  exact ⟨pos_of h4 (mul_pos hs2 f1) p1, pos_of h4 (mul_pos hs2 f3) p3,
    pos_of h4 (mul_pos hs2 f6) p6, pos_of h4 (mul_pos hs2 f8) p8,
    neg_of h4 (mul_neg_of_pos_of_neg hs2 f2) p2, neg_of h4 (mul_neg_of_pos_of_neg hs2 f4) p4,
    neg_of h4 (mul_neg_of_pos_of_neg hs2 f5) p5, neg_of h4 (mul_neg_of_pos_of_neg hs2 f7) p7⟩

/-- **Condition (1) of Lemma 2.1 at every glued edge** (with `A = 0`). Each glued edge
`e₁ = b_{2k+1}b_{2k+2}`, `e₂ = t_{2k+1}t_{2k+2}`, `e₃ = t_{4k+2}t_{4k+3}`,
`e₄ = b_{4k+3}t_{4k+3}`, `e₅ = b_{4k+3}b_{4k+4}` has its endpoints strictly on opposite
sides of the line through `0` and `D`. -/
theorem glued_edges_sep :
    Δ (D u) (b1 u) * Δ (D u) (b2 u) < 0 ∧ Δ (D u) (t1 u) * Δ (D u) (t2 u) < 0 ∧
    Δ (D u) (t42 u) * Δ (D u) (t43 u) < 0 ∧ Δ (D u) (b43 u) * Δ (D u) (t43 u) < 0 ∧
    Δ (D u) (b43 u) * Δ (D u) (b44 u) < 0 := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := value_signs u h1 h2
  exact ⟨mul_neg_of_pos_of_neg q1 q5, mul_neg_of_pos_of_neg q2 q6,
    mul_neg_of_neg_of_pos q7 q3, mul_neg_of_neg_of_pos q8 q3, mul_neg_of_neg_of_pos q8 q4⟩

end signs

/-- **The members of the family.** For `n = 6k+4`, `k ≥ 1` and
`u = (2k+1)π/n`, the separation condition holds at all five glued edges. -/
theorem works_unit_height (k : ℕ) (hk : 1 ≤ k) :
    let u : ℝ := (2 * k + 1) * π / (6 * k + 4)
    Δ (D u) (b1 u) * Δ (D u) (b2 u) < 0 ∧ Δ (D u) (t1 u) * Δ (D u) (t2 u) < 0 ∧
    Δ (D u) (t42 u) * Δ (D u) (t43 u) < 0 ∧ Δ (D u) (b43 u) * Δ (D u) (t43 u) < 0 ∧
    Δ (D u) (b43 u) * Δ (D u) (b44 u) < 0 := by
  obtain ⟨-, hl, hr⟩ := u_range k hk
  exact glued_edges_sep _ (by linarith [pi_pos]) hr

end GG91

#print axioms GG91.s3_eq
#print axioms GG91.one_sub_c2
#print axioms GG91.c1s2_sub_s1c2
#print axioms GG91.c2_sub_c4
#print axioms GG91.s3_add_s1
#print axioms GG91.one_sub_c2_add_s2
#print axioms GG91.s1s2
#print axioms GG91.c1s2
#print axioms GG91.c1s2'
#print axioms GG91.app_c3
#print axioms GG91.app_s1
#print axioms GG91.s4_eq
#print axioms GG91.c4_eq
#print axioms GG91.two_s1s3
#print axioms GG91.s2_sub
#print axioms GG91.one_sub_c2_sub_s2
#print axioms GG91.app_factor
#print axioms GG91.conv_add
#print axioms GG91.conv_sub
#print axioms GG91.conv_two
#print axioms GG91.conv_b1
#print axioms GG91.conv_t2
#print axioms GG91.conv_c2
#print axioms GG91.G_a
#print axioms GG91.G_a'
#print axioms GG91.G_b
#print axioms GG91.G_b'
#print axioms GG91.G_c
#print axioms GG91.G_d
#print axioms GG91.G_d'
#print axioms GG91.G_X
#print axioms GG91.X_trig
#print axioms GG91.comb_b1
#print axioms GG91.comb_b2
#print axioms GG91.comb_b44
#print axioms GG91.comb_t1
#print axioms GG91.app_t2
#print axioms GG91.app_t43
#print axioms GG91.app_t42
#print axioms GG91.s3_f
#print axioms GG91.E_eq_D
#print axioms GG91.s3_X
#print axioms GG91.sign_values
#print axioms GG91.u_range
#print axioms GG91.sign_facts
#print axioms GG91.angle_range
#print axioms GG91.F_signs
#print axioms GG91.value_signs
#print axioms GG91.glued_edges_sep
#print axioms GG91.works_unit_height
