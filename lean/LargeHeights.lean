/-
Section 4 (large heights) and Section 7 (boxes, existence part) of
"Closed saddle connections on right prisms over regular polygons".

Scope.  The vertex positions of the developments of `G(a,c)` and `K(a,c)` are
taken as DEFINITIONS below, as written in the proofs of Theorem 4.2 and
Proposition 4.3 (first band `[0,a] × [0,h]`, `w = (γ, σ)`, second band along `w`,
`b = t - i h w`).  That they are the developments of the face sequences, and
Lemma 2.1 (the criterion), are not formalized.  `σ`, `γ` are real numbers with
`σ > 0` and `σ² + γ² = 1` (in the paper `σ = sin(2π/n)`, `γ = cos(2π/n)`).
A point is a pair `(x, y) : ℝ × ℝ` and `Δ(p, q) = p.1 q.2 - p.2 q.1`.
"`G(a,c)` works" (`WorksG`) means: condition (1) of Lemma 2.1,
`Δ(D, x - A) Δ(D, y - A) < 0`, holds at every glued edge `xy`, with the sign values
computed from the defined positions.
-/
import Mathlib

open Real

namespace GG91.Large

noncomputable section

/-- `Δ(p, q) = p_x q_y - p_y q_x`. -/
def Δ (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- `Φ = acσ - h²σ - hγ(a+c)` (Theorem 4.2). -/
def Φ (σ γ h a c : ℝ) : ℝ := a * c * σ - h ^ 2 * σ - h * γ * (a + c)

/-! ## Quadratics: sign versus the largest root -/

/-- For `p > 0`, `C ≤ 0`, `x > 0`: `p x² + B x + C < 0` iff `x` is below the largest root. -/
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

/-- For `p > 0`, `C ≤ 0`, `x > 0`: `p x² + B x + C > 0` iff `x` is above the largest root. -/
theorem quad_pos_iff {p B C x : ℝ} (hp : 0 < p) (hC : C ≤ 0) (hx : 0 < x) :
    0 < p * x ^ 2 + B * x + C ↔ (-B + √(B ^ 2 - 4 * p * C)) / (2 * p) < x := by
  set s := √(B ^ 2 - 4 * p * C) with hs_def
  have hs : s ^ 2 = B ^ 2 - 4 * p * C := Real.sq_sqrt (by nlinarith)
  have hsB : -B ≤ s := le_trans (neg_le_abs B) (Real.abs_le_sqrt (by nlinarith))
  have key : 4 * p * (p * x ^ 2 + B * x + C) = (2 * p * x + B - s) * (2 * p * x + B + s) := by
    linear_combination hs
  have hpos : 0 < 2 * p * x + B + s := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  constructor
  · intro hQ
    by_contra hc
    have h1 : 2 * p * x + B - s ≤ 0 := by linarith
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 hpos.le
    nlinarith
  · intro hx'
    have h1 : 0 < (2 * p * x + B - s) * (2 * p * x + B + s) := mul_pos (by linarith) hpos
    nlinarith

/-! ## Theorem 4.2: the family `G(a,c)` -/

/-- `b_j = (j, 0)`, `0 ≤ j ≤ a` (first band). -/
def Gb (j : ℝ) : ℝ × ℝ := (j, 0)
/-- `t_j = (j, h)`, `0 ≤ j ≤ a` (first band). -/
def Gt (h j : ℝ) : ℝ × ℝ := (j, h)
/-- `t_{a+k} = t_a + k w`, `w = (γ, σ)`. -/
def Gt2 (σ γ h a k : ℝ) : ℝ × ℝ := (a + k * γ, h + k * σ)
/-- `b_{a+k} = t_a + k w - i h w`. -/
def Gb2 (σ γ h a k : ℝ) : ℝ × ℝ := (a + k * γ + h * σ, h + k * σ - h * γ)
/-- `D = E - A = b_{a+c}` (here `A = b_0 = (0,0)`). -/
def GD (σ γ h a c : ℝ) : ℝ × ℝ := Gb2 σ γ h a c

/-- Condition (1) at the `a + c` glued edges of `G(a,c)`: `b_jt_j` (`1 ≤ j ≤ a-1`),
`t_{a-1}t_a`, `t_at_{a+1}`, `b_{a+k}t_{a+k}` (`1 ≤ k ≤ c-1`). -/
def WorksG (σ γ h : ℝ) (a c : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j < a →
      Δ (GD σ γ h a c) (Gb j) * Δ (GD σ γ h a c) (Gt h j) < 0) ∧
    Δ (GD σ γ h a c) (Gt h (a - 1)) * Δ (GD σ γ h a c) (Gt h a) < 0 ∧
    Δ (GD σ γ h a c) (Gt h a) * Δ (GD σ γ h a c) (Gt2 σ γ h a 1) < 0 ∧
    (∀ k : ℕ, 1 ≤ k → k < c →
      Δ (GD σ γ h a c) (Gt2 σ γ h a k) * Δ (GD σ γ h a c) (Gb2 σ γ h a k) < 0)

/-- The sign values of `G(a,c)` (items (i)-(iv) of the proof of Theorem 4.2), with
`D_y = cσ + h(1-γ)` and `W = aσ + h(1-γ)`. -/
theorem G_values {σ γ h : ℝ} (hu : σ ^ 2 + γ ^ 2 = 1) (a c j k : ℝ) :
    Δ (GD σ γ h a c) (Gb j) = -j * (c * σ + h * (1 - γ)) ∧
    Δ (GD σ γ h a c) (Gt h j) = -Φ σ γ h a c + (a - j) * (c * σ + h * (1 - γ)) ∧
    Δ (GD σ γ h a c) (Gt2 σ γ h a k) = -Φ σ γ h a c + k * (a * σ + h * (1 - γ)) ∧
    Δ (GD σ γ h a c) (Gb2 σ γ h a k) = (k - c) * (a * σ + h * (1 - γ)) := by
  simp only [Δ, GD, Gb2, Gb, Gt, Gt2, Φ]
  refine ⟨by ring, by ring, by linear_combination (k * h) * hu,
    by linear_combination ((k - c) * h) * hu⟩

/-- **Theorem 4.2.** For integers `a, c ≥ 1` and `h > 0`, `G(a,c)` works iff
`0 < Φ < h(1-γ) + σ min(a,c)`. -/
theorem G_works {σ γ h : ℝ} {a c : ℕ} (hσ : 0 < σ) (hu : σ ^ 2 + γ ^ 2 = 1) (hh : 0 < h)
    (ha : 1 ≤ a) (hc : 1 ≤ c) :
    WorksG σ γ h a c ↔
      0 < Φ σ γ h a c ∧ Φ σ γ h a c < h * (1 - γ) + σ * min (a : ℝ) c := by
  have hγ : 0 < 1 - γ := by nlinarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set P := Φ σ γ h a c
  have hDy : 0 < c * σ + h * (1 - γ) := by positivity
  have hW : 0 < a * σ + h * (1 - γ) := by positivity
  have V := fun j k : ℝ => G_values (h := h) hu a c j k
  unfold WorksG
  simp only [(V _ 0).1, (V _ 0).2.1, (V 0 _).2.2.1, (V 0 _).2.2.2]
  constructor
  · rintro ⟨-, h2, h3, -⟩
    have e2 : (-P + c * σ + h * (1 - γ) - 0) * (-P) < 0 := by
      have : (a : ℝ) - (a - 1) = 1 := by ring
      rw [this, sub_self] at h2; linarith [h2]
    have e3 : (-P) * (-P + (a * σ + h * (1 - γ))) < 0 := by
      rw [sub_self] at h3; linarith [h3]
    have p0 : 0 < P := by
      by_contra hp; push Not at hp
      nlinarith [mul_nonneg (show 0 ≤ -P + c * σ + h * (1 - γ) - 0 by linarith)
        (show 0 ≤ -P by linarith)]
    have pD : P < c * σ + h * (1 - γ) := by
      by_contra hp; push Not at hp
      nlinarith [mul_nonneg (show 0 ≤ -(-P + c * σ + h * (1 - γ) - 0) by linarith) p0.le]
    have pW : P < a * σ + h * (1 - γ) := by
      by_contra hp; push Not at hp
      nlinarith [mul_nonneg p0.le (show 0 ≤ -(-P + (a * σ + h * (1 - γ))) by linarith)]
    refine ⟨p0, ?_⟩
    rcases le_total (a : ℝ) c with hac | hac
    · rw [min_eq_left hac]; linarith
    · rw [min_eq_right hac]; linarith
  · rintro ⟨p0, p1⟩
    have hmD : σ * min (a : ℝ) c ≤ σ * c := mul_le_mul_of_nonneg_left (min_le_right _ _) hσ.le
    have hmW : σ * min (a : ℝ) c ≤ σ * a := mul_le_mul_of_nonneg_left (min_le_left _ _) hσ.le
    have pD : P < c * σ + h * (1 - γ) := by linarith
    have pW : P < a * σ + h * (1 - γ) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj1 hja
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hja' : (j : ℝ) + 1 ≤ a := by exact_mod_cast hja
      apply mul_neg_of_neg_of_pos (by nlinarith)
      nlinarith
    · apply mul_neg_of_pos_of_neg <;> nlinarith
    · apply mul_neg_of_neg_of_pos <;> nlinarith
    · intro k hk1 hkc
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkc' : (k : ℝ) + 1 ≤ c := by exact_mod_cast hkc
      apply mul_neg_of_pos_of_neg (by nlinarith)
      nlinarith

/-- Theorem 4.2, last statement: `Φ = σ(a - hλ)(c - hλ) - h²/σ`, `λ = γ/σ`. -/
theorem Phi_eq {σ γ h a c : ℝ} (hσ : 0 < σ) (hu : σ ^ 2 + γ ^ 2 = 1) :
    Φ σ γ h a c = σ * (a - h * (γ / σ)) * (c - h * (γ / σ)) - h ^ 2 / σ := by
  have hs : σ ≠ 0 := hσ.ne'
  have : σ * (a - h * (γ / σ)) * (c - h * (γ / σ)) - h ^ 2 / σ
      = a * c * σ - h * γ * (a + c) + h ^ 2 * (γ ^ 2 - 1) / σ := by
    field_simp; ring
  rw [this, show γ ^ 2 - 1 = -σ ^ 2 by linarith]
  unfold Φ; field_simp; ring

/-- Theorem 4.2, interval form: `G(a,c)` works iff `h_- < h < h_+`, where `h_+` is the
positive root of `σh² + γ(a+c)h - acσ` and `h_- ≥ 0` the largest root of
`σh² + (γ(a+c) + 1 - γ)h - σ(ac - min(a,c))`. -/
theorem G_interval {σ γ h : ℝ} {a c : ℕ} (hσ : 0 < σ) (hu : σ ^ 2 + γ ^ 2 = 1) (hh : 0 < h)
    (ha : 1 ≤ a) (hc : 1 ≤ c) :
    WorksG σ γ h a c ↔
      (-(γ * (a + c) + 1 - γ) + √((γ * (a + c) + 1 - γ) ^ 2
          - 4 * σ * (-(σ * (a * c - min (a : ℝ) c))))) / (2 * σ) < h ∧
      h < (-(γ * (a + c)) + √((γ * (a + c)) ^ 2 - 4 * σ * (-(a * c * σ)))) / (2 * σ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hmin : min (a : ℝ) c ≤ a * c := by
    rcases le_total (a : ℝ) c with h' | h'
    · rw [min_eq_left h']; nlinarith
    · rw [min_eq_right h']; nlinarith
  have hacσ : 0 < (a : ℝ) * c * σ := mul_pos (mul_pos (by linarith) (by linarith)) hσ
  rw [G_works hσ hu hh ha hc, ← quad_neg_iff hσ (by linarith) hh,
    ← quad_pos_iff hσ (by nlinarith) hh]
  unfold Φ
  constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

/-! ## Proposition 4.3: the family `K(a,c)` -/

/-- `b_j = (j-1, 0)`, `1 ≤ j ≤ a+1`. -/
def Kb (j : ℝ) : ℝ × ℝ := (j - 1, 0)
/-- `t_j = (j-1, h)`, `1 ≤ j ≤ a+1`. -/
def Kt (h j : ℝ) : ℝ × ℝ := (j - 1, h)
/-- `A = b_0 = -w`. -/
def KA (σ γ : ℝ) : ℝ × ℝ := (-γ, -σ)
/-- `D = E - A`, `E = b_{a+c+1} = (a,h) + (c - ih) w`. -/
def KD (σ γ h a c : ℝ) : ℝ × ℝ := Gb2 σ γ h a c - KA σ γ

/-- Condition (1) at the glued edges of `K(a,c)`: `b_1b_2`, `b_jt_j` (`2 ≤ j ≤ a`),
`t_at_{a+1}`, `t_{a+1}t_{a+2}`, `b_{a+1+k}t_{a+1+k}` (`1 ≤ k ≤ c-1`); sign values
`Δ(D, v - A)`.  Here `t_{a+1+k} = Gt2 … k` and `b_{a+1+k} = Gb2 … k`. -/
def WorksK (σ γ h : ℝ) (a c : ℕ) : Prop :=
  Δ (KD σ γ h a c) (Kb 1 - KA σ γ) * Δ (KD σ γ h a c) (Kb 2 - KA σ γ) < 0 ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ a →
      Δ (KD σ γ h a c) (Kb j - KA σ γ) * Δ (KD σ γ h a c) (Kt h j - KA σ γ) < 0) ∧
    Δ (KD σ γ h a c) (Kt h a - KA σ γ) * Δ (KD σ γ h a c) (Kt h (a + 1) - KA σ γ) < 0 ∧
    Δ (KD σ γ h a c) (Kt h (a + 1) - KA σ γ) *
      Δ (KD σ γ h a c) (Gt2 σ γ h a 1 - KA σ γ) < 0 ∧
    (∀ k : ℕ, 1 ≤ k → k < c →
      Δ (KD σ γ h a c) (Gt2 σ γ h a k - KA σ γ) *
        Δ (KD σ γ h a c) (Gb2 σ γ h a k - KA σ γ) < 0)

/-- The sign values of `K(a,c)` (proof of Proposition 4.3), with `Ψ = h - Φ`,
`D_y = (c+1)σ + h(1-γ)`, `W = aσ + h(1-γ)`. -/
theorem K_values {σ γ h : ℝ} (hu : σ ^ 2 + γ ^ 2 = 1) (a c j k : ℝ) :
    Δ (KD σ γ h a c) (Kb j - KA σ γ)
      = (a * σ + h * (1 - γ)) - (j - 1) * ((c + 1) * σ + h * (1 - γ)) ∧
    Δ (KD σ γ h a c) (Kt h j - KA σ γ)
      = (h - Φ σ γ h a c) + (a + 1 - j) * ((c + 1) * σ + h * (1 - γ)) ∧
    Δ (KD σ γ h a c) (Gt2 σ γ h a k - KA σ γ)
      = (h - Φ σ γ h a c) + k * (a * σ + h * (1 - γ)) ∧
    Δ (KD σ γ h a c) (Gb2 σ γ h a k - KA σ γ) = (k - c) * (a * σ + h * (1 - γ)) := by
  simp only [Δ, KD, KA, Gb2, Kb, Kt, Gt2, Φ, Prod.fst_sub, Prod.snd_sub]
  refine ⟨by linear_combination h * hu, by linear_combination h * hu,
    by linear_combination ((k + 1) * h) * hu, by linear_combination ((k - c) * h) * hu⟩

/-- **Proposition 4.3.** For integers `1 ≤ a ≤ c` and `h > 0`, `K(a,c)` works iff
`h < Φ < h(2-γ) + aσ`. -/
theorem K_works {σ γ h : ℝ} {a c : ℕ} (hσ : 0 < σ) (hu : σ ^ 2 + γ ^ 2 = 1) (hh : 0 < h)
    (ha : 1 ≤ a) (hac : a ≤ c) :
    WorksK σ γ h a c ↔ h < Φ σ γ h a c ∧ Φ σ γ h a c < h * (2 - γ) + a * σ := by
  have hγ : 0 < 1 - γ := by nlinarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac
  set P := Φ σ γ h a c
  have hDy : 0 < (c + 1) * σ + h * (1 - γ) := by positivity
  have hW : 0 < a * σ + h * (1 - γ) := by positivity
  have V := fun j k : ℝ => K_values (h := h) hu a c j k
  unfold WorksK
  simp only [(V _ 0).1, (V _ 0).2.1, (V 0 _).2.2.1, (V 0 _).2.2.2]
  constructor
  · rintro ⟨-, -, h3, h4, -⟩
    have e3 : (h - P + ((c + 1) * σ + h * (1 - γ))) * (h - P) < 0 := by
      have e : (a : ℝ) + 1 - a = 1 := by ring
      have e' : (a : ℝ) + 1 - (a + 1) = 0 := by ring
      rw [e, e'] at h3; linarith [h3]
    have e4 : (h - P) * (h - P + (a * σ + h * (1 - γ))) < 0 := by
      have e' : (a : ℝ) + 1 - (a + 1) = 0 := by ring
      rw [e'] at h4; linarith [h4]
    have q0 : h - P < 0 := by
      by_contra hp; push Not at hp
      nlinarith [mul_nonneg (show 0 ≤ h - P + ((c + 1) * σ + h * (1 - γ)) by linarith) hp]
    have qW : 0 < h - P + (a * σ + h * (1 - γ)) := by
      by_contra hp; push Not at hp
      nlinarith [mul_nonneg (show 0 ≤ -(h - P) by linarith) (show 0 ≤ -(h - P + (a * σ + h * (1 - γ))) by linarith)]
    constructor <;> linarith
  · rintro ⟨p0, p1⟩
    have hWD : a * σ + h * (1 - γ) < (c + 1) * σ + h * (1 - γ) := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply mul_neg_of_pos_of_neg <;> nlinarith
    · intro j hj2 hja
      have hj : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      have hja' : (j : ℝ) ≤ a := by exact_mod_cast hja
      apply mul_neg_of_neg_of_pos <;> nlinarith
    · apply mul_neg_of_pos_of_neg <;> nlinarith
    · apply mul_neg_of_neg_of_pos <;> nlinarith
    · intro k hk1 hkc
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkc' : (k : ℝ) + 1 ≤ c := by exact_mod_cast hkc
      apply mul_neg_of_pos_of_neg (by nlinarith)
      nlinarith

/-- Proposition 4.3, interval form: `K(a,c)` works iff `k_- < h < k_+`, where `k_+` is
the positive root of `σh² + (γ(a+c) + 1)h - acσ` and `k_- ≥ 0` the largest root of
`σh² + (γ(a+c) + 2 - γ)h + aσ - acσ`. -/
theorem K_interval {σ γ h : ℝ} {a c : ℕ} (hσ : 0 < σ) (hu : σ ^ 2 + γ ^ 2 = 1) (hh : 0 < h)
    (ha : 1 ≤ a) (hac : a ≤ c) :
    WorksK σ γ h a c ↔
      (-(γ * (a + c) + 2 - γ) + √((γ * (a + c) + 2 - γ) ^ 2
          - 4 * σ * (a * σ - a * c * σ))) / (2 * σ) < h ∧
      h < (-(γ * (a + c) + 1) + √((γ * (a + c) + 1) ^ 2 - 4 * σ * (-(a * c * σ)))) / (2 * σ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hacσ : 0 < (a : ℝ) * c * σ := mul_pos (mul_pos (by linarith) (by linarith)) hσ
  have hacσ' : 0 ≤ (a : ℝ) * σ * (c - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hσ.le) (by linarith)
  rw [K_works hσ hu hh ha hac, ← quad_neg_iff hσ (by linarith) hh,
    ← quad_pos_iff hσ (by nlinarith) hh]
  unfold Φ
  constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

/-! ## Corollary 4.4 -/

/-- **Corollary 4.4 (window argument)**, for real `σ > 0`, `γ ≥ 0`, `σ² + γ² = 1`, an
integer `n ≥ 2` and `h > (n-1)σ`: with `λ = γ/σ`, `a = ⌊hλ⌋ + 1`, `a' = a - hλ`,
`H' = h/σ`, every integer `c ≡ -a (mod n)` with
`hλ + H'²/a' < c < hλ + (H'² + H')/a' + 1` satisfies `c ≥ a ≥ 1` and the inequalities
`0 < Φ < h(1-γ) + σ min(a,c)` of Theorem 4.2, and such an integer `c` exists. -/
theorem cor_window {σ γ h : ℝ} {n : ℕ} (hσ : 0 < σ) (hγ : 0 ≤ γ) (hu : σ ^ 2 + γ ^ 2 = 1)
    (hn : 2 ≤ n) (hh : (n - 1) * σ < h) :
    let a : ℤ := ⌊h * (γ / σ)⌋ + 1
    let a' : ℝ := a - h * (γ / σ)
    let H' : ℝ := h / σ
    (∀ c : ℤ, (n : ℤ) ∣ a + c → h * (γ / σ) + H' ^ 2 / a' < c →
        (c : ℝ) < h * (γ / σ) + (H' ^ 2 + H') / a' + 1 →
        1 ≤ a ∧ a ≤ c ∧ 0 < Φ σ γ h a c ∧
          Φ σ γ h a c < h * (1 - γ) + σ * min (a : ℝ) c) ∧
    ∃ c : ℤ, (n : ℤ) ∣ a + c ∧ h * (γ / σ) + H' ^ 2 / a' < c ∧
        (c : ℝ) < h * (γ / σ) + (H' ^ 2 + H') / a' + 1 := by
  intro a a' H'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < h := by nlinarith
  have hx0 : 0 ≤ h * (γ / σ) := by positivity
  have hfl := Int.floor_le (h * (γ / σ))
  have hfl' := Int.lt_floor_add_one (h * (γ / σ))
  have ha'0 : 0 < a' := by simp only [a', a]; push_cast; linarith
  have ha'1 : a' ≤ 1 := by simp only [a', a]; push_cast; linarith
  have ha1 : 1 ≤ a := by
    have : 0 ≤ ⌊h * (γ / σ)⌋ := Int.floor_nonneg.mpr hx0
    simp only [a]; omega
  have hhH : h = σ * H' := by simp only [H']; field_simp
  have hx : h * (γ / σ) = H' * γ := by rw [hhH]; field_simp
  have hH : (n : ℝ) - 1 < H' := by
    simp only [H']; rw [lt_div_iff₀ hσ]; linarith
  have hH1 : 1 < H' := by linarith
  have haR : (a : ℝ) = H' * γ + a' := by simp only [a']; rw [hx]; ring
  refine ⟨?_, ?_⟩
  · intro c _ hlo hhi
    set c' : ℝ := c - H' * γ with hc'
    have lo : H' ^ 2 < a' * c' := by
      have : H' ^ 2 / a' < c' := by rw [hc']; linarith
      rw [div_lt_iff₀ ha'0] at this; linarith
    have hi : a' * c' < H' ^ 2 + H' + a' := by
      have : c' - 1 < (H' ^ 2 + H') / a' := by rw [hc']; linarith
      rw [lt_div_iff₀ ha'0] at this; nlinarith
    have hcR : (c : ℝ) = H' * γ + c' := by rw [hc']; ring
    have hca : (a : ℝ) < c := by
      have h1 : H' ^ 2 ≤ H' ^ 2 / a' := by
        rw [le_div_iff₀ ha'0]; nlinarith
      have h2 : 1 < H' ^ 2 := by nlinarith
      have : a' < c' := by
        have : H' ^ 2 / a' < c' := by
          rw [div_lt_iff₀ ha'0]; linarith
        linarith
      linarith
    have hca' : a ≤ c := by exact_mod_cast hca.le
    have hΦ : Φ σ γ h a c = σ * (a' * c' - H' ^ 2) := by
      rw [hcR, haR, hhH]; unfold Φ; linear_combination (-σ * H' ^ 2) * hu
    refine ⟨ha1, hca', ?_, ?_⟩
    · rw [hΦ]; exact mul_pos hσ (by linarith)
    · rw [hΦ, min_eq_left hca.le, haR, hhH]
      nlinarith
  · -- an open interval of length greater than `n` contains every residue class
    set L : ℝ := h * (γ / σ) + H' ^ 2 / a'
    set c0 : ℤ := ⌊L⌋ + 1
    have hc0 : L < c0 := by simp only [c0]; push_cast; exact Int.lt_floor_add_one L
    have hc0' : (c0 : ℝ) ≤ L + 1 := by simp only [c0]; push_cast; linarith [Int.floor_le L]
    have hnpos : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
    set r : ℤ := (-a - c0) % n
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hnpos.ne'
    have hrn : r < n := Int.emod_lt_of_pos _ hnpos
    refine ⟨c0 + r, ?_, ?_, ?_⟩
    · have : r = (-a - c0) - n * ((-a - c0) / n) := Int.emod_def _ _
      exact ⟨-((-a - c0) / n), by rw [this]; ring⟩
    · have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
      push_cast; linarith
    · have hr' : (r : ℝ) ≤ n - 1 := by
        have : r ≤ n - 1 := by omega
        exact_mod_cast this
      have hlen : (n : ℝ) - 1 < (H' ^ 2 + H') / a' - H' ^ 2 / a' := by
        rw [div_sub_div_same, show H' ^ 2 + H' - H' ^ 2 = H' by ring, lt_div_iff₀ ha'0]
        nlinarith
      push_cast
      linarith

/-- `H_n = (n-1) sin(2π/n) < 2π` for `n ≥ 2`. -/
theorem H_lt_two_pi (n : ℕ) (hn : 2 ≤ n) : (n - 1 : ℝ) * sin (2 * π / n) < 2 * π := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < 2 * π / n := by positivity
  have hs := Real.sin_lt hx
  have h1 : (n - 1 : ℝ) * sin (2 * π / n) < (n - 1) * (2 * π / n) :=
    mul_lt_mul_of_pos_left hs (by linarith)
  have h2 : (n - 1 : ℝ) * (2 * π / n) < 2 * π := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  linarith

/-- **Corollary 4.4.** For `n ≥ 4` and `h > H_n = (n-1) sin(2π/n)` there are integers
`a, c ≥ 1` with `n ∣ a + c` such that `G(a,c)` works (condition (1) at every glued edge,
for the positions of Theorem 4.2 with `σ = sin(2π/n)`, `γ = cos(2π/n)`). -/
theorem cor_large (n : ℕ) (hn : 4 ≤ n) (h : ℝ) (hh : (n - 1 : ℝ) * sin (2 * π / n) < h) :
    ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ n ∣ a + c ∧
      WorksG (sin (2 * π / n)) (cos (2 * π / n)) h a c := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : 0 < sin (2 * π / n) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  have hγ : 0 ≤ cos (2 * π / n) := by
    apply cos_nonneg_of_mem_Icc; constructor
    · have : 0 < 2 * π / n := by positivity
      linarith [pi_pos]
    · rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]
  have hu : sin (2 * π / n) ^ 2 + cos (2 * π / n) ^ 2 = 1 := sin_sq_add_cos_sq _
  obtain ⟨hall, c, hdvd, hlo, hhi⟩ := cor_window hσ hγ hu (by omega : 2 ≤ n) hh
  obtain ⟨ha1, hac, h1, h2⟩ := hall c hdvd hlo hhi
  set a : ℤ := ⌊h * (cos (2 * π / n) / sin (2 * π / n))⌋ + 1
  have hpos : 0 < h := by
    have : (0 : ℝ) < (n - 1) * sin (2 * π / n) := mul_pos (by linarith) hσ
    linarith
  refine ⟨a.toNat, c.toNat, by omega, by omega, ?_, ?_⟩
  · have : ((a.toNat + c.toNat : ℕ) : ℤ) = a + c := by push_cast; omega
    exact Int.natCast_dvd_natCast.mp (this ▸ hdvd)
  · have ea : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have ec : ((c.toNat : ℕ) : ℝ) = (c : ℝ) := by
      have : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [G_works hσ hu hpos (by omega) (by omega), ea, ec]
    exact ⟨h1, h2⟩

/-! ## Proposition 7.1: boxes (`n = 4`, `σ = 1`, `γ = 0`) -/

/-- `h_F(4) = x_8 / sin(π/4) = (√33 - 3)/6`, where `x_8` is the formula of Theorem 3.4
with `c = cos(π/4)`. -/
theorem hF4_eq :
    let c := cos (π / 4)
    (√((1 + c ^ 2) ^ 2 + 12 * c ^ 2) - (1 + c ^ 2)) / (6 * c) / sin (π / 4) = (√33 - 3) / 6 := by
  intro c
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < √2 := by positivity
  have hc : c = √2 / 2 := cos_pi_div_four
  have hcs : c ^ 2 = 1 / 2 := by rw [hc, div_pow, h2]; norm_num
  have hin : (1 + c ^ 2) ^ 2 + 12 * c ^ 2 = 33 / 4 := by rw [hcs]; norm_num
  have hsq : √(33 / 4 : ℝ) = √33 / 2 := by
    rw [Real.sqrt_div' 33 (by norm_num : (0:ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hin, hsq, hcs, sin_pi_div_four, hc]
  field_simp
  ring_nf
  rw [h2]; ring

/-- The six named sequences of Proposition 7.1 and their intervals, from the criteria of
Theorem 4.2 and Proposition 4.3 with `σ = 1`, `γ = 0` (`h > 0`). -/
theorem box_K12 {h : ℝ} (hh : 0 < h) : WorksK 1 0 h 1 2 ↔ √2 - 1 < h ∧ h < 1 := by
  rw [K_works one_pos (by norm_num) hh le_rfl (by norm_num)]
  unfold Φ; push_cast
  have hs : √2 - 1 < h ↔ 2 < (h + 1) ^ 2 := by
    rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by linarith)]
  rw [hs]; constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

theorem box_G22 {h : ℝ} (hh : 0 < h) : WorksG 1 0 h 2 2 ↔ 1 < h ∧ h < 2 := by
  rw [G_works one_pos (by norm_num) hh (by norm_num) (by norm_num)]
  unfold Φ; push_cast; rw [min_self]
  constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

theorem box_G17 {h : ℝ} (hh : 0 < h) : WorksG 1 0 h 1 7 ↔ 2 < h ∧ h < √7 := by
  rw [G_works one_pos (by norm_num) hh (by norm_num) (by norm_num)]
  unfold Φ; push_cast; rw [min_eq_left (by norm_num)]
  rw [Real.lt_sqrt hh.le]
  constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

theorem box_K34 {h : ℝ} (hh : 0 < h) : WorksK 1 0 h 3 4 ↔ √10 - 1 < h ∧ h < 3 := by
  rw [K_works one_pos (by norm_num) hh (by norm_num) (by norm_num)]
  unfold Φ; push_cast
  have hs : √10 - 1 < h ↔ 10 < (h + 1) ^ 2 := by
    rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by linarith)]
  rw [hs]; constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

theorem box_G26 {h : ℝ} (hh : 0 < h) :
    WorksG 1 0 h 2 6 ↔ (√41 - 1) / 2 < h ∧ h < 2 * √3 := by
  rw [G_works one_pos (by norm_num) hh (by norm_num) (by norm_num)]
  unfold Φ; push_cast; rw [min_eq_left (by norm_num)]
  have hs : (√41 - 1) / 2 < h ↔ 41 < (2 * h + 1) ^ 2 := by
    rw [div_lt_iff₀ (by norm_num), sub_lt_iff_lt_add, Real.sqrt_lt' (by linarith)]
    constructor <;> intro <;> nlinarith
  have ht : h < 2 * √3 ↔ (h / 2) ^ 2 < 3 := by
    rw [← Real.lt_sqrt (by positivity)]
    constructor <;> intro <;> linarith
  rw [hs, ht]; constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

theorem box_G1c {h : ℝ} (hh : 0 < h) (c : ℕ) (hc : 1 ≤ c) :
    WorksG 1 0 h 1 c ↔ h ^ 2 < c ∧ (c : ℝ) < h ^ 2 + h + 1 := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rw [G_works one_pos (by norm_num) hh le_rfl hc]
  unfold Φ; push_cast; rw [min_eq_left hc']
  constructor
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith
  · rintro ⟨p0, p1⟩; constructor <;> nlinarith

/-- For `h > 3` there is `c ≡ 3 (mod 4)` with `h² < c < h² + h + 1`. -/
theorem exists_c {h : ℝ} (hh : 3 < h) :
    ∃ c : ℕ, c % 4 = 3 ∧ h ^ 2 < c ∧ (c : ℝ) < h ^ 2 + h + 1 := by
  set m := ⌊h ^ 2⌋₊ + 1
  have hm : h ^ 2 < m := by simp only [m]; push_cast; exact Nat.lt_floor_add_one _
  have hm' : (m : ℝ) ≤ h ^ 2 + 1 := by
    simp only [m]; push_cast; linarith [Nat.floor_le (sq_nonneg h)]
  refine ⟨m + (7 - m % 4) % 4, by omega, ?_, ?_⟩
  · push_cast; have : (0 : ℝ) ≤ ((7 - m % 4) % 4 : ℕ) := by positivity
    linarith
  · have hr : (7 - m % 4) % 4 ≤ 3 := by omega
    have hr' : (((7 - m % 4) % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hr
    push_cast; linarith

/-- **Proposition 7.1, covering arithmetic.** Every `h ∈ (0,1) ∪ (1,2) ∪ (2,∞)` lies in
`(0, h_F(4))` (the range of `F_2`, Theorem 3.4) or some named sequence works:
`K(1,2)`, `G(2,2)`, `G(1,7)`, `K(3,4)`, `G(2,6)`, or `G(1,c)` with `c ≡ 3 (mod 4)`. -/
theorem box_cover {h : ℝ} (hh : 0 < h) (h1 : h ≠ 1) (h2 : h ≠ 2) :
    h < (√33 - 3) / 6 ∨ WorksK 1 0 h 1 2 ∨ WorksG 1 0 h 2 2 ∨ WorksG 1 0 h 1 7 ∨
      WorksK 1 0 h 3 4 ∨ WorksG 1 0 h 2 6 ∨ ∃ c : ℕ, c % 4 = 3 ∧ WorksG 1 0 h 1 c := by
  rw [box_K12 hh, box_G22 hh, box_G17 hh, box_K34 hh, box_G26 hh]
  have s2 : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s33 : 5.74 < √33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s7 : 2.64 < √7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s10 : √10 < 3.17 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s41 : √41 < 6.41 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s3 : 1.73 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rcases lt_trichotomy h 1 with ha | ha | ha
  · by_cases hb : h < (√33 - 3) / 6
    · exact Or.inl hb
    · push Not at hb; exact Or.inr (Or.inl ⟨by linarith, ha⟩)
  · exact absurd ha h1
  rcases lt_trichotomy h 2 with hb | hb | hb
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
  · exact absurd hb h2
  by_cases hc : h < √7
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc⟩)))
  push Not at hc
  by_cases hd : h < 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hd⟩))))
  push Not at hd
  rcases eq_or_lt_of_le hd with he | he
  · subst he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))))
  obtain ⟨c, hc4, hlo, hhi⟩ := exists_c he
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc4, ?_⟩)))))
  rw [box_G1c hh c (by omega)]
  exact ⟨hlo, hhi⟩

end

end GG91.Large

#print axioms GG91.Large.quad_neg_iff
#print axioms GG91.Large.quad_pos_iff
#print axioms GG91.Large.G_values
#print axioms GG91.Large.G_works
#print axioms GG91.Large.Phi_eq
#print axioms GG91.Large.G_interval
#print axioms GG91.Large.K_values
#print axioms GG91.Large.K_works
#print axioms GG91.Large.K_interval
#print axioms GG91.Large.cor_window
#print axioms GG91.Large.H_lt_two_pi
#print axioms GG91.Large.cor_large
#print axioms GG91.Large.hF4_eq
#print axioms GG91.Large.box_K12
#print axioms GG91.Large.box_G22
#print axioms GG91.Large.box_G17
#print axioms GG91.Large.box_K34
#print axioms GG91.Large.box_G26
#print axioms GG91.Large.box_G1c
#print axioms GG91.Large.exists_c
#print axioms GG91.Large.box_cover
