/-
Section 6 (the triangular prism, Proposition 6.1) of
"Closed saddle connections on right prisms over regular polygons".

Scope.  The vertex positions of the developments of `W_k = (S_0,S_1,S_2)^k, T, S_0` and
`V_k = (S_0,S_1,S_2)^k, S_0, S_1, T, S_2` on `P(3,h)` are taken as DEFINITIONS, as
written in the proof of Proposition 6.1 (`A = b_0 = (0,0)`, band `[0,3k] × [0,h]`
resp. `[0,3k+2] × [0,h]`, the vertex of `T` off the band, and `D = E`).  That they are
the developments, and Lemma 2.1 (the criterion), are not formalized.  A point is a pair
`(x, y) : ℝ × ℝ` and `Δ(p, q) = p.1 q.2 - p.2 q.1`; "works" means condition (1) of
Lemma 2.1 at every glued edge, with sign values computed from the defined positions.
-/
import Mathlib

open Real

namespace GG91.Tri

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

/-! ## `W_k`, `k ≥ 1` -/

/-- `D = E = (3k + (√3/2) h, (3/2) h)` for `W_k`. -/
def DW (k h : ℝ) : ℝ × ℝ := (3 * k + √3 / 2 * h, 3 / 2 * h)

/-- Condition (1) at the glued edges of `W_k`: `b_jt_j = (j,0)(j,h)` (`1 ≤ j ≤ 3k-1`),
`t_2t_0 = (3k-1,h)(3k,h)` and `t_0t_1 = (3k,h)(3k - 1/2, h + √3/2)`. -/
def WorksW (k : ℕ) (h : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j < 3 * k →
      Δ (DW k h) ((j : ℝ), 0) * Δ (DW k h) ((j : ℝ), h) < 0) ∧
    Δ (DW k h) (3 * k - 1, h) * Δ (DW k h) (3 * k, h) < 0 ∧
    Δ (DW k h) (3 * k, h) * Δ (DW k h) (3 * k - 1 / 2, h + √3 / 2) < 0

/-- **Proposition 6.1, `W_k`.** For `k ≥ 1` and `h > 0`, `W_k` works iff
`√3(k-1) < h < √3 k`. -/
theorem W_works {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 < h) :
    WorksW k h ↔ √3 * (k - 1) < h ∧ h < √3 * k := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < √3 := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have vb : ∀ j : ℝ, Δ (DW k h) (j, 0) = -(3 / 2 * h) * j := by
    intro j; simp only [Δ, DW]; ring
  have vt : ∀ j : ℝ, Δ (DW k h) (j, h) = h * (3 * k - 3 / 2 * j + √3 * h / 2) := by
    intro j; simp only [Δ, DW]; ring
  have v1 : Δ (DW k h) (3 * k - 1 / 2, h + √3 / 2)
      = h / 2 * (√3 * h - 3 * k + 3) + 3 / 2 * √3 * k := by
    simp only [Δ, DW]; linear_combination (h / 4) * s3
  -- `h > √3(k-1)` iff `√3 h > 3(k-1)`, `h < √3 k` iff `√3 h < 3k`
  have e1 : √3 * (k - 1) < h ↔ 3 * (k - 1) < √3 * h := by
    constructor <;> intro hc <;> nlinarith
  have e2 : h < √3 * k ↔ √3 * h < 3 * k := by
    constructor <;> intro hc <;> nlinarith
  rw [e1, e2]
  unfold WorksW
  simp only [vb, vt, v1]
  constructor
  · rintro ⟨hj, h2, -⟩
    have hlast := hj (3 * k - 1) (by omega) (by omega)
    have ec : (((3 * k - 1 : ℕ) : ℝ)) = 3 * k - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [ec] at hlast
    have top : 0 < h * (3 * k - 3 / 2 * (3 * k - 1) + √3 * h / 2) := by
      by_contra hc; push Not at hc
      have : 0 ≤ -(3 / 2 * h) * (3 * k - 1) * (h * (3 * k - 3 / 2 * (3 * k - 1) + √3 * h / 2)) :=
        mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hc
      linarith
    have q1 : 3 * (k - 1) < √3 * h := by
      nlinarith
    refine ⟨q1, ?_⟩
    by_contra hc; push Not at hc
    have : 0 ≤ h * (3 * k - 3 / 2 * (3 * k - 1) + √3 * h / 2) * (h * (3 * k - 3 / 2 * (3 * k) + √3 * h / 2)) :=
      mul_nonneg top.le (mul_nonneg hh.le (by linarith))
    linarith
  · rintro ⟨q1, q2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj1 hj2
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hj' : (j : ℝ) + 1 ≤ 3 * k := by exact_mod_cast hj2
      apply mul_neg_of_neg_of_pos (by nlinarith)
      apply mul_pos hh; nlinarith
    · apply mul_neg_of_pos_of_neg (mul_pos hh (by nlinarith)) (mul_neg_of_pos_of_neg hh (by nlinarith))
    · apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (by nlinarith))
      have : 0 < h / 2 * (√3 * h - 3 * k + 3) := mul_pos (by positivity) (by linarith)
      have : 0 < 3 / 2 * √3 * k := by positivity
      linarith

/-! ## `V_k`, `k ≥ 0` -/

/-- `α_k = (√3 k + √(3k² + 12k + 4))/2` (the paper's `α_k`; Lean name `a`). -/
def a (k : ℝ) : ℝ := (√3 * k + √(3 * k ^ 2 + 12 * k + 4)) / 2
/-- `β_k = (√3 (k+1) + √(3(k+1)² + 12k + 8))/2` (the paper's `β_k`; Lean name `b`). -/
def b (k : ℝ) : ℝ := (√3 * (k + 1) + √(3 * (k + 1) ^ 2 + 12 * k + 8)) / 2

/-- `D = E = (3k + 3/2 + (√3/2) h, (3/2) h + √3/2)` for `V_k`. -/
def DV (k h : ℝ) : ℝ × ℝ := (3 * k + 3 / 2 + √3 / 2 * h, 3 / 2 * h + √3 / 2)

/-- Condition (1) at the glued edges of `V_k`: `b_jt_j = (j,0)(j,h)` (`1 ≤ j ≤ 3k+1`),
`t_1t_2 = (3k+1,h)(3k+2,h)` and `t_2t_0 = (3k+2,h)(3k + 3/2, h + √3/2)`. -/
def WorksV (k : ℕ) (h : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ 3 * k + 1 →
      Δ (DV k h) ((j : ℝ), 0) * Δ (DV k h) ((j : ℝ), h) < 0) ∧
    Δ (DV k h) (3 * k + 1, h) * Δ (DV k h) (3 * k + 2, h) < 0 ∧
    Δ (DV k h) (3 * k + 2, h) * Δ (DV k h) (3 * k + 3 / 2, h + √3 / 2) < 0

/-- **Proposition 6.1, `V_k`.** For `k ≥ 0` and `h > 0`, `V_k` works iff `α_k < h < β_k`. -/
theorem V_works (k : ℕ) {h : ℝ} (hh : 0 < h) : WorksV k h ↔ a k < h ∧ h < b k := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < √3 := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have vb : ∀ j : ℝ, Δ (DV k h) (j, 0) = -(3 / 2 * h + √3 / 2) * j := by
    intro j; simp only [Δ, DV]; ring
  have vt : ∀ j : ℝ, Δ (DV k h) (j, h)
      = √3 / 2 * (h ^ 2 - √3 * k * h - (3 * k + 1)) + (3 / 2 * h + √3 / 2) * (3 * k + 1 - j) := by
    intro j; simp only [Δ, DV]; linear_combination (k * h / 2) * s3
  have vt2 : Δ (DV k h) (3 * k + 2, h) = √3 / 2 * (h ^ 2 - √3 * (k + 1) * h - (3 * k + 2)) := by
    simp only [Δ, DV]; linear_combination ((k + 1) * h / 2) * s3
  have v0 : Δ (DV k h) (3 * k + 3 / 2, h + √3 / 2) = h / 2 * (√3 * h - 3 * k) := by
    simp only [Δ, DV]; linear_combination (h / 4) * s3
  have ha : a k < h ↔ 0 < 1 * h ^ 2 + (-(√3 * k)) * h + (-(3 * k + 1)) := by
    rw [quad_pos_iff one_pos (by linarith) hh]
    have : (-(√3 * k)) ^ 2 - 4 * 1 * (-(3 * k + 1)) = 3 * (k:ℝ) ^ 2 + 12 * k + 4 := by
      linear_combination (k:ℝ) ^ 2 * s3
    rw [this]; unfold a; constructor <;> intro hc <;> linarith
  have hb : h < b k ↔ 1 * h ^ 2 + (-(√3 * (k + 1))) * h + (-(3 * k + 2)) < 0 := by
    rw [quad_neg_iff one_pos (by linarith) hh]
    have : (-(√3 * (k + 1))) ^ 2 - 4 * 1 * (-(3 * k + 2)) = 3 * ((k:ℝ) + 1) ^ 2 + 12 * k + 8 := by
      linear_combination ((k:ℝ) + 1) ^ 2 * s3
    rw [this]; unfold b; constructor <;> intro hc <;> linarith
  rw [ha, hb]
  have hDy : 0 < 3 / 2 * h + √3 / 2 := by positivity
  unfold WorksV
  have e3 : Δ (DV k h) (3 * k + 1, h) = √3 / 2 * (h ^ 2 - √3 * k * h - (3 * k + 1)) := by
    rw [vt]; ring
  rw [e3, vt2, v0]
  simp only [vb, vt]
  constructor
  · rintro ⟨hj, h2, -⟩
    have hlast := hj (3 * k + 1) (by omega) le_rfl
    push_cast at hlast
    have top : 0 < √3 / 2 * (h ^ 2 - √3 * k * h - (3 * k + 1)) := by
      by_contra hc; push Not at hc
      have hb0 : -(3 / 2 * h + √3 / 2) * (3 * k + 1) < 0 := by nlinarith
      have : 0 ≤ -(3 / 2 * h + √3 / 2) * (3 * k + 1) *
          (√3 / 2 * (h ^ 2 - √3 * k * h - (3 * k + 1)) + (3 / 2 * h + √3 / 2) * (3 * k + 1 - (3 * k + 1))) := by
        apply mul_nonneg_of_nonpos_of_nonpos hb0.le; nlinarith
      linarith
    have p1 : 0 < h ^ 2 - √3 * k * h - (3 * k + 1) := by
      by_contra hc; push Not at hc; nlinarith
    have p2 : h ^ 2 - √3 * (k + 1) * h - (3 * k + 2) < 0 := by
      by_contra hc; push Not at hc
      have : 0 ≤ √3 / 2 * (h ^ 2 - √3 * k * h - (3 * k + 1)) *
          (√3 / 2 * (h ^ 2 - √3 * (k + 1) * h - (3 * k + 2))) :=
        mul_nonneg top.le (mul_nonneg (by positivity) hc)
      linarith
    constructor <;> linarith
  · rintro ⟨p1, p2⟩
    have p1' : 0 < h ^ 2 - √3 * k * h - (3 * k + 1) := by linarith
    have p2' : h ^ 2 - √3 * (k + 1) * h - (3 * k + 2) < 0 := by linarith
    have top : 0 < √3 / 2 * (h ^ 2 - √3 * k * h - (3 * k + 1)) := by positivity
    have t2 : √3 / 2 * (h ^ 2 - √3 * (k + 1) * h - (3 * k + 2)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) p2'
    have hsk : √3 * k < h := by
      by_contra hc; push Not at hc
      have : h ^ 2 ≤ √3 * k * h := by nlinarith
      nlinarith
    have t0 : 0 < h / 2 * (√3 * h - 3 * k) := by
      apply mul_pos (by positivity); nlinarith
    refine ⟨?_, mul_neg_of_pos_of_neg top t2, mul_neg_of_neg_of_pos t2 t0⟩
    intro j hj1 hj2
    have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj' : (j : ℝ) ≤ 3 * k + 1 := by exact_mod_cast hj2
    apply mul_neg_of_neg_of_pos (by nlinarith)
    have : 0 ≤ (3 / 2 * h + √3 / 2) * (3 * k + 1 - j) := mul_nonneg hDy.le (by linarith)
    linarith

/-! ## Covering -/

/-- Proposition 6.1: `α_{k-1} < √3 k < β_{k-1}` for `k ≥ 1`, written with `j = k - 1 ≥ 0`. -/
theorem a_lt_b (j : ℕ) : a j < √3 * (j + 1) ∧ √3 * (j + 1) < b j := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < √3 := by positivity
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · unfold a
    have : √(3 * (j : ℝ) ^ 2 + 12 * j + 4) < √3 * (j + 2) := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    linarith
  · unfold b
    have : √3 * (j + 1) < √(3 * ((j : ℝ) + 1) ^ 2 + 12 * j + 8) := by
      rw [Real.lt_sqrt (by positivity)]; nlinarith
    linarith

/-- **Proposition 6.1, covering.** Every `h > 0` lies in `(√3(k-1), √3k)` for some
`k ≥ 1` or in `(α_k, β_k)` for some `k ≥ 0`. -/
theorem tri_cover {h : ℝ} (hh : 0 < h) :
    (∃ k : ℕ, 1 ≤ k ∧ √3 * (k - 1) < h ∧ h < √3 * k) ∨ ∃ k : ℕ, a k < h ∧ h < b k := by
  have s3p : 0 < √3 := by positivity
  set k := ⌈h / √3⌉₊
  have hx : 0 < h / √3 := by positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  have hlo : (k : ℝ) < h / √3 + 1 := Nat.ceil_lt_add_one hx.le
  have hhi : h / √3 ≤ k := Nat.le_ceil _
  have l1 : √3 * (k - 1) < h := by
    have := (lt_div_iff₀' s3p).mp (show (k : ℝ) - 1 < h / √3 by linarith); linarith
  have l2 : h ≤ √3 * k := by rw [div_le_iff₀' s3p] at hhi; linarith
  rcases eq_or_lt_of_le l2 with he | hl
  · right
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨j, ?_⟩
    have := a_lt_b j
    rw [he, hj]; push_cast; exact this
  · exact Or.inl ⟨k, hk1, l1, hl⟩

/-- **Proposition 6.1.** For every `h > 0` some `W_k` (`k ≥ 1`) or `V_k` (`k ≥ 0`) works
(condition (1) at every glued edge, for the defined positions). -/
theorem tri_exists {h : ℝ} (hh : 0 < h) :
    (∃ k : ℕ, 1 ≤ k ∧ WorksW k h) ∨ ∃ k : ℕ, WorksV k h := by
  rcases tri_cover hh with ⟨k, hk, h1, h2⟩ | ⟨k, h1, h2⟩
  · exact Or.inl ⟨k, hk, (W_works hk hh).mpr ⟨h1, h2⟩⟩
  · exact Or.inr ⟨k, (V_works k hh).mpr ⟨h1, h2⟩⟩

end

end GG91.Tri

#print axioms GG91.Tri.quad_neg_iff
#print axioms GG91.Tri.quad_pos_iff
#print axioms GG91.Tri.W_works
#print axioms GG91.Tri.V_works
#print axioms GG91.Tri.a_lt_b
#print axioms GG91.Tri.tri_cover
#print axioms GG91.Tri.tri_exists
