/-
  The quantum door: creation of a closed universe "from nothing" in minisuperspace.

  Model (Vilenkin's normalisation, ħ = c = 1): closed FRW universe of radius `a` with vacuum
  energy `V` (`H² = 8πG V/3`). Wheeler–DeWitt equation  ψ'' = U(a) ψ  with
      U(a) = (3π/2G)² a² (1 − H² a²).
  `U > 0` for `0 < a < 1/H` (classically forbidden), `U < 0` beyond (classically allowed: the
  closed de Sitter bounce `a = cosh(Ht)/H`, whose minimum radius is the turning point `1/H`).

  Checked here:
    * the barrier action `S(a) = (π/2GH²)(1 − (1 − H²a²)^{3/2})` has `S' = √U`;
    * the WKB identity `(e^{±S})'' = (S'² ± S'') e^{±S}`;
    * the total exponent `2 S(1/H) = π/(G H²) = 3/(8 G² V)`, which equals the de Sitter entropy;
    * tunnelling weight `e^{−2S}` increases with `V`, no-boundary weight `e^{+2S}` decreases;
    * for `V = ½ m² φ²`: `2S = 3π/(2 G m² N)` in terms of the number of e-folds `N = 2πG φ²`,
      and the relative weights of two inflation lengths.
  Nothing here says which wave function, if either, describes the universe.
-/
import Mathlib

open Real

namespace Quantum

/-! ### The barrier -/

/-- `U > 0` under the barrier, `U = 0` at the turning point, `U < 0` beyond. -/
theorem barrier_sign (G H a : ℝ) (hG : 0 < G) (hH : 0 < H) (ha : 0 < a) :
    (0 < (3 * π / (2 * G)) ^ 2 * a ^ 2 * (1 - H ^ 2 * a ^ 2) ↔ a < 1 / H) ∧
    ((3 * π / (2 * G)) ^ 2 * a ^ 2 * (1 - H ^ 2 * a ^ 2) = 0 ↔ a = 1 / H) := by
  have hπ := pi_pos
  have hc : 0 < (3 * π / (2 * G)) ^ 2 * a ^ 2 := by positivity
  have hHa : 0 < H * a := mul_pos hH ha
  have key : (1 - H ^ 2 * a ^ 2) = (1 - H * a) * (1 + H * a) := by ring
  constructor
  · rw [mul_pos_iff_of_pos_left hc, key, lt_div_iff₀ hH]
    constructor
    · intro h
      have : 0 < 1 - H * a := (mul_pos_iff_of_pos_right (by linarith)).mp h
      nlinarith
    · intro h
      have : 0 < 1 - H * a := by nlinarith
      exact mul_pos this (by linarith)
  · constructor
    · intro h
      have h2 : (1 - H * a) * (1 + H * a) = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hc.ne'
        · rw [key] at h'; exact h'
      have h3 : 1 - H * a = 0 := by
        rcases mul_eq_zero.mp h2 with h' | h'
        · exact h'
        · linarith
      rw [eq_div_iff hH.ne']; linarith
    · intro h
      have h3 : H * a = 1 := by rw [h]; field_simp
      rw [key, h3]; ring

/-- The turning point is the minimum radius of the classical closed bounce `a(t) = cosh(Ht)/H`. -/
theorem turning_point_is_bounce_radius (H : ℝ) (hH : 0 < H) :
    cosh (H * 0) / H = 1 / H ∧ ∀ t, 1 / H ≤ cosh (H * t) / H := by
  refine ⟨by simp, fun t => ?_⟩
  exact div_le_div_of_nonneg_right (one_le_cosh _) hH.le

/-- Barrier action: `S(a) = K (1 − (1 − H²a²)^{3/2})`, `K = π/(2GH²)`, has derivative
`(3π/2G) a (1 − H²a²)^{1/2}`. -/
theorem action_deriv (G H a : ℝ) (hG : 0 < G) (hH : 0 < H) (ha : 0 < a) (hin : a < 1 / H) :
    HasDerivAt (fun x : ℝ => π / (2 * G * H ^ 2) * (1 - (1 - H ^ 2 * x ^ 2) ^ ((3:ℝ) / 2)))
      (3 * π / (2 * G) * a * (1 - H ^ 2 * a ^ 2) ^ ((1:ℝ) / 2)) a := by
  have hX : 0 < 1 - H ^ 2 * a ^ 2 := by
    have h1 : H * a < 1 := by
      have := mul_lt_mul_of_pos_left hin hH
      rwa [mul_one_div_cancel hH.ne'] at this
    nlinarith [mul_pos hH ha]
  have hinner : HasDerivAt (fun x : ℝ => 1 - H ^ 2 * x ^ 2) (-(H ^ 2 * (2 * a))) a := by
    have := ((hasDerivAt_pow 2 a).const_mul (H ^ 2)).const_sub 1
    simpa using this
  have hpow := hinner.rpow_const (p := (3:ℝ) / 2) (Or.inl hX.ne')
  have h := (hpow.const_sub 1).const_mul (π / (2 * G * H ^ 2))
  refine h.congr_deriv ?_
  rw [show ((3:ℝ) / 2 - 1) = 1 / 2 by norm_num]
  field_simp

/-- The derivative is `√U`. -/
theorem action_deriv_eq_sqrtU (G H a : ℝ) (hG : 0 < G) (ha : 0 < a) :
    3 * π / (2 * G) * a * (1 - H ^ 2 * a ^ 2) ^ ((1:ℝ) / 2)
      = sqrt ((3 * π / (2 * G)) ^ 2 * a ^ 2 * (1 - H ^ 2 * a ^ 2)) := by
  have hπ := pi_pos
  have hc : 0 ≤ 3 * π / (2 * G) * a := by positivity
  rw [← sqrt_eq_rpow, show (3 * π / (2 * G)) ^ 2 * a ^ 2 = (3 * π / (2 * G) * a) ^ 2 by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hc]

/-- WKB identity: if `S' = W` and `W' = W'`, then `(e^{σS})'' = (W² + σ W') e^{σS}` for `σ = ±1`.
So `e^{±S}` solves `ψ'' = Uψ` up to the relative correction `S''/U`. -/
theorem wkb_identity (S W : ℝ → ℝ) (W' σ a : ℝ) (hσ : σ ^ 2 = 1)
    (hS : ∀ x, HasDerivAt S (W x) x) (hW : HasDerivAt W W' a) :
    HasDerivAt (fun x => σ * W x * exp (σ * S x)) ((W a ^ 2 + σ * W') * exp (σ * S a)) a := by
  have h1 : HasDerivAt (fun x => exp (σ * S x)) (exp (σ * S a) * (σ * W a)) a :=
    ((hS a).const_mul σ).exp
  have h2 := (hW.const_mul σ).mul h1
  refine h2.congr_deriv ?_
  have : σ * W a * (exp (σ * S a) * (σ * W a)) = σ ^ 2 * W a ^ 2 * exp (σ * S a) := by ring
  rw [this, hσ]; ring

/-! ### The exponent -/

/-- Action across the whole barrier: `S(1/H) = π/(2GH²)`. -/
theorem action_total (G H : ℝ) (hH : 0 < H) :
    π / (2 * G * H ^ 2) * (1 - (1 - H ^ 2 * (1 / H) ^ 2) ^ ((3:ℝ) / 2)) = π / (2 * G * H ^ 2) := by
  have : H ^ 2 * (1 / H) ^ 2 = 1 := by field_simp
  rw [this, sub_self, zero_rpow (by norm_num)]; ring

/-- `2S = π/(GH²)`, the de Sitter horizon entropy, and `= 3/(8G²V)` with `H² = 8πGV/3`. -/
theorem exponent_is_entropy (G H V : ℝ) (hG : 0 < G) (hV : 0 < V) (hH : H ^ 2 = 8 * π * G * V / 3) :
    2 * (π / (2 * G * H ^ 2)) = π / (G * H ^ 2) ∧ π / (G * H ^ 2) = 3 / (8 * G ^ 2 * V) := by
  have hπ := pi_pos
  constructor
  · field_simp
  · rw [hH]; field_simp

/-- The two proposals pull in opposite directions: for `V₁ < V₂` the exponent `3/(8G²V)` is larger
at `V₁`, so the no-boundary weight `e^{+2S}` prefers the SMALLER vacuum energy and the tunnelling
weight `e^{−2S}` the LARGER. -/
theorem opposite_preferences (G V₁ V₂ : ℝ) (hG : 0 < G) (h1 : 0 < V₁) (h12 : V₁ < V₂) :
    exp (3 / (8 * G ^ 2 * V₂)) < exp (3 / (8 * G ^ 2 * V₁)) ∧
    exp (-(3 / (8 * G ^ 2 * V₁))) < exp (-(3 / (8 * G ^ 2 * V₂))) := by
  have h : 3 / (8 * G ^ 2 * V₂) < 3 / (8 * G ^ 2 * V₁) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    exact mul_lt_mul_of_pos_left h12 (by positivity)
  exact ⟨exp_lt_exp.mpr h, exp_lt_exp.mpr (by linarith)⟩

/-! ### In terms of the length of inflation, for `V = ½ m² φ²`
Slow roll: `N = φ²/(4 M²)` with `M² = 1/(8πG)`, i.e. `N = 2πG φ²`. -/
theorem exponent_quadratic (G m φ N : ℝ) (hG : 0 < G) (hm : 0 < m) (hφ : 0 < φ)
    (hN : N = 2 * π * G * φ ^ 2) :
    3 / (8 * G ^ 2 * (1 / 2 * m ^ 2 * φ ^ 2)) = 3 * π / (2 * G * m ^ 2 * N) := by
  have hπ := pi_pos
  rw [hN]; field_simp; ring

/-- Relative no-boundary weight of a longer inflation `N₂ > N₁`: suppressed by
`exp(−(3π/2Gm²)(1/N₁ − 1/N₂))`. The tunnelling weight is enhanced by the inverse factor. -/
theorem relative_weight (c N₁ N₂ : ℝ) :
    exp (c / N₂) / exp (c / N₁) = exp (-(c * (1 / N₁ - 1 / N₂))) := by
  rw [← exp_sub]; congr 1; ring

end Quantum

#print axioms Quantum.barrier_sign
#print axioms Quantum.turning_point_is_bounce_radius
#print axioms Quantum.action_deriv
#print axioms Quantum.action_deriv_eq_sqrtU
#print axioms Quantum.wkb_identity
#print axioms Quantum.action_total
#print axioms Quantum.exponent_is_entropy
#print axioms Quantum.opposite_preferences
#print axioms Quantum.exponent_quadratic
#print axioms Quantum.relative_weight
