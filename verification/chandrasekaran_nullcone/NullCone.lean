/-
  Partial kernel check of the elementary mathematics in
    V. Chandrasekaran, "An algebraic quantization of gravity from the null cone",
    arXiv:2611.34924v1 (25 Nov 2026).

  Scope: only self-contained algebra / calculus steps (clock formulas, Raychaudhuri rewriting,
  the clock-area inequality, the entropy bookkeeping of Section 5.3, the pair-amplitude
  coefficients of Section 4.4). It does NOT check the construction itself (phase space,
  quantization, finiteness and entropy arguments). See README.md.
-/
import Mathlib

open Real

namespace NullCone

/-! ### Eq. (2.4): JT clock. `λ = L ∫₀^σ sec` and `u = L tan σ = L sinh(λ/L)`.
Equivalent: `arsinh (tan σ)` is an antiderivative of `sec σ` (and vanishes at 0). -/
theorem eq2_4_clock (σ : ℝ) (h : 0 < cos σ) :
    HasDerivAt (fun s => arsinh (tan s)) (1 / cos σ) σ := by
  have h1 := (hasDerivAt_arsinh (tan σ)).comp σ (hasDerivAt_tan h.ne')
  refine h1.congr_deriv ?_
  rw [inv_sqrt_one_add_tan_sq h]; field_simp

theorem eq2_4_clock_zero : arsinh (tan 0) = 0 := by simp

/-- Eq. (2.4c): with `u = L sinh(λ/L)`, `∂_u λ = 1/cosh(λ/L)`, so the normalised clock is
`L (sinh(w/2L) − sinh(λc/L)) / cosh(λc/L)`. Checked: `d/dλ [L sinh(λ/L)] = cosh(λ/L)`. -/
theorem eq2_4c_slope (L lam : ℝ) (hL : L ≠ 0) :
    HasDerivAt (fun x => L * sinh (x / L)) (cosh (lam / L)) lam := by
  have := ((hasDerivAt_id lam).div_const L).sinh.const_mul L
  refine this.congr_deriv ?_
  simp; field_simp

/-! ### Eq. (3.25): Raychaudhuri in the variables `ϱ`, `q̄`.
`Θ = 2ϱ'/ϱ` (3.25c) gives `Θ' = 2ϱ''/ϱ − 2ϱ'²/ϱ²`; (3.25d) gives `σ_ab σ^ab = Q/4` with
`Q = (∂_u q̄)_AB (∂_u q̄)^AB`. Then `Θ' + Θ²/2 + σσ = 0` (3.25e) is `ϱ'' + ϱ Q/8 = 0` (3.25f). -/
theorem eq3_25f (ρ ρ' ρ'' Q : ℝ) (hρ : ρ ≠ 0) :
    (2 * ρ'' / ρ - 2 * ρ' ^ 2 / ρ ^ 2) + 1 / 2 * (2 * ρ' / ρ) ^ 2 + Q / 4 = 0
      ↔ ρ'' + ρ / 8 * Q = 0 := by
  constructor
  · intro h
    field_simp at h
    have h2 : ρ * (ρ'' + ρ / 8 * Q) = 0 := by ring_nf at h ⊢; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hρ
    · exact h3
  · intro h
    have : ρ'' = -(ρ / 8 * Q) := by linarith
    rw [this]; field_simp; ring

/-- Eq. (3.26a): with `v = ϱ/ϱ_S`, `∂_u = (ϱ'/ϱ_S) ∂_v`. Writing `D = ∂_v ϱ'` and
`Q_v = (∂_v q̄)²`, (3.25f) reads `(ϱ'/ϱ_S) D + (ϱ/8)(ϱ'/ϱ_S)² Q_v = 0`, i.e.
`∂_v log ϱ' = D/ϱ' = −(v/8) Q_v`. -/
theorem eq3_26a (ρ ρ' ρS D Qv : ℝ) (hS : ρS ≠ 0) (hρ' : ρ' ≠ 0)
    (h : ρ' / ρS * D + ρ / 8 * (ρ' / ρS) ^ 2 * Qv = 0) :
    D / ρ' = -(ρ / ρS / 8) * Qv := by
  field_simp at h ⊢
  have h2 : ρ' * (D * ρS * 8 + ρ * ρ' * Qv) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hρ'
  · linarith

/-! ### Eq. (5.21c): the clock bounds the area, `ū ≥ (1−ε) √(A/4π)`.
Discrete form with `n` generators of equal solid angle: the shear-free clock average is
`Σϱ²/Σϱ` and `A/4π` is the mean of `ϱ²`. Cauchy–Schwarz gives `(Σϱ²/Σϱ)² ≥ (Σϱ²)/n`. -/
theorem eq5_21c_discrete {n : ℕ} (ρ : Fin n → ℝ) (hpos : 0 < ∑ i, ρ i) (hn : 0 < n) :
    (∑ i, ρ i ^ 2) / n ≤ ((∑ i, ρ i ^ 2) / (∑ i, ρ i)) ^ 2 := by
  have cs : (∑ i, ρ i) ^ 2 ≤ (n : ℝ) * ∑ i, ρ i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ρ)
  have hs : 0 ≤ ∑ i, ρ i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pow, div_le_div_iff₀ hn' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left cs hs]

/-! ### Section 5.3 bookkeeping -/

/-- Eq. (5.55a): from `∫₀^ℓ Z = Z (ℓ − ū)` (5.54), the logarithmic slope of `(1/ℓ)∫Z` is
`ℓ (Z/∫Z − 1/ℓ) = ū/(ℓ − ū)`. -/
theorem eq5_55a (Z ℓ ubar : ℝ) (hZ : Z ≠ 0) (hℓ : ℓ ≠ 0) (h : ℓ - ubar ≠ 0) :
    ℓ * (Z / (Z * (ℓ - ubar)) - 1 / ℓ) = ubar / (ℓ - ubar) := by
  field_simp; ring

/-- Eq. (5.59): with `s = π r²/ℓP²`, `log(ℓ/ℓ₀) = ½ log s + log((ℓ/r)·ℓP/(√π ℓ₀))`. -/
theorem eq5_59 (ℓ ℓ₀ r lP : ℝ) (hℓ : 0 < ℓ) (hℓ₀ : 0 < ℓ₀) (hr : 0 < r) (hP : 0 < lP) :
    log (ℓ / ℓ₀) = 1 / 2 * log (π * r ^ 2 / lP ^ 2) + log (ℓ / r * (lP / (sqrt π * ℓ₀))) := by
  have hπ := pi_pos
  have hsq : sqrt (π * r ^ 2 / lP ^ 2) = sqrt π * r / lP := by
    rw [sqrt_div (by positivity), sqrt_mul hπ.le, sqrt_sq hr.le, sqrt_sq hP.le]
  have h1 : 1 / 2 * log (π * r ^ 2 / lP ^ 2) = log (sqrt π * r / lP) := by
    rw [← hsq, log_sqrt (by positivity)]; ring
  have hsπ : 0 < sqrt π := sqrt_pos.mpr hπ
  rw [h1, ← log_mul (by positivity) (by positivity)]
  congr 1; field_simp

/-- Eq. (5.60): `u = u²/ℓ + ∫_u^ℓ (u/t)² dt` for `0 < u ≤ ℓ`. -/
theorem eq5_60 (u ℓ : ℝ) (hu : 0 < u) (huℓ : u ≤ ℓ) :
    u = u ^ 2 / ℓ + ∫ t in u..ℓ, (u / t) ^ 2 := by
  have hpos : ∀ t ∈ Set.uIcc u ℓ, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le huℓ] at ht; exact lt_of_lt_of_le hu ht.1
  have hd : ∀ t ∈ Set.uIcc u ℓ, HasDerivAt (fun t => -(u ^ 2) * t⁻¹) ((u / t) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hpos t ht).ne'
    refine ((hasDerivAt_inv ht0).const_mul (-(u ^ 2))).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun t => (u / t) ^ 2) MeasureTheory.volume u ℓ := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 : t ≠ 0 := (hpos t ht).ne'
    exact ((continuousAt_const.div continuousAt_id ht0).pow 2).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hℓ : ℓ ≠ 0 := (lt_of_lt_of_le hu huℓ).ne'
  field_simp; ring

/-- Eq. (5.61): `q = x²(2 − q)` gives `q = 2x²/(1+x²)` and `q/(2(1−q)) = x²/(1−x²)`. -/
theorem eq5_61 (q x : ℝ) (hx : x ^ 2 ≠ 1) (h : q = x ^ 2 * (2 - q)) :
    q = 2 * x ^ 2 / (1 + x ^ 2) ∧ q / (2 * (1 - q)) = x ^ 2 / (1 - x ^ 2) := by
  have h1 : (1 + x ^ 2) ≠ 0 := by positivity
  have hq : q = 2 * x ^ 2 / (1 + x ^ 2) := by field_simp; linarith
  have h2 : (1 - x ^ 2) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  refine ⟨hq, ?_⟩
  have e : 1 - 2 * x ^ 2 / (1 + x ^ 2) = (1 - x ^ 2) / (1 + x ^ 2) := by field_simp; ring
  rw [hq, e]; field_simp

/-- Eq. (5.67c): `53/(45 (4π)²) · (8π · 8π) · ½ = 106/45`. -/
theorem eq5_67c : 53 / (45 * (4 * π) ^ 2) * (8 * π * (8 * π)) * (1 / 2) = (106 : ℝ) / 45 := by
  have := pi_pos; field_simp; ring

/-- Eqs. (5.68)–(5.69): the measure adds 1/2, `q/(2(1−q)) = 106/45 + 1/2` iff `q = 257/302`,
and then the fixed-mass coefficient is `q/(2(1−q)) − 1/2 = 106/45` (Sen's value, cited). -/
theorem eq5_68 (q : ℝ) (hq : q ≠ 1) : q / (2 * (1 - q)) = 106 / 45 + 1 / 2 ↔ q = 257 / 302 := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; norm_num

theorem eq5_69 : (257 / 302 : ℝ) / (2 * (1 - 257 / 302)) - 1 / 2 = 106 / 45 := by norm_num

/-- Footnote to Eq. (5.61): `q = 257/302` corresponds to `x² = q/(2−q) = 257/347`. -/
theorem q_to_x : (257 / 302 : ℝ) / (2 - 257 / 302) = 257 / 347 := by norm_num

/-! ### Section 4.4: pair amplitude coefficients -/

/-- Eq. (4.33): with `(Δq_k)² = 1/(2sk)`, each mode contributes `2(Δq_k)⁴ = (1/2s²)·(1/k²)`,
so the sum is `Li₂(e^{-2i/s})/(2s²)`. -/
theorem eq4_33_term (s k : ℝ) (hs : s ≠ 0) (hk : k ≠ 0) :
    2 * (1 / (2 * s * k)) ^ 2 = 1 / (2 * s ^ 2) * (1 / k ^ 2) := by
  field_simp

/-- Eq. (4.34): with `s = c/G`, the term of `(1/2s²) e^{-2ik/s}/k²` cubic in `G` comes from the
linear term of the exponential: `(G²/2c²)(−2ikG/c)/k² = −i (G/c)³ / k`, i.e. `−i/(s³ k)`. -/
theorem eq4_34_term (G c k : ℂ) (hc : c ≠ 0) (hk : k ≠ 0) :
    G ^ 2 / (2 * c ^ 2) * (-2 * Complex.I * k * G / c) / k ^ 2 = -Complex.I * (G / c) ^ 3 / k := by
  field_simp

end NullCone

#print axioms NullCone.eq2_4_clock
#print axioms NullCone.eq2_4_clock_zero
#print axioms NullCone.eq2_4c_slope
#print axioms NullCone.eq3_25f
#print axioms NullCone.eq3_26a
#print axioms NullCone.eq5_21c_discrete
#print axioms NullCone.eq5_55a
#print axioms NullCone.eq5_59
#print axioms NullCone.eq5_60
#print axioms NullCone.eq5_61
#print axioms NullCone.eq5_67c
#print axioms NullCone.eq5_68
#print axioms NullCone.eq5_69
#print axioms NullCone.q_to_x
#print axioms NullCone.eq4_33_term
#print axioms NullCone.eq4_34_term
