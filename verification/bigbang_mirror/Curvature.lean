/-
  Could the closed exit be seen?  Curvature left over from a closed bounce.

  Curvature parameter of a closed FRW universe (k = +1, `a` = curvature radius):
      |Ω_K| = 1 / (a H)².
  For the closed de Sitter bounce `a = cosh t` (units `H_dS = 1`), `H = tanh t`.
  After the scale factor has grown by `E = a/a_bounce = cosh t` (i.e. `N = log E` e-folds),
      |Ω_K| = 1/(E² − 1).
  Afterwards |Ω_K| is rescaled by `(a_end H_end / (a₀ H₀))²` up to today.
-/
import Mathlib

open Real

namespace Curvature

/-- Exact curvature along the closed bounce: `1/(a H)² = 1/(cosh² t − 1)`. -/
theorem omega_bounce (t : ℝ) (ht : sinh t ≠ 0) :
    1 / (cosh t * (sinh t / cosh t)) ^ 2 = 1 / (cosh t ^ 2 - 1) := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  have h := cosh_sq t
  have e : cosh t * (sinh t / cosh t) = sinh t := by field_simp
  rw [e, show cosh t ^ 2 - 1 = sinh t ^ 2 by linarith]

/-- In e-folds: with `E = e^N` the growth since the bounce, `|Ω_K| = 1/(e^{2N} − 1)`. -/
theorem omega_efolds (N : ℝ) : 1 / (exp N ^ 2 - 1) = 1 / (exp (2 * N) - 1) := by
  rw [show (2:ℝ) * N = N + N by ring, exp_add, sq]

/-- Curvature only gets diluted while `aH` grows and restored while it falls:
`Ω₂ = Ω₁ (a₁H₁/(a₂H₂))²`. -/
theorem omega_rescale (a₁ H₁ a₂ H₂ : ℝ) (h1 : a₁ * H₁ ≠ 0) (h2 : a₂ * H₂ ≠ 0) :
    1 / (a₂ * H₂) ^ 2 = 1 / (a₁ * H₁) ^ 2 * (a₁ * H₁ / (a₂ * H₂)) ^ 2 := by
  have := left_ne_zero_of_mul h1
  have := right_ne_zero_of_mul h1
  have := left_ne_zero_of_mul h2
  have := right_ne_zero_of_mul h2
  field_simp

/-- Curvature today: `|Ω_K,0| = X / (E² − 1)`, `X = (a_end H_end/(a₀ H₀))²`. It exceeds a
detection threshold `ε` exactly when the growth since the bounce is small enough:
`E² ≤ 1 + X/ε`, i.e. `N ≤ ½ log(1 + X/ε)`. -/
theorem detectable_iff (E X ε : ℝ) (hE : 1 < E) (hε : 0 < ε) :
    ε ≤ X / (E ^ 2 - 1) ↔ E ^ 2 ≤ 1 + X / ε := by
  have h1 : 0 < E ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ h1]
  constructor
  · intro h
    have : E ^ 2 - 1 ≤ X / ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  · intro h
    have : E ^ 2 - 1 ≤ X / ε := by linarith
    rw [le_div_iff₀ hε] at this; linarith

theorem detectable_efolds (N X ε : ℝ) (hN : 0 < N) (hX : 0 < X) (hε : 0 < ε) :
    ε ≤ X / (exp N ^ 2 - 1) ↔ N ≤ 1 / 2 * log (1 + X / ε) := by
  have hE : 1 < exp N := one_lt_exp_iff.mpr hN |>.trans_le le_rfl
  rw [detectable_iff (exp N) X ε hE hε]
  have hpos : 0 < 1 + X / ε := by positivity
  rw [show exp N ^ 2 = exp (2 * N) by rw [show (2:ℝ) * N = N + N by ring, exp_add, sq]]
  rw [← log_le_log_iff (exp_pos _) hpos, log_exp]
  constructor <;> intro h <;> linarith

/-- However long inflation lasted, the curvature is never exactly zero: the closed exit cannot be
excluded by a null result. -/
theorem never_zero (E X : ℝ) (hE : 1 < E) (hX : 0 < X) : 0 < X / (E ^ 2 - 1) := by
  have : 0 < E ^ 2 - 1 := by nlinarith
  positivity

end Curvature

#print axioms Curvature.omega_bounce
#print axioms Curvature.omega_efolds
#print axioms Curvature.omega_rescale
#print axioms Curvature.detectable_iff
#print axioms Curvature.detectable_efolds
#print axioms Curvature.never_zero
