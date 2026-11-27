/-
  The flat exit: how much null-energy-condition violation does a bounce need, and how brief
  must it be if negative energy is limited?

  Flat FRW, acceleration equation `Ḣ = −4πG (ρ+P)`.
    * `nec_budget`       : ∫ (ρ+P) dt = −(H(t₂) − H(t₁)) / (4πG)   (exact).
    * `bounce_budget`    : turning a non-expanding universe (H(t₁) ≤ 0) into one expanding at rate
                           H₂ > 0 costs at least H₂/(4πG) of integrated NEC violation.
    * `integral_lower`   : if ρ+P ≥ −L throughout, the integral is ≥ −L (t₂ − t₁).
    * `duration_bound_qi`   : if the violation during a bounce of duration τ is limited to
                              ρ+P ≥ −K/τ⁴ (the scaling of quantum inequalities), then τ³ ≤ 4πG K / H₂.
    * `duration_bound_snec` : if it is limited to ρ+P ≥ −B/(G τ²) (the scaling of the smeared null
                              energy condition), then τ ≤ 4π B / H₂.
  The limits `−K/τ⁴`, `−B/(Gτ²)` are HYPOTHESES here: the actual quantum inequalities bound
  sampled averages for specific fields in specific settings, not pointwise values in a bounce.
-/
import Mathlib

open Real

namespace Bounce

theorem nec_budget (H H' ρP : ℝ → ℝ) (G t₁ t₂ : ℝ) (hG : 0 < G)
    (hdH : ∀ t, HasDerivAt H (H' t) t) (hcont : Continuous H')
    (hR : ∀ t, H' t = -4 * π * G * ρP t) :
    ∫ t in t₁..t₂, ρP t = -(H t₂ - H t₁) / (4 * π * G) := by
  have hπ := pi_pos
  have hftc : ∫ t in t₁..t₂, H' t = H t₂ - H t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdH x) (hcont.intervalIntegrable _ _)
  have hfun : (fun t => ρP t) = fun t => (-1 / (4 * π * G)) * H' t := by
    funext t; rw [hR t]; field_simp
  rw [hfun, intervalIntegral.integral_const_mul, hftc]; field_simp

theorem bounce_budget (H H' ρP : ℝ → ℝ) (G t₁ t₂ : ℝ) (hG : 0 < G)
    (hdH : ∀ t, HasDerivAt H (H' t) t) (hcont : Continuous H')
    (hR : ∀ t, H' t = -4 * π * G * ρP t) (h1 : H t₁ ≤ 0) :
    ∫ t in t₁..t₂, ρP t ≤ -(H t₂) / (4 * π * G) := by
  have hπ := pi_pos
  rw [nec_budget H H' ρP G t₁ t₂ hG hdH hcont hR]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem integral_lower (f : ℝ → ℝ) (L t₁ t₂ : ℝ) (h : t₁ ≤ t₂) (hcont : Continuous f)
    (hlb : ∀ t ∈ Set.Icc t₁ t₂, -L ≤ f t) : -L * (t₂ - t₁) ≤ ∫ t in t₁..t₂, f t := by
  have hc : IntervalIntegrable (fun _ : ℝ => -L) MeasureTheory.volume t₁ t₂ :=
    continuous_const.intervalIntegrable _ _
  have := intervalIntegral.integral_mono_on h hc
    (hcont.intervalIntegrable _ _) (fun x hx => hlb x hx)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- Duration of a bounce whose NEC violation obeys `ρ+P ≥ −K/τ⁴` over its duration `τ`. -/
theorem duration_bound_qi (H H' ρP : ℝ → ℝ) (G K t₁ τ : ℝ) (hG : 0 < G) (hτ : 0 < τ)
    (hdH : ∀ t, HasDerivAt H (H' t) t) (hcont : Continuous H') (hρc : Continuous ρP)
    (hR : ∀ t, H' t = -4 * π * G * ρP t) (h1 : H t₁ ≤ 0) (h2 : 0 < H (t₁ + τ))
    (hqi : ∀ t ∈ Set.Icc t₁ (t₁ + τ), -(K / τ ^ 4) ≤ ρP t) :
    τ ^ 3 ≤ 4 * π * G * K / H (t₁ + τ) := by
  have hπ := pi_pos
  have hb := bounce_budget H H' ρP G t₁ (t₁ + τ) hG hdH hcont hR h1
  have hl := integral_lower ρP (K / τ ^ 4) t₁ (t₁ + τ) (by linarith) hρc hqi
  have e : -(K / τ ^ 4) * (t₁ + τ - t₁) = -(K / τ ^ 3) := by
    rw [show t₁ + τ - t₁ = τ by ring]; field_simp
  rw [e] at hl
  have hkey : H (t₁ + τ) / (4 * π * G) ≤ K / τ ^ 3 := by
    have : -(K / τ ^ 3) ≤ -(H (t₁ + τ)) / (4 * π * G) := le_trans hl hb
    rw [neg_div] at this; linarith
  rw [le_div_iff₀ h2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hkey
  nlinarith [hkey]

/-- Duration of a bounce whose NEC violation obeys `ρ+P ≥ −B/(G τ²)` over its duration `τ`. -/
theorem duration_bound_snec (H H' ρP : ℝ → ℝ) (G B t₁ τ : ℝ) (hG : 0 < G) (hτ : 0 < τ)
    (hdH : ∀ t, HasDerivAt H (H' t) t) (hcont : Continuous H') (hρc : Continuous ρP)
    (hR : ∀ t, H' t = -4 * π * G * ρP t) (h1 : H t₁ ≤ 0) (h2 : 0 < H (t₁ + τ))
    (hsnec : ∀ t ∈ Set.Icc t₁ (t₁ + τ), -(B / (G * τ ^ 2)) ≤ ρP t) :
    τ ≤ 4 * π * B / H (t₁ + τ) := by
  have hπ := pi_pos
  have hb := bounce_budget H H' ρP G t₁ (t₁ + τ) hG hdH hcont hR h1
  have hl := integral_lower ρP (B / (G * τ ^ 2)) t₁ (t₁ + τ) (by linarith) hρc hsnec
  have e : -(B / (G * τ ^ 2)) * (t₁ + τ - t₁) = -(B / (G * τ)) := by
    rw [show t₁ + τ - t₁ = τ by ring]; field_simp
  rw [e] at hl
  have hkey : H (t₁ + τ) / (4 * π * G) ≤ B / (G * τ) := by
    have : -(B / (G * τ)) ≤ -(H (t₁ + τ)) / (4 * π * G) := le_trans hl hb
    rw [neg_div] at this; linarith
  rw [le_div_iff₀ h2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hkey
  have hG' : 0 < G := hG
  nlinarith [hkey, mul_pos hG hG]

end Bounce

#print axioms Bounce.nec_budget
#print axioms Bounce.bounce_budget
#print axioms Bounce.integral_lower
#print axioms Bounce.duration_bound_qi
#print axioms Bounce.duration_bound_snec
