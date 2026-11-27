/-
  "The universe had a beginning": the classical FRW versions of the singularity theorems,
  kernel-checked. Known mathematics (Hawking–Penrose in its simplest setting; Borde–Guth–Vilenkin
  2003 in its FRW form). Scope: statements about a scale factor `a(t)`; they say nothing about
  what replaces the classical description near `a = 0`.
-/
import Mathlib

open Real

namespace Beginning

/-! ### 1. Decelerating expansion (strong energy condition, `ä ≤ 0`)
If `a` is positive and expanding now and its expansion rate was never smaller in the past
(`ȧ` antitone), then `a` vanishes at a finite time in the past, no earlier than one Hubble time
`a/ȧ = 1/H₀` ago. This is the bound "age ≤ 1/H₀". -/
theorem decelerating_universe_has_beginning (a a' : ℝ → ℝ) (t₀ : ℝ)
    (hda : ∀ t, HasDerivAt a (a' t) t) (hdec : Antitone a')
    (ha : 0 < a t₀) (hH : 0 < a' t₀) :
    ∃ tb, t₀ - a t₀ / a' t₀ ≤ tb ∧ tb < t₀ ∧ a tb = 0 := by
  set t₁ := t₀ - a t₀ / a' t₀ with ht₁
  have hlt : t₁ < t₀ := by rw [ht₁]; linarith [div_pos ha hH]
  -- mean value theorem on [t₁, t₀]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope a a' hlt
    (fun x _ => (hda x).continuousAt.continuousWithinAt) (fun x _ => hda x)
  have hc' : a' t₀ ≤ a' c := hdec hc.2.le
  have hd : 0 < t₀ - t₁ := by linarith
  have h1 : a t₀ - a t₁ = a' c * (t₀ - t₁) := by rw [hslope]; field_simp
  have h2 : a' t₀ * (t₀ - t₁) = a t₀ := by rw [ht₁]; field_simp; ring
  have h3 : a t₁ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_right hc' hd.le]
  -- intermediate value theorem
  have hcont : ContinuousOn a (Set.Icc t₁ t₀) :=
    fun x _ => (hda x).continuousAt.continuousWithinAt
  obtain ⟨tb, htb, hz⟩ := intermediate_value_Icc hlt.le hcont (show (0:ℝ) ∈ Set.Icc (a t₁) (a t₀) from ⟨h3, ha.le⟩)
  refine ⟨tb, htb.1, lt_of_le_of_ne htb.2 ?_, hz⟩
  intro h; rw [h] at hz; linarith

/-! ### 2. No energy condition needed (Borde–Guth–Vilenkin, FRW form)
A past-directed light ray has affine parameter `dλ = a dt` (up to a constant). If the expansion
rate satisfied `H = ȧ/a ≥ H₀ > 0` throughout the past, then the affine length back to ANY earlier
time is at most `a(t₀)/H₀`: the ray cannot be continued indefinitely. This holds even if `a` never
reaches zero (e.g. exponential inflation), which is why inflation does not remove the beginning. -/
theorem expanding_universe_past_incomplete (a a' : ℝ → ℝ) (t₀ H₀ : ℝ)
    (hda : ∀ t, HasDerivAt a (a' t) t) (hcont : Continuous a')
    (hpos : ∀ t, 0 < a t) (hH₀ : 0 < H₀) (hH : ∀ t ≤ t₀, H₀ * a t ≤ a' t) :
    ∀ t ≤ t₀, ∫ s in t..t₀, a s ≤ a t₀ / H₀ := by
  intro t ht
  have hac : Continuous a := continuous_iff_continuousAt.mpr (fun x => (hda x).continuousAt)
  have hftc : ∫ s in t..t₀, a' s = a t₀ - a t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hda x) (hcont.intervalIntegrable _ _)
  have hmono : ∫ s in t..t₀, H₀ * a s ≤ ∫ s in t..t₀, a' s :=
    intervalIntegral.integral_mono_on ht ((continuous_const.mul hac).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) (fun x hx => hH x hx.2)
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  rw [le_div_iff₀ hH₀]
  nlinarith [hpos t]

/-- The averaged form: for ANY expansion history, `∫ H dλ = ∫ ȧ dt = a(t₀) − a(t) < a(t₀)`.
So the average of `H` over affine length `Λ = ∫ a dt` satisfies `H_avg · Λ < a(t₀)`: a positive
average expansion rate forces a finite affine length. -/
theorem bgv_average (a a' : ℝ → ℝ) (t t₀ : ℝ)
    (hda : ∀ s, HasDerivAt a (a' s) s) (hcont : Continuous a') (hpos : ∀ s, 0 < a s) :
    ∫ s in t..t₀, a' s < a t₀ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hda x) (hcont.intervalIntegrable _ _)]
  linarith [hpos t]

/-- Exponential expansion `a = e^{Ht}` never reaches zero, yet a light ray's affine length back to
`−∞` is finite: `∫_t^{t₀} e^{Hs} ds = (e^{Ht₀} − e^{Ht})/H < e^{Ht₀}/H`. -/
theorem de_sitter_past_incomplete (H t t₀ : ℝ) (hH : 0 < H) :
    ∫ s in t..t₀, exp (H * s) < exp (H * t₀) / H := by
  have hd : ∀ x ∈ Set.uIcc t t₀, HasDerivAt (fun s => exp (H * s) / H) (exp (H * x)) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul H).exp).div_const H
    refine this.congr_deriv ?_
    simp; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => exp (H * s)).intervalIntegrable _ _)]
  have : 0 < exp (H * t) / H := by positivity
  linarith

/-! ### 3. The clock–area inequality with any matter obeying the null energy condition
Along a light cone the area radius `ϱ(u)` satisfies `ϱ'' = −(shear² /8 + 4πG T_kk) ϱ ≤ 0`
(Raychaudhuri), i.e. `ϱ'` is antitone. Then `ϱ(u₁) − ϱ(u₀) ≤ ϱ'(u₀)(u₁ − u₀)`: the clock
normalised at the cap, `u* = ϱ'(u₀)(u₁ − u₀)`, is at least the growth of the area radius.
This is Eq. (5.21c) of arXiv:2611.34924 with matter included. -/
theorem clock_bound_nec (ρ ρ' : ℝ → ℝ) (u₀ u₁ : ℝ) (h : u₀ < u₁)
    (hd : ∀ u, HasDerivAt ρ (ρ' u) u) (hconc : Antitone ρ') :
    ρ u₁ - ρ u₀ ≤ ρ' u₀ * (u₁ - u₀) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ρ ρ' h
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have h1 : ρ u₁ - ρ u₀ = ρ' c * (u₁ - u₀) := by
    rw [hslope]; field_simp [sub_ne_zero.mpr h.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hconc hc.1.le) (by linarith)

end Beginning

#print axioms Beginning.decelerating_universe_has_beginning
#print axioms Beginning.expanding_universe_past_incomplete
#print axioms Beginning.bgv_average
#print axioms Beginning.de_sitter_past_incomplete
#print axioms Beginning.clock_bound_nec
