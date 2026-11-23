/-
  Kernel check of the mathematics in
    R. P. Gupta, "The Origin of Dark Matter and Dark Energy: Covarying Coupling Constants?",
    Symmetry 2026, 18, 300. https://doi.org/10.3390/sym18020300

  Scope: this checks the paper's *derivations and arithmetic* only (Eqs. (3)-(5), (8)-(9),
  (12)-(14), (17), (20)-(21), (23), (31)-(39) and the quoted numbers). It does NOT and cannot
  check the physics premises (the CCC ansatz G ~ f^3, c ~ f, the modified FLRW metric,
  tired light, X(r) as a local field, the data fits). See README.md for findings.
-/
import Mathlib

open Real

namespace GuptaCCC


/-! ### Eq. (5) solves the modified continuity equation (4)
`ε = ε₀ a^{-3(1+w)} f^{-(1+3w)}`, with `ḟ = α f`, `p = w ε`, satisfies
`ε̇ + 3 (ȧ/a)(ε + p) = -α (ε + 3p)`. -/
theorem eq5_solves_eq4 (a f : ℝ → ℝ) (a' : ℝ → ℝ) (α w ε₀ t : ℝ)
    (ha : 0 < a t) (hf : 0 < f t)
    (hda : HasDerivAt a (a' t) t) (hdf : HasDerivAt f (α * f t) t) :
    let ε := fun s => ε₀ * a s ^ (-3 * (1 + w)) * f s ^ (-(1 + 3 * w))
    HasDerivAt ε (-3 * (a' t / a t) * (ε t + w * ε t) - α * (ε t + 3 * (w * ε t))) t := by
  intro ε
  have h1 := (hda.rpow_const (p := -3 * (1 + w)) (Or.inl ha.ne'))
  have h2 := (hdf.rpow_const (p := -(1 + 3 * w)) (Or.inl hf.ne'))
  refine ((h1.const_mul ε₀).mul h2).congr_deriv ?_
  simp only [ε]
  rw [Real.rpow_sub_one ha.ne', Real.rpow_sub_one hf.ne']
  field_simp
  ring

/-! ### Eq. (3) is a consequence of Eqs. (2) and (4) (flat case, α constant)
`(H+α)² = K ε` for all t, plus continuity (4), gives `Ḣ + H² = -(K/2)(ε+3p) - α H`,
i.e. `ä/a = -(4πG₀/3c₀²)(ε+3p) - α ȧ/a` (with K = 8πG₀/3c₀²). -/
theorem eq3_of_eq2_eq4 (H ε p H' ε' : ℝ → ℝ) (α K t : ℝ)
    (h2 : ∀ s, (H s + α) ^ 2 = K * ε s)
    (hH : HasDerivAt H (H' t) t) (hε : HasDerivAt ε (ε' t) t)
    (h4 : ε' t = -3 * H t * (ε t + p t) - α * (ε t + 3 * p t))
    (hne : H t + α ≠ 0) :
    H' t + H t ^ 2 = -(K / 2) * (ε t + 3 * p t) - α * H t := by
  have hL : HasDerivAt (fun s => (H s + α) ^ 2) (2 * (H t + α) * H' t) t := by
    exact ((hH.add_const α).pow 2).congr_deriv (by norm_num)
  have hR : HasDerivAt (fun s => K * ε s) (K * ε' t) t := hε.const_mul K
  have heq : (fun s => (H s + α) ^ 2) = fun s => K * ε s := funext h2
  rw [heq] at hL
  have hd := hL.unique hR
  have h2t := h2 t
  rw [h4] at hd
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hne)
  linear_combination hd + 2 * H t * h2t

/-- `ä/a = Ḣ + H²` for `H = ȧ/a` (used to read (3) as an equation for `ä/a`). -/
theorem addot_over_a (a a1 a2 : ℝ → ℝ) (t : ℝ) (ha : a t ≠ 0)
    (h1 : HasDerivAt a (a1 t) t) (h2 : HasDerivAt a1 (a2 t) t) :
    HasDerivAt (fun s => a1 s / a s) (a2 t / a t - (a1 t / a t) ^ 2) t := by
  exact (h2.div h1 ha).congr_deriv (by field_simp)

/-! ### Eqs. (8)–(9): expanding (2) with `H = √(Kε) - α` -/
theorem eq8 (K ε α : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    (√(K * ε) - α) ^ 2 = K * ε + α ^ 2 - 2 * α * √(K * ε) := by
  have := Real.sq_sqrt (mul_nonneg hK hε); ring_nf; rw [this]; ring

/-- Correct factorisation in (9): `ε_αm = -2α (3c₀²/8πG₀)^{+1/2} ε^{1/2}` (i.e. `(1/K)^{1/2}`). -/
theorem eq9_correct (K ε α : ℝ) (hK : 0 < K) (_hε : 0 ≤ ε) :
    K * ε + α ^ 2 - 2 * α * √(K * ε)
      = K * (ε + α ^ 2 / K - 2 * α * √(1 / K) * √ε) := by
  have hs : √(K * ε) = K * (√(1 / K) * √ε) := by
    rw [Real.sqrt_mul hK.le, ← mul_assoc]
    congr 1
    rw [Real.sqrt_div' (1 : ℝ) hK.le, Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt hK.le]
  rw [hs]; field_simp

/-- With the exponent as printed in the PDF text, `(3c₀²/8πG₀)^{-1/2} = K^{1/2}`, the
factorisation in (9) is false in general (counterexample K = 4, ε = 1, α = -1). -/
theorem eq9_printed_exponent_wrong :
    ¬ ∀ K ε α : ℝ, 0 < K → 0 ≤ ε →
      K * ε + α ^ 2 - 2 * α * √(K * ε) = K * (ε + α ^ 2 / K - 2 * α * √K * √ε) := by
  intro h
  have := h 4 1 (-1) (by norm_num) (by norm_num)
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  norm_num [h4] at this

/-! ### Eqs. (12)–(14) -/
theorem eq12 (H α : ℝ) : H ^ 2 = (H + α) ^ 2 + α ^ 2 - 2 * α * (H + α) := by ring

theorem eq14 (X : ℝ) : 1 = (1 - X) ^ 2 + X ^ 2 + 2 * X * (1 - X) := by ring

/-- (13): `Ω_αm,0 = 2√(Ω_αe Ω_bm,0)` holds exactly when `-H₀ ≤ α ≤ 0`. -/
theorem eq13_sqrt_form (H₀ α : ℝ) (hH : 0 < H₀) (h1 : -H₀ ≤ α) (h2 : α ≤ 0) :
    -2 * α * (H₀ + α) / H₀ ^ 2 = 2 * √((α ^ 2 / H₀ ^ 2) * ((H₀ + α) ^ 2 / H₀ ^ 2)) := by
  have : (α ^ 2 / H₀ ^ 2) * ((H₀ + α) ^ 2 / H₀ ^ 2) = (-α * (H₀ + α) / H₀ ^ 2) ^ 2 := by
    field_simp
  rw [this, Real.sqrt_sq (div_nonneg (by nlinarith) (by positivity))]
  ring

theorem eq13_sqrt_form_fails_for_pos_alpha :
    ¬ (-2 * (1:ℝ) * (1 + 1) / 1 ^ 2 = 2 * √(((1:ℝ) ^ 2 / 1 ^ 2) * ((1 + 1) ^ 2 / 1 ^ 2))) := by
  have : √((4:ℝ)) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  norm_num [this]

/-- Text after (14): all three densities nonnegative iff `0 ≤ X ≤ 1`. -/
theorem eq14_nonneg_iff (X : ℝ) : 0 ≤ 2 * X * (1 - X) ↔ 0 ≤ X ∧ X ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.mp hc with h' | h' <;> push Not at h' <;> nlinarith
  · rintro ⟨h0, h1⟩; nlinarith

/-! ### §3 numbers for CCC+TL (X = 0.8, H_x = 0.82 H₀) -/
theorem sec3_omegas :
    (1 - (0.8:ℝ)) ^ 2 = 0.04 ∧ (0.8:ℝ) ^ 2 = 0.64 ∧ 2 * (0.8:ℝ) * (1 - 0.8) = 0.32 := by
  norm_num

/-- Critical density ratio `(H_x+α)²/H₀² = (0.82·(1-X))² ≈ 0.027`. -/
theorem sec3_crit_ratio : |((0.82:ℝ) * (1 - 0.8)) ^ 2 - 0.027| < 0.0002 := by
  norm_num [abs_lt]

/-- (20) + `H₀ = H_x + H_t` force `H_x/H₀ = 2/(2 + (1-X)(3-X))`; at X = 0.8 that is
1/1.22 ≈ 0.8197, consistent with the quoted "H_x = 0.82 H₀". -/
theorem eq20_Hx_ratio (Hx H₀ X : ℝ) (hx : 0 < Hx)
    (hH0 : H₀ = Hx + (Hx + (-X * Hx)) / 2 * (3 + (-X * Hx) / Hx)) :
    Hx / H₀ = 2 / (2 + (1 - X) * (3 - X)) := by
  rw [hH0]
  field_simp
  ring

theorem eq20_at_X08 : (0.8196:ℝ) < 2 / (2 + (1 - 0.8) * (3 - 0.8)) ∧
    2 / (2 + (1 - (0.8:ℝ)) * (3 - 0.8)) < 0.8197 := by
  norm_num

/-- (19)+(20) ⇒ (21): `1/H_t = (1/H_x) · [((1-X)/2)(3-X)]⁻¹` with `α = -X H_x`. -/
theorem eq21_coeff (Hx X : ℝ) (hx : 0 < Hx) (hX : X < 1) :
    1 / ((Hx + (-X * Hx)) / 2 * (3 + (-X * Hx) / Hx))
      = (1 / Hx) * ((1 - X) / 2 * (3 - X))⁻¹ := by
  have h1 : (1 - X) ≠ 0 := by linarith
  have h3 : (3 - X) ≠ 0 := by linarith
  have hd : (Hx + (-X * Hx)) / 2 * (3 + (-X * Hx) / Hx) = Hx * ((1 - X) / 2 * (3 - X)) := by
    field_simp; ring
  rw [hd, one_div, mul_inv, one_div]

/-! ### (15)–(17): tired light. `d_p(z) = ln(1+z)/K` has slope `1/K` at z = 0, so
matching Hubble's law `d_p ≈ c z / H₀` forces `K = H₀/c`. -/
theorem eq17_slope (K : ℝ) : HasDerivAt (fun z => Real.log (1 + z) / K) (1 / K) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num)
  exact (h.div_const K).congr_deriv (by simp)

/-! ### (23): distance modulus of the hybrid model
`d_L = d_p (1+z_x)(1+z_t)^{1/2}` and `1+z = (1+z_x)(1+z_t)` give
`5 log₁₀ d_L = 5 log₁₀ d_p + 2.5 log₁₀[(1+z)(1+z_x)]`. -/
theorem eq23 (dp zx zt : ℝ) (hd : 0 < dp) (hx : 0 < 1 + zx) (ht : 0 < 1 + zt) :
    5 * Real.logb 10 (dp * (1 + zx) * √(1 + zt))
      = 5 * Real.logb 10 dp + 2.5 * Real.logb 10 (((1 + zx) * (1 + zt)) * (1 + zx)) := by
  have hs : 0 < √(1 + zt) := Real.sqrt_pos.mpr ht
  have hsq : Real.logb 10 (1 + zt) = 2 * Real.logb 10 (√(1 + zt)) := by
    conv_lhs => rw [← Real.sq_sqrt ht.le]
    rw [Real.logb_pow]; push_cast; ring
  rw [Real.logb_mul (by positivity) hs.ne', Real.logb_mul hd.ne' hx.ne',
      Real.logb_mul (by positivity) hx.ne', Real.logb_mul hx.ne' ht.ne', hsq]
  ring




/-! ## §4 of Gupta, Symmetry 18 (2026) 300: Hernquist-profile computations, Eqs. (31)–(39)

Antiderivative of the dimensionless integrand `u²/√(u(1+u)³) = (√u/√(1+u))³` of Eqs. (37),(39). -/
noncomputable def F (u : ℝ) : ℝ :=
  √u * √(1 + u) - 3 * Real.log (√u + √(1 + u)) + 2 * (√u / √(1 + u))

noncomputable def g (u : ℝ) : ℝ := (√u / √(1 + u)) ^ 3

theorem g_eq_paper (u : ℝ) (hu : 0 < u) : g u = u ^ 2 / √(u * (1 + u) ^ 3) := by
  have h1 : 0 < 1 + u := by linarith
  have es : √u ^ 2 = u := Real.sq_sqrt hu.le
  have et : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt h1.le
  have hsp : 0 < √u := Real.sqrt_pos.mpr hu
  have htp : 0 < √(1 + u) := Real.sqrt_pos.mpr h1
  rw [Real.sqrt_mul hu.le, show (1 + u) ^ 3 = (√(1 + u) ^ 3) ^ 2 by
    rw [show (√(1 + u) ^ 3) ^ 2 = (√(1 + u) ^ 2) ^ 3 by ring, et],
    Real.sqrt_sq (by positivity)]
  unfold g
  have e4 : √u ^ 4 = u ^ 2 := by rw [show √u ^ 4 = (√u ^ 2) ^ 2 by ring, es]
  rw [div_pow, div_eq_div_iff (by positivity) (by positivity), ← e4]
  ring

theorem hasDerivAt_F (u : ℝ) (hu : 0 < u) : HasDerivAt F (g u) u := by
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have h1 : (1:ℝ) + u ≠ 0 := by linarith
  have ht := ((hasDerivAt_id u).const_add 1).sqrt h1
  have hspos : 0 < √u := Real.sqrt_pos.mpr hu
  have htpos : 0 < √(1+u) := Real.sqrt_pos.mpr (by linarith)
  have hsum : √u + √(1+u) ≠ 0 := by positivity
  have h := ((hs.mul ht).sub (((hs.add ht).log hsum).const_mul 3)).add
    ((hs.div ht htpos.ne').const_mul 2)
  refine h.congr_deriv ?_
  have es : √u ^ 2 = u := Real.sq_sqrt hu.le
  have et : √(1+u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  simp only [g, id, Pi.add_apply]
  field_simp
  have e4 : √u ^ 4 = u ^ 2 := by rw [show √u ^ 4 = (√u ^ 2) ^ 2 by ring, es]
  rw [et, es, e4]
  ring

theorem g_le_one (u : ℝ) (hu : 0 ≤ u) : g u ≤ 1 := by
  unfold g
  have htp : 0 < √(1 + u) := Real.sqrt_pos.mpr (by linarith)
  have : √u / √(1 + u) ≤ 1 := (div_le_one htp).mpr (Real.sqrt_le_sqrt (by linarith))
  have h0 : 0 ≤ √u / √(1 + u) := by positivity
  calc (√u / √(1 + u)) ^ 3 ≤ 1 ^ 3 := by gcongr
    _ = 1 := by norm_num

/-! ### Eq. (31): Hernquist baryon profile -/
noncomputable def rhoB (Mb ra r : ℝ) : ℝ := Mb / (2 * π) * (ra / r) * (1 / (ra + r) ^ 3)

/-- Eq. (32): turn-off density at `R_t = r_a`. -/
theorem eq32 (Mb ra : ℝ) (hra : 0 < ra) : rhoB Mb ra ra = Mb / (16 * π * ra ^ 3) := by
  unfold rhoB; field_simp; ring

/-- Eq. (33) (with the paper's `(1+X)⁴` read as `(1-X)⁴`):
`ρ_b(r)/ρ_t = 8 [ (r/r_a)(1+r/r_a)³ ]⁻¹`. -/
theorem eq33 (Mb ra r : ℝ) (hMb : 0 < Mb) (hra : 0 < ra) (hr : 0 < r) :
    rhoB Mb ra r / rhoB Mb ra ra = 8 / ((r / ra) * (1 + r / ra) ^ 3) := by
  unfold rhoB; field_simp; ring

/-- `(1-X)⁴ = ρ_b/ρ_t`, `1-X ≥ 0`  ⇒  `ρ_o = ρ_t (1-X)² = √(ρ_t ρ_b)` (Eq. (34)). -/
theorem eq34 (ρt ρb Y : ℝ) (ht : 0 < ρt) (_hY : 0 ≤ Y) (h : Y ^ 4 = ρb / ρt) :
    ρt * Y ^ 2 = √(ρt * ρb) := by
  have : ρt * ρb = (ρt * Y ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, h]; field_simp
  rw [this, Real.sqrt_sq (by positivity)]

/-- apparent (CCC) density of Eq. (34). -/
noncomputable def rhoO (Mb ra r : ℝ) : ℝ := √(rhoB Mb ra ra * rhoB Mb ra r)

/-- Shell integrand of the baryon mass; true at every `r` (also `r = 0`, where Lean's `x/0 = 0`). -/
theorem shellB (Mb ra r : ℝ) (hra : 0 < ra) :
    4 * π * r ^ 2 * rhoB Mb ra r = 2 * Mb * ra * r / (ra + r) ^ 3 := by
  by_cases hr : r = 0
  · subst hr; simp [rhoB]
  unfold rhoB; field_simp; ring

/-- Eqs. (35)–(36): Hernquist enclosed mass `M_b(≤R) = M_b R²/(R+r_a)²`. -/
theorem enclosedB (Mb ra R : ℝ) (hra : 0 < ra) (hR : 0 ≤ R) :
    ∫ r in (0:ℝ)..R, 4 * π * r ^ 2 * rhoB Mb ra r = Mb * R ^ 2 / (R + ra) ^ 2 := by
  have hcongr : ∀ r, 4 * π * r ^ 2 * rhoB Mb ra r = 2 * Mb * ra * r / (ra + r) ^ 3 :=
    fun r => shellB Mb ra r hra
  simp_rw [hcongr]
  have hpos : ∀ x ∈ Set.uIcc (0:ℝ) R, 0 < x + ra := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Mb * r ^ 2 / (r + ra) ^ 2)]
  · simp
  · intro x hx
    have hx' := hpos x hx
    have hd1 : HasDerivAt (fun y => Mb * y ^ 2) (Mb * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul Mb).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun y => (y + ra) ^ 2) (2 * (x + ra)) x :=
      (((hasDerivAt_id x).add_const ra).pow 2).congr_deriv (by simp)
    refine (hd1.div hd2 (pow_ne_zero 2 hx'.ne')).congr_deriv ?_
    have hx'' : ra + x ≠ 0 := by linarith
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have := hpos x hx
    exact pow_ne_zero 3 (by linarith)

theorem eq35 (Mb ra : ℝ) (hra : 0 < ra) :
    ∫ r in (0:ℝ)..ra, 4 * π * r ^ 2 * rhoB Mb ra r = Mb / 4 := by
  rw [enclosedB Mb ra ra hra hra.le]; field_simp; ring

theorem eq36 (Mb ra R : ℝ) (hra : 0 < ra) (hR : 0 < R) :
    ∫ r in (0:ℝ)..R, 4 * π * r ^ 2 * rhoB Mb ra r = Mb * ((1 + ra / R) ^ 2)⁻¹ := by
  rw [enclosedB Mb ra R hra hR.le]; field_simp

/-- Eq. (36) numerics: `(1 + 0.79/6.6)⁻² ≈ 0.7976`, and `0.7976 · 1.3e11 ≈ 1.04e11` ✓. -/
theorem eq36_num : 0.797 < ((1 + (0.79:ℝ) / 6.6) ^ 2)⁻¹ ∧ ((1 + (0.79:ℝ) / 6.6) ^ 2)⁻¹ < 0.798 := by
  norm_num

/-! ### Eq. (37): apparent mass between `r_a` and `R` -/
theorem shellO (Mb ra r : ℝ) (hMb : 0 < Mb) (hra : 0 < ra) (hr : 0 < r) :
    4 * π * r ^ 2 * rhoO Mb ra r = Mb / (√2 * ra) * g (r / ra) := by
  have hu : 0 < r / ra := div_pos hr hra
  have h1 : 0 < 1 + r / ra := by linarith
  have hL : 0 ≤ 4 * π * r ^ 2 * rhoO Mb ra r := by unfold rhoO; positivity
  have hR : 0 ≤ Mb / (√2 * ra) * g (r / ra) := by unfold g; positivity
  refine (pow_left_inj₀ hL hR two_ne_zero).mp ?_
  have hprod : 0 ≤ rhoB Mb ra ra * rhoB Mb ra r := by unfold rhoB; positivity
  have es : √(r / ra) ^ 2 = r / ra := Real.sq_sqrt hu.le
  have et : √(1 + r / ra) ^ 2 = 1 + r / ra := Real.sq_sqrt h1.le
  have e2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htp : 0 < √(1 + r / ra) := Real.sqrt_pos.mpr h1
  have hL2 : (4 * π * r ^ 2 * √(rhoB Mb ra ra * rhoB Mb ra r)) ^ 2
      = 16 * π ^ 2 * r ^ 4 * (rhoB Mb ra ra * rhoB Mb ra r) := by
    rw [mul_pow, Real.sq_sqrt hprod]; ring
  have hR2 : (Mb / (√2 * ra) * (√(r / ra) / √(1 + r / ra)) ^ 3) ^ 2
      = Mb ^ 2 / (2 * ra ^ 2) * ((r / ra) ^ 3 / (1 + r / ra) ^ 3) := by
    rw [show (Mb / (√2 * ra) * (√(r / ra) / √(1 + r / ra)) ^ 3) ^ 2
      = Mb ^ 2 / (√2 ^ 2 * ra ^ 2) * ((√(r / ra) ^ 2) ^ 3 / (√(1 + r / ra) ^ 2) ^ 3) by ring,
      e2, es, et]
  unfold rhoO g
  rw [hL2, hR2]
  unfold rhoB
  field_simp
  ring

theorem integrable_shell (Mb ra a b : ℝ) (hra : 0 < ra) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun r => Mb / (√2 * ra) * g (r / ra)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul continuousOn_const
  unfold g
  apply ContinuousOn.pow
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  have hx0 : 0 ≤ x := by
    rcases Set.mem_uIcc.mp hx with h | h <;> linarith [h.1]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Eq. (37) in closed form: `M_o(r_a ≤ r ≤ R) = (M_b/√2) [F(R/r_a) − F(1)]`. -/
theorem eq37 (Mb ra R : ℝ) (hMb : 0 < Mb) (hra : 0 < ra) (hR : ra ≤ R) :
    ∫ r in ra..R, 4 * π * r ^ 2 * rhoO Mb ra r = Mb / √2 * (F (R / ra) - F 1) := by
  have hpos : ∀ x ∈ Set.uIcc ra R, 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hR] at hx; linarith [hx.1]
  rw [intervalIntegral.integral_congr (g := fun r => Mb / (√2 * ra) * g (r / ra))
    (fun x hx => shellO Mb ra x hMb hra (hpos x hx))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Mb / √2 * F (r / ra))]
  · rw [div_self hra.ne']; ring
  · intro x hx
    have hx' := hpos x hx
    have h := ((hasDerivAt_F (x / ra) (div_pos hx' hra)).comp x
      ((hasDerivAt_id x).div_const ra)).const_mul (Mb / √2)
    refine h.congr_deriv ?_
    field_simp
  · exact integrable_shell Mb ra ra R hra hra.le (hra.le.trans hR)

/-- The integrand is at most 1, so `F(U) − F(1) ≤ U − 1`; hence
`M_o(r_a ≤ r ≤ R) ≤ (M_b/√2)(R/r_a − 1)`. -/
theorem eq37_upper (Mb ra R : ℝ) (hMb : 0 < Mb) (hra : 0 < ra) (hR : ra ≤ R) :
    ∫ r in ra..R, 4 * π * r ^ 2 * rhoO Mb ra r ≤ Mb / √2 * (R / ra - 1) := by
  have hpos : ∀ x ∈ Set.Icc ra R, 0 < x := fun x hx => by linarith [hx.1]
  rw [intervalIntegral.integral_congr (g := fun r => Mb / (√2 * ra) * g (r / ra))
    (fun x hx => shellO Mb ra x hMb hra (hpos x (by rwa [Set.uIcc_of_le hR] at hx)))]
  calc ∫ r in ra..R, Mb / (√2 * ra) * g (r / ra)
      ≤ ∫ r in ra..R, Mb / (√2 * ra) := by
        apply intervalIntegral.integral_mono_on hR
          (integrable_shell Mb ra ra R hra hra.le (hra.le.trans hR)) intervalIntegrable_const
        intro x hx
        have := g_le_one (x / ra) (div_pos (hpos x hx) hra).le
        have : 0 ≤ Mb / (√2 * ra) := by positivity
        nlinarith
    _ = Mb / √2 * (R / ra - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp

/-! ### Numerical bounds -/

theorem sqrt2_bounds : 1.41421 < √(2:ℝ) ∧ √(2:ℝ) < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem F_one : F 1 = 2 * √2 - 3 * Real.log (1 + √2) := by
  have e : 2 / √(2:ℝ) = √2 := by
    rw [div_eq_iff (by positivity)]; rw [← sq, Real.sq_sqrt (by norm_num)]
  unfold F; norm_num; rw [show 2 * (√(2:ℝ))⁻¹ = √2 by rw [← div_eq_mul_inv, e]]; ring

/-- Generic bracket: for `U > 0`, with rational bounds on `√U`, `√(1+U)`, and on the log of
`y = (√U+√(1+U)) / (k (1+√2))` (with `log k` known), bound `(F U − F 1)/√2`. -/
theorem F_diff_eq (U k : ℝ) (hU : 0 < U) (hk : 0 < k) :
    F U - F 1 = √U * √(1 + U) + 2 * (√U / √(1 + U)) - 2 * √2
      - 3 * (Real.log k + Real.log ((√U + √(1 + U)) / (k * (1 + √2)))) := by
  have hq : 0 < 1 + √(2:ℝ) := by positivity
  have hst : 0 < √U + √(1 + U) := by
    have := Real.sqrt_pos.mpr hU; positivity
  rw [F_one]
  unfold F
  rw [Real.log_div hst.ne' (by positivity), Real.log_mul hk.ne' hq.ne']
  ring

/-- **Eq. (37) for JWST-ER1** (`r_a = 0.79`, `R_E = 6.6` kpc): `M_o(r_a..R_E)/M_b ∈ (3.6, 3.75)`
(exact value 3.674…; the paper's 3.67 is right). -/
theorem er1_ratio :
    3.6 < (F (6.6 / 0.79) - F 1) / √2 ∧ (F (6.6 / 0.79) - F 1) / √2 < 3.75 := by
  have hU : (0:ℝ) < 6.6 / 0.79 := by norm_num
  rw [F_diff_eq _ 2 hU (by norm_num)]
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  have s1 : (2.8903:ℝ) < √(6.6 / 0.79) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √(6.6 / 0.79 : ℝ) < 2.8905 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have t1 : (3.0584:ℝ) < √(1 + 6.6 / 0.79) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have t2 : √(1 + 6.6 / 0.79 : ℝ) < 3.0586 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := √(6.6 / 0.79 : ℝ)
  set t := √(1 + 6.6 / 0.79 : ℝ)
  set q := √(2:ℝ)
  have st1 : 2.8903 * 3.0584 < s * t := mul_lt_mul'' s1 t1 (by norm_num) (by norm_num)
  have st2 : s * t < 2.8905 * 3.0586 := mul_lt_mul'' s2 t2 (by linarith) (by linarith)
  have tpos : 0 < t := by linarith
  have d1 : 0.94497 < s / t := by rw [lt_div_iff₀ tpos]; nlinarith
  have d2 : s / t < 0.94511 := by rw [div_lt_iff₀ tpos]; nlinarith
  have ypos : 0 < (s + t) / (2 * (1 + q)) := by apply div_pos <;> linarith
  have y1 : (s + t) / (2 * (1 + q)) < 1.2322 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have yi : ((s + t) / (2 * (1 + q)))⁻¹ < 0.8117 := by
    rw [inv_div, div_lt_iff₀ (by linarith)]; nlinarith
  have l1 := Real.log_le_sub_one_of_pos ypos
  have l2 := Real.one_sub_inv_le_log_of_pos ypos
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- **JWST-ER1 total apparent mass inside the Einstein ring** with `M_b = 1.3·10¹¹ M_⊙`:
`M_o(0..R_E) = M_b/4 + M_o(r_a..R_E) ∈ (5.0, 5.2)·10¹¹ M_⊙`.
The paper prints `(3.67 + 0.25) M_b = 3.92 M_b = 4.1 × 10¹¹ M_⊙`; but `3.92 × 1.3e11 = 5.1e11`.
(`4.1e11 ≈ 3.92 × 1.04e11` — the baryon mass inside `R_E` from Eq. (36) — was evidently used.) -/
theorem er1_total :
    let Mb : ℝ := 1.3e11
    let Mo := (∫ r in (0:ℝ)..0.79, 4 * π * r ^ 2 * rhoB Mb 0.79 r)
            + (∫ r in (0.79:ℝ)..6.6, 4 * π * r ^ 2 * rhoO Mb 0.79 r)
    5.0e11 < Mo ∧ Mo < 5.2e11 := by
  intro Mb Mo
  have h1 := eq35 Mb 0.79 (by norm_num)
  have h2 := eq37 Mb 0.79 6.6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := er1_ratio
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  have hq : 0 < √(2:ℝ) := by linarith
  have e : Mb / √2 * (F (6.6 / 0.79) - F 1) = Mb * ((F (6.6 / 0.79) - F 1) / √2) := by
    field_simp
  simp only [Mo, h1, h2, e, Mb]
  constructor <;> nlinarith

theorem er1_paper_arith : (3.92:ℝ) * 1.3e11 = 5.096e11 ∧ (3.92:ℝ) * 1.04e11 = 4.0768e11 := by
  norm_num

/-- JWST-ER1 turn-off density at z = 0 (Eq. (32), cgs): `ρ_t ≈ 3.55e-22 g cm⁻³`
(paper: 352e-24, within 1%; M_⊙ = 1.989e33 g, kpc = 3.0857e21 cm). -/
theorem er1_rho_t :
    3.5e-22 < (1.3e11 * 1.989e33) / (16 * π * (0.79 * 3.0857e21) ^ 3) ∧
    (1.3e11 * 1.989e33) / (16 * π * (0.79 * 3.0857e21) ^ 3) < 3.6e-22 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ### Reticulum II, Eqs. (38)–(39) (cgs; M_⊙ = 1.989e33 g, pc = 3.0857e18 cm)

**Eq. (38)**: `M_b/(16π r_a³) = 1.52e-22 g cm⁻³` with `M_b = 2.4e3 M_⊙` gives
`r_a ∈ (2.70, 2.85) pc`, not the printed `r_a = 1.28 pc`. -/
theorem ret2_ra :
    (2.7 * 3.0857e18) ^ 3 < (2.4e3 * 1.989e33) / (16 * π * 1.52e-22) ∧
    (2.4e3 * 1.989e33) / (16 * π * 1.52e-22) < (2.85 * 3.0857e18 : ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- The printed `r_a = 1.28 pc` corresponds to `ρ_t ≈ 1.54e-21`, ten times the stated 1.52e-22. -/
theorem ret2_paper_ra_density :
    1.5e-21 < (2.4e3 * 1.989e33) / (16 * π * (1.28 * 3.0857e18) ^ 3) ∧
    (2.4e3 * 1.989e33) / (16 * π * (1.28 * 3.0857e18) ^ 3) < (1.6e-21 : ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- **Eq. (39) with the paper's `r_a = 1.28 pc`** (`r_½ = 55 pc`): `M_o/M_b ∈ (26.3, 26.7)`,
reproducing the printed 26.5 — so the paper did use 1.28 pc downstream. -/
theorem ret2_paper_ratio :
    26.3 < (F (55 / 1.28) - F 1) / √2 ∧ (F (55 / 1.28) - F 1) / √2 < 26.7 := by
  have hU : (0:ℝ) < 55 / 1.28 := by norm_num
  rw [F_diff_eq _ 4 hU (by norm_num)]
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  have s1 : (6.5550:ℝ) < √(55 / 1.28) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √(55 / 1.28 : ℝ) < 6.5551 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have t1 : (6.6308:ℝ) < √(1 + 55 / 1.28) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have t2 : √(1 + 55 / 1.28 : ℝ) < 6.6309 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := √(55 / 1.28 : ℝ)
  set t := √(1 + 55 / 1.28 : ℝ)
  set q := √(2:ℝ)
  have st1 : 6.5550 * 6.6308 < s * t := mul_lt_mul'' s1 t1 (by norm_num) (by norm_num)
  have st2 : s * t < 6.5551 * 6.6309 := mul_lt_mul'' s2 t2 (by linarith) (by linarith)
  have tpos : 0 < t := by linarith
  have d1 : 0.98855 < s / t := by rw [lt_div_iff₀ tpos]; nlinarith
  have d2 : s / t < 0.9886 := by rw [div_lt_iff₀ tpos]; nlinarith
  have ypos : 0 < (s + t) / (4 * (1 + q)) := by apply div_pos <;> linarith
  have y1 : (s + t) / (4 * (1 + q)) < 1.36547 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have yi : ((s + t) / (4 * (1 + q)))⁻¹ < 0.7324 := by
    rw [inv_div, div_lt_iff₀ (by linarith)]; nlinarith
  have l1 := Real.log_le_sub_one_of_pos ypos
  have l2 := Real.one_sub_inv_le_log_of_pos ypos
  have L4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  rw [L4]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- **Eq. (39) with the correct `r_a`** (any `r_a ≥ 2.7` pc, `r_½ = 55` pc):
`M_o(r_a..r_½) ≤ 14 M_b`, so the total CCC apparent mass is `< 14.25 M_b`, versus
`M_dyn/M_b ≈ 5.6e5/2.4e3 ≈ 233` (≥ 133 at the −1σ value 3.2e5). -/
theorem ret2_correct_upper (Mb ra : ℝ) (hMb : 0 < Mb) (hra : 2.7 ≤ ra) (hra' : ra ≤ 55) :
    ∫ r in ra..55, 4 * π * r ^ 2 * rhoO Mb ra r ≤ 14 * Mb := by
  have hra0 : 0 < ra := by linarith
  refine (eq37_upper Mb ra 55 hMb hra0 hra').trans ?_
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  have h55 : 55 / ra ≤ 55 / 2.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hra
  have hq : 0 < √(2:ℝ) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hq]
  have : 0 ≤ Mb * (55 / 2.7 - 55 / ra) := by
    apply mul_nonneg hMb.le; linarith
  nlinarith

theorem ret2_mass_ratio : (233:ℝ) < 5.6e5 / 2.4e3 ∧ (133:ℝ) < 3.2e5 / 2.4e3 := by norm_num

end GuptaCCC

#print axioms GuptaCCC.eq5_solves_eq4
#print axioms GuptaCCC.eq3_of_eq2_eq4
#print axioms GuptaCCC.addot_over_a
#print axioms GuptaCCC.eq8
#print axioms GuptaCCC.eq9_correct
#print axioms GuptaCCC.eq9_printed_exponent_wrong
#print axioms GuptaCCC.eq12
#print axioms GuptaCCC.eq14
#print axioms GuptaCCC.eq13_sqrt_form
#print axioms GuptaCCC.eq13_sqrt_form_fails_for_pos_alpha
#print axioms GuptaCCC.eq14_nonneg_iff
#print axioms GuptaCCC.sec3_omegas
#print axioms GuptaCCC.sec3_crit_ratio
#print axioms GuptaCCC.eq20_Hx_ratio
#print axioms GuptaCCC.eq20_at_X08
#print axioms GuptaCCC.eq21_coeff
#print axioms GuptaCCC.eq17_slope
#print axioms GuptaCCC.eq23
#print axioms GuptaCCC.g_eq_paper
#print axioms GuptaCCC.hasDerivAt_F
#print axioms GuptaCCC.g_le_one
#print axioms GuptaCCC.eq32
#print axioms GuptaCCC.eq33
#print axioms GuptaCCC.eq34
#print axioms GuptaCCC.shellB
#print axioms GuptaCCC.enclosedB
#print axioms GuptaCCC.eq35
#print axioms GuptaCCC.eq36
#print axioms GuptaCCC.eq36_num
#print axioms GuptaCCC.shellO
#print axioms GuptaCCC.integrable_shell
#print axioms GuptaCCC.eq37
#print axioms GuptaCCC.eq37_upper
#print axioms GuptaCCC.sqrt2_bounds
#print axioms GuptaCCC.F_one
#print axioms GuptaCCC.F_diff_eq
#print axioms GuptaCCC.er1_ratio
#print axioms GuptaCCC.er1_total
#print axioms GuptaCCC.er1_paper_arith
#print axioms GuptaCCC.er1_rho_t
#print axioms GuptaCCC.ret2_ra
#print axioms GuptaCCC.ret2_paper_ra_density
#print axioms GuptaCCC.ret2_paper_ratio
#print axioms GuptaCCC.ret2_correct_upper
#print axioms GuptaCCC.ret2_mass_ratio
