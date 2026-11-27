/-
  Kernel check of the derivations in verification/bigbang_mirror/HYPOTHESES.md
  ("the big bang as the time-reverse of black-hole state counting").

  Scope: each theorem checks that a stated formula FOLLOWS from the stated assumptions
  (flat FRW, power-law expansion, Friedmann equations, the standard inflation formulas).
  Nothing here checks the physical assumptions, and nothing here proves a statement about
  the real universe.
-/
import Mathlib

open Real

namespace BigBang

/-! ### B1. Flat FRW with `a(t) = t^p`: Hubble rate, light cone of the big-bang point -/

/-- `H = ȧ/a = p/t`. -/
theorem hubble_power_law (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ p) (p / t * t ^ p) t := by
  have h := hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
  refine h.congr_deriv ?_
  rw [rpow_sub_one ht.ne']; field_simp

/-- Comoving radius of the light cone from `t = 0`: `r(t) = t^(1-p)/(1-p)` satisfies `r' = 1/a`. -/
theorem comoving_horizon (p t : ℝ) (ht : 0 < t) (hp : p < 1) :
    HasDerivAt (fun s : ℝ => s ^ (1 - p) / (1 - p)) (1 / t ^ p) t := by
  have h := (hasDerivAt_rpow_const (p := 1 - p) (Or.inl ht.ne')).div_const (1 - p)
  refine h.congr_deriv ?_
  have h1 : (1 - p) ≠ 0 := by linarith
  rw [show (1 - p - 1) = -p by ring, rpow_neg ht.le]; field_simp

/-- Areal radius of that cone: `ϱ = a r = t/(1-p)`. -/
theorem cone_radius (p t : ℝ) (ht : 0 < t) :
    t ^ p * (t ^ (1 - p) / (1 - p)) = t / (1 - p) := by
  rw [← mul_div_assoc, ← rpow_add ht]; simp

/-- `ϱ · H = p/(1-p)`: the cone is marginally anti-trapped iff `p = 1/2` (radiation),
anti-trapped iff `p > 1/2`, normal iff `p < 1/2`. -/
theorem cone_times_hubble (p t : ℝ) (ht : 0 < t) (hp : p < 1) :
    t / (1 - p) * (p / t) = p / (1 - p) := by
  have : (1 - p) ≠ 0 := by linarith
  field_simp

theorem marginal_iff_radiation (p : ℝ) (hp : p < 1) : p / (1 - p) = 1 ↔ p = 1 / 2 := by
  have : (0:ℝ) < 1 - p := by linarith
  rw [div_eq_one_iff_eq this.ne']; constructor <;> intro h <;> linarith

theorem antitrapped_iff (p : ℝ) (hp : p < 1) : 1 < p / (1 - p) ↔ 1 / 2 < p := by
  have : (0:ℝ) < 1 - p := by linarith
  rw [lt_div_iff₀ this]; constructor <;> intro h <;> linarith

/-- Power law from the equation of state: `ρ ∝ a^{-3(1+w)} = t^{-3p(1+w)}` and `H² ∝ t^{-2}`
match iff `p = 2/(3(1+w))`. Radiation `w = 1/3` gives `p = 1/2`; dust `w = 0` gives `p = 2/3`. -/
theorem p_of_w (p w : ℝ) (hw : 1 + w ≠ 0) : -3 * p * (1 + w) = -2 ↔ p = 2 / (3 * (1 + w)) := by
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

theorem p_radiation : (2 : ℝ) / (3 * (1 + 1 / 3)) = 1 / 2 := by norm_num
theorem p_dust : (2 : ℝ) / (3 * (1 + 0)) = 2 / 3 := by norm_num

/-! ### B2. Null expansions of a round sphere in FRW
`R(t) = a(t) r(t)` along a radial null ray, `r' = σ/a` with `σ = +1` (outgoing) or `−1` (ingoing).
Then `R' = H R + σ`. The ingoing expansion vanishes exactly at `R = 1/H` (apparent horizon) and
both are positive for `R > 1/H` (anti-trapped). -/
theorem sphere_expansion (a r : ℝ → ℝ) (a' σ t : ℝ) (ha : a t ≠ 0)
    (hda : HasDerivAt a a' t) (hdr : HasDerivAt r (σ / a t) t) :
    HasDerivAt (fun s => a s * r s) (a' / a t * (a t * r t) + σ) t := by
  refine (hda.mul hdr).congr_deriv ?_
  field_simp

theorem apparent_horizon (H R : ℝ) (hH : 0 < H) : H * R + (-1) = 0 ↔ R = 1 / H := by
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

theorem antitrapped_beyond (H R : ℝ) (hH : 0 < H) (hR : 1 / H < R) :
    0 < H * R + (-1) ∧ 0 < H * R + 1 := by
  have : 1 < H * R := by
    have := mul_lt_mul_of_pos_left hR hH
    rwa [mul_one_div_cancel hH.ne'] at this
  constructor <;> linarith

/-! ### B3. The past light cone of the apparent-horizon sphere
Radiation (`a = √t`): the apparent horizon has comoving radius `(2t)/√t = 2√t`, exactly the
comoving distance `2√t − 2√0` back to `t = 0`: the past cone closes AT the big bang.
Dust (`a = t^{2/3}`, with `x = t^{1/3}`): comoving radius `(3t/2)/t^{2/3} = (3/2) x`, and
`3x − 3x₁ = (3/2)x` gives `x₁ = x/2`, i.e. a regular tip at `t₁ = t/8`. -/
theorem radiation_cone_closes_at_bang (t : ℝ) (ht : 0 < t) :
    2 * t / sqrt t = 2 * sqrt t - 2 * sqrt 0 := by
  have hs : 0 < sqrt t := sqrt_pos.mpr ht
  have : sqrt t * sqrt t = t := mul_self_sqrt ht.le
  rw [sqrt_zero]; field_simp; nlinarith

theorem dust_tip (x x₁ : ℝ) (hx : x ≠ 0) (h : 3 * x - 3 * x₁ = (3 / 2 * x ^ 3) / x ^ 2) :
    x₁ = x / 2 ∧ x₁ ^ 3 = x ^ 3 / 8 := by
  have h1 : (3 / 2 * x ^ 3) / x ^ 2 = 3 / 2 * x := by field_simp
  have : x₁ = x / 2 := by rw [h1] at h; linarith
  exact ⟨this, by rw [this]; ring⟩

/-! ### B4. The clock–area inequality survives in FRW (capped cone)
Cone from `t = 0`, cap at `ϱ = ε ϱ_S` (i.e. `t_ε = ε t`), affine parameter `λ = t^{1+p}/(1+p)`,
normalised by the slope `dϱ/dλ = t_ε^{-p}/(1-p)` at the cap, as in arXiv:2611.34924 Eq. (3.27).
The clock reads `u* = t ε^{-p}(1 − ε^{1+p}) / ((1-p)(1+p))`, to compare with `(1−ε) ϱ_S = (1−ε) t/(1−p)`.
`u* ≥ (1−ε)ϱ_S` reduces to `ε^{-p} + p ε ≥ 1 + p` (weighted AM–GM). -/
theorem clock_amgm (ε p : ℝ) (hε : 0 < ε) (hp : 0 ≤ p) : 1 + p ≤ ε ^ (-p) + p * ε := by
  have h1p : (0:ℝ) < 1 + p := by linarith
  have key := geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + p)) (w₂ := p / (1 + p))
    (p₁ := ε ^ (-p)) (p₂ := ε) (by positivity) (by positivity) (rpow_nonneg hε.le _) hε.le
    (by field_simp)
  have hprod : (ε ^ (-p)) ^ (1 / (1 + p)) * ε ^ (p / (1 + p)) = 1 := by
    rw [← rpow_mul hε.le, ← rpow_add hε]
    have : -p * (1 / (1 + p)) + p / (1 + p) = 0 := by field_simp; ring
    rw [this, rpow_zero]
  rw [hprod] at key
  have := mul_le_mul_of_nonneg_left key h1p.le
  have e : (1 + p) * (1 / (1 + p) * ε ^ (-p) + p / (1 + p) * ε) = ε ^ (-p) + p * ε := by
    field_simp
  linarith

theorem clock_bound_frw (t ε p : ℝ) (ht : 0 < t) (hε : 0 < ε) (hp : 0 ≤ p)
    (hp1 : p < 1) :
    (1 - ε) * (t / (1 - p)) ≤ t * (ε ^ (-p) * (1 - ε ^ (1 + p))) / ((1 - p) * (1 + p)) := by
  have h1 : (0:ℝ) < 1 - p := by linarith
  have h2 : (0:ℝ) < 1 + p := by linarith
  have hprod : ε ^ (-p) * ε ^ (1 + p) = ε := by
    rw [← rpow_add hε]; simp
  have key := clock_amgm ε p hε hp
  rw [show (1 - ε) * (t / (1 - p)) = (1 - ε) * t / (1 - p) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 - ε) * (1 + p) ≤ ε ^ (-p) * (1 - ε ^ (1 + p)) := by
    rw [mul_sub, hprod]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left this (mul_pos ht h1).le
  nlinarith [h3]

/-! ### B5. Friedmann equations: an area law and a Clausius relation for the apparent horizon
Assume `H² = (8πG/3) ρ` at all times and `ρ' = −3H(ρ+P)`. Then `H' = −4πG(ρ+P)`;
the entropy `S = π/(G H²)` of the apparent horizon (`A = 4π/H²`, `ħ = c = 1`) has
`S' = 8π²(ρ+P)/H³ ≥ 0` under the null energy condition; and with `T = H/2π`,
`T S' = A (ρ+P)`: heat flux through the horizon. -/
theorem hubble_dot (H ρ : ℝ → ℝ) (H' P G t : ℝ) (hH : H t ≠ 0)
    (hF : ∀ s, H s ^ 2 = 8 * π * G / 3 * ρ s)
    (hdH : HasDerivAt H H' t) (hdρ : HasDerivAt ρ (-3 * H t * (ρ t + P)) t) :
    H' = -4 * π * G * (ρ t + P) := by
  have h1 : HasDerivAt (fun s => H s ^ 2) (2 * H t * H') t := by
    have := hdH.mul hdH
    exact (this.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => by simp [pow_two]))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => H s ^ 2) (8 * π * G / 3 * (-3 * H t * (ρ t + P))) t := by
    have := hdρ.const_mul (8 * π * G / 3)
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hF)
  have := h1.unique h2
  have h3 : H t * (2 * H' + 8 * π * G * (ρ t + P)) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hH
  · linarith

theorem horizon_entropy_rate (H : ℝ → ℝ) (H' G ρP t : ℝ) (hH : H t ≠ 0) (hG : G ≠ 0)
    (hdH : HasDerivAt H H' t) (hH' : H' = -4 * π * G * ρP) :
    HasDerivAt (fun s => π / (G * H s ^ 2)) (8 * π ^ 2 * ρP / H t ^ 3) t := by
  have h1 : HasDerivAt (fun s => G * H s ^ 2) (G * (2 * H t * H')) t := by
    have := (hdH.pow 2).const_mul G; simpa [mul_comm, mul_assoc] using this
  have h2 := (hasDerivAt_const t π).div h1 (by positivity)
  refine h2.congr_deriv ?_
  rw [hH']; field_simp; ring

theorem horizon_area_law (H ρP : ℝ) (hH : 0 < H) (hNEC : 0 ≤ ρP) :
    0 ≤ 8 * π ^ 2 * ρP / H ^ 3 := by positivity

theorem horizon_clausius (H ρP : ℝ) (hH : 0 < H) :
    H / (2 * π) * (8 * π ^ 2 * ρP / H ^ 3) = 4 * π / H ^ 2 * ρP := by
  have := pi_pos; field_simp; ring

/-! ### B6. Room versus content
Entropy bound on the cone: `S_bound = π ϱ²/G = π t²/((1-p)² G)`.
Matter entropy inside: comoving entropy density times comoving volume, `∝ r³ ∝ t^{3(1-p)}`.
Ratio `∝ t^{3(1-p)} / t² = t^{1-3p}`: decreasing iff `p > 1/3` (i.e. `w < 1`). -/
theorem room_vs_content (p t : ℝ) (ht : 0 < t) : t ^ (3 * (1 - p)) / t ^ (2 : ℝ) = t ^ (1 - 3 * p) := by
  rw [← rpow_sub ht]; congr 1; ring

theorem ratio_decreasing_iff (p : ℝ) : 1 - 3 * p < 0 ↔ 1 / 3 < p := by
  constructor <;> intro h <;> linarith

/-- Stiff fluid `w = 1` gives `p = 1/3`, the borderline where the ratio is constant in time. -/
theorem p_stiff : (2 : ℝ) / (3 * (1 + 1)) = 1 / 3 := by norm_num

/-- Agreement with Bousso's exponent (hep-th/9905177, Sec. 4.1): with `p = 2/(3(1+γ))`,
`1 − 3p = (γ − 1)/(γ + 1)`. -/
theorem bousso_exponent (γ : ℝ) (h : 1 + γ ≠ 0) :
    1 - 3 * (2 / (3 * (1 + γ))) = (γ - 1) / (γ + 1) := by
  have : γ + 1 ≠ 0 := by rwa [add_comm] at h
  field_simp; ring

/-- Late-time limit with a cosmological constant: `H² → Λ/3` gives `S → 3π/(GΛ)`. -/
theorem de_sitter_entropy (G Λ H : ℝ) (hG : G ≠ 0) (hΛ : Λ ≠ 0) (h : H ^ 2 = Λ / 3) :
    π / (G * H ^ 2) = 3 * π / (G * Λ) := by
  rw [h]; field_simp

/-! ### B7. Inflationary perturbations in units of horizon entropy
Standard slow-roll formulas with `M² = 1/(8πG)` and `S = π/(G H²)`:
`Δ_ζ² = H²/(8π² ε M²) = 1/(ε S)`, `Δ_t² = 2H²/(π² M²) = 16/S`, `r = 16 ε`. -/
theorem scalar_power_entropy (H G ε : ℝ) (hH : H ≠ 0) (hG : G ≠ 0) (hε : ε ≠ 0) :
    H ^ 2 / (8 * π ^ 2 * ε * (1 / (8 * π * G))) = 1 / (ε * (π / (G * H ^ 2))) := by
  have := pi_pos; field_simp

theorem tensor_power_entropy (H G : ℝ) (hH : H ≠ 0) (hG : G ≠ 0) :
    2 * H ^ 2 / (π ^ 2 * (1 / (8 * π * G))) = 16 / (π / (G * H ^ 2)) := by
  have := pi_pos; field_simp; ring

theorem tensor_to_scalar (S ε : ℝ) (hS : S ≠ 0) (hε : ε ≠ 0) :
    (16 / S) / (1 / (ε * S)) = 16 * ε := by
  field_simp

end BigBang

#print axioms BigBang.hubble_power_law
#print axioms BigBang.comoving_horizon
#print axioms BigBang.cone_radius
#print axioms BigBang.cone_times_hubble
#print axioms BigBang.marginal_iff_radiation
#print axioms BigBang.antitrapped_iff
#print axioms BigBang.p_of_w
#print axioms BigBang.p_radiation
#print axioms BigBang.p_dust
#print axioms BigBang.sphere_expansion
#print axioms BigBang.apparent_horizon
#print axioms BigBang.antitrapped_beyond
#print axioms BigBang.radiation_cone_closes_at_bang
#print axioms BigBang.dust_tip
#print axioms BigBang.clock_amgm
#print axioms BigBang.clock_bound_frw
#print axioms BigBang.hubble_dot
#print axioms BigBang.horizon_entropy_rate
#print axioms BigBang.horizon_area_law
#print axioms BigBang.horizon_clausius
#print axioms BigBang.room_vs_content
#print axioms BigBang.ratio_decreasing_iff
#print axioms BigBang.p_stiff
#print axioms BigBang.bousso_exponent
#print axioms BigBang.de_sitter_entropy
#print axioms BigBang.scalar_power_entropy
#print axioms BigBang.tensor_power_entropy
#print axioms BigBang.tensor_to_scalar
