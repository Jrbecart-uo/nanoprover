/-
  "If the universe had no beginning, what must be true instead?"
  A map of the exits from the beginning theorems, for homogeneous (FRW) universes.

  Setting: scale factor `a(t) > 0`, Hubble rate `H = ȧ/a`, spatial curvature `k`
  (`k = 0` flat, `k < 0` open, `k > 0` closed), Friedmann equation
  `H² = (8πG/3) ρ − k/a²`, continuity `ρ̇ = −3H(ρ+P)`, acceleration `Ḣ = −4πG(ρ+P) + k/a²`.
  "No beginning" is past null completeness: a light ray traced backwards has unbounded affine
  length `∫ a dt`.

  Results:
    * `complete_of_bounded_below` : a universe whose size stays above a positive minimum has no
        beginning (bounces, static and "emergent" universes).
    * `hubble_dot_curved`        : `Ḣ = −4πG(ρ+P) + k/a²`.
    * `no_beginning_needs_Hdot_pos` : expanding now + no beginning ⇒ `Ḣ > 0` at some past time.
    * `exits` (main theorem)     : flat or open, expanding now, no beginning
                                   ⇒ `ρ + P < 0` at some past time (null energy condition violated).
    * `closed_bounce_*`          : the closed exit is real: `a = cosh t`, `k = 1` has no beginning
                                   and satisfies `ρ + P = 0` at all times.
    * `bounce_needs_sec_violation`, `no_bounce_with_ordinary_matter` : any bounce needs
                                   `ρ + 3P ≤ 0`; matter and radiation alone cannot bounce.
  Known physics (bounces in flat FRW need NEC violation; de Sitter in closed slicing is complete).
  The contribution is the kernel check and the packaging as a single classification.
-/
import Mathlib

open Real

namespace Exits

/-- Past null completeness: backward light rays have unbounded affine length. -/
def PastComplete (a : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∀ M : ℝ, ∃ t ≤ t₀, M ≤ ∫ s in t..t₀, a s

/-! ### Exit 0: never shrinking to zero -/
theorem complete_of_bounded_below (a : ℝ → ℝ) (t₀ amin : ℝ) (hmin : 0 < amin)
    (hcont : Continuous a) (hlb : ∀ t ≤ t₀, amin ≤ a t) : PastComplete a t₀ := by
  intro M
  refine ⟨t₀ - (|M| / amin + 1), by linarith [div_nonneg (abs_nonneg M) hmin.le], ?_⟩
  set t := t₀ - (|M| / amin + 1) with ht
  have htle : t ≤ t₀ := by rw [ht]; linarith [div_nonneg (abs_nonneg M) hmin.le]
  have h1 : ∫ _s in t..t₀, amin ≤ ∫ s in t..t₀, a s :=
    intervalIntegral.integral_mono_on htle (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) (fun x hx => hlb x hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (t₀ - t) * amin = |M| + amin := by rw [ht]; field_simp; ring
  have := le_abs_self M
  linarith

/-! ### The Friedmann equations with curvature -/
theorem hubble_dot_curved (a H ρ : ℝ → ℝ) (H' P G k t : ℝ) (ha : a t ≠ 0) (hH : H t ≠ 0)
    (hF : ∀ s, H s ^ 2 = 8 * π * G / 3 * ρ s - k / a s ^ 2)
    (hda : HasDerivAt a (H t * a t) t)
    (hdH : HasDerivAt H H' t) (hdρ : HasDerivAt ρ (-3 * H t * (ρ t + P)) t) :
    H' = -4 * π * G * (ρ t + P) + k / a t ^ 2 := by
  have h1 : HasDerivAt (fun s => H s ^ 2) (2 * H t * H') t := by
    have := hdH.mul hdH
    exact (this.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => by simp [pow_two]))).congr_deriv (by ring)
  have ha2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * (H t * a t)) t := by
    have := hda.mul hda
    exact (this.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => by simp [pow_two]))).congr_deriv (by ring)
  have hk : HasDerivAt (fun s => k / a s ^ 2) (-(k * (2 * a t * (H t * a t))) / (a t ^ 2) ^ 2) t := by
    have := (hasDerivAt_const t k).div ha2 (pow_ne_zero 2 ha)
    refine this.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s => H s ^ 2)
      (8 * π * G / 3 * (-3 * H t * (ρ t + P)) - -(k * (2 * a t * (H t * a t))) / (a t ^ 2) ^ 2) t := by
    have := (hdρ.const_mul (8 * π * G / 3)).sub hk
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hF)
  have huniq := h1.unique h2
  have e : -(k * (2 * a t * (H t * a t))) / (a t ^ 2) ^ 2 = -(2 * H t * (k / a t ^ 2)) := by
    field_simp
  rw [e] at huniq
  have h3 : H t * (2 * H' + 8 * π * G * (ρ t + P) - 2 * (k / a t ^ 2)) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hH
  · linarith

/-! ### The kinematic core: no beginning forces `Ḣ > 0` somewhere -/
theorem no_beginning_needs_Hdot_pos (a H H' : ℝ → ℝ) (t₀ : ℝ)
    (hpos : ∀ t, 0 < a t) (hcont : Continuous fun t => H t * a t)
    (hda : ∀ t, HasDerivAt a (H t * a t) t)
    (hdH : ∀ t, HasDerivAt H (H' t) t)
    (hexp : 0 < H t₀) (hcomplete : PastComplete a t₀) :
    ∃ t ≤ t₀, 0 < H' t := by
  by_contra hcon
  push Not at hcon
  -- H was at least as large in the past
  have hHmono : ∀ t ≤ t₀, H t₀ ≤ H t := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [h]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H H' h
        (fun x _ => (hdH x).continuousAt.continuousWithinAt) (fun x _ => hdH x)
      have h1 : H t₀ - H t = H' c * (t₀ - t) := by
        rw [hslope]; field_simp [sub_ne_zero.mpr h.ne']
      have h2 : H' c * (t₀ - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hcon c hc.2.le) (by linarith)
      linarith
  have hac : Continuous a := continuous_iff_continuousAt.mpr (fun x => (hda x).continuousAt)
  -- so every backward light ray is shorter than a(t₀)/H(t₀)
  have hbound : ∀ t ≤ t₀, ∫ s in t..t₀, a s ≤ a t₀ / H t₀ := by
    intro t ht
    have hftc : ∫ s in t..t₀, H s * a s = a t₀ - a t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hda x) (hcont.intervalIntegrable _ _)
    have hmono : ∫ s in t..t₀, H t₀ * a s ≤ ∫ s in t..t₀, H s * a s :=
      intervalIntegral.integral_mono_on ht ((continuous_const.mul hac).intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)
        (fun x hx => mul_le_mul_of_nonneg_right (hHmono x hx.2) (hpos x).le)
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    rw [le_div_iff₀ hexp]
    nlinarith [hpos t]
  obtain ⟨t, ht, hM⟩ := hcomplete (a t₀ / H t₀ + 1)
  linarith [hbound t ht]

/-! ### Main theorem: the exits -/
/-- A flat or open (`k ≤ 0`) FRW universe that obeys the acceleration equation
`Ḣ = −4πG(ρ+P) + k/a²`, is expanding now, and has no beginning, must violate the null energy
condition (`ρ + P < 0`) at some time in its past.
(`hubble_dot_curved` derives the acceleration equation from the Friedmann and continuity equations
wherever `H ≠ 0`; at a turning point `H = 0` it is an independent Einstein equation, so it is taken
as the hypothesis here.) -/
theorem exits (a H H' ρ P : ℝ → ℝ) (G k t₀ : ℝ) (hG : 0 < G) (hk : k ≤ 0)
    (hpos : ∀ t, 0 < a t) (hcont : Continuous fun t => H t * a t)
    (hda : ∀ t, HasDerivAt a (H t * a t) t)
    (hdH : ∀ t, HasDerivAt H (H' t) t)
    (hR : ∀ t, H' t = -4 * π * G * (ρ t + P t) + k / a t ^ 2)
    (hexp : 0 < H t₀) (hcomplete : PastComplete a t₀) :
    ∃ t ≤ t₀, ρ t + P t < 0 := by
  obtain ⟨t, ht, hH't⟩ := no_beginning_needs_Hdot_pos a H H' t₀ hpos hcont hda hdH hexp hcomplete
  refine ⟨t, ht, ?_⟩
  by_contra hnec
  push Not at hnec
  have h1 : k / a t ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
  have h2 : 0 ≤ 4 * π * G * (ρ t + P t) := by have := pi_pos; positivity
  rw [hR t] at hH't
  linarith

/-! ### The closed exit is real: de Sitter space in closed slicing
`a(t) = cosh t`, `k = 1` (units with `H_dS = 1`). It never shrinks below 1, so it has no
beginning; `H² + 1/a² = 1` is constant, so `ρ` is constant; and `Ḣ = 1/a² = k/a²`, so the
acceleration equation gives `ρ + P = 0`: the null energy condition holds (saturated). -/
theorem closed_bounce_complete (t₀ : ℝ) : PastComplete cosh t₀ :=
  complete_of_bounded_below cosh t₀ 1 one_pos continuous_cosh (fun t _ => one_le_cosh t)

theorem closed_bounce_friedmann (t : ℝ) : (sinh t / cosh t) ^ 2 + 1 / cosh t ^ 2 = 1 := by
  have h := cosh_sq t
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  field_simp; linarith

theorem closed_bounce_hubble_dot (t : ℝ) :
    HasDerivAt (fun s => sinh s / cosh s) (1 / cosh t ^ 2) t := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  have := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) hc
  refine this.congr_deriv ?_
  have h := cosh_sq t
  field_simp; linarith

/-- With `Ḣ = 1/a²` and `k = 1`, the acceleration equation forces `ρ + P = 0`. -/
theorem closed_bounce_nec (G ρP c : ℝ) (hG : 0 < G)
    (h : c = -4 * π * G * ρP + c) : ρP = 0 := by
  have hπ := pi_pos
  have : 4 * π * G * ρP = 0 := by linarith
  have h4 : 4 * π * G ≠ 0 := by positivity
  exact (mul_eq_zero.mp this).resolve_left h4

/-! ### The price of the closed exit
At a bounce `H = 0` and `Ḣ ≥ 0`. The Friedmann equation then gives `k/a² = (8πG/3) ρ`, and the
acceleration equation becomes `Ḣ = −(4πG/3)(ρ + 3P)`. So a bounce needs `ρ + 3P ≤ 0`: the strong
energy condition must fail there. Ordinary matter and radiation (`P ≥ 0`, `ρ > 0`) cannot do it. -/
theorem bounce_needs_sec_violation (G ρ P k a H' : ℝ) (hG : 0 < G)
    (hF : (0:ℝ) ^ 2 = 8 * π * G / 3 * ρ - k / a ^ 2)
    (hR : H' = -4 * π * G * (ρ + P) + k / a ^ 2) (hbounce : 0 ≤ H') :
    ρ + 3 * P ≤ 0 := by
  have hπ := pi_pos
  have hk : k / a ^ 2 = 8 * π * G / 3 * ρ := by linarith
  rw [hk] at hR
  have : H' = -(4 * π * G / 3) * (ρ + 3 * P) := by rw [hR]; ring
  have hpos : 0 < 4 * π * G / 3 := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hpos hc]

theorem no_bounce_with_ordinary_matter (G ρ P k a H' : ℝ) (hG : 0 < G) (hρ : 0 < ρ) (hP : 0 ≤ P)
    (hF : (0:ℝ) ^ 2 = 8 * π * G / 3 * ρ - k / a ^ 2)
    (hR : H' = -4 * π * G * (ρ + P) + k / a ^ 2) : H' < 0 := by
  by_contra hc
  push Not at hc
  have := bounce_needs_sec_violation G ρ P k a H' hG hF hR hc
  linarith

end Exits

#print axioms Exits.complete_of_bounded_below
#print axioms Exits.hubble_dot_curved
#print axioms Exits.no_beginning_needs_Hdot_pos
#print axioms Exits.exits
#print axioms Exits.closed_bounce_complete
#print axioms Exits.closed_bounce_friedmann
#print axioms Exits.closed_bounce_hubble_dot
#print axioms Exits.closed_bounce_nec
#print axioms Exits.bounce_needs_sec_violation
#print axioms Exits.no_bounce_with_ordinary_matter
