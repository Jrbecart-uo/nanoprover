/-
  Kernel check of the derivations in verification/lce_proposal/PROPOSAL.md
  ("local capacity = entropy" fluctuation rule for holographic screens).

  Scope: these theorems check that each stated consequence FOLLOWS from the stated
  assumptions. They do not and cannot check the assumptions themselves (that is physics).
-/
import Mathlib

open Real

namespace LCE

/-! ### T0. The algebraic step in Jacobson's derivation of the Einstein equation
A symmetric tensor that vanishes on every null vector of the Minkowski metric
`η = diag(-1,1,1,1)` is a multiple of `η`. (Jacobson 1995 applies this to
`S = T - (ħ η_s / 2π) R`, pointwise, in a local inertial frame.) -/
def mink (i j : Fin 4) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

theorem null_cone_lemma (S : Fin 4 → Fin 4 → ℝ) (hsym : ∀ i j, S i j = S j i)
    (hnull : ∀ k : Fin 4 → ℝ, (∑ i, ∑ j, mink i j * k i * k j = 0) →
      ∑ i, ∑ j, S i j * k i * k j = 0) :
    ∃ f : ℝ, ∀ i j, S i j = f * mink i j := by
  have e1p := hnull ![1, 1, 0, 0] (by simp [Fin.sum_univ_four, mink])
  have e1m := hnull ![1, -1, 0, 0] (by simp [Fin.sum_univ_four, mink])
  have e2p := hnull ![1, 0, 1, 0] (by simp [Fin.sum_univ_four, mink])
  have e2m := hnull ![1, 0, -1, 0] (by simp [Fin.sum_univ_four, mink])
  have e3p := hnull ![1, 0, 0, 1] (by simp [Fin.sum_univ_four, mink])
  have e3m := hnull ![1, 0, 0, -1] (by simp [Fin.sum_univ_four, mink])
  have e12 := hnull ![5, 3, 4, 0] (by simp [Fin.sum_univ_four, mink]; norm_num)
  have e13 := hnull ![5, 3, 0, 4] (by simp [Fin.sum_univ_four, mink]; norm_num)
  have e23 := hnull ![5, 0, 3, 4] (by simp [Fin.sum_univ_four, mink]; norm_num)
  simp [Fin.sum_univ_four] at e1p e1m e2p e2m e3p e3m e12 e13 e23
  have h01 := hsym 0 1; have h02 := hsym 0 2; have h03 := hsym 0 3
  have h12 := hsym 1 2; have h13 := hsym 1 3; have h23 := hsym 2 3
  refine ⟨-S 0 0, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mink] <;> linarith

/-- With `η_s = 1/(4 l_p²)` and `l_p² = ħ G / c³`, Jacobson's coupling `2π/(ħ η_s)` is `8πG/c³`
(the Einstein constant, in units where the stress tensor carries the remaining factor of `c`). -/
theorem jacobson_constant (ħ G c lp : ℝ) (hħ : 0 < ħ) (hG : 0 < G) (hc : 0 < c)
    (hlp : lp ^ 2 = ħ * G / c ^ 3) :
    2 * π / (ħ * (1 / (4 * lp ^ 2))) = 8 * π * G / c ^ 3 := by
  rw [hlp]; field_simp; ring

/-! ### T1. Patch-wise capacity = entropy forces disjoint patches to be uncorrelated
`Var(K_a + K_b) = Var K_a + Var K_b + 2 Cov`. If the variance equals the mean on `a`, on `b`
and on `a ∪ b`, and the mean is additive, then the covariance is zero. -/
theorem lce_uncorrelated (Sa Sb Sab Va Vb Vab cov : ℝ)
    (hadd : Sab = Sa + Sb) (hvar : Vab = Va + Vb + 2 * cov)
    (ha : Va = Sa) (hb : Vb = Sb) (hab : Vab = Sab) : cov = 0 := by
  linarith

/-! ### T2. Length jitter of a patch of area `a` at distance `L`
`S_a = a/(4 l²)`, `Var K_a = S_a`, relative area fluctuation `√Var/S`, radial reading
`δL = (L/2)·δA/A`. Result: `δL = l L / √a`, i.e. strain `δL/L = l/√a`, independent of `L`. -/
theorem lce_jitter (l L a : ℝ) (hl : 0 < l) (ha : 0 < a) :
    L / 2 * (sqrt (a / (4 * l ^ 2)) / (a / (4 * l ^ 2))) = l * L / sqrt a := by
  have hs : 0 < sqrt a := sqrt_pos.mpr ha
  have h4 : sqrt (4 * l ^ 2) = 2 * l := by
    rw [show (4 : ℝ) * l ^ 2 = (2 * l) ^ 2 by ring]; exact sqrt_sq (by positivity)
  rw [sqrt_div ha.le, h4]
  have hsa : sqrt a ^ 2 = a := sq_sqrt ha.le
  field_simp
  rw [hsa]; ring

/-- Same with a general capacity/entropy ratio `κ` per cell (`Var K = κ S`): `δL = √κ · l L/√a`. -/
theorem lce_jitter_kappa (l L a κ : ℝ) (hl : 0 < l) (ha : 0 < a) (hκ : 0 ≤ κ) :
    L / 2 * (sqrt (κ * (a / (4 * l ^ 2))) / (a / (4 * l ^ 2))) = sqrt κ * (l * L / sqrt a) := by
  rw [sqrt_mul hκ, ← lce_jitter l L a hl ha]; ring

/-! ### T3. Whole sphere: the breathing mode is Planckian
`a = 4πL²` gives `δL = l/(2√π)`, independent of `L`. -/
theorem lce_monopole (l L : ℝ) (hL : 0 < L) :
    l * L / sqrt (4 * π * L ^ 2) = l / (2 * sqrt π) := by
  have : sqrt (4 * π * L ^ 2) = 2 * sqrt π * L := by
    rw [show 4 * π * L ^ 2 = (2 * L) ^ 2 * π by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]; ring
  rw [this]
  have := sqrt_pos.mpr pi_pos
  field_simp

/-! ### T4. Diffraction-limited probe: the Ng–van Dam scale appears as a crossover
A probe of wavelength `λ` from distance `L` is localised transversally to the Fresnel area
`a = λ L`. Then `δL² = l² L/λ`, and `δL = λ` exactly when `λ³ = l² L`. -/
theorem lce_fresnel (l L lam : ℝ) (hl : 0 < l) (hL : 0 < L) (hlam : 0 < lam) :
    (l * L / sqrt (lam * L)) ^ 2 = l ^ 2 * L / lam := by
  rw [div_pow, sq_sqrt (by positivity)]; field_simp

theorem lce_crossover (l L lam : ℝ) (hl : 0 < l) (hL : 0 < L) (hlam : 0 < lam) :
    l * L / sqrt (lam * L) = lam ↔ lam ^ 3 = l ^ 2 * L := by
  have hpos : 0 < l * L / sqrt (lam * L) := by positivity
  have hsq := lce_fresnel l L lam hl hL hlam
  constructor
  · intro h
    rw [h] at hsq
    field_simp at hsq
    linarith
  · intro h
    have h2 : (l * L / sqrt (lam * L)) ^ 2 = lam ^ 2 := by
      rw [hsq, ← h]; field_simp
    have h3 : (l * L / sqrt (lam * L) - lam) * (l * L / sqrt (lam * L) + lam) = 0 := by
      ring_nf; ring_nf at h2; linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · linarith

/-! ### T5. What the Verlinde–Zurek scaling would mean for the modular variance
Read `δL² = l L/(4π)` as a breathing mode of the sphere `A = 4πL²`, `S = πL²/l²`, with the
same dictionary `δL²/L² = (1/4) Var K / S²`. Then `Var K = S² l/(π L)` and `(Var K)² = S³/π`:
the capacity is super-extensive, `Var K = S^{3/2}/√π`, not `S`. -/
theorem vz_capacity (l L V : ℝ) (hl : 0 < l) (hL : 0 < L)
    (h : l * L / (4 * π) / L ^ 2 = 1 / 4 * V / (π * L ^ 2 / l ^ 2) ^ 2) :
    V ^ 2 = (π * L ^ 2 / l ^ 2) ^ 3 / π := by
  have hπ := pi_pos
  have hV : V = π * L ^ 3 / l ^ 3 := by
    field_simp at h
    have : V * l ^ 3 = π * L ^ 3 := by nlinarith [h, pow_pos hl 3, pow_pos hL 3, mul_pos hl hL]
    field_simp; linarith
  rw [hV]; field_simp

/-! ### T6. No-go for "independent blocks" with the Verlinde–Zurek total
If the sphere total `δL_tot² = l L/(4π)` comes from independent identical blocks, the variance
of `K` is extensive over blocks: `V_a = V·(a/A)`, `S_a = S·(a/A)`. A beam of area `a` then sees
`δL_a² = δL_tot² · A/a = l L³ / a`. -/
theorem block_nogo (l L a V S : ℝ) (hL : 0 < L) (ha : 0 < a) (hS : 0 < S)
    (htot : L ^ 2 / 4 * (V / S ^ 2) = l * L / (4 * π)) :
    L ^ 2 / 4 * (V * (a / (4 * π * L ^ 2)) / (S * (a / (4 * π * L ^ 2))) ^ 2) = l * L ^ 3 / a := by
  have hπ := pi_pos
  have : V / S ^ 2 = l / (π * L) := by
    field_simp at htot ⊢; nlinarith [htot]
  have e : V * (a / (4 * π * L ^ 2)) / (S * (a / (4 * π * L ^ 2))) ^ 2
      = V / S ^ 2 * (4 * π * L ^ 2 / a) := by field_simp
  rw [e, this]; field_simp

/-! ### T7. Michelson: two uncorrelated arms add in quadrature -/
theorem michelson (l L₁ L₂ a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (l * L₁ / sqrt a₁) ^ 2 + (l * L₂ / sqrt a₂) ^ 2 = l ^ 2 * (L₁ ^ 2 / a₁ + L₂ ^ 2 / a₂) := by
  rw [div_pow, div_pow, sq_sqrt ha₁.le, sq_sqrt ha₂.le]; ring

/-! ### T8. H6 is realisable by independent two-level cells
A cell with modular gap `ε` has excited-state probability `p = 1/(1+e^ε)`,
`Var(-ln ρ) = ε² p(1-p) = ε² e^ε/(1+e^ε)²` and entropy `S = log(1+e^{-ε}) + ε/(1+e^ε)`.
Some gap `0 < ε < 4` makes them equal (intermediate value theorem; numerically ε ≈ 1.838). -/
theorem cell_exists : ∃ ε ∈ Set.Ioo (0 : ℝ) 4,
    ε ^ 2 * exp ε / (1 + exp ε) ^ 2 = log (1 + exp (-ε)) + ε / (1 + exp ε) := by
  let f : ℝ → ℝ := fun ε =>
    ε ^ 2 * exp ε / (1 + exp ε) ^ 2 - (log (1 + exp (-ε)) + ε / (1 + exp ε))
  have hc : Continuous f := by
    have h1 : Continuous fun x : ℝ => 1 + exp x := continuous_const.add continuous_exp
    have h2 : Continuous fun x : ℝ => 1 + exp (-x) :=
      continuous_const.add (continuous_exp.comp continuous_neg)
    refine Continuous.sub ?_ (Continuous.add ?_ ?_)
    · exact ((continuous_id.pow 2).mul continuous_exp).div (h1.pow 2) (fun x => by positivity)
    · exact h2.log (fun x => by positivity)
    · exact continuous_id.div h1 (fun x => by positivity)
  have h0 : f 0 < 0 := by
    have : 0 < log 2 := log_pos (by norm_num)
    simp only [f]; norm_num; linarith
  have h4 : 0 < f 4 := by
    have hx : 1 ≤ exp 4 := one_le_exp (by norm_num)
    have hx0 : (0 : ℝ) < exp 4 := exp_pos 4
    have hlog : log (1 + exp (-4)) ≤ (exp 4)⁻¹ := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + exp (-4) by positivity)
      rw [exp_neg] at this ⊢; linarith
    have key : (exp 4)⁻¹ + 4 / (1 + exp 4) < 4 ^ 2 * exp 4 / (1 + exp 4) ^ 2 := by
      rw [inv_eq_one_div, div_add_div _ _ hx0.ne' (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hx0 hx0, pow_pos hx0 3, pow_pos hx0 4]
    simp only [f]; linarith
  obtain ⟨ε, hε, he⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 4) hc.continuousOn ⟨h0, h4⟩
  exact ⟨ε, hε, by simpa [f, sub_eq_zero] using he⟩

/-! ### T9. A7 at first order, from the affine clock of arXiv:2611.34924 (Eqs. 3.27–3.28)
On a shear-free cone the clock along generator `y` reads `u(y) = ϱ(y)`, the patch average is
`ū = ∫ϱ² / ∫ϱ` and the patch area is `A = ∫ϱ²`. Write `ϱ = b(1 + ε x)` with patch means
`m₁ = ⟨x⟩`, `m₂ = ⟨x²⟩`. Then `ū/b = (1 + 2εm₁ + ε²m₂)/(1 + εm₁)`, `A/A₀ = 1 + 2εm₁ + ε²m₂`, and
`ū/b − 1 = ½ (A/A₀ − 1) + O(ε²)` with the explicit remainder below: the linear dictionary A7. -/
theorem a7_first_order (ε m₁ m₂ : ℝ) (h : 1 + ε * m₁ ≠ 0) :
    (1 + 2 * ε * m₁ + ε ^ 2 * m₂) / (1 + ε * m₁) - 1
      = 1 / 2 * ((1 + 2 * ε * m₁ + ε ^ 2 * m₂) - 1)
        + ε ^ 2 * (m₂ / 2 - m₁ ^ 2 - ε * m₁ * m₂ / 2) / (1 + ε * m₁) := by
  field_simp; ring

/-! ### T10. H6 against the corner commutator of arXiv:2611.34924
There `dA/(8πG)` is canonically conjugate to the local relative boost angle `γ`, so for a patch
`ΔA · Δγ ≥ 4π l²` (`l² = Għ`). H6 gives `ΔA = 4 l² √(a/4l²) = 2 l √a`; hence `Δγ ≥ 2π l/√a`,
which is `π/√S_a`. -/
theorem h6_delta_area (l a : ℝ) (hl : 0 < l) (ha : 0 ≤ a) :
    4 * l ^ 2 * sqrt (a / (4 * l ^ 2)) = 2 * l * sqrt a := by
  have h4 : sqrt (4 * l ^ 2) = 2 * l := by
    rw [show (4 : ℝ) * l ^ 2 = (2 * l) ^ 2 by ring]; exact sqrt_sq (by positivity)
  rw [sqrt_div ha, h4]; field_simp; ring

theorem h6_boost_uncertainty (l a dA dγ : ℝ) (hl : 0 < l) (ha : 0 < a)
    (hA : dA = 4 * l ^ 2 * sqrt (a / (4 * l ^ 2))) (hunc : 4 * π * l ^ 2 ≤ dA * dγ) :
    π / sqrt (a / (4 * l ^ 2)) ≤ dγ := by
  have hs : 0 < sqrt (a / (4 * l ^ 2)) := sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hs]
  rw [hA] at hunc
  have : 4 * l ^ 2 * π ≤ 4 * l ^ 2 * (dγ * sqrt (a / (4 * l ^ 2))) := by nlinarith [hunc]
  exact le_of_mul_le_mul_left this (by positivity)

/-! ### T11. Transverse correlations of the null energy on a null plane (model test of H6)
CFT stress-tensor two-point function: `⟨T_μν(x) T_ρσ(0)⟩ = C_T x^{-2d} [½(I_μρ I_νσ + I_μσ I_νρ) − η_μν η_ρσ/d]`,
`I_μν = η_μν − 2 x_μ x_ν/x²`. Contracting all four indices with a vector `k` gives
`(k·I·k)² − (k·k)²/d` with `k·I·k = k·k − 2(k·x)²/x²`. For null `k` this is `4 (k·x)⁴/x⁴`, and it
vanishes when `k·x = 0`. Two points of one null plane on different generators have separation
`x = c·k + y` with `y` transverse: then `k·x = 0` and `x² = y² ≠ 0` (`null_plane_sep`).
So `⟨T_kk T_kk⟩ = 0` between different generators: the correlator is a pure contact term. -/
theorem tt_null (kk kx xx d : ℝ) (hk : kk = 0) (hxx : xx ≠ 0) :
    (kk - 2 * kx ^ 2 / xx) ^ 2 - kk ^ 2 / d = 4 * kx ^ 4 / xx ^ 2 := by
  rw [hk]; field_simp; ring

theorem tt_null_vanishes (kk kx xx d : ℝ) (hk : kk = 0) (hkx : kx = 0) :
    (kk - 2 * kx ^ 2 / xx) ^ 2 - kk ^ 2 / d = 0 := by
  rw [hk, hkx]; simp

theorem null_plane_sep {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u) (k y : V) (c : ℝ) (hk : B k k = 0) (hky : B k y = 0) :
    B k (c • k + y) = 0 ∧ B (c • k + y) (c • k + y) = B y y := by
  have hyk : B y k = 0 := by rw [hsym]; exact hky
  constructor
  · simp [hk, hky]
  · simp [hk, hky, hyk]

/-! ### T12. Capacity = entropy on each generator (1+1 CFT)
For an interval in a 1+1 CFT, `log Tr ρⁿ = −(c/6)(n − 1/n) Λ` with `Λ = log(ℓ/ε)`.
`⟨K⟩ = −∂ₙ log Tr ρⁿ|₁` and `Var K = ∂ₙ² log Tr ρⁿ|₁`. Both equal `(c/3) Λ`. -/
theorem cft2_first (c Λ n : ℝ) (hn : n ≠ 0) :
    HasDerivAt (fun n : ℝ => -(c / 6) * (n - n⁻¹) * Λ) (-(c / 6) * (1 + (n ^ 2)⁻¹) * Λ) n := by
  have h := (((hasDerivAt_id n).sub (hasDerivAt_inv hn)).const_mul (-(c / 6))).mul_const Λ
  refine h.congr_deriv ?_
  ring

theorem cft2_second (c Λ n : ℝ) (hn : n ≠ 0) :
    HasDerivAt (fun n : ℝ => -(c / 6) * (1 + (n ^ 2)⁻¹) * Λ) (c / 3 * Λ / n ^ 3) n := by
  have h2 : HasDerivAt (fun n : ℝ => (n ^ 2)⁻¹) (-(2 * n) / (n ^ 2) ^ 2) n := by
    have := (hasDerivAt_pow 2 n).inv (pow_ne_zero 2 hn)
    refine this.congr_deriv ?_
    simp
  have h := (((hasDerivAt_const n (1 : ℝ)).add h2).const_mul (-(c / 6))).mul_const Λ
  refine h.congr_deriv ?_
  field_simp; ring

theorem cft2_capacity_eq_entropy (c Λ : ℝ) :
    -(-(c / 6) * (1 + ((1 : ℝ) ^ 2)⁻¹) * Λ) = c / 3 * Λ / (1 : ℝ) ^ 3 := by
  ring

/-! ### T13. No photon probe can beat the Fresnel bound
Under A8 the strain PSD is `2 (l²/a)(L/c)`. Diffraction forces `a ≥ λ L`, so the PSD is at most
`2 l²/(c λ)` whatever the arm length. -/
theorem fresnel_psd_bound (l L a lam c : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hc : 0 < c)
    (ha : lam * L ≤ a) : 2 * (l ^ 2 / a) * (L / c) ≤ 2 * l ^ 2 / (c * lam) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  rw [show 2 * (l ^ 2 / a) * (L / c) = 2 * l ^ 2 * L / (a * c) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 2 * l ^ 2 * c)]

end LCE

#print axioms LCE.null_cone_lemma
#print axioms LCE.jacobson_constant
#print axioms LCE.lce_uncorrelated
#print axioms LCE.lce_jitter
#print axioms LCE.lce_jitter_kappa
#print axioms LCE.lce_monopole
#print axioms LCE.lce_fresnel
#print axioms LCE.lce_crossover
#print axioms LCE.vz_capacity
#print axioms LCE.block_nogo
#print axioms LCE.michelson
#print axioms LCE.cell_exists
#print axioms LCE.a7_first_order
#print axioms LCE.h6_delta_area
#print axioms LCE.h6_boost_uncertainty
#print axioms LCE.tt_null
#print axioms LCE.tt_null_vanishes
#print axioms LCE.null_plane_sep
#print axioms LCE.cft2_first
#print axioms LCE.cft2_second
#print axioms LCE.cft2_capacity_eq_entropy
#print axioms LCE.fresnel_psd_bound
