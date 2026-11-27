/-
  The Borde–Guth–Vilenkin theorem (arXiv:gr-qc/0110012), general form, kernel-checked.

  Setting: a coordinate chart, i.e. a real normed space `E` (any dimension) carrying
    * an affine connection  `Γ x : E →L E →L E`      (Γ(a,b)^μ = Γ^μ_{αβ} a^α b^β),
    * a covector field      `u x : E →L ℝ`           (the observers' 4-velocity, index down),
    * a curve `x(τ)` with velocity `v(τ)` obeying the geodesic equation `v' = −Γ(v,v)`.
  No homogeneity, no isotropy, no field equations, no energy condition.
  Signature (−,+,+,+):  γ = −u(v),  κ = −g(v,v) ∈ {0,1},
    H = (∇u)(v,v) / (γ² − κ),   (∇_a u)(b) = Du(a)(b) − u(Γ(a,b)).

  What is proved:
    * `gamma_deriv`      : dγ/dτ = −(∇u)(v,v) along any geodesic (any connection).
    * `metric_conserved` : g(v,v) is constant along a geodesic of a metric-compatible connection.
    * `reverse_cauchy_schwarz` : γ ≥ 1 for two future unit timelike vectors (Minkowski frame).
    * `bgv_null`, `bgv_timelike` : if H ≥ H₀ > 0 on [τᵢ, τ_f] then
          H₀ (τ_f − τᵢ) ≤ F(γ(τ_f)) − F(γ(τᵢ)) < F(γ(τ_f)),
        F(γ) = 1/γ (null), ½ log((γ+1)/(γ−1)) (timelike).
    * `bgv_null_integral`, `bgv_timelike_integral` : the averaged form of the paper,
          ∫ H dτ = F(γ(τ_f)) − F(γ(τᵢ)) < F(γ(τ_f)), for integrable H.
    * `bgv_null_incomplete`, `bgv_timelike_incomplete` : a geodesic defined for all past τ cannot
        have H ≥ H₀ > 0 throughout.
    * `bgv_null_incomplete_avg`, `bgv_timelike_incomplete_avg` : the paper's hypothesis. A geodesic
        defined for all past τ cannot have AVERAGE expansion rate ≥ H₀ > 0 over [τᵢ, τ_f] for
        arbitrarily early τᵢ.
  All statements are tensorial and local, so they hold chart by chart on a manifold; the
  manifold-level packaging is not formalised (Mathlib has no Levi-Civita connection yet).
-/
import Mathlib

open Real

namespace BGV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Geometry -/

/-- Along a geodesic, `γ = −u(v)` satisfies `dγ/dτ = −(∇u)(v,v)`. -/
theorem gamma_deriv (u : E → (E →L[ℝ] ℝ)) (Du : E →L[ℝ] (E →L[ℝ] ℝ))
    (Γ : E → (E →L[ℝ] E →L[ℝ] E)) (x v : ℝ → E) (τ : ℝ)
    (hx : HasDerivAt x (v τ) τ)
    (hv : HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hu : HasFDerivAt u Du (x τ)) :
    HasDerivAt (fun s => -(u (x s) (v s)))
      (-(Du (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ)))) τ := by
  have h1 : HasDerivAt (fun s => u (x s)) (Du (v τ)) τ := hu.comp_hasDerivAt τ hx
  have h2 := (h1.clm_apply hv).neg
  refine h2.congr_deriv ?_
  simp only [map_neg]; ring

/-- Product rule for a field of linear maps evaluated along a curve. -/
theorem clm_field_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : E → (E →L[ℝ] G)) (Dc : E →L[ℝ] (E →L[ℝ] G)) (x v : ℝ → E) (v' : E) (τ : ℝ)
    (hx : HasDerivAt x (v τ) τ) (hv : HasDerivAt v v' τ) (hc : HasFDerivAt c Dc (x τ)) :
    HasDerivAt (fun s => c (x s) (v s)) (Dc (v τ) (v τ) + c (x τ) v') τ := by
  have h1 : HasDerivAt (fun s => c (x s)) (Dc (v τ)) τ := hc.comp_hasDerivAt τ hx
  exact h1.clm_apply hv

/-- For a metric-compatible connection, `g(v,v)` is constant along a geodesic. -/
theorem metric_conserved (g : E → (E →L[ℝ] E →L[ℝ] ℝ)) (Dg : E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (Γ : E → (E →L[ℝ] E →L[ℝ] E)) (x v : ℝ → E) (τ : ℝ)
    (hx : HasDerivAt x (v τ) τ)
    (hv : HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hg : HasFDerivAt g Dg (x τ))
    (hcompat : ∀ w a b, Dg w a b = g (x τ) (Γ (x τ) w a) b + g (x τ) a (Γ (x τ) w b)) :
    HasDerivAt (fun s => g (x s) (v s) (v s)) 0 τ := by
  have h2 := clm_field_deriv (G := E →L[ℝ] ℝ) g Dg x v _ τ hx hv hg
  have h3 := h2.clm_apply hv
  refine h3.congr_deriv ?_
  simp only [add_apply, map_neg, neg_apply, hcompat]
  ring

/-- Reverse Cauchy–Schwarz in an orthonormal frame: for future-directed unit timelike vectors
`(u₀, U)`, `(v₀, V)` of Minkowski space, `γ = u₀ v₀ − ⟪U,V⟫ ≥ 1`. -/
theorem reverse_cauchy_schwarz {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u₀ v₀ : ℝ) (U V : F) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1) :
    1 ≤ u₀ * v₀ - inner ℝ U V := by
  have hcs : inner ℝ U V ≤ ‖U‖ * ‖V‖ := real_inner_le_norm U V
  have ha := norm_nonneg U
  have hb := norm_nonneg V
  have hsq : (1 + ‖U‖ * ‖V‖) ^ 2 ≤ (u₀ * v₀) ^ 2 := by
    have e1 : u₀ ^ 2 = 1 + ‖U‖ ^ 2 := by linarith
    have e2 : v₀ ^ 2 = 1 + ‖V‖ ^ 2 := by linarith
    rw [mul_pow, e1, e2]; nlinarith [sq_nonneg (‖U‖ - ‖V‖)]
  have : 1 + ‖U‖ * ‖V‖ ≤ u₀ * v₀ :=
    le_of_sq_le_sq hsq (by positivity) |> id
  linarith

/-! ### Analysis -/

/-- Mean-value lower bound. -/
theorem mvt_lower (f f' : ℝ → ℝ) (a b c₀ : ℝ) (hab : a < b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hlb : ∀ t ∈ Set.Icc a b, c₀ ≤ f' t) :
    c₀ * (b - a) ≤ f b - f a := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  have h1 : f b - f a = f' c * (b - a) := by
    rw [hslope]; field_simp [sub_ne_zero.mpr hab.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hlb c ⟨hc.1.le, hc.2.le⟩) (by linarith)

/-- Null case: `F(γ) = 1/γ`, `dF/dτ = −γ'/γ² = H`. -/
theorem bgv_null (γ γ' : ℝ → ℝ) (τi τf H₀ : ℝ) (h : τi < τf)
    (hd : ∀ t ∈ Set.Icc τi τf, HasDerivAt γ (γ' t) t)
    (hpos : ∀ t ∈ Set.Icc τi τf, 0 < γ t)
    (hH : ∀ t ∈ Set.Icc τi τf, H₀ ≤ -γ' t / γ t ^ 2) :
    H₀ * (τf - τi) ≤ 1 / γ τf - 1 / γ τi ∧ H₀ * (τf - τi) < 1 / γ τf := by
  have key := mvt_lower (fun t => 1 / γ t) (fun t => -γ' t / γ t ^ 2) τi τf H₀ h
    (fun t ht => by
      have := (hasDerivAt_const t (1:ℝ)).div (hd t ht) (hpos t ht).ne'
      refine this.congr_deriv ?_
      simp) hH
  refine ⟨key, lt_of_le_of_lt key ?_⟩
  have : 0 < 1 / γ τi := one_div_pos.mpr (hpos τi ⟨le_rfl, h.le⟩)
  linarith

/-- The timelike function `F(γ) = ½ log((γ+1)/(γ−1))`. -/
noncomputable def Ft (γ : ℝ) : ℝ := 1 / 2 * log ((γ + 1) / (γ - 1))

theorem Ft_pos (γ : ℝ) (h : 1 < γ) : 0 < Ft γ := by
  unfold Ft
  have h1 : 0 < γ - 1 := by linarith
  have : 1 < (γ + 1) / (γ - 1) := by rw [lt_div_iff₀ h1]; linarith
  have := log_pos this
  positivity

theorem Ft_deriv (γ γ' : ℝ → ℝ) (t : ℝ) (hd : HasDerivAt γ (γ' t) t) (h : 1 < γ t) :
    HasDerivAt (fun s => Ft (γ s)) (-γ' t / (γ t ^ 2 - 1)) t := by
  have h1 : (γ t - 1) ≠ 0 := by linarith
  have h2 : (γ t + 1) ≠ 0 := by linarith
  have hq : HasDerivAt (fun s => (γ s + 1) / (γ s - 1))
      ((γ' t * (γ t - 1) - (γ t + 1) * γ' t) / (γ t - 1) ^ 2) t :=
    (hd.add_const 1).div (hd.sub_const 1) h1
  have hl := (hq.log (div_ne_zero h2 h1)).const_mul (1 / 2)
  unfold Ft
  refine hl.congr_deriv ?_
  have h3 : γ t ^ 2 - 1 ≠ 0 := by
    have : γ t ^ 2 - 1 = (γ t - 1) * (γ t + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp; ring

/-- Timelike case. -/
theorem bgv_timelike (γ γ' : ℝ → ℝ) (τi τf H₀ : ℝ) (h : τi < τf)
    (hd : ∀ t ∈ Set.Icc τi τf, HasDerivAt γ (γ' t) t)
    (hγ : ∀ t ∈ Set.Icc τi τf, 1 < γ t)
    (hH : ∀ t ∈ Set.Icc τi τf, H₀ ≤ -γ' t / (γ t ^ 2 - 1)) :
    H₀ * (τf - τi) ≤ Ft (γ τf) - Ft (γ τi) ∧ H₀ * (τf - τi) < Ft (γ τf) := by
  have key := mvt_lower (fun t => Ft (γ t)) (fun t => -γ' t / (γ t ^ 2 - 1)) τi τf H₀ h
    (fun t ht => Ft_deriv γ γ' t (hd t ht) (hγ t ht)) hH
  refine ⟨key, lt_of_le_of_lt key ?_⟩
  have := Ft_pos (γ τi) (hγ τi ⟨le_rfl, h.le⟩)
  linarith

/-! ### The averaged form, as in the paper: `∫ H dτ = F(γ_f) − F(γ_i) < F(γ_f)`
(needs `H` integrable along the geodesic; no pointwise lower bound on `H`). -/
theorem bgv_null_integral (γ γ' : ℝ → ℝ) (τi τf : ℝ) (h : τi ≤ τf)
    (hd : ∀ t ∈ Set.Icc τi τf, HasDerivAt γ (γ' t) t)
    (hpos : ∀ t ∈ Set.Icc τi τf, 0 < γ t)
    (hint : IntervalIntegrable (fun t => -γ' t / γ t ^ 2) MeasureTheory.volume τi τf) :
    ∫ t in τi..τf, -γ' t / γ t ^ 2 = 1 / γ τf - 1 / γ τi ∧
      ∫ t in τi..τf, -γ' t / γ t ^ 2 < 1 / γ τf := by
  have hF : ∀ t ∈ Set.uIcc τi τf, HasDerivAt (fun s => 1 / γ s) (-γ' t / γ t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    have := (hasDerivAt_const t (1:ℝ)).div (hd t ht) (hpos t ht).ne'
    refine this.congr_deriv ?_
    simp
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 < 1 / γ τi := one_div_pos.mpr (hpos τi ⟨le_rfl, h⟩)
  linarith

theorem bgv_timelike_integral (γ γ' : ℝ → ℝ) (τi τf : ℝ) (h : τi ≤ τf)
    (hd : ∀ t ∈ Set.Icc τi τf, HasDerivAt γ (γ' t) t)
    (hγ : ∀ t ∈ Set.Icc τi τf, 1 < γ t)
    (hint : IntervalIntegrable (fun t => -γ' t / (γ t ^ 2 - 1)) MeasureTheory.volume τi τf) :
    ∫ t in τi..τf, -γ' t / (γ t ^ 2 - 1) = Ft (γ τf) - Ft (γ τi) ∧
      ∫ t in τi..τf, -γ' t / (γ t ^ 2 - 1) < Ft (γ τf) := by
  have hF : ∀ t ∈ Set.uIcc τi τf, HasDerivAt (fun s => Ft (γ s)) (-γ' t / (γ t ^ 2 - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact Ft_deriv γ γ' t (hd t ht) (hγ t ht)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  refine ⟨e, ?_⟩
  rw [e]
  have := Ft_pos (γ τi) (hγ τi ⟨le_rfl, h⟩)
  linarith

/-! ### The theorem, assembled from the geometry -/

/-- BGV, null geodesics. A null geodesic defined for all `τ ≤ τ_f`, along which the observers'
covector field `u` gives `γ = −u(v) > 0`, cannot have `H = (∇u)(v,v)/γ² ≥ H₀ > 0` throughout. -/
theorem bgv_null_incomplete (u : E → (E →L[ℝ] ℝ)) (Du : ℝ → (E →L[ℝ] (E →L[ℝ] ℝ)))
    (Γ : E → (E →L[ℝ] E →L[ℝ] E)) (x v : ℝ → E) (τf H₀ : ℝ) (hH₀ : 0 < H₀)
    (hx : ∀ τ, HasDerivAt x (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hu : ∀ τ, HasFDerivAt u (Du τ) (x τ))
    (hγ : ∀ τ ≤ τf, 0 < -(u (x τ) (v τ))) :
    ∃ τ ≤ τf, (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / (-(u (x τ) (v τ))) ^ 2 < H₀ := by
  by_contra hcon
  push Not at hcon
  set γ : ℝ → ℝ := fun s => -(u (x s) (v s)) with hγdef
  set γ' : ℝ → ℝ := fun τ => -(Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) with hγ'def
  have hpf : 0 < 1 / γ τf := one_div_pos.mpr (hγ τf le_rfl)
  set τi := τf - (1 / γ τf / H₀ + 1) with hτi
  have hlt : τi < τf := by rw [hτi]; linarith [div_pos hpf hH₀]
  have := (bgv_null γ γ' τi τf H₀ hlt
    (fun t _ => gamma_deriv u (Du t) Γ x v t (hx t) (hv t) (hu t))
    (fun t ht => hγ t ht.2)
    (fun t ht => by
      have := hcon t ht.2
      simp only [hγdef, hγ'def]
      rw [neg_neg]; exact this)).2
  have e : H₀ * (τf - τi) = 1 / γ τf + H₀ := by rw [hτi]; field_simp; ring
  linarith

/-- BGV, timelike geodesics. A timelike geodesic defined for all `τ ≤ τ_f`, moving relative to the
observers (`γ > 1`), cannot have `H = (∇u)(v,v)/(γ² − 1) ≥ H₀ > 0` throughout. -/
theorem bgv_timelike_incomplete (u : E → (E →L[ℝ] ℝ)) (Du : ℝ → (E →L[ℝ] (E →L[ℝ] ℝ)))
    (Γ : E → (E →L[ℝ] E →L[ℝ] E)) (x v : ℝ → E) (τf H₀ : ℝ) (hH₀ : 0 < H₀)
    (hx : ∀ τ, HasDerivAt x (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hu : ∀ τ, HasFDerivAt u (Du τ) (x τ))
    (hγ : ∀ τ ≤ τf, 1 < -(u (x τ) (v τ))) :
    ∃ τ ≤ τf, (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / ((-(u (x τ) (v τ))) ^ 2 - 1) < H₀ := by
  by_contra hcon
  push Not at hcon
  set γ : ℝ → ℝ := fun s => -(u (x s) (v s)) with hγdef
  set γ' : ℝ → ℝ := fun τ => -(Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) with hγ'def
  have hpf : 0 < Ft (γ τf) := Ft_pos _ (hγ τf le_rfl)
  set τi := τf - (Ft (γ τf) / H₀ + 1) with hτi
  have hlt : τi < τf := by rw [hτi]; linarith [div_pos hpf hH₀]
  have := (bgv_timelike γ γ' τi τf H₀ hlt
    (fun t _ => gamma_deriv u (Du t) Γ x v t (hx t) (hv t) (hu t))
    (fun t ht => hγ t ht.2)
    (fun t ht => by
      have := hcon t ht.2
      simp only [hγdef, hγ'def]
      rw [neg_neg]; exact this)).2
  have e : H₀ * (τf - τi) = Ft (γ τf) + H₀ := by rw [hτi]; field_simp; ring
  linarith

/-! ### Incompleteness under the paper's own hypothesis: a positive AVERAGE expansion rate
`H_av(τᵢ, τ_f) = (τ_f − τᵢ)⁻¹ ∫ H dτ`. The theorems below say: along a geodesic defined for all
past `τ`, there is no `H₀ > 0` such that `H_av(τᵢ, τ_f) ≥ H₀` for arbitrarily early `τᵢ`.
Equivalently, the average expansion rate over `[τᵢ, τ_f]` has non-positive upper limit as
`τᵢ → −∞`. No pointwise bound on `H` is assumed; `H` may be negative on parts of the path. -/

/-- BGV, null geodesics, averaged hypothesis. -/
theorem bgv_null_incomplete_avg (u : E → (E →L[ℝ] ℝ)) (Du : ℝ → (E →L[ℝ] (E →L[ℝ] ℝ)))
    (Γ : E → (E →L[ℝ] E →L[ℝ] E)) (x v : ℝ → E) (τf : ℝ)
    (hx : ∀ τ, HasDerivAt x (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hu : ∀ τ, HasFDerivAt u (Du τ) (x τ))
    (hγ : ∀ τ ≤ τf, 0 < -(u (x τ) (v τ)))
    (hint : ∀ τi, IntervalIntegrable
      (fun τ => (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / (-(u (x τ) (v τ))) ^ 2)
      MeasureTheory.volume τi τf) :
    ¬ ∃ H₀ > 0, ∀ T, ∃ τi ≤ T, τi < τf ∧ H₀ * (τf - τi) ≤
      ∫ τ in τi..τf, (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / (-(u (x τ) (v τ))) ^ 2 := by
  rintro ⟨H₀, hH₀, hav⟩
  set γ : ℝ → ℝ := fun s => -(u (x s) (v s)) with hγdef
  set γ' : ℝ → ℝ := fun τ => -(Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) with hγ'def
  have hpf : 0 < 1 / γ τf := one_div_pos.mpr (hγ τf le_rfl)
  obtain ⟨τi, hτi, hlt, hle⟩ := hav (τf - (1 / γ τf / H₀ + 1))
  have hfun : (fun τ => (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / (-(u (x τ) (v τ))) ^ 2)
      = fun t => -γ' t / γ t ^ 2 := by
    funext t; simp only [hγdef, hγ'def]; rw [neg_neg]
  have hint' := hint τi
  rw [hfun] at hle hint'
  have hup := (bgv_null_integral γ γ' τi τf hlt.le
    (fun t _ => gamma_deriv u (Du t) Γ x v t (hx t) (hv t) (hu t))
    (fun t ht => hγ t ht.2) hint').2
  have h1 : 1 / γ τf / H₀ + 1 ≤ τf - τi := by linarith
  have h2 : H₀ * (1 / γ τf / H₀ + 1) ≤ H₀ * (τf - τi) := mul_le_mul_of_nonneg_left h1 hH₀.le
  have e : H₀ * (1 / γ τf / H₀ + 1) = 1 / γ τf + H₀ := by field_simp
  linarith

/-- BGV, timelike geodesics, averaged hypothesis. -/
theorem bgv_timelike_incomplete_avg (u : E → (E →L[ℝ] ℝ)) (Du : ℝ → (E →L[ℝ] (E →L[ℝ] ℝ)))
    (Γ : E → (E →L[ℝ] E →L[ℝ] E)) (x v : ℝ → E) (τf : ℝ)
    (hx : ∀ τ, HasDerivAt x (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hu : ∀ τ, HasFDerivAt u (Du τ) (x τ))
    (hγ : ∀ τ ≤ τf, 1 < -(u (x τ) (v τ)))
    (hint : ∀ τi, IntervalIntegrable
      (fun τ => (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / ((-(u (x τ) (v τ))) ^ 2 - 1))
      MeasureTheory.volume τi τf) :
    ¬ ∃ H₀ > 0, ∀ T, ∃ τi ≤ T, τi < τf ∧ H₀ * (τf - τi) ≤
      ∫ τ in τi..τf, (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / ((-(u (x τ) (v τ))) ^ 2 - 1) := by
  rintro ⟨H₀, hH₀, hav⟩
  set γ : ℝ → ℝ := fun s => -(u (x s) (v s)) with hγdef
  set γ' : ℝ → ℝ := fun τ => -(Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) with hγ'def
  have hpf : 0 < Ft (γ τf) := Ft_pos _ (hγ τf le_rfl)
  obtain ⟨τi, hτi, hlt, hle⟩ := hav (τf - (Ft (γ τf) / H₀ + 1))
  have hfun : (fun τ => (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / ((-(u (x τ) (v τ))) ^ 2 - 1))
      = fun t => -γ' t / (γ t ^ 2 - 1) := by
    funext t; simp only [hγdef, hγ'def]; rw [neg_neg]
  have hint' := hint τi
  rw [hfun] at hle hint'
  have hup := (bgv_timelike_integral γ γ' τi τf hlt.le
    (fun t _ => gamma_deriv u (Du t) Γ x v t (hx t) (hv t) (hu t))
    (fun t ht => hγ t ht.2) hint').2
  have h1 : Ft (γ τf) / H₀ + 1 ≤ τf - τi := by linarith
  have h2 : H₀ * (Ft (γ τf) / H₀ + 1) ≤ H₀ * (τf - τi) := mul_le_mul_of_nonneg_left h1 hH₀.le
  have e : H₀ * (Ft (γ τf) / H₀ + 1) = Ft (γ τf) + H₀ := by field_simp
  linarith

/-! ### Consistency with the homogeneous case
Flat FRW, `ds² = −dt² + a(t)² dx²`, comoving observers `u = −dt`. The non-zero connection
coefficients are `Γ^t_xx = a ȧ`, `Γ^x_tx = ȧ/a` (computed by hand, not in Lean), so
`(∇u)(v,v) = a ȧ (v^x)²` and `γ = v^t`. The normalisation `−(v^t)² + a²(v^x)² = −κ` gives
`a² (v^x)² = γ² − κ`, and the general `H` reduces to `ȧ/a`. -/
theorem frw_reduction (a a' vx γ κ : ℝ) (ha : a ≠ 0) (hne : γ ^ 2 - κ ≠ 0)
    (hnorm : a ^ 2 * vx ^ 2 = γ ^ 2 - κ) :
    a * a' * vx ^ 2 / (γ ^ 2 - κ) = a' / a := by
  rw [← hnorm] at hne ⊢
  have hvx : vx ≠ 0 := by
    intro h; apply hne; rw [h]; ring
  field_simp

end BGV

#print axioms BGV.gamma_deriv
#print axioms BGV.clm_field_deriv
#print axioms BGV.metric_conserved
#print axioms BGV.reverse_cauchy_schwarz
#print axioms BGV.mvt_lower
#print axioms BGV.bgv_null
#print axioms BGV.Ft_pos
#print axioms BGV.Ft_deriv
#print axioms BGV.bgv_timelike
#print axioms BGV.bgv_null_integral
#print axioms BGV.bgv_timelike_integral
#print axioms BGV.bgv_null_incomplete
#print axioms BGV.bgv_timelike_incomplete
#print axioms BGV.bgv_null_incomplete_avg
#print axioms BGV.bgv_timelike_incomplete_avg
#print axioms BGV.frw_reduction
