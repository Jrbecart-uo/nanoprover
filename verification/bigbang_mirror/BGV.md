# The Borde–Guth–Vilenkin theorem, kernel-checked

2026-11-27. `BGV.lean`: 16 theorems, PASS under the REPL (full `import Mathlib`, Lean v4.32.0-rc1); every theorem
prints `[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide`.
Source: Borde, Guth, Vilenkin, "Inflationary spacetimes are not past-complete", arXiv:gr-qc/0110012 (TeX read in full).

## The statement
Take any spacetime and any family of observers with 4-velocity field u. Follow a freely falling particle or a light
ray backwards. Let γ be its Lorentz factor relative to the observers and define the expansion rate it measures along
its path, H = (∇u)(v,v)/(γ² − κ), with κ = 1 for a particle and 0 for light. Then

    ∫ H dτ = F(γ_final) − F(γ_initial) < F(γ_final),    F = 1/γ (light),  ½ log((γ+1)/(γ−1)) (particle).

The right-hand side is a fixed finite number. So if the average of H is positive, the path has finite length into
the past: the spacetime is not past-complete. No homogeneity, no isotropy, no Einstein equations, no energy condition.

## What the kernel checked
| Step | Lean |
|---|---|
| dγ/dτ = −(∇u)(v,v) along any geodesic of any affine connection | `gamma_deriv` |
| g(v,v) is conserved along a geodesic of a metric-compatible connection (so κ is a constant) | `clm_field_deriv`, `metric_conserved` |
| γ ≥ 1 for two future unit timelike vectors (reverse Cauchy–Schwarz, orthonormal frame) | `reverse_cauchy_schwarz` |
| dF/dτ = H in the timelike case; F > 0 | `Ft_deriv`, `Ft_pos` |
| Averaged form, as in the paper: ∫H dτ = F(γ_f) − F(γ_i) < F(γ_f) | `bgv_null_integral`, `bgv_timelike_integral` |
| Pointwise form: H ≥ H₀ > 0 on [τ_i, τ_f] ⇒ H₀(τ_f − τ_i) < F(γ_f) | `mvt_lower`, `bgv_null`, `bgv_timelike` |
| **Incompleteness under the paper's hypothesis, from the geometry:** a geodesic defined for all past τ cannot have average expansion rate ≥ H₀ > 0 over [τ_i, τ_f] for arbitrarily early τ_i | `bgv_null_incomplete_avg`, `bgv_timelike_incomplete_avg` |
| The same with a pointwise bound H ≥ H₀ > 0 throughout | `bgv_null_incomplete`, `bgv_timelike_incomplete` |
| The general H reduces to ȧ/a in flat FRW | `frw_reduction` (Christoffel symbols computed by hand) |

## How it is set up, and its limits
- **Chart-level, coordinate-free.** The spacetime is represented in one chart as a real normed space E of any
  dimension, with the connection a field of bilinear maps Γ(x), the observers a covector field u(x), and the metric
  a field of bilinear forms g(x). All statements are tensorial and local, so they hold chart by chart on a manifold.
  The manifold-level packaging is not formalised: Mathlib has no Levi-Civita connection yet. A geodesic that leaves
  the chart is covered by applying the result piecewise, which is an argument, not a Lean proof.
- **Signature** (−,+,+,+) with γ = −u(v); the paper uses (+,−,−,−) with γ = u·v. Same quantity.
- **The observers need not be geodesic** for the inequality. The paper assumes a geodesic congruence because that is
  what makes H a Hubble rate (its Eq. 8); the mathematics only uses that the test path is a geodesic.
- **Integrability of H** is a hypothesis of the averaged form. The pointwise form needs none.
- **Comoving paths are excluded** (γ > 1 is assumed for particles), as in the paper.
- The averaged incompleteness theorems (added 2026-11-27) use the paper's condition: no H₀ > 0 with
  ∫H dτ ≥ H₀(τ_f − τ_i) for arbitrarily early τ_i. H may be negative on parts of the path.
- Public copy: https://github.com/Jrbecart-uo/bgv-lean (Apache-2.0), which also holds the exits, curvature and bounce files.

## What the theorem does not say (from the paper and its critics)
- Incompleteness means the geodesic reaches "the boundary of the inflating region", not necessarily a curvature
  singularity (paper, Sec. IV; Geshnizjani–Ling–Quintin, arXiv:2305.01676).
- It can be evaded if the averaged expansion condition fails for all past-directed geodesics
  (Aguirre–Gratton, astro-ph/0111191; Lesnefsky–Easson–Davies, arXiv:2207.00955). These three were read as
  abstracts only.

## Prior formalisations
A brief search found no machine-checked BGV theorem in Lean, Coq, Isabelle, HOL Light or Mizar.
A Lean 4 project with a Raychaudhuri equation and a Hawking-type bound exists (github.com/x-oai/ProjectAinos, seen
2026-11-27, not built or audited here). The search was short and partly rate-limited, so "first" is not claimed.
