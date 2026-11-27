# If the universe had no beginning, what must be true instead?

2026-11-27. `Exits.lean` (10 theorems) and `Curvature.lean` (6 theorems): PASS under the REPL, every theorem prints
`[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide`.
Scope: homogeneous (FRW) universes obeying general relativity. Known physics; the contribution is the kernel check
and the packaging as one classification. Not expert-reviewed.

"No beginning" means past null completeness: a light ray traced backwards has unbounded affine length ∫a dt
(`PastComplete`).

## The map
A homogeneous universe that is expanding today and has no beginning must take one of these exits.

| Exit | What it requires | Kernel-checked | Does anything rule it out? |
|---|---|---|---|
| 1. Flat or open universe | **ρ + P < 0 at some past time**: the null energy condition fails (a bounce, an "emergent" start, or phantom matter) | `exits`, from `no_beginning_needs_Hdot_pos` | No known ordinary matter does this stably. No observation tests it directly. |
| 2. Closed universe | Positive spatial curvature, **and ρ + 3P ≤ 0 at the bounce**: the matter there must be accelerating, like vacuum energy | `closed_bounce_complete`, `closed_bounce_friedmann`, `closed_bounce_hubble_dot`, `closed_bounce_nec`, `bounce_needs_sec_violation` | Curvature is measured as consistent with zero to about ±0.002 (Planck 2018 with BAO; from memory, not re-read). A slightly closed universe is allowed. |
| 3. Outside the theorem | Not homogeneous, or general relativity fails (quantum gravity), or the "edge" is not a real end | not addressed here | Unknown. |

Supporting results:
- A universe whose size stays above a positive minimum has no beginning (`complete_of_bounded_below`). This is why
  bounces and static pasts are the candidates.
- The acceleration equation Ḣ = −4πG(ρ+P) + k/a² follows from the Friedmann and continuity equations wherever H ≠ 0
  (`hubble_dot_curved`). In `exits` it is taken as a hypothesis, because at a turning point H = 0 it is an independent
  Einstein equation.
- A universe containing only ordinary matter and radiation (ρ > 0, P ≥ 0) cannot bounce, whatever its curvature
  (`no_bounce_with_ordinary_matter`).
- The closed exit is real, not hypothetical: a = cosh t with k = 1 (de Sitter space in closed slicing) has no
  beginning and satisfies ρ + P = 0 at all times.

## Could the closed exit ever be seen? (`Curvature.lean`, `bb_numbers.txt`)
A closed universe keeps a trace of its shape: the curvature parameter |Ω_K| = 1/(aH)².
- **Exact along the bounce** (`omega_bounce`, `omega_efolds`): for the closed de Sitter bounce, after N e-folds of
  growth since the bounce, |Ω_K| = 1/(e^{2N} − 1).
- **Today** (`omega_rescale`): |Ω_K| = X/(e^{2N} − 1), where X = (a_end·H_end / a₀H₀)² carries the expansion history
  after inflation.
- **Detectability** (`detectable_efolds`): |Ω_K| ≥ ε today exactly when N ≤ ½ log(1 + X/ε).
- **Never exactly zero** (`never_zero`): no amount of inflation makes the curvature vanish.

Numbers, assuming constant H during inflation, instant reheating and entropy conservation (my modelling choices):

| inflation scale (tensor ratio r) | e-folds N* needed just to cover today's horizon | total N that leaves \|Ω_K\| = 0.004 | = 10⁻³ | = 10⁻⁴ |
|---|---|---|---|---|
| r = 0.036 | 61.4 | 64.1 | 64.8 | 66.0 |
| r = 0.01 | 61.0 | 63.8 | 64.5 | 65.6 |
| r = 0.001 | 60.5 | 63.2 | 63.9 | 65.1 |

Reading:
- The closed exit is visible only if inflation lasted **at most about 3 to 5 e-folds more than the bare minimum**:
  2.8 extra for the current 2σ limit of about 0.004, 3.5 for 10⁻³, 4.6 for 10⁻⁴. Ten extra e-folds leave 2×10⁻⁹.
- So a detection of negative Ω_K (positive curvature) would be strong support for the closed exit and for
  "just enough" inflation at once. A null result excludes nothing, at any precision.
- This is the same narrow window as the "just enough inflation" large-scale cutoff tested against Planck data in the
  separate cosmology notes (github.com/Jrbecart-uo/cosmology, section 9: allowed, not needed, under 1σ).
  The two signatures would have to appear together.
- Known in outline: curvature is diluted as e^{−2N}. The exact bounce formula and the detectability criterion are
  elementary. The current limit (±0.002, Planck 2018 with BAO) and the 10⁻³–10⁻⁴ future targets are quoted from
  memory and were not re-checked.

## What this says about the mystery
- **The beginning is not optional under ordinary assumptions.** Within homogeneous general relativity, with flat or
  open space and matter obeying the null energy condition, an expanding universe has a beginning. Avoiding it costs
  something specific: exotic matter (exit 1) or closed space filled with vacuum-like energy at the bounce (exit 2).
- **It sharpens the question; it does not answer it.** The theorems say which doors exist, not which one the universe
  took, and nothing about why the early universe was smooth.
- **Where data could bite.** Exit 2 needs positive curvature. A measurement establishing flat or open space to high
  precision would not close it (curvature could be unobservably small after inflation), so even this is weak.

## Limits
- Homogeneous and isotropic only. The general kinematic statement, without symmetry, is the BGV theorem (`BGV.md`).
- "Exit 1" is stated for k ≤ 0. For k > 0 the same argument does not force ρ + P < 0, which is exactly exit 2.
- Smoothness assumptions: a, H differentiable for all t, ȧ continuous.
- Related formal work by others (not built here): bounce and singularity results in the Lean projects lightlike,
  physlib and ProjectAinos, found in the prior-art search of 2026-11-27. Whether any of them states this classification
  was not checked.
