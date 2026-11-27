# If the universe had no beginning, what must be true instead?

2026-11-27. `Exits.lean`: 10 theorems, PASS under the REPL, every theorem prints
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
