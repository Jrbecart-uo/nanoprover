# The quantum door: two wave functions of the universe, compared

2026-11-30. `Quantum.lean`: 10 theorems, PASS under the REPL, every theorem prints
`[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide`. Numerics: `bb_numbers.py` / `bb_numbers.txt`.
Sources read from arXiv TeX unless marked. Not expert-reviewed.

**Where this sits.** The exits study (`EXITS.md`) ended at "quantum gravity decides". The only concrete quantum
models of the beginning with computable mathematics are the two "wave function of the universe" proposals:
Hartle–Hawking's no-boundary state and Vilenkin's tunnelling state. Both describe a closed universe appearing at
the minimum radius of the closed bounce of `EXITS.md`, with the contracting half replaced by quantum tunnelling
"from nothing". This note checks the shared calculation and compares what the two predict.
**It does not say which, if either, is right.**

## The model (kernel-checked)
Closed universe of radius a with vacuum energy V, H² = 8πGV/3. Wheeler–DeWitt equation ψ″ = U(a)ψ with
U(a) = (3π/2G)² a² (1 − H²a²).
- **Barrier** (`barrier_sign`): U > 0 exactly for a < 1/H, zero at a = 1/H, negative beyond.
- **The turning point is the bounce radius** (`turning_point_is_bounce_radius`): 1/H is the minimum of the classical
  closed solution a = cosh(Ht)/H. Tunnelling ends where the classical bounce universe begins.
- **Barrier action** (`action_deriv`, `action_deriv_eq_sqrtU`): S(a) = (π/2GH²)(1 − (1 − H²a²)^{3/2}) has S′ = √U.
- **WKB** (`wkb_identity`): (e^{±S})″ = (S′² ± S″)e^{±S}, so e^{±S} solves the equation up to a relative correction S″/U.
- **The exponent** (`action_total`, `exponent_is_entropy`): 2S(1/H) = π/(GH²) = 3/(8G²V).
  This is exactly the de Sitter horizon entropy S_dS of `BigBang.lean`.
- **Opposite preferences** (`opposite_preferences`): e^{+2S} is larger for smaller V; e^{−2S} is larger for larger V.

Match with the literature: Vilenkin (gr-qc/0204061, Sec. 6) gives P_T ∝ exp(−3/(8G²V)), "the tunneling wave function
'predicts' that the universe is most likely to nucleate with the largest possible vacuum energy", and
P_H ∝ exp(+3/(8G²V)), which "tends to predict initial conditions that disfavor inflation".
The prefactor (3π/2G)² is not printed in the sources read; it follows from Vilenkin's stated rescaling σ² = 2G/3π
(gr-qc/9403010), by algebra done here. Operator-ordering ambiguity is ignored, as in the sources.

So in entropy language: **no-boundary weight = e^{+S_dS}, tunnelling weight = e^{−S_dS}**, with S_dS the horizon
entropy at the start of inflation.

## What each predicts for the length of inflation
For V = ½m²φ² the exponent is 3π/(2Gm²N) in terms of the number of e-folds N (`exponent_quadratic`), and the
relative weight of two lengths is exp(−c(1/N₁ − 1/N₂)) (`relative_weight`). Normalising to the measured fluctuation
amplitude, S_dS falls by about **9×10⁸ per extra e-fold** near N = 61, for the quadratic potential and for the
Starobinsky plateau alike (`bb_numbers.txt`; the plateau uses the standard N(φ) formula, not re-verified).

Combined with the curvature result (`Curvature.lean`: a closed universe leaves |Ω_K| ≥ ε only if inflation lasted
at most ½log(1/ε) e-folds beyond the minimum):

| | No-boundary (bare) | Tunnelling |
|---|---|---|
| Prefers | the shortest inflation allowed | the longest inflation allowed |
| Weight of a universe as flat as observed (\\|Ω_K\\| < 0.004), relative to the shortest inflation | 10^(−1.1×10⁹) | not suppressed |
| Weight of inflation short enough to leave \\|Ω_K\\| > 10⁻⁴, relative to very long inflation | not suppressed | 10^(−2×10¹⁰) |
| Predicted curvature today | as large as observers can tolerate | unobservably small |
| Against data (\\|Ω_K\\| ≲ 0.004; DESI leaning open) | in trouble unless something else forces long inflation | consistent, and untestable this way |

- Volume weighting does not rescue the bare no-boundary weight here: the factor e^{3N} gains 3 per e-fold against a
  loss of 9×10⁸. It overtakes only beyond about 10⁶ e-folds, i.e. in the eternal-inflation regime.
  That matches Hartle–Hawking–Hertog (arXiv:0711.4630): the measure is "heavily biased towards small amounts of
  inflation", they multiply by exp(3N), and the gradient turns positive under "the same ... condition for eternal
  inflation".
- The comparison assumes the anthropic minimum is near |Ω_K| ~ 1. If observers required a much flatter universe,
  the tension would shrink; even one e-fold costs 10^(−4×10⁸).

## What this does and does not show
- **Shown (kernel):** the shared tunnelling calculation, that its exponent is the de Sitter entropy, and that the two
  proposals weight it with opposite signs.
- **Shown (numerics, with stated assumptions):** together with our curvature criterion, the bare no-boundary weight
  predicts large curvature and the tunnelling weight predicts none. Observed flatness therefore favours the
  tunnelling sign, or a no-boundary state supplemented by something that enforces long inflation.
- **Not shown:** that either proposal is correct. Both are contested. Feldbrugge–Lehners–Turok (arXiv:1703.02076,
  1705.00192) argue that the Lorentzian path integral gives "precisely the inverse of the famous Hartle-Hawking
  result" and that perturbations are "unsuppressed", so "the theory is out of control". Diaz Dorronsoro et al.
  (arXiv:1705.05340) and Vilenkin–Yamada (arXiv:1808.02032) dispute this for the no-boundary and tunnelling states.
- **Not new in substance.** That the no-boundary state favours little inflation and the tunnelling state much is
  textbook, and it is Vilenkin's long-standing criticism. The source check found no paper stating the closed-universe
  curvature consequence in this quantitative form: Hawking–Turok (hep-th/9802030) treat the open case and note that
  with few e-folds a closed universe recollapses; Freivogel et al. (hep-th/0505232) derive near-minimal inflation
  for open universes in the landscape. One search is not evidence of absence.
- **Limits of the model:** one degree of freedom (homogeneous, isotropic), constant V during nucleation, WKB,
  operator ordering ignored, slow-roll relations for N.

## Where the mystery stands
Classical general relativity says an expanding universe has a beginning unless it takes a costly exit. The two
quantum proposals replace the beginning by tunnelling into the closed bounce, and they disagree by a factor
e^{2 S_dS} on how the universe started. Observed flatness leans toward the tunnelling sign, but cannot confirm it,
and the foundations of both proposals are disputed. A detection of positive spatial curvature would be the one
observation that could favour the no-boundary picture; current data lean the other way.
