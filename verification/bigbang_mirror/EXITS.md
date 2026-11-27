# If the universe had no beginning, what must be true instead?

2026-11-27. `Exits.lean` (10 theorems), `Curvature.lean` (6) and `Bounce.lean` (5): PASS under the REPL, every theorem prints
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
| 2. Closed universe | Positive spatial curvature, **and ρ + 3P ≤ 0 at the bounce**: the matter there must be accelerating, like vacuum energy | `closed_bounce_complete`, `closed_bounce_friedmann`, `closed_bounce_hubble_dot`, `closed_bounce_nec`, `bounce_needs_sec_violation` | Needs Ω_K < 0. Measured: +0.0007 ± 0.0019 (Planck 2018 with lensing and BAO), +0.0023 ± 0.0011 (DESI DR2 with CMB). Not excluded, but the newest value leans to the open side. |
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
- **What the data say now** (sources verified): the closed exit needs Ω_K < 0. Planck 2018 alone prefers it
  (−0.044 +0.018/−0.015 for TT,TE,EE+lowE; −0.0106 ± 0.0065 with lensing), but with BAO it is +0.0007 ± 0.0019
  (arXiv:1807.06209), and DESI DR2 with CMB gives +0.0023 ± 0.0011 (arXiv:2503.14738). A closed universe with
  |Ω_K| ≥ 10⁻³ is about 3σ away from that last value. So the observable window of the closed exit is mostly closed
  already; the unobservable part (longer inflation) is untouched.
- Future reach (Leonard–Bull–Allison, arXiv:1604.01410, verified): "∼10⁻⁴ represents a 'floor' below which Ω_K cannot be
  decisively distinguished from primordial fluctuations", and Stage IV surveys combined reach about 10⁻³ (95% CL) at best.
- Known in outline: curvature is diluted as e^{−2N}. The exact bounce formula and the detectability criterion are
  elementary.

## The flat exit: what a bounce costs (`Bounce.lean`, `bb_numbers.txt`)
Exit 1 needs ρ + P < 0. How much, and for how long?
- **The budget, exact** (`nec_budget`, `bounce_budget`): in flat space ∫(ρ+P) dt = −ΔH/4πG. Turning a universe that
  is not expanding into one expanding at rate H costs an integrated violation of at least H/4πG.
  In Planck units that is 1.6×10⁻⁷ for an inflation scale with r = 0.01.
- **If negative energy is limited, the bounce must be brief.** Two published limits, used here as *hypotheses* on
  ρ + P during the bounce:
  - Quantum-inequality scaling, ρ + P ≥ −K/τ⁴ over a duration τ: then τ³ ≤ 4πGK/H (`duration_bound_qi`).
    With K = 1/64π² per massless scalar field (Fewster–Roman, gr-qc/0209036, Gaussian sampling), τ ≲ 17–31 Planck
    times for one field and r between 0.036 and 0.001; about 80–150 Planck times for 100 fields.
  - Smeared null energy condition, ρ + P ≥ −B/(Gτ²): then τ ≤ 4πB/H (`duration_bound_snec`), i.e. at most 1/8 of a
    Hubble time for B = 1/32π.
- **Reading.** Under the quantum-inequality scaling a bounce into an inflation-scale universe lasts tens of Planck
  times, where general relativity itself is not trustworthy. So for ordinary quantum fields exit 1 collapses into
  exit 3 (quantum gravity). It stays a separate exit only for exotic classical fields that evade such limits.
- **Caveats.** The real quantum inequalities bound *sampled averages* of free fields along timelike curves, in flat
  or weakly curved space; there is no such bound along null geodesics. Using them as pointwise limits during a
  bounce is a heuristic, and the smeared condition is a conjecture with B undetermined ("order one"; B ≪ 1 when
  semiclassical gravity is under control, per arXiv:2012.11569).
- **Prior work.** The SNEC version is already in the literature, done properly with smearing:
  Moghtaderi, Hull, Quintin, Geshnizjani, "How Much NEC Breaking Can the Universe Endure?" (arXiv:2503.19955),
  who find x_b ≡ αt_b²/2 ≲ 2πB, "or equivalently, αt_b² ≲ 1/8" for B = 1/32π (checked against its TeX source).
  For H = αt our `duration_bound_snec` gives αt_b² ≤ 4πB, the same expression. Rubakov (arXiv:1401.4024)
  gives the differential form and the conclusion that a bounce is "almost impossible" for k ≤ 0 under the null energy
  condition. I found no paper using the Ford–Roman-type scaling for a bounce duration, in one search.
- **A test for bounce-only models.** Cyclic and ekpyrotic models predict no observable primordial gravitational
  waves: a detection "would ... definitively rule out the cyclic model" (Boyle–Steinhardt–Turok, hep-th/0307170).
  LiteBIRD aims at δr < 0.001 (arXiv:2202.02773). A bounce followed by ordinary inflation is not tested by this.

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
