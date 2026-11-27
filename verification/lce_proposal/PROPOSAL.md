# A fluctuation rule for emergent spacetime: "local capacity = entropy" (LCE)

2026-11-23. Status: **conjecture with a kill list**, not a discovery and not a unified theory.
Derivations are kernel-checked in `LCE.lean` (15 theorems, clean axioms); numbers are in `numbers.py` / `numbers.txt`.
The kernel checks that each consequence follows from the assumptions. Nothing here checks the assumptions.

## What this is and is not
- It is one added postulate (H6 below) on top of five foundations that no experiment contradicts, plus its consequences.
- It is **not** a unified law. It says nothing about the Standard Model, its particle content or its constants.
  It only fixes how geometry fluctuates in the "gravity is thermodynamics" picture.
- The result is mostly negative: the rule that follows most naturally from the foundations predicts a jitter far
  too small to see. Its testable content is a **null prediction** for the experiments now being built.

## Foundations (unrefuted; each is an assumption)
| | Statement | Evidence status |
|---|---|---|
| F1 | Quantum mechanics is universal and unitary, spacetime included. | No violation known; untested for gravity itself. |
| F2 | General relativity and the equivalence principle hold at tested scales. | Tested (Solar System, pulsars, LIGO). |
| F3 | A region bounded by area A has entropy A / 4l_p² (Bekenstein–Hawking), so a finite number of states. | Theoretical; never measured. |
| F4 | Low-energy physics is local and causal. | Tested. |
| F5 | Gravity is the thermodynamics of that entropy: δQ = T dS on every local horizon (Jacobson 1995). | Theoretical. |
| F5′ | Area is the modular Hamiltonian of the screen: Â = 4l_p² K, K = −ln ρ (the Ryu–Takayanagi / JLMS dictionary). | Derived in AdS/CFT only; assumed here for flat space. |

F5 gives back Einstein's equation. The one non-trivial algebraic step in Jacobson's argument is kernel-checked:
a symmetric tensor that vanishes on all null vectors is a multiple of the metric (`null_cone_lemma`), and the
coupling comes out as 8πG/c³ when the entropy density is 1/4l_p² (`jacobson_constant`). The rest of his derivation
(Raychaudhuri, Unruh temperature, Bianchi identity) is cited, not formalised.

## The new postulate
> **H6 (LCE).** For *every* patch a of a holographic screen, down to a few Planck areas,
> the variance of the modular Hamiltonian equals its mean: Var(K_a) = ⟨K_a⟩ = a / 4l_p².

Where it comes from: Verlinde and Zurek use Var(K) = ⟨K⟩ = A/4G for the *whole* screen of a causal diamond
(arXiv:1911.02018; capacity = entropy holds for spherical regions in CFTs dual to Einstein gravity, but not in general:
in Gauss–Bonnet gravity the ratio is c/a, between 18/31 and 3, per arXiv:1807.07357 — hence the κ below). H6 demands the same
relation patch by patch. That is the simplest local version, and it leaves no free parameter.

Two more modelling assumptions are needed to reach a measurable length:
- **A7 (radial reading).** A fractional area fluctuation of a patch at distance L shows up as a path-length
  fluctuation δL / L = ½ δA / A for a probe that samples that patch.
  This can only make sense for patches holding many cells (a beam covers about 10⁶⁷); for a single Planck cell it would give δL ~ L.
- **A8 (refresh time).** The screen of a measurement of size L decorrelates once per light-crossing time L/c.
  Only the comparison with quoted noise *spectra* uses A8.

## Consequences (kernel-checked given H6, A7)
1. **Disjoint patches are uncorrelated** (`lce_uncorrelated`). Variance = mean on a, on b and on a ∪ b forces the
   covariance to vanish. So the angular spectrum is white: H6 leaves no room for long-range correlations.
2. **Jitter of a beam of cross-section a at distance L** (`lce_jitter`):
   **δL = l_p L / √a**, i.e. strain δL / L = l_p / √a, independent of L.
   With a capacity/entropy ratio κ per cell instead of 1, δL picks up √κ (`lce_jitter_kappa`).
3. **The whole sphere barely moves** (`lce_monopole`): a = 4πL² gives δL = l_p / 2√π ≈ 0.28 l_p for any L.
4. **Michelson**: two arms add in quadrature, Var = l_p² (L₁²/a₁ + L₂²/a₂) (`michelson`).
5. **Diffraction-limited probes** (`lce_fresnel`, `lce_crossover`): a photon of wavelength λ from distance L samples
   the Fresnel area a = λL, so δL = l_p √(L/λ). The jitter equals the wavelength exactly when **λ³ = l_p² L**.
   This is the Ng–van Dam "holographic foam" length (l_p² L)^{1/3}. Here it appears as a crossover wavelength,
   not as the jitter of every probe.
6. **H6 can be realised by independent cells** (`cell_exists`): a two-level cell with capacity = entropy exists.
   Numerically: occupation p = 0.1373, modular gap 1.838, entropy 0.400 nat, cell area 1.60 l_p² (`numbers.py`).

## How this differs from Verlinde–Zurek (VZ)
VZ (arXiv:1902.08207) predict a far larger effect, δL² = l_p L / 4π (their l_p² = 8πG). Two things differ:
- **The dictionary.** VZ's chain is *quadratic*: δu δv / L² = 2Φ with Φ ~ ΔK/K ~ 1/√S, so δL²/L² ~ 1/√S.
  A7 is *linear*: δL/L ~ ΔK/K, so δL²/L² ~ 1/S. This one choice accounts for the gap between δL ~ l_p and δL ~ √(l_p L).
  `vz_capacity` makes the same point from the other side: under the linear dictionary, the VZ size would need
  Var(K) = S^{3/2}/√π, a super-extensive capacity, contradicting Var(K) = ⟨K⟩.
- **The angular spectrum.** VZ put the power in low multipoles, ∝ 1/(ℓ² + ℓ + 1). H6 forces a white spectrum.
  VZ also considered a transversally uncorrelated ansatz (their section "Towards Macroscopic Effects"), called it
  unobservable for centimetre beams, and moved to the correlated one. LCE is closest to that discarded branch, with a different amplitude.
- `block_nogo`: a VZ-size total built from *independent* blocks would give a beam of area a the jitter
  δL² = l_p L³ / a. Under A8 that is a strain noise of 2×10⁻¹⁸ /√Hz in the Holometer (limit: 1.2×10⁻²² at 1–2 MHz)
  and 10⁻¹⁷ in LIGO (measured: 5×10⁻²⁴ at 100 Hz). Excluded by four to six orders of magnitude.
  So a VZ-size effect needs both the quadratic dictionary and long-range angular correlations. H6 forbids the second.

## Predictions against instruments (`numbers.txt`; A8 for the spectra)
| Instrument | beam area | LCE δL | LCE strain noise | reference level | margin |
|---|---|---|---|---|---|
| LIGO L1, 4 km | 1.2e-2 m² | 6e-31 m | 8e-37 /√Hz | 5.0e-24 /√Hz (O3 noise, 100 Hz) | 10^12.8 |
| Holometer, 39 m | 5e-5 m² (radius unverified) | 9e-32 m | 1e-36 /√Hz | 1.2e-22 /√Hz (published limit, 0.25 t_p) | 10^14.0 |
| GQuEST, 5 m (design) | 2.8e-5 m² | 2e-32 m | 6e-37 /√Hz | 5.8e-23 /√Hz (design signal level, 15.6 MHz) | 10^14.0 |
| GEO600 | 2e-3 m² (unverified) | 2e-31 m | 7e-37 /√Hz | ~2e-22 /√Hz (unverified) | ~10^14 |

For comparison, the pixellon version of VZ peaks at √α × 2.6×10⁻²³ /√Hz and is already limited to α ≲ 0.1–3 by LIGO
and α ≲ 0.6–0.7 by the Holometer (Li et al., arXiv:2209.07543). GQuEST aims at α < 0.6 in 60 hours (arXiv:2404.07524).

Astronomy: for photons from 1 Gpc the crossover is λ_c = 2×10⁻¹⁵ m (0.6 GeV). Above that energy the path-length
jitter exceeds the wavelength (4×10⁵ rad of phase at 1 TeV). The jitter in arrival time is 3×10⁻²² s and the tilt
is about l_p / λ ≈ 10⁻¹⁷ rad. Gamma-ray telescopes track particles and do not interfere wavefronts, so
they cannot see this. Optical and X-ray phases move by 10⁻¹² and 10⁻⁸ rad. Perlman et al. (arXiv:1411.7262) exclude
α = 1/2 and probably 2/3 in δL ~ l_p^α L^{1−α} from image sharpness; their argument assumes the phase error
degrades images, which LCE's tilt of 10⁻¹⁷ rad does not.

## Relation to Chandrasekaran, arXiv:2611.34924 (added 2026-11-27)
"An algebraic quantization of gravity from the null cone" (v1, 25 Nov 2026; single author, unreviewed).
Read: abstract, Sections 3.3, 4.2–4.3, parts of 5, and 6.2. Not read in full. It does not discuss interferometers or jitter.

What it gives us:
- **F5′ in flat-space vacuum gravity.** Boosts at the corner S of a causal diamond are generated by K = A/8πG, built
  from a local density ϱ_S(y)²/8πG, and the diamond's states are weighted by e^{−A/4Għ} (its Eqs. 5.22–5.23).
  The area spectrum is evenly spaced in steps of 8πGħ (Eq. 4.12b). Bounded diamonds have finitely many states (F3).
- **A7 is no longer a free assumption, at first order.** Its clock along a null generator is
  u*(y) = ϱ_S(y) ∫ e^{Ξ_y(v)} dv with Ξ ≥ 0 *quadratic* in the shear (Eqs. 3.26–3.27), and the measured clock is the
  average ū = ∫ϱ u* / ∫ϱ (Eq. 3.28). Without shear, u* = ϱ_S: the light-travel length to the screen in direction y is
  the local area radius. For a patch this gives δū/ū = ½ δA_a/A_a plus an explicit second-order remainder
  (`a7_first_order`). That is exactly the linear dictionary A7, patch by patch.
  VZ's quadratic dictionary has no counterpart in this clock.
- **Shear (gravitons) only adds a positive, second-order delay.** My order-of-magnitude estimate, not kernel-checked:
  vacuum gravitons of wavelength λ (strain l_p/λ, the paper's Eq. 5.27) give a beam-averaged jitter
  l_p² L^{5/2} / (λ^{5/2} √a). Relative to the LCE term this is l_p L^{3/2}/λ^{5/2}: about 10⁻¹⁵ for LIGO if modes
  shorter than the laser wavelength are cut off. It would overtake the LCE term only below λ ≈ 2×10⁻¹² m,
  where a light beam no longer follows single null generators. Without any cutoff the delay diverges,
  which matches the paper's remark that the mean clock reading can be infinite.

What it does not give:
- **H6 is allowed but not derived.** The pair (boost angle γ(y), dA(y)/8πG) is canonically conjugate point by point
  on S, so a product state over patches is kinematically consistent. But the paper's state is a product of Gaussians over
  angular × radial *modes* whose widths are chosen, not derived (Eq. 4.7), and the spread of total area it uses
  (variance 2s, s = A/4Għ) is a choice of preparation. Nothing there fixes Var(K_a) = ⟨K_a⟩.
- **A consistency reading of H6** (`h6_delta_area`, `h6_boost_uncertainty`): H6 means ΔA_a = 2 l_p √a. With the
  commutator above, ΔA·Δγ ≥ 4π l_p², so the relative boost angle across a patch is uncertain by at least π/√S_a.
  H6 with equality is the minimum-uncertainty state in which area and boost angle share the uncertainty in this proportion.

Net effect on the verdict: the weakest link moves from A7 to H6. The dictionary now has support from an explicit clock
construction (conditional on that preprint being right and on its clock being what an interferometer measures).
The size of the area fluctuation per patch remains a postulate. The paper's own fluctuations are Planck-suppressed,
so it sides with "nothing at the Verlinde–Zurek level".

## Verdict
- **Survives every existing constraint**, by 12 to 15 orders of magnitude. That is a weak virtue: it survives because it predicts almost nothing.
- **Refutable, but only one way.** LCE predicts that GQuEST and its successors see *nothing* at the VZ level.
  A confirmed detection of geometry-induced jitter anywhere near δL² ~ l_p L would kill H6.
  A null result is what LCE predicts but would not single it out: plain general relativity predicts the same null.
- **Not positively testable with foreseeable technology.** A direct detection needs strain sensitivity l_p/√a:
  10⁻³⁴ for centimetre beams. The only lever is a small transverse area. At a = (1 Å)² the fractional jitter
  is 10⁻²⁵, at nuclear size 10⁻²⁰. No experiment measures a macroscopic path through a patch that small.
- **Novelty: low.** The ingredients are all in the literature (Jacobson, Verlinde–Zurek, capacity of entanglement,
  Ng–van Dam), and VZ already discussed an uncorrelated branch. What may be new: (i) demanding capacity = entropy
  patch-wise and noting that this alone forces a white spectrum, (ii) the transverse-area law δL = l_p L/√a,
  (iii) the (l_p² L)^{1/3} scale as a Fresnel crossover. A brief search found no prior statement of these; that is
  not evidence there is none.
- **Weakest links, in order:** H6 (modular Hamiltonians of sub-patches of a screen are not sharply defined in local QFT,
  and nothing derives the patch variance); then A7 (linear rather than VZ's quadratic dictionary; now supported at first
  order by the clock of arXiv:2611.34924, see above); then F5′ outside AdS (same preprint).

## What would make this stronger
1. (Partly done, see the section on arXiv:2611.34924.) Replace A7 by a derivation: compute the light-travel-time operator for a beam through a diamond whose screen
   obeys H6 (the 't Hooft shock-wave commutator is the natural tool) and see whether δL = l_p L/√a survives.
2. Check H6 in a solvable model: sub-regions of the bifurcation surface in a 2+1 holographic CFT, where
   capacity of entanglement for sub-intervals is computable.
3. Find a system with a small transverse area and a long path (channelled particles, neutron interferometry,
   Mössbauer photons) and work out whether 10⁻²⁰–10⁻²⁵ fractional jitter is reachable.

## Sources checked (primary, via arXiv TeX; 2026-11-23)
VZ 1902.08207 (formula, quadratic chain, 1/(ℓ²+ℓ+1) spectrum, uncorrelated ansatz); VZ 1911.02018 (⟨ΔK²⟩ = ⟨K⟩ = A/4G);
Li–Lee–Chen–Zurek 2209.07543 (pixellon limits); GQuEST 2404.07524 (L = 5 m, 3 mm beam, 15.6 MHz); Holometer 1512.01216
(39.06 m, PSD < 0.25 t_p); Perlman et al. 1411.7262; Ng–van Dam gr-qc/9906003; de Boer et al. 1807.07357;
LIGO-T2000012 and 1411.4547 (O3 noise, 6.2 cm beam). Not verified: GEO600 inputs, the Holometer beam radius.
