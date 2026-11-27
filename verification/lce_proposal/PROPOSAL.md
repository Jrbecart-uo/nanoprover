# A fluctuation rule for emergent spacetime: "local capacity = entropy" (LCE)

2026-11-23. Status: **conjecture with a kill list**, not a discovery and not a unified theory.
Derivations are kernel-checked in `LCE.lean` (22 theorems, clean axioms); numbers are in `numbers.py` / `numbers.txt`,
the lattice test in `lattice_patch.py` / `lattice_patch.txt`. A short write-up is in `note.tex`.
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
> **H6 (LCE).** For *every* patch a of a holographic screen (precisely: every bundle of null generators of the
> horizon through a; see "Model test of H6"), down to a few Planck areas,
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

## Model test of H6 (2026-11-27)
Question: in a model where everything is computable, do patches of the screen fluctuate independently, with variance = entropy?
The answer depends on how a patch is cut out.

**Patches of null generators: yes, for free fields.**
- The gravity-side patch operator is the boost energy carried by the horizon generators through the patch:
  [A(∞) − A(Λ)]/4G = 2π ∫ (λ − Λ) ⟨T_kk⟩ dλ d²y, generator by generator (linearised Raychaudhuri; Wall, arXiv:1105.3445, §2.2).
  This is an expectation-value statement there; reading it as an operator relation is part of F5′.
- The null-plane modular Hamiltonian is local per generator, with "no cross terms mixing the different null rays"
  (Casini–Teste–Torroba, arXiv:1703.10656, for CFTs and their massive deformations).
- For free scalars, spinors, photons and linearised gravitons the horizon algebra is a tensor product over generators
  and the vacuum factorises (Wall, §2.3, §3–4). Each generator carries a chiral 1+1 CFT.
- Kernel-checked here: the CFT two-point function of T_kk vanishes between different generators of a null plane
  (`tt_null`, `tt_null_vanishes`, `null_plane_sep`, from the Osborn–Petkou form). The variance of K is a two-point
  quantity, so Cov(K_a, K_b) = 0 for disjoint patches in any CFT, up to contact terms.
- Kernel-checked here: in a 1+1 CFT, −∂ₙ log Tr ρⁿ and ∂ₙ² log Tr ρⁿ at n = 1 are both (c/3) log(ℓ/ε)
  (`cft2_first`, `cft2_second`, `cft2_capacity_eq_entropy`). So on each generator variance = entropy at leading order.
- Together: for free fields on a null horizon, both halves of H6 hold. What remains assumed is the number of
  generators per unit area. In field theory it is infinite (Wall §2.8; CTT: "the central charge is UV divergent").
  H6 amounts to cutting it off so that the entropy is a/4l_p² (F3).
- For interacting fields ultralocality is not established (Wall: "not obvious"); only the two-point statement above is general.

**Patches cut at equal time: no** (`lattice_patch.py`, free lattice Dirac fermions, half-space region, strips of width w).
- Totals behave: S and Var(K) are extensive along the entangling line and stable in system size. Their ratio is κ = 1.74
  at mass 0.5 and 1.99 at mass 1.0: not 1, as expected for a non-universal lattice ratio.
- Strips do not: Var(K_strip) ≈ 0.45·w + 7, where the constant comes from the two side cuts and grows with the depth
  of the region. Adjacent strips are *anticorrelated* (covariance ≈ −3 to −4). Strips half a system apart are uncorrelated (10⁻⁴).
- Reason: cutting ∫ x·T₀₀ sharply in y lets energy fluctuate across the cut. On a null plane there is no such exchange.
- The side-cut constant moves with the numerical clipping of the entanglement spectrum (7 at 10⁻¹², 5 at 10⁻¹⁰), so only
  its existence and sign are meaningful.

**Consequence.** H6 must be stated for patches of *null generators* of the horizon, not for spatial strips. In that form
it is a theorem for free fields plus a counting assumption, rather than a bare postulate. The earlier wording
("every patch of a holographic screen") was too loose.

## Search for a positive test (2026-11-27)
Diffraction forces a ≥ λL. Two ceilings follow (`numbers.txt`):
- **Strain noise**, under A8: at most l_p √(2/(cλ)) for photons, whatever the arm length (`fresnel_psd_bound`).
  That is 1×10⁻³⁶ /√Hz for a 1064 nm laser and 1×10⁻³⁴ for 0.1 nm X-rays. Best instrument noise anywhere: 5×10⁻²⁴.
  For matter waves the ceiling is l_p √(2m/h), so heavier probes do better: 4×10⁻³² for thermal neutrons,
  6×10⁻³⁰ for the heaviest molecules interfered so far.
- **Phase jitter per pass**: δφ = 2π l_p √L / λ^{3/2}. It is 10⁻¹⁹ rad for X-ray and Mössbauer photons over 1 m,
  10⁻²⁰ for neutrons and atoms, 10⁻¹⁴ for 25 kDa molecules.
  It reaches 1 rad only at λ ≈ 2×10⁻²³ m over 1 m: a photon of 6×10¹⁶ eV, or a 30 μg object moving at 1 mm/s.
- **Conclusion: no existing or proposed experiment comes within ten orders of magnitude.** The least hopeless
  direction is matter-wave interferometry with heavy objects, where the gap to the current mass record
  (about 4×10⁻²³ kg) is 15 orders. Treating a matter wave's Fresnel zone as its screen patch is an extra assumption.
  Probe parameters were taken from memory and are order-of-magnitude only.

## Verdict
- **Survives every existing constraint**, by 12 to 15 orders of magnitude. That is a weak virtue: it survives because it predicts almost nothing.
- **Refutable, but only one way.** LCE predicts that GQuEST and its successors see *nothing* at the VZ level.
  A confirmed detection of geometry-induced jitter anywhere near δL² ~ l_p L would kill H6.
  A null result is what LCE predicts but would not single it out: plain general relativity predicts the same null.
- **Not positively testable with foreseeable technology.** A direct detection needs strain sensitivity l_p/√a:
  10⁻³⁴ for centimetre beams. The only lever is a small transverse area. At a = (1 Å)² the fractional jitter
  is 10⁻²⁵, at nuclear size 10⁻²⁰. No experiment measures a macroscopic path through a patch that small.
- **Novelty: low.** The ingredients are all in the literature (Jacobson, Wall, Casini–Teste–Torroba, Verlinde–Zurek,
  capacity of entanglement, Ng–van Dam). What may be new: (i) combining null-plane ultralocality with capacity = entropy
  to get a white transverse spectrum for area fluctuations, (ii) the transverse-area law δL = l_p L/√a,
  (iii) the (l_p² L)^{1/3} scale as a Fresnel crossover. Two brief searches found no paper concluding δ-correlated area
  fluctuations. The Verlinde–Zurek line of work finds the opposite (a transverse Green function, roughly log-correlated).
  Closest related: Ciambelli–He–Zurek (arXiv:2504.12282, δ-function brackets on the horizon, an angle-averaged area
  uncertainty bound) and Carney–Karydas–Sivaramakrishnan (arXiv:2409.03894, graviton effective field theory gives
  ΔL ~ l_p, abstract only read), which agrees with the LCE monopole. A brief search is not evidence of absence.
- **Weakest links, in order (updated 2026-11-27):** (1) the cutoff that turns "infinitely many generators" into a/4l_p²
  cells, and the step from free to interacting fields; (2) reading the area–boost-energy relation as an operator
  statement (F5′); (3) A7 beyond first order; (4) A8, which only affects the comparison with noise spectra.

## What would make this stronger
1. (Partly done, see the section on arXiv:2611.34924.) Replace A7 by a derivation: compute the light-travel-time operator for a beam through a diamond whose screen
   obeys H6 (the 't Hooft shock-wave commutator is the natural tool) and see whether δL = l_p L/√a survives.
2. (Done for free fields, see "Model test of H6".) Open: interacting fields, where ultralocality is not established.
3. (Done, see "Search for a positive test": nothing within ten orders of magnitude.)

## Sources checked (primary, via arXiv TeX; 2026-11-23)
VZ 1902.08207 (formula, quadratic chain, 1/(ℓ²+ℓ+1) spectrum, uncorrelated ansatz); VZ 1911.02018 (⟨ΔK²⟩ = ⟨K⟩ = A/4G);
Li–Lee–Chen–Zurek 2209.07543 (pixellon limits); GQuEST 2404.07524 (L = 5 m, 3 mm beam, 15.6 MHz); Holometer 1512.01216
(39.06 m, PSD < 0.25 t_p); Perlman et al. 1411.7262; Ng–van Dam gr-qc/9906003; de Boer et al. 1807.07357;
LIGO-T2000012 and 1411.4547 (O3 noise, 6.2 cm beam). Not verified: GEO600 inputs, the Holometer beam radius.
Added 2026-11-27 (primary, via arXiv TeX): Wall 1105.3445 (ultralocality, chiral CFT per generator, linearised Raychaudhuri);
Casini–Teste–Torroba 1703.10656 (null-plane modular Hamiltonian, Markov property); Osborn–Petkou hep-th/9307010 Eq. (2.23);
Belin–Hofman–Mathys–Walters 2011.13862 §4.1; Cordova–Shao 1810.05706 §3.2; de Boer et al. 1807.07357 §3, §5.1;
Chandrasekaran 2611.34924 (see `../chandrasekaran_nullcone/`). Abstract only: Carney–Karydas–Sivaramakrishnan 2409.03894.
