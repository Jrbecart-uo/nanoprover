# The big bang as the mirror image of black-hole state counting: hypotheses and tests

2026-11-27. Status: **a set of tested hypotheses, mostly re-deriving known results; no new explanation of the big bang.**
Kernel checks: `BigBang.lean` (28 theorems), `Beginning.lean` (5) and `BGV.lean` (14, see `BGV.md`), PASS, clean axioms, no `sorry`. Numerics: `bb_numbers.py` / `bb_numbers.txt`.
Literature: checked against arXiv TeX sources unless marked.

**Starting point.** Chandrasekaran (arXiv:2611.34924) counts the states inside a *marginally trapped* surface
(Θ_ℓ = 0, Θ_n < 0) and obtains e^{A/4Għ}. The question: does the time-reverse of that construction say anything
about the big bang? The paper itself never mentions cosmology (searched its TeX source). Everything below is
my extrapolation, in classical flat FRW cosmology with a(t) = t^p.

## Summary
| | Hypothesis | Verdict | How tested |
|---|---|---|---|
| H1 | The cosmological apparent horizon is the exact time-reverse of the paper's marginal surface | **True** (known) | kernel; Bousso, Bak–Rey |
| H2 | The light cone of the big-bang point is marginally anti-trapped exactly for radiation | **True** (I found no statement of it; elementary) | kernel + numerics |
| H3 | The paper's clock–area inequality survives with matter | **True** for capped cones | kernel |
| H3′ | "The clock can read at most the age of the universe, so states ≤ exp(4πt²/t_p²)" (my claim last turn) | **False as argued** | kernel + numerics |
| H4 | Mirror of the black-hole area theorem: the apparent-horizon area only grows | **True** (known) | kernel + ΛCDM numerics; Bousso–Engelhardt, Cai–Kim |
| H5 | The room for entropy outgrows the content; they meet at the Planck time | **True** (known) | kernel + numerics; Fischler–Susskind, Bousso |
| H6 | Therefore the initial state is essentially unique | **Not established** | extrapolation beyond the model |
| H7 | The same counting explains the primordial fluctuations | **False without inflation**, by ~80–100 orders | numerics |
| H8 | The counting explains why the early universe was smooth (Penrose's puzzle) | **False** | kernel + Banks–Fischler |

## H1. The mirror surface exists and is the Hubble sphere — true
For a sphere of radius R = a·r in flat FRW, the two future null directions have dR/dt = HR ± 1 (`sphere_expansion`).
The ingoing one vanishes exactly at R = 1/H (`apparent_horizon`); beyond it both are positive, i.e. anti-trapped
(`antitrapped_beyond`). Reversing time, the Hubble sphere has one null expansion zero and the other negative:
the paper's condition (its unnumbered marginal-surface equation, Θ_ℓ = 0, Θ_n < 0) with past and future exchanged.
Literature: Bousso (hep-th/9905177, Sec. 4): "The larger spheres beyond the apparent horizon(s) will be anti-trapped";
Bak–Rey (hep-th/9902173) give θ = H ∓ 1/r̃.

## H2. A radiation coincidence — true
The light cone of the big-bang point has areal radius ϱ = t/(1−p) (`comoving_horizon`, `cone_radius`), and
ϱ·H = p/(1−p) (`cone_times_hubble`). So it is marginally anti-trapped iff p = 1/2, which is radiation, w = 1/3
(`marginal_iff_radiation`, `p_of_w`, `p_radiation`); anti-trapped for p > 1/2 (dust); normal for p < 1/2 (`antitrapped_iff`).
Seen from the other side: the past light cone of the Hubble sphere closes exactly at the big bang for radiation
(`radiation_cone_closes_at_bang`) and at a regular point t/8 for dust (`dust_tip`; numerically 0.12500 t).
In a radiation universe every cut of the big-bang light cone is thus a mirror black-hole surface.
I have not found this stated in the sources read, but it is a one-line computation and very likely known.

## H3. The clock–area inequality survives with matter — true for capped cones
The paper's Eq. (5.21c), clock ≥ (1−ε)·√(A/4π), is derived in vacuum. In FRW with matter, for the cone from t = 0
capped at ϱ = εϱ_S and normalised at the cap as in its Eq. (3.27), the clock is
u* = t·ε^{−p}(1−ε^{1+p}) / ((1−p)(1+p)), and u* ≥ (1−ε)ϱ_S holds for all 0 ≤ p < 1 (`clock_bound_frw`, via the
weighted AM–GM inequality `clock_amgm`). The general statement is now kernel-checked too (`Beginning.clock_bound_nec`): whenever the area radius is
concave along the cone, which Raychaudhuri guarantees for any matter obeying the null energy condition, the clock
normalised at the cap is at least the growth of the area radius.

## H3′. Correction of my earlier claim — false as argued
Last turn I said the clock "can read at most the age of the universe", giving at most exp(4πt²/t_p²) states.
That step was wrong. The normalised clock is not bounded by the age: it grows as ε^{−p} when the cap approaches the
big bang (133 t at ε = 10⁻⁴ for radiation, `bb_numbers.txt`), because the big bang is not a smooth vertex and the
paper's normalisation ∂_uϱ = 1 cannot be imposed there. Eq. (5.21c) therefore gives no bound in terms of cosmic time.
The number exp(πϱ²/l_p²) = exp(4πt²/t_p²) is still the right *area* bound (Bousso's covariant bound applied to the
cone), but it comes from the area directly, not from the paper's clock. The paper's finiteness argument has not been
extended to a singular vertex or to matter.

## H4. The mirror of the area theorem — true
Assume the Friedmann equation H² = (8πG/3)ρ and continuity ρ̇ = −3H(ρ+P). Then Ḣ = −4πG(ρ+P) (`hubble_dot`),
the horizon entropy S = π/(GH²) has Ṡ = 8π²(ρ+P)/H³ (`horizon_entropy_rate`), which is ≥ 0 under the null energy
condition (`horizon_area_law`), and with T = H/2π one gets T·Ṡ = A·(ρ+P), the heat flux through the horizon
(`horizon_clausius`). So the Hubble sphere obeys an area law and a Clausius relation, as a black-hole horizon does.
- ΛCDM numerics: S grows monotonically from 2×10⁹⁰ (a = 10⁻⁹) to 2.3×10¹²² today and saturates at the de Sitter
  value 3π/(GΛ) = 3.3×10¹²² (`de_sitter_entropy`).
- Known: Cai–Kim (hep-th/0501055, Eqs. 2.12–2.14) derive the Friedmann equation from −dE = T dS with exactly these
  T and S. Bousso–Engelhardt (arXiv:1504.07627): "Past holographic screens exist in any expanding universe and obey
  a similar theorem, yielding the first rigorous area law in big bang cosmology"; and (1504.07660) "the holographic
  screens of an expanding universe thus have a standard arrow of time."
- This is the cleanest "opposite": a black hole's trapped region and the universe's anti-trapped region both carry
  an area that only grows, in opposite time-orientations of the same geometry. It is established physics, not ours.

## H5. Room versus content — true
Room: S_bound = πϱ²/l_p² ∝ t². Content: comoving entropy inside the cone ∝ t^{3(1−p)}. Ratio ∝ t^{1−3p}
(`room_vs_content`), decreasing iff p > 1/3, i.e. w < 1 (`ratio_decreasing_iff`). This equals Bousso's exponent
(γ−1)/(γ+1) (`bousso_exponent`).
For radiation the ratio is 0.193·g^{1/4}·√(t_p/t), cross-checked by an independent route (`bb_numbers.py`):

| time | radiation entropy | room | ratio |
|---|---|---|---|
| Planck time | 8 | 13 | 0.6 |
| 10⁻¹⁰ s | 6×10⁵⁰ | 4×10⁶⁷ | 10⁻¹⁷ |
| 1 s | 4×10⁶⁵ | 4×10⁸⁷ | 10⁻²² |
| matter–radiation equality | 5×10⁸³ | 10¹¹² | 5×10⁻²⁹ |

The two meet at t ≈ 0.05–0.4 t_p (g = 2 to 107). Today: about 3×10¹⁰⁴ in the observable universe, dominated by
supermassive black holes, against 2.6×10¹²² for the cosmic event horizon (Egan–Lineweaver, arXiv:0909.3983).
Known: Fischler–Susskind (hep-th/9806039): "The entropy in the universe is as large as it can be without the
holographic principle having been violated in the early universe!" (Their bound is S ≤ A, without the factor 1/4.)
The arrow of time then has room to run: this much is a consistent picture.

## H6. A unique initial state — not established
Arithmetic: at the Planck time the room is about 13 units of entropy, so few states. But this extrapolates classical
FRW to the one moment where it certainly fails, and the paper's finite-dimensionality proof does not cover a singular
vertex (H3′). Banks–Fischler (hep-th/0310288) do build cosmology on a causal-diamond entropy that "decreases to zero
as we approach the initial singularity", but their initial state is not a special low-entropy one: "generic initial
states obviously saturate the entropy bound". A small Hilbert space at early times is a hypothesis of that programme,
not a result here.

## H7. Primordial fluctuations from the same counting — false without inflation
If each horizon-sized region fluctuates with relative variance 1/S (the "variance = mean" rule of `../lce_proposal/`),
then modes entering the horizon during the radiation era would have amplitude² ≈ 1/S(t): 2×10⁻⁸⁸ at 1 s, 2×10⁻¹¹⁴ at
recombination. Observed: A_s = 2.1×10⁻⁹ (Planck 2018). **Too small by 79 to 105 orders of magnitude.**
With inflation the standard formulas, rewritten in entropy units, are Δ_ζ² = 1/(εS_dS), Δ_t² = 16/S_dS, r = 16ε
(`scalar_power_entropy`, `tensor_power_entropy`, `tensor_to_scalar`; formulas from Baumann, arXiv:0907.5424).
Data then give ε·S_dS = 4.8×10⁸, and r < 0.036 (BICEP/Keck 2021) gives S_dS > 2×10¹¹, an energy scale below
1.4×10¹⁶ GeV. So the 1/S scaling is the right *form* only for an inflationary horizon with S ~ 10¹¹–10¹³, not for the
big-bang cone. The exact relation with ε is my rewriting of textbook formulas; Arkani-Hamed et al. (arXiv:0704.1814)
state only an order-of-magnitude version. The mirror picture needs inflation as an extra ingredient; it does not replace it.

## H8. Smoothness (Penrose's puzzle) — false
The counting bounds how many states exist; it does not pick the smooth one. A stiff fluid (w = 1, p = 1/3,
`p_stiff`) keeps the ratio constant, so it saturates the bound at all times. That is exactly Banks–Fischler's
"dense black hole fluid" initial state, the opposite of a smooth radiation gas, and it is equally allowed by the bound.
After the Planck time the room exceeds the content by 10¹⁷ and more (H5), so clumped, black-hole-rich states were
available and were not realised. Penrose's question (the 10^{10^{123}} estimate; not re-read, cited from memory)
stands untouched.

## The universe had a beginning: kernel-checked (added 2026-11-27, `Beginning.lean`)
The anti-trapped surfaces of H1 are what the singularity theorems feed on. In FRW the conclusions can be proved outright:
1. **Decelerating expansion** (`decelerating_universe_has_beginning`). If the scale factor is positive and growing now,
   and its growth rate was never smaller in the past, then it vanishes at a finite past time, no more than one Hubble
   time a/ȧ ago. For H₀ = 67.4 km/s/Mpc that bound is 14.5 billion years.
   Caveat: the hypothesis fails in the real universe during inflation and today (dark energy accelerates the expansion),
   so this theorem alone does not apply to it.
2. **No energy condition** (`expanding_universe_past_incomplete`, `bgv_average`). If H ≥ H₀ > 0 throughout the past,
   a light ray traced backwards has affine length at most a(t₀)/H₀, however far back one goes. More generally
   ∫H dλ = a(t₀) − a(t) < a(t₀), so any positive average expansion rate gives a finite length. This is the
   Borde–Guth–Vilenkin argument in its FRW form. The general theorem, for any spacetime and observers, is now
   kernel-checked separately: see `BGV.md`.
3. **Inflation does not remove the beginning** (`de_sitter_past_incomplete`). For a = e^{Ht} the scale factor never
   reaches zero, yet the affine length back to t = −∞ is below e^{Ht₀}/H.

These are known theorems; the contribution here is only that the kernel has checked them. "Beginning" means the
classical description cannot be extended further back along light rays. It does not say what happens there.

## What this adds up to
- The mirror of a black hole is the Hubble sphere of an expanding universe: same marginal condition, same area law,
  same Clausius relation, opposite time orientation. All of that is known (Bousso, Bak–Rey, Cai–Kim, Bousso–Engelhardt).
- It gives a consistent *description* of the arrow of time (room grows as t², content more slowly), not an explanation
  of why the universe started smooth.
- No paper was found (three searches) that applies a time-reversed black-hole state count to argue for a unique
  big-bang state. Given H3′, H6 and H8, that is probably because the argument does not go through.
- Possibly new, and small: the radiation coincidence H2 and the FRW form of the clock inequality H3.
- Not done: extending the paper's finiteness proof to cones with matter or a singular vertex. That would be the real
  test of H6, and it is a research problem.

## Sources (arXiv TeX unless noted)
Fischler–Susskind hep-th/9806039; Bousso hep-th/9905177; Bak–Rey hep-th/9902173; Cai–Kim hep-th/0501055;
Banks–Fischler hep-th/0310288; Banks hep-th/0007146; Bousso–Engelhardt 1504.07627, 1504.07660; Hayward gr-qc/9710089;
Egan–Lineweaver 0909.3983; Arkani-Hamed et al. 0704.1814; Baumann 0907.5424; Planck 2018 1807.06209;
BICEP/Keck 2110.00483; Chandrasekaran 2611.34924. Not accessed: Penrose (1979); Ben-Dayan–Hadad 2005.08362.
