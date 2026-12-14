# Kernel check: Gupta, "The Origin of Dark Matter and Dark Energy: Covarying Coupling Constants?"

Symmetry 2026, 18, 300 — https://doi.org/10.3390/sym18020300 (CC BY). Checked 2026-11-23.

`GuptaCCC.lean`: 45 theorems, PASS under the REPL (full `import Mathlib`, Lean v4.32.0-rc1);
every theorem prints `[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide`.
`numcheck.py`: independent quadrature cross-check (no closed forms).

**Scope.** This is a physics paper. The kernel checks its *derivations and arithmetic*, not its premises
(the CCC ansatz `c ~ f, G ~ f³`, the modified FLRW metric, tired light, `X(r)` as a local field, data fits).
A pass below means "this step follows from the stated assumptions", nothing more.

## Verified (follows from the stated assumptions)
| Paper | Lean |
|---|---|
| (5) solves the modified continuity eq. (4) | `eq5_solves_eq4` |
| (3) follows from (2)+(4) when α is constant (`f = e^{α(t−t0)}`) | `eq3_of_eq2_eq4`, `addot_over_a` |
| (8), (9) expansion (with corrected exponent, see below) | `eq8`, `eq9_correct` |
| (12), (14) identities; (13) `Ω_αm = 2√(Ω_αe Ω_bm)` **iff** `−H0 ≤ α ≤ 0` | `eq12`, `eq14`, `eq13_sqrt_form` (+ counterexample for α>0) |
| densities ≥ 0 ⇔ `0 ≤ X ≤ 1` | `eq14_nonneg_iff` |
| §3: X=0.8 → 0.04/0.64/0.32; `(Hx+α)²/H0² ≈ 0.027`; (20)+`H0=Hx+Ht` ⇒ `Hx/H0 = 1/1.22 = 0.8197` (consistent with "0.82") | `sec3_*`, `eq20_*` |
| (19)+(20) ⇒ (21) coefficient | `eq21_coeff` |
| (17) `K = H0/c` from the small-z slope | `eq17_slope` |
| (23) distance modulus of the hybrid model | `eq23` |
| (31)–(36) Hernquist: ρ_t, the (1−X)⁴ ratio, `M(≤r_a) = M_b/4`, `M(≤R_E) = M_b(1+r_a/R_E)⁻² ≈ 0.7976 M_b` | `eq32`…`eq36_num` |
| (34) `ρ_o = ρ_t(1−X)² = √(ρ_t ρ_b)` | `eq34` |
| (37) closed form `M_o(r_a..R) = (M_b/√2)[F(R/r_a) − F(1)]` with `F(u)=√u√(1+u) − 3 log(√u+√(1+u)) + 2√u/√(1+u)`; ER1 value ∈ (3.6, 3.75) (exact 3.674 — paper's 3.67 ✓) | `eq37`, `hasDerivAt_F`, `er1_ratio` |
| ER1 ρ_t ≈ 3.55e-22 g cm⁻³ (paper 352e-24) | `er1_rho_t` |

## Errors found
1. **JWST-ER1 total mass, after Eq. (37) — arithmetic slip.** The paper has `(3.67 + 0.25) M_b = 3.92 M_b = 4.1×10¹¹ M_⊙`
   with `M_b = 1.3×10¹¹`. But `3.92 × 1.3e11 = 5.1e11`. The printed 4.1e11 is `3.92 × 1.04e11`: the paper multiplied by the
   baryon mass inside R_E (Eq. 36) instead of M_b. Kernel: `er1_total` gives the total in (5.0, 5.2)×10¹¹.
   *The corrected value, 5.1e11, is closer to the observed 6.5e11, so this error does not hurt the paper's argument.*
2. **Reticulum II, Eq. (38) — off by a factor 10 in density.** `M_b/(16π r_a³) = 1.52e-22 g cm⁻³` with `M_b = 2.4e3 M_⊙`
   gives `r_a = 2.77 pc` (`ret2_ra`: between 2.70 and 2.85 pc), not 1.28 pc. The printed 1.28 pc corresponds to
   ρ_t ≈ 1.54e-21, ten times the stated value (`ret2_paper_ra_density`). The paper's 26.5 M_b in Eq. (39) was computed
   with 1.28 pc (`ret2_paper_ratio`: between 26.3 and 26.7).
   With the correct r_a, `M_o ≤ 14 M_b` (`ret2_correct_upper`; numerically 11.0 M_b, total ≈ 2.7e4 M_⊙).
3. **Reticulum II conclusion is not supported by the paper's own numbers.** The observed `M_dyn/M_b ≈ 233`
   (133–333 within 1σ). The paper's own estimate is 26.75 M_b ≈ 6.4e4 M_⊙, about 9× short of 5.6e5 M_⊙.
   With the corrected r_a it is about 11 M_b, roughly 20× short. The paper calls this "not inconsistent" without mentioning the gap.

## Typos and minor issues (no effect on conclusions)
- Eq. (9): the PDF text shows `(3c0²/8πG0)^{−1/2} ε^{1/2}` inside the bracket. The correct exponent is `+1/2`, i.e. `(1/K)^{1/2}`.
  The printed form is false in general (`eq9_printed_exponent_wrong`). The text after Eq. (11) states the term correctly.
- Eqs. (33)–(34): `(1+X(r))⁴`, `(1+X(r))²` should be `(1−X)⁴`, `(1−X)²` (Eq. 27). The right-hand sides are correct for 1−X.
- Eq. (10): the α-matter term `∝ a^{−3/2} f^{−1/2}` treats `√(ε_m+ε_r) ≈ √ε_m` (radiation neglected), but it is written as an equality.
- After Eq. (14): `2X(1−X)` is *nonnegative* (not positive) iff `0 ≤ X ≤ 1`.
- Before Eq. (23): "distance is inversely proportional to the inverse square-root of the flux" should read "proportional to".
- Eq. (39) says "Using Equation (32)"; it means Eq. (37).
- §3, JADES-GS-z14-0: `260 pc × 15.18^0.93 = 3263 pc`, the paper gives 3172 pc (about 3% low; an exponent of ≈0.92 reproduces it). Python only.

## Not checked
- Eq. (20) (`H_t` formula) is cited from Gupta, MNRAS 524 (2023) 3385. This paper does not derive it, and it does not
  follow from first-order Hubble-law matching, which gives only `H0 = Hx + Ht`.
- Everything observational: Pantheon+/BAO/CMB fits, rotation-curve fits, DESI `f_DE(0.5) = 1.17` (this needs the model's
  `f(z)` and `z_x(z)` maps, which the paper does not give).

## SPARC test of the CCC galaxy rule (all 175 galaxies), 2026-11-23
`sparc_test.py` (run: `python3 -P sparc_test.py <dir with rotmod/ and SPARC_Lelli2016c.mrt> [deriv|shell]`;
data from astroweb.case.edu/SPARC, kept outside git in `data/sparc/`). Output: `sparc_results.txt`.

The rule is the paper's own (Eqs. 24–27, 34): spherical density ρ_o = dM/(4πR²dR). Baryons only where ρ ≥ ρ_t;
beyond that, ρ_b = ρ_o²/ρ_t (equivalently ρ_o = √(ρ_t ρ_b)). M/L is fixed at 0.5 (disk) and 0.7 (bulge), as in the paper.
The baseline is McGaugh's radial acceleration relation (RAR/MOND), with the same data, the same M/L and the
same number of free parameters. The residual is log₁₀ of the enclosed-mass ratio (= log₁₀ V² ratio) at every point (3391 points).

Sanity check: for NGC 6503 with ρ_t = 5.17e-24 g/cm³ the crossing comes out at R_t = 2.06 kpc (paper: 1.9 kpc).
The paper's Fig. 6 curve itself is *not* reproducible from the stated rule. By that rule V_bX = V_obs inside R_t, but the
figure appears to show V_bX ≈ V_b well below V_obs there (read off the plot).

| | CCC (density scale ρ_t) | RAR (acceleration scale g†) | baryons only |
|---|---|---|---|
| one universal constant, baryons → observed, all 175 | **0.241 dex** (ρ_t = 3.4e-24 g/cm³) | **0.195 dex** (g† = 0.94e-10 m/s²) | 0.531 dex |
| same, quality cut (Q<3, i≥30°, 153 galaxies) | 0.226 dex | 0.177 dex | 0.523 dex |
| one universal constant, observed → baryons (paper's direction), all | 0.351 dex | 0.325 dex | — |
| one constant per galaxy: median per-galaxy rms | 0.125 dex | 0.090 dex | — |
| per-galaxy winner | CCC in 49/175 | RAR in 126/175 | — |
| spread of the per-galaxy constant (quality cut) | 0.45 dex (10–90%: ×13) | 0.39 dex (×9) | — |
| correlation of the constant with galaxy size R_eff (quality cut) | **−0.50** (ρ_t ∝ R_eff^−0.67) | +0.10 | — |

Reading:
- The rule does capture most of the mass discrepancy: residuals drop from 0.53 to 0.24 dex with *one* universal ρ_t.
  The best global value, 3–4e-24 g/cm³, matches the paper's quoted 2–5e-24.
- It is clearly worse than the RAR on the same data and with the same freedom: worse globally and in about 70% of individual galaxies.
- The per-galaxy ρ_t spreads by ×13 (10–90%), not the "factor of about four" the paper quotes for its handful of galaxies.
  It also tracks galaxy size, while g† does not. That is what you would expect if the true regularity is an
  *acceleration* scale: at fixed acceleration, ρ ≈ g/(4πG R), so a density threshold has to shrink as size grows.
  The paper's own remark that the turn-off acceleration ≈ a₀, and its proposed 1/size rescaling of ρ_t (Reticulum II),
  point the same way. Multiplying ρ_t by R_eff only reduces the spread from 0.45 to 0.40 dex.
- Caveats: the spherical approximation is applied to disks (as in the paper); there is no M/L or distance
  marginalisation (this inflates the per-galaxy spread for *both* models); points are unweighted; shells with negative density are left
  unmodified. Shell-mean densities instead of derivatives (`shell` mode) give the same numbers to ±0.01 dex.
