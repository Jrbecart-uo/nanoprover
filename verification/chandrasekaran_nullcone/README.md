# Partial kernel check: Chandrasekaran, "An algebraic quantization of gravity from the null cone"

arXiv:2611.34924v1 (25 Nov 2026), hep-th, 54 pages + appendices. Checked 2026-11-27 from the arXiv TeX source.

`NullCone.lean`: 16 theorems, PASS under the REPL (full `import Mathlib`, Lean v4.32.0-rc1); every theorem prints
`[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide`. `numcheck.py`: two numerical checks.

**Scope.** This is a *partial* check of the elementary mathematics: the self-contained algebra and calculus steps
listed below. It does not check the construction (reduced phase space, quantization, type I factor, convergence
of the sums over intermediate states, finiteness of the diamond Hilbert space, the one-loop determinant, the
derivation of the semiclassical Einstein equations). A pass means "this formula follows from the ones before it".
Sections read in full: 2.1, 3.3 (Raychaudhuri part), 4.2–4.4, 5.1 (start), 5.3, 6.2. The rest was skimmed or not read.

## Verified
| Paper | Statement | Lean / script |
|---|---|---|
| (2.4a,b) | JT clock: λ = L∫sec, u = L tan σ = L sinh(λ/L) (arsinh∘tan is an antiderivative of sec, zero at 0) | `eq2_4_clock`, `eq2_4_clock_zero` |
| (2.4c) | slope ∂_λ[L sinh(λ/L)] = cosh(λ/L), giving the normalised clock | `eq2_4c_slope` |
| (3.25c–f) | Raychaudhuri in (ϱ, q̄): Θ′ + Θ²/2 + σσ = 0 ⇔ ϱ″ + (ϱ/8)(∂q̄)² = 0 | `eq3_25f` |
| (3.26a) | ∂_v log ∂_uϱ = −(v/8)(∂_v q̄)² | `eq3_26a` |
| (5.21c) | clock ≥ (1−ε)√(A/4π), discrete Cauchy–Schwarz form | `eq5_21c_discrete` |
| (5.55a) | logarithmic slope of (1/ℓ)∫Z equals ū/(ℓ−ū) | `eq5_55a` |
| (5.59) | log(ℓ/ℓ₀) = ½ log s + log((ℓ/r_h) ℓ_P/(√π ℓ₀)) with s = πr_h²/ℓ_P² | `eq5_59` |
| (5.60) | u = u²/ℓ + ∫_u^ℓ (u/t)² dt | `eq5_60` |
| (5.61) | q = x²(2−q) ⇒ q = 2x²/(1+x²), q/(2(1−q)) = x²/(1−x²) | `eq5_61` |
| (5.67c) | 53/(45(4π)²)·8π·8π·½ = 106/45 | `eq5_67c` |
| (5.68)–(5.69) | q = 257/302 ⇔ q/(2(1−q)) = 106/45 + ½; fixed-mass coefficient 106/45 | `eq5_68`, `eq5_69`, `q_to_x` |
| (4.33) | each mode contributes (1/2s²)/k², so the sum is Li₂(e^{−2i/s})/(2s²) | `eq4_33_term` |
| (4.34) | the cubic term in G_N is −i/(s³k) per mode, hence −(i/s³) log N | `eq4_34_term` |
| (5.66) | ∫₀^∞ exp(−(s−s_b)²/(4s_b)) ds_b/√(4πs_b) = 1 for every s > 0 (Cauchy–Schlömilch integral) | `numcheck.py`: 1.0000000000 at six values of s |
| after (4.34) | the resummed amplitude has the finite term −i log s/s³ | `numcheck.py`: Im part matches (1/s³)(log 2 − 1 − log s) to 6 digits |

## Findings
- **No error found** in the steps checked.
- (5.66) is exact, not approximate, although the Gaussian in s_b is cut at s_b = 0. The substitution s_b = t² turns it
  into a Cauchy–Schlömilch integral. The paper states it without comment.
- "−i log s/s³" after (4.34) is the leading term. The full coefficient of 1/s³ is −i(log s + 1 − log 2).
- (5.69) matches the coefficient 106/45 that the paper attributes to Sen (2013). Sen's paper itself was not re-read here.

## Not checked
Everything not in the table. In particular the central claims: finiteness of the Hilbert space of a bounded causal
diamond (Section 5.2), the Bekenstein–Hawking term from the boost weight (5.23), the one-loop coefficient 53/45
taken from the cited heat-kernel literature, and Section 6.
