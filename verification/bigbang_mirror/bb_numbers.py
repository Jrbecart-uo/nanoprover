#!/usr/bin/env python3
"""Numerical validation for HYPOTHESES.md (pure stdlib).  SI units; entropies in units of k."""
import math
G, c, hbar, kB = 6.67430e-11, 2.99792458e8, 1.054571817e-34, 1.380649e-23
lp = math.sqrt(G * hbar / c**3); tp = lp / c
yr = 3.15576e7; Mpc = 3.0857e22

print("== H5: room (horizon bound) versus content (radiation entropy), radiation era ==")
def rad(t, g):
    """independent route: temperature from Friedmann, entropy density, volume inside the cone of radius 2ct"""
    rho = 3 / (32 * math.pi * G * t**2)                       # mass density, H = 1/2t
    T = (rho * c**2 * 30 * (hbar * c)**3 / (math.pi**2 * g)) ** 0.25 / kB
    s = (2 * math.pi**2 / 45) * g * (kB * T / (hbar * c))**3  # entropy density / k
    R = 2 * c * t
    S_rad = s * 4 / 3 * math.pi * R**3
    S_bound = math.pi * R**2 / lp**2
    return T, S_rad, S_bound
coef = (8 / 3) * (2 * math.pi**2 / 45) * (90 / (32 * math.pi**3)) ** 0.75
print(f"closed form: S_rad/S_bound = {coef:.4f} * g^(1/4) * sqrt(t_p/t)")
for t, g, lab in [(tp, 106.75, "Planck time"), (1e-36, 106.75, "1e-36 s"), (1e-10, 106.75, "electroweak"),
                  (1.0, 10.75, "1 s (BBN)"), (1.6e12, 3.36, "equality ~5e4 yr")]:
    T, Sr, Sb = rad(t, g)
    print(f"  t={t:9.2e} s ({lab:16s}) T={T:9.2e} K  S_rad={Sr:9.2e}  S_bound={Sb:9.2e}  ratio={Sr/Sb:9.2e}"
          f"  closed form={coef * g**0.25 * math.sqrt(tp / t):9.2e}")
for g in (2.0, 106.75):
    print(f"  saturation (ratio = 1) at t = {coef**2 * math.sqrt(g):.3f} t_p for g = {g}")

print("\n== H2/H3: light cones (numerical integration, independent of the closed forms) ==")
def comoving(p, t0, t1, n=200000):
    # int dt / t^p by substitution t = x^k to tame the endpoint
    tot = 0.0; h = (t1 - t0) / n
    for i in range(n):
        tt = t0 + (i + 0.5) * h; tot += h / tt**p
    return tot
for p, lab in [(0.5, "radiation"), (2 / 3, "dust"), (1 / 3, "stiff w=1")]:
    t = 1.0
    r = (t ** (1 - p)) / (1 - p)                 # closed form checked in Lean
    rnum = comoving(p, 1e-12, t)
    varrho = t**p * r; hub = t / p
    print(f"  {lab:10s} p={p:.3f}: cone radius {varrho:.4f} t (numeric {t**p * rnum:.4f}), Hubble radius {hub:.4f} t, ratio {varrho / hub:.4f}")
# dust: where does the past cone of the apparent-horizon sphere close?
p = 2 / 3; t = 1.0; target = (t / p) / t**p
lo, hi = 1e-9, 1.0
for _ in range(60):
    mid = (lo + hi) / 2
    if comoving(p, mid, t, 20000) > target: lo = mid
    else: hi = mid
print(f"  dust: past cone of the apparent horizon closes at t1 = {lo:.5f} t   (Lean: t/8 = 0.12500)")
# capped clock, radiation
for eps in (0.5, 0.1, 0.01, 1e-4):
    p = 0.5; t = 1.0
    ustar = t * eps**(-p) * (1 - eps**(1 + p)) / ((1 - p) * (1 + p)); rhoS = t / (1 - p)
    print(f"  radiation, cap at eps={eps:7.0e}: clock u* = {ustar:9.3f} t  >= (1-eps) rho_S = {(1 - eps) * rhoS:.3f} t   (u* grows as eps^-1/2)")

print("\n== H4: apparent-horizon entropy in LCDM (H0=67.4, Om=0.315, Or=9.2e-5) ==")
H0 = 67.4e3 / Mpc; Om, Or = 0.315, 9.2e-5; OL = 1 - Om - Or
def Hof(a): return H0 * math.sqrt(Or / a**4 + Om / a**3 + OL)
def S_AH(a): return math.pi * (c / Hof(a))**2 / lp**2
prev = 0
for a in (1e-9, 1e-6, 1e-3, 0.1, 0.5, 1.0, 2.0, 10.0, 1e3):
    S = S_AH(a); print(f"  a={a:8.1e}: S_AH = {S:9.3e}  {'(increasing)' if S > prev else '(DECREASING!)'}"); prev = S
print(f"  de Sitter limit 3 pi/(Lambda lp^2) = {S_AH(1.0) / OL * (Hof(1.0)/H0)**2:9.3e}")
ok = all(S_AH(10 ** (x / 100)) < S_AH(10 ** ((x + 1) / 100)) for x in range(-900, 300))
print("  monotone on a in [1e-9, 1e3]:", ok)

print("\n== H7: fluctuations of order 1/sqrt(S) versus the observed primordial amplitude ==")
As = 2.1e-9
print(f"  observed scalar amplitude A_s = {As:.2e}  (delta ~ {math.sqrt(As):.1e})")
for t, lab in [(1.0, "1 s"), (1e11, "~3000 yr"), (1.2e13, "recombination")]:
    S = math.pi * (2 * c * t)**2 / lp**2
    print(f"  no inflation, horizon entry at t={t:8.1e} s ({lab}): 1/S = {1 / S:9.2e}  -> short of A_s by 10^{math.log10(As * S):.0f}")
print(f"  with inflation: A_s = 1/(eps S_dS)  =>  eps*S_dS = {1 / As:.3e}")
for r in (0.036, 0.01, 0.001):
    S = 16 / (r * As); H = math.sqrt(math.pi / S) / tp
    rho_e = 3 * H**2 * c**2 / (8 * math.pi * G)                 # energy density, J/m^3
    E = (rho_e * (hbar * c)**3) ** 0.25 / 1.602176634e-10          # rho^(1/4) in GeV
    print(f"  r = {r:6.3f}: S_dS = 16/(r A_s) = {S:9.2e},  H = {H:9.2e} 1/s = {H * tp:8.1e} / t_p,  energy scale ~ {E:8.1e} GeV")

print("\n== Closed exit: curvature left today after a closed de Sitter bounce + inflation (Curvature.lean) ==")
print("   assumptions: constant H during inflation, instant reheating, entropy conservation, g_reh=106.75, g_s0=3.91")
T0 = 2.7255; g_reh, g_s0 = 106.75, 3.91
for r in (0.036, 0.01, 0.001, 1e-5):
    S = 16 / (r * As); Hinf = math.sqrt(math.pi / S) / tp                 # 1/s
    rho_e = 3 * Hinf**2 * c**2 / (8 * math.pi * G)
    Treh = (rho_e * 30 * (hbar * c)**3 / (math.pi**2 * g_reh)) ** 0.25 / kB
    ratio = (g_s0 / g_reh) ** (1 / 3) * T0 / Treh                         # a_end / a_0
    X = (ratio * Hinf / H0) ** 2
    Nstar = 0.5 * math.log(X)
    line = f"  r={r:7.0e}: T_reh={Treh*kB/1.602e-10:8.2e} GeV, N* = {Nstar:5.2f} e-folds;  N_total needed for |Omega_K| ="
    for eps in (0.044, 0.004, 1e-3, 1e-4):
        line += f"  {eps:g}: {0.5 * math.log(1 + X / eps):5.2f}"
    print(line)
print("   extra e-folds beyond N* that still leave |Omega_K| >= eps:  " +
      ", ".join(f"{eps:g}: {0.5*math.log(1/eps):.2f}" for eps in (0.044, 0.004, 1e-3, 1e-4)))
print("   after 10 extra e-folds |Omega_K| = %.1e; after 20: %.1e" % (math.exp(-20), math.exp(-40)))

print("\n== Flat exit: duration of a bounce if negative energy is limited (Bounce.lean) ==")
print("   Planck units. QI scaling: rho+P >= -K/tau^4 with K = 1/(64 pi^2) per massless scalar (Fewster-Roman, Gaussian sampling)  =>  tau^3 <= 4 pi K / H")
print("   SNEC scaling: rho+P >= -B/(G tau^2)  =>  tau <= 4 pi B / H")
K1 = 1 / (64 * math.pi**2)
for r in (0.036, 0.01, 0.001):
    S = 16 / (r * As); Hp = math.sqrt(math.pi / S)          # H in units of 1/t_p
    line = f"  r={r:6.3f}: H = {Hp:8.2e}/t_p (Hubble time {1/Hp:8.2e} t_p);  QI-limited duration:"
    for nf in (1, 100, 10000):
        tau = (4 * math.pi * K1 * nf / Hp) ** (1 / 3)
        line += f"  {nf} fields: {tau:6.1f} t_p"
    line += f";  SNEC-limited (B=1/32pi): {4 * math.pi / (32 * math.pi) / Hp:8.2e} t_p = {1/8:.3f} Hubble times"
    print(line)
print("   budget: integral of (rho+P) dt needed = H/(4 pi) in Planck units, e.g. %.2e for r=0.01" % (math.sqrt(math.pi * 0.01 * As / 16) / (4 * math.pi)))

print("\n== Quantum door: how the two wave functions weight the length of inflation (Quantum.lean) ==")
print("   exponent 2S = pi/(G H^2) = de Sitter entropy S_dS at the start of inflation; no-boundary weight e^{+S_dS}, tunnelling e^{-S_dS}")
Nc = 60.0   # e-folds at which the CMB scale left the horizon (convention)
def S_quad(N):  return 2 * Nc**2 / (As * N)                       # V = m^2 phi^2 / 2, normalised to A_s at Nc
def S_star(N):                                                     # Starobinsky plateau, V = V0 (1 - 3/(4N))^2
    Sc = 4 * Nc**2 / (3 * As)
    return Sc * (1 - 3 / (4 * Nc))**2 / (1 - 3 / (4 * N))**2
for name, Sf in (("quadratic", S_quad), ("Starobinsky plateau", S_star)):
    N0 = 61.0
    dS = Sf(N0 + 1) - Sf(N0)
    print(f"  {name:20s}: S_dS(N=61) = {Sf(N0):.3e};  change per extra e-fold = {dS:.3e}")
    for extra, lab in ((2.76, "|Omega_K| < 0.004 (today's limit)"), (4.61, "|Omega_K| < 1e-4 (floor)")):
        d = Sf(N0 + extra) - Sf(N0)
        print(f"      no-boundary weight of inflation long enough for {lab:34s} relative to the minimum: e^({d:.2e}) = 10^({d / math.log(10):.2e});"
              f"  with volume weighting e^(3N): 10^({(d + 3 * extra) / math.log(10):.2e})")
    # tunnelling: weight of staying within the detectable window relative to very long inflation
    Nbig = 1e4
    d = -(Sf(N0 + 4.61) - Sf(Nbig))
    print(f"      tunnelling weight of inflation short enough to leave |Omega_K| > 1e-4, relative to N = 1e4: 10^({d / math.log(10):.2e})")
    # where volume weighting would win: |dS/dN| < 3
    N = N0
    while abs(Sf(N + 1) - Sf(N)) > 3 and N < 1e12: N *= 1.5
    print(f"      volume weighting (3 per e-fold) overtakes the no-boundary slope only beyond N ~ {N:.1e} e-folds")
