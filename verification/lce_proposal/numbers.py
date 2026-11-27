#!/usr/bin/env python3
"""Numbers for PROPOSAL.md. Pure stdlib. Run: python3 -P numbers.py
Three rules are compared for each instrument:
  LCE    : dL^2 = lp^2 L^2 / a            (patch-wise capacity = entropy; this proposal)
  VZ     : dL^2 = lp L / (4 pi)           (Verlinde-Zurek scaling, as a single smooth mode)
  BLOCK  : dL^2 = lp L^3 / a              (VZ total built from independent blocks; theorem block_nogo)
Time structure (assumption A6): the screen refreshes once per light-crossing time tau = L/c, so
the one-sided strain PSD is flat below ~c/L at S_h = 2 (dL/L)^2 tau.  This is a modelling
choice; it sets the comparison with a quoted amplitude spectral density (ASD)."""
import math
lp, c, tp = 1.616255e-35, 2.99792458e8, 5.391247e-44

def asd(dL2, L):            # strain ASD [1/sqrt(Hz)] under A6
    return math.sqrt(2 * dL2 / L**2 * L / c)

# name, arm L [m], beam radius w [m] (1/e^2 intensity), quoted strain-noise ASD [1/sqrtHz], note
inst = [
 ("LIGO L1 (4 km)",     4000.0, 0.062,  5.0e-24, "O3 at 100 Hz (LIGO-T2000012); ETM beam radius (arXiv:1411.4547)"),
 ("GEO600",              600.0, 0.025,  2e-22,   "UNVERIFIED order-of-magnitude inputs"),
 ("Holometer (39 m)",    39.06, 0.004,  1.16e-22,"limit PSD < 0.25 t_p, 1-2 MHz (arXiv:1512.01216); beam radius UNVERIFIED"),
 ("GQuEST (5 m, design)",  5.0, 0.003,  5.8e-23, "design: alpha=1 peak signal 2.9e-22 m/rtHz at 15.6 MHz (arXiv:2404.07524)"),
]
print(f"{'instrument':22s} {'a [m^2]':>9s} | {'LCE dL':>9s} {'LCE ASD':>9s} | {'VZ dL':>9s} {'VZ ASD':>9s} | {'BLOCK dL':>9s} {'BLOCK ASD':>9s} | {'noise':>8s}  LCE margin")
for name, L, w, noise, note in inst:
    a = math.pi * w * w
    r = {"LCE": lp**2 * L**2 / a, "VZ": lp * L / (4*math.pi), "BLOCK": lp * L**3 / a}
    A = {k: asd(v, L) for k, v in r.items()}
    print(f"{name:22s} {a:9.2e} | {math.sqrt(r['LCE']):9.2e} {A['LCE']:9.2e} | {math.sqrt(r['VZ']):9.2e} {A['VZ']:9.2e} |"
          f" {math.sqrt(r['BLOCK']):9.2e} {A['BLOCK']:9.2e} | {noise:8.1e}  10^{math.log10(noise/A['LCE']):.1f}   [{note}]")

print("\nVZ strain ASD under A6 is sqrt(2 lp/(4 pi c)) = sqrt(tp/(2 pi)) = %.2e /sqrtHz for every L" % math.sqrt(tp/(2*math.pi)))

print("\nFresnel-limited probes (a = lambda*L): dL = lp*sqrt(L/lambda); crossover lambda_c = (lp^2 L)^(1/3)")
pc = 3.0857e16
for name, L in [("1 m", 1.0), ("1 AU", 1.496e11), ("10 kpc", 1e4*pc), ("1 Gpc", 1e9*pc), ("Hubble radius", 1.37e26)]:
    lc = (lp**2 * L) ** (1/3)
    E = 1.23984e-6 / lc     # eV
    print(f"  L = {name:14s} lambda_c = {lc:9.2e} m   (photon energy {E:9.2e} eV)")
for name, lam in [("optical 500 nm", 5e-7), ("1 keV X-ray", 1.24e-9), ("1 GeV", 1.24e-15), ("1 TeV", 1.24e-18)]:
    L = 1e9*pc; dL = lp*math.sqrt(L/lam)
    print(f"  1 Gpc, {name:15s}: dL = {dL:9.2e} m, phase 2pi dL/lambda = {2*math.pi*dL/lam:9.2e} rad, time jitter {dL/c:8.1e} s, tilt ~ lp/lambda = {lp/lam:8.1e} rad")

# Realisability: one two-level cell with capacity = entropy
def S(p): return -p*math.log(p) - (1-p)*math.log(1-p)
def C(p): return p*(1-p)*math.log((1-p)/p)**2
lo, hi = 1e-6, 0.5 - 1e-9
assert C(lo) > S(lo) and C(hi) < S(hi)
for _ in range(200):
    mid = (lo+hi)/2
    if C(mid) > S(mid): lo = mid
    else: hi = mid
p = (lo+hi)/2
print(f"\nTwo-level cell with Var(-ln rho) = S: p = {p:.6f}, modular gap ln((1-p)/p) = {math.log((1-p)/p):.4f}, entropy per cell s0 = {S(p):.4f} nat")
print(f"  -> cell area 4 lp^2 s0 = {4*S(p):.3f} lp^2")

# ---------------------------------------------------------------------------------------------
# Search for a positive test (item 2).  Two general ceilings, both from the Fresnel limit a >= lambda*L:
#   (i)  strain ASD under A8 (refresh time L/v):  ASD <= lp*sqrt(2/(v*lambda))   [theorem fresnel_psd_bound for v=c]
#        for a matter wave v*lambda = h/m, so ASD <= lp*sqrt(2m/h): heavier is better.
#   (ii) phase jitter per pass: dphi = 2 pi lp sqrt(L) / lambda^(3/2); it reaches 1 rad at
#        lambda_1 = (2 pi lp)^(2/3) L^(1/3), i.e. momentum p_1 = h/lambda_1.
# Probe parameters below are typical values quoted FROM MEMORY (not re-verified against papers).
h = 6.62607015e-34
print("\nPositive-test survey (Fresnel-limited probes; parameters from memory, order of magnitude)")
print(f"{'probe':38s} {'lambda [m]':>10s} {'L [m]':>8s} {'dL [m]':>9s} {'dphi [rad]':>10s} {'ASD ceiling':>11s}")
probes = [  # name, wavelength, path, speed
 ("laser 1064 nm (LIGO-like)",            1.064e-6, 4000.0, c),
 ("X-ray 0.1 nm interferometer",          1.0e-10,  1.0,    c),
 ("Moessbauer 14.4 keV photon",           8.6e-11,  1.0,    c),
 ("thermal neutron 2 A",                  2.0e-10,  0.1,    1978.0),
 ("Cs atom fountain (v ~ 4 m/s)",         7.5e-10,  10.0,   4.0),
 ("25 kDa molecule (53 fm, 2 m)",         5.3e-14,  2.0,    300.0),
 ("hypothetical 1e-17 kg at 1 mm/s",      6.6e-14,  1.0,    1e-3),
]
for name, lam, L, v in probes:
    dL = lp * math.sqrt(L / lam); dphi = 2 * math.pi * dL / lam; ceil = lp * math.sqrt(2 / (v * lam))
    print(f"{name:38s} {lam:10.2e} {L:8.1f} {dL:9.2e} {dphi:10.2e} {ceil:11.2e}")
for L in (1.0, 100.0):
    lam1 = (2 * math.pi * lp) ** (2 / 3) * L ** (1 / 3); p1 = h / lam1
    print(f"  dphi = 1 rad at L = {L:5.0f} m needs lambda = {lam1:.2e} m, momentum {p1:.2e} kg m/s "
          f"(photon energy {p1 * c / 1.602e-19:.2e} eV; or a mass of {p1 / 1e-3:.2e} kg moving at 1 mm/s)")
print("  record matter-wave mass ~4e-23 kg (25 kDa); best strain sensitivity anywhere ~5e-24 /sqrtHz (LIGO)")
