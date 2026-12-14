"""Test Gupta's CCC galaxy prescription (Symmetry 18 (2026) 300, Eqs. 24-27, 34) on all 175 SPARC galaxies,
head-to-head with McGaugh's radial acceleration relation (RAR/MOND), using the SAME data, the SAME fixed
mass-to-light ratios (0.5 disk, 0.7 bulge, as in the paper) and the SAME number of free parameters.

CCC rule (paper): spherical shells; where the shell's apparent density rho_o >= rho_t, baryons only (X=0);
where rho_o < rho_t, rho_o = rho_t (1-X)^2 and rho_b = rho_t (1-X)^4 = rho_o^2 / rho_t   (i.e. rho_o = sqrt(rho_t rho_b)).
  inverse  (paper's direction): observed -> predicted baryon mass M_bX(<R), compare with SPARC M_b(<R)
  forward  (prediction):        SPARC baryons -> predicted M_o(<R), compare with observed
RAR: g_obs = g_bar / (1 - exp(-sqrt(g_bar/g+))), applied pointwise (g = G M(<R)/R^2, so residuals are in the
same quantity: log10 of enclosed-mass ratio = log10 of V^2 ratio).

Usage: python3 -I sparc_test.py DATA_DIR      (DATA_DIR holds rotmod/*.dat and SPARC_Lelli2016c.mrt)
"""
import sys, os, math, glob
import numpy as np

G = 4.30091e-6                       # kpc (km/s)^2 / Msun
RHO_CGS = 1.98847e33 / 3.08568e21**3  # (Msun/kpc^3) -> g/cm^3
ACC_SI = 1e6 / 3.08568e19            # (km/s)^2/kpc -> m/s^2
YD, YB = 0.5, 0.7

def load(datadir):
    meta = {}
    with open(os.path.join(datadir, "SPARC_Lelli2016c.mrt")) as fh:
        for line in fh:
            f = line.split()
            if len(f) < 18:
                continue
            try:
                meta[f[0]] = dict(Inc=float(f[5]), L=float(f[7]), Reff=float(f[9]), Rdisk=float(f[11]),
                                  Vflat=float(f[15]), Q=int(f[17]))
            except ValueError:
                pass
    gals = {}
    for f in sorted(glob.glob(os.path.join(datadir, "rotmod", "*_rotmod.dat"))):
        name = os.path.basename(f).replace("_rotmod.dat", "")
        a = np.loadtxt(f, comments="#", usecols=range(6), ndmin=2)
        R, Vo, eV, Vg, Vd, Vb = a.T
        Vbar2 = Vg * np.abs(Vg) + YD * Vd * np.abs(Vd) + YB * Vb * np.abs(Vb)
        ok = R > 0
        gals[name] = dict(R=R[ok], Vo=Vo[ok], eV=eV[ok], Vbar2=Vbar2[ok], meta=meta.get(name))
    return gals

def shells(R, M):
    """mass and mean density of shells [R_{i-1}, R_i] (R_0 = 0)."""
    Rp = np.concatenate([[0.0], R]); Mp = np.concatenate([[0.0], M])
    dM = np.diff(Mp); vol = 4 / 3 * math.pi * np.diff(Rp**3)
    return dM, dM / vol

METHOD = "deriv"   # "deriv": paper's pointwise rho = dM/(4 pi R^2 dR) + trapezoid integration; "shell": shell means

def _transform(R, M, rule):
    """apply a density rule rho -> rho' and re-integrate the enclosed mass."""
    if METHOD == "shell":
        dM, rho = shells(R, M)
        return np.cumsum(dM * rule(rho))
    rho = np.gradient(M, R) / (4 * math.pi * R**2)
    rho_new = rho * rule(rho)
    # innermost sphere [0, R_1]: mean density rule
    rho0 = M[0] / (4 / 3 * math.pi * R[0]**3)
    M0 = M[0] * rule(np.array([rho0]))[0]
    integ = 4 * math.pi * R**2 * rho_new
    return M0 + np.concatenate([[0.0], np.cumsum(0.5 * (integ[1:] + integ[:-1]) * np.diff(R))])

def ccc_inverse(g, rho_t):          # rho_t in Msun/kpc^3; returns predicted baryonic M(<R)
    Mo = g["Vo"]**2 * g["R"] / G
    return _transform(g["R"], Mo, lambda rho: np.where((rho < rho_t) & (rho > 0), rho / rho_t, 1.0))

def ccc_forward(g, rho_t):          # returns predicted observed M(<R) from baryons
    Mb = g["Vbar2"] * g["R"] / G
    return _transform(g["R"], Mb, lambda rho: np.where((rho < rho_t) & (rho > 0),
                                                       np.sqrt(rho_t / np.maximum(rho, 1e-30)), 1.0))

def rar_forward_g(gbar, gdag):
    x = np.sqrt(np.maximum(gbar, 1e-300) / gdag)
    return gbar / (-np.expm1(-x))

def rar_inverse_g(gobs, gdag):      # invert monotone RAR by bisection in log space
    lo = np.full_like(gobs, 1e-12); hi = gobs.copy()
    for _ in range(80):
        mid = np.sqrt(lo * hi)
        f = rar_forward_g(mid, gdag)
        lo = np.where(f < gobs, mid, lo); hi = np.where(f < gobs, hi, mid)
    return np.sqrt(lo * hi)

def residuals(g, model, direction, p):
    R = g["R"]; Mo = g["Vo"]**2 * R / G; Mb = g["Vbar2"] * R / G
    if model == "ccc":
        if direction == "inv":
            pred, ref = ccc_inverse(g, p), Mb
        else:
            pred, ref = ccc_forward(g, p), Mo
    else:
        if direction == "inv":
            pred, ref = rar_inverse_g(Mo * G / R**2, p) * R**2 / G, Mb
        else:
            pred, ref = rar_forward_g(Mb * G / R**2, p) * R**2 / G, Mo
    ok = (pred > 0) & (ref > 0)
    return np.log10(pred[ok] / ref[ok])

def rms(x): return float(np.sqrt(np.mean(x**2))) if len(x) else float("nan")

def scan(gs, model, direction, grid):
    best = None
    for p in grid:
        r = np.concatenate([residuals(g, model, direction, p) for g in gs])
        s = rms(r)
        if best is None or s < best[1]:
            best = (p, s, r)
    return best

def main(datadir, method="deriv"):
    global METHOD
    METHOD = method
    print(f"density estimator: {METHOD}")
    gals = load(datadir)
    names = sorted(gals)
    cut = [n for n in names if gals[n]["meta"] and gals[n]["meta"]["Q"] < 3 and gals[n]["meta"]["Inc"] >= 30]
    print(f"galaxies: {len(names)} (quality cut Q<3, Inc>=30: {len(cut)}); points: {sum(len(gals[n]['R']) for n in names)}")

    # --- sanity check against the paper's NGC 6503 example (rho_t = 5.17e-24 g/cm^3, R_t = 1.9 kpc)
    g = gals["NGC6503"]; rt = 5.17e-24 / RHO_CGS
    Mo6 = g["Vo"]**2 * g["R"] / G
    rho = np.gradient(Mo6, g["R"]) / (4 * math.pi * g["R"]**2)
    i = int(np.argmax(rho < rt))   # log-interpolate the crossing
    Rt = np.interp(math.log(rt), [math.log(rho[i]), math.log(rho[i-1])], [g["R"][i], g["R"][i-1]])
    VbX = np.sqrt(np.maximum(ccc_inverse(g, rt), 0) * G / g["R"])
    print(f"\nNGC6503 check: rho_o crosses rho_t at R = {Rt:.2f} kpc (paper: R_t = 1.9 kpc)")
    for Rq in (2.5, 5, 10, 15, 20):
        i = np.argmin(abs(g["R"] - Rq))
        print(f"   R={g['R'][i]:5.2f}  Vobs={g['Vo'][i]:6.1f}  Vb(SPARC)={math.sqrt(max(g['Vbar2'][i],0)):6.1f}  VbX(CCC)={VbX[i]:6.1f}")

    rho_grid = np.logspace(-27, -20, 281) / RHO_CGS          # g/cm^3 grid -> Msun/kpc^3
    gd_grid = np.logspace(-11.5, -9, 201) / ACC_SI            # m/s^2 grid  -> (km/s)^2/kpc

    for label, sel in (("ALL 175", names), (f"QUALITY CUT ({len(cut)})", cut)):
        gs = [gals[n] for n in sel]
        print(f"\n===== {label} =====")
        print("  one UNIVERSAL constant for all galaxies (0 free parameters per galaxy):")
        for d, dname in (("fwd", "forward  baryons->observed"), ("inv", "inverse  observed->baryons")):
            pc, sc, rc = scan(gs, "ccc", d, rho_grid)
            pm, sm, rm = scan(gs, "rar", d, gd_grid)
            print(f"   {dname}:  CCC rho_t={pc*RHO_CGS:.2e} g/cm3  rms={sc:.3f} dex  bias={np.mean(rc):+.3f} | "
                  f"RAR g+={pm*ACC_SI:.2e} m/s2  rms={sm:.3f} dex  bias={np.mean(rm):+.3f}")
        # null model: no dark component at all (M_obs = M_bar)
        r0 = np.concatenate([np.log10((g["Vo"]**2)[g["Vbar2"] > 0] / g["Vbar2"][g["Vbar2"] > 0]) for g in gs])
        print(f"   (null: baryons only, no CCC/MOND/DM: rms={rms(r0):.3f} dex, bias={np.mean(r0):+.3f})")

        print("  one constant PER GALAXY (forward direction):")
        rows = []
        for n in sel:
            g = gals[n]
            pc, sc, _ = scan([g], "ccc", "fwd", rho_grid)
            pm, sm, _ = scan([g], "rar", "fwd", gd_grid)
            rows.append((n, pc * RHO_CGS, sc, pm * ACC_SI, sm, g["meta"]))
        lr = np.log10([r[1] for r in rows]); lg = np.log10([r[3] for r in rows])
        sc_all = np.array([r[2] for r in rows]); sm_all = np.array([r[4] for r in rows])
        q = lambda a: np.percentile(a, [10, 50, 90])
        print(f"   CCC best rho_t: median {10**np.median(lr):.2e} g/cm3, scatter {np.std(lr):.2f} dex, "
              f"10-90% range x{10**(q(lr)[2]-q(lr)[0]):.0f};  median per-galaxy rms {np.median(sc_all):.3f} dex")
        print(f"   RAR best g+  : median {10**np.median(lg):.2e} m/s2,  scatter {np.std(lg):.2f} dex, "
              f"10-90% range x{10**(q(lg)[2]-q(lg)[0]):.0f};  median per-galaxy rms {np.median(sm_all):.3f} dex")
        print(f"   per-galaxy: CCC fits better in {np.sum(sc_all < sm_all)}/{len(rows)} galaxies")
        # does rho_t track galaxy properties? (a universal constant should not)
        for key in ("Reff", "Rdisk", "Vflat", "L"):
            x = np.array([r[5][key] if r[5] else np.nan for r in rows])
            ok = (x > 0) & np.isfinite(x)
            c1 = np.corrcoef(np.log10(x[ok]), lr[ok])[0, 1]; c2 = np.corrcoef(np.log10(x[ok]), lg[ok])[0, 1]
            sl = np.polyfit(np.log10(x[ok]), lr[ok], 1)[0]
            print(f"   corr(log {key:5s}, log rho_t) = {c1:+.2f} (slope {sl:+.2f})   corr(log {key:5s}, log g+) = {c2:+.2f}")
        # paper's suggestion: rho_t inversely proportional to galaxy size -> test rho_t * Reff
        x = np.array([r[5]["Reff"] if r[5] else np.nan for r in rows]); ok = x > 0
        print(f"   scatter of log(rho_t * Reff) = {np.std(lr[ok] + np.log10(x[ok])):.2f} dex (vs {np.std(lr[ok]):.2f} for rho_t)")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "deriv")
