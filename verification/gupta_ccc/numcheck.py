"""Independent numeric cross-check (plain quadrature, no closed form) of Gupta, Symmetry 18 (2026) 300, §4."""
import math
def simpson(f, a, b, n=200000):
    h = (b - a) / n
    s = f(a) + f(b) + sum((4 if i % 2 else 2) * f(a + i * h) for i in range(1, n))
    return s * h / 3
g = lambda u: u**2 / math.sqrt(u * (1 + u)**3)          # integrand of Eqs. (37),(39)
Msun, kpc, pc = 1.98847e33, 3.0857e21, 3.0857e18
# --- JWST-ER1, Eqs. (35)-(37)
ra, RE, Mb = 0.79, 6.6, 1.3e11
outer = simpson(g, 1, RE / ra) / math.sqrt(2)
print(f"ER1  Mo(ra..RE)/Mb = {outer:.4f}  (paper 3.67)")
print(f"ER1  Mb(<RE)/Mb    = {RE**2/(RE+ra)**2:.4f}  (paper 0.80)")
tot = outer + 0.25
print(f"ER1  Mo(<RE) = {tot:.3f} Mb = {tot*Mb:.3e} Msun   (paper: 3.92 Mb = 4.1e11; 3.92*1.04e11 = {3.92*1.04e11:.3e})")
print(f"ER1  rho_t = {Mb*Msun/(16*math.pi*(ra*kpc)**3):.3e} g/cm3 (paper 352e-24)")
# --- Reticulum II, Eqs. (38)-(39)
Mb2, rho = 2.4e3, 1.52e-22
ra2 = (Mb2 * Msun / (16 * math.pi * rho))**(1/3) / pc
print(f"Ret2 ra = {ra2:.3f} pc  (paper 1.28 pc)")
for r in (1.28, ra2):
    m = simpson(g, 1, 55 / r) / math.sqrt(2)
    print(f"Ret2 ra={r:.2f} pc: Mo(ra..r1/2)/Mb = {m:.2f}, total = {(m+0.25)*Mb2:.3e} Msun")
print(f"Ret2 Mdyn/Mb = {5.6e5/Mb2:.0f} (range {3.2e5/Mb2:.0f}-{8.0e5/Mb2:.0f})")
# --- misc
print(f"JADES-GS-z14-0: 260 pc * 15.18^0.93 = {260*15.18**0.93:.0f} pc (paper 3172)")
print(f"Fig.7 rho_t: 5.74e16 h^2 Msun/Mpc^3 (h=0.72) = {5.74e16*0.72**2*Msun/(1e3*kpc)**3:.3e} g/cm3 (paper 2.0e-24)")
X=0.8; print(f"CCC+TL Hx/H0 from Eq.(20) = {2/(2+(1-X)*(3-X)):.4f} (paper 0.82); (Hx(1-X))^2/H0^2 = {(0.82*0.2)**2:.4f} (paper 0.027)")
