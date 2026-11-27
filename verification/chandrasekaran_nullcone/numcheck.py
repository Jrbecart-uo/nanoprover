#!/usr/bin/env python3
"""Numerical checks for two statements of arXiv:2611.34924 that are not kernel-checked. Pure stdlib."""
import math, cmath

# (5.66): for every s > 0,  int_0^inf exp(-(s-sb)^2/(4 sb)) dsb / sqrt(4 pi sb) = 1   (sigma_s^2 = 2 sb).
# Substituting sb = t^2 gives (1/sqrt(pi)) int_0^inf exp(-(t - s/t)^2/4) dt: a Cauchy-Schloemilch (Glasser) integral.
def I(s, n=400000, T=80.0):
    h = T / n; tot = 0.0
    for i in range(1, n + 1):
        t = (i - 0.5) * h
        tot += math.exp(-((t - s / t) ** 2) / 4)
    return tot * h / math.sqrt(math.pi)
for s in (0.01, 0.5, 1.0, 7.3, 100.0, 900.0):
    print(f"(5.66) s={s:7.2f}: integral = {I(s):.10f}")

# (4.33)-(4.34): Li2(e^{-2i/s})/(2 s^2) has the term (-i/s^3) log s at large s.
def li2(z, n=2000000):
    return sum(z ** k / k ** 2 for k in range(1, n + 1))
for s in (50.0, 200.0, 1000.0):
    th = 2 / s
    val = li2(cmath.exp(-1j * th), 400000) / (2 * s * s)
    pred_im = (th * (math.log(th) - 1)) / (2 * s * s)       # Im Li2(e^{-i th}) = -Cl2(th) ~ th log th - th
    print(f"(4.33) s={s:6.0f}: Im = {val.imag:.6e}   (i/s^3)(log 2 - 1 - log s) = {pred_im:.6e}   -log(s)/s^3 = {-math.log(s)/s**3:.6e}")
