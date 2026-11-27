#!/usr/bin/env python3
"""Solvable-model test of H6 for EQUAL-TIME strips (needs numpy).
Free fermions on an Lx x Ly square lattice with pi flux (lattice Dirac fermion) and a staggered mass m,
open in x, periodic in y, half filling. Region A = {x < Lx/2}; the entangling surface is the line x = Lx/2.
The modular Hamiltonian is K = sum_ij h_ij c_i^+ c_j with h = log((1-G)/G), G the correlation matrix on A.
A "patch" a is a strip of the entangling line, y in [y0, y0+w).  K_a = c^+ h_a c with h_a = (P_a h + h P_a)/2,
so that sum_a K_a = K exactly.  Wick: Cov(K_a, K_b) = Tr(h_a (1-G) h_b G).
H6 would say Var(K_a) = S_a = S*w/Ly and Cov(K_a, K_b) = 0 for disjoint strips."""
import sys, numpy as np

def run(Lx, Ly, m, clip=1e-12, widths=(1, 2, 4, 8)):
    N = Lx * Ly
    idx = lambda x, y: x * Ly + (y % Ly)
    H = np.zeros((N, N))
    for x in range(Lx):
        for y in range(Ly):
            i = idx(x, y)
            H[i, i] = m * (-1) ** (x + y)
            if x + 1 < Lx:
                j = idx(x + 1, y); H[i, j] = H[j, i] = -1.0
            j = idx(x, y + 1); t = -1.0 * (-1) ** x
            H[i, j] += t; H[j, i] += t
    e, U = np.linalg.eigh(H)
    occ = U[:, : N // 2]
    gap = e[N // 2] - e[N // 2 - 1]
    G = occ @ occ.T
    A = [idx(x, y) for x in range(Lx // 2) for y in range(Ly)]
    GA = G[np.ix_(A, A)]
    nu, V = np.linalg.eigh(GA)
    nu = np.clip(nu, clip, 1 - clip)
    hval = np.log((1 - nu) / nu)
    h = (V * hval) @ V.T
    S = float(-(nu * np.log(nu) + (1 - nu) * np.log(1 - nu)).sum())
    C = float((hval ** 2 * nu * (1 - nu)).sum())
    ys = np.array([y for x in range(Lx // 2) for y in range(Ly)])
    xs = np.array([x for x in range(Lx // 2) for y in range(Ly)])
    def hpatch(mask):
        P = mask.astype(float)
        return 0.5 * (P[:, None] * h + h * P[None, :])
    oneG = np.eye(len(A)) - GA
    cov = lambda ha, hb: float(np.trace(ha @ oneG @ hb @ GA))
    print(f"Lx={Lx} Ly={Ly} m={m} gap={gap:.3f} clip={clip:g}:  S={S:.4f}  Var K={C:.4f}  kappa=C/S={C/S:.4f}  S per site of line={S/Ly:.4f}")
    for w in widths:
        ha = hpatch((ys < w)); hb = hpatch((ys >= w) & (ys < 2 * w)); hc = hpatch((ys >= Ly // 2) & (ys < Ly // 2 + w))
        Sa = S * w / Ly; Ca = C * w / Ly
        va = cov(ha, ha)
        print(f"  w={w:2d}: Var(K_a)={va:10.3f}   extensive share C*w/Ly={Ca:7.3f}   ratio={va/Ca:8.2f}   "
              f"Cov(adjacent)={cov(ha, hb):10.3f}   Cov(opposite)={cov(ha, hc):9.2e}")
    # where does the excess come from? variance of the strip restricted to depth d from the entangling line
    w = 4
    for d in (1, 2, 4, Lx // 2):
        mask = (ys < w) & (xs >= Lx // 2 - d)
        ha = hpatch(mask)
        print(f"  w=4, strip truncated to depth {d}: Var={cov(ha, ha):10.3f}")

if __name__ == "__main__":
    run(12, 32, 0.5)
    run(16, 32, 0.5)
    run(16, 48, 0.5)
    run(16, 32, 0.5, clip=1e-10)
    run(16, 32, 1.0)
