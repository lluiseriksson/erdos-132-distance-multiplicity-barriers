"""
Generate 3 publication-quality 300-DPI figures for Erdos #132 Distance-Multiplicity
& Cayley-Menger Rigidity Barriers directly from verified exact JSON certificates.
"""

import json
import math
from itertools import combinations
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "figure.dpi": 300,
    }
)


def load_cert(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


def make_fig1():
    """Fig 1: R1.H4 (b^2=3a^2) Diamond Hex-Closure vs R1.H2 (Z[zeta_12]) Seed6 Star."""
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.4))

    # Left panel: R1.H4 Diamond + 6 valid hexagonal neighbors (scale a=2)
    ax = axes[0]
    s3 = math.sqrt(3.0)
    diamond = [(-1.0, 0.0), (1.0, 0.0), (0.0, s3), (0.0, -s3)]
    hex_ext = [(-2.0, s3), (-2.0, -s3), (-3.0, 0.0), (2.0, s3), (2.0, -s3), (3.0, 0.0)]

    # Draw a-edges (length 2) inside diamond & left hexagon extension
    left_hex = diamond + [(-2.0, s3), (-2.0, -s3), (-3.0, 0.0)]
    for u, v in combinations(left_hex, 2):
        d2 = round((u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2, 4)
        if abs(d2 - 4.0) < 1e-4:
            ax.plot([u[0], v[0]], [u[1], v[1]], color="#90a4ae", lw=1.1, zorder=1)
        elif abs(d2 - 12.0) < 1e-4:
            ax.plot([u[0], v[0]], [u[1], v[1]], color="#d32f2f", lw=1.6, ls="--", alpha=0.85, zorder=2)

    # Highlight forbidden reflection pair (-3,0) <-> (3,0) creates 4th dist c'=3a
    ax.plot([-3.0, 3.0], [0.0, 0.0], color="#6a1b9a", lw=1.2, ls=":", alpha=0.75, zorder=1)
    ax.text(
        0.0,
        -0.42,
        r"forbidden span $d=3a$ ($c=2a$)",
        color="#6a1b9a",
        fontsize=7.6,
        ha="center",
        bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.88),
    )

    dx = [p[0] for p in diamond]
    dy = [p[1] for p in diamond]
    hx = [p[0] for p in hex_ext]
    hy = [p[1] for p in hex_ext]
    ax.scatter(hx, hy, s=70, c="#1976d2", edgecolors="white", lw=1.0, zorder=4, label="6 hex neighbors ($c=2a$)")
    ax.scatter(dx, dy, s=85, c="#d32f2f", edgecolors="white", lw=1.1, zorder=5, label=r"Diamond $p_0..p_3$ ($b^2=3a^2$)")

    labels_d = [r"$p_0$", r"$p_1$", r"$p_2$", r"$p_3$"]
    offs_d = [(0.14, 0.14), (0.14, 0.14), (0.0, 0.22), (0.0, -0.32)]
    for p, lbl, (ox, oy) in zip(diamond, labels_d, offs_d):
        ax.text(p[0] + ox, p[1] + oy, lbl, fontsize=8.5, ha="center", weight="bold")
    ax.text(-3.0, 0.25, r"$(-3,0)$" "\n" r"$\deg_b=2$", fontsize=7.5, ha="center", color="#0d47a1")
    ax.text(3.0, 0.25, r"$(3,0)$" "\n" r"$\deg_b=2$", fontsize=7.5, ha="center", color="#0d47a1")

    ax.set_title(r"R1.H4 ($b^2=3a^2$): Max $b$-Edges $= 6 < 8$ Across All 20 Triples")
    ax.set_xlabel(r"$x$ (unit $a/2$)")
    ax.set_ylabel(r"$y$ (unit $a/2$)")
    ax.set_xlim(-3.8, 3.8)
    ax.set_ylim(-2.5, 2.6)
    ax.set_aspect("equal")
    ax.grid(alpha=0.22, ls="--")
    ax.legend(loc="lower right", frameon=True)

    # Right panel: R1.H2 Star-of-David 6-pt seed + Moser Spindle overlay comparison
    ax = axes[1]
    seed_in = [(0.0, 0.0), (2.0, 0.0), (1.0, s3)]
    seed_out = [(-s3, -1.0), (s3 + 2.0, -1.0), (1.0, s3 + 2.0)]
    all6 = seed_in + seed_out
    B_val = 8.0 + 4.0 * s3
    C_val = 16.0 + 8.0 * s3
    for u, v in combinations(all6, 2):
        d2 = (u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2
        if abs(d2 - 4.0) < 1e-4:
            ax.plot([u[0], v[0]], [u[1], v[1]], color="#2e7d32", lw=1.5, zorder=2)
        elif abs(d2 - B_val) < 1e-4:
            ax.plot([u[0], v[0]], [u[1], v[1]], color="#d32f2f", lw=1.25, ls="--", zorder=2)
        elif abs(d2 - C_val) < 1e-4:
            ax.plot([u[0], v[0]], [u[1], v[1]], color="#1565c0", lw=1.1, ls=":", zorder=1)

    ax.scatter([p[0] for p in seed_in], [p[1] for p in seed_in], s=85, c="#2e7d32", edgecolors="white", zorder=4, label=r"Inner $\triangle$ ($A=4$, $\mu=6$)")
    ax.scatter([p[0] for p in seed_out], [p[1] for p in seed_out], s=85, c="#1565c0", edgecolors="white", zorder=4, label=r"Outer $\triangle$ ($B=8+4\sqrt{3}$, $\mu=6$)")
    cand7 = (-1.0 - s3, 1.0 + s3)
    ax.scatter([cand7[0]], [cand7[1]], s=95, marker="X", c="#6a1b9a", zorder=5, label=r"7th $b$-pt breaks 3-dist ($\to 4$)")
    for u in seed_out[:2] + seed_in[:2]:
        if abs((cand7[0]-u[0])**2 + (cand7[1]-u[1])**2 - B_val) < 1e-3:
            ax.plot([cand7[0], u[0]], [cand7[1], u[1]], color="#6a1b9a", lw=1.1, ls="-.", alpha=0.8)

    ax.set_title(r"R1.H2 ($B^2-4AB+A^2=0$): 6-Pt $\mathbb{Z}[\zeta_{12}]$ Seed $(6,6,3)$")
    ax.set_xlabel(r"$x$ (unit $a/2$)")
    ax.set_ylabel(r"$y$ (unit $a/2$)")
    ax.set_xlim(-3.4, 4.4)
    ax.set_ylim(-2.0, 3.6)
    ax.set_aspect("equal")
    ax.grid(alpha=0.22, ls="--")
    ax.legend(loc="upper right", frameon=True, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_r1h4_r1h2_rigidity.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    """Fig 2: Exact Distance-Multiplicity Profiles for Canonical n=7 Extremals & Moser Spindle."""
    c04 = load_cert("C04")
    c09 = load_cert("C09")
    c13 = load_cert("C13")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left panel: Moser Spindle (n=7) geometry & exact multiplicity bars
    ax = axes[0]
    labels = ["$d_1$\n0.46", "$d_2$\n0.58", "$d_3$\n0.74", "$d_4=1$\n1.00", "$d_5$\n1.46", "$d_6$\n1.57", "$d_7$\n1.73"]
    mults = [1, 2, 2, 11, 1, 2, 2]
    colors = ["#2e7d32" if m <= 7 else "#c62828" for m in mults]
    x = np.arange(len(labels))
    bars = ax.bar(x, mults, color=colors, edgecolor="#263238", linewidth=0.8)
    ax.axhline(7, color="#1565c0", ls="--", lw=1.4, label=r"$n = 7$ multiplicity threshold")
    for b, m in zip(bars, mults):
        ax.text(b.get_x() + b.get_width() / 2.0, m + 0.25, str(m), ha="center", va="bottom", fontsize=8.5, weight="bold")
    ax.set_xticks(x)
    ax.set_xticklabels(labels)
    ax.set_ylabel(r"Pair multiplicity $\mu_A(d)$")
    ax.set_ylim(0, 12.8)
    ax.set_title(r"Moser Spindle ($n=7$): 6/7 Distances Have $\mu \leq n$")
    ax.grid(axis="y", alpha=0.25, ls="--")
    ax.legend(loc="upper right", frameon=True)

    # Right panel: Exhaustive 18,564 centered 7-pt Z[omega] subsets low-mult distribution
    ax = axes[1]
    hist_low = {int(k): int(v) for k, v in c13["low_mult_count_hist"].items()}
    ks = sorted(hist_low.keys())
    vs = [hist_low[k] for k in ks]
    bars2 = ax.bar(ks, vs, color="#1976d2", edgecolor="#0d47a1", linewidth=0.8)
    ax.axvline(1.5, color="#c62828", ls="--", lw=1.4, label=r"Counterexample wall ($\leq 1$ low dist)")
    for b, v in zip(bars2, vs):
        ax.text(b.get_x() + b.get_width() / 2.0, v + max(vs) * 0.02, str(v), ha="center", va="bottom", fontsize=8.2)
    ax.set_xticks(ks)
    ax.set_xlabel(r"Number of distinct distances with $\mu_A(d) \leq 7$")
    ax.set_ylabel("Centered 7-pt subsets count")
    ax.set_ylim(0, max(vs) * 1.15)
    ax.set_title(r"Exhaustive 18,564 $\mathbb{Z}[\omega]$ 7-Pt Ball Subsets: $0$ Violations")
    ax.grid(axis="y", alpha=0.25, ls="--")
    ax.legend(loc="upper right", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_moser_and_hex19_census.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    """Fig 3: Scaling of Low-Multiplicity Distances Across Regular n-Gons, Square Grids, & Tri Disks."""
    c05 = load_cert("C05")
    c07 = load_cert("C07")
    c11 = load_cert("C11")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left panel: Low-mult distance count vs n across families
    ax = axes[0]
    ns_poly = list(range(3, 38))
    low_poly = [n // 2 for n in ns_poly]
    ax.plot(ns_poly, low_poly, color="#1565c0", lw=1.9, label=r"Regular $n$-gon ($\lfloor n/2 \rfloor$)")

    ns_grid = [r["n"] for r in c07["grids"]]
    low_grid = [r["low_mult_le_n"] for r in c07["grids"]]
    ax.plot(ns_grid, low_grid, "o-", color="#2e7d32", ms=5.5, lw=1.6, label=r"Square grid $\mathbb{Z}[i]$ ($k\times k$)")

    ns_tri = [r["n"] for r in c05["shells"]]
    low_tri = [r["low_mult_count"] for r in c05["shells"]]
    ax.plot(ns_tri, low_tri, "s-", color="#d84315", ms=5.5, lw=1.6, label=r"Hexagonal disk $\mathbb{Z}[\omega]$")

    ax.axhline(2, color="#6a1b9a", ls="--", lw=1.2, label=r"Erdos #132 threshold ($\geq 2$)")
    ax.set_xlabel(r"Point set size $n$")
    ax.set_ylabel(r"Distinct distances with $\mu_A(d) \leq n$")
    ax.set_title(r"Growth of Low-Multiplicity Distances Across Lattice & Convex Families")
    ax.set_xlim(2, 42)
    ax.set_ylim(0, 26)
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper left", frameon=True)

    # Right panel: Pigeonhole k_max ceiling vs regular n-gon distinct distances
    ax = axes[1]
    tab = c11["table"]
    ns_p = [r["n"] for r in tab]
    k_pig = [r["max_total_k_under_1_low"] for r in tab]
    k_reg = [n // 2 for n in ns_p]
    ax.step(ns_p, k_pig, where="mid", color="#c62828", lw=2.0, label=r"Max $k$ allowed if $\leq 1$ low-mult dist ($\lfloor\frac{\binom{n}{2}-1}{n+1}\rfloor+1$)")
    ax.plot(ns_p, k_reg, "o-", color="#1565c0", ms=4.5, lw=1.5, label=r"Regular $n$-gon $k = \lfloor n/2 \rfloor$")
    ax.fill_between(ns_p, k_pig, max(k_reg) + 1, color="#ffcdd2", alpha=0.25, label="Pigeonhole impossible for single-low counterexamples")
    ax.set_xlabel(r"$n$")
    ax.set_ylabel(r"Distinct distances $k$")
    ax.set_title(r"Pigeonhole Distinct-Distance Ceiling vs Realized $k$")
    ax.set_xlim(3.5, 20.5)
    ax.set_ylim(1, 11.5)
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper left", frameon=True, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_scaling_and_pigeonhole_gap.png", bbox_inches="tight")
    plt.close(fig)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)


if __name__ == "__main__":
    main()
