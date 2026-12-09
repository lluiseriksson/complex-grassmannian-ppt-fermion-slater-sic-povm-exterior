"""
Publication-Grade 300-DPI STIX Figures Generator (Layer 4)
==========================================================
Generates 3 dual-panel figures in paper/figures/:
  fig1_ppt_bell_phase_transition.png
  fig2_divergent_exterior_non_hadamard.png
  fig3_qft_parity_and_fermion_entropy.png
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.15))

    # --- Panel (a): Gr(3, C^m) rescaled Slater IPR m^3 * min ||u1^u2^u3||_4^4 ---
    m_vals = np.array([3, 4, 5, 6, 7, 8, 9, 12], dtype=float)
    # Exact proved values at m=3 (27), m=4 (16), m=6 (216*7/128 = 11.8125),
    # m=9 (81/8 = 10.125), m=12 (10.125); numerical BFGS at m=5 (125*0.107015 = 13.3769),
    # m=7 (343*0.032009 = 10.979), m=8 (512*0.020708 = 10.602)
    y_vals = np.array([27.0, 16.0, 13.3769, 11.8125, 10.9791, 10.6025, 10.125, 10.125])
    exact_mask = np.array([True, True, False, True, False, False, True, True])
    num_mask = ~exact_mask

    ax1.axhline(81.0 / 8.0, color="#0B5394", ls="--", lw=1.6,
                label=r"PPT floor $C_3^{\mathbb{C}} = 81/8 = 10.125$")
    ax1.axvline(9.0, color="#7F8C8D", ls=":", lw=1.2, alpha=0.8)
    ax1.axvspan(2.6, 8.95, color="#FADBD8", alpha=0.22,
                label=r"Zauner obstruction ($m < k^2 = 9$)")

    ax1.plot(m_vals, y_vals, color="#2C3E50", lw=1.1, alpha=0.55, zorder=2)
    ax1.scatter(m_vals[exact_mask], y_vals[exact_mask], s=58, color="#0B5394",
                edgecolors="white", lw=0.7, zorder=4, label="Exact proved / algebraic")
    ax1.scatter(m_vals[num_mask], y_vals[num_mask], s=56, marker="D", color="#C0392B",
                edgecolors="white", lw=0.7, zorder=4, label="Numerical BFGS (non-design)")
    # Real icosahedron comparison at m = 6: 216 * 3/50 = 12.96
    ax1.scatter([6.0], [12.96], s=52, marker="^", color="#D68910",
                edgecolors="white", lw=0.7, zorder=4, label=r"Real icosahedron ($12.96$)")

    ax1.annotate("Hodge\n27.0", (3.0, 27.0), xytext=(3.35, 25.4), fontsize=7.6, color="#1B4F72")
    ax1.annotate("Hodge\n16.0", (4.0, 16.0), xytext=(4.25, 17.6), fontsize=7.6, color="#1B4F72")
    ax1.annotate(r"Naimark ($m=5$)", (5.0, 13.377), xytext=(4.65, 14.9), fontsize=7.5, color="#922B21")
    ax1.annotate(r"$U_{6,3}^{(i)}$: $11.81$", (6.0, 11.8125), xytext=(6.25, 12.15),
                 fontsize=7.6, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.7, color="#0B5394"))
    ax1.annotate("Hesse SIC\n(m=9)", (9.0, 10.125), xytext=(8.15, 7.6), fontsize=7.6,
                 color="#0B5394", arrowprops=dict(arrowstyle="->", lw=0.7, color="#0B5394"))
    ax1.annotate("4 MUBs\n(m=12)", (12.0, 10.125), xytext=(10.75, 12.4), fontsize=7.6,
                 color="#0B5394", arrowprops=dict(arrowstyle="->", lw=0.7, color="#0B5394"))

    ax1.set_xlim(2.6, 12.6)
    ax1.set_ylim(6.8, 29.0)
    ax1.set_xticks([3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
    ax1.set_xlabel(r"Ambient dimension $m$")
    ax1.set_ylabel(r"Rescaled Slater IPR $m^3 \|u_1 \wedge u_2 \wedge u_3\|_4^4$")
    ax1.set_title(r"(a) $\mathrm{Gr}(3,\mathbb{C}^m)$ Phase Transition & Zauner Threshold")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax1.grid(True, ls=":", alpha=0.35)

    # --- Panel (b): PPT Bell-State Deflation Parabola Phi_C(M) vs S = Tr(M^2) ---
    S_grid = np.linspace(13.5, 27.5, 300)
    parabola = 243.0 / 4.0 + (5.0 / 9.0) * (S_grid - 13.5) ** 2

    ax2.fill_between(S_grid, 50.0, parabola, color="#EBF5FB", alpha=0.65,
                     label="PPT-forbidden region (Theorem 3.1)")
    ax2.plot(S_grid, parabola, color="#0B5394", lw=2.0,
             label=r"Bell parabola $\frac{243}{4} + \frac{5}{9}(S - \frac{27}{2})^2$")
    ax2.axhline(60.75, color="#7F8C8D", ls="--", lw=1.0, alpha=0.75)

    # Exact certified states:
    # 1. Hesse SIC / 4 MUBs / M_iso: S = 13.5, Phi = 60.75
    # 2. U_{6,3}^{(i)}: S = 63/4 = 15.75, Phi = 567/8 = 70.875 (parabola = 63.5625)
    # 3. Real icosahedron in C^3: S = 81/5 = 16.2, Phi = 729 * (3/50) * (216/729)*6?
    #    Wait: for real icosahedron, E[|det|^4] = 8/75 => Phi = 729*8/75 = 1944/25 = 77.76!
    #    And S for real projective 2-design? M_4(real 4-design) has Tr(M^2) = 81/5 = 16.2!
    # 4. Standard basis {e1,e2,e3}: S = 27.0, Phi = 162.0 (exact parabola saturation!)
    pts = [
        (13.5, 60.75, "#0B5394", "o", "Hesse SIC / 4 MUBs\n(13.5, 60.75)", (14.6, 53.5)),
        (16.875, 70.875, "#1E8449", "s", r"$U_{6,3}^{(i)}$ (16.88, 70.88)", (17.1, 95.0)),
        (16.2, 77.76, "#D68910", "^", "Real icosahedron\n(16.2, 77.76)", (13.3, 114.0)),
        (27.0, 162.0, "#8E44AD", "D", "Standard basis\n(27.0, 162.0)", (19.6, 134.0)),
    ]
    for sx, py, col, mk, txt, xy_t in pts:
        ax2.scatter([sx], [py], s=62, color=col, marker=mk, edgecolors="white", lw=0.7, zorder=5)
        ax2.annotate(txt, (sx, py), xytext=xy_t, fontsize=7.6, color=col,
                     arrowprops=dict(arrowstyle="->", lw=0.75, color=col))

    ax2.set_xlim(12.8, 28.0)
    ax2.set_ylim(50.0, 174.0)
    ax2.set_xlabel(r"Purity invariant $S = \mathrm{Tr}(M^2)$")
    ax2.set_ylabel(r"Cubic functional $\Phi_{\mathbb{C}}(M)$")
    ax2.set_title(r"(b) Bell-State Deflation Parabola on PPT Symmetric States")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig1_ppt_bell_phase_transition.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.15))

    # --- Panel (a): Real Theta(k^2) vs Complex Theta(k) divergent exterior ceilings ---
    ks = np.arange(1, 11)
    ck_c = np.array([((k ** k) * (k + 1)) / ((k + 1) ** k) for k in ks], dtype=float)
    ck_r = np.array([((k ** k) * (k + 1) * (k + 2)) / (2.0 * ((k + 2) ** k)) for k in ks], dtype=float)
    asymp_c = ks / math.e
    asymp_r = (ks ** 2) / (2.0 * math.e ** 2)

    ax1.plot(ks, ck_r, "o-", color="#C0392B", lw=1.8, ms=5.5,
             label=r"Real $C_k^{\mathbb{R}}/k! \sim k^2/(2e^2)$")
    ax1.plot(ks, ck_c, "s-", color="#0B5394", lw=1.8, ms=5.5,
             label=r"Complex $C_k^{\mathbb{C}}/k! \sim k/e$")
    ax1.plot(ks, asymp_r, ":", color="#C0392B", lw=1.1, alpha=0.7)
    ax1.plot(ks, asymp_c, ":", color="#0B5394", lw=1.1, alpha=0.7)
    ax1.axhline(1.0, color="#7F8C8D", ls="--", lw=1.1, label="Hadamard ceiling ($1.0$)")

    ax1.annotate(r"$k=2$: $4/3$", (2, ck_c[1]), xytext=(1.35, 3.05), fontsize=7.8,
                 color="#0B5394",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))
    ax1.annotate(r"$k=3$: $27/16$", (3, ck_c[2]), xytext=(4.4, 0.30), fontsize=7.8,
                 color="#0B5394",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))
    ax1.annotate(r"$k=10$: $4.24$", (10, ck_c[-1]), xytext=(7.6, 4.95), fontsize=7.6,
                 color="#0B5394", arrowprops=dict(arrowstyle="->", lw=0.7, color="#0B5394"))
    ax1.annotate(r"$k=10$: $10.66$", (10, ck_r[-1]), xytext=(7.1, 10.1), fontsize=7.6,
                 color="#C0392B", arrowprops=dict(arrowstyle="->", lw=0.7, color="#C0392B"))

    ax1.set_xlim(0.7, 10.5)
    ax1.set_ylim(0.0, 11.6)
    ax1.set_xticks(ks)
    ax1.set_xlabel(r"Exterior power order $k$")
    ax1.set_ylabel(r"Asymptotic design ceiling $C_k / k!$")
    ax1.set_title(r"(a) Real $\Theta(k^2)$ vs. Complex $\Theta(k)$ Exterior Divergence")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.grid(True, ls=":", alpha=0.35)

    # --- Panel (b): Unconditional Non-Complex-Hadamard Floors on Lambda^2(U(m)) & Lambda^3(U(m)) ---
    ms2 = np.arange(3, 15)
    f2 = (4.0 / 3.0) * (1.0 - 1.0 / ms2)
    ms3 = np.arange(4, 15)
    f3 = (27.0 / 16.0) * (1.0 - 1.0 / ms3) * (1.0 - 2.0 / ms3)

    ax2.axhspan(1.0, 1.80, color="#D4EFDF", alpha=0.30,
                label=r"Strictly non-complex-Hadamard ($>1$)")
    ax2.axhline(1.0, color="#2C3E50", ls="--", lw=1.3, label="Complex Hadamard ceiling ($1.0$)")
    ax2.plot(ms2, f2, "s-", color="#0B5394", lw=1.8, ms=5.2,
             label=r"$\Lambda^2(\mathrm{U}(m)) \geq \frac{4}{3}(1 - 1/m)$")
    ax2.plot(ms3, f3, "o-", color="#8E44AD", lw=1.8, ms=5.2,
             label=r"$\Lambda^3(\mathrm{U}(m)) \geq \frac{27}{16}(1 - 1/m)(1 - 2/m)$")

    # Highlight first crossing thresholds m=5 (16/15) and m=7 (405/392)
    ax2.scatter([5], [16.0 / 15.0], s=85, color="#0B5394", edgecolors="#F1C40F", lw=1.6, zorder=6)
    ax2.scatter([7], [405.0 / 392.0], s=85, color="#8E44AD", edgecolors="#F1C40F", lw=1.6, zorder=6)

    ax2.annotate(r"$m=5$: $16/15 \approx 1.067$" + "\n" + r"(separates $\mathrm{U}(10)$)",
                 (5, 16.0 / 15.0), xytext=(3.0, 1.38), fontsize=7.6, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#0B5394"))
    ax2.annotate(r"$m=7$: $405/392 \approx 1.033$" + "\n" + r"(separates $\mathrm{U}(35)$)",
                 (7, 405.0 / 392.0), xytext=(6.6, 1.46), fontsize=7.6, color="#6C3483",
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#6C3483"))
    ax2.annotate(r"Asymptote $27/16 = 1.6875$", (14, f3[-1]), xytext=(9.8, 1.68),
                 fontsize=7.5, color="#6C3483")

    ax2.set_xlim(2.7, 14.5)
    ax2.set_ylim(0.55, 1.78)
    ax2.set_xticks(np.arange(3, 15))
    ax2.set_xlabel(r"Unitary dimension $m$")
    ax2.set_ylabel(r"Guaranteed $\ell_4^4$ floor on $\Lambda^k(\mathrm{U}(m))$")
    ax2.set_title(r"(b) Unconditional Non-Complex-Hadamard Separation")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig2_divergent_exterior_non_hadamard.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.15))

    # --- Panel (a): QFT Lambda^2(F_m/sqrt(m)) Parity Oscillation ---
    ms = np.arange(2, 13)
    qft_vals = np.array([1.5 * (1.0 - 1.0 / m) if m % 2 == 1 else (1.5 - 1.0 / m) for m in ms])
    odd_m = ms % 2 == 1
    even_m = ~odd_m
    m_fine = np.linspace(2.0, 12.3, 200)
    u_floor = (4.0 / 3.0) * (1.0 - 1.0 / m_fine)
    ch_floor = 1.5 * (1.0 - 1.0 / m_fine)
    rh_curve = 2.0 * (1.0 - 1.0 / m_fine)

    ax1.plot(m_fine, rh_curve, ":", color="#C0392B", lw=1.4,
             label=r"Real Hadamard $2(1 - 1/m)$")
    ax1.plot(m_fine, ch_floor, "--", color="#1E8449", lw=1.5,
             label=r"Complex Hadamard floor $\frac{3}{2}(1 - 1/m)$")
    ax1.plot(m_fine, u_floor, "-.", color="#0B5394", lw=1.4,
             label=r"$\mathrm{U}(m)$ design floor $\frac{4}{3}(1 - 1/m)$")
    ax1.plot(ms, qft_vals, "-", color="#2C3E50", lw=1.2, alpha=0.65, zorder=3)
    ax1.scatter(ms[odd_m], qft_vals[odd_m], s=60, color="#1E8449", marker="o",
                edgecolors="white", lw=0.7, zorder=5, label="Odd QFT (global min)")
    ax1.scatter(ms[even_m], qft_vals[even_m], s=58, color="#D68910", marker="s",
                edgecolors="white", lw=0.7, zorder=5, label=r"Even QFT ($\frac{3}{2} - 1/m$)")

    ax1.annotate(r"Parity drop" + "\n" + r"$5/4 \to 6/5$", (5, 1.2), xytext=(4.8, 0.88),
                 fontsize=7.6, color="#1E8449",
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#1E8449"))
    ax1.annotate(r"$9/8$ gap", (11.5, 1.29), xytext=(9.2, 1.01), fontsize=7.6, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))

    ax1.set_xlim(1.7, 12.5)
    ax1.set_ylim(0.62, 1.92)
    ax1.set_xticks(ms)
    ax1.set_xlabel(r"Dimension $m$")
    ax1.set_ylabel(r"Exterior-square norm $\|\Lambda^2(U)\|_4^4$")
    ax1.set_title(r"(a) QFT Parity Oscillation & Double-Hadamard Optimality")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.5)
    ax1.grid(True, ls=":", alpha=0.35)

    # --- Panel (b): 3-Fermion Slater 2-Renyi Entropy Ceiling H_2 <= log2(8 m^3 / 81) ---
    m_ent = np.linspace(3.0, 12.3, 200)
    h2_ceil = np.log2(8.0 * (m_ent ** 3) / 81.0)
    h2_comb = np.log2(m_ent * (m_ent - 1.0) * (m_ent - 2.0) / 6.0)

    ax2.plot(m_ent, h2_comb, ":", color="#7F8C8D", lw=1.4,
             label=r"Combinatorial max $\log_2 C(m,3)$")
    ax2.plot(m_ent, h2_ceil, "-", color="#0B5394", lw=2.0,
             label=r"PPT ceiling $\log_2(8 m^3 / 81)$")
    ax2.fill_between(m_ent, h2_ceil, h2_comb, where=(h2_comb >= h2_ceil),
                     interpolate=True, color="#FADBD8", alpha=0.40,
                     label=r"Slater-forbidden gap ($m \geq 7$)")

    # Achieved exact entropies
    pts_h = [
        (4, math.log2(4.0), "#2C3E50", "o", "Hodge\n(2.00 b)", (3.25, 2.75)),
        (6, math.log2(128.0 / 7.0), "#1E8449", "s", r"$U_{6,3}^{(i)}$: 4.19 b", (6.5, 3.65)),
        (6, math.log2(50.0 / 3.0), "#D68910", "^", "Real icosa.: 4.06 b", (6.4, 2.55)),
        (9, math.log2(72.0), "#0B5394", "o", "Hesse SIC\n6.17 b (tight)", (8.9, 5.05)),
        (12, math.log2(512.0 / 3.0), "#8E44AD", "D", "4 MUBs\n7.42 b (tight)", (9.2, 7.65)),
    ]
    for mx, hy, col, mk, txt, xy_t in pts_h:
        ax2.scatter([mx], [hy], s=60, color=col, marker=mk, edgecolors="white", lw=0.7, zorder=5)
        ax2.annotate(txt, (mx, hy), xytext=xy_t, fontsize=7.6, color=col,
                     arrowprops=dict(arrowstyle="->", lw=0.75, color=col))

    ax2.set_xlim(2.8, 12.6)
    ax2.set_ylim(0.0, 8.55)
    ax2.set_xticks(np.arange(3, 13))
    ax2.set_xlabel(r"Single-particle mode count $m$")
    ax2.set_ylabel(r"2-Renyi Slater entropy $H_2(|\Psi_U\rangle)$ [bits]")
    ax2.set_title(r"(b) Exact 3-Fermion Slater 2-Renyi Entropy Ceiling")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.5)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig3_qft_parity_and_fermion_entropy.png", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", OUT)


if __name__ == "__main__":
    main()
