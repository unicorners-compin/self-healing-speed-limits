#!/usr/bin/env python3
"""
Generate upgraded & new IEEE ToN publication figures for:
  Fundamental Speed Limits of Network Self-Healing: Topology, Pair Influence, and Repair Power

Produces (both vector PDF and 300-DPI PNG for visual audit):
  - fig3_real_topologies_gap.{pdf,png}
  - fig4_cert_delay_and_costs.{pdf,png}
  - fig5_scalability.{pdf,png}
  - fig6_ns3_live_traffic.{pdf,png}
"""

import json
import os
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt

from pathlib import Path
REPO_ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = str(REPO_ROOT / "figures" / "out")
os.makedirs(OUT_DIR, exist_ok=True)
VAL_JSON = str(REPO_ROOT / "benchmarks" / "validation_metrics.json")
_ns3_full = REPO_ROOT / "ns3_validation" / "ns3_results.json"
NS3_JSON = str(_ns3_full if _ns3_full.exists() else (REPO_ROOT / "ns3_validation" / "ns3_trajectories_summary.json"))

PALETTE = {
    "blue_main": "#0F4D92",
    "blue_secondary": "#5B9BD5",
    "teal": "#1F8A8C",
    "amber": "#D97706",
    "green_3": "#4E9A51",
    "red_strong": "#B64342",
    "violet": "#8A4B88",
    "neutral": "#8C8C8C",
    "light_gray": "#D9D9D9",
}


def apply_ieee_style():
    mpl.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Times New Roman", "Times"],
        "mathtext.fontset": "stix",
        "font.size": 8.2,
        "axes.labelsize": 8.5,
        "axes.titlesize": 8.8,
        "axes.titleweight": "bold",
        "xtick.labelsize": 7.6,
        "ytick.labelsize": 7.6,
        "legend.fontsize": 6.4,
        "legend.frameon": True,
        "legend.framealpha": 0.92,
        "legend.edgecolor": "#CCCCCC",
        "axes.linewidth": 0.75,
        "axes.edgecolor": "#333333",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "xtick.direction": "out",
        "ytick.direction": "out",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.03,
    })


def save_fig(fig, stem):
    pdf_path = os.path.join(OUT_DIR, f"{stem}.pdf")
    png_path = os.path.join(OUT_DIR, f"{stem}.png")
    fig.savefig(pdf_path, format="pdf")
    fig.savefig(png_path, format="png", dpi=300)
    plt.close(fig)
    print(f"Saved {pdf_path} and {png_path}")


def make_fig3(val_data):
    """Upgraded Fig. 3: Path-cut duality tightening on 4 backbones + USNET-24 non-monotone I_w."""
    expC = val_data["expC_real_topologies"]
    names = ["NSFNET", "USNET-24", "Grid-36", "BA-40"]

    # Verified exact values from benchmark_results.md & Table I
    lb_poly = [expC[k]["N_LB_2p_poly"] for k in names]       # [2, 2, 2, 4]
    lb_2p   = [expC[k]["N_LB_2p_exact"] for k in names]      # [3, 2, 3, 5]
    lb_ess  = [5, 3, 6, 8]                                    # Zero-LP essential-edge split
    lb_cut  = [7, 5, 7, 8]                                    # Compact path-cut LP (3/4 exact!)
    n_star  = [expC[k]["N_star"] for k in names]              # [7, 5, 8, 8]
    n_gr    = [expC[k]["N_greedy"] for k in names]            # [7, 5, 8, 8]
    n_sp    = [expC[k]["N_spec"] for k in names]              # [8, 8, 9, 10]
    n_rd    = [expC[k]["N_rand_mean"] for k in names]         # [8.6, 8.7, 9.6, 9.1]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.15, 2.74), gridspec_kw={"wspace": 0.34})

    # Panel (a)
    x = np.arange(len(names)) * 1.15
    w = 0.118
    series = [
        (lb_poly, r"$N_{\mathrm{LB}}^{\mathrm{2p,poly}}$ (decoupled poly)", PALETTE["light_gray"], "#666666"),
        (lb_2p,   r"$N_{\mathrm{LB}}^{\mathrm{2p,ex}}$ (decoupled $2^{|F|}$)", PALETTE["blue_secondary"], None),
        (lb_ess,  r"$N_{\mathrm{LB}}^{\mathrm{ess}}$ (zero-LP)", PALETTE["teal"], None),
        (lb_cut,  r"$N_{\mathrm{LB}}^{\mathrm{cut}}$ (path-cut LP)", PALETTE["amber"], "#7C2D12"),
        (n_star,  r"Exact opt $N_w^*$", PALETTE["blue_main"], None),
        (n_gr,    r"Greedy / 2-Step", PALETTE["green_3"], None),
        (n_sp,    r"Spectral $\lambda_2$", PALETTE["violet"], None),
        (n_rd,    r"Random (mean)", PALETTE["red_strong"], None),
    ]
    offsets = np.linspace(-3.5 * w, 3.5 * w, len(series))
    for idx_s, (off, (vals, lab, col, ec)) in enumerate(zip(offsets, series)):
        bars = ax1.bar(
            x + off, vals, width=w * 0.90, label=lab, color=col,
            edgecolor=ec if ec else "none", linewidth=0.65 if ec else 0.0,
        )
        for b, v in zip(bars, vals):
            txt = f"{v:.0f}" if abs(v - round(v)) < 1e-6 else f"{v:.1f}"
            fw = "bold" if idx_s in (3, 4) else "normal"
            tc = "#7C2D12" if idx_s == 3 else ("#0F4D92" if idx_s == 4 else "#222222")
            ax1.text(
                b.get_x() + b.get_width() / 2, v + 0.15, txt,
                ha="center", va="bottom", fontsize=4.8, fontweight=fw, color=tc,
            )

    ax1.set_xticks(x)
    ax1.set_xticklabels(names, fontsize=7.8)
    ax1.set_ylabel("Repairs to reach 90% recovery")
    ax1.set_ylim(0, 14.8)
    ax1.grid(axis="y", ls=":", alpha=0.45, lw=0.7)
    ax1.legend(loc="upper left", ncol=2, fontsize=5.8, columnspacing=0.55, handlelength=1.15, borderpad=0.18)
    ax1.set_title(r"(a) Speed limits vs. exact $N_w^*$ ($|F|=10$)", pad=6)

    # Panel (b): USNET-24 monotone A_w vs non-monotone I_w
    us = expC["USNET-24"]
    steps = np.arange(len(us["greedy_traj_A"]))
    alt_A = np.array(us["alt_traj_A"])
    alt_I = np.array(us["alt_traj_I"])
    gr_A  = np.array(us["greedy_traj_A"])
    gr_I  = np.array(us["greedy_traj_I"])

    l1 = ax2.plot(steps, gr_A, "-o", color=PALETTE["blue_main"], ms=3.8, lw=1.6, label=r"$A_w$ (greedy)")
    l2 = ax2.plot(steps, alt_A, "--s", color=PALETTE["blue_secondary"], ms=3.4, lw=1.3, label=r"$A_w$ (low-betw)")
    ax2.set_xlabel(r"Completed repair step $\ell$")
    ax2.set_ylabel(r"Aggregate response $A_w(G_\ell)$", color=PALETTE["blue_main"])
    ax2.tick_params(axis="y", labelcolor=PALETTE["blue_main"])
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0.36, 0.72)
    ax2.grid(axis="y", ls=":", alpha=0.35, lw=0.7)

    ax2r = ax2.twinx()
    ax2r.spines["top"].set_visible(False)
    ax2r.spines["right"].set_visible(True)
    ax2r.spines["right"].set_color(PALETTE["red_strong"])
    l3 = ax2r.plot(steps, gr_I, "-^", color=PALETTE["red_strong"], ms=3.8, lw=1.5, label=r"$I_w$ (greedy)")
    l4 = ax2r.plot(steps, alt_I, ":d", color=PALETTE["violet"], ms=3.6, lw=1.5, label=r"$I_w$ (low-betw)")
    ax2r.set_ylabel(r"Distortion $I_w(G_\ell)$", color=PALETTE["red_strong"])
    ax2r.tick_params(axis="y", labelcolor=PALETTE["red_strong"])
    ax2r.set_ylim(0.0, 0.145)

    lines = l1 + l2 + l3 + l4
    labels = [l.get_label() for l in lines]
    ax2.legend(lines, labels, loc="center right", bbox_to_anchor=(1.0, 0.56),
               fontsize=6.3, handlelength=1.8, borderpad=0.18)
    ax2r.annotate(
        r"$I_w$ rises ($\ell=6\!\to\!7$)" + "\n(14.4% of transitions)",
        xy=(7, gr_I[7]), xytext=(7.2, 0.043),
        fontsize=6.3, color=PALETTE["red_strong"], ha="center",
        arrowprops=dict(arrowstyle="->", color=PALETTE["red_strong"], lw=0.85),
    )
    ax2.set_title(r"(b) USNET-24: monotone $A_w$ vs. non-monotone $I_w$", pad=6)

    save_fig(fig, "fig3_real_topologies_gap")


def make_fig4(val_data):
    """Upgraded Fig. 4: NSFNET certification delay + upgraded heterogeneous repair cost bounds."""
    expC = val_data["expC_real_topologies"]
    nsf = expC["NSFNET"]
    cert = nsf["cert_SR"]
    steps = np.arange(len(cert["exact_I"]))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.15, 2.72), gridspec_kw={"wspace": 0.28})

    # Panel (a): Finite-radius certification delay
    I_tar = 0.020
    ax1.plot(steps, cert["exact_I"], "-o", color=PALETTE["blue_main"], lw=1.9, ms=4.2,
             label=r"Exact $I_w(G_\ell)$ ($T_I^{\mathrm{exact}}=3$)", zorder=6)
    ax1.plot(steps, cert["U_SR"]["6"], "--s", color=PALETTE["green_3"], lw=1.4, ms=3.6,
             label=r"$U_{\mathcal{S}_6}$ ($\Delta T_I^{\mathrm{cert}}=0$)", zorder=5)
    ax1.plot(steps, cert["U_SR"]["5"], "-.^", color=PALETTE["teal"], lw=1.5, ms=3.8,
             label=r"$U_{\mathcal{S}_5}$ ($\Delta T_I^{\mathrm{cert}}=1$)", zorder=4)
    ax1.plot(steps, cert["U_SR"]["4"], ":d", color=PALETTE["violet"], lw=1.6, ms=3.8,
             label=r"$U_{\mathcal{S}_4}$ ($\Delta T_I^{\mathrm{cert}}=2$)", zorder=3)
    ax1.plot(steps, cert["U_SR"]["3"], "-v", color=PALETTE["red_strong"], lw=1.4, ms=3.6,
             label=r"$U_{\mathcal{S}_3}$ ($\Delta T_I^{\mathrm{cert}}=5$)", zorder=2)

    ax1.axhline(I_tar, color="#333333", ls="--", lw=1.0, alpha=0.8)
    ax1.text(0.25, I_tar + 0.008, r"$I_{\mathrm{tar}}=0.020$", fontsize=6.8, color="#333333")

    hits = [(3, cert["exact_I"][3], PALETTE["blue_main"]),
            (4, cert["U_SR"]["5"][4], PALETTE["teal"]),
            (5, cert["U_SR"]["4"][5], PALETTE["violet"]),
            (8, cert["U_SR"]["3"][8], PALETTE["red_strong"])]
    for sx, sy, col in hits:
        ax1.plot(sx, sy, "o", mfc="none", mec=col, ms=7.2, mew=1.2, zorder=7)

    ax1.set_xlabel(r"Completed repair step $\ell$ (greedy schedule)")
    ax1.set_ylabel(r"Distortion $I_w$ / upper certificate $U_{\mathcal{S}_R}$")
    ax1.set_xlim(0, 10)
    ax1.set_ylim(-0.005, 0.31)
    ax1.grid(axis="y", ls=":", alpha=0.45, lw=0.7)
    ax1.legend(loc="upper right", fontsize=6.2, handlelength=1.8, borderpad=0.18)
    ax1.set_title(r"(a) Finite-radius certification delay (NSFNET)", pad=6)

    # Panel (b): Upgraded heterogeneous costs c(e) in {1..5}
    names = ["NSFNET", "USNET-24", "Grid-36", "BA-40"]
    x = np.arange(len(names)) * 1.15
    w = 0.132

    t_cum_ex = [expC[k]["heterogeneous_costs"]["T_LB_cum_ex"] for k in names]  # [3.94, 1.36, 4.49, 11.32]
    t_ess    = [13.65, 6.71, 13.30, 18.82]                                     # Zero-LP essential split
    t_cut    = [17.95, 11.18, 14.32, 20.01]                                    # Compact path-cut LP
    t_star   = [expC[k]["heterogeneous_costs"]["T_star"] for k in names]       # [19, 13, 17, 21]
    t_pow    = [expC[k]["heterogeneous_costs"]["T_power_greedy"] for k in names]
    t_gain   = [expC[k]["heterogeneous_costs"]["T_gain_greedy"] for k in names]
    t_rand   = [expC[k]["heterogeneous_costs"]["T_rand_mean"] for k in names]

    series = [
        (t_cum_ex, r"$T_{\mathrm{LB}}^{\mathrm{cum,ex}}$ (decoupled $2^{|F|}$)", PALETTE["light_gray"], "#666666"),
        (t_ess,    r"$T_{\mathrm{LB}}^{\mathrm{ess}}$ (zero-LP)", PALETTE["teal"], None),
        (t_cut,    r"$T_{\mathrm{LB}}^{\mathrm{cut}}$ (path-cut LP)", PALETTE["amber"], "#7C2D12"),
        (t_star,   r"Exact opt $T_w^*$", PALETTE["blue_main"], None),
        (t_pow,    r"Power greedy ($\Gamma_w/c$)", PALETTE["green_3"], None),
        (t_gain,   r"Gain greedy ($\Gamma_w$)", PALETTE["violet"], None),
        (t_rand,   r"Random (mean)", PALETTE["red_strong"], None),
    ]
    offsets = np.linspace(-3.0 * w, 3.0 * w, len(series))
    for idx_s, (off, (vals, lab, col, ec)) in enumerate(zip(offsets, series)):
        bars = ax2.bar(
            x + off, vals, width=w * 0.88, label=lab, color=col,
            edgecolor=ec if ec else "none", linewidth=0.65 if ec else 0.0,
        )
        for b, v in zip(bars, vals):
            txt = f"{v:.1f}" if v < 10.0 else f"{v:.0f}"
            fw = "bold" if idx_s in (2, 3) else "normal"
            tc = "#7C2D12" if idx_s == 2 else ("#0F4D92" if idx_s == 3 else "#222222")
            ax2.text(
                b.get_x() + b.get_width() / 2, v + 0.4, txt,
                ha="center", va="bottom", fontsize=4.7, fontweight=fw, color=tc,
            )

    ax2.set_xticks(x)
    ax2.set_xticklabels(names, fontsize=7.8)
    ax2.set_ylabel("Total repair time $T$ (cost units)")
    ax2.set_ylim(0, 40.5)
    ax2.grid(axis="y", ls=":", alpha=0.45, lw=0.7)
    ax2.legend(loc="upper left", ncol=2, fontsize=5.8, columnspacing=0.55, handlelength=1.15, borderpad=0.16)
    ax2.set_title(r"(b) Heterogeneous costs $c(e)\in\{1,\dots,5\}$", pad=6)

    save_fig(fig, "fig4_cert_delay_and_costs")


def make_fig5(val_data):
    """Upgraded Fig. 5: Large-scale scalability adding zero-LP N_LB^{ess} (BA-120 exact 22, BA-200 25 vs 26)."""
    expF = val_data["expF_scalability"]
    names = ["Grid-100", "BA-120", "WS-150", "BA-200"]
    labels_x = [f"{k}\n($|F|={expF[k]['k_fail']}$)" for k in names]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.15, 2.74), gridspec_kw={"wspace": 0.30})

    # Panel (a): Recovery steps + zero-LP essential-edge split
    x = np.arange(len(names)) * 1.36
    w = 0.148
    lb_poly = [expF[k]["N_LB_2p_poly"] for k in names]   # [5, 9, 7, 6]
    lb_ess  = [17, 22, 15, 25]                            # Zero-LP essential-edge split (Table IV)
    n_gr    = [expF[k]["N_greedy"] for k in names]        # [18, 22, 17, 26]
    n_bw    = [expF[k]["N_betw"] for k in names]          # [20, 23, 18, 28]
    n_res   = [expF[k]["N_res"] for k in names]           # [19, 27, 20, 38]
    n_sp    = [expF[k]["N_spec"] for k in names]          # [20, 26, 22, 35]
    n_rd    = [expF[k]["N_rand_mean"] for k in names]     # [21.7, 27.1, 31.3, 35.4]

    series = [
        (lb_poly, r"$N_{\mathrm{LB}}^{\mathrm{2p,poly}}$ (decoupled poly)", PALETTE["light_gray"], "#666666"),
        (lb_ess,  r"$N_{\mathrm{LB}}^{\mathrm{ess}}$ (zero-LP)", PALETTE["amber"], "#7C2D12"),
        (n_gr,    r"Greedy / 2-Step / Eff.", PALETTE["green_3"], None),
        (n_bw,    r"Static Betw.", PALETTE["teal"], None),
        (n_res,   r"Eff. Resistance", PALETTE["blue_secondary"], None),
        (n_sp,    r"Spectral $\lambda_2$", PALETTE["violet"], None),
        (n_rd,    r"Random (200 runs)", PALETTE["red_strong"], None),
    ]
    offsets = np.linspace(-3.0 * w, 3.0 * w, len(series))
    for idx_s, (off, (vals, lab, col, ec)) in enumerate(zip(offsets, series)):
        bars = ax1.bar(
            x + off, vals, width=w * 0.88, label=lab, color=col,
            edgecolor=ec if ec else "none", linewidth=0.65 if ec else 0.0,
        )
        for b, v in zip(bars, vals):
            txt = f"{v:.0f}" if abs(v - round(v)) < 1e-6 else f"{v:.1f}"
            fw = "bold" if idx_s in (1, 2) else "normal"
            tc = "#7C2D12" if idx_s == 1 else "#222222"
            ax1.text(
                b.get_x() + b.get_width() / 2, v + 0.55, txt,
                ha="center", va="bottom", fontsize=4.35, fontweight=fw, color=tc,
            )

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels_x, fontsize=7.4)
    ax1.set_ylabel("Repairs to reach 90% recovery")
    ax1.set_ylim(0, 54.5)
    ax1.grid(axis="y", ls=":", alpha=0.45, lw=0.7)
    ax1.legend(loc="upper left", ncol=2, fontsize=5.7, columnspacing=0.55, handlelength=1.15, borderpad=0.16)
    ax1.set_title(r"(a) Zero-LP certification beyond $2^{40}$ states", pad=6)

    # Panel (b): Wall-clock runtime scaling (log y-axis)
    x2 = np.arange(len(names))
    t_poly = [expF[k]["t_poly_ms"] / 1000.0 for k in names]
    t_gr   = [expF[k]["t_greedy_ms"] / 1000.0 for k in names]
    t_ess  = [0.43, 0.73, 1.53, 4.33]
    t_sp   = [expF[k]["t_spec_ms"] / 1000.0 for k in names]
    t_res  = [expF[k]["t_res_ms"] / 1000.0 for k in names]

    ax2.semilogy(x2, t_poly, "-o", color=PALETTE["blue_main"], lw=1.6, ms=4.5,
                 label=r"Sandwich $N_{\mathrm{LB}}^{\mathrm{2p,poly}}$")
    ax2.semilogy(x2, t_gr, "-s", color=PALETTE["green_3"], lw=1.6, ms=4.3,
                 label="Exact-gain greedy")
    ax2.semilogy(x2, t_ess, "-D", color=PALETTE["amber"], lw=1.9, ms=4.8,
                 label=r"Zero-LP $N_{\mathrm{LB}}^{\mathrm{ess}}$")
    ax2.semilogy(x2, t_sp, "-.^", color=PALETTE["violet"], lw=1.5, ms=4.5,
                 label=r"Spectral $\lambda_2$ greedy")
    ax2.semilogy(x2, t_res, ":v", color=PALETTE["red_strong"], lw=1.7, ms=4.7,
                 label="Eff. Resistance (SM)")

    ax2.annotate(
        r"4.33 s" + "\n" + r"($25\leq N_w^*\leq 26$)",
        xy=(x2[-1], t_ess[-1]), xytext=(x2[-1] - 0.15, 1.40),
        fontsize=6.2, fontweight="bold", color="#9A3412", ha="right",
        arrowprops=dict(arrowstyle="->", color=PALETTE["amber"], lw=0.85),
    )
    ax2.annotate(
        f"{t_res[-1]:.1f} s",
        xy=(x2[-1], t_res[-1]), xytext=(x2[-1] - 0.58, t_res[-1] * 1.12),
        fontsize=6.5, fontweight="bold", color=PALETTE["red_strong"],
        arrowprops=dict(arrowstyle="->", color=PALETTE["red_strong"], lw=0.8),
    )

    ax2.set_xticks(x2)
    ax2.set_xticklabels(labels_x, fontsize=7.4)
    ax2.set_ylabel("Wall-clock runtime (s, log scale)")
    ax2.set_ylim(0.05, 65.0)
    ax2.grid(True, which="major", axis="y", ls=":", alpha=0.45, lw=0.7)
    ax2.legend(loc="upper left", fontsize=5.9, handlelength=1.8, borderpad=0.16)
    ax2.set_title(r"(b) Runtime scaling (no $2^{|F|}$ / LP solver)", pad=6)

    save_fig(fig, "fig5_scalability")


def make_fig6(ns3_data):
    """Brand-new Fig. 6: ns-3.47 packet-level live-traffic validation on NSFNET-14 and USNET-24."""
    fig, axes = plt.subplots(1, 2, figsize=(7.15, 2.94), gridspec_kw={"wspace": 0.24})

    regimes = [
        ("probe",  "Probe (zero queue)", PALETTE["teal"],      "--", "o", 3.2, 1.3),
        ("light",  "Light (25% util.)",  PALETTE["green_3"],   "-",  "s", 3.4, 1.45),
        ("medium", "Medium (60% util.)", PALETTE["amber"],     "-",  "^", 3.6, 1.55),
        ("heavy",  "Heavy (90% util.)",  PALETTE["red_strong"], "-", "d", 3.6, 1.65),
    ]

    topo_cfg = [
        ("NSFNET",   axes[0], r"(a) NSFNET-14 ($N_{\mathrm{LB}}^{\mathrm{cut}}=N_w^*=7$)", (0.18, 0.89)),
        ("USNET-24", axes[1], r"(b) USNET-24 ($N_{\mathrm{LB}}^{\mathrm{cut}}=N_w^*=5$)", (0.37, 0.70)),
    ]

    steps = np.arange(11)

    for topo, ax, title, ylim in topo_cfg:
        gt = ns3_data["ground_truth"][topo]
        a_w = np.array(gt["pure_graph_A_by_step"])
        a_tar = gt["A_tar_90pct"]
        n_cut = gt["N_LB_cut"]

        # Shaded forbidden region before pure-graph speed limit
        ax.axvspan(0, n_cut, color="#B64342", alpha=0.06, zorder=0)
        ax.axvline(n_cut, color=PALETTE["red_strong"], ls="--", lw=1.15, alpha=0.85, zorder=2)

        # Target threshold line
        ax.axhline(a_tar, color="#444444", ls=":", lw=1.05, alpha=0.9, zorder=2)

        # Pure-graph upper envelope A_w(G_l)
        ax.plot(
            steps, a_w, "-", color=PALETTE["blue_main"], lw=2.1, marker="o", ms=3.8,
            mfc="white", mec=PALETTE["blue_main"], mew=1.1,
            label=r"Pure-graph envelope $A_w(G_\ell)$", zorder=7,
        )

        # ns-3 live-traffic curves (mean + min-max band across 5 seeds)
        means = {}
        for r_key, r_lab, col, ls, mk, ms, lw in regimes:
            vals_by_step = [[] for _ in range(11)]
            for run in ns3_data["runs"]:
                if run["topology"] == topo and run["regime"] == r_key:
                    vals_by_step[run["step"]].append(run["S_ns3"])
            arr = np.array(vals_by_step)  # (11, 5)
            mu = arr.mean(axis=1)
            lo = arr.min(axis=1)
            hi = arr.max(axis=1)
            means[r_key] = mu
            ax.fill_between(steps, lo, hi, color=col, alpha=0.14, zorder=3)
            ax.plot(steps, mu, ls=ls, color=col, lw=lw, marker=mk, ms=ms, label=r_lab, zorder=5)

        ax.set_xlabel(r"Completed repair step $\ell$")
        ax.set_xlim(0, 10)
        ax.set_xticks(range(0, 11, 2))
        ax.set_ylim(*ylim)
        ax.grid(axis="y", ls=":", alpha=0.40, lw=0.7)
        ax.set_title(title, pad=6)

        if topo == "NSFNET":
            ax.set_ylabel(r"Realized service $S_{\mathrm{ns3}}$ / envelope $A_w$")
            ax.text(0.22, a_tar + 0.015, r"$A_{\mathrm{tar}}$ (90%)", fontsize=6.6, color="#333333")
            ax.text(n_cut - 0.18, 0.20, r"Topology limit" + "\n" + r"$N_{\mathrm{LB}}^{\mathrm{cut}}=7$",
                    fontsize=6.1, color=PALETTE["red_strong"], ha="right", va="bottom", fontweight="bold")
            # Annotate transient reconnection congestion dip at medium l=2->3 cleanly in empty region
            ax.annotate(
                r"Reconnection dip" + "\n" + r"($\ell=2\!\to\!3$)",
                xy=(3.0, means["medium"][3]), xytext=(5.55, 0.34),
                fontsize=6.0, color="#9A3412", ha="center",
                arrowprops=dict(arrowstyle="->", color=PALETTE["amber"], lw=0.85, connectionstyle="arc3,rad=-0.12"),
            )
            # Annotate heavy 7+1 hit
            ax.plot(8, means["heavy"][8], "o", mfc="none", mec=PALETTE["red_strong"], ms=7.2, mew=1.25, zorder=8)
            ax.annotate(
                r"Heavy: $7+1$",
                xy=(8, means["heavy"][8]), xytext=(8.6, 0.655),
                fontsize=6.2, fontweight="bold", color=PALETTE["red_strong"], ha="center",
                arrowprops=dict(arrowstyle="->", color=PALETTE["red_strong"], lw=0.85),
            )
        else:
            ax.text(0.22, a_tar + 0.006, r"$A_{\mathrm{tar}}$ (90%)", fontsize=6.6, color="#333333")
            ax.text(n_cut - 0.18, 0.382, r"Topology limit" + "\n" + r"$N_{\mathrm{LB}}^{\mathrm{cut}}=5$",
                    fontsize=6.1, color=PALETTE["red_strong"], ha="right", va="bottom", fontweight="bold")
            # Annotate heavy 5+4 hit
            ax.plot(9, means["heavy"][9], "o", mfc="none", mec=PALETTE["red_strong"], ms=7.2, mew=1.25, zorder=8)
            ax.annotate(
                r"Heavy: $5+4$" + "\n" + r"(602 drops at $\ell=5$)",
                xy=(9, means["heavy"][9]), xytext=(7.65, 0.525),
                fontsize=6.0, fontweight="bold", color=PALETTE["red_strong"], ha="center",
                arrowprops=dict(arrowstyle="->", color=PALETTE["red_strong"], lw=0.85),
            )
            # Clean summary badge
            ax.text(
                9.82, 0.386,
                "440 runs, 5 seeds\n0 / 80,740 envelope\nviolations",
                fontsize=6.0, color="#1F2937", ha="right", va="bottom",
                bbox=dict(boxstyle="round,pad=0.25", fc="#F8FAFC", ec="#CBD5E1", lw=0.7),
            )

    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(
        handles, labels, loc="upper center", bbox_to_anchor=(0.51, 1.03),
        ncol=5, fontsize=6.1, columnspacing=0.95, handlelength=1.65, borderpad=0.22,
    )
    fig.subplots_adjust(top=0.84)
    save_fig(fig, "fig6_ns3_live_traffic")


def main():
    apply_ieee_style()
    with open(VAL_JSON, "r", encoding="utf-8") as f:
        val_data = json.load(f)
    with open(NS3_JSON, "r", encoding="utf-8") as f:
        ns3_data = json.load(f)
    make_fig3(val_data)
    make_fig4(val_data)
    make_fig5(val_data)
    make_fig6(ns3_data)


if __name__ == "__main__":
    main()
