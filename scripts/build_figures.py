#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures and metadata-stripped PNG proof card (v1.2.0)."""
from __future__ import annotations

import io
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np
from PIL import Image


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["Liberation Sans", "DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 8.8, "axes.titlesize": 9.5, "axes.labelsize": 8.8, "xtick.labelsize": 8.2, "ytick.labelsize": 8.2,
        "legend.fontsize": 7.6, "axes.edgecolor": "#000000", "axes.linewidth": 0.75, "pdf.fonttype": 42, "ps.fonttype": 42,
        "text.color": "#000000", "axes.labelcolor": "#000000", "xtick.color": "#000000", "ytick.color": "#000000",
    })


def build_fig1_frontier(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.9, 3.15), gridspec_kw={"width_ratios": [1.36, 1.0]})
    gap5_all = [7, 8, 9, 10, 13, 15, *range(17, 20), *range(21, 31), *range(32, 44), *range(45, 51)]
    gap5_prior, gap5_solo = [8, 10], [13, 15, 18]
    gap5_henriksson = [17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34]
    gap5_ub_only = [m for m in gap5_all if m not in set(gap5_prior + gap5_solo + gap5_henriksson)]
    gap5_squares = [11, 20, 31, 44]
    gap6_all, gap6_solo, gap6_henriksson = [12, 14, 16, 18, 20, 22, 28], [14, 16, 18], [20, 22]
    gap6_ub_only = [m for m in gap6_all if m not in set(gap6_solo + gap6_henriksson)]

    ax1.axhline(12, color="#8c8c8c", linestyle="--", linewidth=0.9, label="Rousseau–Sheehan (1978): 4m+12 / 4m+14")
    ax1.axhline(14, color="#8c8c8c", linestyle="--", linewidth=0.9)

    for idx_sq, sq_m in enumerate(gap5_squares):
        ax1.axvline(
            sq_m, color="#dc8969", linestyle=":", linewidth=0.95, alpha=0.85,
            label="Square S=4m+20 barrier (11,20,31,44)" if idx_sq == 0 else None,
        )

    ax1.scatter(gap5_ub_only, [11] * len(gap5_ub_only), s=22, marker="s", facecolors="none", edgecolors="#1b76d2", linewidths=1.0, zorder=4, label="Gap-5 upper-only (17 orders)")
    ax1.scatter(gap5_henriksson, [11] * len(gap5_henriksson), s=28, marker="o", facecolors="#79b8f3", edgecolors="#000000", linewidths=0.6, zorder=4, label="Gap-5 exact w/ Henriksson (15)")
    ax1.scatter(gap5_solo, [11] * len(gap5_solo), s=38, marker="o", facecolors="#1b76d2", edgecolors="#000000", linewidths=0.75, zorder=5, label="Gap-5 solo exact (3) / prior (8,10)")
    ax1.scatter(gap5_prior, [11] * len(gap5_prior), s=34, marker="X", facecolors="#666666", edgecolors="#000000", linewidths=0.6, zorder=5)

    ax1.scatter(gap6_ub_only, [13] * len(gap6_ub_only), s=28, marker="^", facecolors="none", edgecolors="#483e8c", linewidths=1.0, zorder=4, label="Gap-6 upper-only (2) / w/ Henriksson (2)")
    ax1.scatter(gap6_henriksson, [13] * len(gap6_henriksson), s=34, marker="D", facecolors="#b1a8e8", edgecolors="#000000", linewidths=0.6, zorder=4)
    ax1.scatter(gap6_solo, [13] * len(gap6_solo), s=40, marker="D", facecolors="#483e8c", edgecolors="#000000", linewidths=0.75, zorder=5, label="Even Gap-6 solo exact (3)")

    ax1.set_xlim(5, 52)
    ax1.set_ylim(10.2, 18.2)
    ax1.set_xticks([10, 20, 30, 40, 50])
    ax1.set_yticks([11, 12, 13, 14, 15, 16, 17, 18])
    ax1.set_xlabel("Red book pages m")
    ax1.set_ylabel("Offset R(Bm, Bm+d) - 4m")
    ax1.set_title("(a) Gap-5 and Even Gap-6 Book Frontier")
    ax1.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper right", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.96, fontsize=5.8, borderpad=0.3, labelspacing=0.2)

    # Panel (b): C4-Book R(C_4, B_n) shifted by n, including Boza (Aug 2026)
    ns = [21, 29, 30, 31, 32, 33]
    x = np.arange(len(ns))
    bora_shift = [34 - 21, 43 - 29, 45 - 30, 46 - 31, 47 - 32, 48 - 33]
    boza_lo = [32 - 21, 42 - 29, 43 - 30, 44 - 31, 45 - 32, 46 - 33]
    boza_hi = [32 - 21, 42 - 29, 43 - 30, 45 - 31, 47 - 32, 47 - 33]
    our_lo = [32 - 21, 42 - 29, 43 - 30, 44 - 31, 45 - 32, 46 - 33]
    our_hi = [33 - 21, 42 - 29, 43 - 30, 44 - 31, 46 - 32, 47 - 33]

    ax2.scatter(x - 0.22, bora_shift, s=26, marker="x", color="#8c8c8c", linewidths=1.1, zorder=3, label="Boza–Radziszowski (2025)")

    # Plot Boza (Aug 2026) baseline slightly left of center
    for i, (blo, bhi) in enumerate(zip(boza_lo, boza_hi)):
        if blo == bhi:
            ax2.scatter([x[i] - 0.14], [blo], s=32, marker="s", facecolors="#dc8969", edgecolors="#000000", linewidths=0.55, zorder=4)
        else:
            ax2.vlines(x[i] - 0.14, blo, bhi, color="#dc8969", linewidth=1.8, zorder=4)
            ax2.scatter([x[i] - 0.14, x[i] - 0.14], [blo, bhi], s=18, marker="s", color="#dc8969", zorder=4)
    ax2.scatter([], [], s=30, marker="s", facecolors="#dc8969", edgecolors="#000000", linewidths=0.55, label="Boza (Aug 2026) exact / bracket")

    # Plot our Lean bounds slightly right of center
    for i, (lo, hi) in enumerate(zip(our_lo, our_hi)):
        if lo == hi:
            col = "#0d6e5b" if ns[i] == 31 else "#1b76d2"
            ax2.scatter([x[i] + 0.14], [lo], s=42, marker="o", facecolors=col, edgecolors="#000000", linewidths=0.75, zorder=5)
        else:
            ax2.vlines(x[i] + 0.14, lo, hi, color="#483e8c", linewidth=2.0, zorder=4)
            ax2.scatter([x[i] + 0.14], [lo], s=22, marker="o", facecolors="#ffffff", edgecolors="#483e8c", linewidths=1.0, zorder=5)
            ax2.scatter([x[i] + 0.14], [hi], s=22, marker="o", facecolors="#483e8c", edgecolors="#000000", linewidths=0.6, zorder=5)

    ax2.scatter([], [], s=38, marker="o", facecolors="#0d6e5b", edgecolors="#000000", linewidths=0.7, label="Lean new exact UB (B31=44)")
    ax2.scatter([], [], s=38, marker="o", facecolors="#1b76d2", edgecolors="#000000", linewidths=0.7, label="Lean exact conf. (B29, B30)")
    ax2.plot([], [], color="#483e8c", linewidth=2.0, label="Lean width-1 window (B21,B32,B33)")

    ax2.set_xticks(x)
    ax2.set_xticklabels([f"B{n}" for n in ns])
    ax2.set_ylim(10.4, 16.2)
    ax2.set_yticks([11, 12, 13, 14, 15, 16])
    ax2.set_xlabel("Book parameter n")
    ax2.set_ylabel("Excess R(C4, Bn) - n")
    ax2.set_title("(b) Quadrilateral-Book Bounds vs. Boza")
    ax2.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.95, fontsize=5.7, borderpad=0.3, labelspacing=0.2)

    fig.tight_layout(pad=0.8, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_fig2_witnesses_and_lean(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.8, 2.95), gridspec_kw={"width_ratios": [1.05, 1.15]}
    )

    labels = [
        "C4,B21", "C4,B29", "C4,B30", "C4,B31", "C4,B32", "C4,B33",
        "B13,18", "B14,20", "B15,20", "B16,22", "B18,23", "B18,24",
    ]
    verts = [31, 41, 42, 43, 44, 45, 62, 68, 70, 76, 82, 84]
    edges = [90, 129, 132, 138, 142, 149, 868, 1037, 1120, 1311, 1558, 1617]
    dens = [100.0 * (2 * e) / (v * (v - 1)) for v, e in zip(verts, edges)]
    colors = ["#483e8c"] * 6 + ["#1b76d2"] * 6

    y = np.arange(len(labels))
    bars = ax1.barh(y, dens, height=0.68, color=colors, edgecolor="#000000", linewidth=0.55)
    for bar, v, e in zip(bars, verts, edges):
        ax1.text(bar.get_width() + 1.0, bar.get_y() + bar.get_height() / 2, f"{v}v / {e}e", va="center", ha="left", fontsize=6.8)

    ax1.set_yticks(y)
    ax1.set_yticklabels(labels, fontsize=7.5)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 88)
    ax1.set_xticks([0, 20, 40, 60, 80])
    ax1.set_xlabel("Red edge density (%)")
    ax1.set_title("(a) Twelve Verified Explicit Witnesses")
    ax1.grid(axis="x", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    p1 = mpatches.Patch(facecolor="#483e8c", edgecolor="#000000", linewidth=0.55, label="C4-Book polarity")
    p2 = mpatches.Patch(facecolor="#1b76d2", edgecolor="#000000", linewidth=0.55, label="Book orbit")
    ax1.legend(handles=[p1, p2], loc="upper right", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=6.4)

    mods = [
        "C4Book29_30", "C4Book31_32", "C4Book32_33_21",
        "Gap6ClosureEven", "Gap6ClosureEvenExt",
        "Gap5ClosureEven", "Gap5ClosureOdd", "Gap5ClosureOddExt", "Gap5ClosureExt2", "Gap5ClosureExt3",
    ]
    ub_counts = [2, 2, 2, 3, 4, 2, 4, 6, 11, 14]
    m_colors = ["#483e8c"] * 3 + ["#dc8969"] * 2 + ["#1b76d2"] * 5

    ym = np.arange(len(mods))
    bars2 = ax2.barh(ym, ub_counts, height=0.68, color=m_colors, edgecolor="#000000", linewidth=0.55)
    for bar, c in zip(bars2, ub_counts):
        ax2.text(bar.get_width() + 0.3, bar.get_y() + bar.get_height() / 2, str(c), va="center", ha="left", fontsize=7.5)

    ax2.set_yticks(ym)
    ax2.set_yticklabels(mods, fontsize=6.6)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 17)
    ax2.set_xticks([0, 4, 8, 12, 16])
    ax2.set_xlabel("Main upper-bound theorems per module")
    ax2.set_title("(b) Fifty Machine-Checked Lean Upper Bounds")
    ax2.grid(axis="x", linestyle="--", linewidth=0.45, color="#cccccc")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    q1 = mpatches.Patch(facecolor="#483e8c", edgecolor="#000000", linewidth=0.55, label="C4-Book (6)")
    q2 = mpatches.Patch(facecolor="#dc8969", edgecolor="#000000", linewidth=0.55, label="Even Gap-6 (7)")
    q3 = mpatches.Patch(facecolor="#1b76d2", edgecolor="#000000", linewidth=0.55, label="Gap-5 (37)")
    ax2.legend(handles=[q1, q2, q3], loc="upper right", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=6.8)

    fig.tight_layout(pad=0.8, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_visual_proof_card(out_png: Path) -> None:
    """Create 1200x675 proof card PNG stripped of ALL PNG metadata chunks (v1.2.0)."""
    setup_style()
    fig = plt.figure(figsize=(12.0, 6.75), dpi=100, facecolor="#ffffff")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="#ffffff")
    ax.set_xlim(0, 1200)
    ax.set_ylim(0, 675)
    ax.axis("off")

    ax.add_patch(mpatches.Rectangle((0, 560), 1200, 115, facecolor="#102542", edgecolor="none"))
    ax.text(44, 622, "Exact Book and Quadrilateral-Book Ramsey Numbers", color="#ffffff", fontsize=24, fontweight="bold", va="center")
    ax.text(44, 584, "Spectral Moment Bounds, Explicit Orbit Witnesses, and Pure-Kernel Lean 4.33.1 Proofs (v1.2.0)", color="#d9e4f5", fontsize=13.0, va="center")

    cards = [
        ("7", "New Exact Values (+4 conf.)", "6 solo book + B31=44; +17 Henriksson", "#1b76d2"),
        ("43", "New Strict Upper Bounds", "35 Gap-5 + 7 Even Gap-6 + 1 C4-Book (B31)", "#483e8c"),
        ("50", "Lean 4.33.1 Upper Bounds", "leanchecker exit 0, standard axioms only", "#0d6e5b"),
        ("12", "Verified Explicit Witnesses", "6 book orbit + 6 ER(q) polarity subgraphs", "#b85c38"),
    ]
    for idx, (num, title, sub, col) in enumerate(cards):
        x0 = 44 + idx * 284
        ax.add_patch(mpatches.FancyBboxPatch((x0, 395), 264, 138, boxstyle="square,pad=0", facecolor="#f7f9fc", edgecolor="#000000", linewidth=1.1))
        ax.add_patch(mpatches.Rectangle((x0, 526), 264, 7, facecolor=col, edgecolor="none"))
        ax.text(x0 + 16, 486, num, color=col, fontsize=34, fontweight="bold", va="center")
        ax.text(x0 + 16, 442, title, color="#000000", fontsize=11.0, fontweight="bold", va="center")
        ax.text(x0 + 16, 415, sub, color="#333333", fontsize=8.4, va="center")

    ax.add_patch(mpatches.Rectangle((44, 82), 556, 286, facecolor="#ffffff", edgecolor="#000000", linewidth=1.0))
    ax.text(64, 344, "Exact Values: 7 Advances + 4 Confirmations (+17 Paired)", color="#102542", fontsize=13.0, fontweight="bold", va="center")
    exact_lines = [
        "New Solo Gap-5 & Even Gap-6 Book Exact Values (6):",
        "  R(B13,B18)=63   R(B15,B20)=71   R(B18,B23)=83",
        "  R(B14,B20)=69   R(B16,B22)=77   R(B18,B24)=85",
        "New C4-Book Upper Closure (1, closes Boza [44, 45]):",
        "  R(C4,B31)=44  (Boza Cor. 4.4 LB confirmed by 43v PG(2,7))",
        "Independent Exact Confirmations (4, excluded from novelty):",
        "  B(8,13)=43, B(10,15)=51 (latenights054 + laserbear)",
        "  C4,B29=42, C4,B30=43 (Boza Aug 2026 Cor. 5.2)",
        "Downstream Pairings: +17 exact by A. Henriksson (Dec 23).",
    ]
    for k, ln in enumerate(exact_lines):
        w = "bold" if ln.endswith(":") else "normal"
        fs = 9.4 if not ln.startswith("Downstream") else 9.0
        col = "#102542" if w == "bold" else ("#333333" if ln.startswith("Downstream") else "#000000")
        ax.text(64, 312 - k * 27, ln, color=col, fontsize=fs, fontweight=w, va="center")

    ax.add_patch(mpatches.Rectangle((620, 82), 536, 286, facecolor="#ffffff", edgecolor="#000000", linewidth=1.0))
    ax.text(640, 344, "Priority Reconciliation & Kernel Verification", color="#102542", fontsize=13.0, fontweight="bold", va="center")
    ver_lines = [
        "43 new strict UBs: 35 Gap-5 + 7 Even Gap-6 + 1 C4 (B31).",
        "  After Henriksson: 24 exact (6 solo + 17 Henriksson + B31) + 19 UB-only",
        "  (17 Gap-5: m in {7,9,35..43,45..50}; 2 Gap-6: m in {12,28}).",
        "C4-Book windows (all self-contained Lean 4.33.1):",
        "  B32 in {45,46} (conf.; impl. suitedaces/Waddle/Jain+Boza),",
        "  B33 in {46,47} (conf. Boza Table 2),",
        "  B21 in {32,33} (weaker than Boza exact 32; retired).",
        "Kernel checks: 50 UBs + 3 C4 exact, leanchecker rc=0,",
        "  0 sorry, standard axioms; Lean/witness bytes unchanged.",
    ]
    for k, ln in enumerate(ver_lines):
        ax.text(640, 312 - k * 27, ln, color="#000000", fontsize=9.3, va="center")

    ax.add_patch(mpatches.Rectangle((0, 0), 1200, 56, facecolor="#f0f4f8", edgecolor="none"))
    ax.text(44, 28, "Christopher Hamilton (ORCID: 0009-0007-5367-8615)  |  DOI: 10.5281/zenodo.25657400 (v1.2.0)  |  2026-12-26", color="#102542", fontsize=10.2, va="center")

    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=100)
    plt.close(fig)
    buf.seek(0)
    im = Image.open(buf).convert("RGB")
    assert im.size == (1200, 675), im.size
    im.save(out_png, format="PNG", optimize=True)


def main() -> int:
    fig_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("paper/figures")
    fig_dir.mkdir(parents=True, exist_ok=True)
    build_fig1_frontier(fig_dir / "fig1_unified_ramsey_frontier.pdf")
    build_fig2_witnesses_and_lean(fig_dir / "fig2_witnesses_and_lean.pdf")
    if len(sys.argv) > 2:
        card_out = Path(sys.argv[2])
        card_out.parent.mkdir(parents=True, exist_ok=True)
        build_visual_proof_card(card_out)
    print("FIGURES_AND_CARD_V120_BUILT_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
