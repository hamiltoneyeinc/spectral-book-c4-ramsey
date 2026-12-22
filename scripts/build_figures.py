#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures and metadata-stripped PNG proof card."""
from __future__ import annotations

import io
import json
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
        "font.family": "sans-serif",
        "font.sans-serif": ["Liberation Sans", "DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 8.8,
        "axes.titlesize": 9.5,
        "axes.labelsize": 8.8,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "legend.fontsize": 7.8,
        "axes.edgecolor": "#000000",
        "axes.linewidth": 0.75,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "text.color": "#000000",
        "axes.labelcolor": "#000000",
        "xtick.color": "#000000",
        "ytick.color": "#000000",
    })


def build_fig1_frontier(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.8, 3.05), gridspec_kw={"width_ratios": [1.38, 1.0]}
    )

    # Panel (a): Gap-5 (37 orders) & Even Gap-6 (7 orders) margin over Rousseau-Sheehan (1978)
    gap5_all = [
        7, 8, 9, 10, 13, 15,
        17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
        32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
        45, 46, 47, 48, 49, 50,
    ]
    gap5_exact = {8, 10, 13, 15, 18}
    gap5_squares = [11, 20, 31, 44]
    gap6_all = [12, 14, 16, 18, 20, 22, 28]
    gap6_exact = {14, 16, 18}

    # Plot R(B_m, B_{m+d}) - 4m (exact vertical band: Gap-5 UB=11 vs RoS1=12; Gap-6 UB=13 vs RoS1=14)
    ax1.axhline(12, color="#8c8c8c", linestyle="--", linewidth=0.9, label="Rousseau–Sheehan (1978): 4m+12 / 4m+14")
    ax1.axhline(14, color="#8c8c8c", linestyle="--", linewidth=0.9)

    for sq_m in gap5_squares:
        ax1.axvline(sq_m, color="#dc8969", linestyle=":", linewidth=0.95, alpha=0.85)
    ax1.axvline(gap5_squares[0], color="#dc8969", linestyle=":", linewidth=0.95, alpha=0.85, label="Square S=4m+20 barrier (m=11,20,31,44)")

    g5_ub_only = [m for m in gap5_all if m not in gap5_exact]
    g5_ex_list = sorted(gap5_exact)
    g6_ub_only = [m for m in gap6_all if m not in gap6_exact]
    g6_ex_list = sorted(gap6_exact)

    ax1.scatter(g5_ub_only, [11] * len(g5_ub_only), s=22, marker="s", facecolors="none", edgecolors="#1b76d2", linewidths=1.0, zorder=4, label="Gap-5 Lean upper bound (4m+11, 32 orders)")
    ax1.scatter(g5_ex_list, [11] * len(g5_ex_list), s=36, marker="o", facecolors="#1b76d2", edgecolors="#000000", linewidths=0.7, zorder=5, label="Gap-5 exact value (5 orders)")
    ax1.scatter(g6_ub_only, [13] * len(g6_ub_only), s=26, marker="^", facecolors="none", edgecolors="#483e8c", linewidths=1.0, zorder=4, label="Even Gap-6 Lean upper bound (4m+13, 4 orders)")
    ax1.scatter(g6_ex_list, [13] * len(g6_ex_list), s=40, marker="D", facecolors="#483e8c", edgecolors="#000000", linewidths=0.7, zorder=5, label="Even Gap-6 exact value (3 orders)")

    ax1.set_xlim(5, 52)
    ax1.set_ylim(10.2, 17.6)
    ax1.set_xticks([10, 20, 30, 40, 50])
    ax1.set_yticks([11, 12, 13, 14, 15, 16, 17])
    ax1.set_xlabel("Red book pages m")
    ax1.set_ylabel("Offset R(Bm, Bm+d) − 4m")
    ax1.set_title("(a) Gap-5 and Even Gap-6 Book Frontier")
    ax1.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper right", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.96, fontsize=6.4, borderpad=0.35, labelspacing=0.22)

    # Panel (b): C4-Book R(C_4, B_n) shifted by n (R(C_4, B_n) - n)
    ns = [21, 29, 30, 31, 32, 33]
    x = np.arange(len(ns))
    bora_shift = [34 - 21, 43 - 29, 45 - 30, 46 - 31, 47 - 32, 48 - 33]
    star_shift = [33 - 21, 43 - 29, 44 - 30, 45 - 31, 47 - 32, 47 - 33]
    our_lo = [32 - 21, 42 - 29, 43 - 30, 44 - 31, 45 - 32, 46 - 33]
    our_hi = [33 - 21, 42 - 29, 43 - 30, 44 - 31, 46 - 32, 47 - 33]

    ax2.scatter(x - 0.16, bora_shift, s=30, marker="x", color="#7a7a7a", linewidths=1.2, zorder=3, label="Boza–Radziszowski (2025)")
    ax2.scatter(x + 0.16, star_shift, s=26, marker="+", color="#dc8969", linewidths=1.2, zorder=3, label="Iterated star S(S(n))")

    for i, (lo, hi) in enumerate(zip(our_lo, our_hi)):
        if lo == hi:
            ax2.scatter([x[i]], [lo], s=44, marker="o", facecolors="#1b76d2", edgecolors="#000000", linewidths=0.75, zorder=5)
        else:
            ax2.vlines(x[i], lo, hi, color="#483e8c", linewidth=2.1, zorder=4)
            ax2.scatter([x[i], x[i]], [lo, hi], s=26, marker="_", color="#483e8c", linewidths=1.8, zorder=5)
            ax2.scatter([x[i]], [lo], s=24, marker="o", facecolors="#ffffff", edgecolors="#483e8c", linewidths=1.0, zorder=5)
            ax2.scatter([x[i]], [hi], s=24, marker="o", facecolors="#483e8c", edgecolors="#000000", linewidths=0.6, zorder=5)

    ax2.scatter([], [], s=40, marker="o", facecolors="#1b76d2", edgecolors="#000000", linewidths=0.7, label="Exact Lean value (B29, B30, B31)")
    ax2.plot([], [], color="#483e8c", linewidth=2.0, label="Verified width-1 window")

    ax2.set_xticks(x)
    ax2.set_xticklabels([f"B{n}" for n in ns])
    ax2.set_ylim(10.5, 16.0)
    ax2.set_yticks([11, 12, 13, 14, 15, 16])
    ax2.set_xlabel("Book parameter n")
    ax2.set_ylabel("Excess R(C4, Bn) − n")
    ax2.set_title("(b) Quadrilateral-Book Bounds")
    ax2.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.95, fontsize=6.6, borderpad=0.35, labelspacing=0.25)

    fig.tight_layout(pad=0.8, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_fig2_witnesses_and_lean(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.8, 2.95), gridspec_kw={"width_ratios": [1.05, 1.15]}
    )

    # Panel (a): 12 verified explicit witnesses (vertices vs edge density %)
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

    # Panel (b): Lean 4.33.1 theorem count across the 10 verified modules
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
    """Create 1200x675 Rule 17 proof card PNG stripped of ALL PNG metadata chunks."""
    setup_style()
    fig = plt.figure(figsize=(12.0, 6.75), dpi=100, facecolor="#ffffff")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="#ffffff")
    ax.set_xlim(0, 1200)
    ax.set_ylim(0, 675)
    ax.axis("off")

    # Clean academic header band
    ax.add_patch(mpatches.Rectangle((0, 560), 1200, 115, facecolor="#102542", edgecolor="none"))
    ax.text(44, 622, "Exact Book and Quadrilateral-Book Ramsey Numbers", color="#ffffff", fontsize=24, fontweight="bold", va="center")
    ax.text(44, 584, "Spectral Moment Bounds, Explicit Orbit Witnesses, and Pure-Kernel Lean 4.33.1 Proofs", color="#d9e4f5", fontsize=13.5, va="center")

    # 4 metric cards
    cards = [
        ("11", "Exact Ramsey Values", "5 Gap-5, 3 Even Gap-6, 3 C4-Book", "#1b76d2"),
        ("47", "Strict Upper Improvements", "37 Gap-5 + 7 Even Gap-6 + 3 C4-Book", "#483e8c"),
        ("50", "Lean 4.33.1 Upper Bounds", "leanchecker exit 0, standard axioms only", "#0d6e5b"),
        ("12", "Verified Explicit Witnesses", "6 orbit graphs + 6 ER(q) subgraphs", "#b85c38"),
    ]
    for idx, (num, title, sub, col) in enumerate(cards):
        x0 = 44 + idx * 284
        ax.add_patch(mpatches.FancyBboxPatch((x0, 395), 264, 138, boxstyle="square,pad=0", facecolor="#f7f9fc", edgecolor="#000000", linewidth=1.1))
        ax.add_patch(mpatches.Rectangle((x0, 526), 264, 7, facecolor=col, edgecolor="none"))
        ax.text(x0 + 18, 486, num, color=col, fontsize=34, fontweight="bold", va="center")
        ax.text(x0 + 18, 442, title, color="#000000", fontsize=12, fontweight="bold", va="center")
        ax.text(x0 + 18, 415, sub, color="#333333", fontsize=9.5, va="center")

    # Two summary boxes
    ax.add_patch(mpatches.Rectangle((44, 86), 556, 282, facecolor="#ffffff", edgecolor="#000000", linewidth=1.0))
    ax.text(64, 342, "Eleven Exact Ramsey Numbers Determined", color="#102542", fontsize=14, fontweight="bold", va="center")
    exact_lines = [
        "Gap-5 Books (beats Rousseau-Sheehan 1978, 4m+12):",
        "  R(B8, B13) = 43*   R(B10, B15) = 51*   R(B13, B18) = 63",
        "  R(B15, B20) = 71   R(B18, B23) = 83",
        "Even Gap-6 Books (beats Rousseau-Sheehan 1978, 4m+14):",
        "  R(B14, B20) = 69   R(B16, B22) = 77   R(B18, B24) = 85",
        "Quadrilateral-Book (self-contained, zero S(k) axioms):",
        "  R(C4, B29) = 42    R(C4, B30) = 43    R(C4, B31) = 44",
        "*Lower bounds credited to laserbear (2026-12-18).",
    ]
    for k, ln in enumerate(exact_lines):
        w = "bold" if ln.endswith(":") else "normal"
        fs = 10.2 if not ln.startswith("*") else 9.0
        col = "#102542" if w == "bold" else ("#444444" if ln.startswith("*") else "#000000")
        ax.text(64, 306 - k * 29, ln, color=col, fontsize=fs, fontweight=w, va="center")

    ax.add_patch(mpatches.Rectangle((620, 86), 536, 282, facecolor="#ffffff", edgecolor="#000000", linewidth=1.0))
    ax.text(640, 342, "Verification & Open-Frontier Summary", color="#102542", fontsize=14, fontweight="bold", va="center")
    ver_lines = [
        "Gap-5 range: all 31 non-square orders in 17 <= m <= 50",
        "  plus m in {7, 8, 9, 10, 13, 15} proved R(Bm, Bm+5) <= 4m+11.",
        "Even Gap-6: m in {12, 14, 16, 18, 20, 22, 28} <= 4m+13.",
        "C4-Book windows: B32 in {45,46} (< DS1 47),",
        "  B33 in {46,47}, B21 in {32,33} (self-contained Lean).",
        "Kernel checks: 50 upper bounds + 3 C4 exact in Lean 4.33.1,",
        "  leanchecker rc=0, 0 sorry, standard axioms only.",
        "Witnesses: 6 C4 in Lean + 6 book dual-verified in Python.",
    ]
    for k, ln in enumerate(ver_lines):
        ax.text(640, 306 - k * 29, ln, color="#000000", fontsize=10.2, va="center")

    # Footer
    ax.add_patch(mpatches.Rectangle((0, 0), 1200, 56, facecolor="#f0f4f8", edgecolor="none"))
    ax.text(44, 28, "Christopher Hamilton (ORCID: 0009-0007-5367-8615)  |  Pure-Math Machine-Checked Archive  |  2026-12-22", color="#102542", fontsize=10.5, va="center")

    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=100)
    plt.close(fig)
    buf.seek(0)
    im = Image.open(buf).convert("RGB")
    assert im.size == (1200, 675), im.size
    # Strip ALL PNG metadata chunks explicitly by saving fresh RGB image with no pnginfo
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
    print("FIGURES_AND_CARD_BUILT_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
