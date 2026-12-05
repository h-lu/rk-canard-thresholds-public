#!/usr/bin/env python3
"""Produce the critical-manifold and Gaussian-cancellation figure."""

from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "fold_response_geometry.pdf"


def configure() -> None:
    plt.rcParams.update(
        {
            "figure.figsize": (7.2, 2.65),
            "font.family": "serif",
            "font.size": 9,
            "mathtext.fontset": "cm",
            "axes.labelsize": 9,
            "xtick.labelsize": 8,
            "ytick.labelsize": 8,
            "axes.linewidth": 0.7,
            "lines.linewidth": 1.35,
            "patch.linewidth": 0.7,
            "xtick.major.width": 0.65,
            "ytick.major.width": 0.65,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "pdf.fonttype": 42,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.025,
        }
    )


def geometry_panel(ax: plt.Axes) -> None:
    blue = "#0072B2"
    grey = "#4D4D4D"
    x_left = np.linspace(-1.45, 0.0, 300)
    x_right = np.linspace(0.0, 1.45, 300)
    x = np.linspace(-1.45, 1.45, 600)

    ax.plot(x_left, x_left**2, color=grey)
    ax.plot(x_right, x_right**2, color=grey, linestyle=(0, (4.0, 2.2)))
    ax.plot(x, x**2 - 0.5, color=blue, linewidth=1.8)
    ax.axvline(0.0, color="0.70", linewidth=0.8, linestyle=(0, (1.5, 2.0)))
    ax.scatter([0.0], [0.0], s=15, facecolor="white", edgecolor=grey, zorder=4)

    # The vector field on Gamma_0 is (X', Y') = (1/2, X).  At the
    # central section its direction is therefore exactly horizontal.
    ax.annotate(
        "",
        xy=(0.25, -0.5),
        xytext=(0.0, -0.5),
        arrowprops={
            "arrowstyle": "-|>",
            "color": blue,
            "lw": 1.3,
            "mutation_scale": 11,
            "shrinkA": 0.0,
            "shrinkB": 0.0,
        },
        zorder=5,
    )

    ax.text(-1.03, 1.78, "attracting branch", color=grey, va="center")
    ax.text(-0.15, 1.55, "repelling branch", color=grey, va="center")
    ax.text(-0.80, 1.08, r"$\mathcal{C}_0:\ Y=X^2$", color=grey)
    ax.text(0.43, -0.43, r"$\Gamma_0:\ Y=X^2-\frac{1}{2}$", color=blue)
    ax.text(0.09, 0.19, "fold", color=grey)
    ax.text(0.04, 1.94, r"$\Sigma_{\rm c}$", color="0.40")
    ax.text(-1.36, 2.02, r"$\mathbf{(a)}$", fontsize=9)

    ax.set_xlim(-1.45, 1.45)
    ax.set_ylim(-0.62, 2.14)
    ax.set_xlabel(r"$X$")
    ax.set_ylabel(r"$Y$", rotation=0, labelpad=9)
    ax.set_xticks([-1, 0, 1])
    ax.set_yticks([0, 1, 2])


def cancellation_panel(ax: plt.Axes) -> None:
    blue = "#0072B2"
    vermillion = "#D55E00"
    x = np.linspace(0.0, 2.35, 700)
    psi = (0.5 - 2.0 * x**2) * np.exp(-2.0 * x**2)

    ax.axhline(0.0, color="0.35", linewidth=0.75)
    ax.plot(x, psi, color="0.12", linewidth=1.5)
    ax.fill_between(
        x,
        0.0,
        psi,
        where=psi >= 0.0,
        facecolor=blue,
        edgecolor=blue,
        alpha=0.22,
        hatch="////",
        interpolate=True,
    )
    ax.fill_between(
        x,
        0.0,
        psi,
        where=psi <= 0.0,
        facecolor=vermillion,
        edgecolor=vermillion,
        alpha=0.20,
        hatch="\\\\\\\\",
        interpolate=True,
    )
    ax.axvline(0.5, color="0.65", linewidth=0.8, linestyle=(0, (1.5, 2.0)))
    ax.text(0.20, 0.20, r"$+$", color=blue, fontsize=12, ha="center")
    ax.text(1.05, -0.15, r"$-$", color=vermillion, fontsize=13, ha="center")
    ax.text(
        1.02,
        0.31,
        r"$\int_0^\infty"
        r"(\frac{1}{2}-2X^2)e^{-2X^2}\,dX=0$",
    )
    ax.text(0.06, 0.53, r"$\mathbf{(b)}$", fontsize=9)

    ax.set_xlim(0.0, 2.35)
    ax.set_ylim(-0.26, 0.58)
    ax.set_xlabel(r"$X$")
    ax.set_ylabel(r"$\psi_\alpha(X)$", rotation=90, labelpad=7)
    ax.set_xticks([0, 0.5, 1, 1.5, 2])
    ax.set_yticks([-0.2, 0, 0.2, 0.4])


def main() -> None:
    configure()
    fig, axes = plt.subplots(1, 2, gridspec_kw={"wspace": 0.34})
    geometry_panel(axes[0])
    cancellation_panel(axes[1])
    fig.savefig(OUTPUT)
    print(OUTPUT)


if __name__ == "__main__":
    main()
