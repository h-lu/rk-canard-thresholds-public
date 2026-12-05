#!/usr/bin/env python3
"""Production driver for completion-selected van der Pol threshold data.

The imported solver computes numerical approximations to invariant graphs
selected by one fixed periodic common collar completion.  This driver runs
every plotted parameter triple independently, writes auditable tabular and
graph data, and produces a pure-vector two-panel PDF.  It does not use the
asymptotic coefficient to obtain any numerical threshold.

Default production grids
------------------------

Panel A:
    r = .08, .07, .06, .052, .046, .04; h=.4;
    rho = 1/24, 1/12, 1/8.

Panel B:
    r=.06; h = .50, .40, .32, .25, .20, .16, .125;
    rho = 1/24, 1/8.

The production run also computes an independent N=512 representative case
and compares it with the N=1024 result already present in Panel A.  ``--quick``
uses a smaller plotting grid and N<=256, writes separate ``*_quick`` files,
and skips this production refinement.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import importlib.metadata
import json
import math
import os
import platform
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Iterable

# Avoid nested BLAS/OpenMP parallelism inside independent worker processes.
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np

from make_invariant_graph_threshold_validation import (
    ATTRACTING,
    PERIOD,
    REPELLING,
    Settings,
    ThresholdProblem,
    periodic_coordinate,
    periodic_spline,
    predicted_Q,
    run_case,
)


HERE = Path(__file__).resolve().parent
STEM = "common_completion_threshold_validation"

PANEL_A_R = (0.080, 0.070, 0.060, 0.052, 0.046, 0.040)
PANEL_A_RHO = (1.0 / 24.0, 1.0 / 12.0, 1.0 / 8.0)
PANEL_B_H = (0.50, 0.40, 0.32, 0.25, 0.20, 0.16, 0.125)
PANEL_B_RHO = (1.0 / 24.0, 1.0 / 8.0)


@dataclass(frozen=True)
class Case:
    case_id: str
    panel: str
    r: float
    h: float
    rho: float
    nodes: int
    save_graphs: bool = False


def float_tag(value: float, digits: int = 8) -> str:
    text = f"{value:.{digits}g}"
    return text.replace("-", "m").replace(".", "p").replace("+", "")


def make_case_id(panel: str, r: float, h: float, rho: float, nodes: int) -> str:
    return (
        f"{panel}_r{float_tag(r)}_h{float_tag(h)}_"
        f"rho{float_tag(rho)}_N{nodes}"
    )


def build_cases(nodes: int, quick: bool) -> list[Case]:
    if quick:
        r_values = (0.060,)
        h_values = (0.40, 0.20)
    else:
        r_values = PANEL_A_R
        h_values = PANEL_B_H

    cases: list[Case] = []
    for r in r_values:
        for rho in PANEL_A_RHO:
            representative = (
                math.isclose(r, 0.060)
                and math.isclose(rho, 1.0 / 24.0)
            )
            case_id = make_case_id("panel_a", r, 0.40, rho, nodes)
            cases.append(
                Case(case_id, "panel_a", r, 0.40, rho, nodes, representative)
            )
    for h in h_values:
        for rho in PANEL_B_RHO:
            case_id = make_case_id("panel_b", 0.060, h, rho, nodes)
            cases.append(Case(case_id, "panel_b", 0.060, h, rho, nodes))

    if not quick:
        coarse_nodes = 512
        case_id = make_case_id(
            "refinement", 0.060, 0.40, 1.0 / 24.0, coarse_nodes
        )
        cases.append(
            Case(
                case_id,
                "refinement",
                0.060,
                0.40,
                1.0 / 24.0,
                coarse_nodes,
            )
        )
    return cases


def compute_case(case: Case) -> dict[str, Any]:
    """Worker entry point: one process owns one complete threshold problem."""

    settings = Settings(r=case.r, h=case.h, rho=case.rho, nodes=case.nodes)
    result = dict(run_case(settings))
    threshold = dict(result["threshold"])
    threshold["theoretical_normalized_a_shift"] = -predicted_Q(case.rho)
    threshold["coefficient_error"] = (
        threshold["normalized_a_shift"]
        - threshold["theoretical_normalized_a_shift"]
    )
    result["threshold"] = threshold
    result["case"] = asdict(case)

    graph_arrays: dict[str, np.ndarray] | None = None
    if case.save_graphs:
        # Reconstruct only the four representative graphs at the already
        # computed roots.  The production threshold itself is not recomputed.
        problem = ThresholdProblem(settings)
        saved_graphs: dict[str, np.ndarray] = {}
        for side, name in ((ATTRACTING, "att"), (REPELLING, "rep")):
            flow_graph, _ = problem.flow_graph(side, threshold["L_flow"])
            map_graph, _ = problem.map_graph(side, threshold["L_map"])
            saved_graphs[f"flow_{name}_V"] = np.asarray(flow_graph)
            saved_graphs[f"map_{name}_V"] = np.asarray(map_graph)
        circle = np.linspace(0.0, PERIOD, settings.nodes, endpoint=False)
        xi = periodic_coordinate(circle)
        graph_arrays = {
            "circle_coordinate": circle,
            "xi_representative": xi,
            "u_att": xi,
            "u_rep": -xi,
            **saved_graphs,
        }
    result["graphs"] = graph_arrays
    return result


def run_cases(cases: list[Case], workers: int) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=workers) as executor:
        futures = {executor.submit(compute_case, case): case for case in cases}
        complete = 0
        for future in as_completed(futures):
            case = futures[future]
            try:
                result = future.result()
            except Exception as error:
                for pending in futures:
                    pending.cancel()
                raise RuntimeError(f"case {case.case_id} failed") from error
            results.append(result)
            complete += 1
            threshold = result["threshold"]
            print(
                f"[{complete:02d}/{len(cases):02d}] {case.case_id}: "
                f"Q={threshold['Q']:.12g}",
                file=sys.stderr,
                flush=True,
            )
    results.sort(key=lambda result: result["case"]["case_id"])
    return results


def output_paths(quick: bool) -> dict[str, Path]:
    suffix = "_quick" if quick else ""
    stem = HERE / f"{STEM}{suffix}"
    return {
        "primary_csv": Path(f"{stem}_data.csv"),
        "diagnostics_csv": Path(f"{stem}_diagnostics.csv"),
        "metadata_json": Path(f"{stem}_metadata.json"),
        "graphs_npz": Path(f"{stem}_representative_graphs.npz"),
        "pdf": Path(f"{stem}.pdf"),
    }


def primary_row(result: dict[str, Any]) -> dict[str, Any]:
    case = result["case"]
    threshold = result["threshold"]
    aggregate = result["aggregate_diagnostics"]
    stage = aggregate["stage"]
    graph_audit = result["graph_audit"]
    joint = threshold["joint_scaled_residual"]
    return {
        "case_id": case["case_id"],
        "panel": case["panel"],
        "r": case["r"],
        "epsilon": case["r"] ** 2,
        "h": case["h"],
        "rho": case["rho"],
        "nodes": case["nodes"],
        "L_flow": threshold["L_flow"],
        "L_map": threshold["L_map"],
        "Q": threshold["Q"],
        "normalized_a_shift": threshold["normalized_a_shift"],
        "theoretical_normalized_a_shift": threshold[
            "theoretical_normalized_a_shift"
        ],
        "coefficient_error": threshold["coefficient_error"],
        "scaled_flow_splitting_slope_L": threshold[
            "scaled_flow_splitting_slope_L"
        ],
        "scaled_map_splitting_slope_L": threshold[
            "scaled_map_splitting_slope_L"
        ],
        "matched_graph_quotient_max": threshold[
            "matched_graph_quotient_max"
        ],
        "h_squared_abs_Q": case["h"] ** 2 * abs(threshold["Q"]),
        "joint_flow_residual": joint[0],
        "joint_map_residual": joint[1],
        "max_local_flow_invariance": aggregate[
            "maximum_local_flow_graph_invariance"
        ],
        "max_local_flow_tangency": aggregate[
            "maximum_local_flow_tangency_residual"
        ],
        "max_local_map_invariance": aggregate[
            "maximum_local_map_graph_invariance"
        ],
        "max_global_flow_invariance": aggregate[
            "maximum_flow_graph_invariance"
        ],
        "max_global_flow_tangency": aggregate[
            "maximum_flow_tangency_residual"
        ],
        "max_global_map_invariance": aggregate[
            "maximum_map_graph_invariance"
        ],
        "max_section_landing_residual": aggregate[
            "maximum_section_landing_residual"
        ],
        "max_physical_stage_residual": stage["maximum_physical_residual"],
        "minimum_base_derivative": aggregate[
            "minimum_completed_base_derivative"
        ],
        "minimum_base_spacing": aggregate["minimum_completed_base_spacing"],
        "minimum_normal_strip_margin": aggregate[
            "minimum_normal_strip_margin"
        ],
        "max_contained_inverse_roundtrip": aggregate[
            "maximum_forward_inverse_roundtrip"
        ],
        "max_periodic_spline_value_seam": aggregate[
            "maximum_periodic_spline_value_seam"
        ],
        "max_periodic_spline_derivative_seam": aggregate[
            "maximum_periodic_spline_derivative_seam"
        ],
        "minimum_completed_normal_gap": aggregate[
            "minimum_completed_normal_gap"
        ],
        "minimum_flow_strip_inward_margin": aggregate[
            "minimum_flow_strip_inward_margin"
        ],
        "minimum_map_strip_inward_margin": aggregate[
            "minimum_map_strip_inward_margin"
        ],
        "minimum_completed_base_speed": aggregate[
            "minimum_completed_base_speed"
        ],
        "minimum_strip_base_map_derivative": aggregate[
            "minimum_strip_base_map_derivative"
        ],
        "maximum_local_field_completion_mismatch": aggregate[
            "maximum_local_field_completion_mismatch"
        ],
        "maximum_local_map_completion_mismatch": aggregate[
            "maximum_local_map_completion_mismatch"
        ],
        "minimum_section_source_overlap_margin": aggregate[
            "minimum_section_source_overlap_margin"
        ],
        "maximum_checked_stage_abs_u": stage["maximum_checked_stage_abs_u"],
        "maximum_checked_output_abs_u": stage["maximum_checked_output_abs_u"],
        "max_graph_final_update": max(
            value
            for key, value in graph_audit.items()
            if key.endswith("graph_final_update")
        ),
    }


def write_primary_csv(path: Path, results: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = [primary_row(result) for result in results]
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    return rows


def flatten_numeric(prefix: str, value: Any) -> list[tuple[str, float]]:
    rows: list[tuple[str, float]] = []
    if isinstance(value, dict):
        for key in sorted(value):
            child = f"{prefix}.{key}" if prefix else str(key)
            rows.extend(flatten_numeric(child, value[key]))
    elif isinstance(value, (list, tuple)):
        for index, item in enumerate(value):
            rows.extend(flatten_numeric(f"{prefix}[{index}]", item))
    elif isinstance(value, (int, float, np.integer, np.floating)):
        rows.append((prefix, float(value)))
    return rows


def write_diagnostics_csv(
    path: Path,
    results: list[dict[str, Any]],
    matched_cauchy: dict[str, Any] | None,
) -> None:
    fieldnames = (
        "case_id",
        "panel",
        "r",
        "h",
        "rho",
        "nodes",
        "scope",
        "metric",
        "value",
    )
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        for result in results:
            case = result["case"]
            for scope in (
                "threshold",
                "flow_section",
                "map_section",
                "graph_audit",
                "aggregate_diagnostics",
            ):
                for metric, value in flatten_numeric("", result[scope]):
                    writer.writerow(
                        {
                            "case_id": case["case_id"],
                            "panel": case["panel"],
                            "r": case["r"],
                            "h": case["h"],
                            "rho": case["rho"],
                            "nodes": case["nodes"],
                            "scope": scope,
                            "metric": metric,
                            "value": value,
                        }
                    )
        if matched_cauchy is not None:
            summary = matched_cauchy["summary"]
            for metric, value in sorted(summary.items()):
                if metric in {"r", "rho", "nodes"}:
                    continue
                writer.writerow(
                    {
                        "case_id": "matched_cauchy_r0p06_rho1over24",
                        "panel": "diagnostic",
                        "r": summary["r"],
                        "h": "0.4_vs_0.2",
                        "rho": summary["rho"],
                        "nodes": int(summary["nodes"]),
                        "scope": "matched_cauchy",
                        "metric": metric,
                        "value": value,
                    }
                )


def representative_result(results: list[dict[str, Any]]) -> dict[str, Any]:
    matches = [result for result in results if result["graphs"] is not None]
    if len(matches) != 1:
        raise RuntimeError(f"expected one representative graph case, got {len(matches)}")
    return matches[0]


def compute_matched_cauchy(
    representative: dict[str, Any], nodes: int
) -> dict[str, Any]:
    """Compare U_h=(V_map(h,L)-V_flow(L))/(h^2 epsilon) at h=.4,.2."""

    case = representative["case"]
    threshold = representative["threshold"]
    r = float(case["r"])
    rho = float(case["rho"])
    epsilon = r * r
    L_fixed = float(threshold["L_flow"])
    local_points = np.linspace(
        Settings.local_left + 0.01,
        Settings.local_right - 0.01,
        Settings.diagnostic_points,
    )

    graphs = representative["graphs"]
    if graphs is None:
        raise RuntimeError("representative flow graphs are unavailable")
    output_arrays: dict[str, np.ndarray] = {"matched_local_xi": local_points}
    summaries: dict[str, float] = {
        "r": r,
        "rho": rho,
        "epsilon": epsilon,
        "L_fixed": L_fixed,
        "h_coarse": 0.40,
        "h_fine": 0.20,
        "nodes": float(nodes),
    }

    map_graphs: dict[tuple[float, int], np.ndarray] = {}
    for h in (0.40, 0.20):
        settings = Settings(r=r, h=h, rho=rho, nodes=nodes)
        problem = ThresholdProblem(settings)
        for side in (ATTRACTING, REPELLING):
            map_graphs[(h, side)] = problem.map_graph(side, L_fixed)[0]

    for side, name in ((ATTRACTING, "att"), (REPELLING, "rep")):
        flow_values = np.asarray(graphs[f"flow_{name}_V"])
        flow_local = np.asarray(
            periodic_spline(flow_values)(local_points % PERIOD)
        )
        U_values: dict[float, np.ndarray] = {}
        for h in (0.40, 0.20):
            map_local = np.asarray(
                periodic_spline(map_graphs[(h, side)])(local_points % PERIOD)
            )
            U = (map_local - flow_local) / (h * h * epsilon)
            U_values[h] = U
            tag = "h040" if math.isclose(h, 0.40) else "h020"
            output_arrays[f"matched_U_{tag}_{name}"] = U
            summaries[f"{name}_U_{tag}_max_norm"] = float(np.max(np.abs(U)))
        difference = U_values[0.40] - U_values[0.20]
        output_arrays[f"matched_U_h040_minus_h020_{name}"] = difference
        summaries[f"{name}_U_cauchy_max_norm"] = float(
            np.max(np.abs(difference))
        )
    return {"summary": summaries, "arrays": output_arrays}


def write_graphs_npz(
    path: Path, result: dict[str, Any], matched_cauchy: dict[str, Any] | None
) -> None:
    case = result["case"]
    threshold = result["threshold"]
    graphs = result["graphs"]
    if graphs is None:
        raise RuntimeError("representative graph arrays are missing")
    cauchy_arrays = {} if matched_cauchy is None else matched_cauchy["arrays"]
    np.savez_compressed(
        path,
        **graphs,
        **cauchy_arrays,
        r=np.array(case["r"]),
        epsilon=np.array(case["r"] ** 2),
        h=np.array(case["h"]),
        rho=np.array(case["rho"]),
        nodes=np.array(case["nodes"]),
        L_flow=np.array(threshold["L_flow"]),
        L_map=np.array(threshold["L_map"]),
        Q=np.array(threshold["Q"]),
        normal_strip=np.array([-1.2, -0.2]),
    )


def rho_label(rho: float) -> str:
    if math.isclose(rho, 1.0 / 24.0):
        return r"$\rho=1/24$"
    if math.isclose(rho, 1.0 / 12.0):
        return r"$\rho=1/12$"
    if math.isclose(rho, 1.0 / 8.0):
        return r"$\rho=1/8$"
    return rf"$\rho={rho:.4g}$"


def make_figure(path: Path, rows: list[dict[str, Any]]) -> None:
    import matplotlib

    matplotlib.use("pdf")
    import matplotlib.pyplot as plt

    matplotlib.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 8.2,
            "axes.labelsize": 8.5,
            "legend.fontsize": 7.3,
            "xtick.labelsize": 7.5,
            "ytick.labelsize": 7.5,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "axes.linewidth": 0.7,
        }
    )
    colors = ("#2166ac", "#4d4d4d", "#b2182b")
    markers = ("o", "s", "^")
    linestyles = ("-", "--", "-.")
    figure, axes = plt.subplots(1, 2, figsize=(7.15, 3.05))

    panel_a = [row for row in rows if row["panel"] == "panel_a"]
    ax = axes[0]
    for index, rho in enumerate(PANEL_A_RHO):
        series = sorted(
            (row for row in panel_a if math.isclose(row["rho"], rho)),
            key=lambda row: row["r"],
        )
        if not series:
            continue
        ax.plot(
            [row["r"] for row in series],
            [row["normalized_a_shift"] for row in series],
            color=colors[index],
            marker=markers[index],
            linestyle=linestyles[index],
            linewidth=1.0,
            markersize=4.0,
            markerfacecolor="white" if index == 1 else colors[index],
            markeredgewidth=0.8,
            label=rho_label(rho),
        )
        theory = series[0]["theoretical_normalized_a_shift"]
        ax.axhline(
            theory,
            color=colors[index],
            linestyle=(0, (1.5, 2.0)),
            linewidth=0.75,
            alpha=0.8,
        )
    ax.axhline(0.0, color="0.65", linewidth=0.55, zorder=0)
    ax.set_xlabel(r"$r=\sqrt{\varepsilon}$")
    ax.set_ylabel(r"$(a_{\mathrm{rk}}-a_{\mathrm{fl}})/(h^2\varepsilon^2)$")
    ax.set_title("(a) Fold-response coefficient")
    ax.legend(frameon=False, loc="best", handlelength=2.4)
    ax.grid(True, linewidth=0.35, color="0.88")

    panel_b = [row for row in rows if row["panel"] == "panel_b"]
    ax = axes[1]
    for index, rho in enumerate(PANEL_B_RHO):
        color_index = 0 if math.isclose(rho, 1.0 / 24.0) else 2
        series = sorted(
            (row for row in panel_b if math.isclose(row["rho"], rho)),
            key=lambda row: row["h"],
        )
        ax.loglog(
            [row["h"] for row in series],
            [row["h_squared_abs_Q"] for row in series],
            color=colors[color_index],
            marker=markers[color_index],
            linestyle=linestyles[color_index],
            linewidth=1.0,
            markersize=4.0,
            markerfacecolor="white" if color_index == 2 else colors[color_index],
            markeredgewidth=0.8,
            label=rho_label(rho),
        )
    # Dimensioned slope-two guide, placed below the data and labelled by slope.
    guide_h = np.array([0.15, 0.30])
    guide_scale = 0.30 * min(row["h_squared_abs_Q"] for row in panel_b) / 0.125**2
    ax.loglog(
        guide_h,
        guide_scale * guide_h**2,
        color="0.25",
        linestyle=(0, (2.5, 2.0)),
        linewidth=0.8,
    )
    ax.text(
        0.205,
        guide_scale * 0.205**2 * 0.75,
        "slope 2",
        color="0.25",
        fontsize=7.2,
        rotation=29,
        ha="center",
        va="top",
    )
    ax.set_xlabel(r"$h$")
    ax.set_ylabel(r"$|a_{\mathrm{rk}}-a_{\mathrm{fl}}|/\varepsilon^2=h^2|Q|$")
    ax.set_title(r"(b) Fixed $r=0.06$")
    ax.legend(frameon=False, loc="upper left", handlelength=2.4)
    ax.grid(True, which="both", linewidth=0.35, color="0.88")

    figure.tight_layout(w_pad=1.4)
    figure.savefig(path, bbox_inches="tight", metadata={"Creator": "Matplotlib"})
    plt.close(figure)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def analytic_completion_margins() -> dict[str, float]:
    """Safe analytic margins on the fixed strip and production L bracket."""

    epsilon_max = max(PANEL_A_R) ** 2
    absolute_L_max = max(abs(value) for value in Settings.flow_L_bracket)
    parameter_allowance = epsilon_max * absolute_L_max
    xi_right = Settings.chi_support_right
    # A=-V on V in [-1.2,-.2].  The weakest local normal derivative is
    # 2*xi+xi^2 (eta=-1) at the right support endpoint.
    normal_gap = -(2.0 * xi_right + xi_right * xi_right)
    lower_local_margin = (
        -1.4 * xi_right - 1.2 * xi_right * xi_right - parameter_allowance
    )
    upper_local_margin = -(
        0.6 * xi_right + 0.2 * xi_right * xi_right + parameter_allowance
    )
    return {
        "minimum_base_speed_on_strip": 0.2,
        "normal_derivative_gap": normal_gap,
        "lower_strip_inward_margin": min(0.3, lower_local_margin),
        "upper_strip_inward_margin": min(0.2, upper_local_margin),
        "parameter_allowance_epsilon_abs_L": parameter_allowance,
    }


def diagnostic_extrema(rows: list[dict[str, Any]]) -> dict[str, float]:
    plotted = [row for row in rows if row["panel"] in {"panel_a", "panel_b"}]
    return {
        "maximum_absolute_joint_residual": max(
            max(abs(row["joint_flow_residual"]), abs(row["joint_map_residual"]))
            for row in plotted
        ),
        "maximum_local_flow_invariance": max(
            row["max_local_flow_invariance"] for row in plotted
        ),
        "maximum_local_flow_tangency": max(
            row["max_local_flow_tangency"] for row in plotted
        ),
        "maximum_local_map_invariance": max(
            row["max_local_map_invariance"] for row in plotted
        ),
        "maximum_global_flow_invariance": max(
            row["max_global_flow_invariance"] for row in plotted
        ),
        "maximum_global_flow_tangency": max(
            row["max_global_flow_tangency"] for row in plotted
        ),
        "maximum_global_map_invariance": max(
            row["max_global_map_invariance"] for row in plotted
        ),
        "maximum_section_landing_residual": max(
            row["max_section_landing_residual"] for row in plotted
        ),
        "maximum_physical_stage_residual": max(
            row["max_physical_stage_residual"] for row in plotted
        ),
        "minimum_base_derivative": min(
            row["minimum_base_derivative"] for row in plotted
        ),
        "minimum_base_spacing": min(
            row["minimum_base_spacing"] for row in plotted
        ),
        "minimum_normal_strip_margin": min(
            row["minimum_normal_strip_margin"] for row in plotted
        ),
        "maximum_contained_inverse_roundtrip": max(
            row["max_contained_inverse_roundtrip"] for row in plotted
        ),
        "maximum_periodic_spline_value_seam": max(
            row["max_periodic_spline_value_seam"] for row in plotted
        ),
        "maximum_periodic_spline_derivative_seam": max(
            row["max_periodic_spline_derivative_seam"] for row in plotted
        ),
        "maximum_graph_final_update": max(
            row["max_graph_final_update"] for row in plotted
        ),
        "minimum_scaled_flow_splitting_slope_L": min(
            row["scaled_flow_splitting_slope_L"] for row in plotted
        ),
        "minimum_scaled_map_splitting_slope_L": min(
            row["scaled_map_splitting_slope_L"] for row in plotted
        ),
        "maximum_matched_graph_quotient": max(
            row["matched_graph_quotient_max"] for row in plotted
        ),
        "minimum_completed_normal_gap": min(
            row["minimum_completed_normal_gap"] for row in plotted
        ),
        "minimum_flow_strip_inward_margin": min(
            row["minimum_flow_strip_inward_margin"] for row in plotted
        ),
        "minimum_map_strip_inward_margin": min(
            row["minimum_map_strip_inward_margin"] for row in plotted
        ),
        "minimum_completed_base_speed": min(
            row["minimum_completed_base_speed"] for row in plotted
        ),
        "minimum_strip_base_map_derivative": min(
            row["minimum_strip_base_map_derivative"] for row in plotted
        ),
        "maximum_local_field_completion_mismatch": max(
            row["maximum_local_field_completion_mismatch"] for row in plotted
        ),
        "maximum_local_map_completion_mismatch": max(
            row["maximum_local_map_completion_mismatch"] for row in plotted
        ),
        "minimum_section_source_overlap_margin": min(
            row["minimum_section_source_overlap_margin"] for row in plotted
        ),
        "maximum_checked_stage_abs_u": max(
            row["maximum_checked_stage_abs_u"] for row in plotted
        ),
        "maximum_checked_output_abs_u": max(
            row["maximum_checked_output_abs_u"] for row in plotted
        ),
    }


def software_version(package: str) -> str:
    try:
        return importlib.metadata.version(package)
    except importlib.metadata.PackageNotFoundError:
        return "not installed"


def write_metadata(
    path: Path,
    output: dict[str, Path],
    rows: list[dict[str, Any]],
    results: list[dict[str, Any]],
    representative: dict[str, Any],
    matched_cauchy: dict[str, Any] | None,
    quick: bool,
    workers: int,
) -> None:
    refinement_rows = [row for row in rows if row["panel"] == "refinement"]
    fine_row = next(
        row
        for row in rows
        if row["panel"] == "panel_a"
        and math.isclose(row["r"], 0.060)
        and math.isclose(row["h"], 0.40)
        and math.isclose(row["rho"], 1.0 / 24.0)
    )
    refinement: dict[str, Any] | None = None
    if refinement_rows:
        coarse = refinement_rows[0]
        refinement = {
            "coarse_nodes": coarse["nodes"],
            "fine_nodes": fine_row["nodes"],
            "coarse_Q": coarse["Q"],
            "fine_Q": fine_row["Q"],
            "absolute_Q_difference": abs(coarse["Q"] - fine_row["Q"]),
        }

    solver_path = Path(
        sys.modules["make_invariant_graph_threshold_validation"].__file__
    ).resolve()
    metadata = {
        "status": "COMPUTED_COMMON_COMPLETION_INVARIANT_GRAPH_THRESHOLDS",
        "semantics": (
            "Numerical approximations to local invariant-graph thresholds "
            "selected by one fixed smooth periodic common collar completion; "
            "not global van der Pol thresholds and not interval certified."
        ),
        "quick_run": quick,
        "workers": workers,
        "independent_case_count": len(results),
        "plotted_row_count": sum(
            row["panel"] in {"panel_a", "panel_b"} for row in rows
        ),
        "grids": {
            "panel_a_r": list((0.060,) if quick else PANEL_A_R),
            "panel_a_h": 0.40,
            "panel_a_rho": list(PANEL_A_RHO),
            "panel_b_r": 0.060,
            "panel_b_h": list((0.40, 0.20) if quick else PANEL_B_H),
            "panel_b_rho": list(PANEL_B_RHO),
            "nodes": fine_row["nodes"],
        },
        "completion": {
            "circle": "xi in R/(2Z)",
            "side_coordinate": "u=eta*xi; eta=+1 attracting, eta=-1 repelling",
            "local_interval": "I=[-1/2,-1/8]",
            "normal_strip": "V in [-1.2,-0.2]",
            "base_field": "dot(xi)=epsilon*A, A=-V",
            "local_normal_field": (
                "B_eta=xi-eta*epsilon*L+(2*xi-eta*xi^2)*V"
            ),
            "exterior_normal_field": "B_out=-0.5*(V+0.6)",
            "field_cutoff": (
                "chi=1 on [-0.55,-0.09], support in "
                "[-0.625,-0.0625]"
            ),
            "defect_cutoff": (
                "zeta=1 on I, support in [-0.54,-0.10] subset {chi=1}"
            ),
            "completed_map": "P_tilde=F_tilde+zeta*(P_original_conjugated-F_local)",
            "analytic_margins": analytic_completion_margins(),
        },
        "threshold_parameterization": (
            "L_rk=L_flow+h^2*epsilon*Q; "
            "(a_rk-a_flow)/(h^2*epsilon^2)=-Q"
        ),
        "theory_reference_only": (
            "beta_rho=1/12-rho; theoretical normalized a shift=-beta_rho/8"
        ),
        "figure_note": (
            "In Panel B the rho=1/24 and rho=1/8 absolute-shift curves "
            "overlap at plotting resolution."
        ),
        "representative_graphs": {
            "case_id": representative["case"]["case_id"],
            "arrays": sorted(representative["graphs"]),
            "matched_cauchy_arrays": (
                []
                if matched_cauchy is None
                else sorted(matched_cauchy["arrays"])
            ),
        },
        "matched_cauchy": (
            None if matched_cauchy is None else matched_cauchy["summary"]
        ),
        "refinement": refinement,
        "diagnostic_extrema": diagnostic_extrema(rows),
        "software": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": software_version("scipy"),
            "matplotlib": software_version("matplotlib"),
        },
        "provenance": {
            "driver_sha256": sha256(Path(__file__).resolve()),
            "solver_sha256": sha256(solver_path),
            "primary_csv_sha256": sha256(output["primary_csv"]),
            "diagnostics_csv_sha256": sha256(output["diagnostics_csv"]),
            "representative_graphs_npz_sha256": sha256(output["graphs_npz"]),
            "figure_pdf_sha256": sha256(output["pdf"]),
        },
    }
    path.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def parse_arguments(arguments: Iterable[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--quick", action="store_true", help="small grids, N<=256, separate files"
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=min(4, os.cpu_count() or 1),
        help="number of independent ProcessPool workers",
    )
    parser.add_argument("--nodes", type=int, default=1024)
    return parser.parse_args(arguments)


def main(arguments: Iterable[str] | None = None) -> None:
    args = parse_arguments(arguments)
    if args.workers < 1:
        raise ValueError("--workers must be positive")
    if args.nodes < 64:
        raise ValueError("--nodes must be at least 64")
    nodes = min(args.nodes, 256) if args.quick else args.nodes
    cases = build_cases(nodes, args.quick)
    results = run_cases(cases, args.workers)
    paths = output_paths(args.quick)
    representative = representative_result(results)
    matched_cauchy = (
        None if args.quick else compute_matched_cauchy(representative, nodes)
    )
    rows = write_primary_csv(paths["primary_csv"], results)
    write_diagnostics_csv(paths["diagnostics_csv"], results, matched_cauchy)
    write_graphs_npz(paths["graphs_npz"], representative, matched_cauchy)
    make_figure(paths["pdf"], rows)
    write_metadata(
        paths["metadata_json"],
        paths,
        rows,
        results,
        representative,
        matched_cauchy,
        args.quick,
        args.workers,
    )
    summary = {
        "status": "complete",
        "quick": args.quick,
        "cases": len(results),
        "outputs": {key: str(value) for key, value in paths.items()},
        "diagnostic_extrema": diagnostic_extrema(rows),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
