#!/usr/bin/env python3
"""Compute completion-selected local van der Pol thresholds.

This module supplies the periodic-graph solver used by
``make_common_completion_threshold_validation.py``.  It computes numerical
approximations to the *actual invariant graphs* selected
by one fixed smooth periodic completion of each normally hyperbolic collar.
The completed flow and map
use the same exterior dynamics.  On a smaller collar arc the completed map
is exactly the Runge--Kutta map formed in the original affine variables
``(u,v)`` and only then conjugated to the divided coordinate

    v = phi(u) + epsilon V,       phi(u) = u**2 - u**3/3.

The attracting collar is oriented in forward time.  The repelling collar
is oriented in reverse time and uses the adjoint tableau with a negative
step, hence the contained inverse of the positive-step method.  Restrictions
of the two periodic invariant graphs are propagated by the uncompleted
flow/map to ``u=0``.  The threshold solve is parametrised as

    L_rk = L_flow + h**2 * epsilon * Q,

so the small displacement is found directly and
``(a_rk-a_flow)/(h**2*epsilon**2) = -Q``.

The completion below is a concrete convention, not a canonical global van
der Pol continuation.  Accordingly, the output is a numerical approximation
to the *local completion-selected* thresholds used by the matched theorem.
No interval certification is claimed.

The default command runs one deliberately modest case (r=0.06,
rho=1/24).  It prints a JSON record containing invariance, tangency, stage,
landing, root, seam, monotonicity, and contained-inverse diagnostics.  The
production driver imports the same solver functions to run a grid of
``(r,h,rho)`` values without changing the numerical semantics.
"""

from __future__ import annotations

import argparse
import json
import math
from dataclasses import asdict, dataclass, field, replace
from typing import Callable, Iterable

import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq


Array = np.ndarray
PERIOD = 2.0
ATTRACTING = -1
REPELLING = +1


@dataclass(frozen=True)
class Settings:
    """Numerical and completion data for one threshold computation."""

    r: float = 0.060
    h: float = 0.40
    rho: float = 1.0 / 24.0
    c1: float = 0.25
    nodes: int = 1024

    # Concrete common completion.  xi lives on R/(2Z); the local collar is
    # I=[-1/2,-1/8] and u=eta*xi, with eta=+1 on the attracting side and
    # eta=-1 on the repelling side.  Increasing xi is coreward on both.
    local_left: float = -0.500
    local_right: float = -0.125
    section_seed_abs_u: float = 0.250
    overlap_abs_u_min: float = 0.200
    overlap_abs_u_max: float = 0.250
    bridge_abs_u_limit: float = 0.260

    # chi=1 on [chi_inner_left,chi_inner_right] and is supported in the
    # larger interval.  zeta=1 on I and is supported strictly where chi=1.
    chi_support_left: float = -0.625
    chi_inner_left: float = -0.550
    chi_inner_right: float = -0.090
    chi_support_right: float = -0.0625
    defect_support_left: float = -0.540
    defect_support_right: float = -0.100
    exterior_normal_rate: float = 0.50
    exterior_normal_level: float = -0.60
    normal_strip_lower: float = -1.20
    normal_strip_upper: float = -0.20

    flow_graph_time: float = 1.60
    graph_tolerance: float = 2.0e-11
    graph_max_iterations: int = 500
    ode_rtol: float = 2.0e-12
    ode_atol: float = 2.0e-14
    stage_tolerance: float = 2.0e-13
    stage_max_iterations: int = 14
    root_xtol: float = 2.0e-11
    slope_step_L: float = 2.0e-4
    flow_L_bracket: tuple[float, float] = (-0.8, 0.8)
    Q_bracket: tuple[float, float] = (-0.08, 0.08)
    diagnostic_points: int = 97

    @property
    def epsilon(self) -> float:
        return self.r * self.r


@dataclass
class StageDiagnostics:
    calls: int = 0
    maximum_iterations: int = 0
    maximum_regularized_residual: float = 0.0
    maximum_physical_residual: float = 0.0
    maximum_checked_stage_abs_u: float = 0.0
    maximum_checked_output_abs_u: float = 0.0

    def update(self, iterations: int, residual: float, epsilon: float) -> None:
        self.calls += 1
        self.maximum_iterations = max(self.maximum_iterations, iterations)
        self.maximum_regularized_residual = max(
            self.maximum_regularized_residual, residual
        )
        self.maximum_physical_residual = max(
            self.maximum_physical_residual, epsilon * residual
        )

    def update_checked_u(self, stages_u: Array, output_u: Array) -> None:
        self.maximum_checked_stage_abs_u = max(
            self.maximum_checked_stage_abs_u,
            float(np.max(np.abs(stages_u))),
        )
        self.maximum_checked_output_abs_u = max(
            self.maximum_checked_output_abs_u,
            float(np.max(np.abs(output_u))),
        )


@dataclass
class GraphDiagnostics:
    iterations: int
    final_update: float
    minimum_lifted_base_spacing: float


@dataclass
class EvaluationDiagnostics:
    stage: StageDiagnostics = field(default_factory=StageDiagnostics)
    maximum_flow_graph_invariance: float = 0.0
    maximum_flow_tangency_residual: float = 0.0
    maximum_map_graph_invariance: float = 0.0
    maximum_local_flow_graph_invariance: float = 0.0
    maximum_local_flow_tangency_residual: float = 0.0
    maximum_local_map_graph_invariance: float = 0.0
    maximum_periodic_spline_value_seam: float = 0.0
    maximum_periodic_spline_derivative_seam: float = 0.0
    minimum_completed_base_spacing: float = math.inf
    minimum_completed_base_derivative: float = math.inf
    minimum_normal_strip_margin: float = math.inf
    minimum_completed_normal_gap: float = math.inf
    minimum_flow_strip_inward_margin: float = math.inf
    minimum_map_strip_inward_margin: float = math.inf
    minimum_completed_base_speed: float = math.inf
    minimum_strip_base_map_derivative: float = math.inf
    maximum_local_field_completion_mismatch: float = 0.0
    maximum_local_map_completion_mismatch: float = 0.0
    maximum_section_landing_residual: float = 0.0
    minimum_section_source_overlap_margin: float = math.inf
    maximum_forward_inverse_roundtrip: float = 0.0


def phi(u: Array | float) -> Array | float:
    return u * u - u * u * u / 3.0


def phi_prime(u: Array | float) -> Array | float:
    return 2.0 * u - u * u


def k2_tableau(c1: float, rho: float) -> tuple[Array, Array, Array]:
    den = 1.0 - 2.0 * c1
    A = np.array(
        [
            [c1 / 2.0 + rho / den, c1 / 2.0 - rho / den],
            [0.5 - c1 / 2.0 + rho / den,
             0.5 - c1 / 2.0 - rho / den],
        ],
        dtype=float,
    )
    b = np.array([0.5, 0.5], dtype=float)
    c = np.array([c1, 1.0 - c1], dtype=float)
    return A, b, c


def adjoint_tableau(A: Array, b: Array, c: Array) -> tuple[Array, Array, Array]:
    """Return the adjoint tableau used by the contained inverse."""

    return np.ones((len(b), 1)) @ b[None, :] - A, b.copy(), 1.0 - c


def periodic_coordinate(s: Array | float) -> Array:
    """Representative of a point of R/(2Z) in [-1,1)."""

    return (np.asarray(s, dtype=float) + 1.0) % PERIOD - 1.0


def smooth_step(z: Array) -> Array:
    """C-infinity transition from zero to one on the unit interval."""

    x = np.asarray(z, dtype=float)
    answer = np.zeros_like(x)
    answer[x >= 1.0] = 1.0
    mask = (x > 0.0) & (x < 1.0)
    if np.any(mask):
        left = np.exp(-1.0 / x[mask])
        right = np.exp(-1.0 / (1.0 - x[mask]))
        answer[mask] = left / (left + right)
    return answer


def interval_plateau(
    xi: Array,
    support_left: float,
    inner_left: float,
    inner_right: float,
    support_right: float,
) -> Array:
    """C-infinity plateau on a non-wrapping subinterval of [-1,1)."""

    if not support_left < inner_left <= inner_right < support_right:
        raise ValueError("invalid support/plateau endpoints")
    x = np.asarray(xi, dtype=float)
    rise = smooth_step((x - support_left) / (inner_left - support_left))
    fall = smooth_step((support_right - x) / (support_right - inner_right))
    return rise * fall


def local_u(side: int, s: Array | float, settings: Settings) -> Array:
    """Affine embedding of a collar arc, oriented coreward in ``s``."""

    del settings
    eta = -side
    return eta * periodic_coordinate(s)


def local_s(side: int, u: Array | float, settings: Settings) -> Array:
    del settings
    eta = -side
    return np.asarray(u, dtype=float) / eta


def local_coefficients(
    side: int, s: Array, V: Array, epsilon: float, L: float, settings: Settings
) -> tuple[Array, Array]:
    """Oriented divided van der Pol field on the embedded collar."""

    xi = periodic_coordinate(s)
    eta = -side
    A = -V
    B = xi - eta * epsilon * L + (2.0 * xi - eta * xi * xi) * V
    return A, B


def completed_coefficients(
    side: int, s: Array, V: Array, epsilon: float, L: float, settings: Settings
) -> tuple[Array, Array]:
    """Fixed smooth periodic common completion of the divided collar field."""

    xi = periodic_coordinate(s)
    chi = interval_plateau(
        xi,
        settings.chi_support_left,
        settings.chi_inner_left,
        settings.chi_inner_right,
        settings.chi_support_right,
    )
    A_local, B_local = local_coefficients(side, s, V, epsilon, L, settings)
    B_out = -settings.exterior_normal_rate * (
        V - settings.exterior_normal_level
    )
    # The common base field A=-V is already periodic and has one sign on the
    # fixed strip -1.2<=V<=-0.2, so it needs no cutoff.
    return A_local, chi * B_local + (1.0 - chi) * B_out


def periodic_spline(values: Array) -> CubicSpline:
    n = len(values)
    grid = np.linspace(0.0, PERIOD, n, endpoint=False)
    return CubicSpline(
        np.r_[grid, PERIOD], np.r_[values, values[0]], bc_type="periodic"
    )


def integrate_divided_batch(
    side: int,
    s: Array,
    V: Array,
    duration: float,
    epsilon: float,
    L: float,
    settings: Settings,
    *,
    completed: bool,
) -> tuple[Array, Array]:
    """Integrate independent divided-coordinate states in one ODE call."""

    s0 = np.atleast_1d(np.asarray(s, dtype=float))
    V0 = np.atleast_1d(np.asarray(V, dtype=float))
    if s0.shape != V0.shape:
        raise ValueError("s and V must have the same shape")
    n = s0.size
    y0 = np.concatenate((s0, V0))
    coefficient: Callable[..., tuple[Array, Array]]
    coefficient = completed_coefficients if completed else local_coefficients

    def rhs(_time: float, state: Array) -> Array:
        ss, vv = state[:n], state[n:]
        aa, bb = coefficient(side, ss, vv, epsilon, L, settings)
        return np.concatenate((epsilon * aa, bb))

    solution = solve_ivp(
        rhs,
        (0.0, duration),
        y0,
        method="DOP853",
        rtol=settings.ode_rtol,
        atol=settings.ode_atol,
    )
    if not solution.success:
        raise RuntimeError(f"divided flow integration failed: {solution.message}")
    terminal = solution.y[:, -1]
    return terminal[:n], terminal[n:]


def stable_phi_difference_over_epsilon(
    u: Array, displacement: Array, displacement_over_epsilon: Array
) -> Array:
    """Return ``(phi(u)-phi(u+displacement))/epsilon`` without cancellation."""

    return -displacement_over_epsilon * (
        phi_prime(u) + (1.0 - u) * displacement - displacement * displacement / 3.0
    )


def original_rk_conjugated_batch(
    side: int,
    s: Array,
    V: Array,
    epsilon: float,
    L: float,
    settings: Settings,
    stage_diagnostics: StageDiagnostics,
    *,
    agreement_abs_u: float | None = None,
) -> tuple[Array, Array]:
    """Apply the actual affine-variable RK map and return divided coordinates.

    The equations below are the exact conjugate of the physical stage
    equations.  The polynomial divided differences merely evaluate that
    conjugacy stably; no RK method is applied to the divided vector field.
    """

    A, b, c = k2_tableau(settings.c1, settings.rho)
    tau = -side * settings.h
    if side == REPELLING:
        A, b, c = adjoint_tableau(A, b, c)
    del c
    ss = np.atleast_1d(np.asarray(s, dtype=float))
    vv = np.atleast_1d(np.asarray(V, dtype=float))
    u = local_u(side, ss, settings)
    u_plus, V_plus = affine_rk_step_uV(
        u,
        vv,
        tau,
        A,
        b,
        epsilon,
        L,
        settings,
        stage_diagnostics,
        agreement_abs_u=agreement_abs_u,
    )
    eta = -side
    s_plus = ss + (u_plus - u) / eta
    return s_plus, V_plus


def completed_flow_map(
    side: int,
    s: Array,
    V: Array,
    duration: float,
    epsilon: float,
    L: float,
    settings: Settings,
) -> tuple[Array, Array]:
    return integrate_divided_batch(
        side, s, V, duration, epsilon, L, settings, completed=True
    )


def completed_numerical_map(
    side: int,
    s: Array,
    V: Array,
    epsilon: float,
    L: float,
    settings: Settings,
    stage_diagnostics: StageDiagnostics,
) -> tuple[Array, Array]:
    """Common completed map: completed flow plus the extended local defect."""

    s_flow, V_flow = completed_flow_map(
        side, s, V, settings.h, epsilon, L, settings
    )
    s_local_flow, V_local_flow = integrate_divided_batch(
        side, s, V, settings.h, epsilon, L, settings, completed=False
    )
    s_rk, V_rk = original_rk_conjugated_batch(
        side, s, V, epsilon, L, settings, stage_diagnostics
    )
    xi = periodic_coordinate(s)
    chi = interval_plateau(
        xi,
        settings.defect_support_left,
        settings.local_left,
        settings.local_right,
        settings.defect_support_right,
    )
    # With the same scalar extension on the graph value and its V derivative,
    # the graph-anchored normal extension in Appendix E reduces exactly to
    # chi*(D_V).  It agrees with the actual conjugated RK map on the inner arc.
    return s_flow + chi * (s_rk - s_local_flow), V_flow + chi * (
        V_rk - V_local_flow
    )


def initial_slow_graph(
    side: int, grid: Array, epsilon: float, L: float, settings: Settings
) -> Array:
    """Pointwise normal equilibria of the completed field."""

    zeros = np.zeros_like(grid)
    ones = np.ones_like(grid)
    _, B0 = completed_coefficients(side, grid, zeros, epsilon, L, settings)
    _, B1 = completed_coefficients(side, grid, ones, epsilon, L, settings)
    slope = B1 - B0
    if np.any(slope >= -1.0e-8):
        raise RuntimeError("completion lost its strict normal gap")
    return -B0 / slope


def graph_transform(
    grid: Array,
    values: Array,
    map_function: Callable[[Array, Array], tuple[Array, Array]],
) -> tuple[Array, float]:
    """Return the image graph on the original uniform periodic grid."""

    target, normal = map_function(grid, values)
    differences = np.diff(target)
    final_gap = target[0] + PERIOD - target[-1]
    minimum_spacing = float(min(np.min(differences), final_gap))
    if minimum_spacing <= 0.0:
        raise RuntimeError(
            "completed base map is not an orientation-preserving circle map"
        )
    augmented_target = np.r_[target, target[0] + PERIOD]
    augmented_normal = np.r_[normal, normal[0]]
    image_spline = CubicSpline(
        augmented_target, augmented_normal, bc_type="periodic"
    )
    evaluation_points = (grid - target[0]) % PERIOD + target[0]
    return np.asarray(image_spline(evaluation_points)), minimum_spacing


def solve_invariant_graph(
    side: int,
    epsilon: float,
    L: float,
    settings: Settings,
    *,
    kind: str,
    initial: Array | None,
    stage_diagnostics: StageDiagnostics,
) -> tuple[Array, GraphDiagnostics]:
    grid = np.linspace(0.0, PERIOD, settings.nodes, endpoint=False)
    values = (
        initial_slow_graph(side, grid, epsilon, L, settings)
        if initial is None
        else np.asarray(initial, dtype=float).copy()
    )
    if len(values) != settings.nodes:
        raise ValueError("initial graph has the wrong number of nodes")

    if kind == "flow":
        mapper = lambda s, V: completed_flow_map(  # noqa: E731
            side, s, V, settings.flow_graph_time, epsilon, L, settings
        )
    elif kind == "map":
        mapper = lambda s, V: completed_numerical_map(  # noqa: E731
            side, s, V, epsilon, L, settings, stage_diagnostics
        )
    else:
        raise ValueError("kind must be 'flow' or 'map'")

    minimum_spacing = math.inf
    update = math.inf
    for iteration in range(1, settings.graph_max_iterations + 1):
        image, spacing = graph_transform(grid, values, mapper)
        if (
            np.min(image) <= settings.normal_strip_lower
            or np.max(image) >= settings.normal_strip_upper
        ):
            raise RuntimeError(f"{kind} graph left the fixed normal strip")
        update = float(np.max(np.abs(image - values)))
        values = image
        minimum_spacing = min(minimum_spacing, spacing)
        if update <= settings.graph_tolerance:
            return values, GraphDiagnostics(iteration, update, minimum_spacing)
    raise RuntimeError(
        f"{kind} graph transform failed after {settings.graph_max_iterations} "
        f"iterations (last update {update:.3e})"
    )


def graph_value_at_u(
    side: int, u: float, values: Array, settings: Settings
) -> float:
    s = float(local_s(side, u, settings) % PERIOD)
    return float(periodic_spline(values)(s))


class ThresholdProblem:
    """Caches continuation-selected graphs and evaluates threshold splittings."""

    def __init__(self, settings: Settings):
        self.settings = settings
        self.epsilon = settings.epsilon
        self.diagnostics = EvaluationDiagnostics()
        self._flow_cache: dict[tuple[int, float], tuple[Array, GraphDiagnostics]] = {}
        self._map_cache: dict[tuple[int, float], tuple[Array, GraphDiagnostics]] = {}

    @staticmethod
    def _cache_key(side: int, L: float) -> tuple[int, float]:
        return side, float(np.round(L, 14))

    def _nearest_initial(
        self, cache: dict[tuple[int, float], tuple[Array, GraphDiagnostics]],
        side: int, L: float
    ) -> Array | None:
        choices = [(abs(key_L - L), value[0])
                   for (key_side, key_L), value in cache.items()
                   if key_side == side]
        return min(choices, key=lambda item: item[0])[1] if choices else None

    def flow_graph(self, side: int, L: float) -> tuple[Array, GraphDiagnostics]:
        key = self._cache_key(side, L)
        if key not in self._flow_cache:
            initial = self._nearest_initial(self._flow_cache, side, L)
            self._flow_cache[key] = solve_invariant_graph(
                side, self.epsilon, L, self.settings, kind="flow",
                initial=initial, stage_diagnostics=self.diagnostics.stage
            )
        return self._flow_cache[key]

    def map_graph(self, side: int, L: float) -> tuple[Array, GraphDiagnostics]:
        key = self._cache_key(side, L)
        if key not in self._map_cache:
            flow_values, _ = self.flow_graph(side, L)
            nearest = self._nearest_initial(self._map_cache, side, L)
            initial = flow_values if nearest is None else nearest
            self._map_cache[key] = solve_invariant_graph(
                side, self.epsilon, L, self.settings, kind="map",
                initial=initial, stage_diagnostics=self.diagnostics.stage
            )
        return self._map_cache[key]

    def flow_section_value(
        self, side: int, L: float, values: Array
    ) -> tuple[float, float]:
        u0 = side * self.settings.section_seed_abs_u
        V0 = graph_value_at_u(side, u0, values, self.settings)

        def rhs(_time: float, state: Array) -> Array:
            u, V = state
            return np.array(
                [side * self.epsilon * V,
                 -side * (u - self.epsilon * L + phi_prime(u) * V)]
            )

        def section(_time: float, state: Array) -> float:
            return float(state[0])

        section.terminal = True  # type: ignore[attr-defined]
        section.direction = float(-side)  # type: ignore[attr-defined]
        horizon = 8.0 * abs(u0) / self.epsilon
        solution = solve_ivp(
            rhs,
            (0.0, horizon),
            np.array([u0, V0]),
            method="DOP853",
            events=section,
            rtol=self.settings.ode_rtol,
            atol=self.settings.ode_atol,
            max_step=0.5,
        )
        if not solution.success or len(solution.t_events[0]) != 1:
            raise RuntimeError(f"flow side {side:+d} did not reach u=0")
        terminal = solution.y_events[0][0]
        return float(terminal[1]), float(solution.t_events[0][0])

    def _map_orbit(
        self, side: int, u0: float, L: float, values: Array, steps: int
    ) -> tuple[float, float]:
        V0 = graph_value_at_u(side, u0, values, self.settings)
        s = np.array([float(local_s(side, u0, self.settings))])
        V = np.array([V0])
        for _ in range(steps):
            s, V = original_rk_conjugated_batch(
                side, s, V, self.epsilon, L, self.settings,
                self.diagnostics.stage,
                agreement_abs_u=self.settings.bridge_abs_u_limit,
            )
        u = float(local_u(side, s, self.settings)[0])
        return u, float(V[0])

    def map_section_value(
        self, side: int, L: float, values: Array
    ) -> tuple[float, int, float, float]:
        flow_values, _ = self.flow_graph(side, L)
        _, travel_time = self.flow_section_value(side, L, flow_values)
        centre_steps = max(1, int(round(travel_time / self.settings.h)))

        # Select the source on the collar--bridge overlap.  Varying this
        # source so that an integer number of actual signed steps lands at
        # u=0 is numerical regraphing, not a freely prescribed finite seed.
        u_a = side * self.settings.overlap_abs_u_min
        u_b = side * self.settings.overlap_abs_u_max
        lo, hi = sorted((u_a, u_b))

        chosen: tuple[int, float, float] | None = None
        for steps in range(max(1, centre_steps - 3), centre_steps + 4):
            f_lo = self._map_orbit(side, lo, L, values, steps)[0]
            f_hi = self._map_orbit(side, hi, L, values, steps)[0]
            if f_lo == 0.0:
                chosen = steps, lo, lo
                break
            if f_hi == 0.0:
                chosen = steps, hi, hi
                break
            if f_lo * f_hi < 0.0:
                chosen = steps, lo, hi
                break
        if chosen is None:
            raise RuntimeError("could not bracket an exact-section map landing")

        steps, lower, upper = chosen
        if lower == upper:
            u_start = lower
        else:
            u_start = float(
                brentq(
                    lambda u: self._map_orbit(side, u, L, values, steps)[0],
                    lower,
                    upper,
                    xtol=2.0e-13,
                    rtol=4.0 * np.finfo(float).eps,
                    maxiter=60,
                )
            )
        terminal_u, terminal_V = self._map_orbit(
            side, u_start, L, values, steps
        )
        source_margin = min(
            abs(u_start) - self.settings.overlap_abs_u_min,
            self.settings.overlap_abs_u_max - abs(u_start),
        )
        if source_margin < -5.0e-13:
            raise RuntimeError("map source left the collar--bridge overlap")
        self.diagnostics.maximum_section_landing_residual = max(
            self.diagnostics.maximum_section_landing_residual, abs(terminal_u)
        )
        self.diagnostics.minimum_section_source_overlap_margin = min(
            self.diagnostics.minimum_section_source_overlap_margin,
            max(0.0, source_margin),
        )
        return terminal_V, steps, u_start, abs(terminal_u)

    def flow_splitting(self, L: float) -> float:
        att, _ = self.flow_graph(ATTRACTING, L)
        rep, _ = self.flow_graph(REPELLING, L)
        V_att, _ = self.flow_section_value(ATTRACTING, L, att)
        V_rep, _ = self.flow_section_value(REPELLING, L, rep)
        return V_rep - V_att

    def map_splitting(self, L: float) -> float:
        att, _ = self.map_graph(ATTRACTING, L)
        rep, _ = self.map_graph(REPELLING, L)
        V_att, *_ = self.map_section_value(ATTRACTING, L, att)
        V_rep, *_ = self.map_section_value(REPELLING, L, rep)
        return V_rep - V_att

    def joint_threshold_residual(self, L_flow: float, Q: float) -> Array:
        """Scaled residual for the paired variables ``(L_flow,Q)``."""

        L_map = L_flow + self.settings.h**2 * self.epsilon * Q
        return np.array(
            [
                self.flow_splitting(L_flow) / self.settings.r,
                self.map_splitting(L_map)
                / (self.settings.r * self.settings.h**2 * self.epsilon),
            ]
        )

    def solve_joint_threshold(self) -> tuple[float, float, Array]:
        """Solve the flow equation and then the directly scaled Q equation."""

        lo, hi = self.settings.flow_L_bracket
        f_lo, f_hi = self.flow_splitting(lo), self.flow_splitting(hi)
        if f_lo * f_hi >= 0.0:
            raise RuntimeError("flow L bracket does not change sign")
        L_flow = float(
            brentq(
                self.flow_splitting,
                lo,
                hi,
                xtol=self.settings.root_xtol,
                rtol=4.0 * np.finfo(float).eps,
                maxiter=80,
            )
        )

        q_lo, q_hi = self.settings.Q_bracket

        def q_residual(Q: float) -> float:
            L_map = L_flow + self.settings.h**2 * self.epsilon * Q
            return self.map_splitting(L_map)

        g_lo, g_hi = q_residual(q_lo), q_residual(q_hi)
        if g_lo * g_hi >= 0.0:
            raise RuntimeError("Q bracket does not change sign")
        Q = float(
            brentq(
                q_residual,
                q_lo,
                q_hi,
                xtol=self.settings.root_xtol,
                rtol=4.0 * np.finfo(float).eps,
                maxiter=80,
            )
        )
        return L_flow, Q, self.joint_threshold_residual(L_flow, Q)

    def _off_grid_points(self) -> Array:
        return (
            np.arange(self.settings.diagnostic_points, dtype=float) + 0.371
        ) * PERIOD / self.settings.diagnostic_points

    def audit_graphs(self, L_flow: float, Q: float) -> dict[str, float]:
        """Evaluate off-grid invariance, tangency, seams, and inverse checks."""

        L_map = L_flow + self.settings.h**2 * self.epsilon * Q
        points = self._off_grid_points()
        report: dict[str, float] = {}
        for side, name in ((ATTRACTING, "att"), (REPELLING, "rep")):
            flow_values, flow_info = self.flow_graph(side, L_flow)
            map_values, map_info = self.map_graph(side, L_map)
            flow_spline = periodic_spline(flow_values)
            map_spline = periodic_spline(map_values)

            flow_at_points = np.asarray(flow_spline(points))
            sf, Vf = completed_flow_map(
                side, points, flow_at_points, self.settings.flow_graph_time,
                self.epsilon, L_flow, self.settings
            )
            flow_invariance = float(
                np.max(np.abs(Vf - flow_spline(sf % PERIOD)))
            )
            A, B = completed_coefficients(
                side, points, flow_at_points, self.epsilon, L_flow,
                self.settings
            )
            tangency = float(
                np.max(np.abs(self.epsilon * A * flow_spline(points, 1) - B))
            )

            map_at_points = np.asarray(map_spline(points))
            sm, Vm = completed_numerical_map(
                side, points, map_at_points, self.epsilon, L_map,
                self.settings, self.diagnostics.stage
            )
            map_invariance = float(
                np.max(np.abs(Vm - map_spline(sm % PERIOD)))
            )

            # The threshold only uses the exact local arc I.  Record its
            # residual separately from the harsher global cutoff-transition
            # diagnostic above.
            local_points = np.linspace(
                self.settings.local_left + 0.01,
                self.settings.local_right - 0.01,
                self.settings.diagnostic_points,
            )
            local_flow_values = np.asarray(flow_spline(local_points % PERIOD))
            lsf, lVf = completed_flow_map(
                side,
                local_points,
                local_flow_values,
                self.settings.flow_graph_time,
                self.epsilon,
                L_flow,
                self.settings,
            )
            local_flow_invariance = float(
                np.max(np.abs(lVf - flow_spline(lsf % PERIOD)))
            )
            lA, lB = local_coefficients(
                side,
                local_points,
                local_flow_values,
                self.epsilon,
                L_flow,
                self.settings,
            )
            local_tangency = float(
                np.max(
                    np.abs(
                        self.epsilon
                        * lA
                        * flow_spline(local_points % PERIOD, 1)
                        - lB
                    )
                )
            )
            local_map_values = np.asarray(map_spline(local_points % PERIOD))
            lsm, lVm = completed_numerical_map(
                side,
                local_points,
                local_map_values,
                self.epsilon,
                L_map,
                self.settings,
                self.diagnostics.stage,
            )
            local_map_invariance = float(
                np.max(np.abs(lVm - map_spline(lsm % PERIOD)))
            )
            # These are consistency checks for the periodic spline
            # representation, not independent invariance residuals.
            value_seam = abs(float(map_spline(0.0) - map_spline(PERIOD)))
            derivative_seam = abs(
                float(map_spline(0.0, 1) - map_spline(PERIOD, 1))
            )

            report[f"{name}_flow_graph_iterations"] = float(flow_info.iterations)
            report[f"{name}_map_graph_iterations"] = float(map_info.iterations)
            report[f"{name}_flow_graph_final_update"] = flow_info.final_update
            report[f"{name}_map_graph_final_update"] = map_info.final_update
            report[f"{name}_flow_minimum_base_spacing"] = (
                flow_info.minimum_lifted_base_spacing
            )
            report[f"{name}_map_minimum_base_spacing"] = (
                map_info.minimum_lifted_base_spacing
            )
            mesh_width = PERIOD / self.settings.nodes
            report[f"{name}_flow_minimum_base_derivative"] = (
                flow_info.minimum_lifted_base_spacing / mesh_width
            )
            report[f"{name}_map_minimum_base_derivative"] = (
                map_info.minimum_lifted_base_spacing / mesh_width
            )
            report[f"{name}_flow_invariance_residual"] = flow_invariance
            report[f"{name}_flow_tangency_residual"] = tangency
            report[f"{name}_map_invariance_residual"] = map_invariance
            report[f"{name}_local_flow_invariance_residual"] = (
                local_flow_invariance
            )
            report[f"{name}_local_flow_tangency_residual"] = local_tangency
            report[f"{name}_local_map_invariance_residual"] = (
                local_map_invariance
            )
            report[f"{name}_flow_graph_minimum_V"] = float(np.min(flow_values))
            report[f"{name}_flow_graph_maximum_V"] = float(np.max(flow_values))
            report[f"{name}_map_graph_minimum_V"] = float(np.min(map_values))
            report[f"{name}_map_graph_maximum_V"] = float(np.max(map_values))
            flow_strip_margin = float(
                min(
                    np.min(flow_values) - self.settings.normal_strip_lower,
                    self.settings.normal_strip_upper - np.max(flow_values),
                )
            )
            map_strip_margin = float(
                min(
                    np.min(map_values) - self.settings.normal_strip_lower,
                    self.settings.normal_strip_upper - np.max(map_values),
                )
            )
            report[f"{name}_flow_normal_strip_margin"] = flow_strip_margin
            report[f"{name}_map_normal_strip_margin"] = map_strip_margin
            report[f"{name}_periodic_spline_value_seam"] = value_seam
            report[f"{name}_periodic_spline_derivative_seam"] = derivative_seam

            self.diagnostics.maximum_flow_graph_invariance = max(
                self.diagnostics.maximum_flow_graph_invariance, flow_invariance
            )
            self.diagnostics.maximum_flow_tangency_residual = max(
                self.diagnostics.maximum_flow_tangency_residual, tangency
            )
            self.diagnostics.maximum_map_graph_invariance = max(
                self.diagnostics.maximum_map_graph_invariance, map_invariance
            )
            self.diagnostics.maximum_local_flow_graph_invariance = max(
                self.diagnostics.maximum_local_flow_graph_invariance,
                local_flow_invariance,
            )
            self.diagnostics.maximum_local_flow_tangency_residual = max(
                self.diagnostics.maximum_local_flow_tangency_residual,
                local_tangency,
            )
            self.diagnostics.maximum_local_map_graph_invariance = max(
                self.diagnostics.maximum_local_map_graph_invariance,
                local_map_invariance,
            )
            self.diagnostics.maximum_periodic_spline_value_seam = max(
                self.diagnostics.maximum_periodic_spline_value_seam,
                value_seam,
            )
            self.diagnostics.maximum_periodic_spline_derivative_seam = max(
                self.diagnostics.maximum_periodic_spline_derivative_seam,
                derivative_seam
            )
            self.diagnostics.minimum_completed_base_spacing = min(
                self.diagnostics.minimum_completed_base_spacing,
                flow_info.minimum_lifted_base_spacing,
                map_info.minimum_lifted_base_spacing,
            )
            self.diagnostics.minimum_completed_base_derivative = min(
                self.diagnostics.minimum_completed_base_derivative,
                flow_info.minimum_lifted_base_spacing / mesh_width,
                map_info.minimum_lifted_base_spacing / mesh_width,
            )
            self.diagnostics.minimum_normal_strip_margin = min(
                self.diagnostics.minimum_normal_strip_margin,
                flow_strip_margin,
                map_strip_margin,
            )

        # Verify the fixed strip and local-agreement clauses on an
        # independent grid.  Analytically, d_V B <= -31/256 and the strip
        # boundaries point inward throughout the production rectangle.  The
        # sampled margins below also catch implementation errors in the
        # completed numerical map and cutoff convention.
        domain_points = np.linspace(
            0.0,
            PERIOD,
            4 * self.settings.diagnostic_points,
            endpoint=False,
        )
        domain_mesh = PERIOD / len(domain_points)
        strip_lower = np.full_like(
            domain_points, self.settings.normal_strip_lower
        )
        strip_upper = np.full_like(
            domain_points, self.settings.normal_strip_upper
        )
        for side, name in ((ATTRACTING, "att"), (REPELLING, "rep")):
            _, lower_B = completed_coefficients(
                side, domain_points, strip_lower, self.epsilon, L_flow,
                self.settings,
            )
            _, upper_B = completed_coefficients(
                side, domain_points, strip_upper, self.epsilon, L_flow,
                self.settings,
            )
            _, zero_B = completed_coefficients(
                side, domain_points, np.zeros_like(domain_points),
                self.epsilon, L_flow, self.settings,
            )
            _, one_B = completed_coefficients(
                side, domain_points, np.ones_like(domain_points),
                self.epsilon, L_flow, self.settings,
            )
            normal_gap = float(np.min(-(one_B - zero_B)))
            flow_strip_margin = float(
                min(np.min(lower_B), np.min(-upper_B))
            )

            lower_s, lower_V = completed_numerical_map(
                side, domain_points, strip_lower, self.epsilon, L_map,
                self.settings, self.diagnostics.stage,
            )
            upper_s, upper_V = completed_numerical_map(
                side, domain_points, strip_upper, self.epsilon, L_map,
                self.settings, self.diagnostics.stage,
            )
            map_strip_margin = float(
                min(
                    np.min(lower_V - self.settings.normal_strip_lower),
                    np.min(self.settings.normal_strip_upper - upper_V),
                )
            )
            base_derivatives = []
            strip_levels = np.linspace(
                self.settings.normal_strip_lower,
                self.settings.normal_strip_upper,
                7,
            )
            for strip_level in strip_levels:
                level_s, _ = completed_numerical_map(
                    side,
                    domain_points,
                    np.full_like(domain_points, strip_level),
                    self.epsilon,
                    L_map,
                    self.settings,
                    self.diagnostics.stage,
                )
                spacings = np.r_[
                    np.diff(level_s), level_s[0] + PERIOD - level_s[-1]
                ]
                base_derivatives.append(float(np.min(spacings) / domain_mesh))
            strip_base_derivative = min(base_derivatives)

            local_points = np.linspace(
                self.settings.local_left,
                self.settings.local_right,
                self.settings.diagnostic_points,
            )
            local_V = np.linspace(
                self.settings.normal_strip_lower + 0.05,
                self.settings.normal_strip_upper - 0.05,
                self.settings.diagnostic_points,
            )
            A_local, B_local = local_coefficients(
                side, local_points, local_V, self.epsilon, L_flow,
                self.settings,
            )
            A_completed, B_completed = completed_coefficients(
                side, local_points, local_V, self.epsilon, L_flow,
                self.settings,
            )
            field_mismatch = float(
                max(
                    np.max(np.abs(A_completed - A_local)),
                    np.max(np.abs(B_completed - B_local)),
                )
            )
            local_s_rk, local_V_rk = original_rk_conjugated_batch(
                side, local_points, local_V, self.epsilon, L_map,
                self.settings, self.diagnostics.stage,
            )
            local_s_completed, local_V_completed = completed_numerical_map(
                side, local_points, local_V, self.epsilon, L_map,
                self.settings, self.diagnostics.stage,
            )
            map_mismatch = float(
                max(
                    np.max(np.abs(local_s_completed - local_s_rk)),
                    np.max(np.abs(local_V_completed - local_V_rk)),
                )
            )

            report[f"{name}_completed_normal_gap"] = normal_gap
            report[f"{name}_flow_strip_inward_margin"] = flow_strip_margin
            report[f"{name}_map_strip_inward_margin"] = map_strip_margin
            report[f"{name}_strip_base_map_derivative"] = strip_base_derivative
            report[f"{name}_local_field_completion_mismatch"] = field_mismatch
            report[f"{name}_local_map_completion_mismatch"] = map_mismatch

            self.diagnostics.minimum_completed_normal_gap = min(
                self.diagnostics.minimum_completed_normal_gap, normal_gap
            )
            self.diagnostics.minimum_flow_strip_inward_margin = min(
                self.diagnostics.minimum_flow_strip_inward_margin,
                flow_strip_margin,
            )
            self.diagnostics.minimum_map_strip_inward_margin = min(
                self.diagnostics.minimum_map_strip_inward_margin,
                map_strip_margin,
            )
            self.diagnostics.minimum_completed_base_speed = min(
                self.diagnostics.minimum_completed_base_speed,
                self.epsilon * (-self.settings.normal_strip_upper),
            )
            self.diagnostics.minimum_strip_base_map_derivative = min(
                self.diagnostics.minimum_strip_base_map_derivative,
                strip_base_derivative,
            )
            self.diagnostics.maximum_local_field_completion_mismatch = max(
                self.diagnostics.maximum_local_field_completion_mismatch,
                field_mismatch,
            )
            self.diagnostics.maximum_local_map_completion_mismatch = max(
                self.diagnostics.maximum_local_map_completion_mismatch,
                map_mismatch,
            )

        # Directly audit the contained inverse on states safely inside U0.
        sample_s = np.linspace(-0.46, -0.17, 13)
        sample_V = np.full_like(sample_s, -0.57)
        roundtrip = contained_inverse_roundtrip(
            sample_s, sample_V, self.epsilon, L_map, self.settings,
            self.diagnostics.stage
        )
        self.diagnostics.maximum_forward_inverse_roundtrip = roundtrip
        report["forward_contained_inverse_roundtrip"] = roundtrip
        return report


def affine_rk_step_uV(
    u: Array,
    V: Array,
    tau: float,
    A: Array,
    b: Array,
    epsilon: float,
    L: float,
    settings: Settings,
    stage_diagnostics: StageDiagnostics,
    *,
    agreement_abs_u: float | None = None,
) -> tuple[Array, Array]:
    """Exact regularized conjugate of one arbitrary affine-variable RK step."""

    uu = np.atleast_1d(np.asarray(u, dtype=float))
    vv = np.atleast_1d(np.asarray(V, dtype=float))
    stages_V = np.repeat(vv[:, None], len(b), axis=1)
    A2 = A @ A
    identity = np.eye(len(b))
    residual_norm = math.inf
    for iteration in range(1, settings.stage_max_iterations + 1):
        weighted = stages_V @ A.T
        d_over_eps = -tau * weighted
        d = epsilon * d_over_eps
        stages_u = uu[:, None] + d
        dphi = stable_phi_difference_over_epsilon(uu[:, None], d, d_over_eps)
        residual = stages_V - vv[:, None] - tau * (
            (stages_u - epsilon * L) @ A.T
        ) - dphi
        residual_norm = float(np.max(np.abs(residual)))
        if residual_norm <= settings.stage_tolerance:
            break
        jacobian = np.empty((len(uu), len(b), len(b)))
        base = identity + tau * tau * epsilon * A2
        for k in range(len(uu)):
            jacobian[k] = base - tau * np.diag(phi_prime(stages_u[k])) @ A
        stages_V += np.linalg.solve(jacobian, -residual[..., None])[..., 0]
    else:
        raise RuntimeError("arbitrary affine RK stage solve failed")
    stage_diagnostics.update(iteration, residual_norm, epsilon)
    d_over_eps = -tau * (stages_V @ b)
    d = epsilon * d_over_eps
    u_plus = uu + d
    if agreement_abs_u is not None:
        stage_diagnostics.update_checked_u(stages_u, u_plus)
        if (
            np.max(np.abs(stages_u)) > agreement_abs_u
            or np.max(np.abs(u_plus)) > agreement_abs_u
        ):
            raise RuntimeError("an RK bridge stage left the local agreement set")
    V_plus = vv + tau * ((stages_u - epsilon * L) @ b) + (
        stable_phi_difference_over_epsilon(uu, d, d_over_eps)
    )
    return u_plus, V_plus


def contained_inverse_roundtrip(
    s: Array,
    V: Array,
    epsilon: float,
    L: float,
    settings: Settings,
    stage_diagnostics: StageDiagnostics,
) -> float:
    A, b, c = k2_tableau(settings.c1, settings.rho)
    A_adj, b_adj, _ = adjoint_tableau(A, b, c)
    u0 = local_u(ATTRACTING, s, settings)
    u1, V1 = affine_rk_step_uV(
        u0, V, settings.h, A, b, epsilon, L, settings, stage_diagnostics
    )
    u2, V2 = affine_rk_step_uV(
        u1, V1, -settings.h, A_adj, b_adj, epsilon, L, settings,
        stage_diagnostics
    )
    return float(max(np.max(np.abs(u2 - u0)), np.max(np.abs(V2 - V))))


def predicted_Q(rho: float) -> float:
    """Leading van der Pol Q value; used only as a comparison diagnostic."""

    beta = 1.0 / 12.0 - rho
    return beta / 8.0


def run_case(settings: Settings) -> dict[str, object]:
    problem = ThresholdProblem(settings)
    L_flow, Q, joint_residual = problem.solve_joint_threshold()
    graph_audit = problem.audit_graphs(L_flow, Q)
    L_map = L_flow + settings.h**2 * settings.epsilon * Q

    slope_step = settings.slope_step_L
    flow_slope = (
        problem.flow_splitting(L_flow + slope_step)
        - problem.flow_splitting(L_flow - slope_step)
    ) / (2.0 * slope_step * settings.r)
    map_slope = (
        problem.map_splitting(L_map + slope_step)
        - problem.map_splitting(L_map - slope_step)
    ) / (2.0 * slope_step * settings.r)

    local_points = np.linspace(
        settings.local_left + 0.01,
        settings.local_right - 0.01,
        settings.diagnostic_points,
    )
    matched_quotient = 0.0
    for side in (ATTRACTING, REPELLING):
        flow_graph, _ = problem.flow_graph(side, L_flow)
        map_graph, _ = problem.map_graph(side, L_flow)
        flow_values = periodic_spline(flow_graph)(local_points % PERIOD)
        map_values = periodic_spline(map_graph)(local_points % PERIOD)
        matched_quotient = max(
            matched_quotient,
            float(
                np.max(np.abs(map_values - flow_values))
                / (settings.h**2 * settings.epsilon)
            ),
        )

    # Re-evaluate terminal data at the roots for transparent landing records.
    flow_terminal: dict[str, float] = {}
    map_terminal: dict[str, float | int] = {}
    for side, name in ((ATTRACTING, "att"), (REPELLING, "rep")):
        fg, _ = problem.flow_graph(side, L_flow)
        mg, _ = problem.map_graph(side, L_map)
        flow_V, flow_time = problem.flow_section_value(side, L_flow, fg)
        map_V, steps, u_start, landing = problem.map_section_value(
            side, L_map, mg
        )
        flow_terminal[f"{name}_V"] = flow_V
        flow_terminal[f"{name}_travel_time"] = flow_time
        map_terminal[f"{name}_V"] = map_V
        map_terminal[f"{name}_steps"] = steps
        map_terminal[f"{name}_initial_u"] = u_start
        map_terminal[f"{name}_landing_residual"] = landing

    result: dict[str, object] = {
        "status": "COMPLETION_SELECTED_INVARIANT_GRAPH_RUN",
        "semantics": (
            "local invariant-graph thresholds selected by one fixed smooth "
            "periodic common collar completion; not a global van der Pol "
            "threshold and not interval certified"
        ),
        "settings": asdict(settings),
        "threshold": {
            "L_flow": L_flow,
            "L_map": L_map,
            "Q": Q,
            "normalized_a_shift": -Q,
            "predicted_Q": predicted_Q(settings.rho),
            "Q_minus_predicted": Q - predicted_Q(settings.rho),
            "joint_scaled_residual": joint_residual.tolist(),
            "scaled_flow_splitting_slope_L": flow_slope,
            "scaled_map_splitting_slope_L": map_slope,
            "matched_graph_quotient_max": matched_quotient,
        },
        "flow_section": flow_terminal,
        "map_section": map_terminal,
        "graph_audit": graph_audit,
        "aggregate_diagnostics": asdict(problem.diagnostics),
    }
    return result


def run_grid_check(settings: Settings) -> dict[str, object]:
    """Run N and 2N independently and report threshold discretisation drift."""

    coarse = run_case(settings)
    fine_settings = replace(settings, nodes=2 * settings.nodes)
    fine = run_case(fine_settings)
    coarse_threshold = coarse["threshold"]
    fine_threshold = fine["threshold"]
    assert isinstance(coarse_threshold, dict)
    assert isinstance(fine_threshold, dict)
    q_coarse = float(coarse_threshold["Q"])
    q_fine = float(fine_threshold["Q"])
    return {
        "status": "INDEPENDENT_N_TO_2N_GRID_CHECK",
        "coarse": coarse,
        "fine": fine,
        "comparison": {
            "absolute_Q_difference": abs(q_fine - q_coarse),
            "absolute_normalized_a_shift_difference": abs(q_fine - q_coarse),
        },
    }


def parse_arguments(arguments: Iterable[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--r", type=float, default=Settings.r)
    parser.add_argument("--h", type=float, default=Settings.h)
    parser.add_argument("--rho", type=float, default=Settings.rho)
    parser.add_argument("--nodes", type=int, default=Settings.nodes)
    parser.add_argument(
        "--graph-tolerance", type=float, default=Settings.graph_tolerance
    )
    parser.add_argument(
        "--grid-check",
        action="store_true",
        help="run both N and 2N and report the independent Q difference",
    )
    return parser.parse_args(arguments)


def main(arguments: Iterable[str] | None = None) -> None:
    args = parse_arguments(arguments)
    settings = Settings(
        r=args.r,
        h=args.h,
        rho=args.rho,
        nodes=args.nodes,
        graph_tolerance=args.graph_tolerance,
    )
    result = run_grid_check(settings) if args.grid_check else run_case(settings)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
