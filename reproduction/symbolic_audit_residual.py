#!/usr/bin/env python3
"""Deterministic checks for the generic Runge--Kutta residual identities.

The manuscript contains the proof.  This script is a reproducible audit of
the polynomial contractions in Appendix S3 and the explicit step and
secant identities in Appendices S2 and S4.  It requires SymPy and exits nonzero if an asserted identity
fails.
"""

from __future__ import annotations

import sympy as sp


def flow_forcing_check() -> None:
    """Compute the forcing in the transverse flow equation from the physical jets."""
    x, L = sp.symbols("x L")
    A, B, C, D, E, Fs, Se = sp.symbols("A B C D E Fs Se")
    phi = x**2 + (A + B) * x**3
    critical_slow = x + (E + Fs) * x**2
    speed = sp.cancel(critical_slow / sp.diff(phi, x))
    reference = (speed - (C + L*D)*x) / (-1 + B*x)
    speed0 = speed.subs(x, 0)
    assert speed0 == sp.Rational(1, 2) and reference.subs(x, 0) == -speed0
    forcing = (Se - L + Fs*reference.subs(x, 0)) / speed0 - reference.diff(x).subs(x, 0)
    L0 = (-3*A - B - 4*C + 2*E - 2*Fs + 8*Se) / (4*(D+2))
    assert sp.factor(forcing - (D+2)*(L0-L)) == 0


def q10_contraction_check() -> None:
    X, Y, r = sp.symbols("X Y r")
    alpha, beta = sp.symbols("alpha beta")
    A, B, Ceps, D, L0, E, Fs, Seps, F3, G2 = sp.symbols(
        "A B Ceps D L0 E Fs Seps F3 G2"
    )

    mu0 = Ceps - B / 2 + D * L0
    vartheta0 = mu0 / 2 + (3 * F3 - 2 * G2) / 8
    Y1 = F3 * X**3 + 2 * vartheta0 * X

    V0 = sp.Matrix([X**2 - Y, X])
    V1 = sp.Matrix(
        [
            A * X**3 + B * X * Y + Ceps * X + D * X * L0,
            -L0 + E * X**2 + Fs * Y + Seps,
        ]
    )
    V = V0 + r * V1
    variables = (X, Y)
    DV = V.jacobian(variables)
    bushy = sp.Matrix(
        [
            sum(
                sp.diff(V[k], variables[i], variables[j]) * V[i] * V[j]
                for i in range(2)
                for j in range(2)
            )
            for k in range(2)
        ]
    )
    chain = DV * (DV * V)
    M3 = alpha * bushy + beta * chain
    q = (alpha - beta) / 2

    graph = X**2 - sp.Rational(1, 2) + r * Y1
    conormal = sp.Matrix([-(2 * X + r * sp.diff(Y1, X)), 1])
    contracted = conormal.dot(M3 + q * V.diff(Y)).subs(Y, graph)
    coefficient = sp.expand(sp.diff(contracted, r).subs(r, 0))

    # F3=A+B, G2=E+Fs, and the definition of L0 in Section 2.
    coefficient = coefficient.subs({A: F3 - B, E: G2 - Fs})
    Seps_from_L0 = (
        4 * (D + 2) * L0
        + 3 * (F3 - B)
        + B
        + 4 * Ceps
        - 2 * (G2 - Fs)
        + 2 * Fs
    ) / 8
    coefficient = sp.factor(sp.expand(coefficient.subs(Seps, Seps_from_L0)))

    expected = (
        -sp.Rational(3, 8) * beta * F3
        + (sp.Rational(1, 2) * alpha + sp.Rational(1, 4) * beta) * G2
        + 2 * (beta - alpha) * G2 * X**2
    )
    assert sp.expand(coefficient - expected) == 0

    projection = sp.expand(expected.subs(X**2, sp.Rational(1, 4)))
    assert sp.expand(
        projection + sp.Rational(3, 8) * beta * (F3 - 2 * G2)
    ) == 0


def invariants(A: sp.Matrix, b: sp.Matrix) -> tuple:
    one = sp.ones(A.rows, 1)
    c = A * one
    alpha = (b.dot(c.applyfunc(lambda z: z**2))) / 2 - sp.Rational(1, 6)
    beta = b.dot(A * c) - sp.Rational(1, 6)
    delta = sp.expand(alpha - beta)
    d = c.applyfunc(lambda z: z**2) - 2 * A * c - 2 * delta * one
    gamma = -b.dot(A * d)
    return c, sp.simplify(alpha), sp.simplify(beta), d.applyfunc(sp.simplify), sp.simplify(gamma)


def adjoint_and_hermite_checks() -> None:
    # A non-symmetric explicit order-two tableau with mixed signs exercises
    # the identities without relying on a special self-adjoint family.
    A = sp.Matrix([[0, 0, 0], [2, 0, 0], [-1, 3, 0]])
    b = sp.Matrix([sp.Rational(3, 4), sp.Rational(5, 4), -1])
    one = sp.ones(3, 1)
    assert b.dot(one) == 1
    c, alpha, beta, d, gamma = invariants(A, b)
    assert b.dot(c) == sp.Rational(1, 2)
    assert b.dot(d) == 0

    A_adjoint = one * b.T - A
    c_adjoint, alpha_adjoint, beta_adjoint, d_adjoint, gamma_adjoint = invariants(
        A_adjoint, b
    )
    assert c_adjoint == one - c
    assert sp.simplify(alpha_adjoint - alpha) == 0
    assert sp.simplify(beta_adjoint - beta) == 0
    assert d_adjoint == d
    assert sp.simplify(gamma_adjoint + gamma) == 0

    X = sp.symbols("X", real=True)
    hermite_moment = sp.integrate(
        sp.exp(-2 * X**2) * (X**2 - sp.Rational(1, 4)), (X, 0, sp.oo)
    )
    assert sp.simplify(hermite_moment) == 0


def standard_method_checks() -> None:
    R = sp.Rational
    methods = {
        "explicit midpoint": (
            sp.Matrix([[0, 0], [R(1, 2), 0]]),
            sp.Matrix([0, 1]),
            (-R(1, 24), -R(1, 6), R(1, 8)),
        ),
        "Heun RK2": (
            sp.Matrix([[0, 0], [1, 0]]),
            sp.Matrix([R(1, 2), R(1, 2)]),
            (R(1, 12), -R(1, 6), R(1, 4)),
        ),
        "Ralston RK2": (
            sp.Matrix([[0, 0], [R(2, 3), 0]]),
            sp.Matrix([R(1, 4), R(3, 4)]),
            (0, -R(1, 6), R(1, 6)),
        ),
        "Kutta RK3": (
            sp.Matrix([[0, 0, 0], [R(1, 2), 0, 0], [-1, 2, 0]]),
            sp.Matrix([R(1, 6), R(2, 3), R(1, 6)]),
            (0, 0, -R(1, 12)),
        ),
        "classical RK4": (
            sp.Matrix(
                [
                    [0, 0, 0, 0],
                    [R(1, 2), 0, 0, 0],
                    [0, R(1, 2), 0, 0],
                    [0, 0, 1, 0],
                ]
            ),
            sp.Matrix([R(1, 6), R(1, 3), R(1, 3), R(1, 6)]),
            (0, 0, 0),
        ),
        "implicit midpoint": (
            sp.Matrix([[R(1, 2)]]),
            sp.Matrix([1]),
            (-R(1, 24), R(1, 12), 0),
        ),
        "trapezoidal rule": (
            sp.Matrix([[0, 0], [R(1, 2), R(1, 2)]]),
            sp.Matrix([R(1, 2), R(1, 2)]),
            (R(1, 12), R(1, 12), 0),
        ),
    }
    for name, (A, b, expected) in methods.items():
        _, alpha, beta, _, gamma = invariants(A, b)
        assert (alpha, beta, gamma) == expected, name


def local_cell_identities() -> None:
    # Explicit midpoint on the canonical graph, a test of the divided step.
    x, h = sp.symbols("x h")
    y = x**2 - sp.Rational(1, 2)
    x_mid, y_mid = x + h*(x**2-y)/2, y + h*x/2
    x_end, y_end = x + h*(x_mid**2-y_mid), y + h*x_mid
    height = y_end - x_end**2 + sp.Rational(1, 2)
    assert sp.expand(height + h**3*x/8 + h**4/16 + h**6/256) == 0

    # Solve the two simultaneous secant equations of S4.1 for unit
    # same-source height difference. With both denominators nonzero the
    # resulting output is the displayed multiplier.
    pz, pv, slope, vz, vv = sp.symbols("P_z P_v e_prime V_z V_v")
    matrix = sp.Matrix([[1-h*pz, -h*pv], [-slope, 1]])
    dz, dv = matrix.inv() * sp.Matrix([0, 1])
    a = pv/(1-h*pz)
    assert sp.cancel(matrix.det() - (1-h*pz)*(1-h*a*slope)) == 0
    assert sp.cancel(vz*dz + vv*dv - (vv+h*a*vz)/(1-h*a*slope)) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the symbolic audit with assertions enabled.")
    flow_forcing_check()
    local_cell_identities()
    q10_contraction_check()
    adjoint_and_hermite_checks()
    standard_method_checks()
    print("symbolic residual audit: PASS")
