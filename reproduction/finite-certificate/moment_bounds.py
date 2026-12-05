"""Rebuild the fixed fold section and enclose its remainder in moment coordinates."""
from arithmetic import initialize
initialize()
from unittest.mock import patch

from flint import arb, fmpq as Q

import contact
import inner


old = contact.old
y_box = old.y0, old.y1
core = Q(1), Q(5, 2)
min_divisor = old.C * old.e**4 / old.y1
value_tail = Q(1, 10**38) / (old.C * old.y0 * old.e**2)
step_tail = Q(1, 10**36) / min_divisor + 2 * value_tail
slow_tail = Q(2, 10**36) / min_divisor + value_tail
table_tail = Q(1, 10**32) / min_divisor


def interval(lo, hi):
    return arb(lo).union(arb(hi))


def power(bounds, exponent):
    a, b = (x**exponent for x in bounds)
    return interval(min(a, b), max(a, b))


def build():
    contact.inlet.verify()
    contact.second.verify()
    old.d.trace()
    ref, attack = contact.analytic_collar()
    jac = old.d.slopes()
    old.full_coordinates(jac)
    scalar = old.scalars(ref, attack, jac, old.tube, old.f.t0, abs(old.f.delta0) / 2)
    limits = (Q(14, 1000), Q(3, 100), Q(3, 100), Q(1, 2000), Q(2, 1000))
    assert all(b < cap for b, cap in zip(old.budgets(scalar), limits, strict=True))
    curve, _ = contact.coeff_bounds(scalar)
    curvature_tail = (Q(1, 10**30) + Q(5, 10**39) + Q(12, 10**52)) / min_divisor
    assert curve + curvature_tail < Q(2, 100)
    assert y_box == (Q(1, 2), Q(10201, 10000)) and old.e == Q(1, 32)
    assert old.K == Q(1, 4) and old.H == Q(5, 2)
    assert old.old.value_error == Q(1, 10**38) and old.old.tangent_error == Q(1, 10**36)
    assert old.old.klo < Q(1, 40) < old.e / old.y1
    assert old.e * core[1] / old.y0 < Q(1, 6) < old.K

    coefficients, reference = {}, {}
    tau_sum, d_sum = arb(0), arb(0)
    for n, row in enumerate(scalar):
        known = ref[n].to_dict()
        for (_, j), value in row.items():
            if j < 2 or (n, j) in ((3, 2), (5, 3)):
                continue
            i = (n - 1) // 2
            scale = old.r0**(n-1) * old.u**j / old.C
            shift = int((n, j) == (7, 4))
            b = value * scale + shift
            b0 = known.get((0, j), 0) * scale + shift
            coefficients[i, j] = b * old.e**(j-4)
            reference[i, j] = b0 * old.e**(j-4)
            if j == 2:
                # The entire finite quadratic-step column is exactly linear in d.
                tau_bound, d_bound = 0, abs(b0)
            elif n <= 9:
                tau_bound = abs(jac[10][n, j].d * old.f.t0) * scale
                d_bound = abs(jac[9][n, j].d * old.f.delta0) * scale
            else:
                # A constant coefficient has zero derivative on both affine lines.
                markov = 2 * sum(l*l for l in range(1, j+1))
                tau_bound = markov * b.rad()
                d_bound = 2 * tau_bound
            weight = old.e**(j-4) * max(y**(i+1-j) for y in y_box) * core[1]**(j-2)
            tau_sum += weight * tau_bound
            d_sum += weight * d_bound
    q_tau = jac[10][5, 3].d * old.f.t0 / old.gain0
    q_d = jac[9][5, 3].d * old.f.delta0 / old.gain0
    assert q_tau > Q(996, 1000) and abs(q_d) < Q(1, 10**8)
    eq = (tau_sum + table_tail) / q_tau
    ed = d_sum + table_tail + eq * abs(q_d)
    assert eq < Q(1, 2000) and ed < Q(11, 100000)
    print("On the whole core, |E_q| < 1/2000 and |E_d| < 11/100000.")
    return coefficients, reference


def remainder(coefficients, z_bounds, y_bounds=y_box, column="value"):
    """Signed finite part of F-Q or one of its derivatives on the supplied box."""
    assert column in ("value", "z", "slow")
    out = arb(0)
    for (i, j), b in coefficients.items():
        weight, z_power = 1, j-2
        if column == "z":
            weight, z_power = j-2, j-3
        elif column == "slow":
            weight = i-1
        if weight:
            out += b * weight * power(y_bounds, i+1-j) * power(z_bounds, z_power)
    return out


def partition(bounds, count):
    lo, hi = bounds
    return [(lo + (hi-lo)*j/count, lo + (hi-lo)*(j+1)/count) for j in range(count)]


def rational_witness(coefficients, gain):
    """Cross-check the failing table directly in QQ[X,h] through degree nine."""
    d = Q(7, 3) - Q(403, 400) + Q(1497, 200000)
    # q=1, xi=0. The change to the original physical matrix is (d-1)*delta0*N.
    chain = [[a+(d-1)*v for a, v in zip(row, (-1, 0, 1))] for row in inner.chain]
    with patch.object(inner, "chain", chain):
        _, attack = inner.solve(9)
    assert attack[3].to_dict()[0, 2] * old.r0**2 * old.u**2 / (old.C*old.e**2) == -3*d
    assert attack[5].to_dict()[0, 3] * old.r0**4 * old.u**3 / (old.C*old.e) == 4
    point = {key: b for key, b in coefficients.items() if key[0] >= 5}
    for n in (3, 5, 7, 9):
        known = attack[n].to_dict()
        for j in range(2, n+1):
            if (n, j) in ((3, 2), (5, 3)):
                continue
            b = known.get((0, j), 0) * old.r0**(n-1) * old.u**j / old.C
            point[(n-1)//2, j] = (b + int((n, j) == (7, 4))) * old.e**(j-4)
    reading = 4 - 3*d + remainder(point, (Q(2), Q(2)), (old.y1, old.y1))
    assert reading + value_tail + gain < 0
    print("Direct rational stages through degree nine and the shared tails give a negative true peak.")


def verify():
    coefficients, reference = build()
    rho, curvature = Q(9, 10000), Q(198, 100)
    assert abs(remainder(coefficients, core, column="z")) + step_tail < rho
    assert abs(remainder(coefficients, core, column="slow")) + slow_tail < Q(3, 1000)

    # The real reading at p=2q bounds the peak from below. Strong concavity
    # bounds the gain over that reading, including the real derivative error.
    gain = rho**2 / (2*curvature)
    for z_box in partition((Q(3, 2), Q(2)), 8):
        for slow_box in partition(y_box, 16):
            v = remainder(coefficients, z_box, slow_box)
            assert -Q(1, 1600) < v - value_tail and v + value_tail + gain < Q(1, 2000)

    # On the slow scan k=1/8 the independent arguments satisfy y=z/4.
    near = (Q(2), Q(201, 100))
    near_y = tuple(z/4 for z in near)
    face = remainder(coefficients, (Q(2), Q(2)), (Q(1, 2), Q(1, 2)))
    assert -Q(46, 100000) < face - value_tail and face + value_tail < Q(3, 10000)
    assert remainder(coefficients, near, near_y) - value_tail > -Q(47, 100000)
    assert remainder(coefficients, near, near_y, "slow") + slow_tail < Q(33, 100000)
    assert remainder(coefficients, near, near_y, "z") + step_tail < Q(13, 100000)

    # Two independent anchors at the actual center tableau q=d=1.
    # Their trial polynomials are rational, and each gets the true value tail.
    z = 2 * Q(4713, 5000)
    slope_anchor = remainder(reference, (z, z), (old.y0, old.y0))
    assert slope_anchor - value_tail > -Q(62, 10**6)
    size_anchor = remainder(reference, (Q(2), Q(2)), (old.y1, old.y1))
    assert size_anchor + value_tail < -Q(88, 10**6)
    rational_witness(coefficients, gain)
    print("The signed peak correction lies in (-1/1600, 1/2000).")
    print("The slow face, its physical derivatives, and both center anchors passed.")


if __name__ == "__main__":
    verify()
