"""Exact additional tests for the moment extraction in Section 4 and Appendix S6.

Use the unconditioned stage recurrence, before imposing any identities
used by the interval computation. The proof of the degree bound is in S6.
"""
from itertools import product
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent / "finite-certificate"))
import inner
from flint import fmpq as Q

nodes = [Q(0), Q(1, 2), Q(1)]
weights = [Q(1, 4), Q(1, 2), Q(1, 4)]
s = [-1, 0, 1]
normal = [1, -2, 1]
r0, u, e = inner.r0, inner.u, inner.e
constant = r0**6 * Q(40, 27) * Q(8, 9)**4 * Q(2539107, 104857600000)
assert constant == Q(10449, 2**76 * 5**4)


def matvec(mat, x):
    return [sum(a*b for a, b in zip(row, x)) for row in mat]


def mean(x):
    return sum(a*b for a, b in zip(weights, x))


def stage_matrix(delta, theta, mu):
    return [[Q(inner.base[i][j], 48) + (delta-theta*s[i])*s[j]
             + (inner.t0*(i == 1)+inner.delta0*s[i]+mu)*normal[j]
             for j in range(3)] for i in range(3)]


def solve_raw(mat, order):
    with patch.object(inner, "base", [[48*a for a in row] for row in mat]):
        return inner.solve(order, fitted=True)


def coefficient(attack, n, j):
    return attack[n].to_dict().get((0, j), Q(0))


def check_raw_moments():
    count = 0
    for i, j, m in product(range(5), repeat=3):
        if i+j+m > 4:
            continue
        count += 1
        delta, theta, mu = map(Q, (i, j, m))
        mat = stage_matrix(delta, theta, mu)
        assert matvec(mat, [1, 1, 1]) == nodes
        ac = matvec(mat, nodes)
        assert mean(ac) == Q(1, 6)+delta
        B4 = mean(matvec(mat, ac))-mean(ac)+Q(1, 8)
        U4 = (mean([x**3+y-x**2-2*x*z for x, y, z in
                    zip(nodes, matvec(mat, [x**2 for x in nodes]), ac)])/6+Q(1, 24))
        graph, attack = solve_raw(mat, 5)
        assert attack[1] == inner.one*Q(3, 8)
        assert coefficient(attack, 3, 2) == 3*delta/4
        assert coefficient(attack, 3, 3) == 0
        assert coefficient(attack, 5, 3) == (9*B4+57*U4)/32
        assert coefficient(attack, 5, 4) == 0
        assert all(not v or v.degrees()[1] <= n for seq in (graph, attack)
                   for n, v in enumerate(seq))
    assert count == 35
    print("Raw affine stage coordinates pass all 35 exact simplex tests through h^4.")


def check_basis():
    assert 3*inner.delta0*r0**2*u**2/4 == -3*constant*e**2
    assert 7*inner.t0*r0**4*u**3/64 == 4*constant*e
    unperturbed = inner.solve(7, fitted=True)[1]
    assert coefficient(unperturbed, 7, 4)*r0**6*u**4 == -constant
    assert coefficient(unperturbed, 7, 6)*r0**6*u**6 == -2*constant/3225
    reference = inner.solve(9)[1]
    assert coefficient(reference, 7, 4)*r0**6*u**4 != -constant
    for d, t, mu in [(1, 0, 0), (0, -1, 2), (Q(3, 2), 1, -1)]:
        mat = stage_matrix(inner.delta0*d, Q(t, 10**9), Q(mu, 10**10))
        inverse = [[b-a for a, b in zip(row, weights)] for row in mat]
        direct = solve_raw(mat, 9)
        reverse = solve_raw(inverse, 9)
        for forward, backward in zip(direct, reverse):
            for n, (v, w) in enumerate(zip(forward, backward)):
                assert v == inner.ctx.from_dict({(i, j): (-1)**j*x
                                                for (i, j), x in w.to_dict().items()})
                assert all(j != 1 for i, j in v.to_dict())
                if forward is direct[0]:
                    assert all((i-n) % 2 == 0 for i, j in v.to_dict())
                elif n % 2 == 0:
                    assert not v
        for n in range(10):
            assert coefficient(direct[1], n, 2) == d*coefficient(reference, n, 2)
    rmax = Q(101, 100)*r0
    assert Q(2835, 10000) < Q(243, 320)*(Q(3, 8)-rmax)
    assert Q(243, 320)*(Q(3, 8)+rmax) < Q(2861, 10000)
    print("Exact quartic and sextic extraction at the bare matrix and attack box pass.")
    print("Three representative inverse, parity and quadratic-column tests pass through r^9.")


if __name__ == "__main__":
    check_raw_moments()
    check_basis()
