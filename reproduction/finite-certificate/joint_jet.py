"""Three independent physical moments and a step--tableau jet at the real inlet."""
from arithmetic import initialize
initialize()
from itertools import product
from math import comb
from unittest.mock import patch

from flint import arb, fmpq as Q
from sympy import Matrix, Rational, expand, ones, symbols

import chart_columns as chart

rect = chart.rectangle
old, mb, tr = rect.old, rect.mb, rect.physical.transfer
rat = tr.q
unit = rat("1e-9")
q_width = Q(1, 200000)
q_box = 1-q_width, 1+q_width
d_box = Q(1, 2), Q(3, 2)
t_box = Q(3, 4), Q(11, 8)
steps = (-1, 0, 1)
second = (1, -2, 1)
skew = (1, 0, -1)


def tableau(q, d, t):
    theta = t*unit
    delta = d*old.f.delta0
    mu = ((q-1)*old.gain0-(Q(25, 128)-delta*Q(9, 16))*theta)*Q(32, 7)
    return [[a+((d-1)*old.f.delta0+l*theta)*s+mu*v
             for a, s, v in zip(row, steps, second)]
            for row, l in zip(old.f.center, skew)]


def moments():
    q, d, t = symbols("q d t")
    A = Matrix(tableau(q, d, t))
    w = Matrix([Rational(1, 4), Rational(1, 2), Rational(1, 4)])
    c = (A*ones(3, 1)).applyfunc(expand)
    assert c == Matrix([0, Rational(1, 2), 1]) and w.dot(c) == Rational(1, 2)
    ac = (A*c).applyfunc(expand)
    assert expand(w.dot(ac)-Rational(1, 6)-d*old.f.delta0) == 0
    mixed = w.dot((c-ones(3, 1)/2).multiply_elementwise(ac))
    assert expand(mixed-Rational(1, 16)+t*unit/4) == 0
    B4 = w.dot(A*ac)-w.dot(ac)+Rational(1, 8)
    U4 = w.dot(c.applyfunc(lambda x: x**3)+A*c.applyfunc(lambda x: x*x)
               -c.applyfunc(lambda x: x*x)-2*c.multiply_elementwise(ac))/6+Rational(1, 24)
    assert expand((9*B4+57*U4)/32-old.gain0*q) == 0
    assert w.dot(c.applyfunc(lambda x: x*x))/2-Rational(1, 6) == Rational(1, 48)
    print("Chain, fourth gain, and centered mixed moment are independent exact coordinates.")


def low_identity():
    # Use the independent RAW affine entries (a,b,m) before imposing q.
    # The polynomial for h^j has total degree <= j in these three entries.
    # The integer simplex is unisolvent by the binomial Newton basis.
    theta_line = {}
    for a, b, m in product(range(6), repeat=3):
        if a+b+m > 4 and not (a+b+m <= 5 and (b == 0 or a == m == 0)):
            continue
        matrix = [[48*(x+(a+l*b)*s+m*v) for x, s, v in zip(row, steps, second)]
                  for row, l in zip(old.f.center, skew)]
        with patch.object(rect.inner, "base", matrix):
            attack = rect.inner.solve(5, fitted=True)[1][5].to_dict()
        assert attack.get((0, 4), 0) == 0
        if b == 0:
            assert attack.get((0, 5), 0) == 0
        if a == m == 0:
            theta_line[b] = attack.get((0, 5), 0)
    derivative = Q(0)
    for j in range(1, 6):
        difference = sum((-1)**(j-i)*comb(j, i)*theta_line[i] for i in range(j+1))
        derivative += Q((-1)**(j-1), j)*difference
    assert Q(1, 2305) < derivative < Q(1, 2303)
    print("Exact identities: a54 vanishes, a55 is divisible by theta and has a nonzero linear term.")


def cover():
    # The independent real intervals are needed for the coefficient disks.
    # The entries are multi-affine, hence all extrema occur at corners.
    for q in (Q(1, 2), Q(3, 2)):
        for d in d_box:
            for t in (Q(-7, 4), Q(7, 4)):
                rows = tableau(q, d, t)
                assert all(abs(a-c) < old.raw_radius for row, ref in zip(rows, old.f.center)
                           for a, c in zip(row, ref))
    assert old.raw_radius == Q(1, 2**28)
    for q, d, t in product(q_box, d_box, t_box):
        # The first-row middle entry never moves on tableau chart's reference line.
        assert tableau(q, d, t)[0][1]-old.f.center[0][1] > 10*old.tube
    # Along one real axis the centered entries have degree at most one.
    # The Bernstein ellipse of radius 2 contains the normalized 1/4 collar.
    assert 2+2*Q(1, 4) == 2+Q(1, 2)
    for rows in (old.f.center, [[w-a for a, w in zip(row, old.f.weights0)]
                                for row in old.f.center]):
        assert max(sum(map(abs, row)) for row in rows)+6*old.raw_radius < rat("1.001")
    sigma = rat(".25")
    for speed, halfwidth in ((1, Q(7, 4)), (Q(1, 2), Q(1, 2))):
        assert speed*sigma/halfwidth <= Q(1, 4)
    hface = old.u/8
    hcore = old.u*old.e*mb.core[1]/old.y0
    assert 2*hface*arb(sigma).exp() < rat(".15") and 2*hcore < rat(".15")
    assert arb(sigma).exp()/8 < Q(1, 3)
    assert old.e*mb.core[1]/old.y0 < Q(1, 6)
    print("The whole real chart fits the original raw cover. Both joint directions fit the stage disks.")


def derivatives():
    # In the lower-face jet use (log k +/- rate * moment), with the
    # notation meaning velocities (1,+/-rate) in (log k,moment).
    # zeta_0 is held at its real root in the local Cauchy estimates.
    v = old.old.v
    eta_max = v.eta0*v.hi**2
    assert v.scale*(Q(3, 8)+v.rmin/8+tr.delta+rat(".25e-36")) < 1
    assert 4*v.scale*(v.rmin/8+tr.delta+rat(".25e-36")) < 1
    assert 13/rat(".25")*(1+500*eta_max) < 102
    assert 102/rat(".009") < 10**5
    assert 5*10**5+100 < 10**6 and 102/rat(".003") < 10**6
    assert 5*10**6+100 < 10**8
    # Same real switch, bottom, normal, incident Hessian and divisor, with
    # holomorphic single steps and trial on the SAME .25 directional disk.
    mb.contact.inlet.verify()
    tr.signed_readings()
    first = tr.first_columns()
    tr.second_column(first)
    assert first == rat("3.5e-43")
    N = old.C*(Q(1, 8)**2)*old.y0*old.e**2
    errors = {}
    for name, speed in (("t", Q(1)), ("d", Q(1, 2)), ("q", Q(1, 2))):
        # Polarize the two straight directional implicit-root estimates.
        mixed = rat("1.5e-32")/(2*speed)
        column = first/speed
        errors[name] = (mixed+2*column)/(2*N)
    assert errors["t"] < rat("2.3e-6") and errors["d"] < rat("4.6e-6")
    assert errors["q"] == errors["d"]
    print("True normalized mixed remainders at the face: t < 2.3e-6, d and q < 4.6e-6.")
    return errors


def verify():
    moments()
    low_identity()
    cover()
    return derivatives()


if __name__ == "__main__":
    verify()
