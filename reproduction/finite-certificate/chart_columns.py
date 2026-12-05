"""The four missing physical tableau columns, at fixed chain and fourth moment."""
from arithmetic import initialize
initialize()
from unittest.mock import patch

from flint import arb, fmpq as Q
from sympy import Matrix, Poly, Rational, cancel, ones, symbols

import event_signs

import rectangle

old, mb = rectangle.old, rectangle.mb
transfer = rectangle.physical.transfer
rat = transfer.q
collar = rat("1e-9")
tube = old.tube
den_min = rat(".49")
weight_norm = 1 + rat("1e-17")


def chart_degrees():
    """Check each numerator and common denominator in the order-two chart."""
    t = symbols("t")
    w1, w3, c1, c3 = symbols("w1 w3 c1 c3")
    v1, v2, v3, s1, s3, delta = symbols("v1 v2 v3 s1 s3 delta")
    base = [w1, w3, c1, c3, v1, v2, v3, s1, s3, delta]
    for axis in range(4):
        x = list(base)
        x[axis] += t
        rows, weights = old.d.tableau(x)
        A, w = Matrix(rows), Matrix(weights)
        c = (A*ones(3, 1)).applyfunc(cancel)
        assert cancel(w.dot(c)-Rational(1, 2)) == 0
        assert cancel(w.dot(A*c)-Rational(1, 6)-delta) == 0
        den = w[1] if axis < 2 else x[3]-x[2]
        assert Poly(den, t).degree() == 1
        inverse = ones(3, 1)*w.T-A
        for a in (*A, *inverse):
            assert Poly(cancel(a*den), t).degree() <= 2
        assert all(Poly(u, t).degree() <= int(axis < 2) for u in w)
    print("Both orders, chain, and four rational forward/inverse chart axes pass.")


def cosine_cost(order):
    return order*(order+1)*(2*order+1)//3


def collar_bounds():
    # Apply the cosine inequality to the numerator of the centered reading.
    real_ratio = 1 + 2*tube/den_min
    complex_ratio = real_ratio / (1-collar*tube/den_min)
    assert Q(1, 2)-2*tube > den_min and 1-2*tube > den_min
    assert complex_ratio**44 * arb(collar*cosine_cost(3*44)).exp() < rat("1.002")
    # Center each row entry on the reference, including the inverse entries.
    A0, w0 = old.f.center, old.f.weights0
    for rows in (A0, [[w-a for w, a in zip(w0, row)] for row in A0]):
        assert max(sum(map(abs, row)) for row in rows) + 6*old.raw_radius*rat("1.002") < rat("1.001")
    assert 1+2*tube*collar < weight_norm < rat("1.001")
    return real_ratio


def complex_means():
    """The parameter disk changes the output weights as well as the stage rows."""
    v = old.old.v
    # variational estimate's stage self-map and contraction only use the absolute stage row sum.
    # Weight every final mean before using it in the residual or a column.
    for coarse in (True, False):
        radius = v.R if coarse else v.rb
        dx, dy = (rat(".035"), rat(".25")) if coarse else (rat(".00025"), rat(".005"))
        size = rat("1.3") if coarse else rat(".222")
        den = 1-radius*(v.T+dx)
        gain = 1+radius*(v.T+dx)/(2*den)
        gap = rat(".5")+size+2*v.T*dx+dx**2+dy
        speed = gain*gap
        drive = (v.T+dx)/den+gain*rat(".013")
        vertical = drive*(1+radius**2*(v.T**2+2+dy))
        slope = 2*(v.T+dx)+rat(".34")
        assert weight_norm*(vertical+speed*slope) < 512
        assert radius*v.Hc*weight_norm*speed < dx
    slope = 2*(v.T+dx)+rat(".0014")
    assert weight_norm*speed < 2
    assert weight_norm*(rat(".0005")+slope*rat("1.04")) < 40
    assert weight_norm*(rat("1.04")+slope*rat(".0004")) < 2
    assert 512*(32*v.rmax)**45+2*v.rmax*transfer.delta < transfer.bulk

    # Original outer rates in both the circle and the inward-arc coordinates.
    k, eta, row, W = Q(1, 3), rat("4e-6"), rat("1.001"), rat(".38")
    du = 3*eta*k*row
    fmin = rat(".36")-(rat(".211")+du)**2
    upper = rat(".611")+du
    rate = weight_norm*(1+3*rat(".43"))+eta*k*(3*weight_norm)**2
    shape = 1/fmin+upper*(rat(".43")+2*du)/fmin**2
    assert fmin > rat(".31") and upper/fmin*rate+eta*3*weight_norm*shape < 10
    assert max(3*weight_norm/W, rate/(rat("1.35")-2*eta)) < 10

    # Use a times the parameter column throughout the REAL switched inlet.
    # The completed flow has only its attack source; the source switch is fixed.
    assert 13*(1+500*v.eta0*v.hi**2) < 20
    assert 20/rat(".009") < 3000 and 5*3000+100 < 10**6
    assert 20/rat(".003") < 10**6 and 5*10**6+100 < 10**12
    tail = 2*transfer.first_jet(10**12, transfer.bulk)[2]/(collar*transfer.divisor)
    assert tail < rat("3.5e-34")
    return rat("3.5e-34")


def four_columns(scalar, jac, real_ratio, true_column):
    """Project onto fixed (q,d) BEFORE bounding the low-degree response."""
    pivot = jac[10][5, 3].d
    assert pivot > rat(".109")
    total = arb(0)
    for axis in range(4):
        degree_factor = 3 if axis < 2 else 2
        tau_speed = abs(tube*jac[axis][5, 3].d/(old.f.t0*pivot))
        column = (true_column+tau_speed*rat("3.5e-35"))/mb.min_divisor
        for n in range(3, 45, 2):
            i = (n-1)//2
            for j in range(3, n+1):
                if (n, j) == (5, 3):
                    continue
                scale = old.r0**(n-1)*old.u**j/old.C
                if n <= 9:
                    ratio = jac[10][n, j].d/pivot
                    size = tube*abs(jac[axis][n, j].d-ratio*jac[axis][5, 3].d)*scale
                else:
                    radius = (scalar[n].get((0, j), arb(0))*scale).rad()
                    axis_cost = real_ratio**j*cosine_cost(degree_factor*j)+j*tube/den_min
                    size = radius*(axis_cost+tau_speed*cosine_cost(j))
                weight = old.e**(j-4)*max(y**(i+1-j) for y in mb.y_box)*mb.core[1]**(j-2)
                column += weight*size
        total += column
    print("Sum of the four physical weight/node partials at fixed moments <", total.upper().str(7))
    assert total < rat(event_signs.node_bound)


def verify():
    chart_degrees()
    real_ratio = collar_bounds()
    true_column = complex_means()
    original = rectangle.moving_rows

    def all_columns(scalar, jac):
        original(scalar, jac)
        four_columns(scalar, jac, real_ratio, true_column)

    with patch.object(rectangle, "moving_rows", side_effect=all_columns) as checked:
        rectangle.replay()
        checked.assert_called_once()
    event_signs.verify()


if __name__ == "__main__":
    verify()
