"""Exact implications of the signed physical enclosures, including the open end."""
from arithmetic import initialize
initialize()
from fractions import Fraction as R
from sympy import Rational, cancel, diff, expand, symbols


node_bound, row_bound = R(1, 3000), R(1, 8000)
speed_budget = R(1, 10000)
ez, eq, ed = R(".0009"), R(".0005"), R(".00011")
weak, strong = R("1.98"), R("2.02")
left, middle, right = R(3, 4), R(7, 8), R(1)


def end_slices():
    # At d=1/2 each core zero has its orientation fixed by z-2q.
    lower_gain = 4*left**2-3*R(1, 2)
    assert lower_gain-R(".002") > (ez/2)**2 and lower_gain > R(".002")
    assert 4*right**2-3*R(3, 2) < -R(".014")
    # Lower slow-face signs, and both negative step ends on every slice.
    assert 8*left-4-3*R(1, 2) > R(".002")
    assert 8*right-4-3*R(3, 2) < -R(".002")
    e, yl, yr = R(1, 32), R(1, 2), R("1.0201")
    assert e*4/yl == R(1, 4) < R(5, 2) and yr/(8*e) > 4
    assert 4*right/4-3*R(1, 2) < -R(".014")


def square_gap():
    # At the lower slow-face match z0=2, s=-F_z(2). The trial step
    # 2-s/K and the unknown contact step are both in the verified core.
    assert 4*(1-left)+ez < strong
    assert R(".00001")**2/(2*strong*(3+ed)) > R("8e-12")
    assert R(".00030")**2/(2*weak*(3-ed)) < R("8e-9")
    # Complete the square used in the upper comparison.
    t, s, k = symbols("t s k", nonzero=True)
    assert expand(s*t-k*t*t/2-s**2/(2*k)+k*(t-s/k)**2/2) == 0
    # At a stationary match solve for the transverse control. Unequal
    # off-diagonal jets or a positive choice of height units leave -A/F_d.
    z, d, A, fd, cross, dd, scale, sz, sd = symbols("z d A fd cross dd scale sz sd")
    local = fd*d + A*z**2/2 + cross*z*d + dd*d**2/2
    for reading in (local, (scale+sz*z+sd*d)*local):
        origin = {z: 0, d: 0}
        assert cancel(diff(reading, z, 2).subs(origin)/diff(reading, d).subs(origin)-A/fd) == 0
        assert expand(reading.subs({z: t, d: -A*t**2/(2*fd)})).coeff(t, 2) == 0


def moving_paths():
    assert R(3, 4)*row_bound+R(3, 160)*node_bound == speed_budget
    assert (row_bound+node_bound)/5 < speed_budget
    assert (2*ez+eq+R(8, 3)*ed+speed_budget)/(3-ed) < R(".0009")
    assert (eq+R(8, 3)*ed+speed_budget)/(3-ed) < R(".0003")
    assert R("8e-12")/(R(8, 3)+R(".0009")) > R("2.9e-12")
    for width, min_slope, separation in ((R(7, 960), 0, R(1, 125000000)),
                                         (R(".001"), R(7, 3)-R(".01"), R(1, 750))):
        qb_upper = R(391, 400)+3*width+R(".00046")
        s = 4*(1-qb_upper)-R(".00013")
        assert 0 < s/strong < 1
        assert s*s/(2*strong) > (8+eq-(3-ed)*min_slope+speed_budget)*separation


def endpoint_moment():
    w1, w3, c1, c3 = symbols("w1 w3 c1 c3")
    w2 = 1-w1-w3
    c2 = (Rational(1, 2)-w1*c1-w3*c3)/w2
    alpha = (w1*c1**2+w2*c2**2+w3*c3**2)/2-Rational(1, 6)
    for w, c in ((w1, c1), (w3, c3)):
        assert cancel(diff(alpha, w)-(c-c2)**2/2) == 0
        assert cancel(diff(alpha, c)-w*(c-c2)) == 0
    center = {w1: Rational(1, 4), w3: Rational(1, 4), c1: 0, c3: 1}
    assert diff(alpha, w1).subs(center) == Rational(1, 8)
    # Positive lower endpoint response makes an arbitrarily flat chain fail.
    B, T, neg_delta, dw = symbols("B T neg_delta dw", positive=True)
    dprime = 24*B*dw/(8*neg_delta*T)
    assert cancel(48*B*dw/8-neg_delta*T*dprime-3*B*dw) == 0
    # Keep the entire flattened segment outside both open event bands.
    half_length = R(1, 4000)
    assert 4*half_length**2-R(1, 25) < -R(1, 2000)
    assert middle+half_length-R(391, 400) < -R(".00030")
    assert R(7, 3)*half_length < R(".001")
    # Uniform Lipschitz bound for alpha in the four physical coordinates.
    tube = R(1, 2**33)
    numerator_lo = R(1, 2)-(R(1, 4)+tube)*(1+2*tube)
    numerator_hi = R(1, 2)+(R(1, 4)+tube)*tube-(R(1, 4)-tube)*(1-tube)
    assert numerator_lo/(R(1, 2)+2*tube) > R(".49")
    assert numerator_hi/(R(1, 2)-2*tube) < R(".51")
    assert R(".51")+tube < R(".52") and R(1, 4)+tube < R(".26")
    assert R(".52")**2+2*R(".26")*R(".52") < 1


def verify():
    end_slices()
    square_gap()
    moving_paths()
    endpoint_moment()
    print("Oriented match tests, two-segment gap, full-chart paths and endpoint moment pass.")


if __name__ == "__main__":
    verify()
