"""Exact consequences of the physical moment and derivative enclosures in rectangle.py."""
from arithmetic import initialize
initialize()
from fractions import Fraction as R


lo, mid, hi = R(3, 4), R(7, 8), R(1)
ylo, yhi = R(1, 2), R("1.0201")
e = R(1, 32)
eq, ed, ez = R(".0005"), R(".00011"), R(".0009")
weak_curve, strong_curve = R("1.98"), R("2.02")
row_bound, row_speed = R(1, 8000), R(3, 4)


def quadratic(z, q, d):
    return z*(4*q-z)-3*d


def full_step():
    a, b = R(1, 4), R(5, 2)
    # The finite log-step sum is valid down to zero. Replace only its
    # true derivative tail at the first potentially occupied small step.
    min_step = e*a/yhi
    assert R("3.5e-41")/min_step**2 < R("1e-36")/R(1, 64)**2
    assert 4*hi*a-3*R(1, 2) < -R(".014")
    assert min(z*(4*lo-2*z) for z in (a, R(1))) > R(".03")
    assert b*(4*hi-2*b) < -R(".03")
    assert 4*e/ylo == R(1, 4) and 3*R(1, 2) > R(".014")
    # On k>=1/4, v=1/z<=1/4. The lower quadratic decreases to v=1/4.
    v = R(1, 4)
    assert -4+3*v < 0 and 1-4*v+R(3, 2)*v**2 > R(".0005")
    assert 4*lo-2-ez > 0 > 4*hi-5+ez
    assert 4*lo**2-3*R(1, 2) > R(".002")
    assert 4*hi**2-3*R(3, 2) < -R(".002")
    assert 8*lo-4-3*R(1, 2) > R(".002") and 8*hi-4-3*R(3, 2) < -R(".002")
    # A whole permitted slice has roots on BOTH sides of the old core.
    assert min(quadratic(z, hi, R(1, 2)) for z in (R(1, 2), R(3))) > R(".014")
    assert e*R(1, 2)/yhi < R(1, 64)


def slow_and_gap():
    edge, cutoff = R("2.001"), R(".9999")
    assert 4*ylo == 2 and 4*yhi > 4
    assert (4*(1-cutoff)*edge+(edge-2)**2+R(".002"))/3 < R(".001")
    # Directed log-y and fixed-y step derivatives at a zero, k=1/8.
    assert 2*(4*cutoff-4)+R(".00033") < 0
    assert 4*cutoff-4+R(".00013") < -R(".00001")
    assert edge*(4-2*edge)+R(".003") < 0 and 4-2*edge+ez < 0
    assert R(5, 2)*(4-5)+R(".03") < 0
    # At d=b the true lower-face step slope has magnitude s>1e-5.
    # At q=1 the new signed estimates put s<3e-4 as well.
    assert R(".00001")**2/(2*strong_curve*(3+ed)) > R("8e-12")
    assert R(".00030")**2/(2*weak_curve*(3-ed)) < R("8e-9")


def paths():
    assert (2*ez+eq+R(8, 3)*ed+row_speed*row_bound)/(3-ed) < R(".0009")
    assert (eq+R(8, 3)*ed+row_speed*row_bound)/(3-ed) < R(".0003")
    assert R("8e-12")/(R(8, 3)+R(".0009")) > R("2.9e-12")
    # The original amplitude corridor supplies all five anchor signs.
    rho, face_center = R(7, 960), R(391, 400)
    assert R(".0225")-3*rho == R(1, 1600)
    assert -R(".04")+3*rho < -R(1, 2000)
    assert lo-face_center+3*rho < -R(".00030")
    assert hi-face_center-3*rho > R(".00046")
    assert (R(8, 3)**2*(R(".04")-3*rho-R(1, 2000))/4
            > (R(".176")+R(".0009"))**2)
    assert R(7, 3)+R(".176") < R(8, 3)-R(".0003")
    # The slow entry gap also survives the four moving matrix coordinates.
    for size, dmin, gap in ((rho, 0, R(1, 125000000)),
                            (R(".001"), R(7, 3)-R(".01"), R(1, 750))):
        qmax = face_center+3*size+R(".00046")
        falling = 4*(1-qmax)-R(".00013")
        speed = 8+eq-(3-ed)*dmin+row_speed*row_bound
        assert 0 < falling/strong_curve < 1
        assert falling**2/(2*strong_curve) > speed*gap
    # A departure of 1/25 from the affine chain path lies off all event bands.
    bump = R(1, 25)
    assert bump > 5*rho and 4*bump**2-R(".04") < -R(1, 2000)
    assert mid+bump-face_center < -R(".00030") and R(7, 3)-1 > 0


def verify():
    full_step()
    slow_and_gap()
    paths()
    print("Independent step and slow counts, separation of the two graphs, and moving-row tests pass.")


if __name__ == "__main__":
    verify()
