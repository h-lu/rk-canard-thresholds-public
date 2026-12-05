"""Exact identities for the physical coordinate change and its signed columns."""
from arithmetic import initialize
initialize()
from sympy import Matrix, Rational, diff, expand, simplify, symbols


def coordinate_jets():
    x, s, p, q = symbols("x s p q")
    ds, curvature, mixed = symbols("f_s f_xx f_xs", nonzero=True)
    fp = Matrix([symbols("f_p f_q")])
    fxp = Matrix([symbols("f_xp f_xq")])
    controls = Matrix([p, q])
    height = -fp/ds
    bx_controls = -(fxp+mixed*height)/ds
    bxx = -curvature/ds
    a = symbols("a", positive=True)  # a^2 = -B_xx/2

    # Retain all terms that can enter B_p, B_xx, B_xp at a stationary zero.
    reading = ds*s+curvature*x*x/2+mixed*x*s+(fp*controls)[0]+x*(fxp*controls)[0]
    graph = (height*controls)[0]+bxx*x*x/2+x*(bx_controls*controls)[0]
    composed = expand(reading.subs(s, graph))
    zero = {x: 0, p: 0, q: 0}
    for entry in (diff(composed, x, 2), *(diff(composed, u) for u in controls),
                  *(diff(composed, x, u) for u in controls)):
        assert simplify(entry.subs(zero)) == 0

    jacobian = height.col_join(bx_controls/(2*a)).det()
    assert simplify(2*a*ds**2*jacobian-fp.col_join(fxp).det()) == 0
    factor, factor_x, z_k = symbols("factor factor_x z_k", positive=True)
    physical_rows = (factor*fp).col_join(factor_x*fp+factor*z_k*fxp)
    assert simplify(physical_rows.det()-factor**2*z_k*fp.col_join(fxp).det()) == 0

    X, V, H = symbols("X V H")
    parabola = H+2*V*X-X**2
    assert expand(parabola-(H+V**2-(X-V)**2)) == 0
    assert parabola.subs(X, 0) == H and diff(parabola, X).subs(X, 0) == 2*V
    gap_coefficient = (1/(4*a**2*ds**2)).subs(a**2, -bxx/2)
    assert simplify(gap_coefficient-1/(2*curvature*ds)) == 0
    eta, slope = symbols("eta slope", positive=True)
    physical_kk = factor*z_k**2*curvature
    physical_eta = factor*ds/eta  # ds is the fixed-step log-slow column here
    physical_k_on_chain = factor*z_k*slope
    assert simplify(physical_k_on_chain**2/(2*physical_kk*eta*physical_eta)
                    -slope**2/(2*curvature*ds)) == 0
    for derivative in range(3):
        assert sum(w*(-j)**derivative for j, w in enumerate((6, -8, 3), 1)) == 1
    print("Physical height, curvature, moment determinant, square-gap coefficient and one-sided extension pass.")


def log_directions():
    k, y, e = symbols("k y e", positive=True)
    z = y*k/e
    # Check the complete range of normalized trial powers without using the interval code.
    for n in range(3, 45, 2):
        i = (n-1)//2
        for j in range(2, n+1):
            term = y**(i+1-j)*z**(j-2)
            assert simplify(y*diff(term, y)-k*diff(term, k)-(i+1-j)*term) == 0
    N = k**2*y*e**2
    assert simplify((y*diff(N, y)-k*diff(N, k))/N) == -1
    # A straight log-step/moment pair recovers the mixed derivative by subtraction.
    kk, km, mm = symbols("V_kk V_km V_mm")
    for speed in (Rational(1, 2), 1):
        plus, minus = (kk+2*v*km+v*v*mm for v in (speed, -speed))
        assert expand((plus-minus)/(4*speed)-km) == 0
    print("Fixed-step and fixed-z log directions, normalization and polarization pass.")


if __name__ == "__main__":
    coordinate_jets()
    log_directions()
