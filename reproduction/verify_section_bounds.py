"""Cross-check Section 4's physical units and the two derivative budgets of S6.

This uses the explicit inequalities printed in the paper. It does not
establish their dynamical hypotheses or evaluate numerical trajectories.
"""
from flint import arb, ctx, fmpq
from sympy import Matrix, Rational, cancel, diff, symbols

if not __debug__:
    raise RuntimeError("Use normal Python with assertions enabled.")
ctx.prec = 256


def physical_units():
    u, B, m, b, cp = (Rational(2, 5), Rational(3, 5), Rational(9, 10),
                       Rational(1, 5), Rational(243, 320))
    x, y, eta, L, a = symbols("x y eta L a")
    U = u-B*x
    eps, a0 = 9*eta/8, m*(u+b)/u
    attack = a0+eta*cp*L
    V = B**2*(1-y)/attack
    P, f = U/(U+b), (1-U)*(U+b)
    gain = 1-x/(2*(1-x))
    dx = -P*(f-attack*V)/(B*u)
    dy = -attack*eta*(attack*P-m)*V/(B**2*u)
    assert cancel(dx-gain*(x*x-y)) == 0
    assert cancel(dy-eps*(x/(1-x)-eps*L*gain)*(1-y)) == 0
    published_parameter = 1-b-2*m*b/(a-m)
    assert published_parameter.subs(a, a0) == 0
    assert diff(published_parameter, a).subs(a, a0)*cp*3/8 == m*b*(1+b)**2/(1-b)**3
    assert m*b*(1+b)**2/(1-b)**3 == Rational(81, 160)
    weights = Matrix([-1, 4, -1])/2
    nodes = Matrix([0, 1, 2])/2
    matrix = nodes*weights.T
    assert weights.dot(nodes) == Rational(1, 2)
    assert weights.dot(matrix*nodes)-Rational(1, 6) == Rational(1, 12)
    print("Physical time and attack normalization, flow coefficient 81/160 and Kahan defect pass.")


def bound_derivatives():
    # Use directed real balls. Partition endpoints and the clipping test are exact.
    Q = fmpq
    rmax, rmin = Q(303, 204800), Q(21, 20480)
    c = Q(6, 5)
    slow, fast = Q(38, 100), Q(64, 100)
    last, incoming = Q(1601, 100), Q(16)
    T = last/slow
    eps = Q(1, 10**56)
    divisor = Q(1, 10000)
    step_slope = Q(35, 10**44)
    rate = c/slow

    def kernel(a, b):
        return arb((b*b-a*a)/fast+rate*(a-b)).exp()

    def propagated(right, error, tilt):
        # Collect the coefficients of the two nilpotent powers explicitly.
        scale = T/Q(9, 10)
        def act(v, w, p):
            return (v, w+620*scale*v,
                    p+scale*(620*v+12*w)+3720*scale**2*v)

        history = kernel(incoming, right).max(kernel(incoming, 0))
        forcing = arb(rate**2*fast/4).exp()*T
        n0 = act(Q(1, 5), Q(1, 20), (2 if tilt else 1)*10**8)
        source = act(error, 11*error, 11*error+3*rmax*tilt)
        return tuple(history*x+forcing*y for x, y in zip(n0, source, strict=True))

    assert (512*(32*rmax)**45+4*rmax*Q(1, 10**54))*arb(Q(1, 4)).exp() < eps
    outer = Q(11, 10)*rmax
    assert (512*(32*outer)**45+4*outer*Q(1, 10**54))*Q(11, 10) < 100*eps
    assert 2*(Q(9, 10)*rmin*slow*arb(-Q(16, 10)*Q(26, 100)/slow).exp()
              -10**8*kernel(16, 0)) > divisor
    assert 2*propagated(0, eps, 0)[2]/divisor < step_slope
    assert 2*propagated(0, 100*eps, 0)[2]/divisor < 100*step_slope
    print("Independent substitution in the two residual and first-derivative bounds passes.")
    for subdivisions in (1, 2, 4):
        total = arb(0)
        for cell in range(16*subdivisions+1):
            right = min(last, Q(cell+1, subdivisions))
            lower = max(0, Q(cell, subdivisions)-Q(1, 100))
            critical = min(right, max(lower, rate*fast/2))
            n1, n2, n3 = propagated(right, eps, step_slope)
            n1 = n1.min(Q(92, 1000))
            n2 = n2.min(Q(5, 100))
            duration = right/slow
            p = duration*(11+Q(104, 100)*n3)*arb(Q(61, 1000)*duration).exp()
            w, D = p*n2+n3, 10*p+4
            forcing = (2*D**2*(eps+60*n1) + 6*D*rmax*step_slope
                       + 120*D*w + 600*w*w + 4*n2*(D+10*w)**2)
            total += (right-lower)/slow*kernel(critical, 0)*forcing
        upper = 2*(total+kernel(16, 0)*10**55*p.max(1)**2)/divisor
        print(f"Hessian budget with {cell+1} distance bins: {upper.str(9)}")
        assert upper < Q(15, 10**33)


if __name__ == "__main__":
    physical_units()
    bound_derivatives()
