"""Regular physical flow trial, exact Laurent-polynomial residual on both full wings."""
from arithmetic import initialize
initialize()
from flint import fmpq as Q, fmpq_poly as Poly

s = Poly([0, 1])                     # 1/U
u, b, w0 = Q(2, 5), Q(1, 5), Q(9, 40)
shape = (s-1)*(1+b*s)                # s^2 (1-U)(b+U)


def at(coeffs, n):
    return coeffs[n] if 0 <= n < len(coeffs) else Poly()


def product(a, b, n):
    return sum((a[i]*b[n-i] for i in range(max(0, n+1-len(b)), min(n+1, len(a)))), Poly())


def residual(w, p, n):
    # [eta^n] s times the unscaled spatial equation.
    linear = [-2*(1-u*s)*(v-(w0 if i == 0 else 0))+at(p, i-1)
              for i, v in enumerate(w)]
    linear += [at(p, i-1) for i in range(len(w), len(p)+1)]
    derivative = [s*v.derivative()+v for v in w]
    return at(linear, n)+s*product(linear, w, n-1)-s*shape*product(w, derivative, n-1)


def trial(order):
    w, p = [Poly([w0])], []
    for n in range(1, order+1):
        source = residual(w, p, n)
        c = -source(1/u)
        new, remainder = divmod(source+c, 2*(1-u*s))
        assert not remainder
        w.append(new)
        p.append(Poly([c]))
        assert not residual(w, p, n)
    return w, p


def diff_U(poly):
    return -s*s*poly.derivative()


def norm(poly, S):
    return sum((abs(c)*S**i for i,c in enumerate(poly)), Q(0))
