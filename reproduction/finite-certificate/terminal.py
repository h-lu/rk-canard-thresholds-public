"""Outward-rounded physical section bounds. No sampled orbit is used."""
from arithmetic import initialize
initialize()
from math import comb, factorial
from flint import arb, ctx, fmpq as Q

from flow import trial, residual, norm, diff_U
from fifth_tree import bulk_formula, l, q, m, em

eta_lo, eta_hi = Q(1, 2**20), Q(1, 2**15)
u, b, mort = Q(2,5), Q(1,5), Q(9,10)
w0 = Q(9,40)


def ball(a, b=None):
    a = arb(a)
    return a if b is None else a.union(arb(b))


def power_int(value, exponent):
    if exponent < 0:
        return 1/power_int(value, -exponent)
    result = arb(1)
    for _ in range(exponent):
        result *= value
    return result


def true_flow_bounds():
    w, p = trial(22)
    S = Q(11,2)
    tail = [residual(w, p, n) for n in range(46)]
    assert all(not g for g in tail[:23])
    assert sum(norm(g, S)*eta_hi**n for n,g in enumerate(tail)) < Q(1,10**62)
    assert p[0][0] == Q(729,2560)
    assert sum(abs(g[0])*eta_hi**n for n,g in enumerate(p) if n) < Q(43,10**6)
    cap = [Q(3,10**5), Q(21,10**5), Q(3,1000), Q(61,1000), Q(16,10), Q(51)]
    for i, bound in enumerate(cap):
        polynomial = sum(norm(g,S)*eta_hi**n for n,g in enumerate(w) if n)
        assert polynomial+factorial(i)*2**(25*i)*Q(1,10**50) < bound
        w = [diff_U(g) for g in w]
    return cap


def physical_sources():
    cap = true_flow_bounds()
    derivatives = [ball(w0-cap[0],w0+cap[0])]+[ball(-s,s) for s in cap[1:]]
    eta = ball(eta_lo, eta_hi)
    bulk, _ = bulk_formula()
    terms = []
    for term in bulk.as_ordered_terms():
        coeff, monomial = term.as_coeff_Mul()
        terms.append((arb(int(coeff.p))/int(coeff.q), monomial.as_powers_dict()))
    # A padded rational interval contains both switch ramps and their cores.
    hulls = [None]*3
    for cell in range(220):
        U = ball(Q(19,100)+Q(cell,500), Q(19,100)+Q(cell+1,500))
        f = (1-U)*(b+U)
        z = [f/U, -1-b/U**2]+[(-1)**n*factorial(n)*b/U**(n+1) for n in range(2,6)]
        M = [None,None]+[(eta*sum(comb(n,i)*z[n-i]*derivatives[i] for i in range(n+1))
                          + (-2 if n == 2 else 0)) for n in range(2,6)]
        L = [-(1-U)*derivatives[i]+(i*derivatives[i-1] if i else 0) for i in range(4)]
        qv = [U/(b+U), b/(b+U)**2, -2*b/(b+U)**3]
        vals = {**dict(zip(m[2:6],M[2:])), **dict(zip(l,L)), **dict(zip(q,qv)), em:arb(mort)}
        fifth = arb(0)
        for coeff, powers in terms:
            val = coeff
            for sym, power in powers.items():
                val = val*power_int(vals[sym],int(power))
            fifth += val
        chain = M[3]*L[0]**2+3*M[2]*L[0]*L[1]
        middle = (M[4]*L[0]**3+6*M[3]*L[0]**2*L[1]+7*M[2]*L[0]*L[1]**2
                  +4*M[2]*L[0]**2*L[2])/8
        for i,val in enumerate((chain,middle,fifth)):
            hulls[i] = val if hulls[i] is None else hulls[i].union(val)
    for H, low, high in zip(hulls, ["0.11","0.007","-0.0002"],
                             ["0.25","0.017","-0.000017"]):
        assert H > arb(low) and H < arb(high)
        print(f"Certified bulk in ({low}, {high})")
    return hulls


def action(side, phase):
    width, B = phase*Q(19,50), Q(3,5)
    # Direct interval quadrature of the positive power series, with its tail.
    ratio = (width/B)**2
    partial = sum(4/Q(9,20)*(u*width**(2*i+2)/(2*i+2)
                   +side*width**(2*i+3)/(2*i+3))/B**(2*i+2) for i in range(16))
    tail = 4/Q(9,20)*(u+width)*ratio/2*ratio**16/(1-ratio)
    return partial, partial+tail


def weights():
    assert action(-1,Q(1,2))[0] > Q(12,100)
    assert action(-1,Q(51,100))[0] > Q(1315,10000)
    assert action(-1,Q(512,1000))[1] < Q(1328,10000)
    assert action(-1,Q(54,100))[0] > Q(144,1000)
    assert action(1,Q(51,100))[0] > Q(259,1000)
    assert action(1,Q(54,100))[1] < Q(31,100)
    assert (arb(-Q(8,10)*Q(25,1000)*Q(19,50)/eta_hi).exp()*2 < arb("1e-105"))
    assert Q(1,32) < Q(11,100)/Q(29,10) and Q(25,100)/Q(8,10) < Q(1,3)
    assert Q(1,512) < Q(7,1000)/Q(29,10) and Q(17,1000)/Q(8,10) < Q(1,32)
    assert Q(1,2**18) < Q(17,10**6)/Q(29,10) and Q(2,10000)/Q(8,10) < Q(1,3000)
    assert arb(2)**1800*arb(-Q(12,100)/eta_hi).exp() < arb(2)**(-3000)
    print("Action gaps, actual flow collar decay, and signed quotient margins pass.")


if __name__ == "__main__":
    weights()
    physical_sources()
