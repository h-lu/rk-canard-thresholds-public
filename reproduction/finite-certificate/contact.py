"""The invariant-moment fold strip; all inequalities are over continuous boxes."""
from arithmetic import initialize
initialize()
from unittest.mock import patch
from flint import arb, fmpq as Q

import inlet
import second

import replay as old

a0, a1, e, C = old.y0, old.y1, old.e, old.C
zmax = Q(5,2)


def coeff_bounds(scalar):
    curve, shape = arb(0), arb(0)
    for n, g in enumerate(scalar):
        i = (n-1)//2
        for (_,j), v in g.items():
            if j < 2 or (n,j) in ((3,2),(5,3)):
                continue
            b = v*old.r0**(n-1)*old.u**j/C + int((n,j)==(7,4))
            power = i+1-j
            term = abs(b)*e**(j-4)*(a1 if power >= 0 else a0)**power
            if j >= 4:
                curve += term*(j-2)*(j-3)*zmax**(j-4)
            # For fixed nodes and weights each A has a step factor.
            # The degree of a coefficient on either affine matrix line is <= j.
            markov = 2*sum(k*k for k in range(1,j+1))
            shape += term*zmax**(j-2)*markov
    return curve,shape


def analytic_collar():
    analytic = old.old.analytic
    inflation = Q(501,500)

    def majorants(graph,attack,ref):
        # Only the absolute coefficient sums in analytic depend on these
        # arrays. The common flow column is identical, including S_0.
        def inflate(seq):
            return [{(i,j): a if j == 0 else inflation*abs(a)
                     for (i,j),a in row.items()} for row in seq]
        analytic(inflate(graph),inflate(attack),ref)

    # On either scan w,c are real and constant. Each RK row is affine.
    rows, weights = old.f.neighborhood(old.raw_radius)
    for base in (rows, [[w-a for w,a in zip(weights,row)] for row in rows]):
        assert max(sum(abs(a) for a in row) for row in base)+Q(1,10**15) < Q(1001,1000)
    axes = (old.d.middle_axis, (0,)*9+(1,))
    for axis,rate in zip(axes,(old.f.t0,abs(old.f.delta0))):
        rows,_ = old.d.tableau(old.d.domain(axis))
        assert max(sum(abs(a.d)*rate for a in row) for row in rows) < Q(1,10**7)
    with patch.object(old.old,"analytic",majorants):
        return old.true_section()


def main():
    inlet.verify()
    second.verify()
    old.d.trace()
    ref, attack = analytic_collar()
    jac = old.d.slopes()
    old.full_coordinates(jac)
    scalar = old.scalars(ref,attack,jac,old.tube,old.f.t0,abs(old.f.delta0)/2)
    vals = old.budgets(scalar)
    assert all(v < b for v,b in zip(vals,(old.value,old.step,old.slow,old.outer,Q(2,1000))))
    curve, shape = coeff_bounds(scalar)
    print("Polynomial curvature error and tau error:",curve.str(6),shape.str(6))
    print("d derivative uses twice the tau bound on the half-length interval.")
    assert curve < Q(1,100) and shape < Q(1,5)
    q_tau = jac[10][5,3].d*old.f.t0/old.gain0
    q_d = jac[9][5,3].d*old.f.delta0/old.gain0
    assert arb(".996") < q_tau < arb("1.007") and abs(q_d) < arb("1e-8")
    # V=L_h-L_f-D_m; log k derivatives at fixed y and fixed table.
    divisor = C*e**4/a1
    assert (Q(1,10**30)+5*Q(1,10**39)+6*Q(2,10**52))/divisor < Q(1,100)
    assert Q(1,10**32)/divisor < Q(1,1000)
    assert (Q(1,5)+Q(1,1000))/Q(996,1000) < Q(21,100)
    assert 2*Q(1,5)+Q(1,1000)+Q(21,100)*Q(1,10**8) < Q(41,100)
    # Local chart is reached for every fixed choice of the eight passive coordinates.
    dlo,dhi,width = Q(7,10),Q(145,100),Q(1,100)
    qmin,qmax = arb(3*dlo-width).sqrt()/2,arb(3*dhi+width).sqrt()/2
    assert arb(".63") < qmin < qmax < arb("1.05") < arb("1.37")
    assert Q(1,40) < e/a1 and e*zmax/a0 < Q(1,6)
    # The two already isolated contacts and the later slow-box endpoint.
    assert max(abs(4*Q(n,10000)**2-3) for n in (8657,8664)) < width
    assert max(abs(4-3*Q(n,10000)) for n in (13326,13341)) < width
    assert 8*Q(8747,10000)-7 < -Q(2,1000) and 8*Q(8753,10000)-7 > Q(2,1000)
    assert 1 < 2*qmin and 2*qmax < zmax
    assert width-(2*qmin-1)**2 < -old.value
    assert width-(zmax-2*qmax)**2 < -old.value
    assert 2*(2*qmin-1) > old.step and 2*zmax*(zmax-2*qmax) > old.step
    assert 1-Q(105,100)+Q(3,2)/16 > old.outer
    assert Q(2,1000) < width
    assert 4-Q(21,100) > 0 and -3+Q(41,100) < 0
    slow_error = 2*old.step/(4-Q(21,100))
    assert slow_error < Q(16,1000)
    print("Strictly concave peak, positive q and negative d columns, original envelope.")
    print("Every fixed y,d and passive input has exactly one transverse quadratic contact.")


if __name__ == "__main__":
    main()
