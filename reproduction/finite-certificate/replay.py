"""Certify the masks and the discriminant tests on the physical fixed fold section."""
from arithmetic import initialize
initialize()
from unittest.mock import patch
from flint import arb, fmpq as Q

import directions as d
from directions import f, raw_radius, tube, width
import capture
import family_bounds as old

e, r0, u, C = old.e, old.r0, old.u, old.v.unit
y0, y1, K, H = old.ylo, old.yhi, Q(1,4), Q(5,2)
gain0 = 7*f.t0/64


def true_section():
    with patch.object(capture, "physical_radius", raw_radius):
        capture.original_capture()
    reference = f.solve(44)
    enclosure = f.neighborhood(raw_radius)
    # Include d=0 and d=2 for the exact distance to loss of the negative trace.
    with patch.object(f, "neighborhood", return_value=enclosure), \
         patch.object(f, "chain_width", abs(f.delta0)):
        graph, attack = f.solve_family(44, reference)
    old.analytic(graph, attack, reference)
    old.corrected_section()
    # The inlet displacement in capture's small-step proof also uses |D|<k^2.
    assert sum(abs(a)*r0**(n-1)*u**j*y1**((n-1)//2)*K**(j-2)
               for n,g in enumerate(attack) for (_,j),a in g.items() if j) < 1
    return reference[1], attack


def scalars(ref, attack, jac, radius, path_length, chain_width):
    """A centered mean-value enclosure for the low degrees of the trial."""
    out = [dict(g) for g in attack]
    for n in range(3, 45, 2):
        refn = ref[n].to_dict()
        for j in range(2, n+1):
            b = refn.get((0,j), 0)
            if j == 2:
                value = b*(1+d.symmetric(chain_width/abs(f.delta0)))
            elif n <= 9:
                derivatives = [col[n,j].d for col in jac]
                drift = (radius*sum(map(abs, derivatives[:9]))+chain_width*abs(derivatives[9])
                         +path_length*abs(derivatives[10]))
                value = b + arb(0, drift.abs_upper())
            else:
                continue
            out[n][0,j] = value.intersection(attack[n].get((0,j), arb(0)))
    assert ref[3].to_dict()[0,2]*r0**2*u**2/C == -3*e**2
    assert ref[5].to_dict()[0,3] == gain0 and gain0*r0**4*u**3/C == 4*e
    return out


def budgets(scalar):
    # F=(L_h-L_f)/(C k^2 y e^2); z=yk/e. For k>=1/4 read F/z^2.
    # The negative quartic term is left on the large-step sign side.
    val, ky, yy, large, local = [arb(0) for _ in range(5)]
    coeff = {((n-1)//2,j): a*r0**(n-1)*u**j/C
             for n,g in enumerate(scalar) for (_,j),a in g.items()
             if j >= 2 and (n,j) not in ((3,2),(5,3))}
    for (i,j), v in coeff.items():
        b = v+1 if (i,j)==(3,4) else v
        a = abs(b)*y1**(i-1)*K**(j-2)/e**2
        val += a
        ky += (j-2)*a
        yy += (i-1)*a
        yp = i+1-j  # substitute k=e*z/y before bounding the local value
        local += abs(b)*(y1 if yp>=0 else y0)**yp*e**(j-4)*Q(5,2)**(j-2)
        if (i,j)==(3,6):
            b += old.v.C2/old.v.C0
        large += abs(b)*(y1 if i>=3 else y0)**(i-3)*(H if j>=4 else K)**(j-4)
    source = old.value_error/(C*y0*e**2)
    logerr = old.tangent_error/(C*y0*e**2*old.klo**2)
    return (val+source, ky+logerr+2*source, yy+2*logerr+source,
            large+old.value_error/(C*y0**3*K**2), local+source)


# All sign margins below are rational; sqrt only occurs in outward Arb bounds.
value, step, slow, outer = Q(14,1000), Q(3,100), Q(3,100), Q(1,2000)


def two_roots(qlo, qhi, dlo, dhi, window, error=value):
    disc_min = 4*qlo**2-3*dhi
    disc_max = 4*qhi**2-3*dlo
    a, b = arb(disc_min).sqrt(), arb(disc_max).sqrt()
    # z_- = 3d/(2q+sqrt(D)); this lower bound avoids independent subtraction.
    left = 3*dlo/(2*qhi+b)-window
    right = 2*qhi+b+window
    assert 0 < window < a and window*(2*a-window) > error
    assert e*left/y1 > old.klo and e*right/y0 < K
    m = 2*left*(a-window)
    assert m > max(step,slow)
    return m, (slow+step)/(m-step)


def discriminant():
    # On the large-step part v=1/z<=1/4. The common lower quadratic is decreasing.
    qmax, dmin, v = Q(21,20), Q(1,2), Q(1,4)
    assert -4*qmax+6*dmin*v < 0
    assert 1-4*qmax*v+3*dmin*v**2 > outer

    qlo,qhi,dlo,dhi = Q(97,100),Q(103,100),Q(85,100),Q(115,100)
    w = Q(1,50)
    _, slope = two_roots(qlo,qhi,dlo,dhi,w)
    assert slope < Q(1,10)
    amin, amax = arb(4*qlo**2-3*dhi).sqrt(), arb(4*qhi**2-3*dlo).sqrt()
    assert e*(2*qhi-amin+w)/y0 < Q(1,8)
    assert e*(2*qlo+amin-w)/y0 > Q(1,8) > e*(2*qhi+amax+w)/y1
    print("Two moving simple step roots and one decreasing slow crossing on the wide box.")

    # The fixed-chain path has q=t/t0 exactly. A strict right trace survives at q=0.
    local = Q(2,1000)
    before, after = Q(8657,10000), Q(8664,10000)
    assert 4*before**2-3 < -local and 4*after**2-3 > local
    def quadratic(q,z,d=1):
        return 4*q*z-3*d-z*z
    assert 1 < 2*before < 2*after < Q(5,2)
    assert e/y1 > old.klo and e*Q(5,2)/y0 < K
    qstart = Q(87,100)
    assert max(quadratic(qstart,1),quadratic(qstart,Q(5,2))) < -value
    # For q<=qstart the outer sign follows by monotonicity in q at z>0.
    # The four moving band endpoints here all belong to [1,5/2].
    w = Q(3,100)
    b = arb(4*qstart**2-3).sqrt()
    assert 1 < 2*after-b-w and 2*qstart+b+w < Q(5,2)
    two_roots(after,qstart,1,1,w,local)
    _, slope = two_roots(qstart,1,1,1,Q(3,50))
    assert slope < Q(2,5)
    assert 2*qstart-arb(4*after**2-3).sqrt()+w < 2
    assert 3/(2*qstart+arb(4*qstart*qstart-3).sqrt())+Q(3,50) < 2
    # At k=1/8 the slow faces have z=2 and 4*y1. For lack of a slow root
    # check the full interval z>=2, switching from the local bound at 5/2.
    lo, hi = Q(8747,10000), Q(8753,10000)
    assert quadratic(lo,2) < -local and quadratic(lo,Q(5,2)) < -value and 4*lo-4 < 0
    assert quadratic(hi,2) > local and quadratic(1,4*y1) < -value
    print("Identical right traces: zero roots through .8657, two from .8664 to 1.")
    print("For every y an interior contact lies between .8657 and .8664 in t/t0.")
    print("On the two-root path there is no slow crossing through .8747; one from .8753.")

    # Opposite pure chain normal: q stays exactly 1; the trace gets more negative.
    da, db = Q(13326,10000), Q(13341,10000)
    assert 4-3*da > local and 4-3*db < -local
    assert max(quadratic(1,1,da),quadratic(1,Q(5,2),da)) < -value
    print("Pure chain: an interior contact in (1.3326,1.3341) in delta/delta0,")
    print("no roots for 1.3341 <= delta/delta0 <= 1.5.")


def isotropic(jac):
    # Near-center raw balls have essentially constant gain even if c and w move.
    drift = Q(3326,10000)*abs(f.delta0)
    grad = [abs(col[5,3].d)/gain0 for col in jac[:10]]
    eps = Q(1,10**7)
    assert 3*drift < width
    assert 3*drift*sum(grad[:9])+drift*grad[9] < eps
    # For all legal tables the coefficient enclosure raw Lipschitz bound is 9.006; on the
    # fixed (w,c) leaf the optimal bound is exactly c3-c1 = 1.
    assert (6*Q(1001,1000)+3)/28 < Q(3326,10000)
    assert 3*Q(1,2**40) < width and 3*Q(1,2**54) < Q(1,2**52)
    assert Q(15,100)*abs(f.delta0)*2**75 > 14000
    qlo,qhi = 1-eps,1+eps
    dlo,cut,dhi = 1-Q(3326,10000),Q(128,100),1+Q(3326,10000)
    two_roots(qlo,qhi,dlo,cut,Q(4,100))
    w = Q(34,1000)
    two_roots(qlo,qhi,cut,dhi,w,Q(2,1000))
    b = arb(4*qhi*qhi-3*cut).sqrt()
    assert 2*qlo-b-w > 1 and 2*qhi+b+w < Q(5,2)
    assert max(4*qhi-3*cut-1,10*qhi-3*cut-Q(25,4)) < -value
    assert 8*qlo-3*dhi-4 > Q(2,1000)
    assert 4*qhi*(4*y1)-3*dlo-(4*y1)**2 < -value
    print("Fixed-node raw radius for both counts lies between .3326 and .3341 times |delta0|.")
    print("The whole order-two raw ball of radius |delta0|/28 preserves both counts.")


def full_coordinates(jac):
    grad = [abs(col[5,3].d)/gain0 for col in jac[:10]]
    normal = abs(f.delta0)/2*grad[-1]
    assert width*sum(grad[:9])+normal < Q(22,1000)
    # For fixed eight coordinates with d2 held at its path value, invert q for t.
    assert tube*sum(v for i,v in enumerate(grad[:9]) if i!=5)+normal < Q(63,100)
    assert Q(109,1000) < jac[10][5,3].d < Q(110,1000)
    assert Q(63,100) < Q(97,100) and 2-Q(63,100) > Q(103,100)
    print("Box radii: 2^-38 in nine chart directions; 2^-33 in eight at prescribed gain.")


def main():
    d.trace()
    ref, attack = true_section()
    jac = d.slopes()
    full_coordinates(jac)
    vals = budgets(scalars(ref,attack,jac,tube,f.t0,abs(f.delta0)/2))
    print("Value, log k, log y, large-step and local errors:", [x.str(6) for x in vals])
    assert all(v < b for v,b in zip(vals,(value,step,slow,outer,Q(2,1000))))
    discriminant()
    isotropic(jac)
    # Preserve even coefficient enclosure's narrow location and its physical derivative on a smaller box.
    tight = scalars(ref,attack,jac,Q(1,2**52),Q(0),Q(1,2**75))
    old.slow_crossing(old.profile(tight), tight, ref)
    print("coefficient enclosure's narrow slow bracket and both displacement bounds pass at radius 2^-52.")


if __name__ == "__main__":
    main()
