"""Fixed-source raw stages, fixed-target entrance tangents, and the open step end."""
from arithmetic import initialize
initialize()
from variation import Q, arb, box, B, G, u, rmin, rmax, eta0, hi, R, unit, d, scale
from inner import base, middle, chain, t0, delta0

b, W, a0 = Q(1,5), Q(19,50), Q(27,20)
eta_lo, eta_hi = eta0/2, eta0*hi**2


def raw_disks():
    weights = (Q(1,4), Q(1,2), Q(1,4))
    table = [[Q(v,48)+t0*a+delta0*c for v,a,c in zip(vr,ar,cr)]
             for vr,ar,cr in zip(base,middle,chain)]
    row = Q(1001,1000)
    for rows in (table, [[w-a for w,a in zip(weights,r)] for r in table]):
        assert max(sum(map(abs,r)) for r in rows) < row
        assert sum(w*sum(r) for w,r in zip(weights,rows)) == Q(1,2)
    k, eta, par = Q(1,3), Q(4,10**6), 2
    assert Q(1,4)+Q(1,16) < k and Q(5,4)*eta_hi < eta
    assert Q(2861,10000)+1 < par
    a = a0+eta*par
    amin = a0-eta*par
    du = eta*k*row*3
    den = b+Q(19,100)-du
    assert den > Q(38,100)
    q = Q(76,100)
    assert Q(61,81)+b*du/(den*(b+Q(19,100))) < q
    assert a*Q(40,100) < 1 and Q(37,100)*Q(226,1000)/Q(19,100) < 1
    M = 1
    f,df = Q(37,100),Q(43,100)
    gap = M+k*row*(3*df+1)+eta*k**2*(3*row)**2
    height = f+eta*M+eta*k*row
    drive = a*q+Q(9,10)
    assert q*gap < 3 and drive*height < 1
    qlip = b*eta*k*row/den**2
    assert qlip*gap+q*(k*row*(df+1)+2*eta*k**2*3*row**2) < Q(1,2)
    assert a*qlip*height+drive*eta*k*row < Q(1,2)
    Vrate = 1+3*df+eta*k*9
    assert Vrate/amin < 10 and 3/W < 10
    fmin = Q(36,100)-(Q(21,100)+du)**2
    uprime = Q(61,100)+du
    # Divided difference of U/f(U), bounded by the derivative on the segment.
    shape_slope = 1/fmin+uprime*(df+2*du)/fmin**2
    assert fmin > Q(31,100)
    assert uprime/fmin*Vrate+eta*3*M*shape_slope < 10
    # Cauchy on each raw mean rate, including the changing p and prefactors.
    assert 10*(1+4+1+1) < 100
    assert 10*(1+Q(1,4)*16+1) < 100
    # Flow portions of the source circle. Only chi's support uses the raw rates.
    z = Q(4,10)
    # On supp chi the real U is positive, q < 1 and |a*q-.9| < 1 even
    # outside the smaller complex raw-stage arc.
    assert u-Q(63,100)*W > 0 and a-Q(9,10) < 1
    assert Q(9,10)*f/amin**2*(1+Q(29,100))+z+eta*(1+Q(29,100))*z < 4
    assert 2+eta*z/W*(1+Q(29,100)) < 3
    assert f/amin+(2*W*Q(63,100)+eta)*z < 1
    assert (100+500*100*eta_hi) < 102
    assert (4+500*3)*eta_hi+1+500*2*eta_hi < 2
    assert 102/Q(9,1000) < 10**5
    # Order two pairing in the very same chart. Rate difference has a double zero.
    assert 2*10/k**2 < 1000
    print("Holomorphic raw mean rates < 10 on |k| <= 1/3, for RK, inverse and local flow.")


def real_entrance():
    # Values and slopes of the physical capture circle and continued physical graphs.
    assert arb(".05")-4000*arb("3e-6") > arb(".03")
    assert arb("1.7")*arb(".16")+eta_hi*(5+4000*arb("1.1")) < arb(".30")
    assert (-arb(".30")/(1-arb(".30")/4)).exp() > arb(".5")
    assert 4000*(-arb(".055")*arb(".012")/eta_hi).exp() < arb(".001")*eta_lo
    assert arb(".012")/eta_hi > 2
    assert Q(29,100)*W/(Q(19,100)*eta_hi)-1 > 2
    assert Q(3,4)*Q(3,100)/2-Q(1,1000) > Q(1,100)
    # Lower bound at the fold after the last unit of positive sources.
    assert B*rmin*Q(999,100) > Q(61,10000)
    assert Q(6,10)*Q(61,10000)-eta_hi*(5+Q(4,10)*Q(11,10)) > Q(3,1000)
    # Avoid the interval dependency f=(1-U)(b+U).
    dmin = (arb(".36")-(arb(".281")*W)**2)/((a0+eta_hi)* (u+arb(".281")*W))
    assert dmin > arb(".4")
    assert (arb("1e5")/dmin+3*eta_hi) < arb("3e5")
    assert 102/Q(3,1000) < 10**6
    uf = arb(u)-arb(B)*box(rmin,rmax)*box("-10.01","10.01")
    shape = (1-uf)*(b+uf)/uf
    cb = u/(B**2*G)
    drift = rmax*B*Q(1001,100)/2
    assert cb*(abs(shape)*(10**6+10*drift)+abs(-1-b/uf**2)*drift)+1 < 10**8
    # Every fixed physical attack divisor has the same orientation.
    assert 2*Q(1,100)*scale*u/(B**2*G)*B**2/u > Q(2,100)
    print("All 0 < k <= 1/4: capture J_L < -.02 eta; inlet tangents < 1e8.")


def zero_end():
    # flow endpoint at the true continuous root and reference tableau's Laurent-to-inner match, on the wide box.
    assert 1/scale < 2
    assert 512*(32*rmax)**45+4*rmax*d < Q(1,10**53)
    assert (2*arb("1e-49")+arb(".05")*arb("1e-53")/arb(".45"))*arb(5).exp() < arb("1e-46")
    assert arb(".05")*35/arb(".45") < 5
    assert (1-arb(".02"))*(arb(".5")-arb(".022")-arb(".01")) > arb(".45")
    assert (1+arb(".02"))*(33+arb(".0014"))+arb(".0001") < 35
    assert arb("1e-46")/arb(".02") < arb("1e-44")
    # Moving the trial and its attack changes each average velocity by at
    # most 2*(|D_f|+r*|epsilon_f|). The shifted slope integral uses |S''|<3.
    assert 2+34*2+3*(rmax*Q(6,100))*2 < 200
    assert (200*(arb("1e-46")+2*rmax*d)+2*arb("1e-44")+arb("1e-54")) < arb("1e-41")
    assert arb("1e-41")/arb(".06")**2 < arb("1e-38")
    # Real entry difference at fixed a_f. The factor k^2 survives the source switch.
    assert (1000+500*1000*eta_hi)/Q(9,1000) < 120000
    assert Q(28,100)*W/(Q(8,100)*eta_lo)+2 < 3*10**6
    assert Q(6,10)*B*rmin*15-eta_hi*(5+10*Q(11,10)) > 0
    assert 3*(3*10**5+3*10**6*2000)+100 < 10**16
    assert (2*arb(".022")/arb(".06")**2)*arb(u)**2 < 100
    # The weights for the recentered graph may be bounded with 1.3 in place of 1.2.
    assert (-(arb(256)-4)/arb(".64")+arb("1.3")*arb("16.01")/arb(".38")).exp() < arb("1e-140")
    assert arb(".9")*rmin*unit*arb(".0005") > arb("1e-38")*u**2+arb("1e16")*arb("1e-140")
    assert arb(2)**128*(-arb(".131")/eta_hi).exp() < abs(delta0)*eta_lo**2/32
    print("Flow-recentered open-end bound, quadratic incident error and strict exact right trace pass.")


if __name__ == "__main__":
    raw_disks()
    real_entrance()
    zero_end()
