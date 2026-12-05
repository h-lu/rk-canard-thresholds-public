"""Positive-weight transfer on the physical step range and fixed-table slow scan."""
from arithmetic import initialize
initialize()
from flint import fmpq_poly

from stages import Q, arb, box
from inner import solve, norm, X, one, r0, eta0, u, e

B, G, s = Q(3,5), Q(9,20), Q(2,3)
lo, hi = Q(99,100), Q(101,100)
rmin, rmax = Q(7,10)*r0, hi*r0
order = 26
radius = Q(1,36)
attack_error = Q(1,10**29)
flow_error = Q(1,10**42)
C0, C2 = Q(2539107,104857600000), Q(19683,1310720000000)
unit = r0**6*(s/G)*(u/G)**4*C0
physical_scale = G**2/(s*u)


def polynomial_bounds(graph, attack):
    assert graph[0]==X*X-one/2
    for rad,limits in [(radius,(Q(35,100),Q(5,100))),
                       (rmax,(Q(13,1000),Q(12,10000)))]:
        terms=graph[1:]
        for limit in limits:
            assert sum(norm(p,11,1)*rad**n for n,p in enumerate(terms,1))<limit
            terms=[p.derivative(0) for p in terms]
        assert sum(norm(p,0,1)*rad**n for n,p in enumerate(attack))<Q(1,80)
    assert attack[1]==Q(3,8)*one
    assert sum(norm(p,0,1)*rmax**(n-1) for n,p in enumerate(attack) if n>=2)<rmin/8


def actual_flow_reference(attack):
    import flow
    _, p=flow.trial(22)
    eta_hi=eta0*hi**2
    for n,g in enumerate(attack):
        old=0 if n%2==0 else Q(8,9)**(n//2)*p[n//2][0]/physical_scale
        assert g(0,0)==old
    tail=sum(abs(v[0])*eta_hi**i for i,v in enumerate(p) if 2*i+1>order)
    assert (tail+Q(1,10**52))/physical_scale<flow_error


def stage_margins():
    T=Q(51,5)
    wide=Q(11,10)
    for coarse in (True,False):
        rad=radius if coarse else rmax
        dx,dy=(Q(3,10),Q(6,10)) if coarse else (Q(11,10000),Q(19,1000))
        den=1-rad*(T+dx)
        gain=1+rad*(T+dx)/(2*den)
        gain_x=rad/(2*den**2)
        gap=(Q(85,100) if coarse else Q(55,100))+2*T*dx+dx**2+dy
        height=T**2+1+dy
        drive=(T+dx)/den+gain/80
        F,G1=gain*gap,drive*(1+rad**2*height)
        assert rad*wide*F<dx and rad*wide*G1<dy
        assert rad*wide*max(gain_x*gap+gain*(2*(T+dx)+1),
                            (1/den**2+gain_x/80)*(1+rad**2*height)+rad**2*drive)<Q(85,100)
        assert G1+F*(2*(T+dx)+Q(5,100))<256
    # Practical-radius secants. Stage derivatives are taken with input (X,Q) fixed,
    # except respectively for the one independent variable Q or Lambda.
    row=Q(1001,1000)
    for vertical,fast,slow in [(True,Q(106,100),Q(3,1000)),
                               (False,Q(21,10000),Q(105,100))]:
        xs,ys=rmax*row*fast,rmax*row*slow
        assert gain_x*xs*gap+gain*(int(vertical)+2*(T+dx)*xs+ys)<fast
        assert ((xs/den**2+gain_x*xs/80+int(not vertical)*gain)*(1+rmax**2*height)
                +drive*rmax**2*(int(vertical)+ys))<slow
    xs,ys=rmax*row*Q(106,100),rmax*row*Q(3,1000)
    fast_error=gain-1+gain_x*xs*gap+gain*(2*(T+dx)*xs+ys)
    slope=2*(T+dx)+Q(12,10000)
    assert 2*dx+Q(12,10000)+slope*fast_error+Q(3,1000)<Q(11,10)
    xs,ys=rmax*row*Q(21,10000),rmax*row*Q(105,100)
    assert ((gain-1)+gain*rmax**2*height+(1/den**2+gain_x/80)*xs*(1+rmax**2*height)
            +drive*rmax**2*ys+slope*Q(21,10000))<Q(1,10)
    U=arb(u)-B*box(rmin,rmax)*box(-T,T)
    w=box(".2248",".2252")
    Qreal=u/(B**2*G)*(1-U)*(Q(1,5)+U)*w/U
    assert arb(".45")<Qreal<arb(".55")
    assert (2-gain)*(Q(45,100)-2*T*dx-dx**2-dy)>Q(38,100)
    assert gain*(Q(55,100)+2*T*dx+dx**2+dy)<Q(64,100)
    assert 1-rmax*(2*T+Q(11,10))>0


def weight_margins():
    # I is the full entrance product, W the sum of all source weights.
    # Only prefix products landing in 1 <= |X| <= 2 enter I/W.
    assert 10+rmax*Q(64,100)<Q(1001,100)
    largest=-(100-4)/arb(".64")+arb("1.1")*arb("10.01")/arb(".38")
    assert largest.exp()<arb("1e-50")
    assert 1/Q(64,100)-2*rmax>1
    residual=256*(rmax/radius)**(order+1)+2*Q(10**5,10**64)
    assert residual<Q(11,10**33)
    per_radius=256*(rmax/radius)**(order+1)/rmax
    per_radius+=(2*Q(10**5,10**64)+Q(1,10**50))/rmin
    assert Q(9,10)*attack_error>per_radius
    assert attack_error<rmin/8
    # Absolute weight bounds only for the reported physical height gap.
    partial_max=(arb(".64")*(arb("1.1")/arb(".38"))**2/4).exp()
    assert partial_max<4 and 4*Q(1001,100)/Q(38,100)<110
    time=Q(15,100)
    assert Q(64,100)*time<Q(1,10)
    lower_product=(-arb("1.3")*time/(1-arb("1.3")*rmax)).exp()
    assert (time-rmax)*lower_product>arb(".1")
    dmin=Q(16,100)*unit*Q(1,8)**4-attack_error
    assert (residual+Q(1,10**50))/(rmin*dmin)<Q(1,100)


def signed_profile(attack, fitted):
    kmin,kmax=Q(1,8),Q(5,2)
    coeff={}
    for n,p in enumerate(attack):
        for (a,j),v in p.to_dict().items():
            assert a==0
            if j:
                assert j>=2
                coeff[n-1,j-4]=v*r0**(n-1)*u**j/unit
    main={(6,0):-1,(6,2):-C2/C0}
    if not fitted:
        main.update({(2,-2):-3*e**2,(4,-1):4*e})
    rest=sum(abs(coeff.get((i,j),0)-main.get((i,j),0))*hi**i*
             (kmin if j<0 else kmax)**j for i,j in coeff.keys()|main.keys())
    assert rest<Q(12,100000)
    error=rest+(attack_error+flow_error)/(unit*kmin**4)
    v=e/(lo**2*kmin)
    assert v<Q(1,3)
    lower=lo**6 if fitted else lo**6*(1-v)*(1-3*v)
    assert lower-error>(Q(94,100) if fitted else Q(16,100))
    assert hi**6*(1+C2/C0*kmax**2)+error<Q(107,100)
    if not fitted:
        wide_min=Q(1,4)
        v=e/(Q(1,2)*wide_min)
        assert Q(1,8)*(1-v)*(1-3*v)-rest-(attack_error+flow_error)/(unit*wide_min**4)>Q(2,100)
    print("flow endpoint" if fitted else "reference tableau","normalized physical difference in",
          "(-1.07,-.94)" if fitted else "(-1.07,-.16)")


def wide_scan(attack):
    """The reference tableau, with y=eta/eta0 in [1/2,1.0201]."""
    kfixed=Q(1,8)
    fixed=fmpq_poly()
    coeff={}
    for n,p in enumerate(attack):
        c=(p(0,u*kfixed)-p(0,0))*r0**(n-1)
        if c:
            assert (n-1)%2==0
            fixed[(n-1)//2]=c
        for (_,j),value in p.to_dict().items():
            if j:
                coeff[n-1,j-2]=value*r0**(n-1)*u**j/unit
    main={(2,0):-3*e**2,(4,1):4*e,(6,2):-1,(6,4):-C2/C0}
    for key,value in main.items():
        coeff[key]=coeff.get(key,0)-value
    remainder=sum(abs(c)*hi**i*Q(1,4)**j for (i,j),c in coeff.items())
    assert remainder<Q(6,10**6)
    ymin,ymax=Q(1,2),hi**2
    y=box(ymin,ymax)
    for z,sign in [(Q(3,4),-1),(Q(2),1),(Q(7,2),-1)]:
        k=e*z/y
        assert Q(1,64)<k<Q(1,4)
        leading=y*e**2*(z-1)*(3-z)-C2/C0*y**3*k**4
        assert sign*leading>remainder+(attack_error+flow_error)/(unit*k**2)
    # At 1/8 the coarse sign clears the two outer intervals.
    errors=remainder+(attack_error+flow_error)/(unit*kfixed**2)
    left,right=Q(7,10),Q(8,10)
    assert ymin*e**2*(4*ymin-1)*(3-4*left)-C2/C0*left**3*kfixed**4>errors
    assert right*e**2*(4*right-1)*(4*right-3)>errors
    def horner(poly,y):
        val=arb(0)
        for c in reversed(list(poly)):
            val=val*y+c
        return val
    derivative=fixed.derivative()
    for i in range(700,800):
        assert horner(derivative,box(Q(i,1000),Q(i+1,1000))) < -arb("1e-26")
    assert fixed(Q(749,1000))>attack_error+flow_error
    assert fixed(Q(751,1000))<-(attack_error+flow_error)
    def true_error(yl,yr):
        rlo=arb(yl).sqrt()*r0
        rhi=arb(yr).sqrt()*r0
        return ((256/radius*(rhi/radius)**order+(arb("1e-50")+arb("2e-59"))/rlo)
                /arb(".9")+flow_error)
    narrow=true_error(Q(749,1000),Q(751,1000))
    assert narrow<arb("1.48e-31")
    assert fixed(Q(749953,10**6))>Q(148,10**33) and fixed(Q(749969,10**6))<-Q(148,10**33)
    low_error=true_error(ymin,ymin)
    half=eta0*ymin*physical_scale*(fixed(ymin)+box(-low_error,low_error))
    assert arb("1.221e-33")<half<arb("1.224e-33")
    assert arb(2)**128*(-arb(".131")/(eta0*ymax)).exp()<abs(arb(Q(-1161,104857600)*eta0**2/16))*(eta0*ymin)**2/32
    print("Broader box: two opposite transitions; strictly negative from 1/4 to 5/2.")
    print("At 1/8 all equal slow parameters satisfy .749953 < eta/eta0 < .749969.")
    print("At eta0/2 and k=1/8 the true physical difference is",half.str(8))


def readings(attack,fitted):
    limits=([("-2.004e-29","-2.003e-29"),("-3.208e-28","-3.206e-28"),
             ("-1.257e-26","-1.256e-26")] if fitted else
            [("-1.527e-29","-1.526e-29"),("-2.816e-28","-2.815e-28"),
             ("-1.195e-26","-1.194e-26")])
    for k,(left,right) in zip([Q(1,2),Q(1),Q(5,2)],limits):
        diff=sum((g(0,u*k)-g(0,0))*r0**(n-1) for n,g in enumerate(attack))
        err=attack_error+flow_error
        actual=eta0*physical_scale*box(diff-err,diff+err)
        assert arb(left)<actual<arb(right)
        print(k,actual.str(9))
        if k==Q(5,2):
            # V_att - V_rep at the true flow attack, in the original vertical units.
            D=box(-diff-flow_error,-diff+flow_error)
            physical_attack=Q(27,20)+eta0*box(".2835",".2861")
            assert arb("1.34")<physical_attack<arb("1.36")
            gap=B**2*r0**3*D*box(Q(2*89,1000),Q(2*111*110,100))/physical_attack
            assert arb("1e-30")<gap<arb("2e-27")
            print("At 5/2 the actual V_att - V_rep is between 1e-30 and 2e-27.")


if __name__=="__main__":
    stage_margins()
    weight_margins()
    for fitted in (False,True):
        graph,attack=solve(order,fitted)
        polynomial_bounds(graph,attack)
        actual_flow_reference(attack)
        signed_profile(attack,fitted)
        if not fitted:
            wide_scan(attack)
        readings(attack,fitted)
