"""One fixed physical tableau. Radii, true-graph secants and weighted tangent bounds."""
from arithmetic import initialize
initialize()

from flint import arb, ctx, fmpq as Q

from inner import X, one, solve, norm, r0, eta0, u, e
from transfer import flow_match
from local import box

B, G, s = Q(3, 5), Q(9, 20), Q(2, 3)
scale = G**2 / (s*u)
hi = Q(101, 100)
rmin, rmax = Q(7, 10)*r0, hi*r0
rb, R = Q(11, 10)*rmax, Q(1, 32)
Hc, T = Q(15, 100), Q(33, 2)
row = Q(1001, 1000)
d = Q(1, 10**52)
C0, C2 = Q(2539107, 104857600000), Q(19683, 1310720000000)
unit = r0**6*(s/G)*(u/G)**4*C0


def coefficient_disks(S, attack):
    assert S[0] == X*X-one/2 and attack[1] == 3*one/8
    for radius, limits in [
        (R, (Q(13,10), Q(34,100), Q(16,100))),
        (rb, (Q(22,1000), Q(14,10000), Q(4,10**6))),
    ]:
        terms = S[1:]
        for limit in limits:
            assert sum(norm(p,17,Hc)*radius**n for n,p in enumerate(terms,1)) < limit
            terms = [p.derivative(0) for p in terms]
        assert sum(norm(p,0,Hc)*radius**n for n,p in enumerate(attack)) < Q(1,80)
    limits = [Q(0)]*3
    for n,poly in enumerate(attack[2:],2):
        for (i,j),c in poly.to_dict().items():
            assert i == 0 and j != 1
            v = abs(c)*rmax**(n-1)*Hc**j
            for m, weight in enumerate([1,Q(n-1,2),j]):
                limits[m] += weight*v
    assert limits[0] < rmin/8 and max(limits[1:])*scale < 1
    assert scale < 1 and d < rmin/8
    flow_match(S,attack)


def stages():
    for coarse in (True, False):
        radius = R if coarse else rb
        ell = radius*Hc
        dx,dy = (Q(35,1000),Q(25,100)) if coarse else (Q(25,10**5),Q(5,1000))
        size = Q(13,10) if coarse else Q(22,1000)+Q(20,100)
        den = 1-radius*(T+dx)
        gain = 1+radius*(T+dx)/(2*den)
        gain_x = radius/(2*den**2)
        gap = Q(1,2)+size+2*T*dx+dx**2+dy
        height = T**2+2+dy
        lam = Q(13,1000)
        assert lam > Q(1,80)+rb*d
        drive = (T+dx)/den+gain*lam
        F,g = gain*gap, drive*(1+radius**2*height)
        assert ell*row*F < dx and ell*row*g < dy
        assert ell*row*max(gain_x*gap+gain*(2*(T+dx)+1),
                           (1/den**2+lam*gain_x)*(1+radius**2*height)+radius**2*drive) < Q(35,100)
        assert g+F*(2*(T+dx)+Q(34,100)) < 512
    assert F < 1
    for is_q,fast,slow in [(True,Q(104,100),Q(5,10000)),(False,Q(4,10000),Q(104,100))]:
        xs,ys = ell*row*fast,ell*row*slow
        assert gain_x*xs*gap+gain*(int(is_q)+2*(T+dx)*xs+ys) < fast
        assert ((xs/den**2+lam*gain_x*xs+int(not is_q)*gain)*(1+radius**2*height)
                +drive*radius**2*(int(is_q)+ys)) < slow
    slope = 2*(T+dx)+Q(14,10000)
    xs,ys = ell*row*Q(104,100),ell*row*Q(5,10000)
    fq_err = gain-1+gain_x*xs*gap+gain*(2*(T+dx)*xs+ys)
    assert 2*dx+Q(14,10000)+slope*fq_err+Q(5,10000) < Q(9,10)
    assert slope*Q(104,100)+Q(5,10000) < 40
    xs,ys = ell*row*Q(4,10000),ell*row*Q(104,100)
    assert ((gain-1)+gain*radius**2*height+(1/den**2+lam*gain_x)*xs*(1+radius**2*height)
            +drive*radius**2*ys+slope*Q(4,10000)) < Q(1,20)
    U = arb(u)-arb(B)*box(rmin,rmax)*box("-16.2","16.2")
    shape = (1-U)*(Q(1,5)+U)/U
    w = box(".2248",".2252")
    cb = u/(B**2*G)
    assert arb(".43") < cb*shape*w < arb(".57")
    assert B*rmax*cb*(abs(-1-Q(1,5)/U**2)*abs(w)+abs(shape)*10) < arb(".04")
    assert Q(7,100)+Q(22,1000) < Q(20,100)
    assert Q(4,100)+Q(14,10000) < Q(5,100)
    assert (2-gain)*(Q(43,100)-2*T*dx-dx**2-dy) > Q(38,100)
    assert gain*(Q(57,100)+2*T*dx+dx**2+dy) < Q(64,100)
    base_rate = Q(8,9)*rmax/u*(Q(30,100)+10*Q(11,10))
    assert base_rate < Q(6,100)
    ell_real = rmax/10
    assert 1-(2*T+1)*ell_real > Q(9,10)
    assert (Q(9,10)+base_rate/(1-ell_real*base_rate)) < Q(12,10)
    assert Q(9,10)+Q(5,100)*Q(104,100) < Q(12,10)
    assert Q(1,20)+Q(5,100)*Q(4,10000) < Q(1,10)
    residual = 512*(rb/R)**45+2*rb*d
    assert residual < Q(1,10**54)
    # Cauchy in X (radius .2), r (.1r), h (.05). Differentiate ell as well.
    assert max(5, Q(1,2)+5*Q(11,10), 1+2*Q(15,10))*residual < Q(1,10**53)
    assert 40*max(5, Q(1,2)+5*Q(11,10), 1+2*Q(15,10)) < 500
    assert max(Q(1,2)+5*Q(11,10), 1+2*Q(15,10)) < 10


def weight_bounds():
    def product_bound(start,end):
        a,b = arb(start),arb(end)
        return (-(a*a-b*b)/arb(".64")+arb("1.2")*(a-b)/arb(".38")).exp()
    ell = arb(rmax)/10
    assert ell*arb(".64") < arb(".01")
    assert 1/arb(".64")-2*ell > 1
    assert (arb(".64")*(arb("1.2")/arb(".38"))**2/4).exp() < 5
    assert 5*arb("16.01")/arb(".38") < 220
    for start,limit in [(16,"1e-140"),(10,"1e-50")]:
        assert max(product_bound(start,1),product_bound(start,2)) < arb(limit)
    assert arb(".9")*rmin*d > 512*(rmax/R)**45+arb("1e-140")
    val = max(product_bound(16,0),product_bound(16,"13.1"))+220*arb("1e-54")
    assert val < arb("1e-50")
    slope = (arb(".05")*max(product_bound(13,0),product_bound(13,"10.1"))
             +440*(arb("1e-53")+500*arb("1e-50")))
    assert slope < arb("1e-41")
    force = arb("1e-53")+500*arb("1e-50")+10*arb("1e-41")
    assert force < arb("2e-40")
    inlet = arb("1e8")*arb("1e-50")
    assert (force+inlet)/(arb(".9")*rmin-inlet) < arb("1e-36")
    print("Both fixed-target log derivatives of the true root error < 1e-36.")
    print("Value error < 1e-52; inner height/slope sources bounded on both wings.")


if __name__ == "__main__":
    graph, attack = solve(44)
    coefficient_disks(graph,attack)
    stages()
    weight_bounds()
