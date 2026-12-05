"""Real normal transfer, Cauchy radii and margins for its differentiated comparison."""
from arithmetic import initialize
initialize()
from flint import arb, fmpq as Q
from math import comb

from inner import one,zero,X,r0,eta0,u,conv
from local import box, SLOW as eta, w0

B,G,s=Q(3,5),Q(9,20),Q(2,3)
rhi=r0*Q(101,100)
rlo=r0*Q(99,100)


def flow_match(S,L):
    nmax=len(S)-1
    import flow
    w,p=flow.trial(22)
    scalar=s*u/G**2
    # Expand the independent Laurent trial in r at fixed inner X.
    # Each term at r^(2n+d) contains exactly X^d.
    graph=[zero for i in S]
    graph[0]=X**2
    for n,poly in enumerate(w):
        terms={}
        for power,c in enumerate(poly):
            for i,weight in [(power,1-Q(1,5)),(power+1,Q(1,5)),(power-1,-1)]:
                terms[i]=terms.get(i,0)+weight*c
        for d in range(nmax-2*n+1):
            total=Q(0)
            for i,c in terms.items():
                if i>0:
                    coef=comb(i+d-1,d)
                elif i==0:
                    coef=int(d==0)
                else:
                    coef=1 if d==0 else -1 if d==1 else 0
                total+=c*u**(-i)*coef
            graph[2*n+d]-=u/(B**2*G)*Q(8,9)**n*(B/u)**d*total*X**d
    for n in range(nmax+1):
        assert graph[n]==S[n].subs({"h":0})
        ref=scalar*Q(8,9)**(n//2)*p[n//2][0] if n%2 else 0
        assert L[n].subs({"h":0})==ref*one
        assert all(j!=1 for _,j in S[n].to_dict())
    assert 1/(u-B*Q(33,2)/48)<Q(11,2)
    assert sum(flow.norm(poly,Q(11,2))*(Q(8,9)/48**2)**n for n,poly in enumerate(w))<Q(1,4)
    assert 8*(48*rhi)**(nmax+1)/(1-48*rhi)<Q(1,10**49)
    print("Independent physical Laurent flow graph agrees through radius degree",nmax)


def fitted_jet(S,L):
    # On an exactly fitted self-adjoint table the local h^2 correction
    # is r^2 S'' F1^2/48, evaluated on the flow graph.
    S0=[v.subs({"h":0}) for v in S]
    gap=[X**2-S0[0]]+[-v for v in S0[1:]]
    gain=[one]+[-X**n/2 for n in range(1,len(S))]
    fast=[conv(gain,gap,n) for n in range(len(S))]
    f2=[conv(fast,fast,n) for n in range(len(S))]
    curve=[v.derivative(0).derivative(0) for v in S0]
    for n,poly in enumerate(S):
        H2=poly.derivative(1).derivative(1).subs({"h":0})/2
        assert H2==(conv(curve,f2,n-2)/48 if n>=2 else zero)
        assert all(j%2==0 for _,j in poly.to_dict())
        assert all(j==0 or (j>=4 and j%2==0) for _,j in L[n].to_dict())
    print("Local second graph response and self-adjoint parity verified at every radius degree.")

def core_geometry():
    # Complex tube for the stage variables about (X,S(X)) on the radius circle.
    H,R,T=Q(3,50),Q(1,32),Q(33,2)
    ell=H*R
    dx,dy=Q(1,40),Q(18,100)
    den=1-R*(T+dx)
    gain=1+R*(T+dx)/(2*den)
    A1=R/(2*den**2)
    gap=Q(1,2)+Q(3,2)+2*T*dx+dx**2+dy
    Y=T**2+2+dy
    drive=(T+dx)/den+Q(1,10)*gain
    F,g=gap*gain,drive*(1+R**2*Y)
    tn=Q(1001,1000)
    assert ell*tn*F<dx and ell*tn*g<dy
    assert ell*tn*max(A1*gap+gain*(2*(T+dx)+1),
                      (1/den**2+Q(1,10)*A1)*(1+R**2*Y)+R**2*drive)<Q(1,8)
    assert g+F*(2*(T+dx)+Q(1,2))<512
    # Smaller tube: complex X,h at the actual real r; |v=Y-S| <=1/4.
    ell=H*rhi
    dx,dy=Q(1,8000),Q(1,500)
    den=1-rhi*(T+dx)
    gain=1+rhi*(T+dx)/(2*den)
    A1=rhi/(2*den**2)
    gap=Q(1,2)+Q(21,1000)+Q(1,4)+2*T*dx+dx**2+dy
    Y=T**2+1+dy
    drive=(T+dx)/den+Q(1,10)*gain
    assert ell*tn*gain*gap<dx and ell*tn*drive*(1+rhi**2*Y)<dy
    # On the .01 disks in the two table coordinates the row norm can reach 1.1.
    wide=Q(11,10)
    assert ell*wide*gain*gap<dx and ell*wide*drive*(1+rhi**2*Y)<dy
    assert ell*wide*max(A1*gap+gain*(2*(T+dx)+1),
                        (1/den**2+A1/10)*(1+rhi**2*Y)+rhi**2*drive)<Q(1,8)
    assert drive*(1+rhi**2*Y)+34*gain*gap<512
    # F_Q,G_Q and F_Lambda,G_Lambda differentiated at fixed physical input.
    for is_Q,fbound,gbound in [(True,Q(102,100),Q(2,10000)),(False,Q(2,10000),Q(103,100))]:
        xder,yder=ell*tn*fbound,ell*tn*gbound
        assert A1*xder*gap+gain*(int(is_Q)+2*(T+dx)*xder+yder)<fbound
        assert ((xder/den**2+Q(1,10)*A1*xder+int(not is_Q)*gain)*(1+rhi**2*Y)
                +drive*rhi**2*(int(is_Q)+yder))<gbound
    assert Q(103,100)+34*Q(2,10000)<2
    assert Q(2,10000)+34*Q(102,100)<40
    # Error from -1 in the signed unit residual's Lambda derivative.
    xl,yl=ell*tn*Q(2,10000),ell*tn*Q(103,100)
    assert ((gain-1)+gain*rhi**2*Y+(1/den**2+Q(1,10)*A1)*xl*(1+rhi**2*Y)
            +drive*rhi**2*yl+34*Q(2,10000)) < Q(1,20)
    # Whole vertical secants between the actual and trial height.
    U=arb(u)-arb(B)*box(rlo,rhi)*box(-Q(161,10),Q(161,10))
    w=arb(w0)+box("-.00024",".00024")
    pref=arb(u/(B**2*G))
    shape=(1-U)*(Q(1,5)+U)/U
    Qreal=pref*shape*w
    assert arb(".43")<Qreal<arb(".57")
    assert rhi*B*pref*(abs(-1-Q(1,5)/U**2)*abs(w)+abs(shape)*12)<arb(".04")
    errQ=Q(2,10000)+2*dx+Q(14,10000)
    normal_err=(gain-1)+A1*ell*tn*Q(102,100)*gap+gain*ell*tn*(2*(T+dx)*Q(102,100)+Q(2,10000))
    assert errQ+(2*T+2*dx+Q(14,10000))*normal_err<Q(6,10)
    assert (1-(gain-1))*(Q(43,100)-2*T*dx-dx**2-dy)>Q(40,100)
    assert gain*(Q(57,100)+2*T*dx+dx**2+dy)<Q(62,100)
    assert eta*(arb(".24")+arb(".86")*12)/(u*rlo)<arb(".04")
    assert (arb(".62")).exp()<2
    assert (-arb(16)**2/arb(".62")+32).exp()<arb("1e-164")
    print("Original stages and vertical secants: .40 < inward speed < .62; full entry weight < 1e-164.")


def budgets():
    eps=arb("1e-52")
    assert 1024*(rhi*32)**45 < Q(1,10**56)
    assert (arb("1e-56")+2*arb(rhi)*eps)*25 < arb("1e-53")
    assert (eps+arb("2e-52")) < arb("1e-29")*arb("1e-12")
    # Error in log-step derivative at trial offset held fixed, then signed division.
    T=42
    source,entry=arb("1e-53"),arb("1e16")
    cost=(1+2*1000*T)**2
    derivative=10*cost*(2*T*source+arb("1e-164")*entry)
    assert derivative/arb("1e-9")<arb("1e-30")
    # Small-k recentered trial. The actual incoming graph discrepancy carries k^2.
    assert (arb("2e-49") + arb(".05")*arb("1e-53"))*arb(5).exp()<arb("1e-46")
    assert arb("1e-41")/arb(".06")**2<arb("1e-38")
    assert arb("1e-35")/arb(".06")**4<arb("1e-28")
    for moment in (2,3):
        assert 512/(arb(".009")*arb(".06")**moment)<2**40
    for order in (3,4,5):
        cauchy=arb(2)**24*(2**12)**order
        if order!=5:
            cauchy/=arb(".009")
        assert cauchy<2**90
    unit=arb(r0**6*(s/G)*(u/G)**4*Q(2539107,104857600000))
    for bound in [unit*Q(1,32)**2/32,unit*Q(9,10)*Q(1,2**18)**2]:
        force=arb(rlo)*bound*arb(".93")-arb("1e-38")*arb(u)**2
        assert force>0 and force/100>arb("1e-164")*10**16
    # Bridge the original flow endpoint upper step to the ordinary window.
    t,delta=arb(2)**-3800,arb(2)**-7612
    lowest=arb(2)**-3550
    history=arb(2)**24*(-arb(".012")/eta).exp()/lowest**2
    detune=delta/lowest**2+t/lowest
    relative_source=arb("1e-28")*arb(u)**4+arb(2)**40*detune
    strength=arb(rlo)*unit*arb(".9")*arb(".93")-relative_source
    assert strength>0
    assert arb("1e-164")*(history+arb(2)**120*(1+detune))<strength/100
    wide_box_history = arb("1e-164")*2**24*(-arb(".012")*2**16).exp()/lowest**2
    assert wide_box_history > arb(2)**5000
    assert (arb(2)**128*(-arb(".131")/eta).exp()
            < arb(eta0)**2*arb(Q(99,100))**4*abs(arb(Q(-1161,104857600)*eta0**2/16))/64)
    print("Signed comparison and fixed-target derivative budgets pass.")


if __name__=="__main__":
    core_geometry()
    budgets()
