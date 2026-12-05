"""Real enclosures at the physical source switch and on the inward physical arcs."""
from arithmetic import initialize
initialize()
from itertools import product
from math import factorial
from stages import (Jet, Q, arb, box, sym, u, b, a0, w0, W, K, SLOW, PARAM,
                    inverse, dot, weights, physical_step)
from circle import cutoff
from inner import t0, delta0


def cells(a, b, n):
    a, b = Q(a), Q(b)
    return [box(a+(b-a)*i/n, a+(b-a)*(i+1)/n) for i in range(n)]


def flow_rates(j,xi,z,chi,dc):
    U=u-j*W*xi
    a=a0+SLOW*PARAM
    f=(1-U)*(b+U)
    q=U/(b+U)
    q1=b/(b+U)**2
    P=a*q
    c=j*(P-arb(".9"))*f/a
    d=2*W*xi*q+j*SLOW*(P-arb(".9"))
    cx=-W*(q1*f+(P-arb(".9"))*2*(u-U)/a)
    dx=2*W*q-2*j*W**2*xi*q1-SLOW*W*a*q1
    A=chi*P*z/W+(1-chi)*arb(".35")
    Ax=dc*(P*z/W-arb(".35"))-j*chi*a*q1*z
    C=chi*(c+d*z)-(1-chi)*(z-arb(".15"))/2
    Cx=dc*(c+d*z+(z-arb(".15"))/2)+chi*(cx+dx*z)
    return A,Ax,chi*P/W,C,Cx,chi*d-(1-chi)/2


def flow_circle():
    spans=[(-63,-57,1),(-57,-8,0),(-8,-6,-1)]
    heights=cells(Q(4,100),Q(40,100),12)
    for j in (-1,1):
        for a,b,mode in spans:
            for i,xi in enumerate(cells(Q(a,100),Q(b,100),100)):
                chi,ds=cutoff(i,100) if mode else (arb(1),arb(0))
                if mode<0:
                    chi=1-chi
                dc=mode*ds*100/(b-a)
                for z,sign in [(arb(".04"),1),(arb(".40"),-1)]:
                    assert sign*flow_rates(j,xi,z,chi,dc)[3]>arb(".0001")
                for z in heights:
                    A,Ax,Az,_,Cx,Cz=flow_rates(j,xi,z,chi,dc)
                    assert arb(".02")<A<2 and Cz+500*SLOW*abs(Az)<-arb(".01")
                    base=SLOW*(abs(Ax)+500*abs(Az))
                    assert base<arb(".004") and abs(Cx)+500*(Cz+base)<-1
    print("Original completed flow strip and tangent cone on the extended slow interval.")


def stability():
    # Every admitted table is inside the entrywise real enclosure used by table(j).
    assert 2*(abs(t0)+abs(delta0))+Q(4,10**64)<Q(1,2**26)
    assert 2*(Q(1,2**3800)+Q(1,2**7612))<Q(1,2**26)
    for i in range(256):
        y = box(Q(-256+i,256), Q(-255+i,256))
        expmean = sum(y**n/factorial(n+1) for n in range(13))+sym(Q(1,factorial(14)))
        for j in (-1,1):
            inv = inverse(j,Jet(y))
            beta = dot(weights,[sum(row).v for row in inv])
            assert abs(beta-expmean)<arb(".01")
            assert beta>arb(".6") and 1+y*beta>arb(".34")
    print("Both RK resolvents compared with the exact frozen flow on -1 <= y <= 0.")


def active_switch():
    phases=cells(Q(-546,1000),Q(-86,1000),46)
    heights=cells(Q(4,100),Q(40,100),6)
    times=cells(0,K,8)
    count=0
    for j,xi,z,k in product((-1,1),phases,heights,times):
        U=u-j*W*xi
        a=a0+SLOW*PARAM
        f=(1-U)*(b+U)
        d=f/(a*U)
        du=(-1-b/U**2)/a
        win=z/d
        flow_ax=flow_rates(j,xi,z,arb(1),arb(0))
        af,afx,afz,cf,cfx,cfz=flow_ax
        assert 0<af<2 and abs(afx)<2 and abs(afz)<3 and abs(cfx)<1
        assert -arb(".35")<cfz<-arb(".039")
        A,D,R,_=physical_step(j,U,win-w0,k)
        UU,v,pp=Jet(U,x=1),Jet(win-w0,w=1),Jet(PARAM,p=1)
        aa=a0+SLOW*pp
        target=UU+j*SLOW*k*A
        dnew=(1-target)*(b+target)/(aa*target)
        divided=(-1-b/(UU*target))/aa
        Xrate=-A/W
        Zrate=j*(dnew*(D*v+SLOW*R)+SLOW*A*(w0+v)*divided)

        def chart(rate):
            return (-j*W*(rate.x-rate.w*win*du/d),rate.w/d,
                    rate.p+rate.w*win*SLOW/a)

        zx,zz,zp=chart(Zrate)
        xx,xz,xp=chart(Xrate)
        assert -arb(".38")<zz<-arb(".026"), ("Zz",j,xi,z,k,zz)
        assert abs(zx)<4 and abs(xx)<8 and abs(xz)<6, ("partials",j,xi,z,k,zx,xx,xz)
        assert abs(zp)<1 and abs(xp)<1
        assert Xrate.v>arb(".01") and Xrate.v<arb("2.5"), ("base",j,xi,z,k,Xrate.v)
        assert abs(R.v)<25 and abs(A.v)<1
        error=SLOW*(abs(dnew.v*R.v)+abs(A.v*divided.v)*(abs(win)+k*abs(D.v*v.v)))
        assert error<arb(".0004") and j*D.v < -arb(".025")
        assert arb(".08")<d*w0<arb(".32") and abs(z-d*w0)<arb(".35")
        assert abs(2*W*xi*(U/(U+b)))<arb(".35")
        count+=1
    assert count == 2*46*6*8 == 4416
    print(count, "switched physical boxes; strict inward faces and scalar Jacobians.")


def inward():
    times=cells(0,K,16)
    for j in (-1,1):
        for k in times:
            _,_,center,_=physical_step(j,u,arb(0),k)
            assert abs(center.v)<arb(".0048")
        for i,dist in enumerate(cells(0,Q(21,100),105)):
            U=u+j*dist
            for k in times:
                A,D,R,beta=physical_step(j,U,sym(".001"),k)
                assert arb(".60")<2*U/(b+U)*beta.v<arb("1.7")
                assert -arb(".19")<A.v<-arb(".08")
                assert abs(A.x)<arb(".30") and abs(A.w)<arb("1.1") and abs(A.p)<arb("3e-6")
                assert abs(D.x)<arb("2.7") and abs(R.x)<4 and abs(R.w)<5
                assert arb(".05")<R.p<1, ("attack",j,dist,k,R.p)
                if i==0:
                    assert abs(A.v)>arb(".13")
    print("Scalar drift, normal multiplier, spatial slope and attack source on both inward arcs.")


def margins():
    eta=SLOW
    # Lipschitz constants for the preconditioned stage iteration in the max norm.
    # dd, dQ, dq, dG are changes per unit input variation, divided by eta.
    row=arb("1.001")
    dd=row
    dQ=arb(".2")/arb(".38")**2*K*dd
    dq=eta*dQ
    dG=((arb("1.35")*dQ+arb(".287")*dq)*arb(".37")
        +arb("1.36")*dq*(1+K*2)+K*row)
    dF=(dQ*3*arb("2.1")+K*arb(".43")*row*(11+1024*eta*dQ)
        +dq*(K*row*1024+K**2*9)+arb(".8")*(K*row*dG+6*K**2*dd))
    assert max(dG,3*dF)<300 and 300*eta<arb(".001")

    # Short-time variational inequalities on the support of psi, valid through 5/2.
    assert eta*K*(2+3*K)<arb(".0001")
    assert arb("1.001")*(2+3*K)<10
    assert 3*(1+4*eta*K*K)/(1-2*eta*K)<4
    assert arb(".039")/(1+arb(".039")*K)-2*eta*K>arb(".033")
    assert (-arb(".35")*K).exp()-2*eta*K*K>arb(".4")
    assert (arb(".0004")+arb(".35")**2*arb(".01")+6*eta)*200<arb(".34")
    assert arb(".025")*arb(".04")>arb(".0004")
    base_loss=(510+500*6)*eta
    assert base_loss<arb(".007") and arb("4.4")+500*base_loss<500*arb(".026")
    assert 1-K*(arb(".38")+500*6*eta)>0
    assert arb(".026")-500*6*eta>arb(".02")
    assert arb(".01")/(1+arb(".01")*K)>arb(".009")
    assert (1+500*eta)/arb(".009")<200
    umin,umax=u-arb(".481")*W,u+arb(".481")*W
    lower_chart=(1-umax)*(b+umax)/((a0+eta*PARAM)*umax)
    upper_der=(1+b/umin**2)/(a0+eta*PARAM)
    assert 500/(W*lower_chart)+arb(".4")*upper_der/lower_chart**2<4000
    assert (200+arb(".4")*eta)/lower_chart<4000

    # Raw platform, then the .001 and 28*eta tubes for v.
    assert arb(".08")*W-2*K*eta>arb(".029")
    assert arb(".60")*(arb(".4")*W-K*eta)>arb(".09")
    assert 2*(-arb(".09")*arb(".029")/eta).exp()+25*eta/arb(".09")<arb(".001")
    assert arb(".60")*(arb(".34")*W-K*eta)>arb(".076")
    assert arb(".06")*W-2*K*eta>arb(".02")
    assert arb(".0048")+4*arb(".153")+5*arb(".001")<arb(".63")
    assert arb(".001")*(-arb(".076")*arb(".02")/eta).exp()+arb(".63")*eta/arb(".076")<28*eta
    assert 28*arb(".60")>4+(arb(".0048")+5*arb(".001"))/arb(".001")
    scaled_time=arb(".001001")/arb(".13")+2*K*eta
    T=arb(".001001")/(arb(".13")*eta)+2*K
    overshoot=arb(".19")*K*eta
    assert overshoot<arb(".000001")
    assert 28*eta+scaled_time*(arb(".0048")+4*arb(".001001")+5*arb(".001"))<arb(".0002")

    # Positive base, reset slope from its circle bound, then continue it to the fold.
    damping=arb(".60")*(arb(".29")*W-overshoot)
    denom=eta*(arb(".30")+4000*arb("1.1"))
    assert 1-K*denom>arb(".97") and damping-5*eta-denom>arb(".055")
    assert (arb(".05")*W/arb(".19")-2*K*eta)>arb(".012")
    forcing=arb("2.7")*28+4
    assert 4000*(-arb(".055")*arb(".012")/eta).exp()+2*forcing*eta/arb(".055")<arb(".4")
    assert forcing*eta<arb(".4")*(arb(".6")*arb(".001")-eta*(5+arb(".30")+arb(".4")*arb("1.1")))
    denom_end=eta*(arb(".30")+10*arb("1.1"))
    assert 1/(1-K*denom_end)<arb("1.001")
    assert (5+arb(".30")+10*arb("1.1"))/(1-K*denom_end)<18
    end=(arb(".4")+arb("1.001")*T*(arb("2.7")*arb(".0002")+4*eta))*(18*scaled_time).exp()
    assert end<10
    assert arb(".34")-K*eta*(5+4000*arb("1.1"))>0
    assert arb(".05")-4000*arb("3e-6")>arb(".03")
    assert 4000*(-arb(".055")*arb(".012")/eta).exp()<arb(".001")*eta/64
    print("Resolvent contraction, switched cone, actual capture and signed attack margins pass.")


if __name__=="__main__":
    margins()
    flow_circle()
    stability()
    active_switch()
    inward()
