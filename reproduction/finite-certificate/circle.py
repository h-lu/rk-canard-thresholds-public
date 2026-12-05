"""The actual source-switched circle: flow cone on chi, interval RK Jacobian on supp psi."""
from arithmetic import initialize
initialize()
from local import Jet, Q, arb, box, sym, u,b,W,m,a0,w0, SLOW as E, PARAM as p, KMAX, step

def cutoff(i,n):
    if i>=n//2:
        z,d=cutoff(n-1-i,n)
        return 1-z,d
    x=box(Q(i,n),Q(i+1,n))
    if i<=1:
        top=Q(i+1,n)
        # e^(-1/t+1/(1-t)) <= e^2 e^(-1/t), x^-2 e^(-1/x) increasing
        d=(arb(2)-1/arb(top)).exp()
        return box(0,d),box(0,d*(1/top**2+4))
    z=1/(1+(1/x-1/(1-x)).exp())
    der=z*(1-z)*(1/x**2+1/(1-x)**2)
    assert der < 3
    return z,der


def flow_rates(j,xi,z,chi,der):
    U=u-j*W*xi
    a=a0+E*p
    f=(1-U)*(b+U)
    f1=2*(u-U)
    q=U/(b+U)
    q1=b/(b+U)**2
    P=a*q
    c=j*(P-m)*f/a
    d=2*W*xi*q+j*E*(P-m)
    cx=-W*(q1*f+(P-m)*f1/a)
    dx=2*W*q-j*2*W**2*xi*q1-E*W*a*q1
    local=c+d*z
    A=chi*P*z/W+(1-chi)*arb(".35")
    Ax=der*(P*z/W-arb(".35"))-chi*j*a*q1*z
    Az=chi*P/W
    C=chi*local-(1-chi)*(z-arb(".15"))/2
    Cx=der*(local+(z-arb(".15"))/2)+chi*(cx+dx*z)
    Cz=chi*d-(1-chi)/2
    return A,Ax,Az,C,Cx,Cz


def flow_circle():
    faces=[arb(".04"),arb(".40")]
    strips=[box(Q(4+3*i,100),Q(7+3*i,100)) for i in range(12)]
    for j in (-1,1):
        for start,end,mode in [(Q(-63,100),Q(-57,100),1),(Q(-57,100),Q(-8,100),0),
                               (Q(-8,100),Q(-6,100),-1)]:
            for i in range(100):
                xi=arb(start)+(end-start)*box(Q(i,100),Q(i+1,100))
                chi,ds=cutoff(i,100) if mode else (arb(1),arb(0))
                if mode<0:
                    chi=1-chi
                ds=mode*ds/(end-start)
                for n,z in enumerate(faces+strips):
                    A,Ax,Az,C,Cx,Cz=flow_rates(j,xi,z,chi,ds)
                    if n<2:
                        assert (C if n==0 else -C)>arb(".0001")
                        continue
                    # Inward signs of the projective slope ODE at +/-500.
                    assert A>arb(".02") and A<2
                    assert abs(Ax)<300 and abs(Az)<3 and abs(Cx)<200
                    assert -arb(".51")<Cz<-arb(".019") and abs(C)<arb(".2")
                    assert Cz+500*E*abs(Az) < -arb(".01")
                    assert abs(Cx)+500*Cz+500*E*(abs(Ax)+500*abs(Az)) < -1
                    assert E*(abs(Ax)+500*abs(Az)) < arb(".004")
    print("Source-completed flow: actual strip, slope 500 and fixed-target contraction.")


def active_switch():
    # Full psi support with room for one local flow step.
    for j in (-1,1):
        for i in range(46):
            xi=box(Q(-546+i*10,1000),Q(-536+i*10,1000))
            U=u-j*W*xi
            a=a0+E*p
            f=(1-U)*(b+U)
            d=f/(a*U)
            du=(-1-b/U**2)/a
            for iz in range(8):
                z=box(Q(4,100)+Q(iz,8)*Q(36,100),Q(4,100)+Q(iz+1,8)*Q(36,100))
                win=z/d
                A,Ax,Az,C,Cx,Cz=flow_rates(j,xi,z,arb(1),arb(0))
                assert abs(C)<arb(".13") and abs(Cz)<arb(".35") and Cz < -arb(".039")
                assert abs(Cx)<1 and 0<Az<3 and abs(Ax)<2 and 0<A<2
                Ac,B0,B1=step(j,U,win-w0)
                UU,v,pp=Jet(U,x=1),Jet(win-w0,w=1),Jet(p,p=1)
                aa=a0+E*pp
                B=B0*v+E*B1
                Uk=UU+j*E*box(0,KMAX)*Ac
                dnew=(1-Uk)*(b+Uk)/(aa*Uk)
                divided=(-1-b/(UU*Uk))/aa
                Zrate=j*(dnew*B+E*Ac*(w0+v)*divided)
                Xrate=-Ac/W
                def chart(rate):
                    return (-j*W*(rate.x-rate.w*win*du/d),rate.w/d,rate.p+rate.w*win*E/a)
                zx,zz,zp=chart(Zrate)
                xx,xz,xp=chart(Xrate)
                assert zz < -arb(".034") and zz > -arb(".38")
                assert abs(zx)<2 and abs(xx)<4 and abs(xz)<4
                assert Xrate.v>arb(".02") and Xrate.v<2 and abs(zp)<1 and abs(xp)<1
                # Compare the frozen multiplier with the identity-slope limit
                # without subtracting two copies of the input z.
                q=U/(b+U)
                rate=(2*W*xi*q)
                assert abs(rate)<arb(".35") and abs(z-d*w0)<arb(".35")
                assert abs(B1.v)<8 and abs(Ac.v)<1 and abs(B.v)<2
                assert abs(divided.v)<8 and arb(".35")<dnew.v<3
                if iz in (0,7):
                    # The real boundary value can be checked with no interval in z.
                    face=arb(".04") if iz==0 else arb(".40")
                    Aface,Dface,Rface=step(j,U,face/d-w0)
                    vo=face/d-w0
                    term=j*(Dface.v*vo+E*Rface.v)
                    # At w0 the correction due to the moving conversion is O(eta).
                    assert (term if iz==0 else -term)>arb(".0003")
    print("Source-switched local RK and its exact adjoint: both faces, positive base and Jacobians.")


if __name__=="__main__":
    flow_circle()
    active_switch()
