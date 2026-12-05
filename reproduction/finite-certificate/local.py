"""Outward enclosures of the physical implicit RK step, including its divided slow drift."""
from arithmetic import initialize
initialize()
from flint import arb, ctx, fmpq as Q

u,b,W,m,a0,w0 = map(arb, (".4",".2",".38",".9","1.35",".225"))
weights = (Q(1,4),Q(1,2),Q(1,4))
base = ((2,-2,0),(13,12,-1),(12,26,10))
eta0 = Q(1,2**19)


def box(lo,hi):
    return arb(lo).union(arb(hi))


def sym(rad):
    return box(-arb(rad),arb(rad))


class Jet:
    """Value and first partials at fixed U, excess w, and scaled attack p."""
    __slots__ = ("v","x","w","p")

    def __init__(self,v,x=0,w=0,p=0):
        self.v,self.x,self.w,self.p = v,x,w,p

    def __add__(self,y):
        if isinstance(y,Jet):
            return Jet(self.v+y.v,self.x+y.x,self.w+y.w,self.p+y.p)
        return Jet(self.v+y,self.x,self.w,self.p)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v,-self.x,-self.w,-self.p)

    def __sub__(self,y):
        return self+(-y)

    def __rsub__(self,y):
        return (-self)+y

    def __mul__(self,y):
        if isinstance(y,Jet):
            return Jet(self.v*y.v,self.x*y.v+self.v*y.x,self.w*y.v+self.v*y.w,
                       self.p*y.v+self.v*y.p)
        return Jet(self.v*y,self.x*y,self.w*y,self.p*y)

    __rmul__ = __mul__

    def inv(self):
        f=arb(1)/self.v
        d=-f*f
        return Jet(f,d*self.x,d*self.w,d*self.p)

    def __truediv__(self,y):
        return self*(y.inv() if isinstance(y,Jet) else arb(1)/y)

    def __rtruediv__(self,y):
        return self.inv()*y


KMAX = Q(1,8)
SLOW = box(eta0*Q(99,100)**2,eta0*Q(101,100)**2)
PARAM = box(".2835",".2861")
TABLE_ERR = sym(Q(1,2**26))


def table(j):
    rows = [[arb(Q(c,48))+TABLE_ERR for c in row] for row in base]
    if j<0:
        rows=[[arb(w)-a for w,a in zip(weights,row)] for row in rows]
    return rows, ((0,Q(1,2),1) if j>0 else (1,Q(1,2),0))


def dot(row,values):
    return sum((v*x for v,x in zip(values,row)),0)


def step(j,Ubox,vbox,k=box(0,KMAX),eta=SLOW,p=PARAM):
    U,v,p = Jet(Ubox,x=1),Jet(vbox,w=1),Jet(p,p=1)
    tab,c = table(j)
    w=v+w0
    den=U+b
    f=(1-U)*den
    q=U/den
    f1=2*(u-U)
    M=f/U*w
    l=(U-1)*w0
    g=l*f1
    a=a0+p*eta
    h=j*k
    # fV is the frozen affine response to v. Frozen normal speed is g.
    def uniform(value,der):
        z=sym(der)
        return Jet(sym(value),z,z,z)
    fv=[uniform(2,10)]*3
    for n in range(6):
        fv=[U-1+q*f1*h*dot(row,fv) for row in tab]
        if n==0:
            assert all(abs(s.v)<2 and abs(s.x)<10 and abs(s.w)<10 and abs(s.p)<10 for s in fv)
    F0=[l+v*V for V in fv]
    d0=[dot(row,F0) for row in tab]
    # The divided stage correction has no subtraction followed by 1/eta.
    F=[uniform(16,128)]*3
    G=[uniform(16,128)]*3
    for n in range(6):
        newF,newG=[],[]
        for i,row in enumerate(tab):
            d1,s1=dot(row,F),dot(row,G)
            d=d0[i]+eta*d1
            s=c[i]*g+eta*s1
            Ustage=U+eta*h*d
            qi=Ustage/(Ustage+b)
            Q1=h*b*d/(den*(Ustage+b))
            newF.append(Q1*F0[i]/q+qi*(h*(f1*d1-s1)-k*k*d*d))
            newG.append((a0*Q1+p*qi)*f+(a*qi-m)*(M+h*s))
        F,G = newF,newG
        if n==0:
            assert all(abs(v0.v)<16 and all(abs(y)<128 for y in (v0.x,v0.w,v0.p)) for v0 in F+G)
    fvbar=dot(weights,fv)
    A=l+v*fvbar+eta*dot(weights,F)
    Uout=U+eta*h*A
    fout=(1-Uout)*(b+Uout)
    B0=-U/f*f1*fvbar
    B1=Uout/fout*(dot(weights,G)-f1*dot(weights,F)+h*A*A)
    B1+=A*w*(f/U-f1+h*eta*A)/fout
    B1-=f1*fvbar*v*h*A*(f-U*f1+U*h*eta*A)/(f*fout)
    return A,B0,B1
