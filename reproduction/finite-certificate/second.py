"""Outward bounds for the real two-jet of the implicit threshold at a fixed target."""
from arithmetic import initialize
initialize()
from flint import arb, fmpq as Q
from inlet import rmin, rmax, kmax

R, S = Q(1,10**4), Q(1,10**6)       # scaled X and log k directions
lmax = rmax*Q(2,5)*kmax
delta = Q(2,10**54)                  # actual |L_h-L_m| on the contact block
base_residual = Q(1,10**56)          # normalized by the REAL step length
divisor = Q(1,10**4)                 # physical-section splitting in the L coordinate


def K(s,t,c):
    s,t,c = map(arb,(s,t,c))
    return (-(s*s-t*t)/arb(".64")+c*(s-t)/arb(".38")).exp()


def cap(s,t):
    return max(K(s,t,"1.2"),K(s,0,"1.2"))


def exact_chain_rules():
    # Invert the moving bottom to second order on a prescribed straight
    # target ray. All jets below are independent symbols.
    from sympy import diff, expand, Function, log, simplify, symbols
    t,x1,x2,v1,v2,Ix = symbols("t x1 x2 v1 v2 Ix")
    gx,gv,zx,zv,g1,z1,g2,z2 = symbols("gx gv zx zv g1 z1 g2 z2")
    # g1,z1 contain the explicit first parameter increment; g2,z2 are
    # the free Hessians on the full first tangent, including v1.
    x = x1*t+x2*t**2/2
    v = v1*t+(v2+Ix*x2)*t**2/2
    bottom = gx*x+gv*v+g1*t+g2*t**2/2
    height = zx*x+zv*v+z1*t+z2*t**2/2
    preimage_acc = -(g2+gv*v2)/(gx+gv*Ix)
    assert simplify(diff(bottom,t,2).subs(x2,preimage_acc)) == 0
    slope = (zx+zv*Ix)/(gx+gv*Ix)
    actual = diff(height,t,2).subs(x2,preimage_acc)
    assert simplify(actual-((zv-slope*gv)*v2+z2-slope*g2)) == 0
    z = symbols("z", positive=True)
    V = Function("V")(t)
    ordinary = z**4*diff(V.subs(t,log(z))/z**2,z,2)
    assert expand(ordinary-(diff(V,t,2)-5*diff(V,t)+6*V).subs(t,log(z))) == 0
    print("Exact moving-target and logarithmic normalization identities pass.")


def residual_and_divisor():
    formal = 512*(32*rmax)**45
    assert formal+Q(1,10**140) < Q(9,10)*rmin*delta
    # Fixed r; the large complex r circle works at every allowed h,X.
    assert Q(1,80)+rmax*(delta+Q(1,4*10**36)) < Q(13,1000)
    assert (formal+2*rmax*delta)*arb(".25").exp() < base_residual
    assert 2*arb(".25").exp() < 3  # derivative of residual w.r.t. the affine tilt
    # Each last |X|<=.26 prefix supplies an absolute attack column.
    assert Q(1,4)+Q(64,100)*lmax < Q(26,100)
    assert Q(1,4)/Q(64,100)-2*lmax > Q(38,100)
    assert 2*Q(26,100)+Q(9,10)+Q(5,100)*Q(104,100) < Q(3,2)
    assert Q(3,2)/(1-Q(3,2)*lmax) < Q(16,10)
    suffix = (-arb("1.6")*arb(".26")/arb(".38")).exp()
    assert 2*(arb(".9")*rmin*arb(".38")*suffix-10**8*K(14,0,"1.2")) > divisor


def warmup():
    # Old single-column kernels, applied before the Hessian comparison starts.
    assert Q(64,100)*lmax < Q(1,100)
    height = Q(1,5)*cap(16,"15.46")+220*base_residual
    assert height < arb("1e-11")
    slope = arb(".05")*cap("15.45","15.01")+440*(arb("1e-53")+520*height)
    assert slope < arb("3e-6")
    first = 2*10**8*cap(15,"14.02")+220*(arb("4e-39")+520*height+11*slope)
    assert first < arb(".01")
    print("True slopes on |X|<=14.02: |E_X|<.05 and |E_s|<.01 for the affine step scan.")


def inner_jet():
    # Real target projection on the scaled (X/R,s/S) base.
    shear = (S/R)*(11+Q(104,100)*Q(1,100))
    assert shear+Q(6,100)/(1-Q(6,100)*lmax) < Q(18,100)
    assert Q(9,10)+Q(5,100)*Q(104,100)+2*Q(18,100) < Q(132,100)
    # Cauchy on X,v,s disks of radii .1,.1,.25; the two upper bounds
    # apply to (Z_v-1)/ell_0 and (g-X)/ell_0 respectively.
    assert 40*arb(".25").exp() < 60 and arb(".25").exp() < 2
    theta = R/Q(1,10)+S/Q(1,4)
    grad = Q(5,100)*R+Q(1,100)*S
    D = Q(1001,1000)   # bounds the inverse base derivative and its square
    assert (arb(".36")*lmax).exp() < D
    Amax = D
    assert (arb("1.32")*lmax).exp() < Amax
    # Off-diagonal coefficients of |E| and ||DE|| in the summed two-jet norm.
    first = D*60*theta
    projected = 4*(theta+10*grad)**2/R
    height_loss = first+D*(120*theta**2+projected*lmax*first)
    grad_loss = D*(120*theta+600*grad+projected*Amax)
    assert max(height_loss,grad_loss) < Q(19,100)
    Amin = (-2*arb("14.02")*lmax).exp()
    assert Amin*(Q(16,10)-Q(132,100)) > Q(19,100)
    assert D+D**2*lmax*projected < 2
    assert D < 2
    # The triangular system is now scalar with log multiplier
    # <=(-2*|X|+1.6)*ell. Apply only the real inward speed bounds.
    total = (arb(".64")*(arb("1.6")/arb(".38"))**2/4).exp()*arb("14.02")/arb(".38")
    assert total < 700 and Q(1,5)+grad+10**55*R**2 < 10**48
    initial = K(14,0,"1.6")*10**48

    def final_mass(tilt):
        forcing = 2*((1+theta+2*theta**2)*base_residual
                     +(1+2*theta)*S*3*rmax*tilt)
        return initial+700*forcing

    tangent = 2*final_mass(0)/(S*divisor)
    assert tangent < arb("1e-42")
    second = 2*final_mass(tangent)/(S*S*divisor)
    assert second < arb("1e-30")
    print("Actual implicit step error derivatives are below 1e-42 and 1e-30.")
    print("Computed upper bounds:",tangent.str(6),second.str(6))


def table_column():
    # Polynomial-coefficient collar size and inflation for real tau,d intervals.
    a = Q(1,10**8)
    markov = 4*sum(i*i for i in range(1,45))
    assert (arb(markov)*a).exp() < arb("1.002")
    # Transport |E| + R |E_X| + T |E_lambda|. No bound on the parameter
    # shear of the true base is required in this triangular first jet.
    T = Q(1,10**14)
    D = Q(1001,1000)
    xloss = D*R*600
    dx = 2*T/(R*a)
    loss0 = xloss*(1+lmax*dx)+60*T/a
    assert max(loss0,dx*D) < Q(1,10)
    assert (-32*arb(lmax)).exp()*(Q(16,10)-Q(12,10)) > Q(1,10)
    assert (arb("1.2")*lmax).exp() < D
    # Fixed source rates in the physical charts on the lambda collar.
    # The bottom component carries eta, including pure completed flow.
    assert 13/a*(1+500*Q(2,10**6)) < 2*10**10
    assert 2*10**10/Q(9,1000) < 3*10**12
    assert 5*3*10**12+10**10 < 10**14
    assert 2*10**10/Q(3,1000) < 10**14
    assert 5*10**14+10**10 < 10**20
    assert T*10**20+1 < 10**7
    total = (arb(".64")*(arb("1.6")/arb(".38"))**2/4).exp()*arb("16.01")/arb(".38")
    assert total < 800
    force = base_residual*(1+D*R*10*(1+lmax*dx)+T/a)
    end = K(16,0,"1.6")*10**7+800*force
    assert 2*end/(T*divisor) < arb("1e-32")
    print("True section error in each affine table column below 1e-32.")


def verify():
    exact_chain_rules()
    residual_and_divisor()
    warmup()
    inner_jet()
    table_column()


if __name__ == "__main__":
    verify()
