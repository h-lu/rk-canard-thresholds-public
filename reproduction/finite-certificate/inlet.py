"""Second derivatives on the physical switched circle and the physical inward arc."""
from arithmetic import initialize
initialize()
from flint import arb, ctx, fmpq as Q

rstar = Q(3,2048)
rmin, rmax = Q(7,10)*rstar, Q(101,100)*rstar
eta = Q(10201,10000*2**19)
kmax = Q(1,6)
outside_scale = Q(1,10**10)


def raw_rates():
    # Complex radius .001 in the base and height, .25 in log k. Use the
    # same raw stage equations as variational estimate, for both orientations and the local flow.
    rad, row, k = Q(1,1000), Q(1001,1000), Q(1,3)
    assert kmax*arb(".25").exp() < k
    assert Q(36,100)+(2*Q(21,100)+rad)*rad < Q(37,100)
    assert 2*(Q(21,100)+rad) < Q(43,100)
    stage_drift = 3*eta*k*row
    den = Q(39,100)-rad-stage_drift
    q = Q(61,81)+Q(1,5)*(rad+stage_drift)/(Q(39,100)*den)
    assert den > Q(38,100) and q < Q(76,100)
    a, f, fp = Q(136,100), Q(37,100), Q(43,100)
    assert a*(Q(40,100)+rad) < 1
    assert f*(Q(226,1000)+rad)/(Q(19,100)-rad) < 1
    gap = 1+k*row*(3*fp+1)+eta*k*k*(3*row)**2
    height = f+eta+eta*k*row
    drive = a*q+Q(9,10)
    assert q*gap < 3 and drive*height < 1
    dq = Q(1,5)*eta*k*row/den**2
    assert dq*gap+q*(k*row*(fp+1)+2*eta*k*k*3*row**2) < Q(1,2)
    assert a*dq*height+drive*eta*k*row < Q(1,2)
    fmin = Q(36,100)-(Q(21,100)+rad+stage_drift)**2
    umax = Q(61,100)+rad+stage_drift
    shape = 1/fmin+umax*(fp+2*stage_drift)/fmin**2
    rate = 1+3*fp+9*eta*k
    assert umax/fmin*rate+eta*3*shape < 10
    assert max(3/Q(38,100),rate) < 10
    # Directional Cauchy bounds for k-normalized increments in (base,height,s).
    amp = 10*arb(".25").exp()
    assert amp < 13 and 2*amp*(2/rad+4)**2 < 10**9


def flow_and_switch():
    # Reflected flat bump on (0,1/2]. Max of exp(-1/t)/t^m is (m/e)^m.
    exp1 = arb(1).exp()
    dd = exp1**2*(4*(4/exp1)**4+4*(3/exp1)**3)
    assert dd < 1000 and 1000/Q(15,1000)**2 < 10**7
    # Unswitched real bounds on the two components from inlet's explicit field.
    W,a,z,du = Q(38,100),Q(136,100),Q(4,10),Q(48,100)
    assert 2*W*Q(63,100) < du and a*z/W < 2
    local = Q(37,100)+(du+eta)*z
    assert local < Q(57,100)
    # |chi'|<=150, |q_U|<2 on the completed real support.
    assert 150*(a*z/W+Q(35,100))+2*a*z < 400
    assert 150*(local+Q(13,100))+10 < 200
    # In coordinates (1000*xi,z,s), include exp(s) for the time change.
    assert eta*(400+1000*4+1000*(2+3*eta)) < 4
    assert Q(200,1000)+1+Q(57,100)+4*eta < 4
    # Uncut components are rational on .01 discs of xi,z,s. For p(s)
    # use |p(s)|<1 on |s|<=.25 (the constant flow column is kept).
    den = Q(2,5)-W*(Q(63,100)+Q(1,100))+Q(1,5)
    assert den > Q(35,100)
    complex_q = 1+Q(1,5)/den
    complex_f = Q(36,100)+(W*(Q(63,100)+Q(1,100)))**2
    assert a*complex_q*Q(41,100)/W < 4
    assert ((a*complex_q+1)*complex_f
            + (2*W*Q(64,100)*complex_q+eta*(a*complex_q+1))*Q(41,100)) < 4
    # Each uncut component, difference and exterior, including exp(s), < 12.
    # In scaled coordinates chi' and chi'' cost .2 and 10, respectively.
    assert (12*2*300**2+2*Q(2,10)*12*300+10*12+12*2*300**2) < 10**7
    assert 1000*eta < 1
    # Integrate the first and second variational equations for at most 1/6.
    assert 4*(4*arb(kmax)).exp() < 8
    assert 10**7*(12*arb(kmax)).exp() < 10**9
    # Return to xi; product differentiation of the *source* switch costs
    # psi'' and two psi' terms. The raw and local time maps add only these.
    assert 10**9*1000**2+2*10**9+2*200*(2*13*2010)+10**7*26 < 10**18


def bunching():
    k = kmax
    # In the mixed region physical capture gives normal <=1-.02k, base >=1-.007k.
    # In the pure flow region they are <=exp(-.01k), >=exp(-.004k).
    shear = Q(1,10**5)
    assert outside_scale*(100+Q(1,100)*10**5) < shear
    # (1+shear*k)^2 on the scaled extended base. These uniform linear
    # estimates avoid checking a contraction at one representative k.
    assert 2*shear+shear**2*k < Q(1,10000)
    assert Q(2,100)-Q(1,10000) > Q(14,1000)+Q(1,1000)
    assert Q(2,1000)-2*shear > Q(15,10000)
    assert Q(15,10000)/(1+Q(15,10000)*k) > Q(1,1000)
    assert 2*10**18*502**3 < 10**27
    circle_hessian = 10**30
    assert 10**27/Q(1,1000) == circle_hessian
    # w=a U z/f and xi=(u-U)/(jW); evaluate on a platform neighborhood.
    assert 1/Q(38,100) < 3 and Q(136,100)*Q(62,100)/Q(31,100) < 3
    assert 3*3**2*circle_hessian+10**8*503*10 < 10**33
    # From -.28 to |X| >= 14 the true graph has |w_U|<.4.
    dist = 14*Q(3,5)*rmin
    assert Q(60,100)*dist-eta*(5+Q(4,10)*Q(11,10)) > Q(4,1000)
    assert (Q(30,100)+Q(4,10)*Q(11,10))*eta < Q(2,10**6)
    assert outside_scale*eta*(100+Q(11,10)*10**6) < shear
    assert Q(4,1000)-Q(1,10000)-Q(4,10**6) > Q(1,1000)
    assert 2*10**18*3**3/Q(1,1000) < 10**33
    # Convert to E=Y-S at fixed X, fixed y. The height multiplier is <4.
    assert Q(2,5)/(Q(3,5)**2*Q(9,20))*Q(37,100)/Q(19,100) < 5
    assert 5*10**33+10**8 < 10**35
    assert 10**35/outside_scale**2 <= 10**55
    print("Real switched histories are C^2 with incoming unscaled Hessian below 1e55.")


def verify():
    raw_rates()
    flow_and_switch()
    bunching()


if __name__ == "__main__":
    verify()
