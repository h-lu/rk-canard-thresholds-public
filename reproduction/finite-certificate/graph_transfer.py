"""Positive products for the real fixed-target graph jets. All thresholds are rational."""
from arithmetic import initialize
initialize()
from fractions import Fraction

from flint import arb, ctx, fmpq


def q(value):
    value = Fraction(value)
    return fmpq(value.numerator, value.denominator)


rstar = q("3/2048")
rmin, rmax = q(".70") * rstar, q("1.01") * rstar
u = q(".4")
small_cell = rmax * u / 4
core_cell = rmax * u / 6
speed_lo, speed_hi = q(".38"), q(".64")
mu = q(".9")
divisor = q("1e-4")
bulk = q("1e-56")
delta = q("2e-54")


def kernel(start, end, c):
    return arb(-(start**2-end**2)/speed_hi+c*(start-end)/speed_lo).exp()


def polynomial(vector, entries, time):
    """Apply I + tN + t^2 N^2/2, N_21,N_31,N_32 given in that order."""
    u0, u1, u2 = vector
    n10, n20, n21 = entries
    t = time/mu
    return (u0, u1+t*n10*u0,
            u2+t*(n20*u0+n21*u1)+t*t*n21*n10*u0/2)


def transport(start, last, c, entries, incoming, source):
    """Start in [start,start+.01], stop anywhere in [0,last]."""
    time = (start+q(".01"))/speed_lo
    assert 2*start/speed_hi > c/speed_lo
    history = kernel(start, 0, c).max(kernel(start, last, c))
    mass = time * arb(speed_hi*(c/speed_lo)**2/4).exp()
    propagated = polynomial(incoming, entries, time)
    forced = polynomial(source, entries, time)
    return tuple(history*v+mass*w for v, w in zip(propagated, forced, strict=True))


def signed_readings():
    """Two monotone trial attacks and an absolute divisor on 0 < k <= 1/4."""
    c = q("1.2")
    assert speed_hi*small_cell < q(".01") and 1/speed_hi-2*small_cell > 1
    assert kernel(16, 1, c).max(kernel(16, 2, c)) < q("1e-140")
    formal = 512*(32*rmax)**45
    assert formal+q("1e-140") < q(".9")*rmin*delta
    assert (formal+2*rmax*delta)*arb(q(".25")).exp() < bulk
    assert 2*arb(q(".25")).exp() < 3
    assert q("1/80")+rmax*(delta+q(".25e-36")) < q(".013")

    assert q(".25")+speed_hi*small_cell < q(".26")
    assert q(".25")/speed_hi-2*small_cell > q(".38")
    assert 2*q(".26")+q(".9")+q(".05")*q("1.04") < q("1.5")
    assert q("1.5")/(1-q("1.5")*small_cell) < q("1.6")
    assert 1-q(".05")-q(".05")*q(".0004") > q(".9")
    suffix = arb(-q("1.6")*q(".26")/speed_lo).exp()
    assert 2*(q(".9")*rmin*q(".38")*suffix-10**8*kernel(16, 0, c)) > divisor


def inlet_columns():
    # The physical U-arc includes the point used for each incoming column.
    # For log y the fixed X derivative also moves U by -BrX/2.
    B, G, b = q(".6"), q(".45"), q(".2")
    eta_hi = q("1.0201")/2**19
    assert B*rmin*q("15.99") > q(".0061")
    assert q(".6")*q(".0061")-eta_hi*(5+q(".4")*q("1.1")) > q(".003")
    drift = B*rmax*q("16.02")
    Ulo = u-drift
    shape = B**2/Ulo
    assert u/(B**2*G)*(shape*(10**6+10*drift/2)
                         +(1+b/Ulo**2)*drift/2)+1 < 10**8
    # Fixed-source physical column on the complex tableau collar; the
    # fixed-target projection pays the circle slope times the bottom rate.
    collar = q("1e-8")
    degree_cost = 4*sum(i*i for i in range(1, 45))
    assert arb(collar*degree_cost).exp() < q("1.002")
    assert 13/collar*(1+500*eta_hi) < 2*10**10
    assert 2*10**10/q(".009") < 3*10**12
    assert 5*3*10**12+10**10 < 10**14
    assert 2*10**10/q(".003") < 10**14
    assert 5*10**14+10**10 < 10**20


def first_jet(inlet, residual, end=0, tilt=0):
    return transport(16, end, q("1.2"), (620, 620, 12), (q(".2"), q(".05"), inlet),
                     (residual, 11*residual, 11*residual+3*rmax*tilt))


def first_columns():
    # Coordinates (|E|, |E_X|, a|E_lambda|), with a=1 for the physical
    # log derivatives and a=1e-8 for either affine tableau derivative.
    c, D = q("1.2"), q("1.001")
    assert arb(-2*q("16.01")*small_cell).exp() > mu
    assert arb(c*small_cell).exp() < D and 1/(1-q(".06")*small_cell) < D
    assert q(".07")+q(".022") == q(".092")
    assert q(".092")+q(".1") < q(".20")
    assert max(60/q(".1"), 60/q(".25"), 500) <= 600
    assert max(2/q(".25"), 10) < 11
    assert D*600 < 620 and D*10 < 11
    assert 600+11*small_cell*620 < 620
    assert 11*D < 12 and 10+11*small_cell*11 < 11
    ordinary = 2*first_jet(10**8, q("1e-54"))[2]/divisor
    tableau = 2*first_jet(q("1e-8")*10**20, bulk)[2]/(q("1e-8")*divisor)
    step = 2*first_jet(10**8, bulk)[2]/divisor
    assert ordinary < q("3.5e-41") and tableau < q("3.5e-35") and step < q("3.5e-43")
    print("Per-column bounds, physical logs / affine tableau / core log step:",
          *(x.str(4) for x in (ordinary, tableau, step)))
    return q("3.5e-43")


def second_column(actual_slope):
    """Pull one tangent backwards from X=0; sum its signed Hessian sources."""
    c = q("1.2")
    last = q("16.01")
    assert q(".06")/(1-q(".06")*core_cell) < q(".061")
    assert 40*arb(q(".25")).exp() < 60 and arb(q(".25")).exp() < 2
    tilt = 3*rmax*actual_slope
    vertex = c*speed_hi/(2*speed_lo)
    integral = arb(0)
    for left in range(17):
        right = min(q(left+1), last)
        height, spatial, parameter = first_jet(2*10**8, bulk, right, actual_slope)
        height = arb(q(".092")).min(height)
        spatial = arb(q(".05")).min(spatial)
        time = right/speed_lo
        p = (11+q("1.04")*parameter)*time*arb(q(".061")*time).exp()
        w = spatial*p+parameter
        direction = 10*p+4
        forcing = (2*direction**2*(bulk+60*height)+2*direction*tilt
                   +120*direction*w+600*w**2+4*spatial*(direction+10*w)**2)
        # The source uses the remaining product AFTER this cell. Include
        # its overshoot in the support and in the mass of the real cells.
        low = max(0, left-q(".01"))
        peak = max(low, min(right, vertex))
        integral += (right-low)/speed_lo*kernel(peak, 0, c)*forcing
    # The last iteration bounds the whole backward tangent at the inlet.
    incident = kernel(16, 0, c)*10**55*arb(1).max(p)**2
    curvature = 2*(incident+integral)/divisor
    assert curvature < q("1.5e-32")
    print("Core implicit log-step Hessian bound:", curvature.str(4))


def derivative_readings():
    inlet_columns()
    step = first_columns()
    second_column(step)


if __name__ == "__main__":
    signed_readings()
    derivative_readings()
