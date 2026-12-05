"""Directed interval and exact-integer budgets for the selected physical sections."""
from arithmetic import initialize
initialize()
from flint import arb, ctx, fmpq as Q

from terminal import action, eta_lo, eta_hi, u, b, mort, w0, physical_sources, weights

W = Q(19,50)
a0 = Q(27,20)
eta_read = Q(1,2**16)
table_bits, step_bits = 3800, 3550


def ball(low, high):
    return arb(low).union(arb(high))


def collar():
    # Check the scalar flow and the derivative rates on each wing.  Subdivide
    # only spatial phase, keeping the complete intervals in eta, p, and w.
    E = ball(eta_lo, eta_hi)
    phat = ball(Q(729,2560)-Q(43,10**6), Q(729,2560)+Q(43,10**6))
    rmax = (arb(eta_hi)*9/8).sqrt()
    assert abs(Q(9,20)**2/(Q(2,3)*u)*rmax)+Q(43,10**6) < arb(".0046")
    p = phat + ball(-Q(46,10000),Q(46,10000))
    wh = ball(w0-Q(3,10**5),w0+Q(3,10**5))
    wmax = ball(Q(2,100),Q(12,10))
    for side in (-1,1):
        for i in range(60,630):
            phase = ball(Q(i,1000),Q(i+1,1000))
            U = u+side*W*phase
            f = (1-U)*(b+U)
            a = a0+E*ball(Q(1,4),Q(33,100))
            P = a*U/(b+U)
            const = side*(P-mort)*f/a
            slope = -2*W*phase*U/(b+U)+side*E*(P-mort)
            assert slope < arb("-.019") and const > arb(".0013") and P/W > arb("1.4")
            assert const+slope*arb(".04") > 0 and const+slope*arb(".40") < 0
            assert P*arb(".04")/W > arb(".04") and P*arb(".40")/W < arb("1.5")
    # d A0 - c A1: each of the two convex weights has this strict margin.
    assert min(Q(19,1000)*Q(35,100),Q(13,10000)*Q(14,10))/Q(15,10)**2 > Q(1,2000)
    for side in (-1,1):
        for i in range(570):
            phase = ball(Q(i,1000),Q(i+1,1000))
            U = u+side*W*phase
            v = U-u
            f = (1-U)*(b+U)
            def split_D(w, ref):
                const = 1/U+2*v/f+p*U**2/(f*w*ref)
                rate = 2*U*w0/(f*w*ref)
                return const, rate
            qp = -(U+E*wh)*U/(f*wh)
            assert qp < arb("-.3") and qp > -7
            assert -((U+E*wmax)*U/(f*wmax)) > -100
            if i >= 540:
                for w, ref, bound in [(wmax, wh, ".16"),
                                      (ball(".22",".23"),wh,".8"),
                                      (ball(".22",".23"),ball(".22",".23"),".8")]:
                    c, rate = split_D(w,ref)
                    assert -side*c*E-rate*W*phase < -arb(bound)
                c, rate = split_D(wmax,wmax)
                # Put the common positive denominator back before bounding
                # the sign to avoid dependency between c and the normal term.
                assert ((-side*E*(1/U+2*v/f))*f*wmax*wmax
                        -side*p*U**2*E-2*U*w0*W*phase) < 0
                for face, sign in [(Q(2,100),1),(Q(12,10),-1)]:
                    inward = (-side*E*face/U
                              +(-2*W*phase*(face-w0)+side*E*p*U)*(U+E*face)/(f*face))
                    assert sign*inward > 0
            if i < 540:
                wr = ball(".19",".26")
                c, rate = split_D(wr,wh)
                assert abs(c) < 20 and rate > 3
                assert Q(4,5) < U/wh+E and U/wh+E < Q(29,10)
                # The time-normal coefficient on the real p-window.
                a = a0+E*p
                z = f*wr/(a*U)
                N = -side*(a*U/(U+b)-mort)*f/(a*z)
                if 300 <= i < 500:
                    assert N < -arb(1)/32 and (1-U)*wr < arb(".25")
            if i < 1:
                c, rate = split_D(ball(".19",".26"),wh)
                assert abs(c)+rate < 100
    # Complex-disc Lipschitz and source at the joined root. The radii bound
    # moduli, not independent signs of real coefficients.
    Uabs, Umin = Q(606,1000), Q(194,1000)
    fmin = (1-Uabs)*(b+Umin)
    minw = Q(224,1000)
    normal = (1/Umin+2*Q(206,1000)/fmin+
              Uabs*(2*Q(206,1000)*w0/eta_lo+Q(33,100)*Uabs)/(fmin*minw**2))
    assert normal < 2**23
    assert (arb(1)/2).exp()*(arb("4e-52")+arb("8e-52")/2**25) < arb("1e-50")
    print("Physical circle-entry buffers, true parameter-window rates, and complex discs pass.")


def endpoints():
    least_rise = (arb(-8).exp()/2**36)
    # Compare terms after division by eta^2 exp(-.1328/eta).
    lost = (2*arb(2)**72/arb(eta_lo)**2+2)*arb(8).exp()*arb(-Q(112,10000)/eta_hi).exp()
    assert lost < least_rise/2
    assert least_rise/2/2**12 > arb(2)**-66
    assert arb(2)**100*arb(-Q(12,100)/eta_hi).exp() < arb(2)**-200
    assert arb(2)**-66*arb(eta_lo)**2*arb(-Q(133,1000)/eta_lo).exp() > arb(2)**-210000
    assert arb(2)**128*arb(-Q(131,1000)/eta_read).exp() < arb(2)**(-2*table_bits-60)
    assert arb(2)**531*arb(-Q(9,1000)/eta_read).exp() < arb(eta_lo)/2**12
    assert action(-1,Q(1,2))[0] > Q(12,100)
    assert action(1,Q(1,2))[0] > Q(12,100)
    assert arb(2)**(-2*step_bits+550+5) < arb("0.01e-52")*eta_lo
    print("Exponential endpoint, upstream history, both divisors and capture margins pass.")


if __name__ == "__main__":
    collar()
    weights()
    physical_sources()
    endpoints()
