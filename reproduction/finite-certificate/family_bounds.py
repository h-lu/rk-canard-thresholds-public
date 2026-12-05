"""Continuous-parameter checks for the corrected section and both root counts."""
from arithmetic import initialize
initialize()
from math import factorial

from family import solve_family, solve, Q, arb, ctx
from flint import arb_poly

import variation as v
import incidence
from section import stage_margins
from inner import r0, u, e

ylo, yhi = Q(1,2), v.hi**2
klo, khi = Q(1,64), Q(1,4)
value_error = Q(1,10**38)   # |L_h-L_f-D| / k^2
tangent_error = Q(1,10**36)


def norm(terms,x,h,dx=0):
    return sum((abs(a)*(factorial(i)//factorial(i-dx))*x**(i-dx)*h**j
                for (i,j),a in terms.items() if i >= dx),arb(0))


def analytic(graph,attack,ref):
    assert graph[0] == {(2,0):arb(1),(0,0):arb("-.5")} and attack[1] == {(0,0):arb(".375")}
    # The same degree-44 trial on both stage domains, including h=1.
    for r,x,h,limits in [
        (Q(1,32),17,Q(15,100),("1.30",".34",".16")),
        (v.rb,17,Q(15,100),(".022",".0014",".000004")),
        (Q(1,36),11,1,(".35",".05")),
        (v.rmax,11,1,(".013",".0012",".01")),
    ]:
        for dx,limit in enumerate(limits):
            assert sum(norm(p,x,h,dx)*r**n for n,p in enumerate(graph[1:],1)) < arb(limit)
        bound = sum(norm(p,0,h)*r**n for n,p in enumerate(attack))
        assert bound < (Q(1,100) if r == v.rmax else Q(1,80))
    caps = [arb(0)]*3
    for n,g in enumerate(attack[2:],2):
        for (_,j),a in g.items():
            term = abs(a)*v.rmax**(n-1)
            for i,w in enumerate([1,Q(n-1,2),j]):
                caps[i] += term*w
    assert caps[0] < v.rmin/8 and v.scale*max(caps[1:]) < 1
    # Zero-step Laurent match depends only on the physical flow.
    v.flow_match(*ref)
    v.stages()
    v.weight_bounds()
    incidence.raw_disks()
    incidence.real_entrance()
    stage_margins()


def corrected_section():
    # physical capture core |X|<=10.2; true-flow correction extends on a .03 disk.
    r = v.rmax
    assert Q(11,10000) < Q(3,100)
    assert 256*(36*r)**45 < Q(1,10**53)
    assert 2+2*21+3*2*r < 100
    defect = 256*(36*r)**45+100*(arb("1e-46")+2*r*v.d)+2*arb("1e-44")
    assert defect < arb("1e-41")
    assert Q(1,10)+Q(21,10000)*Q(1,10**44) < Q(11,100)
    # Use .89 in the attack column after the change of trial slope.
    assert Q(11,10)+Q(106,100)*Q(1,10**44) < Q(12,10)
    assert 10+r*Q(64,100) < Q(1001,100)
    assert 1/Q(64,100)-2*r > 1
    def prefix(t):
        return (-(100-arb(t)**2)/arb(".64")+arb("1.2")*(10-arb(t))/arb(".38")).exp()
    assert max(prefix(1),prefix(2)) < arb("1e-53")
    # Total entrance error in inner height, after division by k^2.
    assert 3*(3*10**5+3*10**6*2000)+100+(1+value_error)*10**8 < 10**11
    assert 16 < 10**11
    assert arb(".89")*v.rmin*value_error > arb("1e-41")*u**2+10**11*arb("1e-53")
    print("Full envelope: |L_h - L_f - D| / k^2 < 1e-38.")


def profile(attack):
    coeff = {}
    for n,g in enumerate(attack):
        for (i,j),a in g.items():
            if not j:
                continue
            assert i == 0 and j >= 2 and n%2 == 1
            coeff[(n-1)//2,j] = a*r0**(n-1)*u**j/v.unit
    main = {(1,2):-3*e**2,(2,3):4*e,(3,4):-1,(3,6):-v.C2/v.C0}
    errors = [arb(0)]*3
    large = arb(0)
    for i,j in coeff.keys() | main.keys():
        c = abs(coeff.get((i,j),0)-main.get((i,j),0))*yhi**i
        for n,weight in enumerate([1,i,j-2]):
            errors[n] += c*khi**(j-2)*weight
        large += c*(khi if j < 4 else Q(5,2))**(j-4)
    assert sum(abs(c)*yhi**i*khi**(j-2)*v.unit for (i,j),c in coeff.items()) < 1
    value,yerr,kerr = errors
    value += value_error/v.unit
    yerr += 2*tangent_error/(v.unit*klo**2)
    kerr += tangent_error/(v.unit*klo**2)+2*value_error/v.unit
    assert value < arb("6e-6") and yerr < arb("2.2e-5") and kerr < arb("1.1e-5")
    # The normalized value comparison covers the open end without any k cut there.
    width = Q(1,50)
    tail = v.C2/v.C0*yhi**3*khi**4
    assert e*(1-width)/yhi > klo and e*(3+width)/ylo < khi
    assert ylo*e**2*width*(2-width) > tail+value
    step_margin = ylo*e**2*(1-width)*(2-2*width)-4*tail-kerr
    assert step_margin > arb(".0008")
    assert 2*tail+value+yerr+kerr < step_margin/10
    assert (ylo**3*(1-Q(1,4))*(1-Q(3,4))-large-value_error/(v.unit*khi**2)) > arb(".02")
    # k_1 is always below 1/8. k_2 decreases across it exactly once.
    assert e*(1+width)/ylo < Q(1,8)
    assert e*(3-width)/ylo > Q(1,8) > e*(3+width)/yhi
    print("Both oriented roots, both logarithmic slopes and the large-step margin pass.")
    return coeff


def slow_crossing(coeff,attack,ref_attack):
    k = Q(1,8)
    left,right = Q(749953,10**6),Q(749969,10**6)
    Y = arb(left).union(arb(right))
    poly = arb_poly()
    for (i,j),a in coeff.items():
        poly[i] += a*v.unit*k**j
    budget = value_error*k*k
    assert poly(arb(left)) > budget and poly(arb(right)) < -budget
    deriv = poly.derivative()(Y)+arb(0,2*tangent_error/left)
    assert arb("-2.04e-26") < deriv < arb("-2.01e-26")
    physical = v.scale*(poly(Y)+arb(0,budget)+Y*deriv)
    assert arb("-1.16e-26") < physical < arb("-1.14e-26")
    drift = arb(0)
    step_drift = arb(0)
    for n,g in enumerate(attack):
        ref = ref_attack[n].to_dict()
        for (_,j),a in g.items():
            if j:
                error = abs(a-ref.get((0,j),0))*r0**(n-1)*u**j
                drift += error*right**((n-1)//2)*k**j
                step_drift += error*yhi**((n-1)//2)*khi**(j-2)/v.unit
    shift = (drift+2*budget)/arb("2.01e-26")
    assert shift < arb("7e-6")
    assert (step_drift+2*value_error/v.unit)/arb(".0008") < arb(".00011")
    print("Slow crossing in (.749953,.749969); displacement from the frozen center < 7e-6.")
    print("Uniform root displacement in log k from the center < .00011 on both branches.")
    print("Physical slow derivative on that whole interval:",physical.str(7))


if __name__ == "__main__":
    reference = solve(44)
    graph,attack = solve_family(44,reference)
    analytic(graph,attack,reference)
    corrected_section()
    slow_crossing(profile(attack),attack,reference[1])
