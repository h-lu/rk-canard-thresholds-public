"""Fitted fifth local residual on a joined graph in an affine physical chart."""
from arithmetic import initialize
initialize()
from math import factorial
import sympy as sy

l = sy.symbols("l:6")
q = sy.symbols("q:6")
c = sy.symbols("c:6")
m = sy.symbols("m:9")                 # only m[2:] are used
alpha = sy.Rational(1, 48)


def dx(polynomial):
    return sy.expand(sum(sy.diff(polynomial, seq[i])*seq[i+1]
                         for seq in (l, q, c, m) for i in range(len(seq)-1)
                         if seq[i] in polynomial.free_symbols))


def prod(a, b, n):
    return [sy.expand(sum(a[i]*b[j-i] for i in range(j+1))) for j in range(n+1)]


def evaluate(jet, delta, n):
    power = [1]+[0]*n
    result = [0]*(n+1)
    for i, coeff in enumerate(jet[:n+1]):
        if coeff != 0:
            for d in range(i,n+1):
                result[d] += coeff*power[d]/sy.Integer(factorial(i))
        power = prod(power, delta, n)
    return [sy.expand(value) for value in result]


def local_residual(detuned=False):
    table = sy.Matrix([[2,-2,0],[13,12,-1],[12,26,10]])/48
    middle = sy.Matrix([[0,0,0],[1,-2,1],[0,0,0]])
    chain = sy.Matrix([[-2,2,0],[-1,0,1],[0,-2,2]])
    directions = [(0, table)]
    if detuned:
        directions.extend([(1, tau*middle), (2, delta*chain)])
    weights = [sy.Rational(1,4), sy.Rational(1,2), sy.Rational(1,4)]
    A = alpha*m[2]*l[0]**2
    Aj = [A]
    for i in range(3):
        Aj.append(dx(Aj[-1]))
    tangent_graph = [0,0]+list(m[2:6])
    tangent_slope = [0]+list(m[2:6])
    fs, gs = [[l[0]] for _ in range(3)], [[0] for _ in range(3)]
    for n in range(1,5):
        for i in range(3):
            def increment(values):
                return [0]+[sum(row[i,j]*values[j][v-shift]
                                for shift,row in directions if shift <= v for j in range(3))
                            for v in range(n)]
            d, y = increment(fs), increment(gs)
            if n >= 2:
                y[2] += A
            err = [sy.expand(a-b) for a,b in zip(y,evaluate(tangent_graph,d,n))]
            ff = [a-b for a,b in zip(evaluate(l,d,n), prod(evaluate(q,d,n),err,n))]
            gg = prod(evaluate(tangent_slope,d,n),ff,n)[n]+prod(evaluate(c,d,n),err,n)[n]
            fs[i].append(sy.expand(ff[n]))
            gs[i].append(sy.expand(gg))
    d = [0]+[sum(weights[j]*fs[j][v] for j in range(3)) for v in range(5)]
    y = [0]+[sum(weights[j]*gs[j][v] for j in range(3)) for v in range(5)]
    y[2] += A
    corr = [0,0]+evaluate(Aj,d,3)
    residual = [sy.expand(v-w-a) for v,w,a in zip(y,evaluate(tangent_graph,d,5),corr)]
    assert all(b == 0 for b in residual[:5])
    return sy.cancel(residual[5]/l[0]).expand()


delta, tau = sy.symbols("d t")
em = sy.symbols("em")                 # eta times the physical mortality


def reduce_weight(source):
    # K'=-c K/l. Each removal replaces K U by K (U+P'-cP/l).
    bulk, primitive = source, sy.Integer(0)
    while sy.degree(bulk, c[0]) > 0:
        degree = sy.degree(bulk, c[0])
        top = bulk.coeff(c[0], degree)
        part = l[0]*top*c[0]**(degree-1)
        primitive += part
        bulk = sy.expand(bulk-top*c[0]**degree+dx(part))
    return bulk, primitive


def bulk_formula():
    original = local_residual()
    first, p1 = reduce_weight(original)
    identity = {c[1]: q[0]*m[2]+q[1]/q[0]*(c[0]+em)}
    bulk, p2 = reduce_weight(first.subs(identity).expand())
    primitive = (p1+p2).expand()
    assert sy.cancel((original+dx(primitive)-c[0]*primitive/l[0]-bulk).subs(identity)) == 0
    assert not any(ci in bulk.free_symbols for ci in c)
    # The surviving terms have physical scale eta^4, exactly.
    z = sy.symbols("z")
    rescaled = {a: z*a for a in (*l, em)}
    assert sy.expand(bulk.subs(rescaled, simultaneous=True)-z**4*bulk) == 0
    return bulk, primitive


if __name__ == "__main__":
    bulk, primitive = bulk_formula()
    pc = m[2]*l[0]**2
    chain = dx(pc)+pc*l[1]/l[0]
    primitive3 = dx(l[0]*pc)/8
    middle = (m[4]*l[0]**3+6*m[3]*l[0]**2*l[1]+7*m[2]*l[0]*l[1]**2
              +4*m[2]*l[0]**2*l[2])/8
    shift = delta*pc+tau*primitive3
    all_raw = local_residual(detuned=True)
    assert sy.cancel(all_raw-local_residual()+dx(shift)-c[0]*shift/l[0]
                     -delta*chain-tau*middle) == 0
    u, b, w0 = sy.Rational(2,5), sy.Rational(1,5), sy.Rational(9,40)
    at_fold = {**dict.fromkeys((*l,*m),0), l[0]:-(1-u)*w0,l[1]:w0,m[2]:-2,
               q[0]:u/(u+b),q[1]:b/(b+u)**2,q[2]:-2*b/(b+u)**3,em:sy.Rational(9,10)}
    values = [f.subs(at_fold)*w0/u for f in (chain,middle,bulk)]
    assert values == [sy.Rational(6561,64000),sy.Rational(137781,20480000),
                      -sy.Rational(2539107,104857600000)]
    print("All three tree sources and signed limiting attack coefficients:", values)
    print("Spatial residual through step degree 4 vanishes for the fitted graph correction.")
    print(f"Fifth residual/l reduces to {len(bulk.as_ordered_terms())} bulk terms of weight four"
          f" and {len(primitive.as_ordered_terms())} endpoint terms; the identity is exact.")
