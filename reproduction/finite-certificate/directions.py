"""Order-two coordinates, a sharp chain normal and simultaneous low scalar sensitivities."""
from arithmetic import initialize
initialize()
from math import comb
from typing import NamedTuple

from flint import arb, arb_poly as Poly, fmpq as Q

import family as f

raw_radius = Q(1, 2**28)
tube = Q(1, 2**33)
width = Q(1, 2**38)
nodes0 = tuple(map(sum, f.center))
center = (*[f.weights0[i] for i in (0, 2)], nodes0[0], nodes0[2],
          *(row[1] for row in f.center),
          *(f.center[i][2] - f.center[1][2] for i in (0, 2)), f.delta0)
# Tangent of the fixed-chain middle-row path per unit t.
middle_axis = (0, 0, 0, 0, 0, -2, 0, -1, -1, 0)


def symmetric(radius):
    return arb(-radius).union(arb(radius))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


class Jet(NamedTuple):
    v: arb
    d: arb

    def __add__(self, b):
        if isinstance(b, Jet):
            return Jet(self.v+b.v, self.d+b.d)
        return Jet(self.v+b, self.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, Jet):
            return Jet(self.v*b.v, self.d*b.v+self.v*b.d)
        return Jet(self.v*b, self.d*b)

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, Jet):
            value = self.v/b.v
            return Jet(value, (self.d-value*b.d)/b.v)
        return Jet(self.v/b, self.d/b)


def tableau(params):
    w1, w3, c1, c3, *rest = params
    col = rest[:3]
    s1, s3, delta = rest[3:]
    w = (w1, 1-w1-w3, w3)
    c = (c1, (Q(1, 2)-w1*c1-w3*c3)/w[1], c3)
    off = (s1, 0, s3)
    common = (Q(1, 6)+delta-c1/2-(c[1]-c1)*dot(w, col))/(c3-c1)-dot(w, off)
    rows = [[ci-di-(common+si), di, common+si] for ci, di, si in zip(c, col, off)]
    return rows, w


def cubic(rows, w):
    """Fourth-tree moment for [r^5 h^3] Lambda, in the actual attack convention."""
    c = list(map(sum, rows))
    c2 = [x*x for x in c]
    ac = [dot(row, c) for row in rows]

    def wA(v):
        return dot(w, [dot(row, v) for row in rows])

    alpha = dot(w, c2)/2-Q(1,6)
    bush = dot(w, [v*v*v for v in c])/6-Q(1,24)
    mixed = dot(w, [v*a for v,a in zip(c, ac)])-Q(1,8)
    nested = wA(c2)/2-Q(1,24)
    B4 = wA(ac)-dot(w, ac)+Q(1,8)
    return (9*B4+57*(bush-mixed/3+nested/3-alpha/3))/32


def domain(axis):
    # Hull of all line segments used below. One shared t, enclosed independently here.
    shift = symmetric(f.t0)
    return [Jet(arb(x)+shift*m+symmetric(abs(f.delta0)/2 if i == 9 else tube), arb(d))
            for i, (x, m, d) in enumerate(zip(center, middle_axis, axis))]


def low(order, rows, weights):
    """Differentiate the original physical stages in one given legal direction.

    t^(B p+stride i+j) encodes epsilon^p X^i h^j modulo epsilon^2.
    All retained products at radius degree n have h-degree <= n, spatial
    degree <= n+2. Multiplication never carries into another coordinate.
    """
    stride = order+1
    block = (2*order+8)*stride
    zero, one = Poly(), Poly([1])
    X = one.left_shift(stride)

    def mul(a, b):
        return (a*b).truncate(2*block)

    def encode(v):
        return Poly([v.v])+Poly([v.d]).left_shift(block)

    rows = [[encode(a) for a in row] for row in rows]
    weights = [encode(w) for w in weights]

    def conv(a, b, n):
        return sum((mul(a[i], b[n-i]) for i in range(max(0, n+1-len(b)),
                                                      min(n+1, len(a)))), zero)

    def coeffs(poly):
        for k, value in enumerate(poly):
            if not value.is_zero():
                p, ix = divmod(k, block)
                i, j = divmod(ix, stride)
                yield (p, i, j), value

    def pack(terms):
        p = Poly()
        for (d, i, j), value in terms.items():
            p[d*block+i*stride+j] = value
        return p

    def normal(source, n):
        rem = dict(coeffs(source))
        assert all(i <= n+1 and j <= n for _, i, j in rem)
        graph = {}
        for i in range(n+1, 0, -1):
            for p in (0, 1):
                for j in range(n+1):
                    if (p, i, j) in rem:
                        a = -rem.pop((p, i, j))/2
                        graph[p, i-1, j] = a
                        if i >= 2:
                            key = (p, i-2, j)
                            rem[key] = rem.get(key, 0)-(i-1)*a/2
        return graph, rem

    def structural(terms, n, scalar):
        # Only identities valid along the actual order-two chart are used.
        def vanishes(p, i, j):
            return (j == 1 or (j == 0 and p == 1)
                    or (n % 2 == 0 if scalar else (i-n) % 2 != 0)
                    or (scalar and n == j == 3))
        for key in list(terms):
            if vanishes(*key):
                assert terms.pop(key).contains(0)
        return terms

    attack, taylor, result = [], [], {}
    powers = [[] for _ in range(order+2)]
    stages = [{k: [] for k in ("x","y","inv","gain","gap","drive","factor","fast","slow")}
              for _ in rows]
    for n in range(order+1):
        for st, row in zip(stages, rows):
            def step(key):
                return sum((mul(a, col[key][n-1]) for a, col in zip(row, stages)), zero).left_shift(1)
            st["x"].append(step("fast") if n else X)
            st["y"].append(step("slow") if n else X*X-one*Q(1,2))
            st["inv"].append(conv(st["x"], st["inv"], n-1) if n else one)
            st["gain"].append(st["inv"][n]*Q(-1,2) if n else one)
            st["gap"].append(conv(st["x"], st["x"], n)-st["y"][n])
            st["drive"].append(conv(st["x"], st["inv"], n)-conv(attack, st["gain"], n))
            st["factor"].append(one if not n else -st["y"][n-2] if n >= 2 else zero)
            st["fast"].append(conv(st["gain"], st["gap"], n))
            st["slow"].append(conv(st["drive"], st["factor"], n))
        if n:
            fast, source = [sum((mul(w, st[key][n]) for w, st in zip(weights, stages)), zero)
                            for key in ("fast", "slow")]
            powers[1].append(fast)
            for i, ds in enumerate(taylor):
                for j in range(1, min(len(ds), n-i+2)):
                    source -= mul(ds[j], powers[j][n-i-j+1]).left_shift(j-1)
            graph, scalar = normal(source, n)
            structural(graph, n, False)
            structural(scalar, n, True)
            q, c = pack(graph), pack(scalar)
            for st in stages:
                st["y"][n] += q
                st["gap"][n] -= q
                st["fast"][n] -= q
                st["drive"][n] -= c
                st["slow"][n] -= c
            powers[1][n] -= q
            for j in range(n+1):
                result[n,j] = Jet(scalar.get((0,0,j), arb(0)), scalar.get((1,0,j), arb(0)))
        else:
            graph = {(0,2,0):arb(1), (0,0,0):arb("-.5")}
            c = zero
            powers[1].append(one*Q(1,2))
        attack.append(c)
        for j in range(2, order-n+2):
            powers[j].append(conv(powers[1], powers[j-1], n))
        taylor.append([pack({(p,i-j,l):v*comb(i,j) for (p,i,l),v in graph.items() if i>=j})
                       for j in range(max((i for _,i,_ in graph), default=0)+1)])
    return result


def slopes(order=9):
    # First enclose the chart itself on the path, then the box about each path point.
    # Interval reconstruction of coordinates loses correlation between d2,s1,s3.
    # The row bound below uses their exact cancellation on the path.
    axes = [tuple(int(i==j) for j in range(10)) for i in range(10)]
    charts = [tableau(domain(axis)) for axis in [*axes, middle_axis]]
    rows, weights = charts[0]
    nodes = [sum(row).v for row in rows]
    assert min(w.v for w in weights) > 0 and nodes[0] < nodes[1] < nodes[2]
    derivs = [low(order, rows, weights) for rows,weights in charts]
    for i in range(3):
        for j in range(4):
            drift = abs(f.t0*f.middle[i][j]) if j < 3 else Q(0)
            for axis, (rows, w) in zip(axes, charts):
                jet = rows[i][j] if j < 3 else w[i]
                drift += abs(jet.d)*(abs(f.delta0)/2 if axis[9] else tube)
            assert drift < raw_radius
    return derivs


def trace():
    rows, w = tableau(center)
    assert rows == f.center and w == f.weights0 and nodes0 == (0, Q(1,2), 1)
    # On the straight middle path nodes and Ac are constant. B4 and U4
    # are affine in t, so two rational identities identify the whole line.
    for t in (Q(0), f.t0):
        A = [[a+(t-f.t0)*m for a,m in zip(row,move)] for row,move in zip(rows,f.middle)]
        assert list(map(sum,A)) == list(nodes0)
        assert [dot(row,nodes0) for row in A] == [dot(row,nodes0) for row in rows]
        assert cubic(A,w) == 7*t/64
    gap = nodes0[2]-nodes0[0]
    for sigma in (Q(1), f.delta0):
        changed = [[a+sigma*n/gap for a,n in zip(row,(-1,0,1))] for row in rows]
        assert list(map(sum, changed)) == list(nodes0)
        assert dot(w,[dot(row,nodes0) for row in changed])-Q(1,6) == f.delta0+sigma
        # N*1=0 and N*c=1, so all fourth moments here are affine in sigma.
        assert cubic(changed,w) == 7*f.t0/64
    A, weights = f.neighborhood(raw_radius)
    c = list(map(sum, A))
    alpha = dot(weights, [v*v for v in c])/2-Q(1,6)
    assert 0 < 48*alpha < 2
    eta_min, eta_max = Q(1,2**20), Q(10201,10000*2**19)
    Bmax = arb(2)**128*(-arb(Q(131,1000))/eta_max).exp()
    assert 2*Bmax < abs(f.delta0)*eta_min**2/128
    assert 32*Bmax/eta_min**2 < abs(f.delta0)*Q(1,2**96000)
    print("Sharp fixed-node chain normal; the full physical history fits the strict trace margin.")
