"""One coefficient enclosure for the entire order-two tableau ball."""
from arithmetic import initialize
initialize()
from math import comb

from flint import arb, arb_poly as Poly, ctx, fmpq as Q

from inner import base, middle, chain, t0, delta0, solve

radius = Q(1,2**63)
chain_width = Q(1,2**75)
inner_radius = Q(1,2**79)
weights0 = (Q(1,4),Q(1,2),Q(1,4))
center = [[Q(v,48)+t0*m+delta0*d for v,m,d in zip(a,b,c)]
          for a,b,c in zip(base,middle,chain)]


def neighborhood(size=radius):
    rad = arb(-size).union(arb(size))
    return [[a+rad for a in row] for row in center], [w+rad for w in weights0]


def conv(first,second,n):
    return sum((first[i]*second[n-i] for i in range(max(0,n+1-len(second)),
                                                    min(n+1,len(first)))),Poly())


def unpack(poly,stride):
    return {divmod(i,stride):v for i,v in enumerate(poly) if not v.is_zero()}


def pack(items,stride):
    poly = Poly()
    for (i,j),v in items.items():
        poly[i*stride+j] = v
    return poly


def solve_family(order, reference):
    """Lift the triangular physical-stage equations over real coefficient balls.

    X^i h^j is stored at i*(order+1)+j. Every product at r-degree n has
    h-degree at most n, including the translated Taylor coefficients.
    """
    rows, weights = neighborhood()
    chain_ratio = 1+arb(-chain_width).union(arb(chain_width))/delta0
    stride = order+1
    zero, one, half = Poly(), Poly([1]), arb(1)/2
    X = one.left_shift(stride)
    graph, attack, taylor = [], [], []
    powers = [[] for _ in range(order+2)]
    stages = [{k:[] for k in ("x","y","inv","gain","gap","drive","factor","fast","slow")}
              for _ in rows]

    def normal(source,n):
        # q'/2 - 2Xq + lambda = source. Descend in the spatial degree.
        rem = unpack(source,stride)
        assert all(i <= n+1 and j <= n for i,j in rem)
        result = {}
        for i in range(n+1,0,-1):
            for j in range(n+1):
                if (i,j) not in rem:
                    continue
                a = -rem.pop((i,j))/2
                result[i-1,j] = a
                if i >= 2:
                    rem[i-2,j] = rem.get((i-2,j),0)-(i-1)*a/2
        return result,rem

    def exact_columns(enclosure,ref,n,scalar):
        # h^0 is the flow recurrence; h^1 is zero by order two.
        known = ref.to_dict()
        assert all(j != 1 for _,j in known)
        terms = {}
        for i,j in enclosure.keys() | known.keys():
            assert i <= n and j <= n and (not scalar or i == 0)
            v = enclosure.get((i,j),arb(0))
            assert v.contains(known.get((i,j),0))
            if j == 0:
                v = arb(known.get((i,j),0))
            elif j == 1 or (scalar and n%2 == 0) or (not scalar and (i-n)%2 != 0):
                assert known.get((i,j),0) == 0
                v = arb(0)
            elif scalar and j == 2:
                # The bush tree is a spatial coboundary. The remaining
                # formal parameter response is linear in the chain moment.
                v = v.intersection(chain_ratio*known.get((i,j),0))
            elif scalar and n == j == 3:
                assert known.get((i,j),0) == 0 and v.contains(0)
                v = arb(0)
            if not v.is_zero():
                terms[i,j] = v
        return terms

    for n in range(order+1):
        for row,st in zip(rows,stages):
            def increment(key):
                return sum((v*col[key][n-1] for v,col in zip(row,stages)),zero).left_shift(1)
            st["x"].append(increment("fast") if n else X)
            st["y"].append(increment("slow") if n else X*X-one*half)
            st["inv"].append(conv(st["x"],st["inv"],n-1) if n else one)
            st["gain"].append(-st["inv"][n]*half if n else one)
            st["gap"].append(conv(st["x"],st["x"],n)-st["y"][n])
            st["drive"].append(conv(st["x"],st["inv"],n)-conv(attack,st["gain"],n))
            st["factor"].append(one if n == 0 else -st["y"][n-2] if n >= 2 else zero)
            st["fast"].append(conv(st["gain"],st["gap"],n))
            st["slow"].append(conv(st["drive"],st["factor"],n))
        if n:
            fast,slow = [sum((w*st[key][n] for w,st in zip(weights,stages)),zero)
                         for key in ("fast","slow")]
            powers[1].append(fast)
            source = slow
            for i,ds in enumerate(taylor):
                for j in range(1,min(len(ds),n-i+2)):
                    source -= (ds[j]*powers[j][n-i-j+1]).left_shift(j-1)
            graph_terms, scalar_terms = normal(source,n)
            graph_terms = exact_columns(graph_terms,reference[0][n],n,False)
            scalar_terms = exact_columns(scalar_terms,reference[1][n],n,True)
            q,c = pack(graph_terms,stride),pack(scalar_terms,stride)
            for st in stages:
                st["y"][n] += q
                st["gap"][n] -= q
                st["drive"][n] -= c
                st["fast"][n] -= q
                st["slow"][n] -= c
            powers[1][n] -= q
        else:
            graph_terms = {(2,0):arb(1),(0,0):arb("-0.5")}
            scalar_terms = {}
            c = zero
            powers[1].append(one*half)  # sum of weights is one
        graph.append(graph_terms)
        attack.append(c)
        for j in range(2,order-n+2):
            powers[j].append(conv(powers[1],powers[j-1],n))
        taylor.append([pack({(i-j,l):v*comb(i,j) for (i,l),v in graph_terms.items() if i >= j},
                            stride) for j in range(max((i for i,_ in graph_terms),default=0)+1)])
    return graph,[unpack(c,stride) for c in attack]
