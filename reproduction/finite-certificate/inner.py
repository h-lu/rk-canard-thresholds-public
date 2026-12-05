"""Finite physical-stage solve. Coefficients belong to QQ[X,h]; the table is at the target r."""
from arithmetic import initialize
initialize()
from flint import fmpq as Q, fmpq_mpoly_ctx

ctx = fmpq_mpoly_ctx.get(("X", "h"))
X, h = ctx.gens()
zero, one = ctx.constant(0), ctx.constant(1)
r0, eta0, u = Q(3,2048), Q(1,2**19), Q(2,5)
e = Q(1,32)
base = ((2,-2,0),(13,12,-1),(12,26,10))
middle = ((0,0,0),(1,-2,1),(0,0,0))
chain = ((-2,2,0),(-1,0,1),(0,-2,2))
# physical flow amplitudes rescaled from e=1/8; eta=(8/9)r^2.
t0 = Q(129,71680)*eta0/4
delta0 = -Q(1161,104857600)*eta0**2/16


def conv(a,b,n):
    return sum((a[i]*b[n-i] for i in range(max(0,n+1-len(b)), min(n+1,len(a)))),zero)


def reduce_normal(source):
    rem = source.to_dict()
    result = {}
    for n in range(source.degrees()[0],0,-1):
        for key in [k for k in rem if k[0]==n]:
            coeff = -rem.pop(key)/2
            result[n-1,key[1]] = coeff
            if n>=2:
                down = (n-2,key[1])
                rem[down] = rem.get(down,0)-coeff*(n-1)/2
    part,scalar = ctx.from_dict(result),ctx.from_dict(rem)
    assert part.derivative(0)/2-2*X*part+scalar == source
    return part,scalar


def solve(order, fitted=False):
    table = [[Q(base[i][j],48)+(0 if fitted else t0*middle[i][j]+delta0*chain[i][j])
              for j in range(3)] for i in range(3)]
    stage = [{key:[] for key in ("x","y","inv","gain","fast","slow","gap","drive","factor")}
             for _ in range(3)]
    graph,attack,derivs = [],[],[]
    powers = [[] for _ in range(order+3)]
    for n in range(order+1):
        graph.append(zero if n else X**2-one/2)
        attack.append(zero)
        for i,st in enumerate(stage):
            def step(key):
                if n==0:
                    return zero
                return h*sum((table[i][j]*stage[j][key][n-1] for j in range(3)),zero)
            st["x"].append((zero if n else X)+step("fast"))
            st["y"].append(graph[n]+step("slow"))
            st["inv"].append(conv(st["x"],st["inv"],n-1) if n else one)
            st["gain"].append((3*one-st["inv"][0])/2 if not n else -st["inv"][n]/2)
            st["gap"].append(conv(st["x"],st["x"],n)-st["y"][n])
            st["drive"].append(conv(st["x"],st["inv"],n)-conv(attack,st["gain"],n))
            st["factor"].append(one if not n else -st["y"][n-2] if n>=2 else zero)
            st["fast"].append(conv(st["gain"],st["gap"],n))
            st["slow"].append(conv(st["drive"],st["factor"],n))
        fast,slow = [(stage[0][k][n]+2*stage[1][k][n]+stage[2][k][n])/4 for k in ("fast","slow")]
        powers[1].append(fast)
        if n:
            defect = slow
            for i,ds in enumerate(derivs):
                for j in range(1,min(len(ds),n-i+2)):
                    defect -= ds[j]*h**(j-1)*powers[j][n-i-j+1]
            q,c = reduce_normal(defect)
            graph[n],attack[n] = q,c
            for st in stage:
                st["y"][n] += q
                st["gap"][n] -= q
                st["drive"][n] -= c
                st["fast"][n] -= q
                st["slow"][n] -= c
            powers[1][n] -= q
        else:
            assert slow == 2*X*fast
        for j in range(2,order+3):
            powers[j].append(conv(powers[1],powers[j-1],n))
        ds = [graph[n]]
        while ds[-1]:
            ds.append(ds[-1].derivative(0)/len(ds))
        derivs.append(ds)
    return graph,attack


def norm(poly,xmax,hmax):
    return sum((abs(c)*xmax**i*hmax**j for (i,j),c in poly.to_dict().items()),Q(0))
