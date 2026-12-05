"""Resolvent form of the physical RK stages on each inward wing."""
from arithmetic import initialize
initialize()
from functools import cache

from local import Jet, Q, arb, box, sym, dot, table, weights, u, b, a0, m, w0, PARAM, W

K = Q(5, 2)
SLOW = box(Q(1,2**20),Q(1,2**19)*Q(101,100)**2)


@cache
def matrix_data(j):
    rows, nodes = table(j)
    assert all(sum(abs(x) for x in row) < arb("1.001") for row in rows)
    tr = sum(rows[i][i] for i in range(3))
    # adj(T) and the polynomial adj(I-yT) work for either orientation.
    adj = [[rows[(n+1)%3][(i+1)%3]*rows[(n+2)%3][(i+2)%3]
            - rows[(n+2)%3][(i+1)%3]*rows[(n+1)%3][(i+2)%3]
            for n in range(3)] for i in range(3)]
    minors = sum(adj[i][i] for i in range(3))
    det = sum(rows[0][i]*adj[i][0] for i in range(3))
    return rows, nodes, tr, adj, minors, det


def inverse(j, y):
    rows, _, tr, adj, minors, det = matrix_data(j)
    den = 1+y*(-tr+y*(minors-y*det))
    assert den.v > 0
    reciproc = den.inv()
    return [[(int(i==n)+y*(rows[i][n]-int(i==n)*tr+y*adj[i][n]))*reciproc
             for n in range(3)] for i in range(3)]


def physical_step(j, ub, vb, k, eta=SLOW, p=PARAM):
    U, v, p = Jet(ub,x=1), Jet(vb,w=1), Jet(p,p=1)
    rows, nodes, *_ = matrix_data(j)
    sigma = j*k
    den = b+U
    f = (1-U)*den
    f1 = 2*(u-U)
    q = U/den
    resolvent = inverse(j, sigma*q*f1)
    assert all(sum(abs(entry.v) for entry in row) < 3 for row in resolvent)
    columns = [sum(row) for row in resolvent]
    V = [(U-1)*c for c in columns]
    beta = dot(weights,columns)
    l = (U-1)*w0
    g = f1*l
    w = w0+v
    M = f/U*w
    a = a0+eta*p
    assert abs(f.v)<arb(".37") and abs(f1.v)<arb(".43")
    assert 1/q.v<arb("2.1") and abs(M.v)<1
    F0 = [l+v*val for val in V]
    d0 = [dot(row,F0) for row in rows]

    def initial():
        rad = sym(1024)
        der = sym(16384)
        return Jet(rad,der,der,der)

    fast = [initial()]*3
    slow = [initial()]*3
    for iteration in range(5):
        td = [dot(row,fast) for row in rows]
        ds = [d+eta*t for d,t in zip(d0,td)]
        us = [U+eta*sigma*d for d in ds]
        qs = [z/(b+z) for z in us]
        dq = [sigma*b*d/(den*(b+z)) for d,z in zip(ds,us)]
        ss = [c*g+eta*dot(row,slow) for row,c in zip(rows,nodes)]
        # Substitute the newly enclosed slow vector before the frozen fast solve.
        slow = [(a0*q1+p*qi)*f+(a*qi-m)*(M+sigma*si)
                for q1,qi,si in zip(dq,qs,ss)]
        rhs = [q1*f0/q+eta*q1*sigma*f1*t-qi*(sigma*dot(row,slow)+k*k*d*d)
               for q1,f0,t,qi,row,d in zip(dq,F0,td,qs,rows,ds)]
        fast = [dot(row,rhs) for row in resolvent]
        if iteration==0:
            rates = fast + slow
            assert all(abs(rate.v) < 1024 for rate in rates)
            assert all(abs(partial) < 16384 for rate in rates
                       for partial in (rate.x, rate.w, rate.p))
            assert all(abs(d.v)<3 and abs(fz.v)<3 and abs(si.v)<2
                       for d,fz,si in zip(ds,F0,ss))
            assert all(z.v+b>arb(".38") and abs(qi.v)<arb(".8") and abs(q1.v)<11
                       and abs(a.v*qi.v-m)<1 for z,qi,q1 in zip(us,qs,dq))
    Vbar = (U-1)*beta
    A = l+v*Vbar+eta*dot(weights,fast)
    target = U+eta*sigma*A
    fnew = (1-target)*(b+target)
    D = f1*q*beta
    R = target/fnew*(dot(weights,slow)-f1*dot(weights,fast)+sigma*A*A)
    R += A*w*(f/U-f1+sigma*eta*A)/fnew
    R -= f1*Vbar*v*sigma*A*(f-U*f1+U*sigma*eta*A)/(f*fnew)
    return A, D, R, beta
