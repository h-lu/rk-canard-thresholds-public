"""Signed estimates on the independent moment rectangle, using the physical source replay."""
from arithmetic import initialize
initialize()
from unittest.mock import patch

from flint import arb, fmpq as Q
from sympy import Matrix, Rational, cancel, diff, expand, ones, symbols

import diagram_signs


import source_replay as physical


mb = physical.moment_bounds
old, inner = mb.old, mb.inner
rat = physical.transfer.q
z_face = Q(2), rat("2.001")
target_d = Q(4, 3)
row_axes = (4, 6, 7, 8)  # A12, A32, A13-A23, A33-A23 in the order-two chart


def paired_root_identity():
    # Independent Taylor polynomials for the two wing differences. At a
    # common tangent, any common attack acceleration cancels after division.
    t, L, v, a = symbols("t L v a")
    gammas = symbols("gh gf", positive=True)
    sh, sf, tilt = symbols("sh sf tilt")
    gh, gf = gammas
    assert expand((sh-gh*tilt)/gh-(sf-gf*tilt)/gf-sh/gh+sf/gf) == 0
    normalized = []
    roots = []
    for name, gamma in zip(("h", "f"), gammas):
        b, c, d = symbols(f"b{name} c{name} d{name}")
        J = gamma*(v*t-L)+b*t**2/2+c*t*L+d*L**2/2
        affine = J.subs(L, v*t+a*t**2/2)
        normalized.append(diff(affine, t, 2).subs(t, 0)/gamma)
        curvature = (b+2*c*v+d*v**2)/gamma
        roots.append(curvature)
        assert expand(diff(J.subs(L, v*t+curvature*t**2/2), t, 2).subs(t, 0)) == 0
    assert expand(normalized[0]-normalized[1]-roots[0]+roots[1]) == 0
    y, e, k = symbols("y e k", positive=True)
    z = y*k/e
    for n in range(3, 45, 2):
        i = (n-1)//2
        for j in range(2, n+1):
            monomial = e**(j-4)*y**(i+1-j)*z**(j-2)
            assert expand(y*diff(monomial, y)-(i-1)*monomial) == 0
            assert expand(k*diff(monomial, k)-(j-2)*monomial) == 0
    print("Paired attack derivatives and both physical monomial directions pass.")


def fixed_node_chart():
    """Reconstruct both order conditions and the chain on an arbitrary row line."""
    t, w1, w3, c1, c3 = symbols("t w1 w3 c1 c3")
    origin = symbols("v1 v2 v3 s1 s3 delta")
    tangent = symbols("dv1 dv2 dv3 ds1 ds3 ddelta")
    v1, v2, v3, s1, s3, delta = (a+t*b for a, b in zip(origin, tangent))
    weights = Matrix([w1, 1-w1-w3, w3])
    c2 = (Rational(1, 2)-w1*c1-w3*c3)/weights[1]
    nodes, col, offsets = Matrix([c1, c2, c3]), Matrix([v1, v2, v3]), Matrix([s1, 0, s3])
    common = ((Rational(1, 6)+delta-c1/2-(c2-c1)*weights.dot(col))/(c3-c1)
              -weights.dot(offsets))
    last = offsets+ones(3, 1)*common
    matrix = Matrix.hstack(nodes-col-last, col, last)
    assert matrix*ones(3, 1) == nodes and weights.dot(nodes) == Rational(1, 2)
    assert cancel(weights.dot(matrix*nodes)-Rational(1, 6)-delta) == 0
    assert matrix.diff(t, 2).is_zero_matrix
    print("All six matrix coordinates preserve the two order conditions on each fixed-node chart.")


def center_trial():
    """q=1, d=4/3, zero passive offsets; direct rational physical stages."""
    rows = [[a+(target_d-1)*n for a, n in zip(row, (-1, 0, 1))]
            for row in inner.chain]
    with patch.object(inner, "chain", rows):
        _, trial = inner.solve(9)
    assert trial[3].to_dict()[0, 2]*old.r0**2*old.u**2/(old.C*old.e**2) == -3*target_d
    assert trial[5].to_dict()[0, 3] == old.gain0
    return trial


def face_weight(n, j, column):
    """Weight of a normalized coefficient at k=1/8, y=z/4.

    For the step derivative take the partial at fixed y before substituting.
    """
    i = (n-1)//2
    if column == "step":
        multiplier, exponent = j-2, i-2
    else:
        assert column == "slow"
        multiplier, exponent = i-1, i-1
    return (multiplier*old.e**(j-4)*Q(4)**(j-i-1)*mb.power(z_face, exponent))


def signed_face(scalar, jac):
    reference = center_trial()
    # The pivot is the physical coefficient lambda_53 along the middle row.
    pivot = jac[10][5, 3].d
    assert pivot > rat(".109")
    tube = old.tube
    scales = [tube if i != 9 else old.f.delta0 for i in range(10)]
    drift_q, drift_d = rat(".0001"), rat(".001")
    result = {}
    for column in ("step", "slow"):
        anchor, higher = arb(0), arb(0)
        q_column, d_column = arb(0), arb(0)
        passive = [arb(0) for _ in range(9)]
        for n in range(3, 45, 2):
            for j in range(2, n+1):
                if (n, j) in ((3, 2), (5, 3)):
                    continue
                weight = face_weight(n, j, column)
                scale = old.r0**(n-1)*old.u**j/old.C
                if n > 9:
                    higher += weight*scale*scalar[n].get((0, j), arb(0))
                    continue
                at_center = reference[n].to_dict().get((0, j), Q(0))
                anchor += weight*(scale*at_center+int((n, j) == (7, 4)))
                if j == 2:
                    # Exact chain column. Only the independent d derivative acts.
                    d_column += weight*scale*at_center/target_d
                    continue
                ratio = jac[10][n, j].d/pivot
                q_column += weight*scale*old.gain0*ratio
                for axis in (*range(5), 6, 7, 8, 9):
                    derivative = scales[axis]*(jac[axis][n, j].d-ratio*jac[axis][5, 3].d)
                    if axis == 9:
                        d_column += weight*scale*derivative
                    else:
                        passive[axis] += weight*scale*derivative

        true_tail = (rat("3.5e-41")/mb.min_divisor+2*mb.value_tail if column == "step"
                     else rat("7e-41")/mb.min_divisor+mb.value_tail)
        radius = sum(map(abs, passive))+drift_q*abs(q_column)+drift_d*abs(d_column)+true_tail
        reading = anchor+higher+arb(0, radius.abs_upper())
        result[column] = reading
        limits = (("-.000155", "-.000153", "1.2e-8", ".000141") if column == "step"
                  else ("-.000278", "-.000275", "7e-8", ".000131"))
        low, high, high_degree, variation = map(rat, limits)
        assert low < anchor < high and abs(higher) < high_degree and radius < variation
        print(column, "anchor", anchor.str(6), "higher", higher.str(4),
              "variation bound", radius.str(4), "signed upper bound", reading.upper().str(5))
    assert result["step"] < -rat(".00001")
    assert result["step"] > -rat(".00030")
    assert result["slow"] < -rat(".0001")


def moving_rows(scalar, jac):
    """Sum of the four normalized row sensitivities at fixed (q,d,w,c)."""
    pivot = jac[10][5, 3].d
    shape = old.d
    tube = old.tube
    collar = rat("1e-8")
    assert arb(collar*2*sum(l*l for l in range(1, 45))).exp() < rat("1.002")
    source = physical.transfer
    column = 2*source.first_jet(collar*10**20, source.bulk)[2]/(collar*source.divisor)
    assert column < rat("3.5e-35")
    bounds = []
    for axis in row_axes:
        direction = tuple(int(i == axis) for i in range(10))
        rows, weights = shape.tableau(shape.domain(direction))
        assert all(w.d == 0 for w in weights)
        assert max(sum(abs(a.d)*tube for a in row) for row in rows) < Q(1, 10**7)
        dt = abs(tube*jac[axis][5, 3].d/(old.f.t0*pivot))
        total = arb(0)
        for n in range(3, 45, 2):
            i = (n-1)//2
            for j in range(3, n+1):
                if (n, j) == (5, 3):
                    continue
                scale = old.r0**(n-1)*old.u**j/old.C
                if n <= 9:
                    ratio = jac[10][n, j].d/pivot
                    sensitivity = tube*abs(jac[axis][n, j].d-ratio*jac[axis][5, 3].d)*scale
                else:
                    # Center the interval before the degree-j cosine estimate.
                    radius = (scalar[n].get((0, j), arb(0))*scale).rad()
                    sensitivity = radius*2*sum(l*l for l in range(1, j+1))*(1+dt)
                weight = old.e**(j-4)*max(y**(i+1-j) for y in mb.y_box)*mb.core[1]**(j-2)
                total += weight*sensitivity
        total += (1+dt)*rat("3.5e-35")/mb.min_divisor
        bounds.append(total)
    total = sum(bounds)
    print("Absolute row gradient of F at fixed moments:", total.upper().str(6))
    assert total < rat(diagram_signs.row_bound)


def replay():
    # The existing source entry point rebuilds the real wings, the exact
    # right trace and the degree-44 coefficient balls. Retain those data.
    blocks = []
    original = old.scalars

    def retain(ref, attack, jac, radius, length, chain_width):
        scalar = original(ref, attack, jac, radius, length, chain_width)
        blocks.append((scalar, jac))
        return scalar

    paired_root_identity()
    fixed_node_chart()
    with patch.object(old, "scalars", retain):
        physical.replay()
    (coefficient_block,) = blocks
    signed_face(*coefficient_block)
    moving_rows(*coefficient_block)
    diagram_signs.verify()


if __name__ == "__main__":
    replay()
