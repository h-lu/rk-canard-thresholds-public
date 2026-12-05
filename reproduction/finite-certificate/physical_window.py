"""Rebuild the matched section, then test its fold across the closed slow interval."""
from arithmetic import initialize
initialize()
from unittest.mock import patch

from flint import arb, fmpq as Q

import coincidence as source

old, mb, joint, rat = source.old, source.mb, source.joint, source.rat
gain = Q(3, 4), 1 + Q(1, 75000)
chain, tree = source.d_box, source.t_box
stationary_z = rat("1.49"), rat("2.01")
face_z, face_y = source.two, source.face_y
d_middle = Q(4, 3)


def signed_radius(radius):
    return arb(0, arb(radius).abs_upper())


def physical_coefficients():
    """Keep the raw order-44 physical trial while replaying every marked-step test."""
    blocks = []
    rebuild = old.true_section

    def keep_raw():
        data = rebuild()
        blocks.append(data)
        return data

    with patch.object(old, "true_section", side_effect=keep_raw) as checked:
        source.replay()
        checked.assert_called_once_with()
    (reference, raw), = blocks
    center = source.rect.center_trial()
    # Bound low derivatives on complete segments from (1,4/3,0).
    with patch.object(source, "q_box", gain):
        columns = source.low_columns()

    def coefficients(q_span, d_span, axis=None):
        # Restrict just the evaluation offsets. The derivative bounds stay wide.
        with patch.object(source, "q_box", q_span):
            return source.coefficients(raw, reference, center, columns, d_span, tree, axis)

    return coefficients


def core_signs(coefficients):
    values = coefficients(gain, chain)
    d_col = coefficients(gain, chain, 1)
    q_col = coefficients(gain, chain, 0)
    with patch.object(source, "q_box", gain):
        source.full_scans(values, d_col)
    assert Q(1, 2) < gain[0] < 1 < gain[1] < Q(3, 2)
    # Pure moment rays use twice the real step radius in the trial norm.
    assert 2*old.u*old.e*mb.core[1]/old.y0 < rat(".15")
    true_moment = rat("7e-43")/mb.min_divisor
    assert abs(mb.remainder(values, mb.core, column="z")) + mb.step_tail < rat(".00061")
    assert abs(mb.remainder(values, mb.core, column="slow")) + mb.slow_tail < rat(".002")
    assert abs(mb.remainder(q_col, mb.core)) + true_moment < rat(".00032")
    assert abs(mb.remainder(d_col, mb.core)) + true_moment < rat(".000055")
    return q_col, d_col


def fold_slow_velocity(coefficients):
    # At F_z=0, the physical log-slow derivative equals the derivative at
    # fixed z. Subtract the two log directions BEFORE summing the enclosure.
    tail = rat("1.05e-40")/mb.min_divisor + mb.value_tail
    extent = None
    for q_lo, q_hi in mb.partition(gain, 8):
        radius = rat(".005")
        z_span = 2*q_lo-radius, 2*q_hi+radius
        assert stationary_z[0] < z_span[0] <= z_span[1] < stationary_z[1]
        d_span = (4*q_lo**2-radius**2-rat(".004"))/3, (4*q_hi**2+rat(".004"))/3
        assert chain[0] < d_span[0] <= d_span[1] < chain[1]
        coeff = coefficients((q_lo, q_hi), d_span)
        for y_span in mb.partition(mb.y_box, 12):
            velocity = signed_radius(tail)
            for (i, j), b in coeff.items():
                power = i+1-j
                if power:
                    velocity += power*b*mb.power(y_span, power)*mb.power(z_span, j-2)
            extent = velocity if extent is None else extent.union(velocity)
    assert rat("-.0003") < extent < rat("-.000005")
    g_slow = -extent/source.ball((rat("-3.001"), rat("-2.999")))
    assert -Q(1, 9000) < g_slow < -Q(1, 10**6)
    print("Actual log-slow column at all contacts and chain envelope velocity:",
          source.endpoints(extent), source.endpoints(g_slow))


def fold_moment_columns(q_col, d_col):
    # marked-step test's joint .25 log-step/affine-moment disk, now centered at ANY
    # possible stationary step. All real inlet/product constants are uniform.
    lo, hi = stationary_z
    k_lo, k_hi = old.e*lo/old.y1, old.e*hi/old.y0
    assert Q(1, 40) < k_lo < k_hi < Q(1, 6)
    stretch = arb(Q(1, 4)).exp()
    assert 2*old.u*k_hi*stretch < rat(".15") and k_hi*stretch < Q(1, 3)
    # Rays (log k,q) and (log k,d) have velocities (1,+/-1/2).
    assert Q(1, 2)*Q(1, 4) <= Q(1, 2)/4
    N_lo = old.C*k_lo**2*old.y0*old.e**2
    value_error = rat("7e-43")/N_lo
    mixed_error = (rat("1.5e-32")+2*rat("7e-43"))/(lo*N_lo)
    assert mixed_error < rat(".000045")

    f_d = -3+mb.remainder(d_col, stationary_z)+signed_radius(value_error)
    f_q = 4*source.ball(stationary_z)+mb.remainder(q_col, stationary_z)+signed_radius(value_error)
    f_zd = mb.remainder(d_col, stationary_z, column="z")+signed_radius(mixed_error)
    f_zq = 4+mb.remainder(q_col, stationary_z, column="z")+signed_radius(mixed_error)
    slope = f_zq-f_zd*f_q/f_d
    curvature = source.ball((rat("1.97"), rat("2.03")))
    assert rat("3.99") < slope < rat("4.01") and -13 < f_d*slope < -11
    assert rat("1.9") < slope/curvature < rat("2.1") and f_q > 5
    print("Gain slope at fixed matched height, moment determinant, dz_c/dq:",
          *(source.endpoints(v) for v in (slope, f_d*slope, slope/curvature)))


def marked_step(coefficients):
    q_hi = gain[1]
    q_near = rat(".9997"), q_hi
    near_z = Q(2), rat("2.001")
    near_y = tuple(z/4 for z in near_z)
    d_local = d_middle-rat(".003"), d_middle+rat(".003")
    # On k=1/8 the fixed-step slow derivative has leading term z(4q-2z).
    assert 8*(q_near[0]-1) < -rat(".002")
    assert near_z[1]*(4*q_hi-2*near_z[1]) < -rat(".002")
    assert mb.core[1]*(4*q_hi-2*mb.core[1]) < -rat(".2")
    assert (4*rat(".0003")*near_z[1]+(near_z[1]-2)**2+rat(".004"))/3 < rat(".003")
    values = coefficients(q_near, d_local)
    slow = 8*(q_hi-1)+mb.remainder(values, near_z, near_y, "slow")+mb.slow_tail
    assert slow < -rat(".000005")

    # The same d interval contains the contact at the high gain face.
    assert (4*(q_hi**2-1)+rat(".004")+rat(".005")**2)/3 < rat(".003")
    for q, sign in ((rat(".9999"), -1), (q_hi, 1)):
        f_z = (4*(q-1)+mb.remainder(coefficients((q, q), d_local), face_z, face_y, "z")
               +signed_radius(mb.step_tail))
        assert sign*f_z > rat(".000001")
    assert old.e*(2*gain[0]+rat(".005"))/old.y0 < Q(19, 200) < Q(1, 8)
    print("The fixed-step slow crossing is downward. All marked k in [19/200,1/8] are attained.")


def endpoint_order():
    # Bound the increase from the marked step to the peak on y=y_-.
    assert 4*max(abs(q-1) for q in gain)+rat(".01") < rat("2.03")/2
    assert rat("3.99")**2/(2*rat("2.03")*rat("3.001")) > Q(5, 4)
    assert rat("4.01")**2/(2*rat("1.97")*rat("2.999")) < Q(7, 5)
    # Compare that gain in d with the full slow decrease of g.
    log_span = arb(old.y1/old.y0).log()
    assert Q(5, 4)*(rat(".9999")-rat(".99"))**2 > log_span/9000
    assert Q(7, 5)*(gain[1]-rat(".9995"))**2 < log_span/10**6
    # The two chain derivatives in q are (4z+E_q)/(3-E_d) at
    # their own zeros. At the peak |z-2q| <= |E_z|/2.
    ed, eq, ez = rat(".000055"), rat(".00032"), rat(".00061")
    error = (2*ez+2*eq+Q(8, 3)*(1+gain[1])*ed)/(3-ed)
    assert error < rat(".00075")
    assert Q(8, 3)*(rat(".9995")-1)+error < 0
    print("Along the marked lower-face match, the upper-face contact has a unique gain in (.99,.9995).")


def replay():
    coefficients = physical_coefficients()
    q_col, d_col = core_signs(coefficients)
    fold_slow_velocity(coefficients)
    fold_moment_columns(q_col, d_col)
    marked_step(coefficients)
    endpoint_order()


if __name__ == "__main__":
    replay()
