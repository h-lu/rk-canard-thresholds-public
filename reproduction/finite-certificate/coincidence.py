"""Certify the two equations and their independent physical columns on the slow face."""
from arithmetic import initialize
initialize()
from unittest.mock import patch

from flint import arb, fmpq as Q

import joint_jet as joint

old, rect, mb, rat = joint.old, joint.rect, joint.mb, joint.rat
q_box, d_box, t_box = joint.q_box, joint.d_box, joint.t_box
d_center = Q(4, 3)
two = Q(2), Q(2)
face_y = old.y0, old.y0


def ball(pair):
    return arb(pair[0]).union(arb(pair[1]))


def endpoints(value):
    return f"({value.lower().str(7)}, {value.upper().str(7)})"


def low_columns():
    # Include the entire line segment back to (1,4/3,0).
    domains = [ball(q_box), ball(d_box), ball((0, t_box[1]))]
    jet = old.d.Jet
    weights = [jet(arb(w), arb(0)) for w in old.f.weights0]
    partials = []
    for axis in range(3):
        controls = [jet(x, arb(int(i == axis))) for i, x in enumerate(domains)]
        partials.append(old.d.low(9, joint.tableau(*controls), weights))
    return partials


def coefficients(raw, ref, center, columns, d_span, t_span, axis=None):
    """Finite E or its specified moment partial in the normalized monomial basis."""
    assert axis in (None, 0, 1, 2)
    offsets = ball(q_box)-1, ball(d_span)-d_center, ball(t_span)
    result = {}
    for n in range(3, 45, 2):
        i = (n-1)//2
        base = ref[n].to_dict()
        for j in range(2, n+1):
            if (n, j) in ((3, 2), (5, 3), (5, 4)):
                continue
            if j == 2:
                response = base.get((0, j), Q(0))
                a = response*(ball(d_span) if axis is None else int(axis == 1))
            elif n <= 9:
                if axis is None:
                    a = center[n].to_dict().get((0, j), Q(0))
                    a += sum(x*col[n, j].d for x, col in zip(offsets, columns))
                else:
                    a = columns[axis][n, j].d
            else:
                a = raw[n].get((0, j), arb(0))
                if axis is not None:
                    # The h^j coefficient is polynomial of degree <=j on
                    # each separate affine axis in the larger real cover.
                    halfwidth = Q(7, 4) if axis == 2 else Q(1, 2)
                    derivative = 2*sum(k*k for k in range(1, j+1))*a.rad()/halfwidth
                    a = arb(0, derivative.abs_upper())
            b = a*old.r0**(n-1)*old.u**j/old.C + int(axis is None and (n, j) == (7, 4))
            result[i, j] = b*old.e**(j-4)
    return result


def tails(coeff):
    value, log_step, log_slow, large = [arb(0) for _ in range(4)]
    for (i, j), b in coeff.items():
        raw = b*old.e**(4-j)
        small = abs(raw)*old.y1**(i-1)*old.K**(j-2)/old.e**2
        value += small
        log_step += (j-2)*small
        log_slow += (i-1)*small
        if (i, j) == (3, 6):
            raw += Q(2, 3225)
        large += abs(raw)*max(y**(i-3) for y in mb.y_box)*max(k**(j-4) for k in (old.K, old.H))
    min_k = old.e/(4*old.y1)
    def N(k):
        return old.C*k**2*old.y0*old.e**2
    value += mb.value_tail
    log_step += rat("3.5e-41")/N(min_k)+2*mb.value_tail
    log_slow += rat("7e-41")/N(Q(1, 8))+mb.value_tail
    large += rat("1e-38")/(old.C*old.y0**3*old.K**2)
    print("Full small-step value, outer log-step/slow, large-step signed remainder:",
          *(v.upper().str(5) for v in (value, log_step, log_slow, large)))
    assert value < rat(".1") and log_step < rat(".2") and log_slow < rat(".2") and large < rat(".05")
    assert old.K == Q(1, 4) and old.H == Q(5, 2)
    lo, hi = q_box
    assert 4*hi/4-3*d_box[0] < -rat(".1")
    assert 16*(hi-1)-3*d_box[0] < -rat(".1") and 4*hi-8 < 0
    assert 1-hi+3*d_box[0]/16 > rat(".05") and -4*hi+6*d_box[0]/4 < 0
    assert min(z*(4*lo-2*z) for z in (Q(1, 4), Q(1))) > rat(".2")
    assert Q(5, 2)*(4*hi-5) < -rat(".2")


def full_scans(coeff, dcol):
    tails(coeff)
    core = mb.core
    rem = mb.remainder
    value = abs(rem(coeff, core))+mb.value_tail
    dz = abs(rem(coeff, core, column="z"))+mb.step_tail
    dy = abs(rem(coeff, core, column="slow"))+mb.slow_tail
    curvature = sum(abs(b)*(j-2)*(j-3)*max(y**(i+1-j) for y in mb.y_box)*core[1]**(j-4)
                    for (i, j), b in coeff.items() if j >= 4)
    curvature += (rat("1.5e-32")+5*rat("3.5e-43"))/mb.min_divisor+6*mb.value_tail
    ed = abs(rem(dcol, core))+rat("7e-43")/mb.min_divisor
    print("Core E, E_z, log-slow E, E_zz, E_d:",
          *(v.upper().str(5) for v in (value, dz, dy, curvature, ed)))
    assert value < rat(".004") and dz < rat(".01") and dy < rat(".015")
    assert curvature < rat(".03") and ed < rat(".001")
    lo, hi = q_box
    assert 4*lo-2 > rat(".01") and 4*hi-5 < -rat(".01")
    assert 4*lo**2-3*d_box[0] > rat(".004") and 4*hi**2-3*d_box[1] < -rat(".004")
    assert 8*lo-4-3*d_box[0] > rat(".004") and 8*hi-4-3*d_box[1] < -rat(".004")
    assert 4*old.y1 > 4 and old.e*4/old.y0 == old.K


def verify_face(make, mixed):
    rem = mb.remainder
    edge = rat("2.01")
    # On k=1/8, z=4y. Only possible slow matches in the first
    # strip need the centered calculation.
    assert (4*edge*joint.q_width+(edge-2)**2+rat(".004"))/3 < rat(".002")
    d_local = d_center-rat(".002"), d_center+rat(".002")
    near = Q(2), edge
    slow = rem(make(d_local, t_box), near, tuple(z/4 for z in near), "slow")+mb.slow_tail
    assert edge*(4*q_box[1]-2*edge) < -rat(".015")
    slow += 2*(4*q_box[1]-4)
    print("Signed fixed-step log-slow upper bound by the lower face:", slow.upper().str(6))
    assert slow < -rat(".00001")

    for t, side in zip(t_box, (-1, 1)):
        Ez = rem(make(d_local, (t, t)), two, face_y, "z")
        slope = 4*(ball(q_box)-1)+Ez+arb(0, mb.step_tail)
        print("Boundary step slope on t =", str(t), endpoints(slope))
        assert side*slope > rat(".00001")

    N = old.C*old.y0*old.e**2/64
    dcol, tcol = make(d_local, t_box, 1), make(d_local, t_box, 2)
    Fd = -3+rem(dcol, two, face_y)+arb(0, rat("7e-43")/N)
    Ft = rem(tcol, two, face_y)+arb(0, rat("3.5e-43")/N)
    Fzd = rem(dcol, two, face_y, "z")+arb(0, mixed["d"])
    Fzt = rem(tcol, two, face_y, "z")+arb(0, mixed["t"])
    slope_on_face = Fzt - Fzd*Ft/Fd
    det = Fd*slope_on_face
    print("F_d, F_t, F_zd, F_zt:", *(endpoints(v) for v in (Fd, Ft, Fzd, Fzt)))
    print("Derivative on the boundary zero and moment Jacobian:", endpoints(slope_on_face), endpoints(det))
    assert rat("-3.001") < Fd < rat("-2.999")
    assert rat(".00009") < Ft < rat(".00012")
    assert rat(".00012") < slope_on_face < rat(".00017")
    assert -rat(".00052") < det < -rat(".00035")
    qcol = make(d_local, t_box, 0)
    Fq = 8+rem(qcol, two, face_y)+arb(0, rat("7e-43")/N)
    Fzq = 4+rem(qcol, two, face_y, "z")+arb(0, mixed["q"])
    motion = -(Fzq-Fzd*Fq/Fd)/slope_on_face
    assert -35000 < motion < -23000
    print("Slope of the coincidence curve dt_c/dq:", endpoints(motion))
    # Uniform quadratic separation away from t_c and its limiting coefficient.
    assert rat(".01")+4*joint.q_width < Q(1, 2)*rat("2.03")
    assert rat(".00012")**2/(2*rat("2.03")*rat("3.001")) > rat("1e-9")
    assert rat(".00017")**2/(2*rat("1.97")*rat("2.999")) < rat("3e-9")


def replay():
    mixed = joint.verify()
    blocks = []
    original = old.true_section

    def retain_raw():
        ref, raw = original()
        blocks.append((ref, raw))
        return ref, raw

    # Keep the original RAW 2^-28 degree-44 box. The later tableau chart low-degree
    # tightening uses a different passive tube and is rebuilt here.
    with patch.object(old, "true_section", side_effect=retain_raw) as checked:
        joint.chart.verify()
        checked.assert_called_once_with()
    (ref, raw), = blocks
    center, jac = rect.center_trial(), low_columns()

    def make(d_span, t_span, axis=None):
        return coefficients(raw, ref, center, jac, d_span, t_span, axis)

    full_scans(make(d_box, t_box), make(d_box, t_box, 1))
    verify_face(make, mixed)
    print("One transverse stationary lower-face match for every q in the certified strip.")


if __name__ == "__main__":
    replay()
