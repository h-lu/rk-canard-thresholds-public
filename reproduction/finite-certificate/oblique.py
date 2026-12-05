"""Exact tree identities and uniform sign tests for the two-contact scan."""
from arithmetic import initialize
initialize()
from sympy import Matrix, Rational as R, diag, expand, ones, symbols, zeros


q_left, q_mid, q_right = R(3, 4), R(7, 8), R(1)
offset, ripple, ripple_slope = R(1, 10), R(1, 1000), R(1, 100)
line_slope = 8 * q_mid / 3
value, local, log_error, outer = R(".014"), R(".002"), R(".03"), R(".0005")
q_error, d_error = R(".092"), R(".182")


def line(q):
    return line_slope * q - R(403, 400)


def tableau():
    # Independent polynomials in both moments, before selecting the scan.
    q, d = symbols("q d")
    t0, delta0 = R(129, 150323855360), -R(1161, 461168601842738790400)
    base = Matrix([[2, -2, 0], [13, 12, -1], [12, 26, 10]]) / 48
    middle = Matrix([[0, 0, 0], [1, -2, 1], [0, 0, 0]])
    chain = Matrix([[-2, 2, 0], [-1, 0, 1], [0, -2, 2]])
    normal = ones(3, 1) * Matrix([[-1, 0, 1]])
    center = base + t0 * middle + delta0 * chain
    A = center + (q - 1) * t0 * middle + (d - 1) * delta0 * normal
    w = Matrix([1, 2, 1]) / 4
    c = A * ones(3, 1)
    c2, c3 = c.applyfunc(lambda x: x**2), c.applyfunc(lambda x: x**3)
    assert c == Matrix([0, R(1, 2), 1]) and sum(w) == 1 and w.dot(c) == R(1, 2)
    assert w.dot(c2) / 2 - R(1, 6) == R(1, 48)
    ac = A * c
    assert expand(w.dot(ac) - R(1, 6) - d * delta0) == 0
    B4 = w.dot(A * ac) - w.dot(ac) + R(1, 8)
    U4 = w.dot(c3 + A * c2 - c2 - 2 * diag(*c) * ac) / 6 + R(1, 24)
    assert expand((9 * B4 + 57 * U4) / 32 - q * 7 * t0 / 64) == 0
    def chart_readings(matrix):
        nodes = matrix * ones(3, 1)
        return Matrix([w[0], w[2], nodes[0], nodes[2], *matrix[:, 1],
                       matrix[0, 2] - matrix[1, 2], matrix[2, 2] - matrix[1, 2]])

    middle_readings = Matrix([0, 0, 0, 0, 0, -2, 0, -1, -1])
    chart_difference = chart_readings(A) - chart_readings(center)
    assert (chart_difference - (q - 1) * t0 * middle_readings).applyfunc(expand) == zeros(9, 1)
    assert A.subs(d, line(q)).diff(q, 2) == zeros(3)
    assert expand(4 * q**2 - 3 * line(q) - 4 * ((q - q_mid)**2 - offset**2)) == 0
    print("Both tree readings are polynomial identities; the central scan is a rational affine line.")


def fixed_trace_strip():
    # On the two faces D=+/-.01, the vertex lies inside the core. On the
    # positive face the first step derivative at every zero points across.
    width = R(".01")
    low, high = R(".72"), R("1.05")
    assert (2 * low)**2 < 3 * R(".7") - width
    assert (2 * high)**2 > 3 * R("1.45") + width
    assert R(".63") < low < high < 2 - R(".63")
    edge_distance = min(2 * low - 1, R(5, 2) - 2 * high)
    assert edge_distance > 0 and width - edge_distance**2 < -value
    v = R(1, 4)
    assert -4 * high + 6 * R(".7") * v < 0
    assert 1 - 4 * high * v + 3 * R(".7") * v**2 > outer
    assert width - local > R(".08")**2 and 2 * R(".08") > log_error
    # The inverse contact curve d=g(q) has g'=-Fq/Fd>1.
    assert 4 - q_error > 3 + d_error and -3 + d_error < 0
    print("The stationary-zero test also covers the full quadratic contact fixed-trace strip.")


def step_gates():
    assert R(".7") < line(q_left) - ripple < line(q_right) + ripple < R("1.45")
    assert R(".63") < q_left < q_right < 2 - R(".63")
    assert q_mid - q_left == q_right - q_mid
    end_height = 4 * ((q_right - q_mid)**2 - offset**2)
    assert end_height == R(".0225")
    max_disc = end_height + 3 * ripple
    min_edge_distance = min(2 * q_left - 1, R(5, 2) - 2 * q_right)
    assert min_edge_distance > 0 and max_disc - min_edge_distance**2 < -value
    # v=1/z <= 1/4 on the large-step piece. Bound -Q/z^2 from below.
    v = R(1, 4)
    assert -4 + 6 * R(".7") * v < 0
    assert 1 - 4 * v + 3 * R(".7") * v**2 > R(1, 8) > outer
    # Only value and first step derivative are needed on the three slices.
    assert -4 * offset**2 + 3 * ripple < -local
    assert end_height - 3 * ripple - local > R(".13")**2
    assert 2 * R(".13") - log_error > 0

    # Stationary zeros require |z-2q| < log_error/(2z), z>1.
    stationary_shift = log_error / 2
    disc_error = local + stationary_shift**2
    assert R(".093")**2 < offset**2 - (disc_error + 3 * ripple) / 4
    path_error = q_error + (line_slope + ripple_slope) * d_error + 3 * ripple_slope
    assert path_error < R(".55")
    assert 8 * R(".093") - 4 * stationary_shift - path_error > R(".13")
    assert 4 - 7 + path_error < 0 < 4 * R(5, 2) - 7 - path_error
    assert line_slope > ripple_slope
    # After counting, a contact is the sole zero of a nonpositive reading.
    # Comparing at the contact and at 2q improves |D| to < local.
    for amplitude, lower, upper in ((ripple, R(".0935"), R(".1061")),
                                     (0, R(".0974"), R(".1025"))):
        assert lower**2 < offset**2 - (local + 3 * amplitude) / 4
        assert upper**2 > offset**2 + (local + 3 * amplitude) / 4
        print(f"Loss in ({q_mid-upper}, {q_mid-lower}), recovery in "
              f"({q_mid+lower}, {q_mid+upper}).")
    scan_max = 8 * R(".1061") + 4 * stationary_shift + path_error
    assert R(".35")**2 * R("2.02") < 2 * R(".13")
    assert 2 * scan_max < R("1.22")**2 * R("1.98")
    print("Step counts are 2, 1, 0, 1, 2 throughout the slow and passive boxes.")


def slow_gate():
    q, z = symbols("q z")
    profile = 4 * q * z - 3 * line(q) - z**2
    zero = R(391, 400)
    assert expand(profile.subs(z, 2) - (q - zero)) == 0
    low, high = zero - local - 3 * ripple, zero + local + 3 * ripple
    assert q_left < low == R(".9725") and high == R(".9825") < q_right
    assert (zero - local, zero + local) == (R(".9755"), R(".9795"))
    assert 8 - 7 - R(".55") == R(".45")
    change = R(".02")
    cutoff = R(".99")
    assert 2 * (4 * cutoff - 4) + log_error < 0
    assert (2 + change) * (4 - 2 * (2 + change)) + log_error < 0
    assert cutoff - zero - 3 * ripple + (4 * cutoff - 4) * change - change**2 > local
    assert 4 * R(10201, 10000) > R(5, 2)

    # At y=1/2 the slow face is the upper simple step root when q=q_b.
    # Integrate the z derivative to z=2-change, then the scan derivative
    # from the second contact. The latter is bounded at the same probe.
    probe = 2 - change
    read_gain = change * (4 - 4 * high - change - log_error / probe)
    scan_upper = 4 * probe - 7 + R(".55")
    assert 4 * high - 4 + log_error / 2 < 0
    assert read_gain > scan_upper / 2200 > 0
    print("Closed slow window: entry in (.9725,.9825), over 1/2200 after recovery at y=1/2.")


if __name__ == "__main__":
    tableau()
    fixed_trace_strip()
    step_gates()
    slow_gate()
