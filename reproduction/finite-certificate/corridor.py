"""Rational implications of the signed enclosures proved in moment_bounds.py."""
from arithmetic import initialize
initialize()
from fractions import Fraction as R


left, middle, right = R(3, 4), R(7, 8), R(1)
size, slope, slope_failure = R(7, 960), R(".176"), R(29, 160)
size_failure = R(1497, 200000)
line_slope = R(7, 3)
peak_lo, peak_hi = -R(1, 1600), R(1, 2000)
face_lo, face_hi = -R(".00046"), R(".00030")
eq, ed, ez = R(".0005"), R(".00011"), R(".0009")
fold_slope_error, face_slope_error = R(".0009"), R(".0003")
curvature_lo, curvature_hi = R("1.98"), R("2.02")
face_center = R(391, 400)


def line(q):
    return line_slope * q - R(403, 400)


def baseline_disc(q):
    val = 4 * q**2 - 3 * line(q)
    assert val == 4 * (q-middle)**2 - R(1, 25)
    return val


def graphs():
    # Both normal graphs bracket vertically inside the order-two cover.
    assert 4*left**2 - 3*R(1, 2) + peak_lo > 0 > 4*right**2 - 3*R(3, 2) + peak_hi
    assert 8*left - 4 - 3*R(1, 2) + face_lo > 0 > 8*right - 4 - 3*R(3, 2) + face_hi
    assert 4*left - 2 - ez > 0 > 4*right - 5 + ez
    assert (2*ez + eq + R(8, 3)*ed) / (3-ed) < fold_slope_error
    assert (eq + R(8, 3)*ed) / (3-ed) < face_slope_error

    # Exclude the step exterior even for the failing constant-offset witness.
    ceiling = R(".008")
    assert size < size_failure < ceiling and R(".7") < line(left)-ceiling
    assert line(right)+ceiling < R("1.45") and R(".63") < left < right < 2-R(".63")
    assert baseline_disc(left) == baseline_disc(right) == R(".0225")
    assert baseline_disc(left)+3*ceiling-R(1, 2)**2 < -R(".014")
    inv_z = R(1, 4)
    assert -4+6*R(".7")*inv_z < 0 and 1-4*inv_z+3*R(".7")*inv_z**2 > R(".0005")
    assert baseline_disc(left)-3*size+peak_lo == 0  # the peak enclosure is strict
    assert baseline_disc(middle)+3*size+peak_hi < 0
    assert left-face_center+3*size+face_hi < 0 < right-face_center-3*size+face_lo

    # At any reachable contact |g-line| <= size.
    min_distance_sq = (R(1, 25)-3*size-peak_hi)/4
    assert R(8, 3)**2 * min_distance_sq > (slope+fold_slope_error)**2
    assert line_slope+slope_failure < R(8, 3)-face_slope_error
    assert line_slope-slope_failure > 0
    # At zero perturbation the signed peak also locates both affine scan affine contacts.
    assert R(".0993")**2 < (R(1, 25)-peak_hi)/4
    assert (R(1, 25)-peak_lo)/4 < R(".1008")**2
    # Transfer the transversality margin to the actual square-root coefficient
    # on affine scan's narrower perturbation box.
    assert R(".0955")**2 < (R(".04")-R(".003")-peak_hi)/4
    assert (R(".04")+R(".003")-peak_lo)/4 < R(".1045")**2
    low = (3-ed)*(R(8, 3)*R(".0955")-R(".01")-fold_slope_error)
    high = (3+ed)*(R(8, 3)*R(".1045")+R(".01")+fold_slope_error)
    assert R(".85")**2*curvature_hi < 2*low and 2*high < R(".94")**2*curvature_lo
    print("The two fold orientations and the slow entry pass on the enlarged corridor.")


def slow_scan():
    qb_lo, qb_hi = face_center-3*size-face_hi, face_center+3*size-face_lo
    assert middle < qb_lo == R(".955325") and qb_hi == R(".999835") < right
    cutoff, change = R(".9999"), R(".001")
    assert 2*(4*cutoff-4) + R(".00033") < 0
    assert (2+change)*(4-2*(2+change)) + R(".003") < 0
    # q >= cutoff, 2 <= z <= 2.001. Use E itself on the physical slow scan.
    assert cutoff-face_center-3*size+(4*cutoff-4)*change-change**2-R(".00047") > 0
    assert 4*R(10201, 10000) > R(5, 2)

    # At entry F(2)=0. Evaluate one step to its left at y=1/2.
    for a, dprime_min, gap in ((size, 0, R(1, 125000000)),
                               (R(".001"), line_slope-R(".01"), R(1, 750))):
        upper = face_center + 3*a - face_lo
        falling = 4*(1-upper)-R(".00013")
        speed = 8+eq-(3-ed)*dprime_min
        assert 0 < falling/curvature_hi < 1 and falling**2/(2*curvature_hi) > speed*gap
    print("The slow face is a descending simple root; the affine scan gap exceeds 1/750.")


def sharpness():
    # Pick a real interior contact on one fixed slice. Move the signed error
    # from its center-tableau anchor at the SAME z,y in the two chart directions.
    q = R(4713, 5000)
    assert R("1.18") < (4*q*q+peak_lo)/3 < (4*q*q+peak_hi)/3 < R("1.19")
    lower = -R(".000062") - (1-q)*eq - R(".19")*ed
    assert -3*size < baseline_disc(q)+lower
    assert baseline_disc(q)+peak_hi < 3*size
    assert abs(R(8, 3)*q-line_slope)+fold_slope_error < slope_failure

    # A single rational tableau at the right face has D>0 and a negative true peak.
    d = line(right)+size_failure
    disc = 4-3*d
    assert 0 < d-1 < R(1, 3) and disc > 0
    assert disc-R(".000088")+(d-1)*ed+ez**2/(2*curvature_lo) < 0
    assert size/size_failure > R(".97") and slope/slope_failure > R(".97")

    # A rising cubic on a short interval around the nominal loss crosses the
    # true g while its slope there can tend to infinity. It misses the slow mask.
    center, width = R(31, 40), R(1, 1000)
    assert center+width < middle and line_slope > R(8, 3)*(center+width)+fold_slope_error
    assert center+width-face_center+3*size < -face_hi
    bound = max(abs(baseline_disc(u)) for u in (center-width, center+width))
    assert bound + max(-peak_lo, peak_hi) < 3*size/2
    assert (3*R(1, 2)-R(1, 2)**3)/2 > R(1, 2)
    print("At the certified amplitude the sharp symmetric slope lies between .176 and 29/160.")
    print("The constant offset 1497/200000 removes the endpoint pair despite positive D.")


if __name__ == "__main__":
    graphs()
    slow_scan()
    sharpness()
