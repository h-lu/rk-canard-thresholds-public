"""Check the cell cover and each observed stage component during a physical replay (Python 3.12+)."""
from itertools import product
from pathlib import Path
import sys

from flint import arb, ctx, fmpq as Q


def grid(a, b, n):
    return [(a + (b-a)*i/n, a + (b-a)*(i+1)/n) for i in range(n)]


def checkpoint(function, prefix):
    path = Path(function.__code__.co_filename)
    lines = [line for line, text in enumerate(path.read_text().splitlines(), 1)
             if text.lstrip().startswith(prefix)]
    if len(lines) != 1:
        raise ValueError(f"Expected one checkpoint in {path.name} for {prefix!r}")
    return lines[0]


def main(source):
    sys.path.insert(0, str(source / "finite-certificate"))
    import stages
    import entrance
    import physical_window

    assert __debug__ and ctx.prec == 256
    for admitted, left, right in (
        (stages.SLOW, Q(1, 2**20), Q(10201, 10000*2**19)),
        (stages.PARAM, Q(2835, 10000), Q(2861, 10000)),
    ):
        assert admitted.contains(left) and admitted.contains(right)
    phase = grid(Q(-546, 1000), Q(-86, 1000), 46)
    height = grid(Q(4, 100), Q(40, 100), 6)
    step = grid(Q(0), Q(5, 2), 8)
    expected = iter(product((-1, 1), phase, height, step))
    row_groups = partial_groups = cells = 0
    row_margin = arb(Q(1338065, 10**6))
    partial_margin = arb(Q(6767811, 10**6))
    stage_code = stages.physical_step.__code__
    cell_code = entrance.active_switch.__code__
    stages_checked = checkpoint(stages.physical_step, "Vbar = (U-1)*beta")
    cell_checked = checkpoint(entrance.active_switch, "count+=1")

    def observe(code, line):
        nonlocal row_groups, partial_groups, cells
        if code is stage_code and line == stages_checked:
            data = sys._getframe(1).f_locals
            # Both arrays are still the ones used by the two assertions.
            # This scalar line is reached once, after the five inclusions.
            resolvent, rates = data["resolvent"], data["rates"]
            assert len(resolvent) == 3 and len(rates) == 6
            assert all(sum(abs(v.v) for v in row) < row_margin for row in resolvent)
            assert all(abs(d) < partial_margin for v in rates for d in (v.x, v.w, v.p))
            row_groups += 1
            partial_groups += len(rates)
        elif code is cell_code and line == cell_checked:
            data = sys._getframe(1).f_locals
            wing, *intervals = next(expected)
            assert wing == data["j"] and cells == data["count"]
            for key, (left, right) in zip(("xi", "z", "k"), intervals, strict=True):
                ball = data[key]
                assert ball.contains(left) and ball.contains(right)
                assert ball.rad() < Q(51, 100) * (right-left)
            cells += 1

    monitor = sys.monitoring
    tool = monitor.PROFILER_ID
    monitor.use_tool_id(tool, "physical section component checks")
    monitor.register_callback(tool, monitor.events.LINE, observe)
    for code in (stage_code, cell_code):
        monitor.set_local_events(tool, code, monitor.events.LINE)
    try:
        physical_window.replay()
    finally:
        for code in (stage_code, cell_code):
            monitor.set_local_events(tool, code, 0)
        monitor.register_callback(tool, monitor.events.LINE, None)
        monitor.free_tool_id(tool)
    assert next(expected, None) is None and cells == 2*46*6*8
    assert (row_groups, partial_groups) == (7808, 46848), (row_groups, partial_groups)
    print(f"All {cells} completed cells enclose their prescribed rational endpoints.")
    print(f"All three row sums in {row_groups} resolvents < 1.338065.")
    print(f"All three first partials in {partial_groups} rate triples have modulus < 6.767811.")


if __name__ == "__main__":
    main(Path(__file__).resolve().parent)
