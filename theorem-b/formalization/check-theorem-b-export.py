#!/usr/bin/env python3
"""Check just the theorem's transitive proof, starting from an empty kernel.

Run with no arguments for a clean build followed by these checks. An existing
verification directory from check-theorem-b.sh may instead be given as the
single argument. Only pinned Lean tools and the Python standard library are used.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

PROJECT = Path(__file__).resolve().parent
STATEMENT = "RKPilot.Physical.Statement"
THEOREM = "RKPilot.Physical.theoremB"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FROZEN = "03854749dc33a1ed015db65a9f02e80b4fe247385541c7d60211778f91fb9f99"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def clean_build():
    directory = None
    with subprocess.Popen(["bash", "check-theorem-b.sh"], cwd=PROJECT,
                          stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if line.startswith("Verification directory "):
                directory = Path(line.removeprefix("Verification directory ").strip())
        require(proc.wait() == 0 and directory, "Clean build failed")
    return directory


def run(args, output=None, *, errors=None, limit_mib=4096):
    """Run one tool at a time. On Linux cap resident memory, not mmap address space."""
    t = time.monotonic()
    peak = 0
    with subprocess.Popen(args, stdout=output, stderr=errors) as proc:
        status = Path(f"/proc/{proc.pid}/status")
        try:
            while proc.poll() is None:
                try:
                    lines = status.read_text().splitlines()
                except (FileNotFoundError, ProcessLookupError):
                    break
                for line in lines:
                    if line.startswith("VmHWM:"):
                        peak = max(peak, int(line.split()[1]))
                if peak > limit_mib * 1024:
                    raise SystemExit(f"Memory guard stopped {args[0]} at {peak} KiB")
                time.sleep(0.1)
            require(proc.wait() == 0, f"Failed {args}")
        finally:
            if proc.poll() is None:
                proc.terminate()
    memory = f", peak {peak} KiB" if peak else ""
    print(f"PASS {Path(args[0]).name} {args[1]} in {time.monotonic()-t:.1f}s{memory}", flush=True)


def required_definitions():
    """Read back the physical problem from the independent statement prefix."""
    for name in ("Plane", "Stages", "stepOutput", "SmallStep.Table", "SmallStep.inverseTable",
                 "SmallStep.orderTwo"):
        yield "RKPilot." + name
    for name in (
        "u", "b", "m", "width", "e", "cp", "eta", "radius", "attack", "response", "prey",
        "field", "weights", "nodes", "skew", "second", "middle", "raw", "t₀", "δ₀", "tableau",
        "Wing.sign", "Method", "lift", "orient", "sourceU", "physicalPoint", "inChart",
        "opening", "phase", "switched", "χ", "ψ", "inwardField", "completedField",
        "flight", "timeStep", "originalStep", "circleStepBase", "circleStep", "stripGraph",
        "flowInlet", "mapInlet", "overlap", "flowReading", "mapReading", "capture", "heightSplit",
        "matchingAt", "flowMatch", "mapMatch", "Lf", "Lh", "displacement", "Φ",
        "qRange", "dRange", "tRange", "yMin", "yMax", "yRange", "stepRange", "zStep", "kStep",
        "stepZeros", "stepSlope", "stepCurvature", "stationary", "pair", "signed", "retunes",
        "bothOrientations", "traceLaw", "simpleReadings", "realization", "sectionRegularity",
        "Statement",
    ):
        yield "RKPilot.Physical." + name


def required_theorems():
    """The named checks must occur in the theorem proof, not just in imported files."""
    prefix = "RKPilot.Physical.Finite."
    cert = prefix + "Pack.Certificate."
    for table in ("B", "W", "F0", "F1", "F2", "U0", "U1", "U2"):
        yield cert + "verified" + table
    for stage in ("F0", "F1", "F2", "G0", "G1", "G2"):
        for i in range(16):
            yield f"{cert}{stage}_{i}"
    for i in range(32):
        yield f"{cert}W_{i}"
    for name in ("spatial", "starts", "selection", "square", "basic", "tight", "full"):
        yield prefix + "Inner.Focus." + name
    for name in ("lift_moments", "lift_orderTwo", "normalized_domain", "physicalFactor_pos",
                 "physical_normalization", "physical_zero_iff", "crossing_at_root"):
        yield "RKPilot.Physical." + name
    for name in (
        "capture_iff", "Section.positive_attack", "flow_inlet_unique", "physical_arc",
        "flow_reading_iff", "Section.root", "Section.simple", "flow_realization", "flow_root_germ",
        "RK.Domain.contract", "RK.Domain.solution", "RK.Domain.selected_cont",
        "RK.Domain.selected_pos", "RK.Domain.isolated", "RK.Domain.continuation",
        "Circle.Setup.circle", "Circle.Setup.inlet_spec", "Circle.Setup.map_graph_unique",
        "Circle.Setup.covered", "Circle.Setup.landing_bound", "Circle.Setup.segment_visit",
        "Circle.Setup.segment_reading", "Circle.Setup.reading_iff", "Circle.Setup.terminal_germ",
        "Model.reading", "Model.anti", "Model.root", "Model.interior", "Model.simple",
        "Model.smooth_root", "Model.method_germ", "Series.Window.fast", "Series.Window.slow_rate",
        "Series.Window.descent", "Inner.Knobs.Allowed.shrink", "Carry.root_bound",
        "Inner.Focus.Ray.attack_bounds", "Scan.Bands.left", "Scan.Bands.right", "Scan.Bands.rise",
        "Scan.Bands.fall", "Scan.Bands.concave", "Scan.Family.critical", "Scan.Critical.identifies",
        "Scan.signed_contact", "Scan.Critical.signed_at", "Scan.Region.mark_gain",
        "Scan.Region.mark_unique", "Scan.Region.slow_derivative", "Scan.Region.step_derivative",
        "Scan.Region.slow_monotone", "Scan.Region.gain_monotone", "Scan.Region.through_gain",
        "Trace.response_of_trials", "Trace.selected_estimate", "Trace.trace_of_response",
        "Trace.Family.denominator", "Trace.Family.same", "Trace.Transfer.B_bounds",
        "Trace.Transfer.T_bound", "Trace.ratio_strict",
    ):
        yield prefix + name
    for name in ("Inner.Knobs.restoreF", "Inner.Knobs.restoreG", "Inner.Knobs.restoreW",
                 "Inner.Knobs.Allowed.attack_difference", "Series.Data.Order.derivatives",
                 "Inner.Focus.chosen_value", "Inner.Focus.Box.disk", "Inner.Focus.Panel.scaled_eq",
                 "Inner.Focus.flow_value", "Inner.Focus.step_value", "Inner.Focus.trial_eq",
                 "Inner.Focus.still_derivative", "Inner.Focus.Tracking.region",
                 "Inner.Focus.Tiny.Anchor.cubic_bound", "Carry.Corrected.reading",
                 "Pack.verify", "Pack.Limit.check", "Pack.Book.fits_cover", "Pack.Book.fits",
                 "Pack.Certificate.checked",
                 "Pack.Certificate.zeroF", "Pack.Certificate.zeroG", "Pack.Certificate.zeroW",
                 "Inner.Focus.Tiny.value", "Inner.Focus.Ray.read_tangent",
                 "Inner.Focus.Ray.read_curvature", "tracking", "region", "Trace.Family.limit",
                 "physical_realization", "physical_section_regularity", "physical_trace_law",
                 "Scan.Region.count", "Scan.Region.through_slow", "Scan.Region.face",
                 "Scan.Region.marked", "retune_of_signed", "orientations_of_signed", "step_cutoff"):
        yield prefix + name


def inspect_exports(statement, theorem):
    """Check the frozen prefix, exact target and axiom names without storing the DAG."""
    with statement.open("rb") as st, theorem.open("rb") as th:
        while block := st.read(1 << 20):
            require(block == th.read(len(block)), "Statement export differs in proof")
    required = set(required_theorems())
    missing = required.copy()
    expected = set(required_definitions())
    absent = expected.copy()
    names = {0: ""}
    axioms = set()
    targets = set()
    stmt_index = None
    prefix_end = statement.stat().st_size
    offset = 0
    with theorem.open("rb") as stream:
        for line in stream:
            if offset == 0:
                require(json.loads(line)["meta"]["lean"]["githash"] == COMMIT,
                        "Unexpected Lean version in export")
            offset += len(line)
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                part = obj.get("str", obj.get("num"))
                pre = names[part["pre"]]
                segment = str(part.get("str", part.get("i")))
                names[obj["in"]] = f"{pre}.{segment}" if pre else segment
            elif line.startswith(b'{"thm":'):
                missing.discard(names[json.loads(line)["thm"]["name"]])
            elif line.startswith(b'{"axiom":'):
                ax = json.loads(line)["axiom"]
                axioms.add(names[ax["name"]])
            elif offset <= prefix_end and line.startswith(b'{"def":'):
                definition = json.loads(line)["def"]
                absent.discard(names[definition["name"]])
                if offset < prefix_end:
                    continue
                stmt_index = definition["name"]
                require(names[stmt_index] == STATEMENT and not definition["levelParams"],
                        "Wrong final definition in the independent statement export")
            elif stmt_index is not None and line.startswith(b'{"const":'):
                obj = json.loads(line)
                if obj["const"] == {"name": stmt_index, "us": []}:
                    targets.add(obj["ie"])
    last = json.loads(line)["thm"]
    require(not last["levelParams"] and names[last["name"]] == THEOREM and last["type"] in targets,
            "The final declaration must be theoremB with type exactly Statement")
    require(axioms == AXIOMS, f"Unexpected exported axioms {axioms}")
    require(not absent, f"Missing definitions in frozen statement {sorted(absent)}")
    require(not missing, f"Named proof dependencies absent from the export {sorted(missing)}")
    print(f"PASS {len(expected)} named definitions in the frozen statement export")
    print(f"PASS {len(required)} named proof dependencies including 136 certificate and 7 ledger checks")
    print(f"PASS identical statement prefix of {prefix_end} bytes")
    print(f"PASS {THEOREM} : {STATEMENT}")
    print("PASS exported axioms", *sorted(axioms), flush=True)


STRICT = ("-j1", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false")


def export_target(binary, path, module, name):
    """Reject incomplete exports even if the exporter returns status zero."""
    diagnostics = path.with_suffix(".stderr")
    with path.open("xb") as out, diagnostics.open("xb") as err:
        run([binary / "leanexport", module, "--", name], output=out, errors=err)
    require(not diagnostics.stat().st_size, f"Unexpected export diagnostics in {diagnostics.resolve()}")
    require(path.stat().st_size > 0, f"Empty export for {name}")


def recheck_intervals(binary, external, export):
    """Recompile the only two LeanCert modules, with just the other packages on the path."""
    paths = [Path(p) for p in external.split(os.pathsep)]
    roots = [p for p in paths if (p / "LeanCert/Core/Interval.olean").is_file()]
    require(len(roots) == 1, "Expected the pinned LeanCert package")
    original = roots[0]
    package = original.parents[3]
    rebuilt = export / "rebuilt"
    rebuilt.mkdir()
    libraries = os.pathsep.join(str(p) for p in [rebuilt, *paths] if p != original)
    os.environ["LEAN_PATH"] = libraries
    for module in ("LeanCert.Core.Interval", "LeanCert.Core.IntervalRat.Basic"):
        base = Path(*module.split("."))
        source = base.with_suffix(".lean")
        obj = rebuilt / base.with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(package / source, source)
        run([binary / "lean", *STRICT, "-o", obj, source])
        run([binary / "leanchecker", "--verbose", module])
    run([binary / "lean", *STRICT, "--run", PROJECT / "CompareBImports.lean", original, rebuilt])
    return libraries


def check_nanoda(binary, theorem):
    """Optional third replay with the Rust checker in the pinned toolchain."""
    config = Path("nanoda.json")
    config.write_text(json.dumps({
        "export_file_path": str(theorem.resolve()),
        "use_stdin": False,
        "pp_to_stdout": True,
        "permitted_axioms": sorted(AXIOMS),
        "unpermitted_axiom_hard_error": True,
        "num_threads": 1,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }, indent=2) + "\n")
    log = Path("nanoda.log")
    with log.open("x") as output:
        run([binary / "nanoda_bin", config], output=output, limit_mib=6144)
    result = log.read_text().strip().splitlines()[-1]
    require(result.startswith("Checked ") and result.endswith(" declarations with no errors"), result)
    print(result, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", nargs="?", type=Path, help="a completed clean verification directory")
    parser.add_argument("--nanoda", action="store_true", help="also check the proof with nanoda_bin")
    args = parser.parse_args()
    build = (args.build or clean_build()).resolve()
    os.chdir(PROJECT)
    frozen = PROJECT / "RKPilot/StatementB.lean"
    require(hashlib.sha256(frozen.read_bytes()).hexdigest() == FROZEN, "Changed StatementB")
    require((build / "axioms.log").read_text().startswith("Checked "), "Incomplete axiom audit")
    for cwd in (PROJECT, build / "src"):
        subprocess.run(["sha256sum", "--check", "--quiet", build / "sources.sha256"],
                       cwd=cwd, check=True)

    os.environ.update(ELAN_TOOLCHAIN=(PROJECT / "lean-toolchain").read_text().strip(),
                      LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    require(subprocess.check_output(["lean", "--githash"], text=True).strip() == COMMIT,
            "Unexpected Lean compiler")
    binary = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    export = Path(tempfile.mkdtemp(prefix="export.", dir=build))
    print(f"Proof exports in {export}", flush=True)
    os.chdir(export)
    external = (build / "external").read_text().strip()
    libs = recheck_intervals(binary, external, export)
    libraries = str(build / "objects") + os.pathsep + libs
    os.environ["LEAN_PATH"] = libraries
    statement = Path("statement.ndjson")
    theorem = Path("theorem.ndjson")
    export_target(binary, statement, "RKPilot.StatementB", STATEMENT)
    export_target(binary, theorem, "RKPilot.TheoremB", THEOREM)
    inspect_exports(statement, theorem)
    subprocess.run(["sha256sum", statement, theorem], check=True)
    # These checks start from the exported terms alone, including the required
    # library proofs. They run sequentially to cap memory use on the integer tests.
    del os.environ["LEAN_PATH"]
    run([binary / "leanchecker", "--from-export", theorem], limit_mib=6144)
    with Path("lean4lean.log").open("x") as output:
        run([binary / "lean4lean", "--import", theorem], output=output, limit_mib=6144)
    result = Path("lean4lean.log").read_text().splitlines()[-1]
    require(result.startswith("checked ") and result.endswith(" declarations"), result)
    print(result, flush=True)
    if args.nanoda:
        check_nanoda(binary, theorem)

    # Alter one coefficient in a separate regression test. This test is
    # deliberately kept out of the theorem and its transitive imports.
    test = "CertificateBReadback"
    shutil.copyfile(PROJECT / f"{test}.lean", f"{test}.lean")
    # This directory also contains copies of the LeanCert sources. Search it
    # last so that they cannot shadow the freshly rebuilt LeanCert objects.
    os.environ["LEAN_PATH"] = libraries + os.pathsep + str(export)
    run([binary / "lean", *STRICT, "-o", f"{test}.olean", f"{test}.lean"])
    run([binary / "leanchecker", "--verbose", test])
    print("PASS proof from exports and certificate regression tests")


if __name__ == "__main__":
    main()
