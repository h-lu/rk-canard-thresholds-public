"""Check the formal statements, physical inputs and certificate against their fingerprints."""
from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
STATEMENT = re.compile(
    r"\\begin\{(theorem|proposition|lemma|corollary|definition|remark)\}.*?\\end\{\1\}", re.S
)
DISPLAY = re.compile(r"\\begin\{(equation|align)\}.*?\\end\{\1\}", re.S)
LABEL = re.compile(r"\\label\{([^}]+)\}")
DISPLAY_KEYS = {
    "eq:physical-germ", "eq:physical-fold-conditions", "eq:physical-hatted-jets",
    "eq:physical-unfolding-determinant", "eq:rk-defect-coordinates",
    "eq:rk-comparator-data", "eq:rk-contained-inverse", "eq:fold-scaling",
    "eq:fold-jet-combinations", "eq:flow-slope-coefficient", "eq:threshold-coefficient",
    "eq:main-L0-definition", "eq:rank-one-response", "eq:Q10", "eq:Q10-projection",
    "eq:finite-green", "eq:section-response-coefficient", "eq:attack-field",
    "eq:finite-normalized", "eq:finite-tableau", "eq:finite-low", "eq:finite-jet-bound",
    "eq:physical-attack-bracket", "eq:finite-terminal-hessian", "eq:finite-curvature-transfer",
    "eq:finite-box", "eq:moment-box", "eq:finite-margins", "eq:finite-trace",
}


def protected_parts(sources):
    parts = {}
    for name, source in sources.items():
        for statement in STATEMENT.finditer(source):
            key = "statement/" + LABEL.search(statement[0])[1]
            if key in parts:
                raise ValueError(f"Duplicate statement {key}")
            parts[key] = statement[0]
        for display in DISPLAY.finditer(source):
            labels = LABEL.findall(display[0])
            if labels and labels[0] in DISPLAY_KEYS:
                parts["display/" + labels[0]] = display[0]
    body = sources["finite_thresholds"]
    finite = sources["appendix_finite"]
    parts["selection/inlet-and-tableau"] = body.split(r"\label{sec:finite-data}", 1)[1].split(
        r"\subsection", 1)[0]
    parts["selection/derived-inward-field-and-moments"] = finite.split(
        r"\label{supp:finite-input}", 1)[1].split(r"\subsection", 1)[0]
    parts["selection/physical-normalization"] = body.split(
        "To compare curvature on different slices, put", 1)[1].split(r"With \(\sigma=\log k\)", 1)[0]
    parts["selection/signed-enclosures"] = finite.split(r"\label{app:finite-signs}", 1)[1].split(
        "Here " + r"\(B_\eta\)", 1)[0]
    return {name: sha256(value.encode()).hexdigest() for name, value in parts.items()}


def main():
    source_names = re.findall(r"\\input\{([^}]+)\}", (HERE / "main.tex").read_text())
    sources = {name: (HERE / (name + ".tex")).read_text() for name in source_names}
    actual = protected_parts(sources)
    manifest = HERE / "certificate.sha256"
    actual["certificate/manifest"] = sha256(manifest.read_bytes()).hexdigest()
    for line in manifest.read_text().splitlines():
        expected_hash, name = line.split(maxsplit=1)
        if sha256((HERE / name).read_bytes()).hexdigest() != expected_hash:
            raise SystemExit(f"Certificate checksum mismatch for {name}")
    expected = {}
    for line in (HERE / "statement-fingerprints.sha256").read_text().splitlines():
        value, key = line.split()
        expected[key] = value
    failures = sorted(k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k))
    if failures:
        raise SystemExit("Fingerprint mismatch for " + ", ".join(failures))
    for group in ("statement", "display", "selection", "certificate"):
        print(f"{group}: {sum(k.startswith(group + '/') for k in actual)} fingerprints verified")


if __name__ == "__main__":
    main()
