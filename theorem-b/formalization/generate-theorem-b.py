#!/usr/bin/env python3
"""Reproduce the optional input to the Lean checks of Theorem B.

Requires python-flint. With no arguments, compare the regenerated files byte
for byte. To inspect a separate copy, pass --output NEW_DIRECTORY. This program
is not called by the Lean build. All input words and identities are checked by
the proofs in RKPilot/Finite, regardless of how the words were obtained.
"""

import argparse
from collections import defaultdict
from itertools import product
from pathlib import Path

from flint import fmpq as Q, fmpq_mpoly_ctx

HERE = Path(__file__).resolve().parent / "RKPilot" / "Finite"
ORDER = 24
R = fmpq_mpoly_ctx.get(tuple("xhpTrd"))
X, H, GAIN, MOMENT, MIDDLE, CHAIN = R.gens()
ZERO, ONE = R.constant(0), R.constant(1)
STAGES = range(3)
RAW = ((2, -2, 0), (13, 12, -1), (12, 26, 10))
SKEW = (-1, 0, 1)
SECOND = (1, -2, 1)
MID = (0, 1, 0)


def tableau(i, j):
    """The grades of the three summands are 0, 4 and 8 respectively."""
    return (ONE * Q(RAW[i][j], 48),
            (MIDDLE * MID[i] + GAIN) * SECOND[j] - MOMENT * SKEW[i] * SKEW[j],
            CHAIN * SKEW[j] - Q(147, 43) * MIDDLE**2 * SKEW[i] * SECOND[j])


def convolution(a, b, n):
    return sum((a[i] * b[n-i] for i in range(max(0, n+1-len(b)), min(n+1, len(a)))), ZERO)


def split(poly):
    """Express poly as -2 X times q plus q'/2 plus a constant in X."""
    rem = poly.to_dict()
    quotient = {}
    for a in range(poly.degrees()[0], 0, -1):
        for key in [k for k in rem if k[0] == a]:
            c = -rem.pop(key) / 2
            if not c:
                continue
            quotient[(a-1,) + key[1:]] = c
            if a >= 2:
                lower = (a-2,) + key[1:]
                rem[lower] = rem.get(lower, 0) - c * (a-1) / 2
    return R.from_dict(quotient), R.from_dict(rem)


def trial():
    """Solve recursively for graph, attack and rates in rational polynomials.

    Lists here are indexed by grade before replacing powers of the slow scale.
    The translated graph is expanded with divided derivatives and powers of
    the actual mean fast stage. The truncation and its error are dealt with
    in Lean separately.
    """
    matrix = {g: [[tableau(i, j)[g//4] for j in STAGES] for i in STAGES]
              for g in (0, 4, 8)}
    stages = [{key: [] for key in ("x", "y", "inv", "gain", "gap", "a", "b", "F", "G")}
              for _ in STAGES]
    powers = [[] for _ in range(ORDER + 3)]
    graph, attack, derivatives = [], [], []
    for n in range(ORDER + 1):
        graph.append(ZERO if n else X**2 - ONE/2)
        attack.append(ZERO)
        for i, row in enumerate(stages):
            def increment(field):
                return H * sum((a[i][j] * stages[j][field][n-1-g]
                                for g, a in matrix.items() if n > g for j in STAGES), ZERO)

            row["x"].append(increment("F") if n else X)
            row["y"].append(graph[n] + increment("G"))
            row["inv"].append(convolution(row["x"], row["inv"], n-1) if n else ONE)
            row["gain"].append(-row["inv"][n]/2 if n else ONE)
            row["gap"].append(convolution(row["x"], row["x"], n) - row["y"][n])
            row["a"].append(convolution(row["x"], row["inv"], n)
                            - convolution(attack, row["gain"], n))
            row["b"].append(-row["y"][n-2] if n > 1 else (ZERO if n else ONE))
            row["F"].append(convolution(row["gain"], row["gap"], n))
            row["G"].append(convolution(row["a"], row["b"], n))

        fast, slow = [(stages[0][k][n] + 2*stages[1][k][n] + stages[2][k][n])/4
                      for k in ("F", "G")]
        powers[1].append(fast)
        if n:
            residual = slow
            for i, ds in enumerate(derivatives):
                for j in range(1, min(len(ds), n-i+2)):
                    residual -= ds[j] * H**(j-1) * powers[j][n-i-j+1]
            q, c = split(residual)
            graph[n], attack[n] = q, c
            for row in stages:
                row["y"][n] += q
                row["gap"][n] -= q
                row["a"][n] -= c
                row["F"][n] -= q
                row["G"][n] -= c
            powers[1][n] -= q
        for j in range(2, ORDER-n+3):
            powers[j].append(convolution(powers[1], powers[j-1], n))
        ds = [graph[n]]
        while ds[-1]:
            ds.append(ds[-1].derivative(0) / len(ds))
        derivatives.append(ds)

    result = {"W": [ONE/2] + [-q for q in graph[1:]], "B": [ZERO] + attack}
    for i, row in enumerate(stages):
        result[f"F{i}"] = row["F"]
        result[f"U{i}"] = [ZERO] + [2*X*f - g for f, g in zip(row["F"], row["G"])]
    return result


def address(s, p, t, r, d):
    return s + 13*(p + 7*(t + 7*(r + 7*d)))


def tree(rows):
    if len(rows) == 1:
        key, cells = rows[0]
        return f"(.leaf {key} [{','.join(map(str, cells))}])"
    mid = len(rows)//2
    return f"(.branch {rows[mid][0]}\n {tree(rows[:mid])}\n {tree(rows[mid:])})"


def encode(name, polynomials):
    """Scale to integer coefficients, then pack powers as in Pack.Book."""
    rows = defaultdict(list)
    for n, poly in enumerate(polynomials[:ORDER+1]):
        for exponents, coefficient in sorted(poly.to_dict().items(), reverse=True):
            x, h, p, t, r, d = map(int, exponents)
            slow_grade = n - x - 4*(p+t+r+2*d)
            if slow_grade < 0 or slow_grade % 2 or x >= 32 or h >= 32:
                raise ValueError((name, n, exponents))
            s = slow_grade//2
            coeff = coefficient * 2**x * 16**s * 12**h * 43**r
            if name[0] in "WF":
                coeff *= 2
            if coeff.denominator != 1:
                raise ValueError(f"non-integral coefficient in {name}")
            signed = 2*abs(int(coeff)) + (coeff < 0)
            rows[address(s, p, t, r, d)].append((signed*32 + x)*32 + h)
    return rows


NS = "RKPilot.Physical.Finite.Pack.Certificate"
MOD = "RKPilot.Finite.Certificate"


def data_module(name, rows):
    cap = {"B": 50000000, "W": 40000000000, "U": 1100000000, "F": 20000000000}[name[0]]
    return f"""module
public import RKPilot.Finite.PackLookup

/-! Sparse integer coefficients of the local trial. -/
@[expose] public section
namespace {NS}
noncomputable section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def data{name} : Tree :=
 {tree(sorted(rows.items()))}

def book{name} := data{name}.book

theorem verified{name} : Book.approved book{name} {cap} = true := by decide +kernel

end
end {NS}
"""


# Each row (p,t,r,d) is assigned to a graph check by the following fixed
# load-balancing schedule. No correctness property of this schedule is used.
# Pack.by_graph works for every function from Key to Fin 32.
SCHEDULE = (
    13, 20, 21, 7, 13, 19, 31, 25, 27, 7, 26, 29, 29, 4, 30, 6,
    13, 19, 21, 13, 19, 6, 4, 24, 10, 5, 29, 6, 25, 21, 7, 5,
    28, 10, 5, 23, 6, 16, 28, 16, 5, 23, 5, 16, 7, 30, 6, 30,
    6, 7, 14, 20, 31, 14, 20, 6, 6, 27, 11, 5, 30, 6, 15, 21,
    6, 0, 24, 1, 4, 23, 5, 7, 21, 2, 4, 22, 4, 12, 5, 23,
    4, 30, 5, 6, 26, 18, 7, 8, 29, 11, 5, 27, 6, 9, 28, 3,
    4, 22, 4, 12, 5, 22, 4, 28, 4, 6, 17, 15, 17, 5, 27, 5,
    18, 6, 24, 4, 28, 4, 6, 17, 7, 30, 6, 18, 5, 6, 8, 7,
    7, 7,
)


def graph_partition():
    rows = ((p, t, r, d) for p, t, r, d in product(range(7), range(7), range(7), range(4))
            if p+t+r+2*d <= 6)
    table = sum(j << (5*(address(0, *row)//13))
                for j, row in zip(SCHEDULE, rows, strict=True))
    return f"""module
public import RKPilot.Finite.PackGraph

/-! Partition the coefficient checks into slices to limit peak memory in the kernel. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def graphSlice (i : Key) : Fin 32 :=
  ⟨(0x{table:x} >>> (5 * (index i / 13))) % 32, Nat.mod_lt _ (by decide)⟩

def graphBatch (v : Code) (j : Fin 32) : Bool :=
  (keys.filter fun i => graphSlice i == j).all fun i => v i % modulus i == 0

theorem by_graph (v : Code) (h : ∀ j, graphBatch v j = true) : test v = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact List.all_eq_true.mp (h (graphSlice i)) i (List.mem_filter.mpr ⟨hi,by simp⟩)

end Pack

end
end RKPilot.Physical.Finite
"""


def check_modules(name):
    if name == "W":
        root, dependency, term = "Graph", "PackPartition", "data.checkW.code"
        batch, combine, depth, budget = "graphBatch", "by_graph", 32000, 50000000
        comment = "Exact check of the translated polynomial, split into disjoint coefficient sets."
        groups = [[j] for j in range(32)]
    else:
        root, dependency = f"Stage{name}", "PackBatch"
        term = f"(data.check{name[0]} {name[1]}).code"
        batch, combine, depth, budget = "batch", "by_batch", 24000, 30000000
        comment = "A bounded portion of the exact stage residual check."
        groups = [[0], [1], [2], range(3, 7), [7], [8], range(9, 16)]

    header = f"""
/-! {comment} -/
@[expose] public section
namespace {NS}
set_option maxRecDepth {depth}
set_option maxHeartbeats {budget}
"""
    if name == "W":
        header += "\n"
    footer = f"\nend {NS}\n"
    imports = ""
    cases = ""
    for index, group in enumerate(groups):
        part = f"{root}Part{index}"
        imports += f"public import {MOD}.{part}\n"
        checks = ""
        for j in group:
            checks += f"theorem {name}_{j} : {batch} {term} {j} = true := by decide +kernel\n"
            cases += f"  · exact {name}_{j}\n"
        yield part, f"module\npublic import RKPilot.Finite.{dependency}\n" + header + checks + footer
    clear = f"""theorem clear{name} : test {term} = true := by
  apply {combine}
  intro j
  fin_cases j
"""
    yield root, "module\n" + imports + header + clear + cases + footer


def generate():
    cert = Path("Certificate")
    for name, polynomials in trial().items():
        rows = encode(name, polynomials)
        print(f"{name:2}  {len(rows):3} rows  {sum(map(len, rows.values())):5} words")
        yield cert / f"Data{name}.lean", data_module(name, rows)
    yield Path("PackPartition.lean"), graph_partition()
    for name in ("W", "F0", "F1", "F2", "G0", "G1", "G2"):
        for part, text in check_modules(name):
            yield cert / f"{part}.lean", text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write into a new directory instead of comparing")
    output = parser.parse_args().output
    if output:
        output.mkdir()
        (output / "Certificate").mkdir()
    files = set()
    for path, text in generate():
        raw = text.encode("utf-8")
        if path in files:
            raise ValueError(f"duplicate path {path}")
        files.add(path)
        if output:
            (output / path).write_bytes(raw)
        elif raw != (HERE / path).read_bytes():
            raise SystemExit(f"certificate mismatch at {path}")
    if output:
        print(f"Wrote {len(files)} files under {output}")
    else:
        expected = {f.relative_to(HERE) for f in (HERE / "Certificate").glob("*.lean")}
        expected.add(Path("PackPartition.lean"))
        if files != expected:
            raise SystemExit(f"unexpected file set {files ^ expected}")
        print(f"PASS {len(files)} regenerated Lean files match byte for byte")


if __name__ == "__main__":
    main()
