# Optimized verification of Theorem B

The original theorem identifies the two-simple / one-quadratic / zero
classification of positive-step maximal-canard threshold coincidences for
the particular three-stage RK family and parameter boxes of the paper.
The optimized proof establishes the same frozen
[`RKPilot.Physical.Statement`](RKPilot/PalomarDefinitions.lean) through
[`RKPilotRegistry.theorem_B`](Solution.lean).
See the [statement correspondence](CORRESPONDENCE.md).

The 128 named finite batch checks, eight integer tables and original
approval proofs are retained. Five new modules prove equivalence of
shortened convolution operands, grouped row witnesses, stage residuals
and graph identities. Twenty existing analytic proof bodies use more
explicit equalities and coordinate projections, reducing the conversion
work while preserving the original source-level statements and
definitions, hypotheses and entry point.

Three local checker replays of the exact optimized solution export passed:

| Checker | Wall time | Checks |
| --- | ---: | --- |
| Con-Ron (verified mode, one worker) | 1,371.56 s | 57,870 |
| LeanChecker | 506.28 s | Accepted |
| NanoDa | 255.06 s | 61,239 declarations |

For the measured prefix common to the original and optimized logs,
the named `G1_0` batch pair took 2,901.691 s versus 15.652 s;
the first 65 batch pairs took 57,934.653 s versus 337.704 s.
These are matched-prefix timings rather than a claimed speedup for an
original full run.

The [official CI](../.github/workflows/rk-theorem-b-optimized.yml) runs
the independent challenge/solution comparison of this project, with
live status shown on the repository README.

```sh
cd rkB
sha256sum --check --quiet SOURCE.sha256
lake build Solution
```

The project pins Lean 4.36.0 and its dependencies. The independent
`Challenge.lean` contains the deliberately unproved target used for
comparison; the separate `Solution.lean` proves the target through
the verified proof modules. The challenge placeholder is not used
by the solution.
