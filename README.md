# Local Maximal-Canard Thresholds under Runge–Kutta Discretization: Shifts and Their Zeros

[![Theorem A official CI](https://github.com/h-lu/rk-canard-thresholds-public/actions/workflows/rk-a-palomar-preflight.yml/badge.svg?branch=main)](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/52417712589) [![Theorem B official CI](https://github.com/h-lu/rk-canard-thresholds-public/actions/workflows/rk-theorem-b-optimized.yml/badge.svg?branch=main)](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/52090386004)

**Formalization scope:** Theorem A (small-step threshold shift) and Theorem B (positive-step coincidences) passed separate exact official mechanical preflights; the other paper results are outside this scope. [official run 1](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/52417712589) · [official run 2](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/52090386004).

**Haibo Lu** · Shanghai Institute of Technology · [ORCID](https://orcid.org/0009-0000-2717-5968)

[**Read the 62-page preprint (PDF)**](https://github.com/h-lu/rk-canard-thresholds-public/blob/v1.1.0/fold-response-law-nonlinearity.pdf) ·
[**Source and reproduction bundle (ZIP)**](https://raw.githubusercontent.com/h-lu/rk-canard-thresholds-public/v1.1.0/fold-response-law-nonlinearity-source.zip) ·
[Zenodo 4.0.0](https://doi.org/10.5281/zenodo.25145301)

**Cite this version:** Lu, H. (2026). *Local Maximal-Canard Thresholds under Runge–Kutta Discretization: Shifts and Their Zeros* (Version 4.0.0). Zenodo. [10.5281/zenodo.25145301](https://doi.org/10.5281/zenodo.25145301).

## Lean 4 verification

**Both Theorem A and Theorem B are formalized in Lean 4, and both dedicated CI runs passed.** These checks cover the frozen theorem statements within their stated hypotheses, not every result in the preprint.

| Theorem | What Lean verifies | Status and replay |
| --- | --- | --- |
| **A · Small-step threshold shift** | The common-window threshold roots and the leading shift law for the specified Runge–Kutta families. | [![Theorem A Lean CI](https://github.com/h-lu/rk-canard-thresholds-public/actions/workflows/rk-theorem-a.yml/badge.svg?branch=formalization%2Ftheorem-a-lean)](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/48944587692) · [Replay](#theorem-a-in-lean) |
| **B · Positive-step coincidences** | The two-simple / one-double / zero coincidence classification for the specified three-stage family. | [![Theorem B Lean CI](https://github.com/h-lu/rk-canard-thresholds-public/actions/workflows/rk-theorem-b.yml/badge.svg?branch=theorem-b-lean)](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/49036743473) · [Replay](#theorem-b-in-lean) |

Both independent official Palomar mechanical preflights passed: [Theorem A](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/52417712589) (verified source commit `f3fb3a4ab73abe79809f8f6e18a26ce6a3187460`, complete proof package with the eight root support modules restored) and [Theorem B](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/52090386004). These are mechanical verification results, not formal registry registration. The paper and the previously accepted theorem statements are unchanged.

The proof sources are on the default branch in [`formalization/`](formalization/) and [`theorem-b/formalization/`](theorem-b/formalization/). The badges show the independently passing runs from before the merge; the source trees were merged unchanged. The [62-page paper release](https://github.com/h-lu/rk-canard-thresholds-public/tree/v1.1.0) preserves the statements of Theorems A and B. The [earlier 54-page release](https://github.com/h-lu/rk-canard-thresholds-public/tree/v1.0.0) remains available.

**Jump to:** [Mathematical results](#mathematical-results) · [How to verify in Lean](#how-to-verify-in-lean) · [Paper and reproduction](#paper-and-reproduction)

## Mathematical results

### The question

Near a planar fast–slow fold, a local maximal canard appears when the
attracting and repelling slow manifolds meet. The paper measures that
meeting by continuing two selected invariant graphs to the **same
section** and taking the difference of their heights. The zero of this
difference determines the threshold. The flow and its Runge–Kutta (RK)
discretization use the same geometric measurement, so their threshold
parameters can be compared directly.

The paper answers two different questions: **what is the leading shift
at small steps**, and **can the shift vanish at a strictly positive step?**

### Theorem A: what causes the small-step shift?

For the compact classes of normalized analytic folds and finite-stage
RK families of classical order at least two specified in the paper,
the flow and map threshold roots are unique and simple in a common
local parameter window. With normalized step $h$ and slow parameter
$\varepsilon=r^2$, the leading shift in the normalized unfolding parameter is

$$
\lambda_{\mathrm{RK}}-\lambda_{\mathrm{flow}}
  = K_\theta(J)\,h^2\varepsilon^2+\text{remainder}.
$$

- **Only one third-order defect contributes at leading order.** The coefficient
  is proportional to the chain-tree defect
  $\beta_\theta=b_\theta^\mathsf{T}A_\theta c_\theta-1/6$ and to a combination
  of the fold's Taylor coefficients. The bushy-tree defect does not enter
  after projecting the transported local error to the section. The
  leading shift can therefore vanish for a method of classical order two:
  the paper gives an explicit two-stage example. This is cancellation of
  the leading threshold error, not exact equality at a positive step.
- **The incoming graph choice matters at very small steps.** With independent
  admissible graph selections, the remainder consists of an
  $O(h^2r^5)$ term and an exponentially small term in $1/r^2$. The latter need
  not be smaller than the numerical shift if the step is extremely small.
  With the paper's second-order matching of the incoming graphs, the
  remainder is $O(h^2r^5)$ uniformly, with no lower step restriction
  relative to $r$.
- **Proof idea.** The paper computes the one-step height error at a common
  output abscissa, transports it on the two sides of the fold, and projects
  it with half-Gaussian weights. The transverse derivative of the section
  splitting converts the resulting height error into a parameter shift.

### Theorem B: when do the flow and map thresholds agree exactly?

For a specified **three-stage RK family at a Rosenzweig–MacArthur fold**,
the paper studies the full positive-step window of the theorem rather than
only its small-step expansion. With the other scan parameters fixed, varying
the stated chain parameter leads to:

| Parameter regime | Exact zero-shift step sizes in the stated window |
| --- | --- |
| Below the contact threshold | Two simple equalities |
| At the contact threshold | One quadratic contact, and no other equality |
| Above the contact threshold | No equality |

The proof compares the **actual** map threshold with the actual flow
threshold, not just the roots of a trial equation. It transports the trial
graph's error to the common section, brackets the map threshold by opposite
signs, and checks the height and curvature of a normalized threshold
difference. A strictly positive normalization factor preserves the physical
zeros. The [interval certificate](reproduction/CERTIFICATE.md) checks the
bounds used for this classification and the separate marked-step diagram.
The finite-step classification is specific to the field, family, and
parameter ranges in the paper; it is not a general theorem for every RK method.

## How to verify in Lean

### Theorem A in Lean

The verified source is pinned at [`theorem-a-lean-verified`](https://github.com/h-lu/rk-canard-thresholds-public/tree/theorem-a-lean-verified). The [passing GitHub Actions run](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/48944587692) checked frozen source hashes, built the proof and its dependencies, checked the original statement and its axioms, and performed kernel replay of the `TheoremACheck` module. The public CI replay step does not recheck each imported module individually.

The [Lean 4 formalization](formalization/) proves the frozen
[`RKPilot.SmallStep.Statement`](formalization/RKPilot/StatementA.lean).
The [proof entry point](formalization/RKPilot/GeneralTableau/DotMatchedTheoremA.lean)
establishes the common-window roots, existence of a matched rule, and the
signed shift laws, including the uniform small-radius limit with independently
small step and radius and the fixed-radius step expansion. The earlier v1.0.0 artifacts remain unchanged; the current paper preserves the frozen theorem statement.

With [Elan](https://github.com/leanprover/elan) installed, run:

```sh
cd formalization
sha256sum --check source.sha256
lake build TheoremACheck
lake env leanchecker --verbose TheoremACheck
```

Lean and its dependencies are pinned in `lean-toolchain` and
`lake-manifest.json`. [TheoremACheck.lean](formalization/TheoremACheck.lean)
imports the original statement and the proof, checks their exact type match,
and rejects every axiom other than `propext`, `Classical.choice`, and
`Quot.sound`. The [GitHub Actions workflow](.github/workflows/rk-theorem-a.yml)
runs the build and kernel replay.

### Theorem B in Lean

The [Lean proof](theorem-b/formalization/RKPilot/TheoremB.lean) establishes
`RKPilot.Physical.theoremB : RKPilot.Physical.Statement`, the
[frozen finite-step statement](theorem-b/formalization/RKPilot/StatementB.lean)
for the specified three-stage RK family. This covers the actual matching
section, the positive-step zero/one/two-root classification, and the
associated crossing and contact conclusions. The checked theorem depends
only on `propext`, `Classical.choice` and `Quot.sound`. The scope is the
paper's stated family and parameter domain, not arbitrary RK methods.

See the [statement correspondence](theorem-b/formalization/TheoremB.md),
[certificate guide](theorem-b/formalization/TheoremBCertificate.md), and
[local verification instructions](theorem-b/formalization/verification-theorem-b.md).
A clean replay checked 467 modules. The [passing dedicated CI run](https://github.com/h-lu/rk-canard-thresholds-public/actions/runs/49036743473)
rebuilt and kernel-replayed the Theorem B dependency closure
and checked the exact frozen statement and axiom whitelist. The Theorem B
workflow is independent of the Theorem A workflow. The three-checker exported-term replay is documented
separately and is not part of this CI job.

With the pinned toolchain installed through Elan:

```sh
cd theorem-b/formalization
sha256sum --check --quiet verification-theorem-b.sha256
lake exe cache get
lake build +LeanCert.Core.IntervalRat.Basic
bash check-theorem-b.sh
```

### Optimized Theorem B verification

[![Optimized Theorem B official Lean CI](https://github.com/h-lu/rk-canard-thresholds-public/actions/workflows/rk-theorem-b-optimized.yml/badge.svg?branch=main)](https://github.com/h-lu/rk-canard-thresholds-public/actions/workflows/rk-theorem-b-optimized.yml)

The [optimized independent comparison project](rkB/) proves the same frozen
Theorem B through [`RKPilotRegistry.theorem_B`](rkB/Solution.lean), preserving
all 128 named finite checks, the eight coefficient tables, and the original
approval proofs. Three independent local exported-term checkers accepted
the optimized proof: Con-Ron (57,870 checks), LeanChecker, and NanoDa
(61,239 declarations).

The proof reduces expensive finite certificate computation by establishing
exact equivalence of shortened arithmetic and the original calculations.
For the first 65 named batch pairs common to both measured logs, time
fell from 57,934.653 seconds to 337.704 seconds (about 172-fold).
The complete optimized Con-Ron replay took 1,371.56 seconds.
See the [verification and replay guide](rkB/README.md) for details and scope.
The historical Theorem A and Theorem B mathematical proof sources and
manuscript remain unchanged. The historical standalone import-comparison
utility uses the module header for repository-wide compatibility; the
original verified revision remains available at its pinned commit.

## Paper and reproduction

### Where to read

| Part of the paper | What it covers |
| --- | --- |
| §2 | Both theorem statements, their assumptions, and a proof roadmap |
| §3 | The small-step law, the role of incoming graph selection, and the section error |
| §4 | The finite-step classification, numerical bounds, and the marked-step comparison |
| §5 | The van der Pol example and coefficients for standard RK methods |
| Appendices S1–S6 | Technical estimates and the interval verification details |

See the [proof map](reproduction/PROOF_MAP.md) for a more detailed cross-reference.

### Replay the paper’s interval certificate

The [certificate guide](reproduction/CERTIFICATE.md) maps each computation
to the bound it verifies. From a fresh clone, with the tested Python version
(3.14.4) available:

~~~sh
cd reproduction
sha256sum -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make finite-audit
~~~

The replay checks **4,416 interval boxes** for the specified physical
section. It uses Arb through python-flint and does not require rebuilding
the PDF. This is the manuscript’s interval-arithmetic replay. The separate
[Lean formalization of Theorem B](#theorem-b-in-lean) checks the frozen
statement and its certificate in Lean.

### Rebuild the paper and figures

The [reproduction directory](reproduction/) is an exact extraction of the
versioned bundle. Its [build and integrity manifest](reproduction/MANIFEST.md)
lists the TeX and Python toolchain, the paper build, and the figure, statement,
and link audits. The plot inputs, numerical data, and production scripts
are included. The [root checksums](SHA256SUMS) cover the downloadable PDF and ZIP.
