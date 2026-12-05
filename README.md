# Local Maximal-Canard Thresholds under Runge–Kutta Discretization: Shifts and Their Zeros

**Haibo Lu** · Shanghai Institute of Technology

[Read the paper (PDF)](fold-response-law-nonlinearity.pdf) ·
[Download the source and reproduction bundle (ZIP)](fold-response-law-nonlinearity-source.zip) ·
[Jump to Theorem B certificate replay](#replay-theorem-b)

This preprint asks how Runge–Kutta discretization changes the parameter at
which the attracting and repelling slow manifolds meet near a planar
fast–slow fold. Theorem A derives the leading small-step shift and identifies
the third-order chain-tree defect as the one that contributes to it.
Theorem B classifies exact zero-shift step sizes for a specified three-stage
family: two simple zeros can merge at a quadratic contact and disappear.

## Replay Theorem B

The [certificate guide](reproduction/CERTIFICATE.md) maps the computations
to the paper's hypotheses and bounds. In a fresh clone, with the tested
Python environment (3.14.4) available:

~~~sh
cd reproduction
sha256sum -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make finite-audit
~~~

The replay checks 4,416 interval boxes for the stated physical section.
It uses Arb through python-flint and does not require rebuilding the PDF.
This is a reproducible interval-arithmetic certificate, not a claim that
the manuscript is formalized in Lean.

## Rebuild the paper and figures

The [source directory](reproduction/) is the extracted reproduction bundle.
Its [build and integrity manifest](reproduction/SUBMISSION_MANIFEST.md)
lists the TeX and Python toolchain and the targets to build the paper and
audit the figures, statements and links. The [proof map](reproduction/PROOF_MAP.md)
locates the analytical and computational steps. The root
[checksums](SHA256SUMS) cover the downloadable PDF and ZIP.
