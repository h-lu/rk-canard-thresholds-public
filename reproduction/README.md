# Runge–Kutta shifts and finite-step equality of local maximal-canard thresholds

The five sections follow the physical RK-minus-flow threshold shift. The two formal statements appear together in §2 of the single-column A4 article, immediately before the proof roadmap. Theorem A gives the small-step laws for independent and matched incident graphs. Theorem B counts the positive-step equalities for the selected three-stage family. Lemma 4.1 gives the local fold formula and Corollary 4.2 the diagram at the marked step. Sections 3 and 4 derive the two laws. Appendices S1–S6 give the longer derivations and interval estimates. The [proof map](PROOF_MAP.md) locates the arguments.

## Theorem B: replay the interval certificate

From the root of the extracted source archive, run:

~~~sh
make finite-audit
~~~

This checks the certificate file hashes, verifies the exact normal-form identities,
and reruns the interval verification for the physical section. Install the
pinned dependencies in [requirements.txt](requirements.txt) in your Python
environment before running it. The [certificate guide](CERTIFICATE.md) maps
the checks to the bounds used in the proof. Appendix S6 of the paper gives
the corresponding mathematical setup. No PDF rebuild is needed for this check.

## Replay from the archive

Extract the ZIP into an empty directory and run these commands there. They require no application-specific network service or data download.

~~~sh
sha256sum -c SHA256SUMS
make audit
make finite-audit component-audit
make papers
make statement-audit link-audit figure-audit
~~~

`make audit` uses SymPy. The finite check also requires python-flint. Run normal Python with assertions enabled. The [certificate guide](CERTIFICATE.md) gives the subdivisions, arithmetic, terminal tests and their meanings. The two plots produced outside LaTeX have reproduction code; the step-size schematic is drawn in the manuscript source. Figure 3 uses numerical approximations to the specified common-completion graphs.

`make papers` builds the single article from `main.tex` with pdfLaTeX, BibTeX and latexmk. The link audit uses pypdf. The figure audit uses NumPy, SciPy, Matplotlib and Poppler's pdftoppm. To reproduce the tested Python environment, use Python 3.14.4 and the versions in `requirements.txt`. The [manifest](SUBMISSION_MANIFEST.md) gives the remaining tool versions, the cold-build procedure and the checksum convention.
