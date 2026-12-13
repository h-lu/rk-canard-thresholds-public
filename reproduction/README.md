# Local Maximal-Canard Thresholds under Runge–Kutta Discretization

Open [the article](fold-response-law-nonlinearity.pdf) for the five sections, six proof appendices and bibliography. The source entry point is [main.tex](main.tex).

Section 2 defines the threshold on the common section and states both results. Theorem A gives the signed shift for independent and matched incident graphs. Theorem B counts its positive-step zeros in the specified three-stage family. Section 3 derives the coefficient. Section 4 proves the count, including the local fold in Lemma 4.1 and the marked step in Corollary 4.2. Section 5 compares methods at the van der Pol fold. The [proof map](PROOF_MAP.md) links the results to the detailed arguments.

## Check the files and rebuild the article

Use a fresh extraction. These commands check the supplied files and the numbered statements, rebuild the PDF and check the links. The [manifest](MANIFEST.md) gives the tool versions and a byte comparison with the supplied PDF.

~~~sh
sha256sum -c SHA256SUMS
make -j1 statement-audit
make -j1 papers
make -j1 link-audit
~~~

The build uses pdfLaTeX, BibTeX and latexmk. The link check uses pypdf. No external data or network service is needed once the software is installed.

## Reproduce the computations

The [certificate guide](CERTIFICATE.md) maps the exact and interval computations to the inequalities in the paper. For Theorem B alone, run the following from the extraction root. This target checks the certificate hashes and normal-form identities and runs the interval verification on the physical section. It does not build the PDF.

~~~sh
make -j1 finite-audit
~~~

The default physical stage check uses intervals of radius 2⁻²⁸ for both matrix entries and weights. A separate run of the inlet and inward arc checks uses a larger matrix radius and fixed weights. The [certificate guide](CERTIFICATE.md#physical-stage-intervals) specifies both inputs and their scope.

For a complete computational replay, use Python 3.14.4 with assertions enabled and the versions in [requirements.txt](requirements.txt). The figure check also uses Poppler's pdftoppm.

~~~sh
make -j1 audit
make -j1 finite-audit
make -j1 component-audit
python3 -B -u -W error finite-certificate/entrance.py
make -j1 figure-audit
~~~

The first target checks symbolic identities, low attack coefficients and derivative bounds, including the comparison with 17, 33 and 65 transport intervals. The component check observes a second run of the same physical verifier. Running the entrance script in a fresh interpreter checks the larger matrix intervals with the original weights and nodes. The figure check regenerates Figures 1 and 3 and compares the numerical data and renderings. Figure 2 is drawn in TeX. The approximations in Figure 3 illustrate the van der Pol calculation. The finite-step proof uses the interval estimates in Appendix S6.
