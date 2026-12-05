# Contents and integrity

The PDF and all its TeX sources, bibliography, figures, production scripts and numerical data are included. The TeX installation supplies the standard AMS class amsart. The single entry `main.tex` builds the text, six proof appendices and references. The flat `finite-certificate/` directory contains the exact input definitions, interval verifier and supporting mathematical notes. The [certificate guide](CERTIFICATE.md) identifies the entry points and maps outputs to numbered results. The [proof map](PROOF_MAP.md) covers the analytical results.

`SHA256SUMS` covers every archive member except itself. `certificate.sha256` is the sorted SHA-256 manifest of the finite verifier and its notes. Its own hash is printed in the article. Check both with GNU sha256sum, from the extraction root. Independent hashes avoid a circular dependency between the certificate and the PDF. `statement-fingerprints.sha256` covers every numbered statement, selected physical data and the certificate manifest.

For a clean comparison, run the following in a fresh extraction. Use an empty sibling directory for the delivered PDF.

~~~sh
sha256sum -c SHA256SUMS
mkdir ../supplied-pdfs
mv fold-response-law-nonlinearity.pdf ../supplied-pdfs/
make papers
cmp ../supplied-pdfs/fold-response-law-nonlinearity.pdf fold-response-law-nonlinearity.pdf
make audit
make finite-audit component-audit
make statement-audit link-audit figure-audit
make package SUBMISSION_ARCHIVE=../rebuilt.zip
~~~

The tested environment uses CPython 3.14.4, python-flint 0.9.0 linked with FLINT 3.6.0, SymPy 1.14.0 and mpmath 1.3.0. The figure and link tool versions are in `requirements.txt`. The PDF was built with TeX Live 2025/Debian, pdfTeX 1.40.28, BibTeX 0.99d and latexmk 4.87. Poppler 26.01.0 rendered the figure comparisons. GNU Make 4.4.1 ran the targets. The archive uses zlib 1.3.1. The Makefile fixes the TeX date; the packager fixes member order, date and permissions. Identical PDF and ZIP bytes were tested with this toolchain.
