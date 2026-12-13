# Contents and integrity

The PDF and all its TeX sources, bibliography, figures, production scripts and numerical data are included. The TeX installation supplies the standard AMS class amsart. The single entry `main.tex` builds the text, six proof appendices and references. The flat `finite-certificate/` directory contains the exact input definitions, interval verifier and three implementation notes. The mathematical arguments are in the article. The [certificate guide](CERTIFICATE.md) identifies the entry points and maps outputs to numbered results. The [proof map](PROOF_MAP.md) covers the analytical results.

`SHA256SUMS` covers every archive member except itself. `certificate.sha256` is the sorted SHA-256 manifest of the finite verifier and its notes. Its digest is independently checked by the statement audit. Check both with GNU sha256sum, from the extraction root. Independent hashes avoid a circular dependency between the certificate and the PDF. `statement-fingerprints.sha256` covers every numbered statement, selected physical data and the certificate manifest.

For a clean comparison, run the following in a fresh extraction. Use an empty sibling directory for the delivered PDF.

~~~sh
sha256sum -c SHA256SUMS
mkdir ../supplied-pdfs
mv fold-response-law-nonlinearity.pdf ../supplied-pdfs/
make -j1 papers
cmp ../supplied-pdfs/fold-response-law-nonlinearity.pdf fold-response-law-nonlinearity.pdf
make -j1 statement-audit link-audit
~~~

For the separate computational checks see [README.md](README.md). To create a new archive including a fresh symbolic audit, run the following in the same directory.

~~~sh
make -j1 package ARCHIVE=../rebuilt.zip
~~~

The packager uses the explicit source list in the Makefile, the built PDF and the files in the certificate manifest. Its output contains no auxiliary TeX files.

The tested environment uses CPython 3.14.4, python-flint 0.9.0 linked with FLINT 3.6.0, SymPy 1.14.0 and mpmath 1.3.0. The figure and link tool versions are in `requirements.txt`. The PDF was built with TeX Live 2025/Debian, pdfTeX 1.40.28, BibTeX 0.99d and latexmk 4.87. Poppler 26.01.0 rendered the figure comparisons. GNU Make 4.4.1 ran the targets. The archive uses zlib 1.3.1. The Makefile fixes the TeX date, and the packager fixes member order, date and permissions. The PDF and archive can be compared byte for byte with the supplied files on this toolchain.
