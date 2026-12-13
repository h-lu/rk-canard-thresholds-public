LATEXMK ?= latexmk
PYTHON ?= python3
export SOURCE_DATE_EPOCH ?= 1797120000
export FORCE_SOURCE_DATE ?= 1
CERTIFICATE_ROOT := finite-certificate
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export MKL_NUM_THREADS := 1
export MALLOC_ARENA_MAX := 2
PAPER := fold-response-law-nonlinearity
ARCHIVE := RK-source.zip
PACKAGE_SOURCES := \
	Makefile README.md MANIFEST.md CERTIFICATE.md certificate.sha256 package_source.py verify_statements.py statement-fingerprints.sha256 requirements.txt verify_links.py verify_figures.py verify_stage_components.py verify_low_columns.py verify_section_bounds.py PROOF_MAP.md \
	main.tex macros.tex abstract.tex introduction.tex \
	physical_setting.tex main_results.tex \
	finite_thresholds.tex applications.tex \
	appendix_affine.tex appendix_geometry.tex appendix_residual.tex \
	appendix_transport_root.tex appendix_matched.tex appendix_finite.tex references.bib \
	fold_response_geometry.pdf \
	make_fold_response_geometry.py \
	common_completion_threshold_validation.pdf \
	common_completion_threshold_validation_data.csv \
	common_completion_threshold_validation_diagnostics.csv \
	common_completion_threshold_validation_metadata.json \
	common_completion_threshold_validation_representative_graphs.npz \
	make_common_completion_threshold_validation.py \
	make_invariant_graph_threshold_validation.py symbolic_audit_residual.py

.PHONY: all audit finite-audit component-audit statement-audit link-audit figure-audit papers main package clean distclean

all: papers

audit:
	$(PYTHON) -B -W error symbolic_audit_residual.py
	$(PYTHON) -B -W error verify_low_columns.py
	$(PYTHON) -B -W error verify_section_bounds.py

finite-audit:
	sha256sum --status -c certificate.sha256
	$(PYTHON) -B -W error $(CERTIFICATE_ROOT)/normal_form.py
	$(PYTHON) -B -u -W error $(CERTIFICATE_ROOT)/physical_window.py

component-audit:
	$(PYTHON) -B -u -W error verify_stage_components.py

statement-audit:
	$(PYTHON) -B verify_statements.py

link-audit: papers
	$(PYTHON) -B verify_links.py

figure-audit:
	$(PYTHON) -B verify_figures.py

main: papers

papers:
	$(LATEXMK) -pdf -jobname=$(PAPER) -interaction=nonstopmode -halt-on-error main.tex

package: audit statement-audit papers
	$(PYTHON) package_source.py $(ARCHIVE) $(PACKAGE_SOURCES) $(PAPER).pdf

clean:
	$(LATEXMK) -c -jobname=$(PAPER) main.tex

distclean: clean
	rm -f $(PAPER).pdf
