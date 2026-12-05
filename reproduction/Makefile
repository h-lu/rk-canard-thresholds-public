LATEXMK ?= latexmk
PYTHON ?= python3
export SOURCE_DATE_EPOCH ?= 1796256000
export FORCE_SOURCE_DATE ?= 1
CERTIFICATE_ROOT := finite-certificate
OUTPUT_DIR := ../../output/pdf
MANUSCRIPT_OUTPUT := $(OUTPUT_DIR)/fold-response-law-nonlinearity.pdf
PAPER := fold-response-law-nonlinearity
SUBMISSION_DIR := $(if $(wildcard cover_letter.tex),../../output/submission,.)
SUBMISSION_ARCHIVE := $(SUBMISSION_DIR)/fold-response-law-nonlinearity-source.zip
SUBMISSION_SOURCES := \
	Makefile README.md SUBMISSION_MANIFEST.md CERTIFICATE.md certificate.sha256 package_source.py verify_statements.py statement-fingerprints.sha256 requirements.txt verify_links.py verify_figures.py verify_stage_components.py PROOF_MAP.md \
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

.PHONY: all audit finite-audit component-audit statement-audit link-audit figure-audit papers main package cover reproduce-threshold-figure release submission clean distclean

all: papers

audit:
	$(PYTHON) -B -W error symbolic_audit_residual.py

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

cover: cover_letter.pdf

reproduce-threshold-figure:
	python3 make_common_completion_threshold_validation.py

release: audit statement-audit papers
	mkdir -p $(OUTPUT_DIR)
	cp $(PAPER).pdf $(MANUSCRIPT_OUTPUT)

package: audit statement-audit papers
	$(PYTHON) package_source.py $(SUBMISSION_ARCHIVE) $(SUBMISSION_SOURCES) $(PAPER).pdf

submission: package

cover_letter.pdf: cover_letter.tex
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error cover_letter.tex

clean:
	$(LATEXMK) -c -jobname=$(PAPER) main.tex

distclean: clean
	rm -f $(PAPER).pdf
