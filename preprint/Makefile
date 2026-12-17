BUILD ?= $(shell mktemp -d "$${TMPDIR:-/tmp}/quantum-paths.XXXXXXXX")
BUILD := $(abspath $(BUILD))
LATEXMK ?= latexmk

.PHONY: all
all:
	mkdir -p "$(BUILD)"
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
	    -outdir="$(BUILD)" paths.tex
	cp "$(BUILD)/paths.pdf" paths.pdf
