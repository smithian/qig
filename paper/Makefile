# Build paper/horizon_duality.pdf with tectonic (or fallback to latexmk -pdf).

TEX := horizon_duality.tex
PDF := horizon_duality.pdf

.PHONY: all clean

all: $(PDF)

$(PDF): $(TEX) references.bib
	tectonic $(TEX)

clean:
	rm -f *.aux *.log *.out *.bbl *.blg *.toc *.fls *.fdb_latexmk *.synctex.gz
