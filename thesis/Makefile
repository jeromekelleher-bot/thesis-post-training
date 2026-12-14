# Makefile for generating the thesis.

.PHONY: latex bibtex index ps pdf clean mrproper

# LaTeX needs a pass to write the citations and labels to the .aux file,
# then bibtex to build the bibliography, then further passes until the
# citations, cross-references and page numbers stop changing.
define build
	$(1) thesis.tex
	bibtex thesis
	$(1) thesis.tex
	for i in 1 2 3 4; do \
		$(1) thesis.tex || exit 1; \
		grep -q 'Rerun to get' thesis.log || break; \
	done
endef

latex:
	$(call build,latex)

bibtex:
	bibtex thesis

index:
	make latex
	makeindex thesis

ps:
	make latex
	dvips -o thesis.ps thesis.dvi

pdf:
	$(call build,pdflatex)

clean:
	rm -f *.aux *.log *.dvi *.bbl *.blg *.toc *.lof *.loa *.lot
	rm -f *.idx *.ilg *.ind
	rm -f *.backup *.tex~
	rm -f */*.aux */*.log */*.dvi */*.bbl */*.blg */*.toc

mrproper:
	make clean
	rm -f *.ps *.pdf

