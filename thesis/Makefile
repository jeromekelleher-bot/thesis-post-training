# Makefile for generating the thesis.

latex:
	latex thesis.tex

bibtex:
	bibtex thesis

index:
	make latex
	makeindex thesis

ps:
	make latex
	make bibtex
	dvips -o thesis.ps thesis.dvi

pdf:
	pdflatex thesis.tex

clean:
	rm -f *.aux *.log *.dvi *.bbl *.blg *.toc *.lof *.loa *.lot
	rm -f *.idx *.ilg *.ind
	rm -f *.backup *.tex~
	rm -f */*.aux */*.log */*.dvi */*.bbl */*.blg */*.toc

mrproper:
	make clean
	rm -f *.ps *.pdf

