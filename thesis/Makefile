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
	cd intro && make mrproper
	cd irc && make mrproper
	cd litrev && make mrproper
	cd ga && make mrproper
	cd gap && make mrproper
	cd cfw && make mrproper
        
mrproper:
	make clean
	rm -f *.ps *.pdf

