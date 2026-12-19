# Normalize the PDF metadata to the time of the evidence revision.
export SOURCE_DATE_EPOCH = 1797706113
export FORCE_SOURCE_DATE = 1
TEX = pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode
NAME = verified-holtrace

.PHONY: pdf check audit clean
pdf:
	$(TEX) $(NAME).tex
	$(TEX) $(NAME).tex
	! grep -E 'Overfull|undefined references|undefined citations|Rerun to get' $(NAME).log

audit:
	@set -e; temp=$$(mktemp); trap 'rm -f "$$temp"' EXIT; \
		python3 audit.py > "$$temp"; cmp data.tex "$$temp"

check: audit
	bash -n check-fermat.sh
	bash -n reproduce.sh
	python3 check_pdf.py

clean:
	rm -f $(NAME).aux $(NAME).out $(NAME).log
