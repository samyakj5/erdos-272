# Building the preprint

Use pdfLaTeX with the Latin Modern fonts, microtype, enumitem, mathtools, booktabs, hyperref and the standard AMS packages. Start at the top level of a fresh copy.

```sh
set -eu
cd paper/tex
export SOURCE_DATE_EPOCH=1797253200 TZ=UTC
for pass in 1 2 3 4
do
    pdflatex -no-shell-escape -file-line-error -interaction=nonstopmode -halt-on-error main.tex
done
```

Open `paper/tex/main.pdf`. It should have 525 pages with Theorem 1.1 on p. 1 and Proposition 9.1 on p. 456. The supplied PDF was reproduced byte for byte from the TeX archive using the same toolchain. Font, package and engine versions may change the bytes on another system.

The document is self-contained for typesetting. To reproduce the mathematical checks, follow the [verification guide](../REPLAY.md).
