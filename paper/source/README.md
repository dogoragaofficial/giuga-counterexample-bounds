# Editing the English manuscript

[Read the manuscript](../README.md) · [Open the PDF](../Giuga-Prime-Factor-Bounds.pdf) · [Archived proof and data](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969)

The paper is a computer-assisted research manuscript. See [Appendix B](../README.md#replay) for the archived proofs. [Appendix B.4](../README.md#upgrade) explains the [current Lean proof](../../GiugaLean/StrengthenedBounds.lean) of both main bounds and the [formal checks](../../GiugaLean/KernelSystemsProof.lean) for the twenty congruence systems. The scripts here typeset the paper.

## Make a change

Edit [Giuga.md](Giuga.md), the manuscript in Pandoc Markdown with LaTeX mathematics. The document has 29 top-level headings with stable anchors. The PDF uses one page per heading. If you add or reorder pages, update the page list in [style.typ](style.typ), the checks in [build.py](build.py) and the navigation in [reader.py](reader.py).

[Giuga.typ](Giuga.typ) is a standalone Typst file with the full text, layout and sieve illustration. You can edit it directly and run `typst compile Giuga.typ Giuga.pdf`. Rebuilding from Markdown replaces those edits. This edition uses Libertinus Serif, Calibri, DejaVu Sans Mono and New Computer Modern Math. With another sans-serif font, adjust the definition of `sans` in the stylesheet and check pagination.

## Rebuild all reading copies

Use Python 3.11 in a virtual environment. From this directory run

```sh
python -m pip install typst==0.15.2 pymupdf==2.2 pypandoc-binary==1.17
python render.py
```

[render.py](render.py) regenerates the GitHub text, sieve illustration, PDF and offline HTML reader in the parent directory. It also writes the intermediate copies `Giuga.pdf` and `Giuga.html` here. To inspect each typeset page as a PNG, run `python build.py preview`.

The HTML file uses native MathML and contains no scripts. Its text, equations and figure work offline. Its external links require a network connection.
