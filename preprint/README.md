# Printing shortest paths with quantum walks and polylogarithmic space

Research draft, 15 December 2026. Start with `paths.tex`. Run `make`
in this directory with pdfLaTeX, BibTeX, latexmk and the LaTeX packages
listed in the preamble (including `plainurl.bst` for the references).
This creates `paths.pdf`. To choose where intermediate files go, run
`make BUILD=/path/to/empty/build-directory`.

The distributed PDF was built with TeX Live 2025, using
`SOURCE_DATE_EPOCH=1797340852 FORCE_SOURCE_DATE=1 make` to fix
the TeX timestamp to the start of the research session.

## Reading the draft

- Section 1 states the problem, access costs, four upper bounds and
  lower bounds. The input is read-only and the output cannot be reread.
- Section 2 gives the common walk interface. Appendix A derives it.
- Section 3 and Section 8 are the shortest route through the main
  results: logarithmic total space on forests, then hardness even
  with the exact distance supplied.
- Section 4 covers small neighborhoods on an unknown shortest path.
  Sections 5 and 6 treat electrical deletion counts, including ties.
  Section 7 and Appendix B treat small cycle rank per terminal block.

The results are mathematical arguments, not an implementation benchmark.
No authorship or venue is specified.
