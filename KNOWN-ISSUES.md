# Known issues in the 15 December draft

The PDF and LaTeX source in `preprint/` are kept byte-for-byte as dated
in the drafting ledger. Issues found later are recorded here, not edited
into the draft. Result identifiers such as `C/after` refer to
`formal/catalogue.json`; run `python3 -B check.py --status ID` in `formal/`.

## Errors in written arguments

1. **Theorem 4, voltage comparison** (`preprint/blocks.tex`, lines 180-194).
   The two-sided bound `f(z)h' ≤ f ≤ f(z) + (1-f(z))h'` is claimed
   everywhere "away from z", with constants allowed on separated components.
   On a component that contains neither pinned vertex the constants are
   unrelated and the bound can fail: take the path `x-z-y` together with an
   isolated vertex `t`, with `f(t)=1` and `h'(t)=0`. The proof only uses the
   bound along the two surviving parts of the route. `C/after` proves that
   route-local statement by truncation, so the lemma's conclusion is
   unaffected.

2. **Theorem 5, variable-length switch** (`preprint/bounds.tex`, lines
   152-296). The formalization found that pointwise spread after
   conditioning can fail for a shortest arm, so this step of the
   variable-length switch is not established as written. The Lean proof of
   the rate uses a different, equal-length switch and a compactness argument
   (`L/halt-rates`; see the lower-bound section of `formal/PROGRESS.md`).
   The short matrix proof also uses a different switch. The stated rates are
   unchanged.

## Different routes in the formalization

These are not known errors, but the checked proof does not follow the draft.

- **Theorem 4, random keys** (`preprint/orders.tex`). The draft uses k-wise
  independent keys. The Lean proof uses small-bias masks over binary
  cyclotomic fields (`C/mask-exists`, `C/triad-printer`) and obtains
  different constants (`C/rates-survival`). The draft's construction has not
  been checked separately.
- **Theorem 4, block geometry.** The Lean argument gives a
  distance-resistance factor `w+1`, at most `3w+1` wires and at most `5w+3`
  fixed avoidance witnesses per block.
- **Theorem 5, scope.** The Lean statement for reciprocal slots needs only
  `3 ≤ D`, not `D ≤ n`, and covers algorithms that may fail to halt. It is
  proved for finite quantum instruction alphabets with refined measurement
  branches and for discrete classical programs.

## Scope notes

- **Theorem 1, lists.** The `O(log n)` space bound for adjacency lists uses a
  fixed, supplied port bound `D`, as the draft's "bounded-degree" convention
  says. A list decoder holds `2^⌈log₂ D⌉` reverse replies, so a sparse graph
  presented with a growing `D` does not get logarithmic space from this
  proof. The matrix bound has no degree restriction.
- **Prices versus time.** Several Lean bills (`Book.total`, `Meter.cost`,
  `Beam.total`) price recorded operations by tariffs. They are not yet a
  proof of total elapsed sequential time; see `formal/PROGRESS.md`.

## Open formal obligations

The end-to-end bounds of Theorems 1-4 in the sequential model are not yet
machine-checked. The first row of each theorem in the table at the top of
`formal/PROGRESS.md` names the remaining work.
