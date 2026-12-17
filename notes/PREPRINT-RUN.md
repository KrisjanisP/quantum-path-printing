# Distance-sensitive path printing: research and draft

Run on 2026-12-15, 13:20:52 to 16:20:52 UTC (workspace epoch
1797340852 to 1797351652). Run `python3 -B src/stamp_preprint.py
--verify` from the project directory for dated milestones and the
latest SHA-256 snapshots. The earlier exploration ledgers and their
source files are separate. No venue, authorship, submission or public
release is selected.

## What to establish

For researchers in algorithms who know elementary graph theory,
probability, linear algebra and quantum query access. Explain the
electrical and quantum walk tools where first used. The output
is a sequence of adjacent vertices from source to target, written
once, with no rereading, on a read-only graph. Measure the whole
sequential computation, all classical and quantum storage, and
the probability of a completely correct list within the time bound.

Baseline from [the previous run](RUN-180.md):

1. A local stopping certificate for walk measurements and sampling
   ([damped walk](C-DAMPED.md), [path variant](C-BYPASS.md),
   [matrix access](C-MATRIX-PRECISION.md)).
2. A simultaneous bound on spatial masses of voltage profiles and
   a balanced split under [electrical hypotheses](C-FLOW-PATH.md).
3. [Tied shortest paths in hidden blocks](C-BLOCKS.md) and
   [logarithmic memory at linear scale](C-WIRES.md).
4. [List](C-SHORT.md) and [matrix](C-SHORT-MATRIX.md) lower
   bounds even on forests. Worst-case query lower bounds at a
   supplied distance bound must not be described as per-input bounds.

Try to remove promises, strengthen quantifiers and simplify the
proofs. Include only conclusions surviving a written proof audit.
Aim for a complete self-contained mathematical draft in `preprint/`
and a checked build. Treat new techniques, unresolved attempts and
finite tests separately. The paper will use DOI-service bibliography
keys and explicit theorem/version comparisons.

## Method

Use the project mathematical discovery rules: check each statement
for intended quantifiers before proof work. Give directed proof
attempts a falsifiable subclaim, a paired attack and a stop rule.
Critique the written result independently. Search priority by problem
and by technique. Check the original papers through doi.dbox.lv.
Use temporary text only and record locations and short takeaways.
Re-examine manuscript after adversarial mathematical and independent
readability reviews. Report unresolved checks. No machine-checked or
priority claim. Budget by workspace wall time; per-call token data
are unavailable.

## Result at handoff

[Manuscript](../preprint/paths.pdf) | [LaTeX source](../preprint/paths-source.zip)
| [Comparison notes](PREPRINT-SOURCES.md) | [Milestones](../results/preprint/ledger.jsonl)

The final manuscript is the current statement. Earlier notes use
different numbering and several have strictly weaker hypotheses or
conclusions. These are working mathematical proofs, reviewed in parts
and tested on finite examples. There is no machine-checked proof,
priority determination or submission.

### Reading order

- Pages 1-6 give the model, examples and comparisons. A path is written
  from source to target, and all answers must be right on the same
  event on which the sequential time bound holds. For fixed confidence
  exponent \(a>0\) this event has probability at least \(1-n^{-a}\).
- Pages 10-15, P8, are the main result on forests. The time is
  \(\widetilde O(\sqrt{Wd})\) with \(O(\log n)\) bits and qubits
  combined, including retained randomness. With bounded degree and
  \(d=\Theta(\sqrt n)\), this is \(\widetilde O(n^{3/4})\) for the
  entire list. An edge cut makes every vertex on the far side a
  possible direction tag. When too few vertices work, leave the
  frame uncoded. Successive disjoint skipped pieces under one
  checkpoint have rapidly decreasing volume fractions. This bounds
  the number of costly recoveries. A dry run checks a sum of
  diameter allowances before committing any output.
- Pages 37-41, P9, prove query lower bounds at every **exact**
  supplied \(d=K\) from \(16\log_2 n\) through \(n-1\).
  They apply to worst cases at each distance and even to unrestricted
  workspace. In the matrix argument two chains compensate each
  other's changes in length. For large \(K\) only a permuted path and
  isolates are needed. The short-instance classical construction uses
  at most \(n/8\) leaves per tree so there is room to extend the source.
- Theorems 2-4 cover cycles with logarithmic quantum and
  polylogarithmic classical memory. P6 supersedes the earlier strict
  deletion proofs, P7 allows growing local volume, and P1 handles
  growing cycle rank per block of the hidden terminal core. The
  large logarithmic exponents, particularly in Section 6, preclude a
  practical wall-clock interpretation. The forest argument needs the
  **whole component** to be a tree; an arbitrary attachment to a
  unique terminal route is not covered by the same space proof.

### Verification

Run from the project directory:

```sh
python3 -B src/check_preprint.py
python3 -B src/stamp_preprint.py --verify
```

The first command verifies the ZIP contents against 15 files, citation
keys, eight current source and replay bindings, five archived pairs,
the ties dependency and the current ball manuscript binding. It reports
the failed `portal-v0` run by design. Each JSON records its command and
shortcuts. The second command checks the local hash chain and the latest
snapshot of each recorded file. Neither command establishes a theorem.

| Probe in `results/preprint/` | Evidence | Important limitation |
|---|---|---|
| `directions.json` | 12 routes, 336 nodes, 324 entries, 96 resumptions, 257 direction checks from arbitrary starts, 37 multi-skip groups | Hand-selected masks, SHA-256 scores, exact classical oracles |
| `switches.json` | 540,207 proposed length tuples at \(q=1,2\), 29,817 accepted, 12 changed edges per acceptance | Canonical labels, no large-\(q\) claim |
| `balls.json` | 37,424 distances, 7,960 separation checks, eight printed paths | Known centers in the test, sparse port lookup, smaller thresholds in some cases |
| `ties.json` | 142 connected graphs through six vertices, 1,933 pairs, 346 ties, 16 alternates without a witness | Unsafe-vs-optional comparison was vacuous here |
| `ties-threshold.json` | 1,120 in-scope comparisons in the separate exact family | Six lengths did not satisfy the precondition |
| `strict.json` | 120 intervals and 340 interval-edge checks | Correct off-interval energy changed 28 readings |
| `capacity.json` | Explicit matrices, 72 transfers of an unchanged clipped profile | Floating point, two-terminal circuit only |
| `portal.json` | 288 theoretical cases completed; 1,151 correct completions in 1,152 total trials | One forced-thinning trial aborted; the archived version had nine wrong completions after skipping required pairs |

Two independent first readers (Gemini and Claude) reviewed each of four
inputs. The later readings emphasized the small-ball and forest sections.
Revisions included the one-pin derivation, two-sided windows, global
deadline, calibration versus fresh samples, bracket terminology, local
capacity caps and the cost of querying a checkpoint's predecessor.
The exact-distance change came afterwards and had its own specification,
proof and adversarial reviews. The paired-switch and long-path arguments
survived those reviews. No reader certified the whole final text.

### Artifact check

`SOURCE_DATE_EPOCH=1797340852 FORCE_SOURCE_DATE=1 make` with TeX Live
2025, using fresh out-of-tree builds for the manuscript and extracted
source, returned success twice. The PDFs match byte for byte except for
pdfTeX's document ID. No final LaTeX/BibTeX warnings or bad boxes.
All fonts are embedded. Grayscale page sheets reviewed for pages 1-48;
individual figure pages 13, 24, 29, 34 and 40 inspected separately.
All 246 internal links resolve and all 24 DOI links match the bibliography.
Private portal GET requests for both PDF modes and the ZIP redirected
to Cloudflare Access. The authenticated file handler was not tested.

| File in `preprint/` | Bytes | SHA-256 |
|---|---:|---|
| `paths.pdf` | 606934 | `59311bb12b6e9f704affcbd362c42344ba8f295d3aaa82a41109d6d3ab22bab7` |
| `paths-source.zip` | 83443 | `0d216a0a64b9049fda3eb388515bbd621bbc0b668a7ff31ee9a919003382a632` |

### First open step

In the forest proof an upper diameter bound lets one pin estimate
**all** the component volume and find an isolated hash bucket.
For arbitrary attachments, a cut seed that breaks every long interval
of the terminal route can still leave distant vertices connected
inside a highly redundant attachment. The one-pin reading then need
not see all the volume. Substituting a local effective volume requires
both a recoverable tag and a replacement for the squared-volume
shrinkage lemma. Neither follows just from the two-terminal error
certificate. Unrestricted distance-sensitive printing remains open.

## Assessment

The strongest comparison for a first outside reader is the pair of
Theorems 1 and 5. The algorithm cannot store a predecessor array or
read the output back. Even telling a competing algorithm exactly how
many vertices to print and giving it unlimited memory leaves the
same polynomial quantum query cost on some inputs. The substantial
gain on bounded-degree lists is at intermediate distances: for
\(d=n^{1/2}\) the leading power drops from 1 classically to \(3/4\)
quantumly. At linear distance the writes alone already cost linear
time. On an adjacency matrix the improvement is relative to the
number of possible entries. A physical implementation would also
need efficient coherent graph access; constructing such access from
a conventional file is not included in this model.

For expert review, start with the one-pin search and checkpoint
amortization, then the paired-switch lower bound. The most demanding
independent check is the recursive budget in Section 6, especially the
separation between a required backup and one allowed to time out. The
forest result can be evaluated without accepting that argument.
