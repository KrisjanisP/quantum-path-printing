# Printing shortest paths with quantum walks and polylogarithmic space

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25337116.svg)](https://doi.org/10.5281/zenodo.25337116)

**Research draft and partial Lean formalization. Not peer reviewed.**

Krišjānis Petručeņa ([ORCID 0009-0008-5713-5914](https://orcid.org/0009-0008-5713-5914)),
Institute of Mathematics and Computer Science, University of Latvia.

This repository records a mathematical draft dated 15 December 2026, the
Lean 4 proofs written for it since then, and the small numerical checks used
while writing it. It is published as a dated research record. Expert review
has not yet taken place. The status section states exactly what is and is not
machine-checked.

## The question

A large graph is available through local quantum queries. Two vertices
`s` and `t` are connected. The task is to print the vertices of a shortest
`s`-`t` path in order, as an append-only stream that is never reread, while
storing only a few vertex names and counters. Write `n` for the number of
vertices and `d` for the distance. The draft asks whether printing the whole
path can cost about as much as a quantum walk spends detecting the
connection.

## Claims in the draft

`Õ` hides powers of `log n`. All costs count sequential time: classical bit
operations, gates from a fixed finite set, oracle calls and writes, including
random seeds. All classical and quantum registers count toward space.

1. **Forests** (`thm:forest`). Print the unique path in time `Õ(√(nd))` on
   bounded-degree adjacency lists and `Õ(n√d)` with an adjacency matrix,
   using `O(log n)` classical bits and qubits combined.
2. **Many expensive deletions** (`thm:electrical`). Under a resistance
   promise along some path, the same times with `O(log n)` qubits and
   `O(log² n)` classical bits.
3. **Small ball bottlenecks** (`thm:balls`). The same times under a local
   volume and deletion promise.
4. **Few cycles per block** (`thm:blocks`). The same times when every block of
   the union of simple `s`-`t` paths has cycle rank at most `w`, using
   `O((1+w) log² n)` classical bits.
5. **Forest lower bounds** (`thm:hard`). On forests of maximum degree three,
   printing any `s`-`t` path needs `Ω(√(nK))` quantum queries with packed lists
   and `Ω(n√K)` with adjacency bits (and the corresponding classical bounds),
   even when the distance `K` is supplied.

The precise statements, hypotheses and access models are in
[`preprint/intro.tex`](preprint/intro.tex) and the PDF
[`preprint/paths.pdf`](preprint/paths.pdf).

## Status

| Claim | Written proof in the draft | Lean |
|---|---|---|
| 5. Lower bounds | Given; one step of the switch argument fails as written and is replaced in Lean | **Complete** for the stated query models (`L/halt-rates`, `L/halt-xor`) |
| 1. Forests | Given | Large parts checked; the end-to-end time and space bound is **open** |
| 2. Expensive deletions | Given | Large parts checked; end-to-end bound **open** |
| 3. Ball bottlenecks | Given | Large parts checked; end-to-end bound **open** |
| 4. Few cycles per block | Given; one displayed inequality fails as written, a local version suffices | Large parts checked; end-to-end bound **open** |

The written proofs have been reviewed only by AI systems so far. See
[KNOWN-ISSUES.md](KNOWN-ISSUES.md) for every known departure from the draft.

What "end-to-end bound open" means: the Lean development proves the output
law, success probability, and the recorded counts of queries, charged
operations and saved registers for explicit programs. It does not yet prove
that every step of the classical controller, and the generation of the gate
and arithmetic code it executes, fits in the claimed sequential time and
transient space. Some graph-dependent recipes in Theorems 3 and 4 are still
chosen by classical existence rather than computed uniformly.
[`formal/PROGRESS.md`](formal/PROGRESS.md) lists every remaining obligation.

The last audit (17 December 2026) built 2,205 modules and checked 4,753
catalogued results, each with its statement, source location, paper span and
axioms. The results rely only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). No `sorry`, `admit`, `native_decide` or
new axioms are used. A machine-checked statement is only as good as its
definitions: read the scope recorded for each result before relying on it.

Numerical experiments under `results/preprint/` are finite sanity checks,
not proofs.

## Layout

| Path | Contents |
|---|---|
| `preprint/` | LaTeX source, bibliography and the built PDF of the 15 December draft |
| `formal/` | Lean 4 package `PathPrinting`, catalogue of checked results, checker and verification receipt |
| `formal/PROGRESS.md` | Map from the draft's theorems and lemmas to Lean results and open obligations |
| `results/preprint/` | Experiment outputs, archived earlier versions and the timestamp ledger |
| `src/` | Experiment scripts and the ledger checker |
| `notes/` | Working proofs and source comparisons from the drafting run |
| `KNOWN-ISSUES.md` | Places where the formalization departs from or corrects the draft |

## Checking the Lean proofs

Requirements: Lean `v4.36.0-rc2` (see `formal/lean-toolchain`), Lake, and
Python 3. Mathlib is pinned to `4dcd48f9a8a6bc61472af7148f179a36c4b47c75`.

```sh
cd formal
xz -dk verification.json.xz         # 292 MB receipt from the last audit
sha256sum -c verification.json.sha256
lake exe cache get
lake build
python3 -B check.py --status --brief          # compare sources with the receipt
python3 -B check.py --resume --brief          # entry point for each theorem
python3 -B check.py --status L/halt-rates     # one result, with its exact type
```

A full re-audit (`python3 -B check.py`) rebuilds the package, checks every
catalogued statement and its axioms, and rewrites `verification.json`. It
writes temporary files under `/tmp/opencode-runtime/opencode`, which must
exist (`mkdir -p /tmp/opencode-runtime/opencode`). The audit takes a large
amount of memory and time.

## Checking the drafting record

`results/preprint/ledger.jsonl` is a hash-chained ledger of the drafting run
(15 December 2026, 13:20-16:20 UTC) with SHA-256 digests of the files
in this repository. From the repository root:

```sh
python3 -B src/stamp_preprint.py --verify
python3 -B src/check_preprint.py
```

The ledger is self-attested; the public archive date of this repository is
the independent timestamp.

## AI assistance

The draft, the Lean formalization and the experiments were produced with
extensive use of AI systems directed by the author. The author is
responsible for the content. AI systems are not authors.

## Licence

- Text in `preprint/` (including the PDF), `notes/` and the Markdown
  documents: [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
- Lean sources in `formal/`, Python scripts in `src/`, `formal/` and
  `results/`, and the data files: [Apache-2.0](LICENSE).

## Citation

Archived on Zenodo. Cite all versions with
[10.5281/zenodo.25337116](https://doi.org/10.5281/zenodo.25337116), or
release v0.1.0 specifically with
[10.5281/zenodo.25337117](https://doi.org/10.5281/zenodo.25337117).
See also [`CITATION.cff`](CITATION.cff).
