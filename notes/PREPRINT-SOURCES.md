# Path printing: sources and comparison assumptions

Read through doi.dbox.lv on 15 December 2026. The DOI strings and
stable keys for all 24 cited works are in
[sources.bib](../preprint/sources.bib). Locators refer to the editions
below. Priority is open. The central comparisons are for unweighted
undirected graphs, with every query, gate, classical operation and write
charged in the new upper bounds. The manuscript's Theorem 5 fixes the
distance exactly, strengthening the earlier upper-bound formulation.

## Closest path algorithms

- `wesoowski2024advances`, [Wesołowski and Piddock, v3,
  19 March 2026](https://doi.org/10.48550/arXiv.2408.10427).
  Theorem 1: adjacency-list access, Condition 1, high probability,
  \(\widetilde O(d^2\sqrt m)\) steps, \(O(\log n)\) qubits and
  \(O(d\log d)\) classical bits as printed. Condition 1 is equivalent
  here to \(R_{G-e}(s,t)>d\) for each path edge, since omitting one
  edge suffices by monotonicity. The strict current bound is already
  in Lemma 5. Theorem 2 under Condition 1' (constant margin) or
  Condition 2 (loop-erased walk): \(\widetilde O(d\sqrt m)\) steps;
  \(\widetilde O(\sqrt{dm})\) is **parallel depth** with
  \(O(d\log n)\) qubits. The abstract uses expected time. The
  formal Condition 2 says at least 0.537; the abstract says greater
  than 0.537. Lemma 10 requires, on each interval of length \(l\),
  both \(R/l\ge\gamma\) and constant probability of sampling an
  edge whose deletion raises resistance above \((1+\alpha)l\).
  Section 5 of the draft derives the former from the latter and
  treats a weak count at threshold \(l\). Section 6 accounts for
  sequential work, including failed attempts. Reverse-port access
  needs separate attention at high degree.
- `jeffery2023quantum`, [Jeffery, Kimmel and Piedrafita,
  TQC 2023](https://doi.org/10.4230/LIPIcs.TQC.2023.5).
  Theorem 20 concerns one edge. Theorems 25 and 26 give expected
  matrix query bounds \(\widetilde O(nL^{1+o(1)})\) on a unique
  route and \(\widetilde O(nL^{3/2})\) in general at fixed error.
  \(L\) bounds the longest simple terminal route. The general
  problem asks for edges of a path. Uniqueness, shortest distance,
  edge reporting and ordered output must be distinguished.
- `asano2011constant`, [Asano, Mulzer and Wang](https://doi.org/10.7155/jgaa.00240),
  Theorem 2: \(O(n)\) time and constant workspace registers on a tree
  in a doubly connected edge list. Bounded degrees make the local
  neighbor operations constant time. This is the natural classical
  baseline for Section 3. `barba2013space`,
  [Barba et al., STACS](https://doi.org/10.4230/LIPIcs.STACS.2013.281),
  introduce compressed stacks for sequential input, counting variables.
  The direction code in Section 3 uses many interchangeable target
  vertices, not a generic stack simulation.

## Detection, sampling and the circuit

- `belovs2012span`, v1, Theorem 3: \(O(n\sqrt K)\) matrix queries
  for connectivity with the length promise on positive inputs.
  `belovs2013quantum`, Theorem 4: a marked vertex can be detected
  in \(O(\sqrt{mR})\) walk steps with a suitable resistance bound
  in the single-source, unit-weight specialization.
  `apers2023no`, Theorem 15: logarithmic space, near-linear time
  for connectivity in quantum-walk and sorted-array access. On
  the draft's hard instances the answer to connectivity is given.
- `piddock2019quantum`, v1, Theorem 2, and `apers2022elfs`,
  v2, Theorem 1: estimating resistance with a weight bound,
  and electric-flow sampling on trees. Arrival samples do not in
  general list consecutive vertices. `ito2018approximate`,
  Algorithmica, Theorems 16-18, concerns matrix estimates and
  precision, including a spectral-gap regime.
- `apers2026elfs`, [Apers, Roland and Zhang, v2,
  12 October 2026](https://doi.org/10.48550/arXiv.2605.30013),
  Theorem 1.3 and Corollary 4.7: inverse-linear precision dependence
  using an escape-time bound or a supplied matrix parameter
  \(\mu\ge n\sqrt R\). The manuscript uses a locally observable
  error certificate and simultaneous cost accounting. It makes no
  priority claim about precision scaling.
- `gupta2019electrical`, v3, Lemma 3: change of energy on a
  connectivity-preserving deletion. `boyer1996tight`, v1, Lemma 2:
  mean success after a uniform number of Grover iterations.
  `lee2013expanders`, [Lee, v4](https://doi.org/10.48550/arXiv.1301.6296),
  abstract and Theorem 2.3: the two translations and two shears
  on the finite torus give a uniform Laplacian gap. The manuscript
  uses the lazy symmetric eight-move version.

## Lower bounds and graph structure

- `ambainis2000quantum` gives the adversary framework;
  `durr2006quantum`, Section 8, discusses parity and crossed
  matchings for connectivity problems. `wesoowski2025quantum`,
  [Wesołowski and Bao, v1](https://doi.org/10.48550/arXiv.2502.20148),
  Table 1 and Section 3.2, state an \(\Omega(\sqrt{\ell m})\)
  consequence for a single-pair shortest-path problem in a weighted
  setting. Section 8 gives direct unit-edge, fixed-hop, connected
  forest proofs including the adjacency-bit and hidden-slot models.
  The paired switch preserves the known distance, even though its
  individual chain lengths change.
- `jakoby2007logspace`, [Jakoby and Tantau, Theorem 5](https://doi.org/10.1007/978-3-540-77050-3_18),
  treats series-parallel path computation, with unary weights.
  `brimkov2017memory`, Section 4, covers read-only cactus path
  algorithms. `elberfeld2010logspace`, Theorem I.3, counts simple
  paths by length at fixed treewidth. A hidden terminal core can
  have much smaller blocks than the whole input.
- `chaudhuri2000shortest`, [Corollary 4.1](https://doi.org/10.1007/s004530010016),
  includes reporting in \(O(L\alpha(n))\) time after linear time
  and space preprocessing on constant-treewidth weighted digraphs;
  \(L\) is the reported length. `chatterjee2016optimal`, Theorem 13,
  uses polynomial preprocessing and \(O(n^\epsilon)\) space for
  \(1/2\le\epsilon\le1\). These are data structures. Both requested
  Springer papers were retrieved during the run.
- `dragan2012collective`, Section 1.2 and Theorem 3: tree-length
  and metric separators. The request for `10.1016/j.tcs.2014.06.007`
  returned [arXiv:1207.2506v2](https://doi.org/10.48550/arXiv.1207.2506);
  cite that edition. `manning2005geometry`, Theorem 4.6, uses
  midpoint bottlenecks for every pair. Section 4 of the manuscript
  uses a single terminal pair and permits long avoiding routes.

Other leads followed for model differences include
[Li and Zur](https://doi.org/10.22331/q-2025-05-06-1733),
[Miloschewsky and Podder](https://doi.org/10.48550/arXiv.2609.20651)
and [Carolan et al.](https://doi.org/10.48550/arXiv.2611.05912)
on special pathfinding instances. The maze-solving publication
request `10.1007/s11128-025-04711-y` returned
`10.48550/arXiv.2411.12191`. No pending manual lookup remains.
See also the [earlier comparison](PATH-SOURCES-180.md).
