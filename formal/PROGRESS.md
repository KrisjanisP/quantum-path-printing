# Proof obligations

Edition: research draft of 15 December 2026. `L/halt-rates` proves all six
bounds in Theorem 5 for the instruction models below. The four algorithmic
upper bounds still have open obligations. The verified units are the individual
statements in [the catalogue](catalogue.json). Start with `python3 -B check.py
--resume --brief`, then `--status <ID>` for the exact type and source match. Use `--topics`
to locate any of the 69 mathematical labels and `--find NAME` for helper
declarations, definition bodies and source locations. The numbering follows
[`intro.tex`](../preprint/intro.tex).

| Target | Proof interface | Further obligations |
|---|---|---|
| 1. Forest completion | **F/serial-program**, F/gate-program, F/serial-service, F/gate-turn, F/serial-drive, F/word-program, F/word-tracks, F/word-span, F/theater | Bound time and scratch to compute each transition and to generate guard coefficients, arithmetic dispatch and gate lists. Unchecked list-free guard generators are in `../notes/lean-staging/`. |
| 1. `lem:component` | F/arbor-price-volume-priced, F/arbor-countplug-count-schedule-eq, F/arbor-stock-schedule-packed, F/direct-first, F/length-compare | Price continuation evaluation and address arithmetic. Common padded capacities support a cap below total capacity by trimming individual requests. Heterogeneous capacities need a separate implementation. |
| 1. `lem:diam` | F/clock-root, F/one-trial, F/anchor-cap, F/guard-run, F/guard-length, F/guard-store | Stream the row coefficients and cutoffs from the classical tape under a simultaneous time and space bound. |
| 1. `lem:tag` | F/direct-code, F/tag-fields, F/rank-decode, F/bucket-eq, F/mask-room | Price the complete predicates and rank arithmetic, including transient registers. |
| 1. `lem:recovery` | F/registers, F/cell-run, F/writer-independent, F/guard-slot, F/controller-window | Price the computations that decode, change and serialize the cell, including temporary states after bad replies. |
| 2. `lem:deficit`, `lem:count` | E/graph-count, E/promise, E/count, E/strict, E/global, E/deficits, E/loss, E/off-path | E/deficits needs the electric flows and parent potential. For one deletion use E/deletion with the selected path edge oriented forward. |
| 2. Electrical completion | **E/numbered**, E/named-list, E/named-slots, E/named-matrix, E/prices, E/sort-space | Generate a common controller for the input class, bound peak storage and price the remaining local gates. |
| 2. `lem:light`, `lem:admit` | E/light-root, E/screen-success, E/word-row, E/slide-clocked, E/job-panel, E/order-rank | Bound fraction construction, register access and the remaining work of the scans. |
| 2. `lem:tournament`, `lem:wire` | E/compulsory, E/contest-winner, E/dry-sound, E/named-sides, E/named-output, E/resumable, E/cut-record-install, E/beam-jack | Price routing and decoding, including the endpoint/slot ordering. |
| 2. `lem:budget`, `lem:finish` | E/budget-contract, E/grant-scaled, E/invoice-within, **E/weighted**, E/weighted-backup, E/public-risk, E/itemized-child | The logical clock controls interruption. Bound operand generation, dispatch and all remaining work. |
| 3. Ball bottlenecks | **B/stacked-list**, B/stacked-matrix, B/stacked-bank, B/console-bits, B/stacked-price | Bound node internals, temporary workspace, sorting and codecs. Implement walk readings from the supplied access data, generate code uniformly and price the remaining scans and gates. |
| 4. Terminal blocks | **C/equipped-printer**, C/block-printer, C/grid-printer, C/outer-success, C/outer-saved, C/outer-price | Generate the writer independently of G. Bound working storage within a tick and charge all gates and writes. |
| 4. `lem:order` | **C/prefix-test**, C/prefix-fetch, C/prefix-space, C/prefix-price, C/triad-layer, C/triad-product | Stream the classical instructions without storing the expanded list. Combine the prefix bit with deletions and the physical walk probes. |
| 4. `lem:inspect` and portals | **C/grid-portals**, C/portal-solve, C/portal-stage-bits, C/grid-inspection, C/verified, C/inspection-budget, C/scan, C/replay | Compile the count stack, predicate scans and table operations inside a tick. Price the probes from the supplied data. |
| 5. Forest lower bounds | **L/halt-rates**, L/halt-xor, L/limit-rates, L/print-rates, L/fixed-rates | Complete for the stated local-instruction models. The rates hold even if some runs never halt. The short matrix proof uses a different switch. |
| Common quantum walk | F/pulse-docked, F/pulse-step, F/judged-spec, F/test-sandwich, F/loader-quiet, F/screened-fetch, W/calibrate | Price initialization, schedule generation and the finite-gate expansion of the remaining control and script entries. |
| `lem:profiles`, level accounting | W/profiles, E/profiles, W/local-probe, W/level | Supply the actual disjoint spans, guards, multiplicities and adaptive failure budget at each algorithmic level. |

## Proof choices to reuse

- **Ordered block printer: import `PathPrinting.TriadPublic`.**
  `C/equipped-printer` gives the same menu for the writer and the
  prefix circuits. `C/outer-priced-at` transfers the earlier guarantee
  to any larger public index. Apply it at `b = Triad.padding t` with
  `t = confidence n a`; read `Outer.PricedAt` for the exact price.
  `C/block-printer` clips w to `min(w,n²)` by counting unordered edge
  names. A linear bound would miss dense blocks. `C/outer-labels` uses
  twice the ceiling binary logarithm of n+1 to cover both n and the
  clipped bound plus one. `C/outer-confidence` turns the public b
  into the requested failure bound. One menu covers every dyadic tag
  `0,...,b`, before the input graph. For a fixed graph and capacities
  one writer handles every choice of pins, distance cap and mass bound.
  `C/outer-uniform` doubles the incidence bound D and uses `M=2Dn`;
  `C/outer-matrix` specializes to D=n. In particular K=n-1 is legal
  for distinct reachable terminals.
- **Choosing a scale without the path.** `C/outer-gauge` calibrates in
  the original graph until a comparison passes. Pricing only through
  the first guaranteed crossing suffices. On a good history a span of
  length m yields a binary height between m and `32(w+1)m`. Reject
  out-of-range tags. `C/outer-reach` lets `C/outer-probe` tune the
  boundary clock at a single enlarged height. `C/outer-calibrated`
  supplies one common family of profiles on a fixed shortest path,
  using the resistance fraction `1/(w+1)`. The path and profiles are
  proof witnesses, never read by the writer.
- **Outer recursion.** `C/outer-split` locates both boundaries on the
  reference path. Each child has length at most `1-(7/20)/(w+1)`
  times the parent length. Every middle consumes at least one edge,
  so `C/outer-tree` can pay both local risks once per consumed edge.
  Empty children cost zero. At each depth the disjoint child spans
  fit a single separated family. `C/outer-level` sums their loads
  by Cauchy-Schwarz; `C/outer-depth` gives `4(w+1)(b+1)` levels.
  `C/outer-price` absorbs the resulting coefficient into
  `X^1024` for `X=2^20(w+1)(2b+40)` at the working rank bound.
  `C/outer-execute` identifies the observed stack execution with the
  recursive law, including failures. It writes the source once and
  concatenates tails; replacing the middle by any shortest route
  preserves shortest length.
- **Two limits.** `C/outer-saved` bounds the live state, remaining
  ticks and remaining debit together. There is only one active
  portal stage and pending commands contain no table or seed.
  The structural tick bound can be exponential in the depth.
  `C/outer-writer` selects a recipe per step and trims it before
  each request. An unaffordable request can debit the remaining
  allowance as slack. `C/outer-success` transfers the joint bound
  to this timed execution. Only spending is bounded on every run;
  a faulty execution can emit a wrong prefix or an incorrect result.
  This leaves the controller, scratch within a step and the actual
  elementary time bound to prove.
- **Boundary search: import `PathPrinting.MaskTotal`.** Start with
  `C/grid` and unfold `Blocks.Thin.Grid.Works`. For `n > 0`, choose b
  with `n, w+1, J ≤ 2^b`, where J is a power of two. Put `h = 2b+40`.
  The station is chosen once, before the graph. Each of at most h trials
  draws at most `1038336(w+1)h²` fair bits in two tapes together. On all
  replies the `Shot` charge is at most `h(tape+calls*stride)`. Given a
  `Tuned` clock at the stated radius, bounded core, distinct pins within J,
  the two precision inequalities and `calls*η ≤ 2^(-20h)`, the chance
  of exceeding `h(tape+calls*A)` or failing to return a balanced pair is
  at most `2/2^h`. Rejection on every attempt counts as failure. The
  result prices random bits and probe steps. To give both this station
  and inspection the same explicit field, use `C/triad-menu`.
- **One field for all tags.** `C/triad-padded` chooses a rank
  `R = 2·3^k` in `[124h,160h]` with `h=2b+40 ≤ 3(2t+40)`.
  The order of 2 modulo `3^(k+1)` is R, so the binary cyclotomic
  polynomial `1 + X^(R/2) + X^R` is irreducible. `C/triad-left` and
  `C/triad-right` recover the two successive R-bit words in ascending
  powers. Use the sign of the constant coefficient. `C/triad-layer`
  instantiates `C/mask-field-moments` for this particular choice and
  `C/mask-suffix` discards unused bits without changing either probability.
- **Clean edge masks.** `C/triad-taps` packs the sign position and
  both sorted names as three h-bit fields. To evaluate the sign of
  `x·y^i`, reduce columns one monomial at a time (`C/triad-term`).
  `C/triad-pulse` multiplies by a nonzero constant under one address
  control: form the product in the second bank, use the inverse to
  clear the first, then transfer back. For zero y use `C/triad-zero`
  to handle `0^0=1`. `C/triad-all` tests the sign bits and clears them.
- **Any strict prefix.** Divide the cutoff by the size of the two
  endpoint fields. For quotient j and remainder u, accept birth before j,
  or birth before j+1 with endpoint pair below u (`C/triad-split`).
  `C/triad-earlier` counts true masks into h bits for each comparison.
  A cut beyond the tape includes even a never-restored edge. At the end
  of the tape that edge still participates in the tie. `C/triad-ordered`
  runs both static orientations and uses the borrow bit to select one
  answer. `C/prefix-test` includes reversal of both workspaces.
  The comparison list has at most `120000000000(w+1)h^5` switches
  and the joint register has at most `2^(720h)` states. Inspection
  needs only the price at w=0. The width counts the names and target;
  it excludes the classical tape and the generator of `Triad.cutList`.
- **Geometry.** `C/chain` assigns each edge of any simple terminal route
  to one core block. The gates are independent of that route. `C/geometry`
  passes rank bounds to arbitrary subgraphs and pins in the original core.
  When the pins share an original block, `C/whole` bounds the rank of the
  entire new core. For distance use disjoint distance-layer cuts of size
  at most `w+1` in series, yielding `dist ≤ (w+1)R`. No flow decomposition
  is needed. `C/partition` and `C/interval` support suppression to at most
  `3w+1` wires per block. `C/backups` uses a fixed family of at most
  `5w+3` bypass paths per original block.
- **Voltage.** `C/ordered` and `C/crossing` apply to every shortest route.
  The proof truncates energy on the surviving portions of the crossing
  path. A comparison on arbitrary disconnected unpinned components would
  depend on the representative of the voltage there. The outer lengths
  contract by a factor at most `1-(7/20)/(w+1)`. For a first reliable
  half-crossing, `C/grid-scale` gives `dist ≤ J ≤ 32(w+1)dist` and
  `C/grid-voltage` turns the distance-dependent precision condition into
  a public sufficient test. This implication assumes accurate readings.
- **An alternative to the appendix's key law.** Import `PathPrinting.MaskEdge`
  for the one-layer small-bias construction. The all-positive mask marks
  an edge for restoration. `C/mask-centered` charges singleton tuples
  to discrepancy and counts tuples with no singleton separately. With
  fresh independent layers, the key is the first restoration index followed
  by sorted endpoint fields. In particular the chance of still being
  absent after j layers is *at most* `r^j`. The proof does not give the
  uniform integer law or the ideal-product comparison in the appendix.
  For `C/mask-few`, freeze one missing edge of each damaged wire before
  the next layer. Reconnecting the pins requires a distinct restoration
  from this set for each closed block. A single conditional count estimate
  controls simultaneous repair.
- **Why selection does not bias the route estimate.** `C/mask-length`
  charges every selected edge to the last restoration on the selected
  segment of its block. At that layer the block was still disconnected
  by `C/tree-route`, so `C/mask-charge-path` bills it to a fixed comparison
  path. Wires used in that block were fully present at the next layer.
  `C/mask-depth` repeats the batch bound on every subwalk, using its own
  endpoint pair. The union bounds cover fixed core pairs in a fixed graph
  and its punctures, not arbitrary adaptively chosen subgraphs.
- **What is fresh after a crossing.** `C/front` needs `FirstRoute` for
  the terminal pair only. `C/seeds` recovers the unconditional product
  marginal even through the intervening measurement. Charge `C/mask-final`
  against this marginal. Use `C/mask-new` conditionally for the missing
  edges on the selected block's witnesses. `C/advance` searches a route
  after removing the current vertex, but computes its projections in the
  enlarged forest before removal. `C/retired-room` spends a new nonbridge
  on each move; the retirement history is proof data. Use `C/boundaries`
  for the separate soundness and exhaustion terms.
- **Inspecting a pair: import `PathPrinting.InspectPublic`.** Unfold
  `Blocks.Inspection.Sheet.Works` and `Sheet.Station.Valid`. Given public
  bounds `n,w+1,H ≤ 2^b`, binary H, and `h = 2b+40`, the order sampler is
  chosen once. The initial comparison in the surviving graph D can
  exclude the pair only when no walk of length at most H exists. Otherwise
  `C/setup-near` supplies a witness of length at most `2(w+1)H`. At most
  h attempts each use a fresh tape of at most `348h²` bits. The wire
  failure is charged on every attempt. Losing the witness enters the
  exhaustion term only. Under the conditions of `C/verified`, failure or
  overcharge has probability at most `2/2^h`. A saved seed has its own
  replay guarantee at `Sheet.risk`, separate from this inspection.
- **Counting and replay.** `C/first-cut` finds the leftmost cut by
  following maximum-key pivots, retaining a fallback edge. It compares
  the pivot key to the cutoff directly. `C/local-checks` recalibrates
  prefix probes on the retained graph. The deletion test uses all of
  D except the candidate edge, at four times the piece scale. A positive
  test supplies a detour and extends `Peel`; a negative test forces the
  orientation on every shortest remainder. `C/scan` consumes the nested
  certificates. Replay uses only prefix probes and writes the path
  tail in order. `C/replay-stack-card` counts the pending task stack,
  even on faulty replies. The hard scan cap is a coarse recursion for
  all outcomes. The sharper allowance below is a success-event bound.
- **Why the local charge scales as a square root.** `C/charge-marks`
  indexes a level's charges by the initial vertex and every head after
  a cut. `C/density` applies simultaneous regularity to the core of
  each *subwalk's own endpoints*. Whole wires suffice even for a
  window selected after sampling. `C/inspection-windows` bounds both
  the number of marked starts times the piece scale and the number
  inside any window of radius U times that scale. For a selected simple
  path, `C/anchor` extends a tent constantly over attachments. A tent
  meeting a kept vertex is replaced by the constant one. Otherwise
  all unused core edges have zero drop. Double and clip a centered tent
  to cover the piece by its energy estimate. At most `2w+2` exceptional
  windows and one window around a point's projection contribute there.
  `C/lanterns` needs `Uθ ≥ 512`. Multiply by the outer profile g and
  use `E/product-energy`, `E/product-mass` and `C/cauchy`. The resulting
  scan or replay charge is at most `tariff(w,h,U,P) sqrt(H m)` for
  `m = OnePin.normSq (weight c) g`. Add `T+h(tape+T)` for setup and
  retries. Neither the tents nor g are controller inputs.
- **Dijkstra and restarts: import `PathPrinting.PortalPublic`.**
  The portals are the two middle endpoints and both ends of each
  deleted edge. `C/portal-last-leg` and `C/portal-minimal` justify
  settling the least score directly: a shortest walk splits at the
  deleted edges, and each required surviving leg is short enough
  to be inspected. This avoids completing a hypothetical fixed
  graph after adaptive inspections. Explicit edges cost one.
  `C/portal-search` discards every score and seed when an inspection
  returns a new nonbridge. There are at most w restarts and
  `(w+1)(2+2w)²` inspection slots in total. `C/portal-lift` follows
  recorded predecessors; `C/portal-print` uses fresh probes to replay
  just the surviving arcs in forward order. `C/portal-solve` includes
  its own parent calibration. `C/portal-stage-bits` counts the
  saved stage at `2000(w+1)h²` bits, including the deletion list and
  one replay stack, under the page and clock hypotheses.
- **Lower bounds: import `PathPrinting.HaltRates`.** `L/halt-rates`
  combines all six entries. Fix K and n before choosing the program.
  Success means halting within T queries and emitting the support of
  any simple path, with total probability at least 2/3 on each instance.
  `L/any-path` reduces the sum over accepted strings to the unique path
  of a forest. The bound also applies when calls beyond T are possible
  but do not count as success. The program can loop locally, use arbitrary
  classical control and append a block of symbols at a time. Neither model
  passes the growing output to the controller.
- **What counts as a quantum step.** `Deferred.Machine` permits any complex
  inner-product workspace and a fixed finite alphabet of refined outcomes.
  A local step supplies one linear operator per label preserving inner
  products in sum. Discarded indices can be hidden from the next control
  and write. `L/observe` realizes a gate followed by a finite basis
  measurement. The model takes the refined operators as primitives; it
  does not assert a representation theorem for arbitrary channels. A query
  applies one answer-dependent isometry at each address. `L/machine-xor`
  realizes the coherent word action on every target sector. In the
  fixed-D family capacity is public, and the slot interface additionally
  gives degrees. The matrix interface gives only adjacency bits.
- **Actual halts.** `L/gap-eval` groups up to j local steps before each
  query and after query T. A pending local instruction at timeout stays
  live forever (`L/gap-frozen`); a pending query at cap also scores zero.
  `L/halt-exact` identifies the sum of squared selective norms with the
  normalized measured probability of the pair `(none,w)`. Removing the
  control test gives an upper bound (`L/back-stream`). The boundary
  examples `L/exact-halt`, `L/overquery`, `L/no-halt` write the same
  two symbols, then halt at the cap, exceed it or loop. The classical
  `Hidden.Clerk` uses j total instructions instead. Local moves draw
  from a PMF and can write; queries branch on finite encodings. Its
  `none` result means failure, and `some []` is a genuine empty halt.
  Both limits are subprobabilities (`L/quantum-mass`, `L/clerk-mass`).
- **Finite execution.** `L/sample-mass` relates a normalized conditional
  draw to the unnormalized child, including a zero-mass parent.
  `L/sample-run` identifies the whole forward state law. For finite
  workspaces `L/defer` packs histories in orthogonal sectors. Each
  branch uses the answer action of its own control. The common step
  extends from the occupied sector by Gram equality (`L/gram-move`).
  Classically `L/freeze` samples trees for the finite reply branches
  before seeing the input; only the selected branch's marginal matters.
  `L/print-rates` tests the stream at the horizon, which can include a
  correct prefix on a timeout.
- **Why the threshold survives.** The supremum over finite clocks can
  equal 2/3 without any finite clock attaining it. `L/halt-quantum` and
  `L/halt-classical` give eventual success at each smaller level.
  For fixed n, encode degree replies by `Fin 4` and test repetition-free
  words. `L/tree-limit` takes a subsequence on the finite set of realized
  Boolean hit tables and lifts its limiting law to trees. `L/gram-limit`
  compresses the quantum histories in each output sector, preserving
  joint inner products across inputs, times and addresses. A simultaneous
  limit still has a common start, one isometry per answer and common
  operations between queries (`L/gram-action`, `L/gram-realize`).
  The circuit realizes all required success inequalities at once. This
  proves `L/limit-rates` without requiring a common local time or dimension.
- **Hard inputs: import `PathPrinting.MatrixLaw`.** `L/fixed-rates`
  combines the three oracle models for circuits and distributions on trees.
  `Hidden.Instance` requires acyclicity, degree at most three, distinct
  connected pins and distance exactly K. All six theorems use vertices
  `Fin n` and the public pins 0 and K. The success predicates `PrintsLists`,
  `PrintsSlots` and `PrintsMatrix` allow any simple walk, without supplying
  its support to the strategy. `L/chain-path` constructs such a walk;
  `L/chain-support` uses acyclicity to recover the rank of every entry of
  any valid output. `L/chain-dist` uses an actual shortest walk.
- **Shared lower-bound argument.** Take a finite set of inputs X and
  choices D, and a permutation e of `X × D` whose paired inputs require
  different outputs. At a fixed input x and address i, sum the nonnegative
  fee over choices d; write L for a uniform upper bound. For classical
  trees require the two fees of a changed address to **sum** to at least
  one. If both runs are correct, their first unequal replies occur at an
  address both runs visited. Summing this charge over pairs gives
  `2|D| Pr[correct] ≤ |D| + 2TL` (`L/tree`). `L/randomized` averages over
  an arbitrary PMF of trees, so `|D| ≤ 6TL` at 2/3 per-input success.
  For quantum queries require the two fees to have **product** at least
  b. Weighted arithmetic-geometric mean bounds the changed-address
  contribution (`L/rival-query`). Reindexing by e gives mean query cost
  at most `L/(|D|√b)` (`L/rival-mean`). Thus `|D|√b ≤ 36TL` (`L/tariff`).
  `L/circuit` derives the binary overlap hypotheses from the two required
  answers and exclusive tests. The output test space J can hold the full
  state, not just the single-address workspace H.
- **Long lists and slots.** Use `m=floor(K/4)` disjoint four-vertex pieces,
  joined by fixed edges. This variant of `bounds.tex:333-358` avoids
  shared variable ports. Label positions `4i+1,4i+2` swap on bit i.
  The partition into odd links is invariant (`pos_odd`). The two even
  links of piece i use its hidden location at all four ends. Fixed links
  use slot b, except at the last vertex which uses zero for its sole
  fixed link. Use `b=D-1` for reciprocal slots and `b=1` for lists.
  `L/packed` proves exact prefix occupancy. `L/port-transport` proves
  that a single logical lookup preserves both original slot numbers.
  The degree is constant across the family (`L/graph-degree`).
  The choice is a row and a new location, **including** the old one.
  Flip the bit and exchange stored and proposed locations. This is a
  permutation even for one location. `L/hidden-cover` handles aliases.
  Classically the proposed-site indicator has L=1. Quantumly charge
  one for the chosen row plus b for the proposed site, giving L=2b
  and product at least b. `L/hidden-c` gives `mb ≤ 6T` and `L/hidden-q`
  gives `m√b ≤ 72T`.
- **Long matrices.** `Hidden.Segment.Orders` permutes the K-1 internal labels.
  With `r=floor(K/4)` take left cut i in `[0,r)` and right cut j in
  `[2r,3r)`. Reverse positions `i+1` through j. The pins and padding
  are fixed; the label at `i+1` changes. For either directed address,
  look at its two ranks in increasing order. In the nonedge input the
  ranks are `(i,j)` or `(i+1,j+1)` (`L/reverse-new`); in the edge input
  they touch i or `j+1` (`L/reverse-cut`). The corresponding indicator
  sums are at most 2 and 2r. The classical proof charges only insertions.
  The quantum proof charges r times insertions plus removals. This gives
  `r² ≤ 12T` and `r√r ≤ 144T`. Repeated queries and both orientations
  are allowed. The classical proof bypasses the transcript and Stirling
  argument of `bounds.tex:323-331`.
- **Short quantum matrices.** The [equal-length switch](examples/switch.md)
  avoids conditioning. `L/braid-setup` uses one fixed parity chart and
  all labellings fixing the terminals. Set `q+1=12m+e`. Straighten the
  two tracks of each row by cumulative parity. Only the even row connects
  both heaps. Give each side a chosen opposite-half leaf, and permute the
  heap by a depth-dependent XOR (`L/braid-shuffle`). Unselected arms
  follow their leaves. Cut each of the three active lists in three places
  and recombine the pieces. The inverse swaps the two cut parameters.
  `L/braid-turn` recovers the full labelling. `L/braid-answer` uses the
  old connector's entrance to separate all paired answers. Among `r²m²`
  choices, `L/braid-fees` gives sum ≤ `36r²m` at each ordered address;
  `L/braid-changed` gives product ≥ `r²m` on every changed adjacency bit.
  Therefore `rm√m ≤ 1296T`. `L/braid-room` gives `n ≤ 768rm`, `K ≤ 48m`.
  This proves the rate by a different argument from `bounds.tex:152-296`.
  For the paper's variable-length switch `L/symmetry` concerns accepted
  lengths alone and `L/splice` concerns lists. Pointwise spread after
  conditioning can fail for a shortest arm. Those lemmas are independent
  of the rate proof.
- **Short classical matrices.** Two heaps with `2r` leaves apiece, one
  bridge, and a fixed left extension of length `u=K-2h-1` suffice. The
  terminals and all names are set before selecting the bridge. The
  unique path reveals the left leaf (`L/span-route`). Pair each input
  with one of `r²` bridges with both leaves in their respective opposite
  halves. An address pays one exactly when it is the rival bridge in
  either order. The sum is at most one (`L/span-sum`), and the first
  differing reply is covered (`L/span-charge`). This gives `r² ≤ 6T`,
  hence `n² ≤ 6144T`. Neither proof queries a degree on the matrix.
- **Short lists and slots.** `L/rail-scale` takes
  `r=2^floor(log₂(n/(8K)))`, `2r=2^h`, `q=K-2h-2`. Each of two binary
  heaps has 2r leaves. Join each leaf to the zero track at its end by
  one extra edge. This makes the route length exactly K. Both tracks
  per row, the heaps and the two unused heap zeros take `4r(q+3)` labels.
  `L/rail-names` fixes all labels before the board is chosen. Color each
  track by the color at its left end, using cumulative parity to transport
  that color across every matching. The only cross edge is the winning
  right attachment. Within each side every vertex has at most one lower
  neighbor (`L/rail-down`, `L/rail-bridge`). The graph is a forest.
  `L/rail-join` joins two simple heap paths and one track. `L/rail-route`
  forces **any** valid output to contain just the winning entrance.
- **Address reduction.** `L/rail-transfer` shows that occupied directions
  are fixed even on boards outside the promise. Number them once. At
  a heap vertex give each direction one slot. At a track vertex give
  each direction `b=floor(D/2)` slots, choosing the location of that
  bit for a matching edge. Taking `b=1` gives packed lists. Use
  `--uses Hidden.Rail.Chart.slots_access L/rail-read` then
  `--trace L/rail-read L/rail-site` to recover the single logical lookup,
  including both orientations, degree queries, empty answers and padding.
- **Quantum parity search.** Split 2r rows into two equal classes. Flip
  and relocate one bit on the even row and one on a selected opposite-class
  row, allowing either location to stay fixed. Store both old sites and
  exchange winner and rival. There are `r(qb)²` draws. Charge the original
  hidden-site rate on the winning row, r times that rate on the selected
  rival. `L/parity-tariff` gives sum at most `2rqb²` and product at least
  `rb`. `L/tariff` gives `q√(rb) ≤ 72T` (`L/parity-q`).
- **Classical parity search.** The reference board has every row odd.
  For each row and column compare its run with the run after flipping
  that bit at its occupied location. A different answer forces a probe
  there. Exchange the old location with an arbitrary proposal on the
  blank board. By comparing transcripts until the first probe of either
  site, either the original run probes the proposal or the exchanged run
  probes the old site (`L/parity-probe`). Reindex over all blank boards
  and proposals. At most `2T` hits per board on average, plus at most
  `qb` correct guesses (`L/parity-total`), suffice to cover all wins
  among `2rqb` trials per board. `L/randomized` gives `rqb ≤ 6T`.
  Blank inputs need only total, bounded runs, never correct answers.
- **Start here for the forest writer.** Import `PathPrinting.ArborWordSuite`.
  Given n, distinct `s,t : Fin n`, `1 ≤ D ≤ n` and
  `2^(⌈α⌉₊+22) ≤ n`, `F/word-program` chooses a `Rig` before any
  forest or oracle. Put `u=clog₂ n`, `a=⌈α⌉₊`, `p=clog₂ D`.
  `WordSuite.list` uses `l=2^p` reverse lanes and `r=1+u` reply bits;
  `.slots` uses `l=0,r=1+u+p`. For `.matrix` set D=n,
  `l=0,r=1`. D bounds the number of ports per vertex. The list
  space bound needs a fixed supplied D, even when many ports are
  empty. It applies to every fixed degree bound in that layout. The matrix
  guarantee has no degree restriction. Theorem 5 already gives the
  corresponding lower bounds on the subclass of degree at most three.
- **Quantifiers and success.** Specialize `WordSuite` to a reachable
  forest and its oracle data. `Zeroed.base` recovers `Reflected`, whose
  `base.base.base.exists_raw` supplies an extension to all address words.
  `Zeroed.run` works for every such extension. `Feed.Restored.fixed`
  uses `M=2Dn` and charges the replay at
  `logPrice n·sqrt(2D)·sqrt(nd)` for lists or
  `logPrice n·sqrt(2)·n·sqrt(d)` for matrices. `Feed.Restored.volume`
  uses the actual component volume W on success and a caller-supplied
  `W ≤ M ≤ 2n²` on all outcomes. These prices are **debits**. Read
  `Meter.Restored` for the conversion to instrumented costs.
  `RestoredRun.success` bounds the probability of missing the conjunction
  of ordered output, debit and all tariff bounds by `1/n^α` when `d ≤ K`.
  `RestoredRun.support` needs only `K ≤ n`. Clocks can still use total
  capacity because the inclusive deadline is enforced before each
  reading. On overrun the writer keeps earlier output and charges the
  remaining balance. The retained prefix can itself be wrong.
- **Control.** `wordEnter` and `wordStep` take public dimensions and
  numbered pins. Entry also reads the stream state and balance. An
  instruction reads one saved word, returns the turn result or makes one
  request, and saves the next word on reply. `F/word-fields` identifies
  these functions after transport to the specification numbering.
  `F/word-tracks` covers every reply, even of probability zero.
  `F/word-unroll` uses `schedule_packed` for observation fuel only.
  `countSchedule_eq`, `driver_eq` and `Station.replay_eq` connect this
  code to the measured law. `Station.advances` propagates legality.
- **Continuation storage.** `F/step-bind` keeps the first token at
  termination and reconstructs its result when entering or resuming
  the continuation. `F/step-dispatch` uses the terminal token itself
  as the component reply. The result type can be infinite. `F/turn-starts`
  ensures every counted component issues at least one request.
  `F/turn-code` combines the projected outer traversal and the seven
  packed components. `F/turn-call` needs legal sites; `program_ok`
  supplies this for every desk. The measured edge search reuses the
  first orientation test and equal lengths. Equal endpoints can give
  an immediate failed round (`F/token-round-diag`).
- **Bit layout.** `F/word-roundtrip` covers the optional scale and
  dependent desk, a rejection tag, the unspent `400u`-bit balance,
  the outer word and the tagged component word. Mutually exclusive
  branches share their registers. `F/step-clip` admits exact payment;
  an overrun reserves the balance before halting. `F/word-span` bounds
  the stored word by `stationWidth a · u`. A bit-vector function need
  not be efficient to evaluate. In particular use the numerical `n`
  for `Fintype.card (Fin n)`, stream the large padded fields and bound
  temporary storage during decoding and recomputation. The small
  `examples/station.lean.in` cases exercise individual codecs, clipping
  and address sweeps. A full zero-balance `wordStep` smoke test at
  `n=2^22` timed out after 55 seconds. No speed claim follows from it.
- **Counters.** `F/reflected-coupled` constructs one law with two
  sets of counters. `F/station-couple` uses identical answers at each
  request and projects out each bill, including interrupted turns.
  No counters or printed vertices feed back into the dialogue.
  At debit w there are at most `4w+5·attempts n (a+2)+2` requests
  and `2420000000 u^5 w` arithmetic bit writes. The six-word engine
  runs from arbitrary dirty buffers and emits exactly the descending
  clock thresholds. `Bits.immediate.arithmetic_blocks` chooses
  fixed-tap code by existence, separately for each precision. Pricing
  its generation and dispatch remains open.
- **Walk controls.** `F/operates` uses the panel and masks from the
  encoded request. Two shifted hash comparisons, an optional exclusion
  and a strict identifier bound give the mark. The vertex reflection
  acts on unmarked vertices with clear spectator registers. Its middle
  action is a negative branch swap at slot zero. The final pin sign
  uses a separate pair of full-word comparisons. The short-branch
  Hadamards change the low slot bits, so erasure cannot assume the
  entire input was fixed. `F/stripe-respects` preserves precisely the
  range-test level sets required by `F/test-sandwich`.
- **Clean auxiliary banks.** `F/pulse-docked` composes the opening,
  move and closing on the enlarged space without discarding intermediate
  amplitudes. For every real input field the three auxiliary banks
  return to their home states. The reader home includes the address
  of the first request at `(s,0)`, which can be nonzero. `F/reset-pulse`
  and `F/reset-read` use NOT sweeps to prepare and erase this address.
  The full-register equality precedes the restriction to clean outputs.
  `F/reset-zero-order-fee` charges at most `2(u+p)` per turn and final
  fetch, including idle panels. `F/reset-metered-run` uses the same
  history, with local prices stretched by `1+2(u+p)`. `F/pulse-step`
  identifies the enabled walk and disabled identity. `F/loader-quiet`
  clears the preparation coin even on the dummy pair. `F/endpoints-eq`
  rejects equal words and invalid bus addresses.
- **Readout costs.** `F/turn-factor` adds `3200u²+8r(l+1)` to the
  screened local-script factor. A blank comparison and flag check costs
  `4(b+k)+7` entries even on an idle panel with no script. `F/blank-bound`
  therefore charges a separate column at most `260u+7` per request.
  `F/meter-project` recovers the original receipt law exactly. With
  `b ≤ 33u`, `k ≤ 32u`, and both the slot and panel widths at most
  `27u`, `F/theater` bounds all named banks together by
  `(activeWidth a+1550+2a+4l)u+2r(l+1)` bits of capacity.
  Some entries still combine several controls in one operation.
  Their finite-gate expansion and the controller's transient storage
  require separate proofs.
- **Physical reader.** The routed script adds at most `52u+10`
  selector operations per raw XOR (`F/wired-program`). The assembled
  script adds the reversible reply decoder, controlled bitwise latch
  and bitwise exchange. Relative to the routed script its local count
  grows by at most `40(l+1)u` and its XOR count is unchanged.
  `Front.contact_spec` includes the final fetch and the disabled
  sectors. The list scan checks the original request vertex; the
  lowest matching reverse port wins. A bad lead suppresses the result.
  `F/connected-bench` bounds the archive, selector, decoder and delivery
  word together by `(activeWidth a+930+4l)u+r(l+1)` bits of capacity.
  This is logarithmic for fixed D on lists and for all matrices.
- **Packet and retention circuit.** `F/screened-program` uses `Feed.play`
  with `screened` instead of the earlier `assembled` execution. In
  `F/ingress-code-run` the packet is a validity bit and the selected
  vertex and port. Invalid and auxiliary inputs issue `(s,0)` and, if
  enabled, XOR the source word into the destination. `F/screened-fetch`
  permits arbitrary destination, replies and selector on entry. Only the
  added tray starts clean. In both sectors the reverse sweep restores
  that tray. One fetch uses exactly `2(l+1)` ordinary oracle calls.
  `F/screen-agrees` gets the guard from the encoded line. The circuit
  sorts the two names, shares one hash workspace among the rows,
  ORs the flags and tests an optional exception with two consecutive
  thresholds. The forward sweep costs at most `120(a+22)u³` entries.
  `F/gain-le` bounds the local-script factor relative to the routed
  reader by `(40(l+1)+420)u + 240(a+22)u³`. `F/workshop` bounds the
  combined registers by `(activeWidth a+1100+2a+4l)u+r(l+1)` bits.
  This prices the generated scripts. Producing them, including the
  torus coefficients, and evaluating the controller inside each
  transition still need time and peak-storage proofs.
- **Earlier fixed-graph run.** Import `PathPrinting.NumberedModel`.
  Fix `G` on `Fin n`, distinct connected `s,t`, `1 ≤ D ≤ n` covering
  the ports and `2^(⌈α⌉₊+22) ≤ n`. Set `a=⌈α⌉₊`, `u=clog₂ n`, `M=2Dn`.
  `F/numbered-program` chooses the controller and arithmetic engines
  before the port order. After the ports, one family of devices and one
  `BusTable` work for every supplying adapter with decidable equality
  and at most `2^(2u)` addresses. Use `F/numbered-slots` for reciprocal
  slots, `F/numbered-list` for padded neighbor lists (`l=2^clog₂ D`),
  or `F/numbered-matrix` for adjacency bits (`D=n,l=0`). Only the
  joint success event needs `d ≤ K`; support bounds hold for all `K ≤ n`.
- **Which word is executed?** `BusTable.issue` passes the store's word to
  `ClockCommand.fromWord`. `Device.fromBus` uses the decoded reader and
  face during evolution and the decoded endpoints for the final fetch.
  `F/bus-experiment` is equality of scratch, both counts, amplitudes
  and decoder. `F/bus-issue` includes all successors; `F/bus-ledger`
  is exact PMF equality for every fuel and start. The row still supplies
  scale and dimensions, loader, driver, blank test, postprocessing,
  continuation and modeled tariff. For a graph-independent choice
  of control and arithmetic use `F/measured-program` instead. For
  concrete pinouts, decoders and retention use `F/screened-program`.
- **Price a refinement once.** `LedgerPrice` retains the timed output and
  power debit. On the very same run, `F/ledger-support` counts emitted
  vertices, steps, draws, the device tariff and paired script counters.
  A live turn costs `4(l+1)` raw XORs and `8(l+1)+3` register-wide
  permutations. A live terminal fetch, even on failure, costs `2(l+1)`
  and `4(l+1)+1`. `W/inventory-rate` bounds these by `6(l+1)` and
  `12(l+1)+4` per power unit. For a modeled tariff rate `R` and
  `v=pairWidth n a+2`, replace a power target `t` by
  `(R+5v)t + v startup(n,a)` for the total, including the zero-debit
  instructions. `F/weighted` transfers pointwise implementation costs.
  Counters and output are observations, never continuation inputs.
- **Bits and restoration.** `F/pair-ticket` pays for sequential fresh
  Booleans with exact uniform pair law. `F/command-offset` includes
  the unused final command block. `F/stride-gates` implements both
  directions with a `3u`-toggle ladder for a `u`-bit coordinate.
  `F/hash-probe` and `F/stream-collect` restore their auxiliaries.
  `F/mask-word` reconstructs the two predicates; `F/bus-table` includes
  the live bit and optional pins. `F/mask-room` bounds the named scan
  banks only; the per-word bound does not bound table storage. For
  arbitrary finite vertex types the enumeration is a choice. On `Fin n`
  use `F/numbered-vertex`, `F/rank-decode`, `W/bus-parse`, `W/bus-deliver`
  and `W/bus-endpoints`.
- **Ball deletion.** Import `PathPrinting.BallProfiles`. A ball uses
  reachability as well as `dist` because the latter is zero for
  disconnected pairs. `remove` deletes all incident edges. Use
  `B/splice` in the restricted network rather than adding flows and
  dropping a cross term. `B/local-ball` includes disconnects by testing
  all avoiding flows. `B/graph-middle` sums once over the union of
  incident edges, using a spaced subfamily and voltage duality.
  `B/representatives` applies from `minimumLength` inclusive.
  `B/short` and `B/resists` handle shorter subwalks on the promised
  path. `B/dyadic` gives minimality of the exponent and `B/profiles`
  fixes that rate before choosing the locality parameters.
- **Start here for the ball printer.** Import `PathPrinting.TableAccess`.
  Use `B/stacked-list`, `B/stacked-matrix` or `B/stacked-bank`. Set
  `N = card V`, `L = clog₂(N+1)`, `δ = N^(-a)`, `a ≥ 0`, `A ≤ C L^k`.
  `B/log-price` gives `F = (200001 + α⁻¹ + a + C)^550 L^((k+1)550)`.
  The joint success event is shortest ordered output and an invoice
  at most `2F sqrt(DNd)` on lists (`0 < D ≤ N`), `2F N sqrt(d)` on
  matrices or `F sqrt(2Wd)` for actual source mass `W ≤ M ≤ 2N²`.
  It needs `d ≤ K` and `Promise`; failure is at most `δ`. The hard cap
  takes the ceiling with `K,M` in place of `d,W` even on faulty runs.
  Settings precede `G`. One fixed-instance node engine for the supplied
  graph and access data precedes `s,t,K`. For general `0 < δ ≤ 1` reuse
  `B/slots`, `B/bank` and `B/sized` with `size N A α δ`. See `B/plan-sized`
  for the exact equations and node allocation. `B/padded` is the earlier
  walk-only model with exact neighborhood operations.
- **Which work is counted?** `Settings.Printer.history` returns
  `((((status,output),powers,searchXors),cycles,tableWork),debit)`.
  Use `B/cycle-ledger` to recover `slotLaw` and `B/stacked-price` to
  charge the two sensor counts, output length, cycles and table work.
  At debit `i` the combined cost is at most `fixed A + tariff b A α * i`.
  `B/public-cap` discharges `d ≤ N` for the list and matrix printers.
  `B/cycle-fit` checks the residual before each shot or whole search ticket.
  The `B/read-tree` plus prefix ends with one minus row even on a miss;
  `B/calibrate-builds` uses `expose_rows`, `Tree.demand` and `B/mean-code`
  to realize the coupled law with single Boolean requests. `B/survey-code`
  includes null draws, the two balance probes and score on `eraseSet`.
  `B/evolve`, `B/verify-xor` and `B/execute-cap` cover search, verification
  and recovery against one forward-list or matrix oracle. `Sensor.measure`
  uses a selected witness of the permitted law and tariff. The counters
  belong to that execution. No claim follows about unique command identity,
  uniform generation, primitive gate cost, or raw queries for **walk** shots.
- **Preserve the recursion proof.** `B/reliable-slots` supplies `Reliable`
  for `B/table`, `B/emit` and `B/print`. Half-open spans (`B/siblings`)
  pay for at most `m` table levels at each of `m` print levels. Fresh
  singleton computations retain only the minimizing junction. `B/stream`
  uses `Stream.ticks` for termination. `B/node-debit` and `B/ranked` let
  `B/linear-fuel` replace it by `3 + (baseRadius+2)*timer` writer ticks.
  At most `2 + (baseRadius+2)*debit` writes occur, including earlier
  writes on timeout. A failed prefix need not be shortest. `B/online-list`
  and `B/online-matrix` use this earlier outer writer. `B/stacked-lift`
  transfers its guarantees without assuming the same sensor trace.
- **Keep the two stacks together.** `B/flat-table` replaces each old
  call by a start cycle, table transitions and a return cycle. `B/busy`
  uses silent sequential composition so an overrun inside a table keeps
  all prior writes. `B/actual-ticks` uses the converse: if a continuing
  prefix were too long at its own debit, running it at that smaller
  deadline would reach fuel exhaustion. `B/console-halts` excludes this.
  Thus `B/cycle-counts` bounds actual cycles by
  `9 + (3*(baseRadius+2)+4)*debit` across all recomputations.
- **Faulty outcomes and storage.** `B/node-safe` bounds every supported
  leaf or split without needing `ExactGrid`. The current depth `n` and
  saved frame count add to the depth cap. A frame retains at most one
  sibling. At most `A²` cells per grid have route lengths ≤ `baseRadius`
  and costs ≤ `baseRadius * 2^n`, even on inaccurate histories. Never
  bound such costs by graph distance. `B/sum-bits` covers losing sums too.
  `B/merge-work` implements the exact least tie winner and sorted grid;
  `B/merge-cost` counts inspected keys, additions, selections and stores.
  `B/console-bits` gives `workWidth A baseRadius depthFactor 1 * L²`
  stack bits plus `counterFactor b k α a C * L` counter bits at `K ≤ N`,
  with `M ≤ 4N²` after doubling. This is between-cycle state cardinality.
  The inverses `readDesk` and `unpack` use choice. `B/one-node` is
  structural: any register invokes at most one node on boundaries of
  size ≤ A. Continue inside `Settings.askSlots_builds`, `queryGrid` and
  `surveySlots` for node memory and predicate costs.
- **Start here for electrical printing.** Import `PathPrinting.NamePaper`.
  `E/numbered` chooses `e,g,k,u` before n. On every sufficiently large
  `Fin n`, expand `NumberedRuns`, `Profiled` and `Beam.Bench.AtRate`.
  For distinct pins, the original promise at β suffices (`E/count-mono`).
  `E/prices` bounds the **itemized** receipt by
  `8·10^19 (1+F)(l+1) N^825 sqrt(2Dnd)`, jointly with shortest output at
  risk `n^(-α)`. All histories fit the bound with n replacing d. Use
  `E/list-envelope` for fixed D and `E/matrix-envelope` at `D=n,l=0`.
  `E/named-device` bounds each walk device, including on faulty histories.
  Public dimensions are shared; `Spool.startQueue` still takes graph-specific
  data. The joint receipt is not a full sequential gate bound.
- **Earlier typed interface.** Import `PathPrinting.TypedModels`.
  `E/query` gives `Ten.Public` and `Electrical.QueryRuns` for all large n.
  Expand `Spool.QueryAccess`, `Beam.Bench.run` and `Beam.Bench.Costed`.
  `E/itemized-joint` prices the same histories as the output guarantee.
  Put `N = Ten.size n` and `X = N^20+1`. The logical cap
  is `X ceil(1+2 N^800 sqrt(K M))`, the success price `X (1+2 N^800 sqrt(d W))`.
  For timer writes plus flips, raw XORs and script permutations apply
  `startup + u + (4u+18(l+1)+4)T` to either price (`u=perEvent`).
  `E/itemized-run` adds `Beam.extra (box R n) labelWidth * T` for local
  comparisons and filter operations, including the terminal batch.
  `E/query-list` has `l=C` reverse positions; `E/query-matrix` and
  `E/query-slots` have `l=0`. `E/query-budget` uses any `K ≤ n, M ≤ 2n²`,
  with `d ≤ K` and `W ≤ M` needed for the success implication.
  The cap applies even outside the promise. On success a real one-unit
  source write is followed by each ordinary edge's destination; the
  resulting list equals the support of a shortest simple walk. A timeout
  retains earlier writes, which need not form a shortest prefix on a bad
  history. Import `PathPrinting.TimerModels` for `E/serial`. Counting
  timer writes, scheduled powers, flips and verifier reads gives
  `startup + u + (1+4u)T`. `E/serial-list`, `E/serial-slots` and `E/serial-matrix` give
  `Spool.SerialAccess` at the matched capacities below. Use `E/shared`
  for the logical debit and both shot counters. The earlier theorem
  `E/ports` uses a writer chosen by its law. `E/ports-list`, `E/ports-slots` and `E/ports-matrix` retain
  the doubled logical capacities used by `E/frames`. `E/power` gives the
  virtual invoice; `E/timed` uses function-valued loader states.
- **Follow the actual execution.** `--uses Beam.Bench.numbered Channel.check`
  follows the typed compiler through `Beam.Bench.whole`, `Spool.startQueue`, `sourceWith`,
  `carrierJob`, `Runner.attemptJob` and `Runner.bankJob`. Each `Job` has
  a `Blueprint` retaining the request operands. `E/typed-wired` and
  `E/typed-roll` erase to the timer proofs. `E/typed-audit` identifies
  the joint projection with `Spool.journal` including timer writes. A selection
  compiles `Kit.carry`, measuring both slots through `Dial.pickupJob`.
  All scheduled light votes run before the first passing occurrence wins.
  A cutoff during later votes can therefore still abort that tick. Only
  abstention starts a grant, a fresh threshold row and a streaming contest. Each
  duel starts two `Runner.attemptJob` calls in order. `Runner.bankJob`
  consumes the private writes into `Verifier.Bank`. Each funded emission
  spends one unit of the existing scaled fee on the same original slot
  oracle (`E/beam-jack`). `Channel.stack` and `Channel.delete` filter
  that reply even if the accumulator has failed. Only a completed,
  validated slip can affect the decision. `E/job-credit` and `E/job-deposits`
  fund both entry units per fresh trial using the same X across all levels.
  Absent duels leave slack. `Job.fund` checks the measured exponent and
  the preparation receipt before spending the deposit (`E/job-carry`).
  `Job.tallyJob` counts individual shots, `Job.foldJob` streams repeated
  votes and key scans. `Job.ofSubsidy` belongs to the earlier existence
  proof. Follow `--uses Beam.Bench.numbered Job.fund` for the installed path.
- **Walk implementation.** `E/offset-pair` places coincident pins at
  offsets 0 and 1 while retaining all original edge slots. `E/beam-sweep`
  compares full amplitudes after signed preparation and the actual
  scripted turns. `E/beam-report` recovers the packet and masked reply.
  `E/beam-signal` combines them; `E/beam-issue` dispatches by operands.
  Each turn costs `4(l+1)` raw XORs and `8(l+1)+3` script permutations.
  Each walk reading, including a failed flag or a Boolean probe, adds one
  terminal batch. Each verifier lookup costs another batch. A batch costs
  `2(l+1)` XORs and `4(l+1)+1` permutations. `E/driver-sound` preserves
  these identities through continuations. `E/itemized-child` gives
  `u+(4u+18(l+1)+4+extra)v` between push and pop for the lesser of the
  grant and the inherited residual. Entry and stack operations are outside.
- **Numerical operands.** Each walk carries a `Permit`: clock index and
  precision ≤ `128N`, height exponent ≤ `5N`, at most `F N` deletions.
  `E/record-bound` gives at most `260N` stages on every recorded walk.
  `E/record-run` forgets the external trace. `E/record-device` bounds the
  arithmetic tape by `938*30N` bits and the device by
  `3960N+4F N+r(l+1)` bits, assuming label and port widths ≤ N and
  address count ≤ `2^(2N)`. The last term retains every reply in a list
  scan. Use `E/device-list`, `E/device-direct` and `E/device-matrix`.
- **Integer calibration and allowances.** `E/job-seek` uses fresh plus
  rows and the selected minus count in G. `E/clock-cut` and `E/clock-word`
  implement the inclusive cutoff by shifting the shot count in `200N`
  bits. `E/count-half` handles the zero-shot convention. `E/job-prepare`
  retains the exact preparation charge. `E/job-coupons` measures ten
  bounded indices on abstention. `E/grant-word` rounds `(numerator+3)/4`
  in `520N` bits; `E/grant-scaled` supplies the actual `830N`-bit
  allowance at the child push. `Race.Cursor.push` retains the measured
  settings and remaining occurrence count across both private calls.
- **Counted bracket.** Start at `Dial.testRead` and `E/job-switches`.
  `E/poll` decodes one `Board.Datum`: the height exponent, a resistance
  count and three coordinate counts. `none` is an identical-pin sentinel
  with signal one. A measured zero-shot row has signal zero. `E/loop-counts`
  transports the monitored law, including a rejected final retry. Each
  successful step replaces the data with a fresh survey; all decisions
  on one bracket share its data. `E/stop-cut` is strict. `E/optional-cut`,
  `E/steer-cut` and both ends of `E/band-cut` are inclusive. Left-band
  displacement is `z-a`, right-band displacement `a-z`. `FixedRead.jumpBy`
  compares the new triple directly and rejects identical selected vertices.
  `E/last-counts` short-circuits the deletion tests. `E/orient-counts`
  also handles the strict comparison between two signed coordinates;
  each side is at most `6(m+1)^6` at m shots.
- **Where the thresholds come from.** For any finite family of rational
  pairs `(b,a)` with `b ≥ 0`, `E/slope-cut` compares `c*b ≤ a` by storing
  the index of the smallest passing ratio `a/b` among positive slopes.
  An empty set has its own sentinel; zero slope tests the sign of a.
  This preserves ties for arbitrary real c. The index is chosen before
  observing the sample. `E/shelf-index` covers all bypass exponents using
  one graph-independent table. `E/balance-cut` and `E/reject-cut` use
  two count cutoffs. The reference construction uses real comparisons and
  finite minimization. `E/rational-public` chooses a positive dyadic
  density no greater than β, dyadic γ and base and the explicit start
  formula. `E/direct-keys` computes those rows without enumeration.
  `E/word-row` converts factors separately before multiplying and compares
  signed products in at most `fixedBits+2852N` bits each. `E/whole-law`
  transfers the whole record, including failed readings. The reduction of
  fractions feeding the products still needs workspace and cost bounds.
- **Two uses of the same sorter.** `E/order-book` gives slot equality,
  including the vacant tail. Insert live positions from right to left to
  preserve the original comparison order. `E/slide-insert` compares until
  the first success, then carries a displaced index without comparing.
  `E/slide-visits` counts the final vacancy. The potential is the remaining
  input length times `b+2`, plus the active sweep's remaining length plus
  one when present. `E/slide-tick` preserves the finish value;
  `E/slide-decrease` bounds the schedule by `b(b+2)` ticks. `E/slide-store`
  saves the countdown in base `b+1` since `b(b+2)+1=(b+1)²`. `E/sort-restart`
  works mid-shift. `E/slot-member` alone would retain every live position
  at a missing rank. `Board.panel` first uses `E/slot-select` and keeps none
  in that case. `E/job-panel` sends the new mask directly to the votes.
  Admission uses the opposite comparison and reads just the threshold
  (`E/order-rank`). The counters exclude membership scans and gate prices.
- **One global clock.** `--uses Spool.journal Timetable.drive` reaches the
  finite interpreter. `E/timer-bounded` identifies its full logged tree.
  `E/timer-projection` erases the two clock observations. `E/timer-trim`
  recovers the independent trims using `E/timer-window`. Entry costs one
  unit outside the child's local cap. A charge equal to the residual fits.
  A failed guard spends the residual without issuing the request. If the
  parent deadline is strictly earlier the parent fails too. On a tie the
  child owns the timeout and free parent work is still possible.
  `E/timer-events` gives at most four events per debited unit on a completed
  tick. Only final timeout needs an extra event (`E/absolute-bound`).
  `E/journal-replay` preserves sensor and timer observations. `E/journal-law`
  is a weaker comparison to the reference, projecting both away.
- **Timer registers and charges.** At `m=timer R g n K M`, the timer clips
  an incoming charge or grant to `m+1` before comparing. There are two
  active counters and at most one saved deadline and ownership bit per
  allowance. `E/shared-space` adds `2490N+1+F N(830N+3)` bits to
  `outerBits`, including a pointer and a clipped operand. `E/shared-price`
  replaces the invoice by scheduled powers, endpoint flips, verifier reads and
  u times the observed guards, pushes and pops. Reprice both thresholds
  as `u+(1+4u)T`.
- **Use the generated timer.** `Timer.Chip.compile d hw` produces spend,
  push and pop blocks. `--uses PathPrinting.Electrical.circuits Bits.rippleStep` follows
  the gate generator. `E/chip-scans` computes the residual, sum and
  unsigned fit bit; `E/chip-shift` updates the file. `E/chip-clipped`
  excludes modular wrap. `E/bit-cache` identifies the vector simulator
  with the sequential writes. At depth `d=F N`, width `w=830N+1`,
  put `L=(13+2(d+1))w`. Boot takes `L` writes. An event takes `(3w+19)L`
  including operand load, copies and padding. `E/serial-space` adds
  `1+2L` bits to `outerBits`. Boot accepts arbitrary bits; subsequently
  `Holds` requires a canonical live file with zero tail. The other bank
  is unrestricted. `E/chip-scroll` threads both sides across outer ticks.
  `E/chip-child` applies inside the scope after push, before pop. The
  child uses `v=min(grant,inherited residual)` logical time and at most
  `u+(1+4u)v` timer writes plus sensor counts. Replacing the guard by a
  literal elapsed-write clock would change the replies: one unit of
  logical time can admit a guard costing many writes. The model excludes
  program generation, dispatch, preclipping and simulator overhead.
- **Keep the winning port.** `E/port-reads` supplies `Reads` in every
  subgraph. `E/number-stack` and `E/number-delete` preserve the original
  numbering. `E/port-light` indexes retained occurrences and `E/port-choice`
  threads the winning slot through both dry checks. `E/carry` needs no
  accuracy or path assumption. `E/carrier-writer` is an induction on the
  smaller dry allowance. `E/transmits` compares entire paid laws, including
  errors, but not request traces. The `locate` list is for comparison only.
- **Use the matched model for terminal reads.** `E/linked-slots`,
  `E/linked-list`, `E/linked-matrix` use `p=clog₂(max 2 D)`, `C=2^p`,
  `K=n`, `M=Cn`, `W=C card(zone G s)` (matrix: `D=n`). `E/port-width`
  includes `D=1`. For distinct pins and height `2^q`, `E/port-filtered`
  supplies `Socket.Recorded` for the stack mask. `E/port-logged` keeps the
  `2(l+1)` XORs, `4(l+1)+1` permutations and packet on every basis outcome.
  The controller sees only the aligned tag, masked to null on a nonblank
  comparison. Here `l=0` for slots and matrices, `l=C` for a list. The
  fitted wiring depends on the subgraph; `Contact.align` uses `Search.net`.
  In `E/query` the jobs supply the deletion lists. `E/cut-wire-keeps`
  tests both endpoint orders reversibly and `E/cut-record-install`
  supplies the expansion at every recorded walk. A single predicate
  costs `(16u+12)d+2` for d edges and u-bit labels; `Cuts.rate` pays
  for it and its inverse. Decoding, address routing, controls and the
  middle XOR still include register-wide operations. `Search.net` also
  fixes the order for `trySides`: simply sorting endpoints can change
  the returned orientation when both pass. No heterogeneous capacity
  oracle or graph-independent queue generator follows.
- **Reuse the stack simulation.** `Spool.machine` uses `Kit.counted`
  and starts each dry writer with a strictly smaller allowance.
  `E/frame-machine` proves equality to the reference runner by induction;
  `E/frame-dry` preserves every optional slip and debit. Each ordinary
  frame stores an arrow, parent target and right-child bit. Keep the
  deletion through **both** children. `E/frame-tick` handles bad replies,
  silent requests and separate write ticks. `E/lift-limited` preserves
  partial output under a state map. `E/frame-compile` relates the exact
  recipe tick at every budget and the source law at every scaled cutoff.
- **Which storage is covered?** `Spool.play` operates on `Spool.Banks`
  using `E/frame-decode` and `E/frame-advance`. `E/frame-history`
  recovers the same recipe's ledger including both observed counters.
  The saved counters are fuel and residual deadline. With
  `F=2(ceil(1/margin)+1)`, `E/frame-depth` bounds the guard by `F N`.
  `E/depth-clog` replaces the real repetition formula by the integer
  inverse margin times `clog₂(n+1)`. `E/dimensions` and `E/timer-design`
  give the public dimensions and timer. `E/ticks` generates the exponential
  fuel separately. `E/limit-word` boots the timer with the exact rounded cap:
  square the multiplier before the integer root, then apply X.
  `E/frame-timer` bounds the scaled outer timer by 830N bits.
  `E/frame-banks` gives `(836+F)N + 6F N²` bits including the stack.
  Each complete `Kit.counted` selection still occupies one paid tick.
  `E/bank-dry` replaces the unbounded private accumulator for any writer
  and cap by `Verifier.Bank`. `E/bank-feed` includes absorbing failure,
  even on malformed arrows. With `n+1 ≤ 2^N`, `E/bank-bits` gives `2N+3`
  bits. `E/resumable` includes this bank, both fuels, the two timer
  buffers and all suspended parents in one strip (`E/strip-card`).
  `E/snapshot-read` recovers the graph, fetch and writer inputs even on
  faulty histories. `E/tables` counts both rankings and the voting
  panel together. `E/test-bits` covers the switch table, two cuts,
  success counter, survey and a band sample. `E/named-space` joins these
  bounds in `(boundaryFactor R+66322)N²` bits. `E/sort-space` adds
  `(14·R.batches+112)N²` bits for the sorter, including a second buffer.
  The remaining storage includes arithmetic scratch, decoded cursors
  and active continuations.
- **Pay for the selected clock once.** `E/pay-debit` covers every
  supported preparation, even a failed calibration. Its debit is at
  least one `Dial.stride` at the selected clock. `E/pay-absorb` uses
  the extra `N^20` copies of that debit to fund `E/pay-online` via
  `E/pay-units`. `E/pay-build` keeps X fixed across nested calls.
  `E/pay-consume` checks each request against the local cap and recovers
  the completed virtual debit by division. `E/pay-ledger` projects
  the exact stopped law. `Shot.observer` counts scheduled walk powers
  and endpoint flips, excluding unused reservations. The debit includes
  reservations. Neither counter measures raw oracle calls.
- **Reuse the recursive proof.** `--trace E/power E/credit-dry` follows
  `E/public-delivery`, `E/weighted-root`, `E/weighted-arrows`,
  `E/weighted` and `E/weighted-backup`. Induct on the active-frame
  allowance for the same `Scheme.build` in ordinary and dry calls.
  The proof-only mark means `η d ≤ d-R`. A
  required deletion preserves the witness and leaves reserve `≤ ζ d < η d`.
  `E/enough-dry` therefore permits the equal-length descent exactly once
  before `E/enough-child` requires a balanced contraction. `E/backed-of`
  uses the smaller-frame hypothesis and `E/finishes` for required writers.
  `E/funded-at` applies the actual rounded grant. `Script.fuel` bounds
  outer ticks even after bad replies; it does not price work within a tick.
- **Why a linear batch suffices.** `Scheme.credit` is the supremum of
  valid prefix invoices. It is proof data. By `E/invoice-single` it
  covers a positive call's charge. `E/credit-split` applies `Invoice.join`
  to arbitrary left and right bills and takes the two suprema successively.
  Thus one residual covers both children, for every chosen split. For a
  required dry child `E/credit-dry` applies `E/invoice-within` and the
  upper profile bound instead. `E/race-split` separates inspection and
  calibration from the two dry risks per occurrence. Multiply credit by
  `δ/(1+draw+run+fee)`. `E/charge-floor` and `E/risk-charge` pay for
  the local risks and all dry allowances. `E/weighted` composes with the
  ordinary children's residual. There is no union bound over a tree of
  hypothetical replies. `E/recursive`, `E/backed` and `E/tree-split`
  provide the earlier uniform-risk alternative only.
- **Find the cost argument.** `E/clock-profile` and `E/clock-upper`
  give the two sides of `Meter`. `E/gauge-meter` and `E/readings-gauge`
  allow a deterministic price before choosing which ambient optimum to
  use. The controller measures clocks, never infima. On each frontier,
  `E/cut-place` substitutes a completed shortest walk. `Placed.sum` and
  `E/cut-separate` transfer visit occurrences to disjoint intervals.
  `E/front-local` uses parent index 0 for ordinary work. For a required
  backup, `E/heavy-bill` uses `E/front-contract` and `E/budget-contract`
  for the factor `N^(-14)` on marked work. `E/invoice-within` sums both
  bills, charging full child deadlines, including for unsuccessful
  speculative runs. The unrestricted good run fits, so the stopped
  verifier sees the same output (`E/dry-required`). `E/print-global`
  instead uses the two global frontier bounds at the root.
- **Public choices.** `N = Ten.size n`, `θᵢ = (1/256)/N^(90-10i)`.
  The ordinary sensor uses index 1. `Ten.sensor` has clock index and
  bit count `128N`, `N^200` shots and reading risk `exp(-N^5)`.
  `E/eventually-public` fixes `u=ceil α` and
  `R.batches=ceil((u+820)/(2(q/16)²))+1` before n. `E/batch-count`
  gives `R.batches*N` occurrences, strictly below `2 R.batches clog₂(2n)`.
  `E/window-kit` uses `N^6` repetitions and `N^6+1` attempts per band.
  Set `δ=exp(-(u+810)N)` and `localTrial=δ/(24(K+2+2N^6))`.
  `E/local-log` and `E/linear-slack` give concentration; `E/target-local`
  imports the more conservative sensor tails. `E/public-limit` uses
  `4 depth count ≤ N^14`. The multiplier `N^324(1+draw+run+fee)` gives
  `E/public-funding`; `E/public-risk` cancels the tariff factor against
  the risk normalization and uses `E/linear-price` to reach `n^(-α)`.
  For nontrivial confidence choose `α > 0`.
- **Selection alone.** `E/contest-success` is conditional on `Kit.Funded`.
  `E/online-eq` equates its streaming implementation with the collected
  law, including invoices. `E/orient-choice` handles the two deletion
  branches, followed by `E/orient-row` and `E/orient-roster`. With an
  off-optimum contender, `E/compulsory` uses the difference of two
  optimum flows to cancel an edge current. Every safe contender is then
  on every optimum. `E/contest-winner` needs optimal output only for the
  off-optimum deletions. The other writers can fail or return a longer
  walk, but every accepted slip passes the same private verifier.
- **Earlier per-call interface.** Import `PathPrinting.AdmitSuccess`.
  Given `0 < β ≤ 1` take `μ = rootDensity β = β²/(32+33β)`.
  `E/light-root` supplies a first-stage result without a separate
  density assumption. `E/screen-success` fixes `R` before the relative
  cutoff `0 < ζ < 1` and positive failure target ε. The `Kit` follows
  public size and source-mass bounds and two tariffs, before the graph.
  For each ambient optimum choose one profile family. Apply `Kit.Screens`
  to a positive-length filtered witness of density μ mapped into that
  optimum. This gives a **per-call** joint bound; no union over calls
  or conditioning on observed abstention is implicit. The algorithm
  only uses the graph, filter, capacities, terminals, rules and kit.
- **Recover the setting.** `E/preliminary` seeks a crossing with a new
  calibration in G at each height. `E/prepare` calibrates again at
  `L=2^(10+k+g)` with `γ=2^(-g)` and measured `H=2^k`. `Kit.Live`
  contains `Installed` and `Configured`. `E/scales` covers even bad
  subheight replies, including the final fourfold scale. The accuracy
  claims use eligible pins in G (`E/read`, `E/draw`); the graph may be
  filtered further. `E/true-signal` and `E/true-resists` have different
  roles: one bounds the original resistance, the other applies after
  replacing the witness by any shortest path in the filter.
- **Measured first stage.** `E/assess` retains the exponent and clock.
  `E/selection` combines simultaneous scarcity (`E/sample-pool`) and
  actual bypass probes (`E/scores`) before `E/scan`. `E/exceptions`
  uses residue classes modulo `floor(2DB)+1`, with disjoint certificate
  subwalks in each class. It gives `ξ card ≤ (2D+1)S`. Take
  `lightRate = min(q/16, qξ/(16(2D+1)))`. A protected candidate must
  occur for `S ≤ lightRate length`. `E/run-rejects` and `E/run-accepts`
  concern the same measured test. It reuses the latest survey to
  decide, steer and jump; `E/monitored` pays for one initial survey
  and a fresh survey after each successful step. `E/local-price` pays
  the extra reciprocal charge only for spans at least DB.
  Rejection rates ≥ `R.rate` and ≤ `R.rate/4` separate at success
  frequency `1-R.rate/2`. `E/amplify` charges a supplied per-run tariff.
  `E/light-stage` handles nulls, both orientations and the first pass.
- **Fresh admission.** `E/screen-call` runs `E/admission` only after
  abstention. On the good event the deficit is strictly larger than
  `lightRate length`. The first row keeps just the k-th smallest live
  score; missing rank gives an empty result. `E/probe-row` probes x,y
  in D-e for **all** live trials, even off the witness. The fixed tail
  in `E/rank-mass` uses the unconditional mass of inclusive score sets
  before calibration. `E/rank-cut` therefore supplies a true lower set
  of mass at least q/2 within one error of the measured cutoff. In the
  fresh row retain scores within two errors above that cutoff, including
  ties. `E/central-hit` uses `E/low-on-path` strictly below the length
  threshold and `E/mark-score` otherwise. `E/near` needs the strict
  error gap, realized by `E/admission-plan`.
- **Use the integer decision laws.** `E/sort-public` in `PathPrinting.SortPublic`
  implements both ranks and the fresh comparison for `Kit.online`.
  `Board.indices` enumerates live occurrences. `E/sort-key` tests
  `5m < 12 hits` with fallback K, where m is the shot count. `retain`
  sorts descending and fixes the tie choice; `Pool.selected` works for
  every valid tie choice. `E/sort-rank` sorts ascending and recovers
  the unique abstract `rankAt` value. Rank zero and insufficient live
  trials yield no threshold. With `L = 256 N^80`, `E/sort-inclusive`
  admits a fresh count a exactly when `a L ≤ w L + 10m`. `E/sort-row`
  and `E/sort-cut` preserve the joint decision and measurement bill.
  Each insertion sort uses at most `b(b-1)/2` index comparisons for b
  trials. The bypass grid still measures all exponents through K.
- **Earlier electrical batch interface.** Import `PathPrinting.BatchRun`,
  `BatchScale` and `BatchBalance`. `E/sample-choice` counts trial
  occurrences with multiplicity, excluding nulls. Use `Tested` through
  the first comparison hit on witness edges only. For every top-k tie
  choice the attained minimum gives `B ≥ max(1,S)` and capped bypass
  at least `B/8` on retained witness edges, including bridges.
  `E/true-resists` transfers the original rate from `β` by substituting
  a shortest filtered replacement into an ambient optimum. Do not
  impose `γ ≤ μ/(32+33μ)` on filtered mark density `μ`. `E/balance`
  assumes a forward edge on a shortest path.
- **For a wrong proposal**, import `PathPrinting.EndLoop`. Follow
  `--trace E/loop-rejection E/passage` to recover the nonmonotone crossing
  argument. `E/contamination` uses unconditional mass: bad stops cost the
  off-path allowance plus coordinate error, divided by a lower bound
  on good stops. Exhaustion is a separate geometric term. Hit estimates
  need accuracy only on the witness. The retry state may change after
  misses. The right band starts from the selected left vertex; the
  accepted reading and retry history are discarded. Equal endpoints
  reject. `E/final-jump` uses the first attempt in each band and works
  for arbitrarily large deficit.
- **Check the guard before using the price.** `E/loop-run` uses fixed
  functions of a vertex pair. `Round.fraction` uses a lower bound on
  width divided by true resistance. For the paper's width κ times the
  estimate, use κ/2 here if the estimate can undershoot by a factor
  of two. Establish the active span cutoff separately, including on
  steering rejection. In `E/loop-rejection`, `d` is the lower width
  fraction `b₁γ/(2D₀)`. A positive rejection bound requires `d > 0`.
  The result allows reject-all laws and cannot prove good-edge survival.
- **For a correct proposal**, `E/initial` and `E/renew` give steering.
  `E/narrow-segment` retains the directed step and both tail margins.
  `E/end-bypass` accepts a forward subwalk under either of the two
  inequalities at `strict.tex:374-383`. Use the product inequality at
  zero deficit. `E/end-forward` uses the resistance triangle inequality
  in the deletion network. Only a reached second test with distinct
  pins and a witness edge needs accuracy.
- **Start here for the gate sequence.** Import `PathPrinting.WireModel`.
  `F/wired-slots` gives `WiredSlots`, with `RunPrice` at `R = wireRate u`,
  `u = clog₂ n`. The joint sample is `(((output, steps), extra), bill)`.
  `bill` is the original padded power debit. On each read it pays exactly
  for `2^k-1` doubly controlled walk calls. Nonreads may have positive
  debit. `extra` sums `Driver.cost` classical writes, `2bk` controlled
  Hadamards and `k(6b+5)` XOR gates per read. An XOR may use a Boolean
  predicate on at most three controls. These add at most
  `10^10 u^5 + 8500 u^2` per read. `F/wire-bounds` covers *every*
  address. All these counts exclude the cost of providing the loaded
  pin state, the walk, classical table evaluation and readout.
- **Changing a primitive.** Prove the returned scratch, billed counts
  and decoded PMF in one equation like `F/wire-read`. `F/wire-issue`
  transports the original read witness along the PMF equality, by proof
  irrelevance. `W/thread-law` and `W/thread-safe` transfer all finite
  executions and supported-prefix safety for every initial tape. They
  allow the returned tape to depend on the input state and old tape.
  `F/meter-price` then needs only a pointwise surcharge bound. Avoid
  another success-probability calculation. For costs at zero-debit
  entries use the flat instruction bound as well.
- **No postselection.** `Bits.Chain.wired` evaluates a classical slice
  before using its numerator. `W/borrow-tap` locates each control on
  the written tape. `W/ripple-run` computes the low-to-high recurrence,
  toggles a target and reverses the scan. Use `W/compare-wave` and
  `W/nonzero-wave` on amplitude arrays. `W/wire-digit` fixes numeric
  ordering for the Hadamards. `W/select` includes the second comparator,
  and `W/wire-stage` includes the flag XOR, even with arbitrary flags.
  `W/enable` and `W/disable` pass a single enable to the tail using the
  **output** flag, then reset it. `W/wired-driver` proves this simultaneously
  on both enable sectors. `W/fire` gives all final amplitudes, including
  zero on dirty work wires. `F/wire-born` includes every failed outcome.
- **Space.** `W/gate-address` counts `2k+2b+3` bits besides the logical
  slots: input enable, `k` continuation bits, `k` flags, `b` comparison
  bits, `b+1` carries and the walk control. This yields `158u` qubits
  including the slots. `F/work-card` adds `938u` classical arithmetic
  bits to the original store. No access cost follows from cardinality.
- **Precision and arithmetic.** `W/wired-block` in `PathPrinting.WireBlock`
  chooses accuracy exponent `r*u` at clock `2 ≤ J ≤ 2^(Cu)` and slot
  cardinality at most `2^(Su)`. It gives error at most `n^(-r)` against
  the normalized complex inverse (`W/complex-inverse`). With fixed C, S
  and r the whole address uses logarithmic space. `W/flash` projects
  without renormalizing. For the forest's actual precision use
  `F/reading-block` instead. For either choice, put `B=2^b`, start at
  `floor((J-1)B/J)`, iterate `floor(x²/B)`, then take `floor(xB/(B+x))`.
  Do not reverse a rounded squaring. `W/serial-stage` recomputes from
  the retained clock using two buffers of seven `2b+2`-bit words.
  `W/serial-log` includes loading and copies; code is an unrolled list
  of fixed-tap Boolean writes. `W/wide-run` reuses one tape at varying
  precisions. `F/executed-slots` uses the arithmetic with the symbolic
  unitary alone; `F/arithmetic-slots` is the intermediate metered PMF.
- **Start here for the quantum register.** Import `PathPrinting.GuardedBasis`.
  `F/quantum-slots` adds one encoding family `E` to the guarded machine.
  For every classical word `b`, `ClockCommand.Implements` uses `E b`
  at a read. `Measures` states normalization of the initial ket and
  the exact point probabilities from the final complex amplitudes.
  A seed draw is a separate instruction. The choice of basis encoding
  may depend on the command. Only the register width is shared.
- **Recover the experiment from the address.** `ClockReading.readout`
  supplies graph, capacities, height, pins, signs, target set, precision
  and readout. `F/readout` proves the requested law for these parameters.
  `W/full-zero` identifies its successful vector with the `finiteState`
  already used by the probability proofs. `W/born-edge` includes both
  sources of null: a failed ancilla or a non-edge slot on success.
  Neither validity of the layout nor an accurate reply is needed here.
  The forest calls use precision exponents 10, 11 and 17. These fixed
  choices suffice for their existing error estimates; they do not
  by themselves give inverse-polynomial operator error as n grows.
- **All-input evolution.** `Comparison.run` only describes blank input
  flags. To reason about arbitrary inputs use `Comparison.circuit`.
  For each tail of flags it applies `layer` to both values of the
  current flag, XORs that flag with `j ≠ 0` and recurses on the **false
  output** slice. `W/circuit-energy` uses the sum of squares, not the
  function-space supremum norm. `W/circuit-fresh` returns to the
  original `run`. `W/evolve-initial` flattens the amplitudes. `W/pad-map`
  and `W/complex-lift` extend the real evolution to a complex unitary,
  fixing unused coordinates (`W/unitary-off`).
- **Dimension accounting.** Put `u = clog₂ n`. The width clamp yields
  `J ≤ 2^(31u)` without assuming positive total capacity. Even malformed
  layouts have at most `(1+h) sum c` spares. For `sum c ≤ 2n²`, the slot
  basis uses at most `27u` bits, the flags `32u`, and a single comparison
  register `33u`. `F/qubits` uses their sum `92u`, including failures.
  These dimensions cover the walk experiment, not the work needed
  to look up a transition or implement a reflection.
- **Start here for the addressed bit machine.** Import `PathPrinting.GuardedSlots`.
  `F/guarded-slots` supplies `P : ClockProgram ...` at `M=2Dn`, with
  `P.code b` for every register `b`. `ClockCommand.erase` retains the
  exact next operation, including the continuation at every answer.
  `P.machine` uses that erased table. `F/clock-machine` also applies to
  nonconstant capacities. Its clock limit needs `0 < sum c ≤ M`.
  `F/slot-compiled` transfers the price proof to any `ScaleCompiled`
  implementation; use it rather than repeating the success estimates.
- **Why the clock survives compilation.** `Pulse` is a proposition.
  Two addresses can yield identical laws and prices. `Fast` alone says
  nothing about unused table entries. Give the whole product menu at
  `D.site i ...` a restricted pricing before compilation (`F/clock-calls`).
  `Recipe.Permits` covers every reply. `F/reprice-pool` filters its pool
  without adding states. `F/clock-restricted` compiles against the narrower
  family first. `Plan.relax` then changes only proof fields. Finally
  `F/clock-program` chooses a concrete address for every reading, once
  for the whole table. It need not be the unique original address.
- **Constants.** Set `U = sum c`, `b = clog₂ H_i` at the clamped level
  and `q = ceil((b + clog₂ U)/2)`. For `U ≤ 2n²`, `componentIndex` is
  `4+q`. The last squared calibration tick lies between `1024·2^b·U`
  and `4096·2^b·U` for positive `U`. The lower bound gives validity
  (`F/anchor-cap`). `F/clock-long` bounds even the `1024`-fold follow-up
  by `131072 sqrt(H_i M)`. `F/clock-reading` applies this to the actual
  address at the saved scale, including ancestor levels and bad replies.
  Terminal probes use `128 sqrt(n·2n²)` instead. Arbitrary filter graphs,
  pins and predicates occur in the address type; the clock argument
  does not certify their physical implementation.
- **For the deadline and scale checks alone** import `PathPrinting.StopModels`.
  `F/scale-guard-power` chooses `r` and `e` once, then runs `r.withScale e`
  on `K` and the global deadline. `F/scale-guard-law` gives safety and
  the exact timed law of the page and bill when dropping the observed
  count. For the input with only a deadline use `F/flat-power` instead.
  The two laws can differ on errors. `ScaleCompiled` and `Compiled`
  quantify over every budget up to `fullBudget n`, including zero.
  Their hypotheses do not assume a correct measurement.
- **Scale check.** `Dispatch.stopAt` vetoes the start instruction at
  a desk boundary. `F/scale-reject` proves the encoded next instruction
  is a zero-price false halt if `T > 8K`; `F/scale-allow` covers equality.
  The scale scan at `none` is still the full `n,2n²` scan. Its cost
  survives rejection and timeout during the scan precedes the veto.
  The earlier pending-vertex field can hold `K` because writes occur
  directly at commits (`F/scale-key`). The cutoff alone cannot recover
  `K`: for example `(1,8)` and `(2,4)` have equal products. Use
  `F/stop-writer` and `F/stopped-power` to reuse `after_scale` on the
  same good event `T ≤ 8d ≤ 8K`. Projecting `false` to `[]` for this
  proof is sound since a walk's support is nonempty (`F/completed-output`).
- **Instruction semantics.** `Flat.Safe` excludes even a supported
  prefix that runs out of simulation fuel. `Flat.Path` records actual
  supported operations and `Flat.observe` records their count in the
  PMF, never in the table key. `F/flat-joint` adds `steps ≤ 5t+startup`
  to the event `bill ≤ t` without changing the failure probability.
  Here `startup n a = 8*attempts n (a+2)+5`. There is one start per
  tick, optionally drawing the current pair, one step per local table
  operation, and at most one final boundary halt. A continuing table
  halt commits at most one write. `Scribe.limited` retains that prefix.
- **Proof of termination and equality.** The decreasing rank is
  `5*bank+credit`. At boundaries credit is `2*φ+3`, where `φ` is the
  tick potential. Inside a tick use `2*φ+2+4*(entry-balance)`, where
  `entry-balance` denotes the amount spent. `Plan.Residual` lifts each
  completion back to a supported trip at the entry budget, allowing
  `F/flat-commit` to apply the stream potential. For a different boundary
  test reuse `F/stop-checked`, `F/stop-value` and `F/flat-index`.
  `Dispatch.future` permits a different continuation after commit;
  use `F/suffix-stable` and `F/settle-ticket` inside the table.
- **Whole stream of tables.** Import `PathPrinting.DispatchModels`.
  `F/dispatch-power` fixes one `Dispatch` before `K,M`. Each table takes
  the stream state, the **incoming** tick budget and a token. The token
  is a fresh uniform pair precisely in a waiting office with retries
  left, and `Unit` everywhere else (`F/retry-width`, `streamDraw`).
  `Dispatch.Realizes` fixes the conditional law even before the budget.
  `F/dispatch-issue` rules out simulation exhaustion. `F/dispatch-prefix`
  identifies the law after any number of ticks, including earlier
  writes on abort. `F/dispatch-list`, `F/dispatch-matrix` and
  `F/dispatch-default` give the price specializations.
- **Instruction counts.** `F/journeys` and `F/dispatch-trace` characterize
  support in both directions. Use `F/dispatch-counts` for the bound
  `5 bill + 8 attempts(n,a+2) + 4` on all supported table instructions
  and pair draws from `none`. It includes halts. Unlike `F/nodes` it
  uses table trips with supported intermediate replies. `F/dispatch-bits`
  counts the `Live` state type. A running tick must retain both its
  entry budget, which identifies the table, and its local remaining
  balance. Neither the output stream nor the proof trace is a field.
- **Scope of the guards.** The proof of the cap and accounting only
  needs the numerical upper bounds on `K,M`. Joint success also needs
  `d ≤ K` and `W ≤ M`. For general `W ≤ M < sum c`, the controlled-power
  deadline theorem still applies. `F/clock-reading` does not give the
  smaller clock ceiling in that case. Use `F/slot-total` for the paper's
  list and matrix specializations. Distinguish `Search.K` (a calibration
  index) from the supplied distance cap `K`.
- **Traversal machine.** Import `PathPrinting.GuardMachines`. Start with
  `F/tick-machine` for one fixed serialized cell and budget. Use
  `F/tick-width` before choosing a budget. A machine has one table and a
  Boolean register for the current instruction. `Fast` protects every
  supported continuation, and equates the full result and price law to
  the target law wrapped in `some`. The outer `none` is simulation fuel
  exhaustion; `some none` is an actual deadline abort. `F/trips` counts
  a halt as one instruction, even at budget zero. No claim is made about
  the scratch to implement a table entry or the time to look it up.
- **Terminal scans.** `F/through` uses `Tree.scan_eq` to identify the
  bill of any ordered prefix of threshold tests. `F/through-once` needs
  disjoint test addresses; `F/through-size` shares the unsuccessful tail.
  Calibration failure on the last clock pays for the unused follow-up
  (`F/probe-slack`). A missing outer crossing selects the last scale.
  `F/scale-dialogue` and `F/root-dialogue` identify both outputs and
  fees pointwise. `F/probe-fresh` then gives `F/scale-fixed` and the
  singleton `Fin 1` result `F/root-fixed`. `F/stream-width` includes
  the desk exponent shift by two. Compile with `Narrow.machine`.
- **Sharing bounded state.** `Shared` supplies one pool across all
  deadlines below `B`. `F/shared-seq` takes its continuation pools from
  the first pool's successful leaves, so it handles unbounded reply types
  such as natural estimates. Use it for a constant number of calls. For
  repeated calls use `F/splice-pool` directly. `F/count-pool` shares the
  same suffix across endpoints, adding a layer per remaining scan.
  `F/disable-pool` drops the auxiliary call count but keeps the bill and
  two choices per position. The resulting `2^L` costs only `L` bits by
  `F/list-linear` for fixed `a`. The quadratic window alone is too weak.
  `F/prep-pool` then makes the combined scan on that disabled set.
- **From rows to measurements.** `F/pool-bits` embeds the distinct
  supported residuals. `F/finite-plan` compiles a table, using
  `F/erase-state` to bound the number of different states on a path.
  `F/pulse-space` expands one active packet at a time and removes free
  reservations. `F/pulse-plan` now bounds the needed simulation fuel by
  the budget plus one. The local searches use `910u` row bits and at
  most `1712u` pulse bits, where `u = clog₂ n`. The larger bound for
  `F/tick-machine` includes the shared higher-level continuations.
- **Structural request model.** Import `PathPrinting.RequestTicks`. `F/request-power`
  chooses a single `RequestProgram` for the fixed input before the two
  bounds `K,M`. `F/request-law` is equality of the complete joint laws of
  status, partial writes and invoice at every starting state, budget and
  fuel. `F/request-list` and `F/request-matrix` use `RequestPrice` for
  the two specializations; `F/request-default` takes `K=n-1`. The list
  and matrix prices concern controlled powers. A deterministic continuation
  can still depend on the fixed graph and the history of earlier replies.
- **Before a draw.** `F/trim-budget` checks the next price before issuing
  a request, including after impossible replies. `F/trim-law` identifies
  the resulting PMF with the old retrospective timeout. A row is admitted
  as a whole; if it would overrun, reserve the remainder and abort before
  its first bit. `F/head` permits one optional uniform pair before the
  measurement block. `F/tally` replaces a row by individual Bernoulli
  measurements. Only the ratio of hits to row length reaches the
  continuation. `F/tally-room` controls both counters and `F/request-fields`
  covers the numerical fields of a row, not its continuation.
- **What is counted.** `F/traced` characterizes support by `Traced`
  ledgers. A row records request prices for one tick, including a final
  halt or abort. Its reply and invoice must be supported; the individual
  within-tick branch need only be structural. A zero price means a pair
  draw. A positive price means one measurement. Reservations enter the
  invoice but do not count as draws. `F/request-ticks` bounds ticks by
  `2 bill + 4 attempts(n,a+2) + 2` from the initial state, even on failure.
  The sum of request prices and the measurement count are each at most
  the bill. `F/events` combines prices, ticks, writes and pair draws.
  `F/compact-run` deletes zero reservations without changing the joint
  law. `F/counted` and `F/nodes` bound executed nodes of that interpreter
  by `5 bill + 8 attempts(n,a+2) + 4`. Work inside a node is separate.
- **Why free steps stop.** A leaf or pop spends one unit of frame depth
  plus enter bit. A push or sibling transition adds one but must pay:
  the scheme has at least ten positions and the first search has a positive
  price (`F/prep-positive`, `F/first-positive`). Failed storage resets
  the potential. Add two units during rehearsal, four per remaining draw,
  one for scale selection and one final tick. See `F/stream-credit`.
- **Sampling only what is used.** `F/query-product` factors a proof-side
  table. `F/resample` replaces one raw cell while preserving the joint
  law. `F/reveal` only substitutes a representative after proving that
  the continuation observes just the reply. Rows `01` and `10` have
  the same mean but cannot be identified as raw outcomes. `F/demand`
  specializes earlier addresses within one invocation. Different calls
  with equal parameters still have independent cells. In a split attempt
  the two orientation tests coincide when `y = tail e`; a side-length
  request can also equal the baseline on erroneous replies. Use
  `F/orient-once` and `F/sides-once` to reuse those observations.
  `F/once-first`, `F/once-code` and `F/once-lookup` exclude repeated
  full menu addresses even on impossible replies. `F/once-law` and
  `F/fee-law` then use fresh draws without a transcript cache.
- **What the bill means.** The concrete laws use `F/answer-price`,
  `F/read-price` and `F/code-price`. A successful first calibration
  pays a whole follow-up allowance. Even at equal endpoints, settling
  the unused portion at a leaf can exceed the remaining budget.
  A negative rank sentinel reserves the omitted binary descent
  (`F/rank-fee`). Code search charges only visited label tasks. These
  laws include reservations, so bill and measurement count can differ.
  `F/direct-first`, `F/direct-read` and `F/direct-code` are joint PMF
  equalities with these explicit bills. Generic `labelCall` still uses
  an existentially chosen invoice. For positive row lengths use
  `F/length-compare`, `F/length-products` and `F/threshold-8`,
  `F/threshold-128`, `F/threshold-2` for integer arithmetic.
- **Underlying stream law.** Import `PathPrinting.StreamModels`. `F/stream-power`
  uses the actual stream, including partial output on timeout. It gives the
  same joint power guarantee as `F/online-power` below, with the extra
  guards `K ≤ n` and `M ≤ 2n²` for the register count. Look up `Printed`
  and `StreamBounds`. `F/stream-list` and `F/stream-matrix` use uniform
  padded capacities. `F/stream-default` takes `K=n-1`. The complete
  theorem in the paper still requires a sequential implementation.
- **What is live?** `StreamState` is the initial phase or one scale and
  its `Desk`. The desk has an attempts counter and optionally a current
  tape pair, mode, pass fuel and optional serialized `Cell`. The cell
  contains a phase, pin, frame count, bounded bit string and entry counter.
  `F/registers` adds outer tick fuel, residual power deadline and one
  pending vertex. Its injection covers the entire type, even unreachable
  states. The scale bound `F/scale-range` holds on *all* outcomes of the
  initial probe. `F/tape-bits` needs no scale bound. The loose `streamFuel`
  sizes a countdown; it does not prove a running time. No proof prices
  array manipulation or transient registers inside a tick yet.
- **Writes and faults.** `Scribe.limited` keeps earlier writes and gives
  each tick the remaining power deadline. The list records the output:
  no transition takes it as input. On overrun the current tick writes
  nothing. `F/stream-prefix` gives a supported untruncated completion,
  which may itself be wrong. `F/stream-eq` forgets the prefix only when
  comparing to `onlineProgram`. A retry rejection releases the pair.
  On acceptance the controller writes the source *before* starting the
  printing pass. Internal print status is discarded just as in `emit`;
  an in-budget failed pass keeps its writes. Exhausted retries return the
  empty list. `F/cell-play` stores an invalid next state as `none`, without
  erasing the preceding head. `F/writer-independent` removes the witness
  walk from each transition kernel, even at malformed cells.
- **Underlying power law.** Import `PathPrinting.LivePower`. `F/online-power`
  uses `onlineProgram` with distinct connected terminals, `a+22 ≤ clog₂ n`,
  positive capacities covering the incident ports and totaling at most
  `2n²`, and bounds `d ≤ K`, `W ≤ M`. The output is `some p.support` for a
  shortest simple path and the bill is at most `powerRate n sqrt(dW)` on
  **one** event with failure at most `1/n^a`. For useful probability take
  natural `a ≥ 1`. Every supported outcome has bill at most `powerCutoff`.
  `F/power-rate` and `F/power-cutoff` give the explicit polynomial; for
  padded uniform capacity use `PathPrinting.ModelRates`. The unit is a
  controlled walk power. The law uses mathematical choices for encodings.
  No cost for realizing those choices follows from the law.
- **Which retry law?** Use `F/online` for one current pair. `F/delay`
  moves independent draws past earlier measured tests, including their
  charges. It equates the online law with the same per-pair procedure on
  a proof-side word; it does not equate that bill with `F/word-law`, which
  pays for all roots up front. A failed trial in `freshTrials` passes no
  seed into the recursive call. In `onlineLaw`, put `b=a+2`. The exact
  tape exponent is `b+3`, the root error is `n^(-b-2)` per attempted pair
  and the component error is `n^(-b-128)` per call. `F/fresh-retry` stops
  the analysis at the first incorrect reply. Scale, unreliable seeds,
  root errors and traversal errors each cost at most `1/n^b`.
  `F/live-independent` removes the walk witness, even on faulty runs.
- **Meter and deadline.** `Paid.Meets` bounds failure of the joint event
  on the reply and the observed natural-number bill. `Paid.Bound` is
  pointwise on support. Use `F/paid-seq` only on good histories and
  `F/paid-cap` on all branches. `F/timeout-seq` passes the residual
  budget forward and `F/interrupt` constructs a capped decision tree
  given a tree that returns its invoice. On abort `Paid.timeout` records
  `none`; see `F/limited-eq` for the projection. The `Tree` price bounds paid requests;
  it does not bound intermediate computations, caching of reused slots,
  storage of replies, or the circuitry for a sample.
- **Deletion thresholds.** `ResistanceGE` is a unit voltage with
  `L * energy ≤ 1`. A zero-energy separator works after disconnection.
  `E/set-delete` translates this into a universal bound on avoiding flows;
  `E/resistance` identifies the sharp threshold on a connected pair.
- **Counting.** `E/count` derives both inequalities on every nonempty
  subwalk. `E/ratio` inducts on length. `E/mark-voltage` supplies separators,
  `E/gap-chain` assembles shorter intervals and `E/extension` extends their
  boundary voltage. `E/gap-energy` and `E/close` finish with
  `lengthFactor β = 1 + 32*(1+β)/β`. No Schur-complement theorem is required.
- **Changing the split.** `Witness` uses a fraction of length, not resistance.
  E/wire-cut isolates each new path vertex by a voltage flat outside its
  two neighboring edges. Summing those cuts gives E/arm after a deletion;
  E/series then preserves all marks while extending a witness. For
  `eq:all-optima`, E/concavity compares two feasible neighbor flows and
  E/propagate applies a maximum principle in each path index. This handles
  two points on the same detour without separately reducing parallel wires.
- **Walk readings.** The proof uses real orthogonal projectors and
  minimization directly. The inverse block in `eq:terminal-block` is not
  needed for W/signal or W/sample. W/sample includes events containing null.
  W/precision chooses `k = clog₂(J(a+2))`, `b = k+a+3` and bounds vector
  error by `2^(-a)`. This comparison circuit still uses exact walk powers.
- **Stopping and confidence.** `Schedule.Index K` is a proof-side table of
  independent streams for clocks 0 through K and their follow-ups.
  `W/first` proves that selecting a clock uses only its calibration prefix.
  `F/test` proves the local component-volume and presence decision with
  failure at most `2(K+1)η` for the stated cap and sample count. W/calibrate
  gives connected and disconnected signal bounds plus a fresh edge-law bound.
  The table is not charged as a stored data structure.
- **Locality.** Use `W/profiles` with `Resists` or `E/profiles` for a shortest
  path under the original deletion promise. Choose the family once before
  varying capacities or edge-disjoint spans. `W/barrier` builds dyadic shells,
  `W/maximum` pushes overlap from a boundary meeting every component, and
  `W/profile-scale` gives the constant 2602. Outside components are pinned
  to zero. `W/local-probe` and `W/level` charge controlled walk powers.
- **Forest searches.** `F/member-prefix` restricts the label decision to
  the calibration prefix and at most r+1 threshold queries at one clock.
  Start first-cut queries at `F/first-edge`, not the conditional `F/bisect`.
  Inspect `Search.Valid`, `Search.OnTime`, `Search.Wins`, `Search.Strategy`
  and `Search.localBudget` with `--find`. `F/fresh` allocates distinct
  product slots for each round and retry. A single predicate works for all
  ordered pairs in the component on the same good event. `F/strategy` pays
  only for a decision tree of measurements. `F/first-table` and
  `F/answer-local` concern a separate coupling that reuses the same table.
  Both compare the answer to `scan`, which reads the path only in the spec.
- **Forest constants.** `F/row` includes null mass and uses `F/fixed-plus`
  at clock 1024J and exponent 17. `F/consider` accepts all middle draws,
  and every accepted draw gives an oriented 9/10 split. `F/drive` uses at
  most `7*(1+floor(log₂ n))` rounds. Look up `fit_budget` for explicit
  repetition counts and `F/deadline` for a sufficient global clock cap.
- **Unknown distance.** `F/scale-call` is the paid first stage and
  `F/measured-start` is the earlier outer experiment assuming correct
  traversal replies. `Terminal.first_scale` uses the dyadic
  table, stopping at a reading of at least 1/2. `F/root-test` compares the
  fresh signal to 1/4, using the original component indicator even after
  deletions. `outerRisk` first charges a bad scale, then averages over the
  first crossing, a uniform word of tape pairs and *new* streams for the
  resulting root graphs. Reusing the scale streams for these graphs would
  invalidate the conditioning. `F/outer-law` allows any fixed padding
  bijections, d ≤ K and W ≤ M; the total-capacity guard is separate.
  `F/measured-start` takes K=n, M=2n² and increases a by two, hence its
  guard a+22 ≤ clog₂ n. Use a ≥ 1 for a nontrivial probability.
  `F/terminal-good` and `F/terminal-cap` charge even the unused root probes.
- **Cut hierarchy.** Start at `F/hierarchy` and inspect `scheme`,
  `CutPlan.Piece`, `CutPlan.Safe` and `CutPlan.breach`. With a supplied
  `d ≤ T ≤ 8d` and `a+17 ≤ clog₂ n`, exact root survival has probability
  at least 15/16 and conditional failure is at most `1/n^a`. `F/diameter`
  allows other parameters and any padding bijection. The induction in
  `F/descent` keeps a certificate at every surviving vertex. `F/inside`
  converts the result to `Search.Valid` in the cumulatively filtered graph.
  `F/children` counts cut labels, not calls to find them.
- **Seed amplification.** `F/seed-hits` and `F/hash-majority` already
  include the uniform random tape and the specific translation/shear walk.
  The last stride block is unused. `F/gap` proves contraction by
  `1-1/200000` for every side length `2^u`. Reuse it directly. The proof
  uses Parseval and the disjoint third and sixth shear images of a small
  frequency cone (`F/transport`), then the variance identity (`F/loss`).
  There is no assumption of a spectral gap from the cited paper.
- **Two independent tapes.** `F/two-for` gives `Safe` and `Tagged` for
  any supplied padding bijections (`F/two-tapes` gives existence), with
  joint conditional failure at most `2/n^a` after exact root survival. Use
  `vertexLabels` for the label embedding. `F/contexts` covers every
  `(level,anchor,near,far)` on a fixed cut tape, including a diagonal for
  no exit. There is no need to guess checkpoint choices before sampling.
  The root event concerns graph connectivity; a noisy test is separate.
- **Actual components.** Use `CutPlan.graph σ x i` and `zone` at level i.
  An arbitrary `Piece` may be a proper subinterval. `F/realized` gives
  the maximal one, `F/state` removes dependence on the choice of anchor,
  and `F/anchor-valid` uses total capacity at most `2n²`. This covers
  padded stars missed by the older per-vertex guard. For `F/prepare`
  supply `Scans` via `F/subscans` for active positions and the one
  combined predicate. `F/child-count` identifies its returned count.
  `F/siblings` keeps the updated stamp array across a sibling crossing.
  `F/restore` rebuilds every earlier filter without storing a route.
- **Direction measurements.** `F/integer-volume` rounds the stopping-clock
  estimate down without losing the mass bracket. `F/measured-encode` uses
  the minimum occupied forward bucket, then tests uniqueness by excluding
  the returned *vertex rank*. `F/lucky` justifies this variant. `Reads`
  describes the adaptive threshold decision tree. Its `most` is a cost
  bound over possible replies, not a scan of all the coupled measurements.
  It need not be observable from a single query. For an actual clock use
  `readPrice` or the query's selected clock; `Reads.weaken` alone need not
  give a measurable or observable charge. `F/label-invoice` and
  `F/scan-invoice` construct observable charges no larger than the
  original upper bounds. The concrete `F/code-price` instead sums
  `readPrice` over the guarded position scan. `F/code-step` uses both measured estimates,
  `F/boundary-call` performs the resumed lookup and first-edge scan.
  Only the `some` branch gives `Certified`; the `none` branch gives
  strict skip. `F/codec` round-trips the actual Boolean list and tail.
  On a true exit, `F/measured-replay` gives fresh lookup plus first-edge
  failure at most `2δ` for one deeper filter, even if the terminal is
  outside the checkpoint. The ambient route is only in the specification.
- **Charging omissions.** `F/level-skips` applies to one representative
  per distinct deeper component in a common checkpoint. `Missed` records
  a failed search with admissible estimates and correct graph replies;
  `ExitPair` includes the final piece. `F/forward` derives forward
  containment even when the later exit lies outside the checkpoint.
- **Entered families.** Prefer `F/account-total` or `F/account-rehearsal`
  over the more abstract `F/prefix`. `Entries` needs just level, pin, route
  membership and uniqueness in the filtered component. `Archive.account`
  uses the actual parent and tag decisions to supply `Account`. A node
  without a strict predecessor must be at level zero in an `Archive`.
  `F/bypass-tag` handles a missing or unretained exit without searching;
  `F/tag-record` converts a successful measurement event to `Decision`
  even on its no-code branch. `Links` inherits the pointer through
  uncoded parents. `F/entered-fan` counts children by zone injection.
  `F/account-fiber` uses `loadBound`, and `F/entered-mass` handles
  disjointness. `Local` is a hypothesis at this generality; `F/local-fee`
  supplies it in the actual controller via `F/archive` and `F/load`.
- **The controller.** For the hash-only experiment use `F/print-for` or
  `F/print-tapes`; inspect `FirstPrint`,
  `Rejects` and `Prints` via `--find`. This is the exact-answer correctness
  theorem for the hash distribution. It permits different correct tables
  across passes, with a fixed table within each pass. `Answers.ideal` is a
  route-free mathematical model. `Answers.calls` uses just the level,
  frame contents, first-disabling stamps and local queries. `latest` gives
  the strict checkpoint and `saved` supplies the preceding level for
  decoding. `F/replay-stack` also applies to a resumed parent. Use
  `F/exact-calls` to obtain `Calls.Exact` on `Held` stacks.
- **Changing replies within a pass.** Start at `F/adaptive-fixed`. `Adaptive`
  permits a new correct witness on each transition; the single completion
  is chosen *after* observing the prefix. `F/stable` fixes the boundary,
  preparation, scan count and crossing, but does not fix a new code.
  Patch the estimates and tag replies only for the fresh `(entering level,
  pin)` from `F/next-row`. The *queried* level can recur at the same pin.
  `F/switch` preserves prior controls and fees and realizes the next step
  or stop. `F/adaptive-completed` classifies arbitrary terminal checks.
  This is a deterministic implication. `F/reply-witness` and `F/step-call`
  supply the witness for the one observed operation, so there is no union
  bound over hypothetical correct answer tables. `F/guard-call` pays
  nothing for the first blocked entry. `F/pass-prefix` inducts on remaining
  fuel and subtracts the prefix load from the available allowance.
- **Visit order.** Use `F/ordered` for `Calls.step`, rather than the older
  `F/stream` for a supplied binary plan. `F/returns` inducts on remaining
  depth and `F/run-children` on residual cuts. `Whole` forbids a child
  from straddling a cut or extending past its parent. A returned child
  leaves exactly the right pin for `F/advance`. `Visits.entries` and
  `Visits.complete` realize every route zone on every level, exactly once.
  `F/ticks` counts transitions, not search work. `F/reject` cuts off
  before processing a node; its incoming crossing belongs to the parent.
  Rehearsal suppresses all writes. `F/two-passes` gives the same final
  counter and ordered output after prepending the source.
- **Serialized frames.** `Archive.Live` is a top-first chain of suspended
  frames. The root has no direction payload but is a checkpoint. The
  remaining count includes the active child. `F/live-chain` transfers
  `Certified` to the actual strict checkpoint mass, skipping uncoded
  frames. `F/stack-image` encodes and decodes the stamp array and frames
  as one Boolean prefix with arbitrary tail. Supply the depth separately.
  Keep the child-level stamps while crossing siblings, rewind only after
  the last return. `F/archive` derives `Live` on the actual prefix.
  `F/run-space` includes the empty stack and `F/run-bounded` proves
  that every good prefix passes the image-size and decoding checks.
- **Charging actual prefixes.** `F/journal` extracts rows from transitions
  and `F/chronology` makes both pointers strictly earlier. `F/regular-load`
  pays for sibling crossings from credit reserved at descent, including a
  crossing immediately before rejection. `F/load` requires no parent or
  local-work premise. The factor uses total capacity, but `F/source-rehearsal`
  puts only the original source volume W under the square root.
  `F/run-allowance` and `F/adaptive-allowance` include a unit per control
  transition and a final check. The explicit `passRate` is a loose
  polynomial in clog₂ n. `queryLoad` is measured in sqrt(H times mass)
  units, not walk powers or elapsed time.
- **Counters and retries.** `fullCounter` sums the actual canonical zone
  counts weighted by `H`. `F/complete-counter` makes it independent of the
  chosen pins or tags. For overflow, use `F/all-nodes` with
  `scheme_decreases`: `Valid.descent` alone does not give monotonicity.
  `F/mean-envelope` uses uniform marginals, and `F/counter-over` applies
  Markov before root conditioning. Use `F/rehearse` for exact trials with
  exponent `a+3`, `0<T`, `a+20 ≤ clog₂ n` and the scale guard. It covers
  all root survivors through the first acceptance, including rejected
  survivors. `F/early` bounds these failures by twice their one-trial
  probability. No additional union bound over the number of seeds is
  needed for those events. `F/survivors` translates `Outcome` into
  eligibility and the sign of the counter test for each attempted
  survivor. It uses `Answers.ideal_correct` to rule out vacuous rejection.

## Workflow

Use the label at the point of failure as the next proof target. Before
starting, compare its quantifiers with the draft and inspect the existing
types. Once a reusable implication builds, add its ID, exact source span
and limitations to the catalogue, import its module in `PathPrinting.lean`
and audit. Keep this table focused on unresolved bridges. The declarations
and receipt carry the proof history across sessions.
