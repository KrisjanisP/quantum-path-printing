# Capacity as the size parameter

## P3a. Local volume

Use the connected distinct terminals and the exact-output promises
of [C9o](C-FLOW-PATH.md) or [P1](P1-GROWING.md). Let an original
vertex \(v\) have a positive slot capacity \(c_v\le 2n\), rounded
up to a power of two. Supply its XOR oracle or implement it and its
inverse in polylogarithmic time and logarithmic scratch. Use each
valid slot exactly once for a neighbor and the index of the
reciprocal slot; invalid slots give a sentinel. These are coherent
XOR queries. Let \(C\) be the diagonal matrix of capacities and
\(W\) their sum on the original terminal component only.

The joint high-probability sequential time becomes
\(\widetilde O(\sqrt{Wd})\) and the all-branches cap
\(\widetilde O(\sqrt{M K})\) for supplied bounds \(d\le K\le n-1\)
and \(W\le M\le 2n^2\), with the corresponding maximum as default.
No actual volume or distance is required. The storage bounds stand.

- At fixed maximum degree scan both endpoint lists to obtain the
  reciprocal index. The capacities can be a constant.
- With arbitrary degrees and a reciprocal list, round the original
  degree, using one at isolates. For the nontrivial terminal
  component this gives \(2m_*\le W\le4m_*\), with \(m_*\) its
  original number of edges. A sorted list also suffices given
  degrees: use binary search for the reverse label. In a padded
  array of power-of-two length keep just the bits of the chosen
  half-interval, not a history of label answers. Recompute the
  midpoint from the prefix, query, compare and erase the answer
  before descending. Copy the resulting index and reverse.
  At arbitrary degree an unordered packed list without return
  ports is a different access model.
- In an adjacency matrix of individual bits use vertex labels as
  slots, padded to the next power of two, so \(W\le2n^2\).

**Implementation.** Use the [matrix walk](C-MATRIX-PRECISION.md)
with a local size \(c_v\) instead of \(N\) in **both** branches
of each coin. Keep the same capacities under all filters. In the
first branch use \(c_v\) slots, in the second \(c_v h\) auxiliary
positions, for dyadic integer \(h\ge1\). Superpose the two branches
equally. Two special auxiliary positions, one per terminal, are
the pins. Let \(A\) have as orthonormal basis the pins and the
normalized antisymmetric pairs of retained edge slots. Let \(V\)
map vertex vectors to their respective coins and \(D=V^*|_A\).
For filtered Laplacian \(L\) and terminal projector \(\Pi\),
\[
  DD^*=\tfrac14 C^{-1/2}(L+\lambda\Pi)C^{-1/2},
  \qquad \lambda=2/h.
\]
Indeed an edge column is the signed incidence vector scaled on
the left by \(C^{-1/2}/2\) and the terminal columns have the
additional factor \(\sqrt\lambda\). This row scaling preserves the
kernel, hence also the limit edge-sampling law.

Use the [C9b](C-DAMPED.md) geometric walk with \(z=1-1/J\) and
\(\tau=(1-z)^2/z\). The inverse identity there now involves the
terminal restriction of
\(\lambda(L+\lambda\Pi+\tau C)^{-1}\). Entrywise positivity
and resolvent monotonicity continue to hold: the difference of the
inverses at zero and positive damping on the terminal components
is \(K_0^{-1}\tau C(K_0+\tau C)^{-1}\) for \(K_0=L+\lambda\Pi\).
The variational plus reading consequently satisfies, for every
profile \(f\) equal to one at the pins,
\[
 0\le P^- - \frac h{h+R}\le P^+
       \le\frac h4(\mathcal E(f)+\tau\|f\|_C^2),
 \qquad \|f\|_C^2=\sum_v c_v f(v)^2 .
\]
Thus the local cost at sufficiently small energy is
\(\widetilde O(\sqrt{h\|f\|_C^2})\). Use the indicator of the
original component to see the global cap on correct calls, but
do not compute this indicator. All simultaneous mass bounds used
by C9o and P1 are pointwise overlap bounds on that component, with
zero extension outside. Multiply by \(c_v\) and sum. In particular
the tent argument applies even to highly nonuniform capacities.
The cap with \(M\) can terminate off-event calls to arbitrary vertices.
Neither the coin implementation, the geometric filter nor the
hashing subroutine requires arithmetic on a coherent table of
capacities. A padded register, Hadamards controlled by the local
power of two, and reversible comparisons suffice.

## P3b. Interpolating with empty slots

For \(3\le D\le n\), allow holes in the \(D\) indexed slots at
each vertex. Every present edge identifies its reverse slot.
Degrees may even be supplied for free. For all sufficiently large
\(n\) and every supplied distance upper bound
\(16\log_2 n\le K\le n-1\), every quantum algorithm that prints
any simple path with probability at least \(2/3\) per input needs
\(\Omega(\sqrt{nDK})\) worst-case queries. Randomized classical
algorithms need \(\Omega(nD)\). Unlimited storage is allowed.
The instances are subcubic forests. This result is for nullable
ports, separate from the arbitrary-degree packed-list upper bound
and the matrix bit lower bound.

Use the [C6](C-SHORT.md) two trees with \(r\) leaves each, and
\(q\) switches per pair of rails, with \(q=\Theta(K)\) and
\(rq=\Theta(n)\). Each bit cell has an independent uniform location
in \([b]\), \(b=\lfloor D/2\rfloor\). Use this location in a
fixed bank of outgoing slots at both left vertices and the same
location in a disjoint bank of incoming slots at both right
vertices of this switch. The tree edge at a leaf uses the fixed
first slot in the otherwise unused bank there, independent of the
location. Other tree slots are fixed.
One query can be simulated by constantly many queries to entries
of a table giving the bit at its location and an empty symbol
elsewhere. In particular the return slot adds no hidden information.

In the symmetric input pair of C6 change the location of each
flipped bit to a uniform different location if \(b>1\).
Conditional on either table the reverse experiment has the same
law. For the removed location in the original even row the mean
address weights on the two inputs are bounded by \(1/q\) and
\(1/((r-1)q(b-1))\), since it becomes an empty location in a
uniform odd row. For its inserted location the bounds are
\(1/(q(b-1))\) and \(1/((r-1)q)\). The other two changes exchange
the roles. Thus the mean change in overlap is
\(O(1/(q\sqrt{rb}))\) by Cauchy-Schwarz, as required. Use C6
directly for \(b=1\).

For the classical bound, simulate with a lazy location in each
cell, requesting its bit only at the first hit. Fix all bits, all
other locations and the random tape. If that cell were always
empty, the simulated algorithm would try some ordered sequence of
\(j\le b\) distinct locations there up to its query cap. Its actual
hit probability is \(j/b\), and its mean cost on that cell is at
least \(\sum_{i=1}^j(1-(i-1)/b)\ge j/2\).
Thus after \(T\) queries the expected number of requested bits is
at most \(2T/b\). Truncate the simulation at \(\lfloor rq/16\rfloor\)
bit probes. By the C6 parity distribution the truncated success
is at most \(1/16+1/r\le9/16\); Markov bounds the extra success
by \(32T/(brq)\). This proves \(T=\Omega(brq)\).
