# Exact paths with a growing bound on cycles per block

This note replaces the one-favorable-tree arguments of C9p.
Two obstacles have different solutions. A temporary tree need only
cross a voltage level to locate a block. Inside the block a wrong
temporary path is useful: one of its edges can be set aside, and
the algorithm remembers how to put it back.

## Statement

**P1 (working proof).** In the two models of [C9p](C-BLOCKS.md),
extend the list model to any fixed maximum degree. As in that note,
the core is the union of simple paths between the connected, distinct
terminals. Suppose each block of this core has cycle rank at most a
supplied integer \(0\le w\le C\log^c(2n)\), for fixed \(C,c\).
No core membership, decomposition or distance oracle is supplied.
For every fixed \(a>0\), with probability at least \(1-n^{-a}\)
the output is an entire ordered exact shortest path and sequential
time is \(\widetilde O(\sqrt{\nu nd})\), where \(d\) is the
distance, \(\nu=1\) for lists and \(\nu\) is the first power of
two at least \(n\) for adjacency bits. The unconditional time cap
replaces \(d\) by a supplied \(d\le K\le n-1\), or by \(n-1\).
Use \(O(\log n)\) qubits and \(O((1+w)\log^2(2n))\) classical
bits on all branches, including queries, scratch and randomness.
The output can only be appended to, never read. C6 and C8's
forest lower bounds apply for \(16\log_2 n\le K\le n-1\) and
sufficiently large \(n\), with a list degree cap at least three.

Fix a reference shortest path \(P\) only in the analysis. Let
\(B\) be the smallest power of two at least \(4w+8\).
The following facts are proved in [C9p](C-BLOCKS.md) and
[C9d](C-SERIES.md).

* The blocks in the core form a chain and every off-core component
  has at most one attachment vertex. A simple path between vertices
  of one block stays there. The core of a terminal pair in one block
  after edge deletions, if connected, has **total** rank at most
  \(w\). Suppress nonterminal degree-two vertices to get at most
  \(B\) wires, even if cut vertices have appeared. The degree sum
  argument uses only rank and the fact that leaves must be terminals.
* For any connected pair of original core vertices after deletions,
  distance is at most \(B\) times effective resistance. Subblocks
  lie in original blocks, and a unit electrical flow decomposes
  inside each block into at most \(B\) paths without cancellation.
  Add the energy lower bounds in series.
* Give the edges ordered keys from \(O(B\log n)\)-wise independent
  uniform hashes on a sufficiently fine polynomial dyadic grid, with
  ties broken by endpoint labels. Write \(D_p\) for the graph excluding
  the top fraction \(p\) of the grid. For rates down to any fixed
  inverse polynomial, every surviving wire interval has length at
  most \(A/p\), where \(A=\lceil\log_2(2n)\rceil^4\), and every
  fixed interval of length \(l\) has at most \(A+2pl\) deletions.
  This holds simultaneously on polynomially many fixed wires and
  additional fixed paths, with any required polynomial confidence.
  For all connected pairs of original core vertices, also with
  one extra fixed vertex removed (union bound over choices), a
  surviving Kruskal route has length at most
  \(\operatorname{polylog}(2n)(1/p+d_0)\), with \(d_0\) the
  corresponding pre-thinning distance. Its recursion splitting
  at the largest edge has polylogarithmic depth. These last two
  properties use (3)-(4) and the uniform new-cut bound of C9d,
  with \(B\) subdivisions of each rate doubling. The same proofs
  work at inverse-polynomial starting rates by enlarging the grid.
  For fresh orders after adaptive choices, fix the graph and pairs
  before drawing the order. The table inspections below only need
  the wire-interval bound, hence \(O(\log n)\)-wise independence.

## The measurement budget

Work on a nonempty interval \(I=P[x,y]\), length \(\ell\).
From [C9o](C-FLOW-PATH.md) and C9p use a dyadic scale \(H\)
with
\[
                \ell\le H\le16B\ell .
\]
The upper and lower bounds on resistance along \(P\) justify the
scale search. With any fixed polylogarithmic multiplier \(U\)
and sufficiently small inverse-polylogarithmic accuracy \(\eta\),
use the common profiles \(g_I\) of C9p: value one within \(U\ell\)
steps of \(x\), energy at most \(\eta/(100U\ell)\), and squared
masses \(m_I\) summing to \(\widetilde O(n)\) over disjoint \(I\).
The profile is used only in the analysis. First set the largest
probe scales and radii below from the rank and length estimates,
then select \(U\), accuracy and the multiplier of the profile.
There is no dependence of the chosen paths or length bounds on
the profile.

In any subgraph, a test of \(R(s',t')\) at dyadic scale \(h\)
returns SMALL only for \(R\le2h\), LARGE only for \(R>h\),
including infinity. A path of length at most \(h\) forces SMALL.
Equal endpoints have resistance zero. By C9p (2), a test with
\(h\le U\ell\) and ends in the plateau costs
\(\widetilde O(\sqrt{\nu h m_I})\). More generally any profile
equal to one at both ends, of energy at most \(\eta/(10h)\)
in the tested subgraph, suffices with its own squared mass.
For \(R\le h\), invert an estimate of \(h/(h+R)\) clamped to
\([1/2,1]\) to estimate \(R\) to \(O(\eta h)\). Choose the
accuracy below any particular reciprocal polylogarithm needed.
A fixed degree bound only changes the number of padded coin
slots by a constant factor; use a power of two slot count greater
than the degree bound as in [C8](C-SHORT-MATRIX.md).

## P1a. Crossing a voltage level on a temporary route

Let \(f\) be the unit-voltage function with \(f(x)=1,f(y)=0\).
Let \(Q\) be any simple route between them, of length at most
\(L\), and let \(z\) be internal on \(Q\). If
\(R_{G-z}(x,y)>100L\), then
\[
   f(v)\ge f(z)-1/10\text{ before }z,\qquad
   f(v)\le f(z)+1/10\text{ after }z                         \tag{1}
\]
on \(Q\). Indeed in \(G-z\) use the unit-voltage function \(h'\)
for \(x,y\), taking the corresponding constants on their components
if separated, and values in \([0,1]\) elsewhere. In \(G\),
\[
              f(z)h'\le f\le f(z)+(1-f(z))h'
\]
away from \(z\). Extend both bounds by \(f(z)\) at \(z\).
At neighbors of \(z\) the lower bound is subharmonic and the
upper one superharmonic; elsewhere use harmonicity and the
boundary comparisons. Now \(h'\) varies by at most \(1/10\)
from the relevant endpoint along each surviving piece of \(Q\)
by Cauchy-Schwarz, proving (1).

In particular, suppose edge \(uv\) on \(Q\), directed from \(x\)
to \(y\), satisfies \(f(u)\ge0.45,\ f(v)\le0.55\). Let \(a'\)
be at or before \(u\) and \(b'\) at or after \(v\), each either
an outer endpoint or satisfying the deletion bound in (1). Then
every shortest path visits \(a',b'\) in that order. Both are
mandatory by length; reversed order would give an \(x,y\) walk
of length at most \(2L\) avoiding \(a'\) by joining the shortest
prefix to \(b'\) with the suffix of \(Q\). Moreover
\[
    R_G(x,b'),R_G(a',y)\ \ge\ 0.35 R_G(x,y) .                 \tag{2}
\]
Indeed (1) gives \(f(b')\le0.65,\ f(a')\ge0.35\). Use
\(f(v)=(R_G(x,y)+R_G(y,v)-R_G(x,v))/(2R_G(x,y))\) and the
resistance triangle. These are inequalities relative to the
**outer** terminals.

### Obtaining the crossing

Draw an order, initially exposing only the coarse stage described
below. Take \(p=1/(32H)\). Require SMALL for \(x,y\) in \(D_p\)
at scale \(H\); otherwise try a new order. The fixed path \(I\)
survives with probability at least \(31/32\), which suffices.
With the rank bounds, the Kruskal route \(Q\) has length at most
a prescribed dyadic \(L=\operatorname{polylog}(2n)H\), \(L\ge H\).
Use [C9p's prefix search](C-BLOCKS.md): the maximum edge on
a tree segment is the first key connecting its endpoints, and
the strict prefix determines orientation. Every positive test
retains the segment and has distance at most \(L\). Compute
approximate \(f\) on encountered vertices from the formula above
to error \(1/20\), using scale \(L\), since the denominator is
at least \(2\ell/B\). Classify by comparison with \(1/2\), with
fixed classifications of \(x,y\). Split at a maximum edge. If
its ends are high then low, use that edge. Otherwise descend to
a child whose endpoints are high then low. Maintain the endpoint
classifications. This works without monotonicity and takes only
one branch. The selected \(uv\) has the bounds required by (2).

### Keeping bypasses after the block is chosen

Set \(S=128L\). If \(z\) is internal to the selected block on
the original \(x,y\) chain and \(R_{G-z}(x,y)\le2S\), some
simple bypass of length at most \(2BS\) exists. Fix one witness
for each such wire interior and one for each such wire end
except \(x,y\). For the former choose a witness for any qualifying
interior vertex: it avoids the entire wire, since \(x,y\) are
retained as junctions. Thus at most \(3B\) fixed witnesses per
block suffice. Fix witnesses for every block before sampling;
the first hash has at most \(A+4pBS\) hits per witness, by the
same interval bound as for wires.

The order is generated as follows. Begin with a uniform
\(k\)-wise independent hash for \(k=O(B\log n)\). Keep its
keys for all edges outside the top \(p\) bucket. Only inside that
bucket, replace the trailing bits after its defining prefix by
bits of a fresh independent \(k\)-wise hash. The resulting keys
are still uniform \(k\)-wise independent, by checking any fixed
set of at most \(k\) edges. All operations so far use only the
first keys below the bucket and the membership flags. The final
order thus preserves \(Q\) and the chosen edge. Set \(p'=p/M\),
with \(M\) a power of two just above \(100B(A+4pBS)\).
Conditional on any first stage obeying the hit bounds, including
the choice of block,
every previously deleted edge now fails to reappear with
probability \(1/M\). By a union bound, with probability at least
\(0.97\) all required witnesses in this block survive in \(D_{p'}\).
The rank bounds on the **final** keys are imposed unconditionally,
not inferred after conditioning on stage one.

### Moving the two ends

Start at \(u,v\) and use the boundary operation of C9p, in the
enlarged graph \(D_{p'}\) with the same \(Q\). For example test
the left endpoint \(z\), unless it equals \(x\), by deleting it
from \(G\) and comparing at \(S\). LARGE finishes this side.
On SMALL require SMALL for \(D_{p'}-z\) at \(2BS\); otherwise
reject this order. On witness survival this guard passes. With
the guard, a path of length at most \(4B^2 S\) exists even after
the deletions. The second Kruskal path, and the original-tree
tripods projecting its vertices onto \(Q\), have polylogarithmic
times \(H\) length by the rank bound and \(1/p'=\widetilde O(H)\).
Use this larger prescribed bound for all prefix tests. In the
second path locate a step whose projection goes from strictly
before \(z\) to \(z\) or later. This is the same one-branch
search on a Boolean predicate; evaluate projections by tree
medians as in C9p, in the enlarged forest before removing \(z\).
Move to the first projection. Repeat on the
other side with reversed order.

All advances occur in the block of \(uv\); its junctions stop
the search. A crossing edge cannot be a first-tree edge since it
would touch \(z\). Its earlier projection has now been reached,
so it cannot serve again on this side. There are at most \(w\)
such advances per side, by counting non-tree edges of the block.
The accepted boundaries \(a',b'\) thus satisfy (2) and belong
to one original block. The two outer remaining path intervals
each have length at most \((1-0.35/B)\ell\). All required probes
have ends within the parent plateau for a sufficiently large
polylogarithmic \(U\), so they cost
\(\widetilde O(\sqrt{\nu\ell m_I})\) in total. Try
\(O(\log n)\) independent orders to achieve high confidence.

## P1b. Inspecting a path inside one block

Let \(a',b'\) be as above. Write \(F\) for the set of temporarily
removed edges, initially empty, and \(D=G-F\). Maintain a set
of portals \(Z=\{a',b'\}\cup\{\text{ends of edges of }F\}\).
Inspect distinct pairs \(u,v\) in this set. Skip a pair on LARGE
in \(D\) at \(H\); otherwise their distance in \(D\) is at most
\(2BH\). Every simple \(u,v\) path in \(D\) stays in the original
block. This remains true for new portals by the rule below.

Draw a **fresh** rank order on \(D\) with \(O(\log n)\)-wise
independence. With \(p_0=1/(64BH)\), test connectivity in
\(D_{p_0}\) at scale \(L_{p_0}\), where
\[
     L_p=B A/p,\qquad p=p_0,2p_0,\ldots,1
\]
(round \(A\) up to a power of two). Every surviving simple
\(u,v\) path has length at most \(L_{p_0}\) by the wire bound.
Try \(O(\log n)\) times: a fixed shortest path survives with
probability at least \(31/32\). Exhaustion aborts the algorithm:
it cannot be treated as permission to skip this pair. On connection let \(Q'\) be
the Kruskal route. All its vertices are within \(L_{p_0}\) of
\(u\) in \(G\).

**Count before writing.** Traverse this route by the C9d first-cut
routine with doubling steps. In a piece surviving at rate \(p\),
test the next rate for disconnection. If still connected, descend.
Otherwise find the first cut on the piece from left to right, by
splitting at the maximum key and going left while another new
cut lies before it. This locates an actual edge \(e\) of \(Q'\)
with its orientation. All these prefix tests are exact on the
good event: a positive pair contains its tree segment of length
at most \(L_p\). At most \(5BA\) new cuts occur in one piece,
since every wire interval there has length at most \(A/p\).

When about to process this cut on the current remainder \(z,t'\)
of the piece, **before descending or writing**, compare
\[
                         R_{D-e}(z,t')\quad\text{at }4L_p .        \tag{3}
\]
Use no rank restriction in (3). On SMALL end the entire inspection
immediately, return \(e\), add it to \(F\), and restart the
portal computation. This edge lies in the block and its deletion
does not disconnect its own ends in \(D\): combine the two parts
of the remainder with the \(z,t'\) connection in \(D-e\).
The resulting cycle is inside the block. Each return thus reduces
its residual cycle rank by one, so there can be at most \(w\)
restarts.

On LARGE every shortest \(z,t'\) path in \(D\) uses \(e\), with
the orientation of \(Q'\): avoidance gives length at most \(L_p\),
and reversed order would give an avoiding walk of length at most
\(2L_p\) by splicing at an endpoint. Process the part before the
cut, count the cut, and continue on the remainder in the current
frame. At rate one only singletons remain. Induction proves
that a completed count gives the exact \(D\)-distance and that the
seed recovers a shortest route. Only this fixed route needs to be
replayed, with no tests (3) and no possibility of a new restart
on the good event.

### Paying for tests without a rank restriction

All portals are within \(\ell+w L_{p_0}\) of \(x\) in \(G\):
each new one is on the inspected route, within \(L_{p_0}\) of an
old portal. Thus \(g_I=1\) at all terminals used in inspections
for sufficiently large \(U\). The initial tests pay full \(m_I\).
To pay for (3) we cannot restrict \(g_I\) to a thinned component.
Instead, use the unthinned \(u,v\) core of \(D\), with at most
\(B\) wires, for this inspection alone.

For each piece at rate \(p\) either take the constant function one
or a tent \(f\) along a wire of this core. Use a tent when the
piece is inside a wire at distance at least
\(T_p=\lceil 1000 L_p/\eta\rceil\) on both sides from its ends.
It is one on the piece, linear down to zero over \(T_p\) edges
on each side and zero elsewhere on the core. Extend constantly
on each attachment of the core in \(D\), zero elsewhere. Its energy
in \(D\) is at most \(2/T_p\). The product \(g_I f\) is a valid
profile for all probes at that piece, since the energy of the
product is at most twice the sum of energies, including after
any further deletions. Use \(U\ell\ge4L_{p_0}\).

At this rate there are only polylogarithmically many constant
profiles. A piece touching a junction contains one of \(O(B)\)
vertices. Any other such piece is on a wire, near an end; it is
incident to a deleted edge within \(T_p+L_p+1\) of that end or
it touches the end. Use the hit bound \(A+2pl\) on these windows.
Similarly, at any fixed point of a wire, a tent reaching it is
associated to a cut in a window of radius \(T_p+L_p+1\), or to
a wire end. At most two pieces abut any cut. The same overlap
bound holds on attachments. Consequently the sum of squared
masses of all products is \(\widetilde O(m_I)\).
The number of pieces is \(\widetilde O(1+pH)\) by the hit count
on the wires used by the full route, of length at most \(L_{p_0}\).
Cauchy-Schwarz therefore bounds a whole rate by
\[
     \widetilde O\!\left(\sqrt{\nu L_p(1+pH)m_I}\right)
     =\widetilde O(\sqrt{\nu\ell m_I}) .
\]
This covers partial inspections, completed inspections and replay.

### The small distance table

Run Dijkstra from \(a'\) to \(b'\) on \(Z\), keeping each edge of
\(F\) explicitly at unit length. Generate the other edge weights
as needed by inspections, once per pair from settled to unsettled.
Invalidate everything except \(F,Z\) on restart. A skipped pair
has distance greater than \(H\) in \(D\). Thus in a pass without a
restart every generated weight is a real length, and no length
at most \(H\) has been missed. For pairs in the gray zone, assign
the observed weights or omissions after the fact, symmetrically;
unused pairs can take true lengths. This gives a fixed graph for
which the settled choices are exactly Dijkstra's choices. Splitting
an original shortest path at \(F\) gives a portal walk of no greater
length, since its total is at most \(H\). Conversely every table
route lifts to a walk in \(G\), so the distances agree.

Retain the seed for the winning predecessor at each portal unless
the edge is explicit. Regenerate the chain and routes in order.
The resulting walk has optimal length and so is simple. No distance
matrix is stored. The number of inspections including restarts
is \(O((1+w)^3)\); the seeds occupy \(O((1+w)\log^2 n)\) bits.

## Composition

After printing \(s\) once, recursively solve \(x,a'\), do the
portal computation to print the middle, and solve \(b',y\), always
omitting the initial vertex. Calls on equal endpoints return
immediately. No portal table or seed survives a
recursive call. Every resulting walk has the reference length.
By (2) there are \(O(B\log n)\) depths and a constant number of
words per frame. The disjoint-interval mass bound and Cauchy-Schwarz
give \(\widetilde O(\sqrt{\nu nd})\) time. As in C9p, impose the
frame, call, rank, clock and total time limits on every branch,
and abort on inconsistent answers or exhausted limits. Choose
all inverse-polynomial errors to union bound over the polynomial
number of possible **actual calls**, conditionally on the previous
history before a fresh seed or measurement batch. The fixed-path
events under one seed are simultaneous. On their joint good event
no cap binds. This gives P1.
