# Exact shortest paths with no prescribed deletion gap

## Result

**P4 (working proof).** Use [P3a's oracle and resource model](P3-CAPACITY.md)
on a finite simple undirected unweighted graph, with known distinct
connected terminals \(s,t\). Suppose there is a simple \(s,t\) path
\(P\) of \(d\) edges such that
\[
                 R_{G-e}(s,t)>d\qquad(e\in P).                    \tag{1}
\]
Disconnection counts as infinity. This is precisely Wesołowski
and Piddock v3, Condition 1, by Rayleigh monotonicity. There is
no margin in (1). Neither \(P\) nor \(d\) nor any resistance is
given. For each fixed \(a>0\) the entire append-only ordered list
of the unique shortest route is correct and sequential time is
\(\widetilde O(\sqrt{Wd})\) jointly with probability at least
\(1-n^{-a}\), where \(W\) is total capacity in the original terminal
component. The unconditional cap uses supplied upper bounds \(M,K\)
in place of \(W,d\), or their P3a defaults. Use \(O(\log n)\)
qubits and \(O(\log^2 n)\) classical bits on all branches.

Theorem 1 of the cited preprint uses (1) with a larger time bound.
Its Theorem 2 requires extra hypotheses. Our earlier [deletion
quantile](C-FLOW-PATH.md) requires quantitative separation. Here
the algorithm tests membership on progressively **shorter** pieces.
Sometimes it must guess. A bound on the number of such guesses
lets it check lengths in advance and regenerate a correct answer.

## Four facts about (1)

Use the convention \(I=P[x,y]\), \(\ell=|I|\), \(r=R_G(x,y)\),
\(\delta_I=\ell-r\), and \(S=\delta_P\). All resistances with no
deletion subscript are in the original graph. Define
\[
 g_I(v)=\tfrac12\bigl(r+R_G(x,v)-R_G(y,v)\bigr)
\]
on the terminal component. This is the unit-current voltage drop
from \(x\) to \(v\), increasing from zero to \(r\) on the path.

1. Another simple route of length at most \(d\) would omit an
   edge of \(P\), contradicting (1). The same promise holds on
   every interval since its prefix and suffix can be added in the
   resistance triangle in the deleted network. In particular every
   interval has a unique shortest path. The deficits are nonnegative
   and **superadditive** under subdivision by the resistance triangle.
   The deficits of disjoint subintervals sum to at most \(S\).
2. The oriented electrical unit flow \(F\) of any interval satisfies
   \(1/2<F_e\le1\) on each edge in its forward direction
   (Wesołowski and Piddock, Lemma 5; see [P2b](P2-DELETION.md)
   for a short proof). These are the increments of \(g_I\).
   Thus \(r\in[\ell/2,\ell]\). The total flow energy **outside**
   \(I\) is at most \(\delta_I\): on the path
   \(\sum F_e^2\ge 2\sum F_e-\ell=2r-\ell\).
3. If \(e=uv\in P\), then
   \[
                          R_{G-e}(u,v)>S-1 .                       \tag{2}
   \]
   When the edge is not a bridge, the minimum-energy correction
   that cancels the original terminal current \(F_e\) at this edge
   is \(-F_e\) there plus \(F_e\) times the unit \(u,v\) flow
   avoiding the edge. It is a circulation, hence orthogonal to the
   original current. This gives
   \(R_{G-e}(s,t)-R_G(s,t)=F_e^2(1+R_{G-e}(u,v))\), proving (2).
4. On any interval \(J\) containing \(e\),
   \[
         \delta_J\ge 1-R_G(u,v)=1/(1+R_{G-e}(u,v)).               \tag{3}
   \]
   Use the resistance triangle and the parallel combination of
   the edge and its complement.

## A common clock for all tests in one call

The following details apply even when a sampled edge is spurious.
All measurements are those of P3a. Let
\(\varepsilon=\varepsilon_0/\lceil\log_2(2n)\rceil^3\), with a
sufficiently small fixed \(\varepsilon_0\). Reading errors below
are at most \(\varepsilon\), and the unconditional edge-sampling
law, including nulls, has error at most \(\varepsilon\) on every
event. Costs hide powers of \(1/\varepsilon\). Statistical read
failures have arbitrarily small inverse-polynomial probability.
One can analyze an ideal procedure replacing inaccurate readouts
by their exact values whenever the statistical tolerances are
violated, and charge these replacements by a union bound. The
flow-sample errors are instead included in the probabilities below.

At the start of a call on true \(I\), use the scale search of
[C9l](C-BYPASS.md) to get \(h\) with
\(\max(1,r)/4\le h\le4\max(1,r)\); since it stops above \(1/2\)
up to tiny error it actually gives \(h\ge\max(1,r)/2\).
Thus \(H=4h\) satisfies \(\ell\le H\le16\ell\). Find a doubling
clock \(J\) at scale \(L=256H\) with plus reading at most
\(\theta\), for \(\theta\) a sufficiently small multiple of
\(\varepsilon^2\). Use threshold \(\theta/2\) and statistical
tolerance \(\theta/4\). By P3a's variational identity the minimizer
\(f\) has values in \([0,1]\), \(f(x)\ge1-\sqrt{2\theta}\), and
\[
                \mathcal E(f)+\tau\|f\|_C^2\le4\theta/L,
              \qquad \tau=(1-z)^2/z,\quad z=1-1/J.
\]
Then \(q=\min(1,2f)\) is one on all of \(I\), by path length
and Cauchy-Schwarz, with at most four times the left side.
In particular every probe at scale at most \(L\) on terminals of
\(I\), in any deletion subgraph, can use **this same** \(J\):
its plus reading is at most \(4\theta\). P3a and (5) of C9l
give the claimed accuracies. If probing other vertices we allow
arbitrary answers and use the same time limit.

Inside that call, on any true bracket \(A=P[a,b]\subseteq I\)
use the same scale search with this fixed clock, bounding all
scales by \(L\). With \(r_A=R_G(a,b)\), \(h_A\) the found scale,
\(H_A=4h_A\), we have \(H_A\in[|A|,16|A|]\).
All \(H_A\)-scale readings on vertices of \(A\) in the original
graph can be inverted after clamping to \([1/2,1]\).
Their errors in resistance and in the voltage coordinate \(g_A\)
are \(O(\varepsilon r_A)\). For arbitrary vertices clamp the
scores too. At any scale \(u\) a comparison answers SMALL only
if resistance is at most \(2u\), LARGE only if greater than \(u\)
(threshold \(5/12\)). Use zero resistance directly at equal endpoints.
The estimated resistance \(r_A\) used in numerical decisions
below has the same \(O(\varepsilon r_A)\) error. No scale comparisons
need to resolve equality. Abort the current test on invalid data.

## A membership test by shrinking the interval

Fix a dyadic integer
\[
          \max(1,S)\le B\le 2\max(1,S).                            \tag{4}
\]
This is a guess, used throughout one trial. A central edge of \(I\)
is a forward edge \(uv\) with \(g_I(u)\in[r/3,2r/3]\) if
\(r\ge16\); at smaller \(r\) all forward edges of \(I\) are central.
There are at least \(c_0\ell\) such edges for an absolute \(c_0>0\),
by the increment bounds.

**Test lemma.** For absolute constants \(D_0\) large and \(\xi>0\)
small, given any oriented edge \(e=uv\), the test has these properties
on a true call \(I\), except with arbitrarily small inverse-polynomial
probability per invocation:

- Acceptance implies that \(e\) is a forward edge of \(I\).
- A central edge is accepted unless there is a subinterval
  \(A\subseteq I\), within path distance \(4D_0B\) of \(u\)
  throughout, with \(\delta_A\ge\xi B\).

It uses only polylogarithmically many probes or samples at the
clock of \(I\), with \(O(\log n)\) classical working bits besides
that of the probes. The constants in this argument are large.

### One run of the test

Begin with bracket \(A=I\) and write \(\hat r\) for the estimated
\(r_A\). A **jump** of width \(w\) works as follows.

1. Estimate \(z_*=g_A(u)\) at the proposed tail. Reject unless
   \(z_*\in[\hat r/16,15\hat r/16]\). This value, if spurious,
   is still a fixed target in that range for the rest of the jump.
2. Take fresh flow samples at scale \(h_A\) on \(a,b\), treating
   nulls as misses. For an edge take one of its endpoints uniformly.
   Keep the first endpoint whose estimated \(g_A\) is in
   \(z_*-[w,2w]\). Independently do the same for \(z_*+[w,2w]\).
   Denote these two endpoints by \(a',b'\). Reject on exceeding
   a sufficiently large constant times \(\log(2n)\) draws per band.
3. Replace \(a,b\) by \(a',b'\), discarding the old endpoints.

While \(\hat r>D_0 B\), jump with \(w=\hat r/512\).
On first leaving the loop, if \(B\ge 2^{32}\) and
\(\hat r\ge B/1024\), make **one** further jump with \(w=B/2^{22}\).
Otherwise skip it. All widths used on true brackets are at least
64. Use \(D_0\ge 2^{32}\) and a cap of \(O(\log n)\) jumps.

On the resulting bracket require LARGE for \(R_{G-e}(a,b)\) at
\(4H_A\) and SMALL for \(R_{G-e}(a,u)\) at \(H_A\), in that order.
On true brackets the first test alone forces \(e\in A\): an
unchanged path has length at most \(H_A\). If its orientation
were reversed the second resistance would exceed \(3H_A\), by the
triangle via the surviving suffix or disconnection. Conversely
both tests pass on a true forward edge whenever
\(R_{G-e}(a,b)>8H_A\).

### Reliability of a jump

On any true bracket, call a choice true when it came from an
edge of \(A\). The chance of an edge \(f\) before approximation
is \(h_A F_f^2/(h_A+r_A)^2\); the prefactor is between
\(1/(64r_A)\) and \(1/r_A\). For any fixed admitted target,
whether real or spurious, a band of width \(w\) has a central
half containing at least \(w/3\) distinct forward edge tails.
Indeed the band lies inside the voltage range and gaps are at
most one. These all pass the test for the band if drawn. The
chance per draw of a true choice passing is at least
\(c_1w/r_A\), and the chance of any true choice passing is at
most \(c_2w/r_A\), for absolute positive constants. The upper
bound follows since increments are at least \(1/2\) and the errors
are less than \(w/8\). The chance of a nontrue choice passing
is at most \(\delta_A/r_A+\varepsilon\). Here and below choose
\(\varepsilon_0\) after \(D_0\), so the additive sampling error
is absorbed in the window bounds. The minimum \(w/r_A\) in either
kind of jump is bounded below by an absolute positive constant
once \(D_0\) is fixed. Exhaustion thus costs arbitrarily small
inverse-polynomial probability.

Dividing the per-draw bounds (or summing them over the surviving
histories of repeated draws), the chance of a nontrue choice
before exhaustion is at most
\[
                   C_1(\delta_A+\varepsilon r_A)/w,              \tag{5}
\]
and the chance of a true choice, up to exhaustion error, is at least
\[
                   c_3 w/(w+\delta_A).                            \tag{6}
\]
The constants are independent of \(D_0\). For true choices the new
endpoints are in order, within \(10w\) path steps of one another:
their voltage separation is at most \(4.25w\). If \(e\) is the
true candidate, each new endpoint is between \(0.75w\) and \(4.5w\)
steps from its tail, on opposite sides, by the error and increment
bounds. Hence the edge is inside and its new voltage position
is at least a \(1/13\) fraction of the new range from either end
(each side drops between \(0.375w\) and \(4.5w\)).
It passes the next steering test. Each loop jump reduces resistance
by at least a factor of 32 on this event, also for spurious steering
with true choices. For a true central candidate the initial steering
test is needed only for \(r\ge16\).

### Soundness and completeness

As long as the chain remains true, the total probability of a
nontrue choice in loop jumps is at most
\[
                    O(1/D_0+\varepsilon\log(2n))                 \tag{7}
\]
up to exhaustion errors. Use \(\delta_A\le S\le B\) and sum the
reciprocals of a geometrically decreasing sequence whose last
pre-jump resistance exceeds \(D_0 B/2\). Early rejection never
harms soundness. In the final optional jump, (6) gives an absolute
lower bound \(q>0\) on getting **both** true choices, independent
of \(D_0\), since \(w/B=2^{-22}\). Use a smaller \(q\) to account
for exhaustion. With no final jump take the same lower bound.
A false or reversed candidate is therefore rejected with probability
at least \(q/2\), for \(D_0\) sufficiently large and
\(\varepsilon_0\) sufficiently small.

Consider a true central candidate with no exceptional subinterval
as in the lemma. If the optional jump is used, its input bracket
contains \(u\) and has length at most \(4D_0B\) on the true
trajectory. Hence \(\delta_A<\xi B\) there. By (5) both choices
are true except with probability
\(O(2^{22}(\xi+D_0\varepsilon))\). In the large-\(B\) case
the final bracket has length less than \(B/384\): the jump gives
at most \(10B/2^{22}\), and when skipped use
\(\hat r\ge3r_A/4\) and \(|A|\le2r_A\). By (2) and the triangle
along the surviving parts,
\[
                    R_{G-e}(a,b)>S-|A|>128|A|\ge8H_A .
\]
For \(B<2^{32}\) we have \(|A|\le4D_0B\) and \(\delta_A<\xi B\).
Use (3) and the same triangle to get
\(R_{G-e}(a,b)>1/(\xi B)-|A|>128|A|\) by choosing \(\xi\)
sufficiently small. Thus a central nonexceptional edge passes with
probability at least \(1-q/8\). The order of constants is:
first the absolute \(q\), then \(D_0\), then \(\xi\), then
\(\varepsilon_0\) and the repetition and exhaustion constants.
Repeat independently \(O(\log n)\) times at the same clock, accepting
at success fraction \(1-q/4\). Concentration proves the test lemma.

## Dry recursion and the number of guesses

On \(I\), propose \(O(\log n)\) independent edge samples at its
original scale \(h\), with a fresh fair orientation. Try the test
lemma and then require both \(R_G(x,v)\) and \(R_G(u,y)\) to have
estimates at least \(H/4096\) using scale \(H\). On forward edges
these readings invert accurately. Every central edge passes:
when \(r\ge16\), each separation in edges is at least \(r/3\);
otherwise each is at least one, and \(\ell\le32\). Any passing
forward edge leaves both child lengths at most
\((1-\rho)\ell\) for a fixed \(\rho>0\), for example \(2^{-14}\).
If none passes, take one fresh flow sample with a fair orientation
and use it **without certification**. A null on this guess aborts.
The chance of an oriented central edge on this fresh draw is at
least an absolute constant \(p_*>0\) by the edge mass bound.
Recurse to the left, check and count the chosen edge, recurse to
the right, omitting initial vertices. Return on equal endpoints.

For (4) and on the true trajectory the only calls that can need
a guess, up to inverse-polynomial probability, have
\[
       cB\le\ell\le C_2 B,\qquad \delta_I\ge \xi B                 \tag{8}
\]
for absolute constants. Indeed if \(\delta_I<\xi B\), every central
edge is nonexceptional. Otherwise the number of exceptional
locations is \(O(B)\): take a maximal set of them spaced more than
\(8D_0B+2\) apart. Witness intervals are disjoint, so there are at
most \(S/(\xi B)\le1/\xi\) in the set. All other such locations
are within \(8D_0B+2\) of the set. Thus if \(\ell>C_2B\), a
constant fraction of all edges are nonexceptional central edges,
and logarithmic sampling suffices. The lower bound in (8) follows
from \(\ell\ge\delta_I\).

There are only constantly many (8) calls in a balanced recursion.
On any descending chain their lengths shrink inside a fixed ratio,
so coloring by the number of (8) ancestors gives constantly many
antichains. In each, disjointness and superadditivity give at most
\(1/\xi\) calls. Analyze a process conditioning only each fresh
guess in such a call on being central and forward, aborting on
other guesses. Apart from inverse-polynomial errors this process
follows \(P\) throughout and is balanced. Restoring the unconditioned
draws costs at most a constant factor in success probability since
there are only constantly many and each costs a factor at least
\(p_*\). There is no conditioning of earlier measurements on
future success. This gives constant success of each dry trial.

Every dry trial counts a walk using a counter and a last vertex.
Check actual edge incidences and joins, initial and final vertices,
and reject inconsistent walks. An actual measured edge has a slot
address, so its two endpoints can be checked directly. No visited
set is needed. Also record the ordered root edge and the two child
lengths. Require these lengths to be at most \(1-\rho\) times the
total at that root. Invalid trials can fail arbitrarily within the
resource bounds, but a valid walk cannot be shorter than the true
distance. A valid walk of that distance must be exactly the unique
shortest path.

## Scheduling all trials and producing ordered output

We need a time budget for a successful trial, even without knowing
component volume. Equal endpoints return before starting any clock.
At a nonempty print call on \(I\) obtain its scale \(H\)
and a **budget clock** \(J_*\) as above, but with threshold
\(\theta_*\) a sufficiently small absolute multiple of \(\theta\).
Let \(q\) be the clipped profile from that clock. It satisfies
\[
            \mathcal E(q)\le16\theta_*/L,\qquad
            \|q\|_C^2\le16\theta_* J_*^2/L .                       \tag{9}
\]
On every true descendant \(A\), choose the simultaneous profiles
of [C9o](C-FLOW-PATH.md), equal to one on \(A\), with energy
\(\le c_4\theta/|A|\) for an arbitrarily small absolute \(c_4\)
and pointwise sum of squares polylogarithmic over disjoint intervals.
Multiply each profile by \(q\). These products still pin \(A\)
and have energy at most twice the sum of the energies, small enough
for every descendant clock and scale search, since
\(L_A\le4096|A|\). The sum of their squared capacity masses on one
depth is at most \(\widetilde O(\|q\|_C^2)\). The P3a time bound
with these masses \(m_A\) and Cauchy-Schwarz give
\[
  \sum_A\widetilde O(\sqrt{|A|m_A})
       \le\widetilde O(\sqrt{\ell\|q\|_C^2})
       \le\widetilde O(J_*) .
\]
Depth is logarithmic on successful trials, so cap **each** dry
trial at that last bound with sufficiently large fixed powers and
constants. A dry timeout discards only the affected trial. The same
proof allows starting on any true interval
with the global \(B\) of (4). Use \(O(\log n)\) independent trials
for each power-of-two guess \(B=1,2,\ldots,2^{\lceil\log_2 n\rceil}\)
in doubling order. With high probability at least one trial with
the correct guess succeeds. Choose the shortest valid walk's
recorded root edge. It belongs to the unique shortest path, in
order. Discard all trial records, recurse on its left interval to
print it, append the next vertex, and recurse on its right interval.
The initial source is written only once. This regenerates a split;
reproducing random trial choices is unnecessary.

At one print depth the C9o profiles and P3a bound apply directly
to the budget clocks, so \(\sum_I J_*\le\widetilde O(\sqrt{Wd})\).
The print recursion is balanced and has logarithmic depth. Both
active stacks use constantly many logarithmic words per frame;
the test overwrites its current bracket and stores only counters
and constantly many vertices and estimates. Cap stack depths, all
fixed loops and counters, and the total time at the claimed bound
using \(M,K\), aborting on exhaustion. The extra trial budgets,
including on incorrect guesses, are explicit and local. All choices
can be made to have polynomial hard cost, so conditional read
and concentration errors union-bound over the actual calls to
the desired confidence. This gives P4.
