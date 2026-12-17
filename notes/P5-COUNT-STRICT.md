# Strict deletion on many edges, with no numerical margin

## Statement

**P5 (working proof).** With the oracle, output, probability and cost
conventions of `preprint/intro.tex`, let one unknown simple path \(P\)
between the given distinct terminals satisfy, on every nonempty
interval \(I=P[x,y]\) of length \(\ell\),
\[
        \#\{e\in I:R_{G-e}(x,y)>\ell\}\ \ge\ \beta R_G(x,y) .
        \tag{1}
\]
Here \(\beta>0\) is a known constant; allow infinite resistance.
Print the unique shortest path in order in sequential time
\(\widetilde O(\sqrt{Wd})\) jointly with correctness with probability
at least \(1-n^{-a}\) for each fixed \(a>0\). Use \(O(\log n)\)
qubits and \(O(\log^2 n)\) classical bits, with the hard time cap
using \(M,K\) in place of \(W,d\). There is no supplied distance,
decomposition or gap. This implies both previous electrical results:
P4 implies (1) with \(\beta=1\) by inheritance, and positive margins
can simply be dropped.

The structural lemma in `preprint/deletion.tex` at \(\alpha=0\)
gives uniqueness and constants \(\gamma,\mu>0\) such that
\(R_G(x,y)\ge\gamma\ell\) and at least \(\mu\ell\) path edges
are marked, meaning \(R_{G-e}(x,y)>\ell\). Round these constants
down to inverse powers of two. A true call on \(I=P[x,y]\) has
endpoints in forward order and uses \(D=G-F\) with \(F\cap I=\varnothing\).
The filter can delete edges of \(P\) outside \(I\). Both properties
with **the same constants** persist throughout \(I\) in \(D\).
In particular it is unnecessary to reinterpret (1) with the
possibly larger \(R_D\) on the right. The algorithm will also
make calls without these guarantees, subject to explicit budgets.

We use the local measurement and profile lemmas in
`preprint/locality.tex`. Write \(N\) for the first power of two
at least \(\lceil\log_2(2n)\rceil\). Take
\(\zeta=N^{-32}\), \(\eps=N^{-40}\), and restrict the proof to
sufficiently large \(n\), depending on the fixed constants. Direct
enumeration for finitely many smaller sizes is allowed by the
asymptotic bounds. All independent statistical and concentration
errors can be made smaller than any prescribed inverse polynomial,
conditional on preceding history up to a first error. Use the
coupling of `preprint/locality.tex` for empirical reads; the
additive edge-sampling errors remain in the probability bounds.

## Notation and budgets of a single call

Write \(r_A=R_D(a,b)\), \(\delta_A=|A|-r_A\), \(g_A\) for the
unit-current drop from \(a\), on a true subinterval \(A=P[a,b]\);
write \(F^A\) for the flow (distinguished from the deletion set \(F\)).
Let \(S=\delta_I\). The resistance triangle gives
\(\sum_A\delta_A\le S\) over disjoint \(A\subseteq I\).
Increments of \(g_A\) along \(A\) are the signed currents, in
\([-1,1]\). The total loss from increments of one is \(\delta_A\).
Thus for \(i<j\) in \(A\)
\[
   j-i-\delta_A\ \le\ g_A(p_j)-g_A(p_i)\ \le\ j-i,
   \qquad
   \sum_{e\notin A}(F^A_e)^2\le\delta_A .                         \tag{2}
\]
For the second inequality use \(\sum_{e\in A}(F^A_e)^2\ge2r_A-|A|\).
We do not assert monotonicity of \(g_A\). For \(e=uv\in D\) write
\(a_e=1+R_{D-e}(u,v)\). Each mark of \(I\) has
\[
    F_e^I>1/2,\qquad a_e>S ,
\]
by the single-edge calculation in `preprint/strict.tex`, with
the current in the true direction. Indeed if \(r'=R_{D-e}(x,y)>r_I\)
is finite, then \(r'-r_I=(F_e^I)^2 a_e\); every feasible flow
after deletion differs by a circulation cancelling \(F_e^I\), and
the least energy of such a circulation is that displayed cost.
Also \((1-1/F_e^I)^2\le S/(r'-r_I)\). The latter follows by
projecting the missing-edge correction against the difference
between the path current and \(F^I\), as in that proof. For any
true \(e\in A\),
\[
       \delta_A\ge1/a_e,\qquad R_{D-e}(a,b)\ge a_e-|A| .           \tag{3}
\]
Use the parallel law on \(uv\) and the triangle along surviving
prefix and suffix respectively.

Choose a scale \(H\) using **the original graph**: take the
doubling rule at \(1/2\) giving \(h\) and set \(H=4h/\gamma\).
We have \(\ell\le H\le16\ell/\gamma\). At scale
\(L=2^{10}H/\gamma\) on \(x,y\) in \(G\), calibrate an ordinary
clock with plus tolerance \(\vartheta=c_0 N^{-80}\), \(c_0\) a
sufficiently small absolute constant. Reuse this clock throughout
the ordinary call for probes and samples in deletion graphs at
scales at most \(L\). This gives error \(\eps\) on true path
terminals; other probes are timed but may return arbitrary data.
On true brackets choose \(H_A\) by the same scale rule in \(D\)
at this clock. Again \(|A|\le H_A\le16|A|/\gamma\). Invert at
\(H_A\) after clamping to \([1/2,1]\); estimates of \(r_A\) and
\(g_A(v)\), \(v\in A\), have error \(O_\gamma(\eps r_A)\).
All estimates are rounded with enough guard bits; constants
can absorb a factor two. Equal terminals use zero resistance.
Abort the relevant test on exceeded scale or counter bounds.

At scale \(H_A\) the unconditional law on edges has prefactor
\[
     \frac{\gamma}{64 |A|}\ \le\
     \frac{H_A}{(H_A+r_A)^2}\ \le\ \frac{1}{|A|},                 \tag{4}
\]
multiplying \((F_e^A)^2\), up to \(\eps\) per event. This also
applies at the original \(H\) with \(A=I\). Take
\(q=\mu\gamma/2^{14}\), \(c=q/1024\), and call edge position \(j\)
central if \(\min(j,\ell+1-j)\ge c\ell\). A batch consists of
\(b_0=\lceil C\log(2n)\rceil\) draws at \(H\), with large enough
constant \(C\), and \(k=\lceil qb_0\rceil\). Each batch contains
at least \(4k\) marks and fewer than \(k/4\) noncentral path
occurrences with high probability. Use (4), the mark count and
at most \(2c\ell\) noncentral edges. Nulls never count.

The usual balance check for an oriented edge \(uv\) asks for
\(\min(R_D(x,v),R_D(u,y))/H\), estimated to error \(O(\eps)\)
by inversion at \(H\), to be at least \(c\gamma^2/32\).
All true central edges pass. A passing forward edge leaves child
lengths at most \((1-\rho)\ell\), \(\rho=c\gamma^2/64\).

## P5a. A split certificate on light intervals

**Claim.** With high probability the light procedure either
returns a true balanced forward edge, or abstains. It can abstain
only when \(S\ge\eta\ell\) for some fixed \(\eta>0\). It performs
polylogarithmically many probes at the ordinary clock. Neither
\(S\) nor the classification as light is known.

For a batch, estimate the bypass scale of each non-null edge by
doubling from one up to \(H\), stopping at the first SMALL for
\(R_{D-e}(u,v)\), taking \(H\) if none. On genuine edges the result
\(b_e\) satisfies
\[
       \min(H,a_e)/3\le b_e\le2\min(H,a_e).
\]
On spurious edges still force \(1\le b_e\le H\). Take \(B\)
to be four times the \(k\)-th largest \(b_e\), retaining the top
\(k\) occurrences. By the mark count,
\[
        B\ge\max(1,S),\qquad a_e\ge B/8
                 \quad\text{for genuine retained occurrences}.     \tag{5}
\]
Test both orientations of the retained edges by the procedure
below followed by the balance check.

**Zoom test.** Conditional on (5), individual tests accept only
forward edges, with high probability. A central forward retained
edge with tail \(u\) is accepted unless there is a subinterval
\(A\subseteq I\) all of whose vertices are within \(D_1B\) path
steps of \(u\) with \(\delta_A\ge \xi B\). Constants \(D_1,\xi>0\)
will be fixed in the proof. Only this test, not the later balance
check, needs the next argument.

For a single run start at bracket \(A=I\). Write \(\hat r\) for
the estimate of \(r_A\). A jump of width \(w\) estimates
\(z=g_A(u)\) at the proposed tail. Reject unless the estimate
is in \([t\hat r,(1-t)\hat r]\), \(t=c/16\). Keep it fixed as
the target, even on an off-path probe. Sample two new endpoints
in the bands \(z-[w,2w]\) and \(z+[w,2w]\), left then right.
For each band separately take fresh edge samples at \(H_A\);
ignore nulls, choose an endpoint fairly, and keep the first whose
estimated coordinate lies in the band. Cap at \(C'\log(2n)\)
attempts per band and reject on exhaustion. Replace the old
endpoints by these new endpoints, discarding the old ones.

Let \(\kappa=t/128\), \(a_0=\gamma^2/2^{14}\),
\(b_1=t a_0/128\). Choose \(B_0\) a constant power of two so
\(b_1 B_0\ge128\). While \(\hat r>D_0B\) jump with
\(w=\kappa\hat r\), for large constant \(D_0\). When the loop
ends make just one final jump of width \(w=b_1B\) if \(B\ge B_0\)
and \(\hat r\ge a_0B\); otherwise omit it. Cap at a sufficiently
large constant times \(\log(2n)\) jumps. Reject equal bracket
endpoints. On the resulting bracket test in this order:

1. require LARGE for \(R_{D-e}(a,b)\) at \(4H_A\);
2. require SMALL for \(R_{D-e}(a,u)\) at \(H_A\).

On any true ordered bracket the first check forces \(e\in A\)
and the second the forward orientation, since the reversed tail
has resistance \(>3H_A\) by the surviving suffix. A true forward
edge passes both whenever \(R_{D-e}(a,b)>8H_A\).

**Why it rejects false proposals.** Say a hit is genuine when
its edge lies on the current true bracket. All widths used on
true brackets are at least 64 and at least a constant fraction of
\(r_A\); errors on true coordinates are below \(w/8\). Both bands
are internal for any admitted target.

On a loop jump take \(D_0\) large so \(w\ge100B\). The middle
half of a band is crossed by a path segment of length \(O(w)\)
with net forward drop at least \(w/4\). Indeed take the last
vertex at or below the lower limit before the first at or above
the upper limit, dropping the two boundary steps if needed.
The increments are at most one; (2) bounds the length by
\(w/2+\delta_A+2\). Cauchy-Schwarz shows the sum of squared currents
on this segment is \(\Omega(w)\). Thus per draw a genuine hit
has probability at least \(c_1 w/|A|\) by (4), using the fair
endpoint choice. Nongenuine hits have probability at most
\(\delta_A/|A|+\eps\). Summing over histories without an earlier
hit gives a bound
\[
              C_1(\delta_A+\eps |A|)/w                            \tag{6}
\]
on getting a nongenuine hit first. Exhaustion has arbitrarily
small inverse-polynomial probability. Two genuine hits are in
order since reversing them would require a backwards drop greater
than \(B\). Their separation is at most \(6w\) by (2). For a
true steered edge, the new endpoints are on opposite sides of its
tail at distances between \(0.75w\) and \(3w\). By (2) on the new
interval the tail again passes the steering condition. Initial
centrality suffices for the first loop jump by (2) and
\(r_I>D_0 B/2\). Even under spurious steering, genuine loop jumps
shrink resistance by a factor at least 16.

Up to the first nongenuine choice, the sum of (6) on loop jumps
is \(O_\gamma(1/D_0+\eps\log n)\), allowing dependence also on
the fixed \(t\). Sum \(B/r_A\) on the geometrically shrinking
brackets. Fix \(D_0\) large enough for a probability at least
\(3/4\) of early rejection or reaching a true bracket after the
loop.

In the final jump we need a positive probability of an ordered
genuine pair even when \(\delta_A\) is large. Choose two
first-passage segments as above, one in each band in the correct
order. The lower band's first passage finishes before the upper
one begins: the first crossing of the lower band's upper limit
still lies strictly below the upper band's lower limit since
increments are bounded by one. Each segment has net drop at least \(w/4\) and length
at most \(|A|\), hence squared current sum at least
\(w^2/(16|A|)\). With \(|A|\le 2D_0 B/\gamma\), the chance of
getting the desired two hits on the very first draws in their
bands is at least a positive constant by (4). This constant may
depend on \(D_0\). Rejection of the target or skipping the jump
does not hurt soundness. Consequently every incorrect or reversed
proposal has a one-run veto probability at least some \(p_0>0\).
For example, one can take
\(p_0=\tfrac12[\gamma(b_1\gamma/(2D_0))^2/4096]^2\):
each of the two first draws has the indicated bracketed lower
bound even after the endpoint choice and sampling error.

**Why good central proposals pass.** Now choose \(D_1\) much
larger than \(D_0/\gamma\), after \(p_0\). The sum of loop losses
on brackets of length \(>D_1B\) is \(O(1/D_1+\eps\log n)\)
by (6) and \(r_A\ge\gamma |A|\). On shorter true brackets
containing the nonexceptional candidate, \(\delta_A<\xi B\),
so the analogous sum is \(O(\xi/D_0+\eps\log n)\).
If the optional jump is the first jump, initial centrality still
gives steering: \(\hat r\ge a_0B,\ B\ge B_0\), and
\(\delta_I<\xi B\); use (2), \(c\ell-1\) for the smaller tail
separation and \(t=c/16\). In the optional jump take
\(\xi\ll b_1\), so the small-loss estimates and ordering argument
apply with \(\delta_A\ll w\). Its nongenuine probability is
\(O((\xi+\eps D_0/\gamma)/b_1)\). On genuine progress the candidate
stays inside the ordered bracket.

If \(B\ge B_0\), the final bracket length is at most
\(\max(6b_1,2a_0/\gamma)B\le\gamma B/8192\).
Here the second bound uses \(\hat r\ge r_A/2\) when the jump is
skipped. Now (3) and (5) give
\(R_{D-e}(a,b)\ge B/8-|A|>8H_A\).
If \(B<B_0\) we have \(|A|\le2D_0B/\gamma\) and
\(\delta_A<\xi B\), so (3) gives
\(R_{D-e}(a,b)>1/(\xi B)-|A|>8H_A\) for sufficiently small
\(\xi\). Thus by choosing \(D_1\) large and then \(\xi\) small,
and for sufficiently large \(n\), a nonexceptional central
forward candidate passes a run with probability at least \(1-p_0/4\).
Take \(O(\log n)\) fresh runs conditional on the shared setup
and accept at success fraction at least \(1-p_0/2\).
Concentration proves the zoom guarantee.

**Why abstention requires substantial deficit.** For fixed \(B\),
a maximal subset of exceptional positions spaced more than
\(2D_1B+2\) apart has disjoint witness intervals, hence size at
most \(S/(\xi B)\). All exceptional positions are within
\(2D_1B+2\) of that subset, so their number is \(O(D_1S/\xi)\).
When \(S<\eta\ell\) for sufficiently small constant \(\eta\),
the combined probability of an off-path, noncentral or exceptional
sample is below \(q/4\), by (2), (4) and the noncentral count.
The high-probability bound of fewer than \(k\) such occurrences
holds simultaneously for all possible dyadic \(B\), by a union
bound before selection. Thus a central nonexceptional genuine
edge is retained and passes in the correct direction. This
proves the light procedure.

## P5b. Resolving a heavy call by trying to avoid a candidate

An abstention leaves \(S\ge\eta\ell\), which is used only in the
proof. On this interval take a fresh batch for calibrating scores
\(\sigma_e=H/(H+R_{D-e}(x,y))\) to error at most \(\eps\).
Missing samples have score infinity. Save just the \(k\)-th
smallest estimated score \(v_*\), then discard the batch. Take a
second fresh batch and admit non-null edges with estimated
score at most \(v_*+2\eps\). Every admitted edge obeys
\[
                R_{D-e}(x,y)\ge(1-\zeta)\ell .                    \tag{7}
\]
Indeed the first batch contains at least \(k\) marks, and the
true score gap between \((1-\zeta)\ell\) and \(\ell\) is at least
\(\gamma\zeta/64>4\eps\) for large \(n\). This uses only probes
on \(x,y\) in \(D-e\), even for spurious edges.

With high probability the fresh batch admits a true central edge.
To see this, condition on the clock, so the actual sample law is
fixed. The true \(k\)-th smallest score in the calibration batch
has cumulative probability at least \(q/2\) except with inverse
polynomial probability: otherwise a set of total probability
below \(q/2\) had at least \(k\) hits. All draws with true score
at most this order statistic are admitted despite readout errors.
If the statistic is below \(H/(H+\ell)\), all these are genuine.
Otherwise all marks are admitted. In both cases the noncentral
probability is below \(q/8\). Use the large batch size.

For an admitted genuine edge \(e=uv\) orient it correctly as follows.
If deletion returns LARGE at \(4H\), the near end alone gives
SMALL from \(x\) at \(H\) in \(D-e\). Otherwise
\(r'=R_{D-e}(x,y)\le8H\) and \(r'-r_I\ge(\eta-\zeta)\ell\).
All resistances from \(x,y\) to its ends in \(D-e\) are at most
\(9H\) by the surviving prefix and suffix. Use scale \(16H\)
to compute the signed voltage drop across the missing edge.
It is positive in the true direction and at least
\((\eta-\zeta)\ell\): the identity
\((1-1/F_e^I)^2\le S/(r'-r_I)<2\) forces \(F_e^I>0\), and the
drop is \((r'-r_I)/F_e^I\). Accuracy suffices. Apply the usual
balance filter and discard any ambiguous data. On genuine edges
the orientation is correct, all central ones survive, and
the survivors are balanced. For other edges orient arbitrarily
or discard when data are invalid.

Process these contenders as a stream, keeping just a champion.
To compare two contenders \(e,f\), make two dry backup calls
on **the same \(x,y\)**, one in \(D-e\), one in \(D-f\).
They run the entire algorithm recursively with a local cap below,
without printing. Each returns a length and membership flags for
the two contenders on its simulated walk, or fails. Validate
the walks by checking the two terminals, all joins and every edge
in the current filter, with a last vertex and counter, no visited
set. Check each reported slot address and use the unordered vertex
pair as the edge identity. Record the shortest valid walk
among the two, if any. Select a contender occurring on it when
possible, otherwise select either.

**Tournament invariant.** If at least one of the two contenders
is genuine, the selected one is genuine. If both are, any choice
works. If exactly one is spurious, say \(f\), then \(D-f\)
retains \(I\), still satisfies the same hereditary promises on
every subinterval of \(I\), and
by (7) has interval deficit at most \(\zeta\ell\). We will ensure
that a backup on such a true light input returns the optimum.
No other validated walk can be shorter, and uniqueness forces any
tie to be exactly \(I\). Thus the minimum valid backup contains
the genuine contender and not the spurious one. The invariant
follows. When neither is genuine we make no requirement. One
genuine contender anywhere in the stream therefore suffices.

Choose the final champion as the split, solving the two child
intervals with the original call's filter \(D\) and traversing
the edge in between. The light procedure uses the same split rule.
Return on equal endpoints. A dry backup validates its own simulated
output only: the walks of nested backups do not contribute to
that output.

## P5c. A budget that contracts on a sparse family

Only the separate avoiding-edge calls need individual time caps.
The point is to pay for all of them even when an attempted deletion
hits \(P\) and the resulting subproblem has no promise. Bounds in
this section are deterministic on accurate true-call readings and
uniform over the random dyadic choices those readings permit.

At an abstaining true call \(I\) set
\[
   \theta_i=c_0 N^{-90+10i}\quad(0\le i\le9),
   \quad X_i(I)=\sqrt{\theta_i}J_i(I),\qquad
   \Phi(I)=\sum_{i=0}^9 N^{50i}X_i(I),
\]
with \(c_0\) a small fixed inverse power of four. Use the plus
stopping rule on \(G\) at the same \(L=L_I\) as in the ordinary
call, at each tolerance \(\theta_i\), to obtain \(J_i(I)\).
Round ceilings outwards in budgets. These are constant many
dyadic numbers of logarithmic bit length. In particular
\(L_I\in[\ell,C_\gamma\ell]\) for a fixed \(C_\gamma\).
The clipped minimizer of each reading gives a profile \(q_i\)
equal to one on \(I\), with
\[
       \mathcal E_G(q_i)\le16\theta_i/L_I,\qquad
       \|q_i\|_c^2\le16 X_i(I)^2/L_I .                            \tag{8}
\]
Conversely for any profile \(g\) pinned at the ends of \(A\),
of energy at most \(\theta_i/(4L_A)\), the stopping rule gives
\[
              X_i(A)\le C_\gamma'\sqrt{|A|}\,\|g\|_c .            \tag{9}
\]
This follows by inserting \(g\) in the plus formula, taking the
first sufficiently large power-of-two clock. The constants are
uniform also over the allowed choices of \(H,L\).

By the proof of the simultaneous profile lemma in `preprint/locality.tex`,
one can choose \(f_{A,i}\), one on \(A\), energy at most
\(\theta_i/(16C_\gamma |A|)\), such that for any disjoint family
\[
             \sup_v\sum_A f_{A,i}(v)^2\le C_\gamma'' N/\theta_i.   \tag{10}
\]
Indeed the support multiplier is \(O_\gamma(1/\theta_i)\)
and there are \(O(N)\) length classes. Equations (9)-(10) already
imply \(\sum_I\Phi(I)=\widetilde O(\sqrt{Wd})\) over any disjoint
family in the main recursion.

**Contraction.** Let \(A\) be disjoint true intervals inside \(I\)
with \(\sum_A |A|\le (\zeta/\eta)\ell\). Take \(j=\min(i+1,9)\)
and use \(g=q_j f_{A,i}\) in (9). It pins the ends and the
product-energy bound is sufficient: \(2\mathcal E(q_j)\le
32N^{10}\theta_i/\ell\le\theta_i/(8C_\gamma |A|)\) for large
\(n\). Then Cauchy-Schwarz, (8) and (10) give
\[
    \sum_A X_i(A)\ \le\
        C\sqrt{\zeta N/(\eta\theta_i)}\,X_j(I).                   \tag{11}
\]
At \(i<9\) the factor is at most \(O(N^{29.5})\), absorbed
by the next weight \(N^{50}\). At \(i=9\) it is
\(O(N^{-15.5})\), since that tolerance is constant. Thus
\[
                  \sum_A\Phi(A)\le N^{-14}\Phi(I)                \tag{12}
\]
for all sufficiently large \(n\). Merely applying the fine
profile overlap at every generation would not give contraction.

**Ordinary work.** For any balanced true recursion within \(I\)
on one fixed \(D\) (ignoring its nested backup invocations and the
ten-clock calibrations), the entire ordinary cost is at most
\(N^{C_1}\Phi(I)\) for a fixed \(C_1\). Take \(q_0\) from \(I\)
and multiply it by simultaneous profiles at tolerance
\(\vartheta=c_0 N^{-80}\) for the child ordinary probes and
scale searches. Here \(\theta_0/\vartheta=N^{-10}\), so even
at \(|A|=\ell\) the product energy suffices. The analogues of
(8)-(11) with total length \(\ell\) now need only polynomial
losses in \(N\). There are \(O(N)\) depths and all measurement
overheads per clock, including setup and gate synthesis, are
polynomial in \(N\). Computing the ten clocks at a node \(A\)
costs at most \(N^{C_1}\Phi(A)\) after increasing \(C_1\).
These statements include polylogarithmic controller work and
the cost of scanning the current deleted-edge list.

**Local caps.** At an abstention on \(I\), give each of its
\(O(N)\) backups a budget of \(N^{C_2}\Phi(I)\) ticks for
\(C_2>C_1+2\). Truncate only the affected backup on exhaustion.
We prove sufficiency on true backups with deficit at most
\(\zeta\ell\) by induction on \(\ell\). In their main recursion,
at each depth the disjoint abstaining intervals \(A\) have
\(\delta_A\ge\eta |A|\), hence total length at most
\(\zeta\ell/\eta\) by superadditivity. Each is strictly shorter
than \(\ell\). The inductive hypothesis validates each required
true backup there; arbitrary backups are capped. This argument
also applies to a partial trajectory before any failure.
By (12) the total cost of the ten-clock calibrations and of
**all** backup attempts there is bounded over \(O(N)\) depths by
\[
        O(N)\,N^{-14}\bigl(N^{C_1}+O(N)N^{C_2}\bigr)\Phi(I)
                     =o(N^{C_2}\Phi(I)).
\]
The ordinary cost fits by the preceding paragraph. Thus the local
cap cannot prevent a required true backup returning \(I\).
The base case follows from the same argument with no abstention.
Use conceptual ticks excluding timer updates throughout; one
global step count and a stack of saved deadlines suffice to enforce
all caps, comparing against the earliest active deadline. The
additional per-tick bit cost is polylogarithmic, paid once globally.

## Printing, space and confidence

Write \(s\) once and run the main recursion on \(G\), omitting the
starting vertex of each part. Every main split is genuine and
balanced on the good event, so the stream equals \(P\).
At each main depth the ordinary work and summed \(\Phi\) are
\(\widetilde O(\sqrt{Wd})\) by (9)-(10) and the simultaneous
profile bound. All backup costs are charged to their local caps.
There are logarithmically many main depths.

The two sample tables of size \(O(\log n)\) are only working
tables. Before any backup descent the first table has been
discarded and the fresh contenders are processed one at a time.
Suspend just a constant number of labels, lengths, clocks, scores,
deadline and verification registers per frame. Keep the deleted
edges on the same stack. A true nested backup has a light root
and hence cannot immediately launch another backup before a
balanced split. Thus active depth, including equal-length backup
steps, is \(O(\log n)\). Limit all computations to this depth;
a nested backup losing its own promise can fail without invalidating
its caller. Use \(O(\log^2 n)\) classical bits and reuse \(O(\log n)\)
qubits. Impose polynomial scale and loop ceilings and an overall
hard time cap \(\widetilde O(\sqrt{MK})\), including timer costs.
Statistical, proposal and amplification bounds apply conditionally
on the preceding calls with the true promise. Invalid calls are
allowed to return arbitrary **validated** walks within their caps,
or fail; such calls never have access to the actual output.
A union bound over the polynomially many actual calls proves
the joint guarantee.
