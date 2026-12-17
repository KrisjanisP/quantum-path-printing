# One electrical promise suffices

The two promises in Wesołowski and Piddock v3, Lemma 10, can be
replaced by a count on the same intervals. Here are the details
for unit resistances. The argument does not require the path to
be given, or use the algorithm to establish a property of the input.

## Statement

Fix a nonempty simple path \(P\). For each nonempty interval \(I=P[x,y]\)
of length \(\ell\), put \(R=R_G(x,y)\) and mark an edge \(e\) if
\[
                R_{G-e}(x,y)>(1+\alpha)\ell .
\]
Disconnection counts as infinity. Marked edges must be in \(I\).
Suppose the number \(m_I\) of marked edges is at least \(\beta R\)
for every interval, where \(0<\alpha,\beta\le1\).

**P2.** On every interval we have
\[
 \frac{\ell}{R}\le 1+\frac{2(1+\beta)}{\alpha\beta},
 \qquad
 \sum_{\text{marked }e}\frac{F_e^2}{R}
        \ge\beta\left(\frac{\alpha}{1+\alpha}\right)^2 ,
\]
where \(F\) is the electrical unit flow from \(x\) to \(y\).
Conversely, electrical mass at least \(\beta\) implies the count,
since \(|F_e|\le1\) by noncancelling flow decomposition.
The count also implies \(P\) is the unique shortest route between
its ends. Consequently the theorem of [C9o](C-FLOW-PATH.md)
applies with its two electrical hypotheses replaced by the count
alone or the sampling hypothesis alone, keeping the oracle, terminal
and known-constant conventions of that statement.
For fixed constants the count is equivalent, up to changing them,
to a positive fraction of the interval's **length** being marked.

## Proof

**A single mark.** If the deletion disconnects the terminals, the
edge carries one unit. Otherwise let \(h\) denote unit voltage for
the deleted graph, with values one and zero at \(x,y\), respectively.
For the original electrical current \(F=\nabla u\), with \(u(x)-u(y)=R\),
summation by parts first in the original network and then in the
deleted network gives
\[
    1=\sum_f F_f\nabla h(f)
      =F_e\nabla h(e)+R/R_{G-e}(x,y).
\]
Thus \(|F_e|\ge\alpha/(1+\alpha)\), since \(R\le\ell\) and
\(|\nabla h(e)|\le1\). This proves the mass bound.

**A worst interval.** Choose an interval maximizing \(s=\ell/R\),
and write \(m=m_I\). Eliminate all vertices of its component
outside \(I\) by minimizing Dirichlet energy at prescribed path
values. Each elimination of a star of conductances \(a_i\) adds
links \(a_i a_j/\sum a_i\) between its neighbors. The reduced graph
is the original unit path plus nonnegative additional links.
Removing a path edge commutes with the elimination.

For each marked edge, the additional links crossing its path cut
have total conductance at most \(1/(\alpha\ell)\). Indeed if that
total is \(c>0\), after deleting the edge send one unit across these
links in proportion to their conductances, using the original path
to reach and leave the links. Each surviving path edge carries at
most one unit. The resulting energy is at most \(\ell-1+1/c\);
apply the deletion inequality.

**Keeping the gaps.** Between and outside the marked edges lie
\(m+1\) consecutive gaps of lengths \(l_j\), possibly zero. Let
\(r_j\) be the original effective resistance between the ends of
gap \(j\), zero for a singleton. On that gap prescribe the values of
its unit-current potential in the full reduced graph, with its left
end high. Translate these restrictions to drop by one across each
marked edge, from left to right. Each gap lies in its own voltage
range of width \(r_j\), by the maximum principle. The total drop is
\[
           S=m+\sum_j r_j\ \ge\ m+(\ell-m)/s
             =R+m(1-1/s).
\]
The marked edges use energy \(m\). All edges and links internal to
gap \(j\) use at most \(r_j\), the energy of its full potential.
For a link crossing from gap \(i\) to gap \(j>i\), bound its squared
drop by
\[
               S\left(j-i+\sum_{k=i}^j r_k\right).
\]
Summed with conductance weights, each of the \(m\) unit drops is
charged by links crossing its cut. Each gap drop is charged by
links crossing at least one of its at most two adjacent marked cuts.
The extra energy is therefore at most \(2S^2/(\alpha\ell)\).
The variational characterization at drop \(S\) gives
\[
 \frac1R\le\frac1S+\frac{2}{\alpha\ell},
 \qquad
 1\le\frac{1}{1+\beta(1-1/s)}+\frac{2}{\alpha s}.
\]
Rearrange to get \(\beta(s-1)\le 2(1+\beta)/\alpha\), as claimed.

Finally a distinct simple route of at most the length of \(P\)
would have a detour between two vertices of \(P\), internally
disjoint from \(P\), of length at most their separation. Indeed
split it at the vertices of \(P\) that it visits and sum absolute
index differences. On the replaced interval no edge could be
marked, a contradiction. This also handles routes visiting common
vertices out of order.

## P2b. Structural conclusion even without a margin

The same hypotheses with \(\alpha=0\) (strict deletion inequality)
imply \(s\le1+32(1+\beta)/\beta\), and each marked edge has
forward current above \(1/2\). This is a structural bound; it does
not make the deletion score gap in C9o positive by a uniform amount.
Wesołowski and Piddock v3, Lemma 5, already give the current
conclusion under the stronger all-edges hypothesis. The proof
below applies edge by edge.

Let \(D=h(u)-h(v)\) at a marked path edge \(e=uv\), where \(h\)
is unit voltage after deletion, and use constants on separated
components. The total variation on the surviving path edges is
at most \(\sqrt{(\ell-1)/R'}<1\), where \(R'=R_{G-e}(x,y)\).
Since their signed drops sum to \(1-D\), the total of their
backwards rises is less than \(D/2\), and \(D>0\). Every added
link crossing that cut drops at least \(D/2\). At the maximizing
interval with \(s\ge2\) the identity \(F_eD=1-R/R'\) gives
\(D\ge1/2\); thus the reduced crossing conductance is at most
\(16/\ell\) by the deleted voltage energy. Use this in the gap
argument instead of \(1/(\alpha\ell)\). If \(s<2\) there is
nothing to prove.

For the current claim the disconnected case is immediate. Otherwise
put \(F'\) equal to the deleted unit flow extended by zero on \(e\),
and \(T\) the unit path current. The differences \(F'-F,T-F\)
are circulations orthogonal to \(F\), and
\[
 \langle F'-F,T-F\rangle=(R'-R)-R'D
                       =(R'-R)(1-1/F_e).
\]
The first equality telescopes the new potential along the path,
omitting the missing edge. The two squared norms are \(R'-R\)
and \(\ell-R\). Cauchy-Schwarz now gives
\((1-1/F_e)^2\le(\ell-R)/(R'-R)<1\).

## Relation to the all-pairs question

For all-pairs Condition 1 in Section 6 of the same preprint, each
adjacent pair must have resistance greater than \(1/2\): its
alternate network has resistance greater than one. Thus \(m<2(n-1)\)
in a connected nontrivial simple graph, by summing
\(\sum_e b_e^\top L^+b_e=\operatorname{tr}(L^+L)=n-1\), where
\(b_e\) is the incidence vector of edge \(e\). This rules out
superlinear density. The printed big-O existence question admits
trees literally. These observations concern all pairs, whereas P2
uses only intervals of one path.
