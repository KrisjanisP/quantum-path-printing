# Ties under the deletion count

**P6 (working proof).** In [P5](P5-COUNT-STRICT.md) replace the
strict mark condition by
\[
       \#\{e\in I:R_{G-e}(x,y)\ge |I|\}\ge \beta R_G(x,y)
                     \quad (I=P[x,y]\ne\varnothing)
\]
on one unknown simple path. Count only edges on the given interval.
The output can be **any shortest path**. The success, sequential
time, hard cap and space bounds stay the same. In particular there
is no margin in the deletion test. A chain of equal-arc cycles
separated by bridges can have exponentially many optima.

## What survives at equality

The detour argument in `preprint/deletion.tex` rules out a strictly
shorter route. For a mark, the forward current is at least \(1/2\):
if deletion leaves a finite resistance \(r'\ge\ell\), then
\(r'>r\), since \(r=\ell\) would make the path flow the unique
minimizer and deleting a used edge would strictly raise the energy.
The Cauchy-Schwarz bound of P5 now gives
\((1-1/F_e)^2\le1\). If the edge disconnects the terminals its
current is one. The marked-cut proof in `preprint/deletion.tex`
still gives the same \(\gamma,\mu\) with \(r\ge\gamma\ell\) and
at least \(\mu\ell\) marks. On the worst interval it only uses
\(r\le\ell/2\) and \(r'\ge\ell\). The total variation on the
surviving edges is strictly below one even for \(r'=\ell\).

Call a path a witness in \(D\) if it is shortest and every
nonempty interval has the length-fraction mark guarantee with
this fixed \(\mu\) in \(D\). The original \(P\) is a witness in
\(G\). A true call has terminals \(x,y\), graph \(D\subseteq G\)
and some witness \(I\) that lies on a shortest \(s,t\) path of
the **original** graph. A deletion away from \(I\) preserves the
witness. No knowledge of it is required.

## An equal-length detour is a wire

Let \(W\) be a path internally disjoint from a witness, replacing
a segment from \(a\) to \(b\) by a different path of equal length
\(h\). Take a mark \(k\) on that segment. In \(D-k\),
\(R(a,b)=h\), because \(W\) survives. Sending one unit along
\(W\) is optimal. Every edge of \(W\) must be a bridge in \(D-k\):
the optimal flow is a gradient, zero off \(W\), and the vertices
of \(W\) all have distinct potentials. Thus no component after
removing all edges of \(W\) in \(D-k\) meets two of its vertices.
Every witness vertex can still reach \(a\) or \(b\) along the
witness without using \(k\). Restoring \(k\) only joins the
components at \(a,b\). Hence interiors of \(W\) have only
single-vertex attachments in \(D\); call this a wire. Deleting
any edge of the wire leaves its two remaining arms made of
bridges, ending at \(a,b\) respectively.

## Resistance along all optima in the original graph

Every shortest path \(Q\) in \(G\) visits the vertices it shares
with \(P\) at their indices on \(P\), since these indices are
distances from \(s\). Its new segments are equal-length wires
by the preceding argument in \(G\). Thus the same lower bound
\(R_G(u,v)\ge\gamma|Q[u,v]|\) holds for every pair on \(Q\).
To verify this, ignore single-vertex attachments, which carry
no current. For \(u\) at fraction \(t\) of an \(a,b\) wire of
length \(h\) and \(v\) on \(Q\) outside its interior (or an
endpoint on \(P\)), the attachments can be ignored: a simple
terminal path cannot enter an attached component and return to
its only point of contact. For these pairs
\[
 R_G(u,v)=(1-t)R_G(a,v)+tR_G(b,v)
                +t(1-t)(h-R_G(a,b)).
\]
Indeed send fractions \(1-t,t\) from \(u\) to \(a,b\) along
the wire. This flow has energy \(t(1-t)h\) and is orthogonal
to every flow constant along the wire. Add the weighted sum of
the electrical flows from \(a,b\) to \(v\). The sum is a
gradient (the first flow is a tent with zero endpoint values).
Expand its energy. Applying this identity at each interior
endpoint on distinct wires reduces the bound to the linear
interpolation of path indices and the original bound along \(P\).
For two vertices of the same wire separated by \(k\) edges,
parallel reduction gives \(R_G(u,v)=k-k^2/(h+A)\) where \(A\)
is the resistance from \(a\) to \(b\) outside the wire. This is
at least \(kR_G(a,b)/h\). The same \(\gamma\) works throughout;
there is no loss per recursion level.

## Split rule

Use the procedure of P5 with the following changes. The fixed
witness \(I\) of a true call is used only in its analysis.
Call an edge **safe** when it belongs to at least one shortest
\(x,y\) path in \(D\); otherwise call it unsafe. The confidence
statements are conditional on preceding history as in P5.

* The light procedure needs no change: \(F_e\ge1/2\) and
  \(a_e\ge S\) on the marks suffice in (4)-(5) of P5. The final
  local test still rejects a non-witness edge on a true bracket
  because the bracket survives its deletion. Thus every accepted
  split is forward on \(I\). Abstention forces \(S\ge\eta\ell\).
* The fresh contender batch on abstention contains a central
  witness edge, since a score **strictly** below \(H/(H+\ell)\)
  still implies membership, and at or above that threshold the
  fresh admission rule accepts every sampled mark. All admitted contenders satisfy
  (7) of P5. Every safe edge can be oriented and balance-tested
  using the same measurements as in P5b: use any shortest path
  containing it in the proof. Concatenating that path with the
  outside parts of the original optimum gives another original
  optimum, so the resistance lower bound holds on its intervals.
  The orientation and position of a shortest-path edge are forced
  by distance from \(x\).
* Use the same tournament. If there are no unsafe contenders,
  any winner is safe. If an unsafe contender \(f\) occurs, every
  shortest path of \(D\) survives in \(D-f\) with resistance at
  least \((1-\zeta)\ell\). For any two of them \(Q,Q'\), sending
  half the unit along each costs
  \(\ell-|E(Q)\mathbin\triangle E(Q')|/4\), since shared edges
  have the same orientation. The symmetric difference has at
  most \(4\zeta\ell\) edges. Every edge of it lies on a cycle of
  at most this length by even degrees. Deleting such an edge
  raises resistance by at most \(4\zeta\ell\), by the circulation
  formula and the surviving route around the cycle. This is
  smaller than \((\eta-\zeta)\ell\), the minimum increment for
  an admitted edge. Therefore **every safe contender is then
  compulsory** on all shortest paths. When comparing a safe
  contender to an unsafe one, the backup avoiding the unsafe
  contender is a true call of deficit at most \(\zeta\ell\).
  It returns a shortest path under the induction in P5c. Every
  shortest validated backup contains the safe edge and omits the
  unsafe one, which preserves the tournament invariant.
* **Delete the winning edge in both children**, for light and
  heavy splits alike. If the edge is on the witness, use the
  two surviving witness pieces. Otherwise use a shortest path
  containing it and take the single new wire \(W\) through this
  edge, between consecutive intersections with the witness.
  Replace just this segment of the witness. Each child consists
  of a surviving witness piece and perhaps an arm of \(W\).
  Every arm edge is now a bridge. For a mixed interval of \(p\)
  old edges and \(q\) arm edges, each old mark still qualifies:
  deleting it gives resistance at least \(p+q\) because the
  arm is in series. All \(q\) arm edges qualify too. This gives
  at least \(\mu p+q\ge\mu(p+q)\) marks with **no** loss.
  Either child, including an empty one, lies on an original
  optimum. The algorithm knows only the split, not the wire.

## Costs

For the main recursion of any one invocation, including a backup,
every partial execution with correct splits extends to one
shortest walk for its root: concatenate the chosen edges and the
current witnesses at the unfinished leaves. The length telescopes
and equals the original distance, so it is simple. Completed
pieces of that invocation are kept; simulated outputs of nested
backups are not part of this walk. Extend it to an original
optimum. At each depth the disjoint-interval profile estimate
now applies to **that** optimum, even if it is random. The profile
bound is deterministic and uniform over all such choices.

The clipped parent profile in P5c is one on the whole original
graph ball and hence on all replacement paths. The deficit in a
descendant's filtered graph can only be smaller than its deficit
in the invocation's starting graph. Apply superadditivity to the
completed path in that starting graph. The total length of
abstentions per depth in a true light backup is consequently
still at most \((\zeta/\eta)\ell\), and the contraction and
first-timeout argument of P5c apply unchanged. Each split now
adds one filtered edge stored in its own frame. Filters still
have length \(O(\log n)\). Limit depth per branch, discarding
only the speculative call that exceeded the limit. The P5 bounds
follow.
