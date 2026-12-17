# Short separators that are easy to miss one edge at a time

**P7 (working proof).** With `preprint/intro.tex` conventions,
assume fixed maximum degree \(\Delta\), including for matrices
and slots with holes. For known constants \(b\ge1\) integral
and \(0<\alpha\le1\), let one unknown shortest path \(P\) of
length \(d\) satisfy
\[
        R_{G-B_b(p)}(s,t)\ge (1+\alpha)d \qquad(p\in P),
\]
where balls are closed in the original graph and removing a
terminal gives infinite resistance. Print any shortest path
in order in \(\widetilde O(\sqrt{Wd})\) sequential time, with
\(O(\log n)\) qubits, \(O(\log^2 n)\) classical bits, the
same joint probability and the same hard time cap as Theorem 1.
In particular all terminal paths might meet every such ball.
This covers the long ladder, outside both previous promises,
as well as strips with constant width and connected, bounded
diameter cross-sections. Long low-conductance bypasses are allowed.

The idea is to recover small separators, not to decide which
vertex of one separator an optimum uses before solving the
two sides. We solve the distances between two sets of vertices
simultaneously. This avoids multiplying the number of recursive
searches by the number of vertex pairs.

## Resistance and the supply of good samples

Index the hidden shortest path by \(p_0,\dots,p_d\). Let
\(r_0=2b+1,\ T=2r_0\). A boundary is a nonempty constant-size
set \(X\) lying within \(T\) of some \(p_i\); only the proof
tracks \(i\). Initially the two boundaries are \(\{s\},\{t\}\).
Consider \(X,Y\) assigned to \(i<j\), \(\ell=j-i\), and any
representatives \(x,y\). Let \(C_k=B_b(p_k)\) for
\(i+\ell/3\le k\le j-\ell/3\). For all sufficiently large
\(\ell\), no such \(C_k\) meets the prefix up through \(p_i\),
the suffix from \(p_j\), or length-\(\le T\) connectors to \(x,y\).
This follows from the geodesic property. The triangle inequality
in \(G-C_k\) therefore gives
\[
        R_{G-C_k}(x,y)\ge\ell+\alpha d-2T
                                  \ge(1+\alpha/2)\ell.             \tag{1}
\]
This includes disconnection. Always \(R(x,y)\le\ell+2T\).

Let \(F\) be the electrical unit flow from \(x\) to \(y\).
Decompose it into paths oriented with the flow. If the total
weight avoiding \(C_k\) is \(q_k>0\), that subflow has energy
at least \(q_k^2 R_{G-C_k}(x,y)\), and at most \(R(x,y)\)
by sign consistency. For \(2T\le\alpha\ell/4\) this gives
\[
       1-q_k\ \ge\
       1-\sqrt{(1+\alpha/4)/(1+\alpha/2)}=:\nu>0 .
\]
The same holds if \(q_k=0\). Thus the sum of absolute currents
on the edges incident to \(C_k\) is at least \(\nu\). There
are at most \(M_0=(\Delta+1)^{b+2}\) such edges. Their total
squared current is at least \(\nu^2/M_0\). Use centers spaced
\(g=2b+3\) positions apart: their incident edge sets are disjoint.
For example, for
\(\ell\ge \ell_0=\lceil100(g+T)/\alpha\rceil\) there are at
least \(\ell/(8g)\) centers. Their union has squared current
at least \(\gamma\ell\) for any inverse power of two
\[
      0<\gamma\le\min\{\nu^2/(8gM_0),\,1/(\Delta\ell_0)\}.
\]
In particular \(R(x,y)\ge\gamma\ell\). With the \(p_i,p_j\)
themselves, the resistance bound holds at every length since
a unit crossing the first vertex costs at least \(1/\Delta\).
Thus we may use the simultaneous profiles along \(P\).

## Finding a middle set

Find scale \(h\) by the original measurement and take
\(H=4h/\gamma\) on the representatives. If \(x=y\) use the
base case. Otherwise \(H\le16(\ell+2T+1)/\gamma\) and for
\(\ell\ge\ell_0\), \(H\ge\ell\). Take
\(\lambda=\gamma^2/2^{12}\) and fix a constant
\[
   \ell_1 \ge \max\{4\ell_0,100(T+1)/\lambda,100(T+1)/\alpha\}.
\]
If \(H\le H_0\), the next power of two at least
\(64(\ell_1+2T+1)/\gamma\), use the base case. Then
\(\ell\le H_0\), also for equal representatives. Otherwise
\(\ell\ge\ell_1,\ \ell\le H\le32\ell/\gamma\).

Calibrate once at \(16H\) on \(x,y\) for sufficiently small
fixed reading and sampling error \(\epsilon\). Take
\(O(\log n)\) fresh samples at \(H\). On each valid edge
choose either endpoint \(z\). Retain it if both measured signals
\(H/(H+R(x,z))\), \(H/(H+R(y,z))\) are at most
\(1/(1+2\lambda)\). Use exact signal one for equal terminals.
Any point within graph distance \(\lambda H\) of either endpoint
is rejected: then it lies inside the calibrated ball of \(x\),
and the error may be taken less than \(\lambda/8\). Probes at
arbitrarily distant vertices use the same clock and need not be
accurate. For every retained point try to enumerate
\(Z=B_{r_0}(z)\) and measure the deletion score
\[
                 H/(H+R_{G-Z}(x,y)).
\]
Choose the successfully processed set with the lowest score;
abort on exhaustion.

With constant probability on each draw the edge is incident
to one of the selected \(C_k\). Indeed its set probability is
at least \(\gamma\ell H/(H+\ell+2T)^2-\epsilon\), bounded
below for small enough \(\epsilon\). Either endpoint is within
\(b+1\) of \(p_k\). It passes the balance tests because (1)
and the flow argument applied to the two shorter intervals give
\(R(x,z),R(y,z)\ge\gamma\ell/3>4\lambda H\).
Its set \(Z\) contains \(C_k\). Such a draw is processed
successfully with high confidence by the enumeration rule below.
All deletion scores use the fixed endpoints \(x,y\).
Since the gap of signals at \((1+\alpha/2)\ell\) and
\((1+\alpha/4)\ell\) is at least \(\alpha\gamma/1152\),
the selected set satisfies
\[
              R_{G-Z}(x,y)>(1+\alpha/4)\ell>\ell+6T.               \tag{2}
\]
Here and in the balance tests choose \(\epsilon\) smaller than
one fourth of the corresponding gaps. The score gap follows by
bounding the denominator by \(9H^2\).

The walk joining \(x\) to \(p_i\), following \(P\) to \(p_j\),
then reaching \(y\) has length at most \(\ell+2T\). By (2) it
meets \(Z\). Neither short connector can meet \(Z\) since
\(\dist(x,z),\dist(y,z)>\lambda H\). Thus \(p_k\in Z\) for some
\(i<k<j\). Every element of \(Z\) is within \(T\) of \(p_k\).
Moreover \(k-i,j-k\ge\lambda\ell/2\), by the same distances
and \(\ell\ge\ell_1\). This restores the boundary invariant.
Every shortest route between any \(x'\in X,y'\in Y\) meets
\(Z\) too. Otherwise the connections from \(x,y\) to \(x',y'\)
via their respective \(p_i,p_j\), of length at most \(2T\)
each, would give an avoiding walk of length at most \(\ell+6T\).

## Exact tables and cost

Compute the table of all original distances between \(X,Y\).
For a selected set \(Z\), recursively compute just two tables
\(X,Z\) and \(Z,Y\). For each pair minimize over \(v\in Z\)
the sum of the two entries. The triangle gives a lower bound
on every sum by the true distance, and the intersection property
gives equality for some \(v\). In the base case enumerate balls
to radius \(H_0+2T\) about the vertices of \(X\) by ordinary
breadth-first search. All sizes and numbers of labels per frame
are bounded constants depending only on the fixed parameters.

To print an individual pair, compute its table with singleton
boundaries (the analysis retains the indices). Save a minimizing
vertex at the top split, discard both tables, and print the two
resulting pairs with fresh searches. In a base case print a
shortest route from the local search. Omit repeated starting
vertices. No choice from an interior dry computation is replayed.
The lengths telescope and the final shortest walk is simple.

For general slots, enumerate the neighbors of \(v\) in
\(\widetilde O(\sqrt{c_v})\) time by Grover search with previously
found slots excluded. Try every possible remaining count
\(1,\dots,\Delta\), verifying the answer; repeat logarithmically
for absence with high confidence. For bounded counts one may use
the nearest Grover iteration count for each possible marked
fraction at most \(1/2\), and also direct sampling. A radius
bounded by a fixed constant costs a bounded number of such
enumerations. In a proposed ball search abort only the candidate
if any required \(c_v>J^2\), with \(J\) the calibrated clock
at \(16H\). No good draw is lost: all needed vertices are in
that ball about \(x\) and `preprint/locality.tex` gives
\(c_v\le16\theta J^2/(16H)\) there. In a base case no abort
is needed. Every explored vertex is then within a fixed constant
of \(p_i\).

Use the simultaneous interval profiles for the fixed \(P\)
with the ball multiplier \(U\) large enough for these constant
radii, terminals and scales, including \(16H\). On an interval
the ordinary cost, including even bad candidate attempts, is
\(\widetilde O(\sqrt{\ell m_I})\) where \(m_I\) is that profile's
mass. In a base case every enumerated \(c_v\le m_I\).
Within each level of the print recursion the assigned intervals
are disjoint. At a fixed depth of all table recursions issued
on that level the intervals are again disjoint. There are only
two logarithmic depth factors. The profile bound and Cauchy-Schwarz
give the claimed time. Enforce both depth bounds and the total
cap. Each recursion stack has logarithmic depth and a constant
number of words per frame. Sum the conditional failure bounds
for the polynomially many actual trials up to the first error.
