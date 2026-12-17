# Equal-length matrix switch

The Lean proof of `L/short-matrix-q` uses this alternative to the
two-gadget argument in `bounds.tex:152-296`. The integer cuts are in
[`BraidCut.lean`](../PathPrinting/BraidCut.lean); the query theorem is
in [`BraidLaw.lean`](../PathPrinting/BraidLaw.lean).

Use two complete trees with `2r` leaves apiece, indexed by `Bool × Fin r`.
One connecting chain B joins the two selected leaves. From each remaining
leaf hangs a separate arm. Use the same number `4N+e` of internal vertices
on the connector and on each arm. Pick one arm L on the left and one R on
the right, independently in the opposite half from the corresponding
selected leaf. Thus each has r options, and each former selected leaf is
an eligible inverse choice. Orient B left to right and both arms outward.

Use the rail graph with one even row. Its second track is a disconnected
path and stays fixed. The two heaps can be permuted independently: XOR the
leaf index with `r+j` for the chosen opposite-half index j, truncating the
mask at each shallower level. This preserves parents and fixes both roots.
Unselected arms follow their leaves. Work with every labelling that fixes
the terminal names, allowing repeated matrices. `L/braid-turn` shows that
the switch inverts on the full labellings. The old connector's left entrance
now starts an arm, so any two successful outputs differ (`L/braid-answer`).

Take `N=3m`, `0 ≤ i,j < m`, `m ≥ 1`, `0 ≤ e < 12`. Cut each of B, L and
R into four pieces, adding the following offsets to N. All pieces are
nonempty. The table gives vertex counts, with no sharing at a cut.

| List | First | Second | Third | Fourth |
|---|---:|---:|---:|---:|
| B | `-i-j` | `j` | `i-j` | `j+e` |
| L | `-i-j` | `i-j` | `-i+j` | `i+j+e` |
| R | `i+e` | `-i+j` | `i` | `-i-j` |

Make the selected arm leaves into the new connecting leaves. Their new
connector and the arms at the old connecting leaves are

```
B' = L1 R3 L3 reverse(R1)
L' = B1 R2 B3 L4
R' = reverse(B4) L2 B2 R4
```

Each list has the same length as before. In the new lists use parameters
`j,i` in that order. Their piece lengths are the lengths in the table
with i and j exchanged, so this recovers the old lists. The links to
the four leaves stay fixed. Only the nine interior seams can change.

For counting, write P,Q,S for the three cut positions of B, U,V,W for
those of L, and X,Y,Z for those of R. After subtracting the constant
parts the forms in `(i,j)` are

```
P=(-1,-1)  Q=(-1, 0)  S=( 0,-1)
U=(-1,-1)  V=( 0,-2)  W=(-1,-1)
X=( 1, 0)  Y=( 0, 1)  Z=( 1, 1)
```

Each old cut fixes at least one coordinate given the other. The new
seams use the following pairs of old cuts (with known offsets for the
first or last element of a piece):

```
B': (U,Y) (Z,V) (W,X)
L': (P,X) (Y,Q) (S,W)
R': (S,U) (V,P) (Q,Z)
```

Each pair determines both coordinates. B' seams also identify both arm
choices; L' and R' seams each identify one. For `r²m²` choices, the
multiplicity bounds at a fixed ordered address and one named seam are:

| Address role | Multiplicity at most | Fee |
|---|---:|---:|
| Removed B | `r²m` | `1` |
| Removed arm | `rm` | `r` |
| Inserted B | `1` | `r²m` |
| Inserted arm | `r` | `rm` |

Each row costs at most `r²m` per seam. Adding both orientations and
both roles for nine seams costs at most `36r²m` (`L/braid-fees`).
For a changed bit the removal and inverse insertion have product
at least `r²m` (`L/braid-changed`). Hence `L/tariff` gives
`r²m²√(r²m) ≤ 36T · 36r²m`, or `rm√m ≤ 1296T`. Using the exact
distance `K=2h+q+2` with `2r=2^h`, `q+1=12m+e`, the construction
fits and has `n ≤ 768rm`, `K ≤ 48m`. This gives `n√K ≤ 6967296T`.

`python3 -B examples/switch_check.py` checks all 4,620 cases for
`1 ≤ m ≤ 10` and `0 ≤ e < 12`. It checks piece lengths, exact inversion,
fixed endpoints, changed edges and the two arm roles on three fixed
labelled lists. The largest removal and insertion multiplicities in
these cases were 10 and 1, respectively. It does not check the query law.
