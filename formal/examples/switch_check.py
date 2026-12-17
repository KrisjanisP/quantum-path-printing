"""Finite examples only: verify the equal-length switch on labelled lists.

The three rows are connector B, left arm L and right arm R. The two
coordinates exchange roles on inversion. This checks no graph or query law.
"""

from collections import Counter


def edges(path):
    return {frozenset(pair) for pair in zip(path, path[1:])}


def split(path, lengths):
    assert sum(lengths) == len(path) and min(lengths) > 0
    result = []
    start = 0
    for length in lengths:
        result.append(path[start:start + length])
        start += length
    return result


def transform(paths, n, e, i, j):
    b, l, r = paths
    bp = split(b, [n-i-j, n+j, n+i-j, n+j+e])
    lp = split(l, [n-i-j, n+i-j, n-i+j, n+i+j+e])
    rp = split(r, [n+i+e, n-i+j, n+i, n-i-j])
    pieces = [
        [lp[0], rp[2], lp[2], rp[0][::-1]],
        [bp[0], rp[1], bp[2], lp[3]],
        [bp[3][::-1], lp[1], bp[1], rp[3]],
    ]
    return tuple(sum(p, []) for p in pieces), (bp, lp, rp), pieces


count = 0
max_removed = max_inserted = 0
try:
    for m in range(1, 11):
        n = 3*m
        for e in range(12):
            size = 4*n+e
            paths = tuple([(kind, x) for x in range(size)] for kind in "BLR")
            original_edges = set().union(*(edges(p) for p in paths))
            removed_counts, inserted_counts = Counter(), Counter()
            for i in range(m):
                for j in range(m):
                    context = (m, e, i, j)
                    out, old_pieces, new_pieces = transform(paths, n, e, i, j)
                    assert all(len(p) == size for p in out), ("length", context)
                    assert transform(out, n, e, j, i)[0] == paths, ("inverse", context)
                    assert [(p[0], p[-1]) for p in out] == [
                        (paths[1][0], paths[2][0]),
                        (paths[0][0], paths[1][-1]),
                        (paths[0][-1], paths[2][-1]),
                    ], ("endpoints", context)
                    removed = {frozenset((a[-1], b[0])) for ps in old_pieces
                               for a, b in zip(ps, ps[1:])}
                    inserted = {frozenset((a[-1], b[0])) for ps in new_pieces
                                for a, b in zip(ps, ps[1:])}
                    new_edges = set().union(*(edges(p) for p in out))
                    assert len(removed) == len(inserted) == 9, ("seams", context)
                    assert original_edges - new_edges == removed, ("removed", context)
                    assert new_edges - original_edges == inserted, ("inserted", context)
                    for k, ps in enumerate(new_pieces):
                        for a, b in zip(ps, ps[1:]):
                            types = {a[-1][0], b[0][0]}
                            assert (types == {"L", "R"} if k == 0 else
                                    "B" in types and len(types) == 2), ("types", context, k)
                    removed_counts.update(removed)
                    inserted_counts.update(inserted)
                    count += 1
            mr = max(removed_counts.values())
            mi = max(inserted_counts.values())
            max_removed, max_inserted = max(max_removed, mr), max(max_inserted, mi)
            assert mr <= 9*m, ("removed multiplicity", m, e, mr)
            assert mi <= 9, ("inserted multiplicity", m, e, mi)
except AssertionError as exc:
    print("first counterexample:", exc, "completed:", count)
    raise
print(f"passed: {count} cases; max removed multiplicity: {max_removed}; "
      f"max inserted multiplicity: {max_inserted}")
