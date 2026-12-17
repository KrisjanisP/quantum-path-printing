#!/usr/bin/env python3
"""Exhaustive small length probes of the two-copy exact-distance switch law."""
import hashlib
import itertools
import json
import platform
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def switch(state, cuts):
    B, L, R = state
    b, l, r = cuts
    bl, br = B[:b], tuple(reversed(B[b:]))
    l1, l2, r1, r2 = L[:l], L[l:], R[:r], R[r:]
    return (l1 + tuple(reversed(r1)), bl + l2, br + r2), (l, b, len(br))


def edges(state, copy, switched=False):
    B, L, R = state
    a, b, c, d = (f'{copy}:{x}' for x in ('bl', 'br', 'al', 'ar'))
    if switched:
        a, b, c, d = c, d, a, b
    def chain(vertices):
        return {tuple(sorted(e)) for e in zip(vertices, vertices[1:])}
    return (chain((a,) + B + (b,)) | chain((c,) + L) | chain((d,) + R))


def run():
    results = {}
    for q in (1, 2):
        Q = q + 1
        full = range(2*q, 4*q+1)
        short = range(q, 2*q+1)
        arms = [x for x in itertools.product(short, repeat=4) if sum(x) == 6*q]
        proposals = list(itertools.product(short, short))
        proposal_count = len(proposals)*len(arms)
        single = [Counter(a[i] for a in arms) for i in range(4)]
        pairs = [Counter((a[i], a[j]) for a in arms)
                 for i in range(4) for j in range(i+1, 4)]
        max_single = max(Fraction(v, len(arms)) for c in single for v in c.values())
        max_pair = max(Fraction(v, len(arms)) for c in pairs for v in c.values())
        # Independence is false under the sum constraint; retain safe constant-factor bounds.
        assert max_single <= Fraction(2, Q) and max_pair <= Fraction(2, Q*Q)
        inputs = accepted = 0
        for B1 in full:
            B2 = 6*q-B1
            for lengths in itertools.product(full, repeat=4):
                inputs += 1
                Bs = (B1, B2)
                states = []
                for i in range(2):
                    # Canonical disjoint labels represent every list-length pattern.
                    sizes = (Bs[i], lengths[2*i], lengths[2*i+1])
                    states.append(tuple(tuple(f'{i}:{j}:{k}' for k in range(n))
                                        for j, n in enumerate(sizes)))
                for (b1, b2), a in itertools.product(proposals, arms):
                    cuts = ((b1, a[0], a[1]), (b2, a[2], a[3]))
                    if any(not q <= len(states[i][j])-cuts[i][j] <= 2*q
                           for i in range(2) for j in range(3)):
                        continue
                    accepted += 1
                    switched = [switch(states[i], cuts[i]) for i in range(2)]
                    for i, (new, inverse_cuts) in enumerate(switched):
                        assert switch(new, inverse_cuts) == (states[i], cuts[i])
                        assert all(2*q <= len(x) <= 4*q for x in new)
                        assert sorted(sum(states[i], ())) == sorted(sum(new, ()))
                    old_edges = set().union(*(edges(states[i], i) for i in range(2)))
                    new_edges = set().union(*(edges(switched[i][0], i, True) for i in range(2)))
                    assert len(old_edges - new_edges) == len(new_edges - old_edges) == 6
                    assert sum(len(s[0]) for s in states) == sum(len(s[0][0]) for s in switched) == 6*q
                    assert sum(len(x) for s in states for x in s) == sum(len(x) for s, _ in switched for x in s)
                    assert sum(c[1]+c[2] for c in cuts) == 6*q
                    assert sum(c[1]+c[2] for _, c in switched) == 6*q
        total = inputs * proposal_count
        results[str(q)] = {'inputs': inputs, 'proposals_per_input': proposal_count,
            'draws': total, 'accepted': accepted, 'acceptance': str(Fraction(accepted, total)),
            'max_arm_single_marginal': str(max_single), 'max_arm_pair_marginal': str(max_pair),
            'single_bound': str(Fraction(2, Q)), 'pair_bound': str(Fraction(2, Q*Q))}
    return results


def main():
    result = run()
    data = json.dumps(result, sort_keys=True, separators=(',', ':')).encode()
    output = {'status': 'passed', 'results': result,
        'command': 'python3 -B src/switch_experiment.py', 'python': platform.python_version(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'replay_sha256': hashlib.sha256(data).hexdigest(),
        'conventions': {'law': 'Uniform bridge pairs with sum 6q, independent uniform arm lengths; independent bridge cuts and uniform four arm cuts with sum 6q. Condition on all complements.',
          'symmetry': 'Involution checked on canonical disjoint vertex lists, including inverse cut coordinates and both global sum constraints. Every decorated sample has equal weight because the occupied label count and all selection ranges are preserved.',
          'marginals': 'Before complement acceptance, bridge cuts are independent uniform; arm-cut single and pair probabilities are bounded by 2/(q+1) and 2/(q+1)^2, not necessarily the independent uniform bounds.',
          'route': 'Two copies in series with fixed equal-length intervening tree paths: route lengths agree because the sum of bridge vertex counts stays 6q.',
          'limitations': 'Exhaustive only for q=1,2 by lengths with one canonical labeling; no enumeration of all label injections or arm selections, no asymptotic proof, quantum simulation, or complexity test.'}}
    (ROOT/'results/preprint/switches.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(output, indent=2))


if __name__ == '__main__': main()
