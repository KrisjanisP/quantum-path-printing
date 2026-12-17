#!/usr/bin/env python3
"""Exact nonvacuous P6 threshold probes on an explicit graph family."""
import hashlib
import json
import platform
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

from strict_experiment import inverse, resistance

ROOT = Path(__file__).resolve().parents[1]


def family(length):
    # Square 0-1-2-3-0; 2 is the common start of two disjoint routes.
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    terminal = 4
    n = 5
    def route(size):
        nonlocal n
        start = 2; ids = []
        for _ in range(size-1):
            ids.append(len(edges)); edges.append((start, n)); start = n; n += 1
        ids.append(len(edges)); edges.append((start, terminal))
        return ids
    short = route(length); long = route(length+1)
    return n, edges, 0, terminal, list(range(4)), short, long


def distances(n, edges, start, deleted=None):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if i != deleted:
            adj[u].append(v); adj[v].append(u)
    d = {start: 0}; queue = [start]
    for u in queue:
        for v in adj[u]:
            if v not in d:
                d[v] = d[u]+1; queue.append(v)
    return d


def run():
    counts = Counter(); failures = []; cases = []; min_slack = None
    for length in range(3, 25):
        n, edges, s, t, square, short, long = family(length)
        ds = distances(n, edges, s); dt = distances(n, edges, t); ell = ds[t]
        safe = {i for i, (u, v) in enumerate(edges)
                if ds[u]+1+dt[v] == ell or ds[v]+1+dt[u] == ell}
        compulsory = {i for i in safe if distances(n, edges, s, i).get(t, n+1) > ell}
        def check(name, ok, **ctx):
            counts['check_'+name] += 1
            if not ok: failures.append({'L': length, 'check': name, **ctx})
        check('edge_classification', safe == set(square+short) and compulsory == set(short),
              safe=sorted(safe), compulsory=sorted(compulsory))
        check('distance', ell == length+2, actual=ell)
        inv = inverse(n, edges)
        assert inv is not None
        base = resistance(inv, s, t); S = Q(ell)-base
        expected = 1+Q(length*length, 2*length+1)
        check('S_formula', S == expected, actual=str(S), expected=str(expected))
        def after(e):
            u,v = edges[e]
            den = 1-resistance(inv,u,v)
            assert den > 0  # all edges lie on a cycle
            drop = inv[s][u]-inv[s][v]-inv[t][u]+inv[t][v]
            return base+drop*drop/den
        safe_increments = [after(e)-base for e in square]
        unsafe_resistances = [after(f) for f in long]
        zetas = [max(Q(0),(Q(ell)-rf)/ell) for rf in unsafe_resistances]
        # Every unsafe edge is checked, not assumed symmetric.
        in_scope = all(z < S/(5*ell) for z in zetas)
        if in_scope:
            counts['in_scope_L'] += 1
            for e, increment in zip(square, safe_increments):
                for f, zeta in zip(long, zetas):
                    check('unsafe_precondition', zeta < S/(5*ell), edge=f, zeta=str(zeta))
                    slack = S-S/5-increment
                    check('strict_worst_zeta_exclusion', slack > 0,
                          safe_edge=e, unsafe_edge=f, increment=str(increment), slack=str(slack))
                    if slack > 0 and (min_slack is None or slack < min_slack): min_slack = slack
        else:
            counts['outside_scope_L'] += 1
            counts['outside_scope_pairs'] += len(square)*len(long)
        cases.append({'L':length, 'vertices':n, 'edges':len(edges), 'ell':ell,
                      'base_resistance':str(base), 'S':str(S), 'expected_S':str(expected),
                      'safe_increments':list(map(str,safe_increments)),
                      'unsafe_resistances':list(map(str,unsafe_resistances)),
                      'zeta_min':list(map(str,zetas)), 'zeta_upper_exclusive':str(S/(5*ell)),
                      'in_scope':in_scope, 'pairs_checked':len(square)*len(long) if in_scope else 0})
    return {'counts':dict(sorted(counts.items())), 'minimum_positive_slack':str(min_slack) if min_slack is not None else None,
            'cases':cases, 'failures':failures}


def main():
    result = run(); data = json.dumps(result,sort_keys=True,separators=(',',':')).encode()
    result.update({'status':'passed' if not result['failures'] else 'failures_found',
        'scope':'Explicit family L=3..24; exact rational finite checks, not a proof.',
        'rng':'none (deterministic)', 'python':platform.python_version(),
        'command':'python3 -B src/ties_threshold.py',
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'strict_dependency_sha256':hashlib.sha256((ROOT/'src/strict_experiment.py').read_bytes()).hexdigest(),
        'replay_sha256':hashlib.sha256(data).hexdigest(),
        'conventions':{'graph':'Simple unit-resistance square 0-1-2-3-0, followed at vertex 2 by internally disjoint paths of lengths L and L+1 to terminal 4; terminals 0 and 4.',
          'edge_classes':'All four square edges are optional safe, the L shorter-route edges compulsory, and the L+1 longer-route edges unsafe; independently checked by distances and deletions.',
          'resistance':'Exact reduced Laplacian inverse from strict_experiment; single-edge deletion via exact rank-one resistance identity.',
          'threshold':'zeta_min=max(0,(ell-R_after_unsafe)/ell); only L with every zeta_min < S/(5 ell) tested; compare each optional increment strictly to S-S/5.',
          'outside_scope':'Cases failing the strict threshold precondition are reported but not treated as failures.'}})
    (ROOT/'results/preprint/ties-threshold.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'source_sha256':result['source_sha256'],
        'replay_sha256':result['replay_sha256'],'counts':result['counts'],
        'minimum_positive_slack':result['minimum_positive_slack'],'failures':len(result['failures'])},indent=2))

if __name__ == '__main__': main()
