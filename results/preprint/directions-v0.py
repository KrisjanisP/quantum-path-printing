#!/usr/bin/env python3
"""Deterministic exact-oracle probes of the forest direction traversal, not a proof."""
import hashlib
import json
import platform
from collections import Counter, defaultdict, deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run():
    counts = Counter(); failures = []; examples = {}
    def check(name, condition, **context):
        counts['check_' + name] += 1
        if not condition:
            failures.append({'check': name, **context})

    # The route is a spine; the asymmetric bushes are genuine off-route vertices.
    for variant in range(12):
        length = 12
        edges = [(i, i+1) for i in range(length-1)]
        for anchor, size in [(0, 8 + variant % 4), (4, 3), (9, 1)]:
            for j in range(size):
                v = length + sum(s for a, s in [(0, 8 + variant % 4), (4, 3), (9, 1)] if a < anchor) + j
                edges.append((anchor if j % 3 == 0 else v-1, v))
        n = len(edges)+1
        capacities = [1 << ((v * 5 + variant * 3) % 4) for v in range(n)]
        # Force a large first piece and tiny later pieces in some instances.
        if variant % 2 == 0:
            capacities = [64 if v < length and v < 5 or v >= length and v < length+8+variant%4 else 1 for v in range(n)]
        adj = [[] for _ in range(n)]
        for e, (a, b) in enumerate(edges):
            adj[a].append((b,e)); adj[b].append((a,e))
        def component(start, mask):
            seen = {start}; q = [start]
            for u in q:
                for v, e in adj[u]:
                    if e not in mask and v not in seen:
                        seen.add(v); q.append(v)
            return frozenset(seen)
        def path(a, b, mask=frozenset()):
            prev = {a: None}; q = deque([a])
            while q and b not in prev:
                u = q.popleft()
                for v, e in adj[u]:
                    if e not in mask and v not in prev:
                        prev[v] = (u,e); q.append(v)
            if b not in prev: return None
            vs = [b]; es = []
            while vs[-1] != a:
                u,e = prev[vs[-1]]; vs.append(u); es.append(e)
            return list(reversed(vs)), list(reversed(es))
        def volume(S): return sum(capacities[v] for v in S)
        # Global nested masks, with an intentionally repeated level and final singletons.
        cuts = [set(), {4, 7, 9}, {4, 7, 9}, {1, 4, 6, 7, 8, 9}, set(range(len(edges)))]
        # Cut some off-route edges early without affecting route order.
        cuts[1].update(e for e in range(length-1, len(edges)) if (e+variant)%5 == 0)
        cuts[2] = set(cuts[1]); cuts[3].update(cuts[2])
        masks = [frozenset(c) for c in cuts]
        route = path(0, length-1)[0]; printed = [0]
        groups = defaultdict(list); checkpoint_chains = []
        counts['instances'] += 1
        counts['unequal_capacity_instances'] += len(set(capacities)) > 1
        counts['off_route_vertices'] += n-length
        counts['repeated_mask_levels'] += sum(masks[i] == masks[i-1] for i in range(1,len(masks)))

        def exit_info(D, V, current):
            # Exact path oracle to the true terminal is used only for preselection/checking.
            vs, es = path(current, length-1)
            for i,e in enumerate(es):
                if vs[i+1] not in D:
                    if vs[i+1] not in V: return vs[i], None, frozenset()
                    return vs[i], e, component(vs[i+1], masks_for_set(V) | {e})
            return length-1, None, frozenset()
        def masks_for_set(S):
            return frozenset(e for e,(a,b) in enumerate(edges) if (a in S) != (b in S))
        def code_for(F, V):
            # Exact U_V=m(V), C*=1. Finite SHA-256 list substitutes for expander walk.
            width = Fraction(1, 1 << (64*volume(V)-1).bit_length())
            for pos in range(4096):
                scores = {v: Fraction(int.from_bytes(hashlib.sha256(f'direction:{variant}:{pos}:{v}'.encode()).digest()[:8], 'big'), (1 << 64)*capacities[v]) for v in V}
                v = min(F, key=lambda x: (scores[x], x))
                k = scores[v] // width
                if k <= 16 * Fraction(volume(V), volume(D_current[0]))**2 and sum(scores[x] // width == k for x in V) == 1:
                    return (pos, k, width.denominator)
            return None
        def decode(code, V, current):
            pos,k,den = code
            bucket = [v for v in component(current, masks_for_set(V)) if (Fraction(int.from_bytes(hashlib.sha256(f'direction:{variant}:{pos}:{v}'.encode()).digest()[:8], 'big'), (1 << 64)*capacities[v]) * den) // 1 == k]
            check('decode_unique', len(bucket) == 1, variant=variant)
            return bucket[0] if len(bucket) == 1 else current
        D_current = [None]
        def recover(D, strict, current, event):
            V = strict[-1]
            if V['level'] == 0:
                dest = length-1; search = V['set']
            else:
                U = strict[-2]
                dest = decode(V['code'], U['set'], current); search = U['set']
            p = path(current, dest, masks_for_set(search))
            check('destination_reachable', p is not None, variant=variant, event=event)
            if p is None: return current
            vs, es = p
            far = next((vs[i] for i,e in enumerate(es) if e in masks[D['level']]), vs[-1])
            expected = exit_info(D['set'], strict[-1]['set'], current)[0]
            check('far_end_' + event, far == expected, variant=variant, level=D['level'], current=current, got=far, expected=expected)
            return far
        def visit(level, current, strict, ratios):
            D = {'level':level, 'set':component(current,masks[level]), 'code':None}
            counts['nodes'] += 1
            D['serial'] = counts['nodes']
            counts['singleton_nodes'] += len(D['set']) == 1
            if level == 0:
                far = length-1; is_checkpoint = True
            else:
                far = recover(D, strict, current, 'entry')
                V = strict[-1]; _, edge, F = exit_info(D['set'], V['set'], current)
                chosen = bool(F) and volume(F)*volume(V['set']) >= volume(D['set'])**2
                counts['coded_nodes' if chosen else 'uncoded_nodes'] += 1
                if chosen:
                    D_current[0] = D['set']; D['code'] = code_for(F, V['set'])
                    check('code_found', D['code'] is not None, variant=variant, level=level)
                    if D['code'] is None: return current
                    for x in sorted(D['set']):
                        target = decode(D['code'], V['set'], x)
                        p = path(x,target,masks_for_set(V['set']))
                        first = next((e for i,e in enumerate(p[1]) if p[0][i+1] not in D['set']), None)
                        check('arbitrary_vertex_direction', target in F and first == edge, variant=variant, level=level, vertex=x)
                    ratios = ratios + [Fraction(volume(V['set']),volume(D['set']))]
                    counts['checkpoint_nodes'] += 1
                    counts['max_checkpoint_depth'] = max(counts['max_checkpoint_depth'], len(ratios))
                    prod = Fraction(1)
                    for ratio in ratios: prod *= ratio
                    check('volume_logs_telescope', prod == Fraction(volume(strict[0]['set']),volume(D['set'])), variant=variant, level=level)
                    checkpoint_chains.append(len(ratios))
                else:
                    check('uncoded_skip', volume(F)*volume(V['set']) < volume(D['set'])**2, variant=variant, level=level)
                    groups[(V['serial'], level)].append((D['set'], F, V['set']))
                is_checkpoint = chosen
            if level == len(masks)-1:
                check('leaf_singleton', len(D['set']) == 1, variant=variant)
                return current
            next_strict = strict + [D] if is_checkpoint else strict
            # Count children once; suspended frame keeps count and code, not far endpoint.
            vs, es = path(current, far, masks[level]); remaining = 1 + sum(e in masks[level+1] for e in es)
            del far, vs, es  # Do not suspend a far endpoint or working path.
            while remaining:
                current = visit(level+1, current, next_strict, ratios)
                remaining -= 1
                if remaining:
                    parent_far = length-1 if level == 0 else recover(D, strict, current, 'resume')
                    vs, es = path(current, parent_far, masks[level])
                    i = next(i for i,e in enumerate(es) if e in masks[level+1])
                    check('resume_cut_starts_here', i == 0, variant=variant, level=level)
                    current = vs[i+1]; printed.append(current)
                    del parent_far, vs, es
            return current
        end = visit(0,0,[],[])
        check('returned_terminal', end == length-1, variant=variant)
        check('printed_bfs_route', printed == route, variant=variant, printed=printed, bfs=route)
        for (_,level), items in groups.items():
            if len(items) >= 2:
                counts['multi_uncoded_groups'] += 1
                examples.setdefault('multi_uncoded', {'variant':variant,'level':level,'volumes':[volume(d) for d,_,_ in items], 'checkpoint_volume':volume(items[0][2])})
            for (A,F,V),(B,_,_) in zip(items,items[1:]):
                check('uncoded_disjoint', not A & B and B <= F, variant=variant, level=level)
                check('uncoded_squared_shrink', volume(B)*volume(V) < volume(A)**2, variant=variant, level=level)
            if len(items) >= 2:
                check('uncoded_second_half', 2*volume(items[1][0]) <= volume(items[1][2]), variant=variant, level=level)
    return {'counts':dict(sorted(counts.items())), 'examples':examples, 'failures':failures}


def main():
    result = run(); data = json.dumps(result,sort_keys=True,separators=(',',':')).encode()
    result.update({'status':'passed' if not result['failures'] else 'failures_found',
        'scope':'Finite deterministic exact classical tree oracles; not a proof or a quantum/time test.',
        'command':'python3 -B src/direction_experiment.py', 'python':platform.python_version(),
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'replay_sha256':hashlib.sha256(data).hexdigest(),
        'conventions':{'hierarchy':'Hand-selected nested global edge masks, including off-route cuts, repeated levels and final singleton components; not hash-generated cuts or disabling.',
          'codes':'Preselect precisely by exact-volume threshold; deterministic independent SHA-256 score list, finite 64-bit dyadic fractions, exact isolated buckets and C*=1; not an expander walk or majority-law test.',
          'oracle':'Exact BFS/components and true terminal path for preselection, checking and child counts; ENTRY/RESUME recover using checkpoint predecessor and ancestor masks; far endpoints and working paths are discarded before descent. Python retains component sets and test bookkeeping, not a space implementation.',
          'volumes':'Assigned positive power-of-two vertex capacities; log telescoping checked exactly by multiplying rational ratios.',
          'limitations':'No randomized confidence, quantum operations, complexity, hash independence theorem, diameter/disable bounds or expander majority law is tested.'}})
    (ROOT/'results/preprint/directions.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'source_sha256':result['source_sha256'],'replay_sha256':result['replay_sha256'],'counts':result['counts'],'failures':len(result['failures'])},indent=2))

if __name__ == '__main__': main()
