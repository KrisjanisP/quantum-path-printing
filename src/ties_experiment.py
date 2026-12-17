#!/usr/bin/env python3
"""Exact small unlabeled-graph falsification probes of P6, not a proof."""
import hashlib
import itertools
import json
import platform
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path

from strict_experiment import inverse, resistance

ROOT = Path(__file__).resolve().parents[1]


def canonical(n, edges):
    # Degree classes are isomorphism invariants; enumerate only within classes.
    degree = [0]*n
    for u, v in edges:
        degree[u] += 1; degree[v] += 1
    groups = [[v for v in range(n) if degree[v] == d] for d in sorted(set(degree))]
    pairs = list(itertools.combinations(range(n), 2))
    es = {tuple(sorted(e)) for e in edges}
    return min(sum((tuple(sorted((p[i], p[j]))) in es) << k
                   for k, (i, j) in enumerate(pairs))
               for parts in itertools.product(*(itertools.permutations(g) for g in groups))
               for p in [sum(parts, ())])


def atlas():
    graphs = [()]
    yield 1, graphs
    for n in range(2, 7):
        found = {}
        pairs = list(itertools.combinations(range(n), 2))
        for old in graphs:
            for mask in range(1 << (n-1)):
                edges = old + tuple((i, n-1) for i in range(n-1) if mask >> i & 1)
                key = canonical(n, edges)
                if key not in found:
                    found[key] = tuple(e for k, e in enumerate(pairs) if key >> k & 1)
        graphs = [found[k] for k in sorted(found)]
        yield n, graphs


def run():
    counts = Counter(); failures = []; mins = {}; examples = {}; graph_counts = {}
    counts['check_unsafe_excludes_noncompulsory_safe'] = 0
    def check(name, ok, slack, ctx):
        counts['check_'+name] += 1
        if slack is not None and slack > 0 and (name not in mins or slack < mins[name]):
            mins[name] = slack
        if not ok:
            failures.append({'check': name, 'slack': str(slack), **ctx})

    for n, graphs in atlas():
        graph_counts[str(n)] = {'unlabeled': len(graphs), 'connected': 0}
        for edges in graphs:
            adj = [[] for _ in range(n)]
            for i, (u, v) in enumerate(edges):
                adj[u].append((v, i)); adj[v].append((u, i))
            def reachable(start, deleted=None):
                seen = {start}; todo = [start]
                for u in todo:
                    for v, e in adj[u]:
                        if e != deleted and v not in seen:
                            seen.add(v); todo.append(v)
                return seen
            if len(reachable(0)) != n: continue
            graph_counts[str(n)]['connected'] += 1
            if n == 1: continue
            counts['connected_graphs'] += 1
            inv = inverse(n, edges)
            r = [[resistance(inv, u, v) for v in range(n)] for u in range(n)]
            bridges = [len(reachable(u, i)) < n for i, (u, v) in enumerate(edges)]
            # Deletion formula; bridge deletion preserves resistance inside a component.
            deleted = []
            for i, (a, b) in enumerate(edges):
                if bridges[i]:
                    side = reachable(a, i)
                    deleted.append([[r[u][v] if (u in side) == (v in side) else None
                                     for v in range(n)] for u in range(n)])
                else:
                    den = 1-r[a][b]
                    deleted.append([[r[u][v] + (inv[u][a]-inv[u][b]-inv[v][a]+inv[v][b])**2/den
                                     for v in range(n)] for u in range(n)])
            edge_id = {tuple(sorted(e)): i for i, e in enumerate(edges)}
            def epath(path):
                return [edge_id[tuple(sorted(e))] for e in zip(path, path[1:])]
            def mark_fraction(path, deletion=None):
                # With a deleted split edge, recompute using a grounded component inverse.
                mat = r if deletion is None else deleted[deletion]
                pe = epath(path); values = []
                for i in range(len(pe)):
                    for j in range(i+1, len(path)):
                        marks = 0
                        for e in pe[i:j]:
                            if deletion is None:
                                val = deleted[e][path[i]][path[j]]
                            else:
                                remain = [uv for k, uv in enumerate(edges) if k not in (deletion, e)]
                                seen = {path[i]}; todo = [path[i]]
                                for u in todo:
                                    for a, b in remain:
                                        v = b if a == u else a if b == u else None
                                        if v is not None and v not in seen: seen.add(v); todo.append(v)
                                if path[j] not in seen: val = None
                                else:
                                    vs = sorted(seen); idx = {v:k for k,v in enumerate(vs)}
                                    sub = [(idx[a],idx[b]) for a,b in remain if a in seen and b in seen]
                                    val = resistance(inverse(len(vs), sub), idx[path[i]], idx[path[j]])
                            marks += val is None or val >= j-i
                        values.append(Q(marks,j-i))
                return min(values, default=Q(1))
            for s in range(n):
                for t in range(s+1,n):
                    dist = {s:0}; queue = [s]
                    for u in queue:
                        for v, _ in adj[u]:
                            if v not in dist: dist[v] = dist[u]+1; queue.append(v)
                    ell = dist[t]
                    def paths(u, path):
                        if u == t:
                            yield tuple(path); return
                        for v, _ in adj[u]:
                            if dist[v] == dist[u]+1 and dist[v] <= ell:
                                yield from paths(v, path+[v])
                    ps = list(paths(s,[s])); pes = [set(epath(p)) for p in ps]
                    safe = set.union(*pes); compulsory = set.intersection(*pes)
                    S = Q(ell)-r[s][t]
                    counts['terminal_pairs'] += 1
                    counts['true_ties'] += len(ps)>1
                    counts['shortest_paths'] += len(ps)
                    # Threshold existence: zeta_min < S/(5 ell), and safe edge
                    # increment >= S-zeta ell is the weakest near-admission bound.
                    for f in set(range(len(edges)))-safe:
                        rf = deleted[f][s][t]
                        assert rf is not None
                        z = max(Q(0), (ell-rf)/ell)
                        if z < S/(5*ell):
                            counts['near_admitted_unsafe'] += 1
                            for e in safe-compulsory:
                                re = deleted[e][s][t]
                                assert re is not None
                                slack = S-z*ell-(re-r[s][t])
                                check('unsafe_excludes_noncompulsory_safe', slack > 0, slack,
                                      {'n':n,'edges':edges,'terminals':[s,t],'unsafe':f,'safe':e,'zeta_min':str(z)})
                        if rf >= ell:
                            counts['spurious_weak_candidates'] += 1
                    fractions = [mark_fraction(p) for p in ps]
                    for pi, p in enumerate(ps):
                        mu = fractions[pi]
                        if not mu: continue
                        counts['witnesses'] += 1
                        gmin = min(r[p[i]][p[j]]/Q(j-i) for i in range(ell) for j in range(i+1,ell+1))
                        ctx = {'n':n,'edges':edges,'terminals':[s,t],'witness':p}
                        for qi, q in enumerate(ps):
                            counts['witness_optimum_pairs'] += 1
                            qmin = min(r[q[i]][q[j]]/Q(j-i) for i in range(ell) for j in range(i+1,ell+1))
                            check('resistance_ratio_equal', qmin == gmin, abs(qmin-gmin),
                                  {**ctx,'optimum':q,'witness_min':str(gmin),'optimum_min':str(qmin)})
                            if qi != pi and not fractions[qi]:
                                counts['alternate_not_witness'] += 1
                                examples.setdefault('alternate_not_witness', {**ctx,'alternate':q,'witness_mark_fraction':str(mu),'alternate_mark_fraction':str(fractions[qi])})
                            common = [i for i in range(ell+1) if q[i] == p[i]]
                            for a,b in zip(common, common[1:]):
                                if b-a <= 1: continue
                                wire = q[a:b+1]
                                if wire == p[a:b+1]: continue
                                counts['equal_detours'] += 1
                                for k in range(a,b):
                                    split = edge_id[tuple(sorted((q[k],q[k+1])))]
                                    arms = epath(q[a:k+1])+epath(q[k+1:b+1])
                                    # Bridge in G-split iff its endpoints disconnect on deleting both.
                                    for e in arms:
                                        remain = [uv for x,uv in enumerate(edges) if x not in (split,e)]
                                        seen = {edges[e][0]}; todo = list(seen)
                                        for u in todo:
                                            for x,y in remain:
                                                v = y if x == u else x if y == u else None
                                                if v is not None and v not in seen: seen.add(v); todo.append(v)
                                        check('wire_arms_bridge', edges[e][1] not in seen, None, {**ctx,'alternate':q,'split':split,'arm':e})
                                    left = p[:a]+q[a:k+1]
                                    right = q[k+1:b+1]+p[b+1:]
                                    for child in (left,right):
                                        if len(child) < 2: continue
                                        child_mu = mark_fraction(child,split)
                                        check('child_mark_fraction', child_mu >= mu, child_mu-mu, {**ctx,'alternate':q,'split':split,'child':child,'mu':str(mu),'child_mu':str(child_mu)})
    return {'counts':dict(sorted(counts.items())), 'atlas_counts':graph_counts,
            'minimum_positive_slack':{k:str(v) for k,v in sorted(mins.items())},
            'examples':examples,'failures':failures}


def main():
    result = run(); data = json.dumps(result,sort_keys=True,separators=(',',':')).encode()
    result.update({'status':'passed' if not result['failures'] else 'failures_found',
        'scope':'All connected unlabeled simple unweighted graphs through six vertices; one orientation per terminal pair; exact rational falsification, not a proof.',
        'rng':'none (deterministic)','python':platform.python_version(),
        'command':'python3 -B src/ties_experiment.py',
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'strict_dependency_sha256':hashlib.sha256((ROOT/'src/strict_experiment.py').read_bytes()).hexdigest(),
        'replay_sha256':hashlib.sha256(data).hexdigest(),
        'conventions':{'atlas':'Generated by vertex extension and degree-class canonical labeling; counts independently comparable to graph atlas.',
          'witness':'Shortest path with at least one weak mark per nonempty interval; mu is its exact minimum mark fraction.',
          'true_ties':'Terminal pairs with more than one shortest path; orientations fixed by s < t.',
          'spurious':'Unsafe edges with deletion resistance at least terminal distance.',
          'resistance':'Exact fractions; infinity represented by null internally. Bridge deletion leaves within-component resistances unchanged.',
          'algebra':'For each unsafe edge at minimal feasible zeta < S/(5 ell), check every noncompulsory safe edge has increment strictly below S-zeta ell.',
          'slack':'Minimum strictly positive exact slack per check; zero slacks excluded; bridge checks have no numeric slack.'}})
    (ROOT/'results/preprint/ties.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'source_sha256':result['source_sha256'],'replay_sha256':result['replay_sha256'],'counts':result['counts'],'failures':len(result['failures'])},indent=2))

if __name__ == '__main__': main()
