#!/usr/bin/env python3
"""Deterministic finite checks of balls.tex table and fresh-print recursion, not a proof."""
import hashlib
import json
import platform
from collections import Counter, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def graph(width, length, bypass):
    n = width*(length+1)
    edges = []
    for i in range(length+1):
        for r in range(width):
            if i < length: edges.append((i*width+r, (i+1)*width+r))
            if r+1 < width: edges.append((i*width+r, i*width+r+1))
    if bypass:
        # A separate, deliberately long terminal-to-terminal path.
        previous = 0
        for v in range(n, n+2*length+49):
            edges.append((previous, v)); previous = v
        edges.append((previous, length*width))
        n += 2*length+49
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b); adj[b].append(a)
    # Sparse map represents nullable slots without allocating or scanning capacity.
    ports = []
    capacities = []
    for u, neighbors in enumerate(adj):
        capacity = 31 + (u*17 % 97)
        slots = {((u*13 + k*7) % capacity): v for k, v in enumerate(neighbors)}
        assert len(slots) == len(neighbors)
        ports.append(slots); capacities.append(capacity)
    return adj, ports, capacities


def distances(start, neighbors, limit=None, target=None):
    dist = {start: 0}; parent = {}; q = deque([start])
    while q:
        u = q.popleft()
        if u == target: break
        if limit is not None and dist[u] == limit: continue
        for v in neighbors(u):
            if v not in dist:
                dist[v] = dist[u]+1; parent[v] = u; q.append(v)
    return dist, parent


def run_case(width, length, bypass, base_radius):
    adj, ports, capacities = graph(width, length, bypass)
    oracle = lambda u: (ports[u][p] for p in sorted(ports[u]))
    reference = lambda u: adj[u]
    counts = Counter(); failures = []; tables = []; split_records = []
    def fail(check, **context):
        if not failures: failures.append({'check': check, **context})
    def bfs_table(xs, ys):
        answer = {}
        for x in xs:
            d, _ = distances(x, reference)
            for y in ys: answer[x, y] = d.get(y)
        return answer
    def ball(z, radius):
        d, _ = distances(z, oracle, radius)
        return tuple(sorted(d))
    def table(xs, ys, i, j, phase, depth=0):
        counts['table_calls'] += 1
        # Actual preliminary test uses representatives, not interval length.
        probe, _ = distances(xs[0], oracle, base_radius, ys[0])
        if ys[0] in probe:
            result = {}
            for x in xs:
                d, _ = distances(x, oracle, base_radius+24)
                for y in ys: result[x, y] = d.get(y)
            counts['base_tables'] += 1
        else:
            k = (i+j)//2 + (1 if phase == 'print' else 0)
            z = k*width
            zs = ball(z, 3)
            # This is an offline shortest-path certification, not score estimation.
            expected = bfs_table(xs, ys)
            left_ref, right_ref = bfs_table(xs, zs), bfs_table(zs, ys)
            for x in xs:
                for y in ys:
                    if min(left_ref[x, v]+right_ref[v, y] for v in zs) != expected[x, y]:
                        fail('separator', phase=phase, interval=[i,j], pair=[x,y])
            counts['splits'] += 1
            split_records.append({'phase':phase,'interval':[i,j],'center':z,'size':len(zs),'depth':depth})
            left = table(xs, zs, i, k, phase, depth+1)
            right = table(zs, ys, k, j, phase, depth+1)
            result = {(x,y): min(left[x,v]+right[v,y] for v in zs) for x in xs for y in ys}
        expected = bfs_table(xs, ys)
        for pair in result:
            counts['distance_entries_checked'] += 1
            if result[pair] != expected[pair]:
                fail('table', phase=phase, interval=[i,j], pair=list(pair), got=result[pair], expected=expected[pair])
        rows = [[x,y,result[x,y]] for x in xs for y in ys]
        tables.append({'phase':phase,'interval':[i,j],'rows':rows})
        return result
    def output(x, y, i, j):
        probe, parent = distances(x, oracle, base_radius, y)
        if y in probe:
            path = [y]
            while path[-1] != x: path.append(parent[path[-1]])
            return list(reversed(path))
        # Fresh table phase has a different deterministic candidate center.
        k = (i+j)//2 + 1
        zs = ball(k*width, 3)
        left = table((x,), zs, i, k, 'print')
        right = table(zs, (y,), k, j, 'print')
        v = min(zs, key=lambda a: (left[x,a]+right[a,y], a))
        a = output(x, v, i, k); b = output(v, y, k, j)
        return a+b[1:]
    s, t = 0, length*width
    result = table((s,), (t,), 0, length, 'table')
    path = output(s, t, 0, length)
    true, _ = distances(s, reference)
    if len(path)-1 != true[t] or path[0] != s or path[-1] != t or len(path) != len(set(path)) or any(v not in adj[u] for u,v in zip(path,path[1:])):
        fail('printed_route', length=len(path)-1, expected=true[t])
    counts['routes_checked'] += 1
    return {'width':width,'length':length,'bypass':bypass,'base_radius':base_radius,
            'vertices':len(adj),'capacity_range':[min(capacities),max(capacities)],
            'distance':result[s,t], 'route':path, 'tables':tables, 'splits':split_records,
            'counts':dict(sorted(counts.items())), 'failures':failures}


def main():
    # b=alpha=1: r0=3, T=6, g=5, ell0=1100; threshold=4412.
    cases = [run_case(w, n, b, radius) for w,n,radius in [(2,4450,4412),(3,4450,4412),(2,90,18),(3,90,18)] for b in (False, True)]
    payload = {'cases':cases}
    data = json.dumps(payload, sort_keys=True, separators=(',',':')).encode()
    result = {'status':'passed' if all(not c['failures'] for c in cases) else 'failures_found',
              'scope':'Deterministic finite stress test, not a proof or quantum simulation.',
              'shortcuts':['Centers use hidden path indices; phase-dependent deterministic choices replace sampling, score estimates and balance tests.',
                           'Sparse port-map iteration replaces Grover and capacity scanning; no complexity claim.',
                           'Separator property is checked offline by independent BFS for every boundary pair; promise, electrical scores, caps and confidence are not tested.',
                           'Small cases use reduced base radius 18 for deeper recursion; long cases use 4412.'],
              'rng':'none', 'python':platform.python_version(),
              'command':'python3 -B src/ball_experiment.py',
              'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'balls_tex_sha256':hashlib.sha256((ROOT/'preprint/balls.tex').read_bytes()).hexdigest(),
              'replay_sha256':hashlib.sha256(data).hexdigest(), **payload}
    (ROOT/'results/preprint/balls.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status':result['status'],'source_sha256':result['source_sha256'],'replay_sha256':result['replay_sha256'],
                      'counts':[c['counts'] for c in cases], 'failures':[f for c in cases for f in c['failures']]},indent=2))

if __name__ == '__main__': main()
