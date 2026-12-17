#!/usr/bin/env python3
"""Finite exact-rational falsification probes of P4-STRICT, not a proof."""
import hashlib
import json
import math
import platform
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SEED = 180923  # no random draws; retained for replay metadata


def inverse(n, edges, deleted=None):
    """Ground vertex n-1; return inverse reduced Laplacian, or None."""
    m = n-1
    a = [[Q(0) for _ in range(2*m)] for _ in range(m)]
    for i in range(m): a[i][m+i] = Q(1)
    for k, (u, v) in enumerate(edges):
        if k == deleted: continue
        if u < m: a[u][u] += 1
        if v < m: a[v][v] += 1
        if u < m and v < m: a[u][v] -= 1; a[v][u] -= 1
    for col in range(m):
        pivot = next((i for i in range(col, m) if a[i][col]), None)
        if pivot is None: return None
        a[col], a[pivot] = a[pivot], a[col]
        z = a[col][col]
        a[col] = [x/z for x in a[col]]
        for i in range(m):
            if i != col and a[i][col]:
                z = a[i][col]
                a[i] = [x-z*y for x, y in zip(a[i], a[col])]
    return [row[m:] + [Q(0)] for row in a] + [[Q(0)]*n]


def resistance(inv, x, y):
    return inv[x][x] + inv[y][y] - 2*inv[x][y]


def connected(n, edges, deleted, x, y):
    seen = {x}; todo = [x]
    while todo:
        u = todo.pop()
        for k, (a, b) in enumerate(edges):
            if k == deleted: continue
            v = b if a == u else a if b == u else None
            if v is not None and v not in seen: seen.add(v); todo.append(v)
    return y in seen


def graph(d, detours=(), outer=0, attachments=0, dense=False):
    edges = [(i, i+1) for i in range(d)]; n = d+1
    def chain(u, v, length):
        nonlocal n
        for _ in range(length-1): edges.append((u, n)); u = n; n += 1
        edges.append((u, v))
    for i, length in detours: chain(i, i+1, length)
    if outer: chain(0, d, outer)
    for i in range(attachments):
        edges.append((i % (d+1), n)); n += 1
    if dense:
        # Dense clique attached at one path vertex; a nontrivial component, no shortcut.
        vs = [d//2] + list(range(n, n+4)); n += 4
        edges.extend((vs[i], vs[j]) for i in range(5) for j in range(i+1, 5))
    return n, edges, list(range(d+1))


def run():
    counts = Counter(); failures = []; margins = {}; examples = {}; rejected_inputs = []
    def check(label, ok, margin, ctx):
        counts['check_'+label] += 1
        if margin is not None:
            if label not in margins or margin < margins[label]: margins[label] = margin
        if not ok: failures.append({'check': label, **ctx, 'margin': str(margin)})
    cases = [
        ('bridges_in_nontrivial_component', graph(5, [(0, 3)], attachments=2, dense=True)),
        ('cycle_gap_one', graph(5, outer=6)),
        ('private_detours', graph(5, [(i, 4) for i in range(5)])),
        ('rejected_detours_outer', graph(5, [(i, 5) for i in range(5)], outer=9, attachments=2)),
        ('detours_outer_attachments', graph(5, [(i, 9) for i in range(5)], outer=15, attachments=2)),
        ('dense_join', graph(5, [(1, 4), (3, 4)], dense=True)),
        ('longer_path_detours', graph(9, [(i, 6) for i in range(9)])),
    ]
    for name, (n, edges, p) in cases:
        d = len(p)-1; base = inverse(n, edges); assert base is not None
        deleted = [inverse(n, edges, e) for e in range(d)]
        # An inverse is unavailable if any disconnected component appears; for a
        # bridge, terminal resistance is infinity when its endpoints separate.
        valid = all(inv is None and not connected(n, edges, e, 0, d)
                    or inv is not None and resistance(inv, 0, d) > d
                    for e, inv in enumerate(deleted))
        counts['graphs'] += 1; counts['strict_graphs'] += int(valid)
        if not valid:
            rejected_inputs.append({'check': 'input_strict', 'case': name, 'reason': 'strict terminal deletion promise fails'}); continue
        S = Q(d)-resistance(base, 0, d)
        counts['path_edges'] += d
        examples[name] = {'vertices': n, 'edges': len(edges), 'path_length': d,
                          'S': str(S), 'bridge_path_edges': sum(x is None for x in deleted)}
        for e, inv in enumerate(deleted):
            ctx = {'case': name, 'edge': e}
            if inv is None:
                check('deleted_uv_gt_S_minus_1', not connected(n, edges, e, e, e+1), None, ctx)
            else:
                gap = resistance(inv, e, e+1) - (S-1)
                check('deleted_uv_gt_S_minus_1', gap > 0, gap, ctx)
        deficits = {}
        for a in range(d):
            for b in range(a+1, d+1):
                counts['intervals'] += 1
                r = resistance(base, a, b); delta = Q(b-a)-r; deficits[a,b] = delta
                ctx = {'case': name, 'interval': [a,b]}
                currents = [base[a][u]-base[b][u]-base[a][v]+base[b][v] for u,v in edges]
                old_off = sum((f*f for f in currents[d:]), Q(0))
                off = sum((f*f for i, f in enumerate(currents) if not a <= i < b), Q(0))
                if off != old_off:
                    counts['intervals_off_energy_differs_from_v0'] += 1
                    if 'off_energy_correction' not in examples:
                        examples['off_energy_correction'] = {
                            **ctx, 'v0_off_energy': str(old_off),
                            'correct_off_energy': str(off), 'delta': str(delta)}
                check('delta_nonnegative', delta >= 0, delta, ctx)
                check('off_energy_le_delta', off <= delta, delta-off, ctx)
                for e in range(a,b):
                    inv = deleted[e]
                    inherited = (not connected(n, edges, e, a, b)) if inv is None else resistance(inv,a,b)>b-a
                    gap = None if inv is None else resistance(inv,a,b)-(b-a)
                    check('interval_strict_deletion', inherited, gap, {**ctx,'edge':e})
                    f = currents[e]
                    check('signed_current_gt_half', Q(1,2)<f<=1, f-Q(1,2), {**ctx,'edge':e})
                    bound = delta-(1-resistance(base,e,e+1))
                    check('delta_ge_edge_deficit', bound >= 0, bound, {**ctx,'edge':e})
        for a in range(d):
            for b in range(a+2,d+1):
                for c in range(a+1,b):
                    gap = deficits[a,b]-deficits[a,c]-deficits[c,b]
                    check('superadditivity', gap>=0, gap, {'case':name,'a':a,'c':c,'b':b})

    check('off_energy_correction_exercised',
          counts['intervals_off_energy_differs_from_v0'] > 0, None, {})

    # Series of d direct unit edges, each in parallel with a private L-edge
    # chain. Counts below use exact integer CDFs: no graph is materialized.
    def node_cdf(t, d, L):
        # Number of internal detour vertices with coordinate i*L+j <= t.
        t = min(max(t, -1), d*L)
        if t < 0: return 0
        q, r = divmod(t, L)
        return min(q, d)*(L-1) + (min(r, L-1) if q < d else 0)
    def spine_cdf(t, d, L): return max(0, min(d+1, t//L+1))
    def incidence(lo, hi, d, L):
        # Inclusive coordinate band; each edge contributes its two endpoints.
        sc = spine_cdf(hi,d,L)-spine_cdf(lo-1,d,L)
        end = int(lo <= 0 <= hi)+int(lo <= d*L <= hi)
        spine = 2*sc-end
        internal = node_cdf(hi,d,L)-node_cdf(lo-1,d,L)
        return spine, 2*internal+spine
    def ceilq(x): return -((-x.numerator)//x.denominator)
    stress = []
    for d in [2**20, 2**32, 2**44, 2**54, 2**72]:
        L = 2*math.isqrt(d); assert L*L>d
        S = Q(d,L+1); B = 1 << (ceilq(S)-1).bit_length()
        for D0, mode in [(2**32, 'note_D0'), (64, 'stress_D0_surrogate')]:
            a, b = 0, d; total_bound = Q(0); total_loss = Q(0); stages = []
            while True:
                length = b-a; r = Q(length*L,L+1); delta = Q(length,L+1)
                if r > D0*B: kind = 'loop'; w = r/512
                elif B >= 2**32 and r >= Q(B,1024): kind = 'optional'; w = Q(B,2**22)
                else: break
                target = Q(((a+b)//2-a)*L,L+1)
                bands = []
                for sign in (-1,1):
                    low, high = (target-2*w,target-w) if sign == -1 else (target+w,target+2*w)
                    lo = ceilq(low*(L+1))
                    hi = (high*(L+1)).numerator//(high*(L+1)).denominator
                    direct, off = incidence(lo,hi,length,L)
                    true_mass = direct*L*L
                    false_mass = off
                    probability = Q(false_mass,true_mass+false_mass) if true_mass+false_mass else Q(1)
                    # exact number of forward edge tails in central half
                    midlo = low+w/4; midhi = high-w/4
                    il = max(0,ceilq(midlo*(L+1)/L))
                    ih = min(length-1,(midhi*(L+1)/L).numerator//(midhi*(L+1)/L).denominator)
                    tails = max(0,ih-il+1)
                    ctx = {'d':d,'L':L,'mode':mode,'stage':len(stages),'side':sign}
                    check('band_inside_voltage', low>=0 and high<=r, min(low,r-high),ctx)
                    check('central_half_tails_ge_w_over_3', Q(tails)>=w/3, Q(tails)-w/3,ctx)
                    check('true_window_mass_positive', true_mass>0, Q(true_mass),ctx)
                    check('conditional_loss_le_delta_over_w', probability<=delta/w,
                          delta/w-probability,ctx)
                    bands.append({'true_endpoint_weight':str(true_mass),'off_endpoint_weight':str(false_mass),
                                  'conditional_off_probability':str(probability),'central_tails':tails})
                    total_bound += delta/w
                    total_loss += probability
                stages.append({'kind':kind,'length':length,'r':str(r),'width':str(w),
                               'delta':str(delta),'bands':bands})
                if kind == 'optional': break
                # Deterministic representative true choices near each band midpoint.
                old_a = a
                a = max(a, old_a+ceilq((target-Q(3,2)*w)*(L+1)/L))
                b = min(b, old_a+((target+Q(3,2)*w)*(L+1)/L).__floor__())
                if b <= a: failures.append({'check':'representative_shrink','d':d}); break
                if len(stages)>30: failures.append({'check':'stage_cap','d':d}); break
            check('sum_conditional_losses_le_sum_bound', total_loss <= total_bound,
                  total_bound-total_loss, {'d':d,'mode':mode})
            loops = [Q(stage['r']) for stage in stages if stage['kind'] == 'loop']
            for previous, following in zip(loops, loops[1:]):
                check('representative_loop_scales_disjoint', following <= previous/32,
                      previous/32-following, {'d':d,'mode':mode})
            stress.append({'d':d,'L':L,'S':str(S),'B':B,'D0':D0,'mode':mode,
                           'strict_deletion_margin':str(Q(L-1)-Q(d-1,L+1)),
                           'stages':stages,'sum_two_band_delta_over_w':str(total_bound),
                           'sum_bound_float':float(total_bound), 'sum_conditional_loss':str(total_loss)})
            check('series_strict_deletion', Q(L-1)-Q(d-1,L+1)>0,
                  Q(L-1)-Q(d-1,L+1), {'d':d,'mode':mode})
    return {'counts':dict(sorted(counts.items())), 'minimum_margin':{k:str(v) for k,v in sorted(margins.items())},
            'examples':examples,'series':stress,'rejected_inputs':rejected_inputs,'failures':failures,
            'corrected_draft_diagnostics': [
                {'d':d, 'L':L, 'mode':'stress_D0_surrogate', 'stage':stage,
                 'side':side, 'check':'band_inside_voltage', 'margin':margin,
                 'cause':'initial draft used absolute rather than bracket-relative target voltage'}
                for d,L,stage,side,margin in [
                    (4294967296,131072,1,-1,'-278169999376384/131073'),
                    (4294967296,131072,1,1,'-278189326729216/131073'),
                    (17592186044416,8388608,1,-1,'-72920596316522807296/8388609'),
                    (17592186044416,8388608,1,1,'-72925662866103599104/8388609'),
                    (17592186044416,8388608,2,-1,'-73781899849652764672/8388609'),
                    (17592186044416,8388608,2,1,'-73781929536466714624/8388609'),
                    (18014398509481984,268435456,1,-1,'-2389462100099819349475328/268435457'),
                    (18014398509481984,268435456,1,1,'-2389628120796482735439872/268435457'),
                    (18014398509481984,268435456,2,-1,'-2417685294273421792772096/268435457'),
                    (18014398509481984,268435456,2,1,'-2417686267050941304799232/268435457')]]}


def main():
    result=run(); data=json.dumps(result,sort_keys=True,separators=(',',':')).encode()
    result.update({'status':'passed' if not result['failures'] else 'failures_found',
        'scope':'Exact finite rational checks and exact analytic series windows; not a proof or algorithm simulation.',
        'seed':SEED,'rng':'none (deterministic)','python':platform.python_version(),
        'command':'python3 -B src/strict_experiment.py',
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'replay_sha256':hashlib.sha256(data).hexdigest(),
        'conventions':{'series':'d direct unit edges each shunted by a disjoint L-edge path; no materialization',
          'window':'exact potential, exact endpoints, ideal flow energy weights; conditional on hitting a band, no nulls or approximation',
          'diagnostic_history':'Initial draft used absolute instead of bracket-relative voltage after the first jump, producing ten false band-support failures; corrected. One nonpromised input remains reported separately.',
          'trajectory':'deterministic midpoint true endpoints; not all histories or a random simulation',
          'D0':'2^32 is the minimum stated D0; 64 is a stress surrogate, not a claimed valid proof constant',
          'loss':'sum of delta/w over both bands on one nested representative trajectory; not a bound for all trajectories',
          'bridges':'infinite deletion resistance; margins omitted from finite minima',
          'off_energy':'all edges outside the current interval; v0 incorrectly omitted path edges outside the interval'}})
    (ROOT/'results/preprint/strict.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'source_sha256':result['source_sha256'],
       'replay_sha256':result['replay_sha256'],'counts':result['counts'],'failures':len(result['failures'])},indent=2))

if __name__ == '__main__': main()
