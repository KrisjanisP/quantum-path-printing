#!/usr/bin/env python3
"""Tiny explicit P3a/C9b floating-point falsification tests, not a proof."""
import hashlib
import json
import os
import platform
from collections import Counter
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
TOL = 2e-9
COMMAND = ('OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 '
           'python3 -B src/capacity_experiment.py')


def laplacian(n, edges):
    b = np.zeros((n, len(edges)))
    for i, (u, v) in enumerate(edges):
        b[u, i], b[v, i] = 1, -1
    return b, b @ b.T


def walk(n, original, edges, c, h, x, y):
    # Original reciprocal ports stay fixed under filtering, leaving null slots.
    offsets = np.cumsum([0] + [int(k*(1+h)) for k in c])
    size = int(offsets[-1]); vmat = np.zeros((size, n)); ports = {}; used = [0]*n
    for u, v in original:
        ports[u, v] = int(offsets[u]+used[u]); used[u] += 1
        ports[v, u] = int(offsets[v]+used[v]); used[v] += 1
    for v in range(n):
        vmat[offsets[v]:offsets[v]+c[v], v] = 1/np.sqrt(2*c[v])
        vmat[offsets[v]+c[v]:offsets[v+1], v] = 1/np.sqrt(2*c[v]*h)
    pins = [int(offsets[v]+c[v]) for v in (x, y)]
    a = np.zeros((size, len(edges)+2)); a[pins[0], 0] = a[pins[1], 1] = 1
    for j, (u, v) in enumerate(edges, 2):
        a[ports[u, v], j] = 1/np.sqrt(2); a[ports[v, u], j] = -1/np.sqrt(2)
    eye = np.eye(size)
    return (2*a@a.T-eye) @ (eye-2*vmat@vmat.T), vmat, a


def minimizer(L, c, tau, pins):
    free = [i for i in range(len(c)) if i not in pins]
    f = np.ones(len(c)); k = L+tau*np.diag(c)
    if free:
        f[free] = np.linalg.solve(k[np.ix_(free, free)], -k[np.ix_(free, pins)]@np.ones(2))
    return f


def run():
    counts = Counter(); failures = []; maxima = {}; examples = []
    def check(label, error, ctx):
        counts['check_'+label] += 1; error = float(error)
        maxima[label] = max(maxima.get(label, 0), error)
        if not np.isfinite(error) or error > TOL:
            failures.append({'check': label, 'error': error, **ctx})
    n = 6
    original = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 4)]
    c = np.array([4, 2, 4, 4, 1, 1], dtype=int)
    scenarios = [('connected', original, (0, 4)),
                 ('filtered_connected', [e for e in original if e != (0, 3)], (0, 4)),
                 ('filtered_disconnected', [e for e in original if e != (3, 4)], (0, 4)),
                 ('nearby_terminals', original, (1, 4))]
    for h in (1, 2, 4):
        for name, edges, (x, y) in scenarios:
            b, L = laplacian(n, edges); lam = 2/h; pi = np.zeros(n); pi[[x, y]] = 1
            u, v, a = walk(n, original, edges, c, h, x, y)
            ident = np.eye(len(u)); d = v.T@a
            ctx0 = {'case': name, 'h': h, 'terminals': [x, y], 'edges': edges}
            check('orthogonal_U', np.max(np.abs(u.T@u-ident)), ctx0)
            expected = (L+lam*np.diag(pi))/np.sqrt(c[:, None]*c[None, :])/4
            check('discriminant', np.max(np.abs(d@d.T-expected)), ctx0)
            wp = (a[:, 0]+a[:, 1])/np.sqrt(2); wm = (a[:, 0]-a[:, 1])/np.sqrt(2)
            _, singular, vh = np.linalg.svd(ident-u)
            zero = vh[singular < 1e-10].T; proj = zero@zero.T
            q = proj@wm; p_inf = float(q@q)
            demand = np.eye(n)[x]-np.eye(n)[y]
            potential = np.linalg.pinv(L, hermitian=True)@demand; flow = b.T@potential
            connected = np.linalg.norm(L@potential-demand) < 1e-8
            if connected:
                R = float(potential[x]-potential[y])
                check('limit_resistance', abs(p_inf-h/(h+R)), ctx0)
                check('unconditional_edge_flow', np.max(np.abs((a[:, 2:].T@q)**2-h*flow**2/(h+R)**2)), ctx0)
                check('plus_zero_limit', np.linalg.norm(proj@wp), ctx0)
            else:
                R = None; check('disconnected_limit', abs(p_inf), ctx0)
            for J in (1, 2, 4, 16, 64):
                ctx = {**ctx0, 'J': J}; z = 1-1/J
                g = np.linalg.solve(ident-z*u, (1-z)*ident)
                gp, gm = g@wp, g@wm; pp, pm = float(gp@gp), float(gm@gm)
                check('projection_error_le_plus', max(0, float(np.linalg.norm(gm-q)**2)-pp), ctx)
                check('plus_minus_gap', max(0, pm-p_inf-pp), ctx)
                if J == 1:
                    check('J1_identity', max(abs(pp-1), abs(pm-1)), ctx); continue
                tau = (1-z)**2/z
                inv = np.linalg.inv(L+lam*np.diag(pi)+tau*np.diag(c))
                block = np.eye(2)-lam*inv[np.ix_([x, y], [x, y])]
                check('terminal_inverse_block', np.max(np.abs(a[:, :2].T@g.T@g@a[:, :2]-block)), ctx)
                f = minimizer(L, c, tau, [x, y])
                energy = float(f@L@f+tau*np.dot(c*f, f))
                check('constrained_variational_bound', max(0, pp-h*energy/4), ctx)
                # The exact variational identity has soft terminal penalties;
                # fixing the pins to one gives only an upper bound.
                soft = lam*inv@pi
                soft_energy = (h/4*float(soft@L@soft+tau*np.dot(c*soft, soft))
                               + .5*float(np.sum((1-soft[[x, y]])**2)))
                check('soft_variational_equality', abs(pp-soft_energy), ctx)
                if not connected: check('disconnected_equal_readings', abs(pp-pm), ctx)
                if J == 16:
                    examples.append({'case': name, 'h': h, 'J': J, 'R': R,
                                     'P_plus': pp, 'P_minus': pm})
            counts['scenario_'+name] += 1
    # One soft minimizer and one clipped profile per clock, reused verbatim.
    # The isolate 5 is outside the original terminal component.
    _, base_L = laplacian(n, original)
    h0 = 8; x0, y0 = 0, 4
    pi0 = np.zeros(n); pi0[[x0, y0]] = 1
    variants = [
        ('base', original, (0, 4)),
        ('nearby_pair', original, (1, 4)),
        ('interior_pair', original, (2, 3)),
        ('edge_filtered', [e for e in original if e != (0, 3)], (1, 4)),
        ('bridge_filtered', [e for e in original if e != (3, 4)], (0, 4)),
        ('vertex_2_deleted', [e for e in original if 2 not in e], (1, 4)),
    ]
    for J in (256, 512, 1024):
        z = 1-1/J; tau = (1-z)**2/z; lam = 2/h0
        inv = np.linalg.inv(base_L+lam*np.diag(pi0)+tau*np.diag(c))
        f = lam*inv@pi0
        q = np.minimum(1, 2*f)
        frozen = q.copy()
        base_u, _, base_a = walk(n, original, original, c, h0, x0, y0)
        wp = (base_a[:, 0]+base_a[:, 1])/np.sqrt(2)
        gbase = np.linalg.solve(np.eye(len(base_u))-z*base_u, (1-z)*wp)
        pbase = float(gbase@gbase)
        ctx = {'J': J, 'h0': h0, 'base_P_plus': pbase}
        check('base_plus_tiny', max(0, pbase-0.001), ctx)
        check('clipped_component_one', np.max(np.abs(q[:5]-1)), ctx)
        energy = float(q@base_L@q+tau*np.dot(c*q, q))
        check('clipped_base_budget', max(0, energy-16*pbase/h0), ctx)
        for name, edges, (x, y) in variants:
            _, L = laplacian(n, edges)
            for h in (1, 2, 4, 8):
                u, _, a = walk(n, original, edges, c, h, x, y)
                w = (a[:, 0]+a[:, 1])/np.sqrt(2)
                g = np.linalg.solve(np.eye(len(u))-z*u, (1-z)*w)
                pp = float(g@g)
                cctx = {**ctx, 'case': name, 'h': h, 'terminals': [x, y]}
                check('same_profile_unchanged', np.max(np.abs(q-frozen)), cctx)
                check('same_profile_pins', np.max(np.abs(q[[x, y]]-1)), cctx)
                trial = float(q@L@q+tau*np.dot(c*q, q))
                check('same_profile_variational_bound', max(0, pp-h*trial/4), cctx)
                check('same_clock_fourfold', max(0, pp-4*pbase), cctx)
                counts['clipped_variant_'+name] += 1
                examples.append({'case': 'clipped_'+name, 'h': h, 'J': J,
                                 'P_plus': pp, 'base_P_plus': pbase,
                                 'same_profile_upper': h*trial/4})
        examples.append({'case': 'base_clipped_profile', 'J': J, 'h0': h0,
                         'soft_f': f.tolist(), 'q': q.tolist(),
                         'base_P_plus': pbase, 'energy_plus_mass': energy})
    return {'counts': dict(sorted(counts.items())), 'max_errors': maxima,
            'examples': examples, 'failures': failures}


def main():
    result = run(); data = json.dumps(result, sort_keys=True, separators=(',', ':')).encode()
    result.update({'status': 'passed' if not result['failures'] else 'failures_found',
                   'scope': 'Finite deterministic floating-point tests only; not a proof.',
                   'python': platform.python_version(), 'numpy': np.__version__,
                   'threads': {k: os.environ.get(k) for k in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS')},
                   'command': COMMAND, 'tolerance': TOL,
                   'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   'replay_sha256': hashlib.sha256(data).hexdigest(),
                   'numpy_setup': 'Use a Python environment with NumPy installed, e.g. python3 -m venv .venv; .venv/bin/python -m pip install numpy; then run the command with .venv/bin/python3 in place of python3.',
                   'historical_diagnostic': {'invalid_check': 'absolute difference of P_plus and hard-pinned minimum energy',
                       'initial_failures': 48, 'example': {'case': 'connected', 'h': 1, 'J': 2, 'absolute_difference': 0.6750400297363754},
                       'resolution': 'hard-pinned energy is an upper bound, not an equality; equality holds for the soft-penalty minimizer'},
                   'conventions': {'slots': 'fixed original reciprocal ports; filtered edges leave null slots',
                       'limit': 'SVD projection onto ker(I-U), unconditional edge probabilities',
                       'reuse': 'q=min(1,2f) formed once from base soft minimizer with h0=8; unchanged for every pair, filter and smaller h at the same J',
                       'capacities': [4, 2, 4, 4, 1, 1],
                       'floating_point': 'absolute tolerance; pinv for isolated unpinned components'}})
    (ROOT/'results/preprint/capacity.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'source_sha256': result['source_sha256'],
                      'replay_sha256': result['replay_sha256'], 'counts': result['counts'],
                      'failures': len(result['failures'])}, indent=2))


if __name__ == '__main__': main()
