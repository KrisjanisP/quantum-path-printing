#!/usr/bin/env python3
"""Finite ideal-oracle portal experiment; empirical falsification, not a proof."""
import hashlib, heapq, json, math, platform, random
from collections import Counter, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SEED = 428021

def route(n, edges, ids, s, t):
    adj = [[] for _ in range(n)]
    for i in ids:
        u,v = edges[i]; adj[u].append((v,i)); adj[v].append((u,i))
    q = deque([s]); prev = {s: None}
    while q and t not in prev:
        u = q.popleft()
        for v,i in adj[u]:
            if v not in prev: prev[v] = (u,i); q.append(v)
    if t not in prev: return None
    vs, es = [t], []
    while vs[-1] != s:
        u,i = prev[vs[-1]]; vs.append(u); es.append(i)
    return vs[::-1], es[::-1]

def resistance(n, edges, ids, s, t):
    if s == t: return 0.0
    adj = [[] for _ in range(n)]
    for i in ids:
        u,v = edges[i]; adj[u].append(v); adj[v].append(u)
    comp = {s}; q = deque([s])
    while q:
        for v in adj[q.popleft()]:
            if v not in comp: comp.add(v); q.append(v)
    if t not in comp: return math.inf
    verts = sorted(comp - {t}); ix = {v:i for i,v in enumerate(verts)}
    lap = [[0.0]*len(verts) for _ in verts]
    for u in verts:
        lap[ix[u]][ix[u]] = len(adj[u])
        for v in adj[u]:
            if v != t: lap[ix[u]][ix[v]] -= 1
    rhs = [0.0]*len(verts); rhs[ix[s]] = 1.0
    # Grounded Laplacian is positive definite; Gaussian elimination.
    for i in range(len(verts)):
        pivot = lap[i][i]
        for j in range(i+1, len(verts)):
            mult = lap[j][i]/pivot
            for k in range(i+1, len(verts)): lap[j][k] -= mult*lap[i][k]
            rhs[j] -= mult*rhs[i]
    sol = [0.0]*len(verts)
    for i in range(len(verts)-1,-1,-1):
        sol[i] = (rhs[i]-sum(lap[i][j]*sol[j] for j in range(i+1,len(verts))))/lap[i][i]
    return sol[ix[s]]

def tree(n, edges, ids, ranks):
    parent = list(range(n)); out = []
    def find(x):
        while x != parent[x]: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for i in sorted(ids, key=lambda x: ranks[x]):
        u,v = edges[i]; u,v = find(u),find(v)
        if u != v: parent[u] = v; out.append(i)
    return out

def prefix_route(n, edges, ids, ranks, s, t):
    """Regenerate a Kruskal path using only ordered-prefix connectivity."""
    ordered=sorted(ids, key=lambda i:ranks[i])
    def rec(x,y):
        if x==y: return [x],[]
        lo,hi=0,len(ordered)
        while lo<hi:
            mid=(lo+hi)//2
            if route(n,edges,ordered[:mid],x,y) is None: lo=mid+1
            else: hi=mid
        if lo==0 or route(n,edges,ordered[:lo],x,y) is None: return None
        e=ordered[lo-1]; u,v=edges[e]
        if route(n,edges,ordered[:lo-1],x,u) is None: u,v=v,u
        assert route(n,edges,ordered[:lo-1],x,u) is not None
        left=rec(x,u); right=rec(v,y)
        return left[0]+right[0], left[1]+[e]+right[1]
    return rec(s,t)

def graph(kind, skew, attachment):
    edges=[]; n=2
    def line(u,v,length):
        nonlocal n
        for _ in range(length-1): edges.append((u,n)); u=n; n+=1
        edges.append((u,v))
    if kind == 'bridge':
        edges.append((0,1))
    elif kind == 'cycle':
        line(0,1,1); line(0,1,25 if skew else 3)
    elif kind == 'theta':
        for length in ([3,3,3] if not skew else [2,5,11]): line(0,1,length)
    elif kind == 'diamond':
        # Two triangles sharing an edge, plus a long return ear.
        n=4; edges.extend([(0,2),(2,1),(0,3),(3,1),(2,3)])
        line(0,1,12 if skew else 6)
    elif kind == 'ladder':
        n=8; edges.extend([(i,i+1) for i in range(3)] + [(i,i+1) for i in range(4,7)] + [(i,i+4) for i in range(4)])
        # opposite ladder corners
        edges = [(1 if x==7 else 7 if x==1 else x, 1 if y==7 else 7 if y==1 else y) for x,y in edges]
    else:
        for length in ([2]*5 if not skew else [2,3,4,7,10]): line(0,1,length)
    block = set(range(len(edges))); w = len(edges)-n+1
    a,b=0,1
    if attachment:
        # A hanging tail at a degree-at-most-two block vertex, preserving terminals.
        degrees=[sum(v in e for e in edges) for v in range(n)]
        anchor=next((v for v in range(n) if degrees[v]<=2),0)
        x=n; n+=1; edges.append((anchor,x))
    return n,edges,block,w,a,b

def run():
    rng=random.Random(SEED); counts=Counter(); failures=[]; examples={}; groups={}; aborts=[]
    def check(ok,label,ctx):
        counts['check_'+label]+=1
        if not ok: failures.append({'check':label,**ctx}); counts['failure_'+label]+=1
    for kind in ('theta','ladder','diamond','multipath','cycle','bridge'):
      for skew in (False,True):
       for attachment in (False,True):
        for threshold in (1,2,4,8):
         for factor in (1,2):
          for stress in ('theory','forced'):
           for trial in range(3):
            before=counts.copy()
            group=('theory' if stress=='theory' and threshold in (4,8) else 'stress')+f'_p0-{stress}_threshold-{threshold}_inspect-{factor}'
            n,edges,block,w,a,b=graph(kind,skew,attachment); m=len(edges); allids=set(range(m))
            d=len(route(n,edges,allids,a,b)[1]); H=2**(d-1).bit_length(); B=2**(4*w+7).bit_length(); A=2**(math.ceil(math.log(2*n)**4)-1).bit_length()
            p0=1/(64*B*H) if stress=='theory' else 0.25
            case=f'{kind}-{skew}-{attachment}-T{threshold}-I{factor}-{stress}-{trial}'
            ctx={'case':case,'n':n,'edges':edges,'block':sorted(block),'a':a,'b':b,'H':H,'A':A,'B':B,'p0':p0}
            counts['cases']+=1; counts['family_'+kind]+=1; counts['mode_'+stress]+=1
            degree=[sum(v in edges[i] for i in block) for v in range(n)]
            counts['block_degree3' if max(degree)<=3 else 'block_arbitrary_degree']+=1
            check(w==len(block)-len({v for i in block for v in edges[i]})+1,'block_rank',ctx)
            for i in block:
                check((route(n,edges,block-{i},*edges[i]) is not None)==(w>0),'block_edge_connectivity',ctx)
            F=set(); restarts=0; finished=False; pair_outcomes=set()
            def pair(u,v,D,seed):
                local=random.Random(seed); ranks=[local.random() for _ in edges]
                allowed={i for i in D if ranks[i]<1-p0}; Q=route(n,edges,tree(n,edges,allowed,ranks),u,v)
                if Q is None: counts['thin_disconnected']+=1; pair_outcomes.add('disconnected'); return None,None
                counts['thin_connected']+=1; pair_outcomes.add('connected')
                vs,es=Q
                # At each level, find the first cut on the current remainder using
                # binary search for a connecting rank-prefix, then orient and move left.
                def descend(vs,es,p):
                    if not es: return None
                    if len(es)==1: counts['singleton_edge_pieces']+=1
                    pn=min(1.,2*p); retained={i for i in D if ranks[i]<1-pn}
                    start=0
                    while start<len(es):
                        z,t=vs[start],vs[-1]
                        if route(n,edges,retained,z,t) is not None:
                            return descend(vs[start:],es[start:],pn) if pn<1 else None
                        end=len(es)
                        while True:
                            x,y=vs[start],vs[end]
                            ordered=sorted(retained,key=lambda i:ranks[i]); lo,hi=0,len(ordered)
                            while lo<hi:
                                mid=(lo+hi)//2
                                if route(n,edges,ordered[:mid],x,y) is None: lo=mid+1
                                else: hi=mid
                            # Their connection in the p-parent forest exists, but
                            # may not exist at p'; use parent-level prefixes instead.
                            if lo>len(ordered) or route(n,edges,ordered[:lo],x,y) is None:
                                ordered=sorted((i for i in D if ranks[i]<1-p),key=lambda i:ranks[i]); lo,hi=0,len(ordered)
                                while lo<hi:
                                    mid=(lo+hi)//2
                                    if route(n,edges,ordered[:mid],x,y) is None: lo=mid+1
                                    else: hi=mid
                            e=ordered[lo-1]; k=es.index(e,start,end)
                            # strict-prefix connectivity orients the tree edge
                            tail=vs[k]; head=vs[k+1]
                            check(route(n,edges,ordered[:lo-1],x,tail) is not None and route(n,edges,ordered[:lo-1],x,head) is None,'prefix_orientation',ctx)
                            if route(n,edges,retained,x,tail) is None: end=k
                            else: break
                        check(all(route(n,edges,retained,vs[j],vs[j+1]) is not None for j in range(start,k)),'first_cut',ctx)
                        counts['cuts']+=1
                        if len(es[start:])==1: counts['singleton_remainder_cuts']+=1
                        L=B*A/p
                        check(len(es[start:])<=L+1e-9,'piece_length_bound',ctx)
                        alt=resistance(n,edges,D-{e},z,t)
                        actual=len(es[start:]); limit=(actual if threshold==1 else threshold*L)
                        if alt <= limit+1e-9:
                            counts['returned_cut']+=1
                            check(e in block,'returned_in_main_block',{**ctx,'edge':e,'pair':[u,v]})
                            check(route(n,edges,D-{e},*edges[e]) is not None,'returned_nonbridge',{**ctx,'edge':e})
                            return e
                        counts['forced_cuts']+=1
                        shortest=route(n,edges,D,z,t); without=route(n,edges,D-{e},z,t)
                        check(without is None or len(without[1])>len(shortest[1]),'forced_all_shortest',{**ctx,'edge':e,'pair':[z,t],'alt_R':alt,'threshold':limit})
                        dist=lambda x,y: len(route(n,edges,D,x,y)[1])
                        check(dist(z,tail)+1+dist(head,t)==len(shortest[1]),'forced_orientation',{**ctx,'edge':e})
                        got=descend(vs[start:k+1],es[start:k],pn) if pn<1 else None
                        if got is not None:return got
                        start=k+1
                    return None
                found=descend(vs,es,p0)
                if found is not None:return None,found
                shortest=route(n,edges,D,u,v)
                check(len(es)==len(shortest[1]),'completed_Q_shortest',{**ctx,'pair':[u,v],'Q':vs,'bfs':shortest[0]})
                counts['completed_pairs']+=1
                return len(es),None
            while True:
                D=allids-F; Z=sorted({a,b}|{v for i in F for v in edges[i]}); dist={a:0}; parents={}; heap=[(0,a)]; settled=set(); new=None; aborted=False
                while heap and new is None and not aborted:
                    du,u=heapq.heappop(heap)
                    if u in settled: continue
                    settled.add(u)
                    for v in Z:
                        if v in settled or u==v:continue
                        e=next((i for i in F if set(edges[i])=={u,v}),None)
                        if e is not None:
                            cost=1; pointer=('F',e)
                        else:
                            R=resistance(n,edges,D,u,v)
                            if R>factor*H+1e-9: counts['far_portal_pairs']+=1; continue
                            if R>H+1e-9:counts['extra_inspected']+=1
                            attempted=[]
                            for attempt in range(16):
                                seed=rng.getrandbits(64); attempted.append(seed); cost,new=pair(u,v,D,seed)
                                if new is not None or cost is not None: break
                                counts['retry_thinning']+=1
                            pointer=('Q',seed)
                            if new is not None:break
                            if cost is None:
                                counts['aborted_exhausted_'+stress]+=1
                                aborts.append({**ctx,'pair':[u,v],'resistance':R,'F':sorted(F),'attempted_seeds':attempted})
                                aborted=True; break
                        if du+cost<dist.get(v,math.inf):
                            dist[v]=du+cost; parents[v]=(u,pointer); heapq.heappush(heap,(du+cost,v)); counts['winning_parent_updates']+=1
                if aborted:
                    if len(pair_outcomes)==2: counts['mixed_outcomes_cases']+=1
                    break
                if new is not None:
                    if new in F: check(False,'fresh_deletion',ctx); break
                    F.add(new); restarts+=1; counts['restarts']+=1
                    check(restarts<=w,'restart_rank_bound',{**ctx,'F':sorted(F),'w':w})
                    if restarts>w:break
                    continue
                if b not in dist:
                    counts['no_route_after_thinning']+=1; counts['no_route_'+stress]+=1
                    check(False,'portal_graph_disconnected',ctx)
                    if len(pair_outcomes)==2: counts['mixed_outcomes_cases']+=1
                    break
                # Replay winning seeds and F pointers, without fresh random choices.
                pieces=[]; v=b
                while v!=a:
                    u,pointer=parents[v]
                    if pointer[0]=='F': segment=([u,v],[pointer[1]])
                    else:
                        local=random.Random(pointer[1]); ranks=[local.random() for _ in edges]
                        allowed={i for i in D if ranks[i]<1-p0}
                        segment=prefix_route(n,edges,allowed,ranks,u,v)
                        counts['prefix_replay_segments']+=1
                    if segment is None: check(False,'replay_connected',ctx); break
                    pieces.append(segment); v=u
                pieces.reverse()
                vertices=[a]; used=[]
                for vs,es in pieces:
                    check(vs[0]==vertices[-1],'replay_join',ctx)
                    vertices.extend(vs[1:]); used.extend(es)
                length=len(used); bfs=route(n,edges,allids,a,b)
                valid=(vertices[0]==a and vertices[-1]==b and len(set(vertices))==len(vertices)
                       and len(vertices)==len(used)+1 and all(x!=y and set(edges[e])=={x,y}
                           for x,y,e in zip(vertices,vertices[1:],used)))
                check(valid,'final_sequence_simple_adjacent',{**ctx,'vertices':vertices,'edges_used':used})
                check(v==a and length==dist[b] and length==len(bfs[1]),'final_route_shortest',{**ctx,'length':length,'distance':len(bfs[1]),'F':sorted(F),'parents':parents})
                if len(pair_outcomes)==2: counts['mixed_outcomes_cases']+=1
                if length!=len(bfs[1]): counts['route_mismatch_'+stress]+=1
                counts['finished']+=1; counts['finished_with_restarts' if restarts else 'finished_without_restarts']+=1
                if restarts and 'restart' not in examples:examples['restart']={**ctx,'F':sorted(F),'distance':d}
                finished=True; break
            groups.setdefault(group,Counter()).update(counts-before)
    return {'counts':dict(sorted(counts.items())),'groups':{k:dict(sorted(v.items())) for k,v in sorted(groups.items())},'failures':failures,'aborted_trials':aborts,'examples':examples}

def main():
    result=run(); data=json.dumps(result,sort_keys=True,separators=(',',':')).encode()
    result.update({'status':'passed' if not result['failures'] else 'failures_found','scope':'Finite ideal resistance and seeded Kruskal oracle checks, not a proof. Forced p0 is outside the theorem regime.','seed':SEED,'rng':'random.Random (MT19937)','python':platform.python_version(),'command':'OPENBLAS_NUM_THREADS=1 python3 -B src/portal_experiment.py','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'replay_sha256':hashlib.sha256(data).hexdigest(),'conventions':{'ranks':'independent uniform ranks; delete rank >= 1-p; seeded separately per pair','thresholds':'actual remainder length and 2L_p are stress; 4L_p exact and 8L_p gray-zone SMALL are theoretical','inspection':'all resistance <= H or <= 2H by variant','length_bound':'L_p=B*A/p; B=ceil_power2(4w+8), A=ceil_power2(ln(2n)^4), H=ceil_power2(d)','prefix':'binary search first connecting rank prefix at parent level and strict-prefix orientation; move left until first child cut','attachments':'hanging tail at a block vertex; terminals remain inside block', 'retry':'16 fresh independent hashes then abort trial, never omit a SMALL pair', 'replay':'winning seeds regenerated by recursive strict-prefix connectivity'}})
    (ROOT/'results/preprint/portal.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'source_sha256':result['source_sha256'],'replay_sha256':result['replay_sha256'],'counts':result['counts'],'failures':len(result['failures'])},indent=2))
if __name__=='__main__':main()
