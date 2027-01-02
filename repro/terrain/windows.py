"""Triangulated height fields, real raster elevations on controlled supports."""
import csv, gzip, hashlib, io, json, math, sys
from itertools import combinations
from pathlib import Path
from statistics import median
import numpy as np
import matplotlib
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'engineering'))
from study import pp, plan, ex, schedule
from online import Guard
DIGEST='d493f50a33e82a4420494c54d1fca1539d177bdc27ab190bc5fe6e92f62fb637'

def grid():
    f=Path(matplotlib.get_data_path())/'sample_data'/'jacksboro_fault_dem.npz'
    if hashlib.sha256(f.read_bytes()).hexdigest()!=DIGEST:
        raise RuntimeError('Use the Jacksboro sample from Matplotlib 3.10.8')
    return np.load(f,allow_pickle=False)['elevation'].astype(float)

def patch(n):
    # The same perturbed convex support at each location.  Coordinate
    # units: 2 million per column and 2.5 million per row, y pointing north.
    p=ex.coordinates(n,0,1)
    q=p[:n+1]
    u=np.array(q,dtype=np.float64)/[2e6,-2.5e6]
    lower=np.floor(u).astype(int)
    frac=u-lower
    bases=[(x,y) for y in (24+49*j for j in range(7)) for x in (25+50*i for i in range(8))]
    pos=np.array(bases,dtype=int)
    img=grid()
    z=np.zeros((len(bases),n+1))
    stencil=set()
    for i in (0,1):
        for j in (0,1):
            a,b=(lower+[i,j]).T
            stencil.update(zip(a,b))
            f=(1-np.abs(frac[:,0]-i))*(1-np.abs(frac[:,1]-j))
            z+=f*img[pos[:,1,None]+b,pos[:,0,None]+a]
    # Neither training nor test nodes are used to interpolate the boundary.
    candidates=[]
    tests=[]
    for x in range(-21,22):
        for y in range(-17,18):
            r=(x*2000000,-y*2500000)
            if (x,y) not in stencil and all(ex.orient(q[j-1],q[j],r)>0 for j in range(n+1)):
                candidates.append((x,y))
                tests.append((x+y)%2==1)
    offsets=np.array(candidates)
    x,y=offsets.T
    heights=img[pos[:,1,None]+y,pos[:,0,None]+x]
    pts=offsets*np.array([2000000,-2500000],dtype=np.int64)
    tri=list(combinations(range(n+1),3))
    test=np.array(tests)
    def area(i,j):
        (a,b),(c,d)=q[i],q[j]
        return (c-a)*(pts[:,1]-b)-(d-b)*(pts[:,0]-a)
    edge={e:area(*e) for e in combinations(range(n+1),2)}
    assert all(not np.any(vals==0) for vals in edge.values())
    train_count,test_count=(~test).sum(),test.sum()
    # Sum residuals in all 56 windows together. Barycentric coordinates
    # depend on the support only. Membership uses signed integer areas.
    table={}
    for i,j,k in tri:
        w1,w2,w3=edge[j,k],-edge[i,k],edge[i,j]
        mask=(w1>0)&(w2>0)&(w3>0)
        area2=ex.orient(q[i],q[j],q[k])
        b=(w1[mask]*z[:,i,None]+w2[mask]*z[:,j,None]+w3[mask]*z[:,k,None])/area2
        err=(heights[:,mask]-b)**2
        seen=test[mask]
        def length(a,b):
            return (q[a][0]-q[b][0])**2+(q[a][1]-q[b][1])**2
        length2=sorted([length(i,j),length(j,k),length(i,k)])
        angle=math.degrees(math.atan2(2*area2,length2[1]+length2[2]-length2[0]))
        table[i,j,k]=(np.rint(err[:,~seen].sum(axis=1)*1e6).astype(np.int64),
                      sum(length2),err[:,seen].sum(axis=1),angle,int(seen.sum()),int((~seen).sum()))
    return p,table,bases,z,int(train_count),int(test_count)

def fit(tab,n,row):
    # DP on all root triangles. Ties: squared perimeter-edge sum, split index.
    dp={(a,a+1):(0,0,a) for a in range(n)}
    for length in range(2,n+1):
        for i in range(n+1-length):
            j=i+length
            def option(k):
                left=dp[i,k]
                right=dp[k,j]
                t=tab[i,k,j]
                return left[0]+right[0]+int(t[0][row]),left[1]+right[1]+t[1],k
            r,d,k=min(option(k) for k in range(i+1,j))
            dp[i,j]=(r,d,(dp[i,k][2],dp[k,j][2]))
    return dp[0,n]

def tree(n,diags):
    a=ex.links(list(range(n+1)),diags)
    def rec(i,j):
        if j==i+1:return i
        k,=[k for k in a[i]&a[j] if i<k<j]
        return (rec(i,k),rec(k,j))
    out=rec(0,n)
    assert pp.diagonals(out)==diags
    return out

def substitute(src,dst,fixed,w,backup,other):
    """Offer each cell the corresponding subsequence of the Lawson path."""
    n=len(w)
    H=max(max(a+x for a,x in zip(ex.levels(ds,n),w)) for ds in (src,dst))
    current=set(src)
    best=[]
    origin=[]
    for v,a,b in schedule(n,fixed,src,dst,w):
        active=set(combinations(v,2))-ex.boundary(v)
        old=[m for m in backup if m[0] in active]
        cand=[m for m in other if m[0] in active]
        origin.extend(old)
        target=(current-a)|b
        trial=Guard(current,fixed,[H+1-x for x in w])
        if len(cand)<len(old) and all(trial.try_flip(*m) for m in cand):
            assert trial.current==target
            best.extend(cand)
        else:
            best.extend(old)
        current=target
    assert current==dst and origin==backup and len(best)<=len(backup)
    return best


def run():
    rows=[]
    files=[]
    trace=io.StringIO()
    writer=csv.writer(trace,lineterminator='\n')
    writer.writerow('case method step remove_a remove_b insert_a insert_b depths_hex locked_lost stable_faces_lost rmse min_angle_deg'.split())
    for n in (16,32):
        p,tab,centers,z,nt,nv=patch(n)
        vert=list(range(n+1))
        _,src=ex.hub_path(vert,{(0,j) for j in range(2,n)},p)
        s=tree(n,src)
        print(n,len(centers),nt,nv,flush=True)
        for row,(cx,cy) in enumerate(centers):
            objective,_,t=fit(tab,n,row)
            dst=pp.diagonals(t)
            fixed=src&dst
            case=f'{n}-{row:02d}'
            limit=[max(a,b) for a,b in zip(ex.levels(src,n),ex.levels(dst,n))]
            b=max(limit)
            ext=ex.Mesh(p,n,src).walks()[1]
            B=max(x+y for x,y in zip(limit,ext))
            base=ex.via(vert,src,dst,p,None)
            assert all(x not in fixed for x,y in base)
            joint=[max(0,a+b-B) for a in ext]
            strict=[b-x for x in limit]
            plans={'lawson':base}
            for name,lock,w in [('open',set(),[0]*n),('locked',fixed,[0]*n),
                                ('joint',fixed,joint),('individual',fixed,strict)]:
                plans[name]=plan(s,t,lock,w,verify=True)[0]
            for mode,w in [('joint',joint),('individual',strict)]:
                plans[mode+'_offer']=substitute(src,dst,fixed,w,plans[mode],base)
            def faces(m):return {e for e in m.triangles if max(e)<=n}
            stable=faces(ex.Mesh(p,n,src))&faces(ex.Mesh(p,n,dst))
            assert sum(int(tab[e][0][row]) for e in faces(ex.Mesh(p,n,dst)))==objective
            files.append(dict(case=case,center=[cx,cy],n=n,coordinates=p,z=z[row].tolist(),
                  train=nt,test=nv,start=sorted(src),end=sorted(dst),fixed=sorted(fixed),
                  outside=list(ext),objective=objective))
            for name,moves in plans.items():
                chosen=fixed if name!='open' else set()
                mesh=ex.Mesh(p,n,src)
                curr=set(src)
                values=[]
                if name!='lawson':
                    costs={'open':[0]*n,'locked':[0]*n,'joint':joint,'individual':strict}[name.removesuffix('_offer')]
                    monitor=Guard(src,chosen,[b+1-x for x in costs])
                lost=set()
                erased=set()
                for j,move in enumerate([None]+moves):
                    change=['']*4
                    if j>0:
                        if name!='lawson':assert monitor.try_flip(*move)
                        mesh.flip(move,chosen)
                        ex.apply(curr,move)
                        change=[*move[0],*move[1]]
                    depth,outer=mesh.walks()
                    assert depth==ex.levels(curr,n) and outer==ext and chosen<=curr
                    f=faces(mesh)
                    assert sum(tab[e][4] for e in f)==nv and sum(tab[e][5] for e in f)==nt
                    lost.update(fixed-curr)
                    erased.update(stable-f)
                    rmse=math.sqrt(math.fsum(tab[e][2][row] for e in sorted(f))/nv)
                    angle=min(tab[e][3] for e in f)
                    values.append((max(depth),max(x+y for x,y in zip(depth,ext)),max(x-y for x,y in zip(depth,limit)),rmse,angle))
                    writer.writerow([case,name,j,*change,bytes(depth).hex(),len(fixed-curr),len(stable-f),f'{rmse:.8f}',f'{angle:.8f}'])
                mesh.validate(dst)
                assert curr==dst
                local,full,delta,rms,ang=map(list,zip(*values))
                assert name=='lawson' or max(local)<=b+1
                if name.startswith(('joint','individual')):assert max(full)<=B+1
                if name.startswith('individual'):assert max(delta)<=1
                rows.append(dict(case=case,n=n,method=name,b=b,B=B,flips=len(moves),common=len(fixed),stable=len(stable),
                                 lost=len(lost),erased=len(erased),local_extra=max(local)-b,
                                 full_extra=max(full)-B,exit_extra=max(delta),rmse_s=f'{rms[0]:.8f}',
                                 rmse_t=f'{rms[-1]:.8f}',rmse_max=f'{max(rms):.8f}',peak_ratio=f'{max(rms)/max(rms[0],rms[-1]):.8f}',
                                 angle_ends=f'{min(ang[0],ang[-1]):.8f}',angle_min=f'{min(ang):.8f}',walks=n*len(values)))
    return rows,files,trace.getvalue()

def summary(rows):
    lines=['n method pairs flips common_hit lost_any stable_hit erased_any patch_fail mesh_fail exit_fail med_s med_t med_peak med_ratio peak_over_1.1 angle_loss walks']
    for g in (16,32,0):
        for method in dict.fromkeys(x['method'] for x in rows):
            a=[r for r in rows if (not g or g==int(r['n'])) and r['method']==method]
            def tot(k):return sum(int(r[k]) for r in a)
            def above(k,q):return sum(float(r[k])>q for r in a)
            line=[g or 'all',method,len(a),tot('flips'),
                  *[above(k,0) for k in ('common','lost','stable','erased')],
                  *[above(k,1) for k in ('local_extra','full_extra','exit_extra')],
                  *[f'{median(float(r[k]) for r in a):.4f}' for k in ('rmse_s','rmse_t','rmse_max','peak_ratio')],
                  above('peak_ratio',1.1),sum(float(k['angle_min'])+1e-6<float(k['angle_ends']) for k in a),tot('walks')]
            lines.append(' '.join(map(str,line)))
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    rows,inputs,traces=run()
    table=io.StringIO()
    w=csv.DictWriter(table,fieldnames=rows[0],lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    report=summary(rows)
    print(report,end='')
    for name,content in [('runs.csv',table.getvalue()),('summary.txt',report),('traces.csv.gz',traces),
                         ('inputs.jsonl',''.join(json.dumps(x,separators=(',',':'))+'\n' for x in inputs))]:
        dest=HERE/name
        raw=content.encode()
        if '--write' in sys.argv:
            dest.write_bytes(gzip.compress(raw,mtime=0) if name.endswith('.gz') else raw)
        else:
            check=dest.read_bytes()
            if name.endswith('.gz'):check=gzip.decompress(check)
            assert check==raw,name
