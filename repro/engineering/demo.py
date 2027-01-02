"""Build the offline viewer from a single, explicitly selected replay."""
from pathlib import Path
import sys,gzip,csv,json
from study import HERE,OLD,table,ex
case='32-uniform-2-1'
n=32
m=n+1
raw=next(r for r in map(json.loads,open(OLD/'inputs.jsonl')) if (r['n'],r['seed'],r['model'],r['stretch'])==(32,2,'uniform',1))
xy=raw['coordinates']
guarded=next(x for x in table('alternatives.csv') if x['run_id']==case+'-guarded')
ext=bytes.fromhex(guarded['outside_hex'])
common=set(map(tuple,raw['start']))&set(map(tuple,raw['end']))
C=[max(a,b)+c for a,b,c in zip(*[ex.levels(x,n) for x in (raw['start'],raw['end'])],ext)]
B=max(C)
assert B==24
obj={'xy':xy,'ext':list(ext),'cap':B+1,'individual':[v+1 for v in C],'paths':[]}
for method in ('guarded','common_joint','common_individual'):
    fname=OLD/'alternative-states.csv.gz' if method=='guarded' else HERE/'results'/'states.csv.gz'
    fixed=set(map(tuple,raw['fixed'])) if method=='guarded' else common
    mesh=ex.Mesh(xy,n,set(map(tuple,raw['start'])))
    states=[]
    with gzip.open(fname,'rt') as stream:
        for r in csv.DictReader(stream):
            if r['run_id']!=case+'-'+method:continue
            add=None
            if int(r['step'])>0:
                rem,add=[(int(r[k+'_a']),int(r[k+'_b'])) for k in ('removed','added')]
                mesh.flip((rem,add),fixed)
            d=bytes.fromhex(r['inside_hex'])
            q=[x+y for x,y in zip(d,ext)]
            gaps=[x-y for x,y in zip(q,C)]
            info=[]
            for values in (q,gaps):
                i=values.index(max(values))
                (a,b),end,signs=mesh.rays[i]
                tris=[]
                while (c:=mesh.third[a][b])>=0:
                    tris.append([a,b,c])
                    if signs[c]:a=c
                    else:b=c
                assert len(tris)==q[i] and (a,b)==end
                info.append([i,q[i],gaps[i],tris])
            states.append(dict(tri=sorted(t for t in mesh.triangles if max(t)<m),add=add,info=info))
    assert states
    obj['paths'].append(dict(fixed=sorted(fixed),states=states))
html=(HERE/'viewer.template').read_text().replace('REPLAY_DATA',json.dumps(obj,separators=(',',':')))
((Path(sys.argv[1]) if len(sys.argv)>1 else HERE)/'CAGD-Flip-Replay.html').write_text(html)
