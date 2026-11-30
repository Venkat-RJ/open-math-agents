import itertools,random,sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_faces import faces, cycles, sites, differences
from shapely import MultiLineString, unary_union
from shapely.ops import polygonize
rand=random.Random(381751)
count=0
colored=0
samples=list(cycles(sites(6)))
for _ in range(500):
 pts=tuple(rand.sample(list(itertools.product(range(5),repeat=2)),rand.randrange(4,8)))
 samples.append(pts)
for loop in samples:
 exact=faces(loop,require_proper=False)
 trace=unary_union(MultiLineString([(a,b) for a,b in zip(loop,loop[1:]+loop[:1])]))
 other=[f for f in polygonize(trace) if f.area>1e-10]
 assert len(exact)==len(other),(loop,exact,[f.area for f in other])
 a=sorted(float(e[1])/2 for e in exact); b=sorted(f.area for f in other)
 assert all(abs(u-v)<1e-8 for u,v in zip(a,b)),(loop,a,b)
 count+=1
 if len(other)<=12:
  colors=set()
  for mask in range(1<<len(other)):
   if all(((mask>>i)^(mask>>j))&1 or not f.intersects(g) for i,f in enumerate(other) for j,g in enumerate(other[:i])):
    colors.add(round(2*sum(f.area*(1 if (mask>>i)&1 else -1) for i,f in enumerate(other)),7))
  assert colors=={round(float(x),7) for x in differences(exact)},(loop,colors,differences(exact))
  colored+=1
print(f'GEOS independently matched bounded face counts and all areas on {count} cycles. All possible coloring differences agreed on {colored}.')
