import sys,itertools,pathlib
from check_faces import differences,faces
from minima import survivors
from math import atan2
def area(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def vertex(p, others):
 for a,b,c in itertools.combinations(others,3):
  if area(a,b,c)==0:continue
  turns=[area(a,b,p),area(b,c,p),area(c,a,p)]
  if min(turns)>=0 or max(turns)<=0:return False
 return True
m=3;n=6
grid=list(itertools.product(range(m+1),repeat=2))
pentagons=set()
for five in itertools.combinations(grid,5):
 if any(area(*tri)==0 for tri in itertools.combinations(five,3)): continue
 if not all(vertex(p,[q for q in five if q!=p]) for p in five): continue
 x=sum(p[0] for p in five);y=sum(p[1] for p in five)
 vertices=sorted(five,key=lambda p:atan2(5*p[1]-y,5*p[0]-x))
 star=[vertices[i] for i in [0,2,4,1,3]]
 assert not differences(faces(star))
 pentagons.add(five)
allowed={tuple(grid.index(pt) for pt in pts) for pts in survivors(m,n) if all(five not in pentagons for five in itertools.combinations(pts,5))}
actual={tuple(map(int,line.split())) for line in pathlib.Path(sys.argv[1]).read_text().splitlines()}
assert allowed==actual
print(len(pentagons),'strictly convex five-sets independently checked by exact face enumeration;',len(actual),'six-point survivors matched exactly')
