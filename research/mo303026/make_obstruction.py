"""Generate integral certificates strictly inside the eleven candidate tiles."""
from geometry import BASE,rot,bounds
from itertools import combinations,product
from pathlib import Path

NODES=[(0,1,1),(0,2,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1),(1,2,0),(1,2,1),(2,0,0),(2,1,0),(2,2,1)]
DEN=500

def samples(t):
    i,j,b=t
    angle=(i+j)%2+2*b
    for v,w in zip(BASE,BASE[1:]+BASE[:1]):
        for k in range(5):
            # 99/100 of a side point and 1/100 of the interior point (0,1).
            x=99*((5-k)*v[0]+k*w[0])
            y=99*((5-k)*v[1]+k*w[1])+5
            xx,yy=rot((x,y),angle)
            yield (xx+DEN*4*i,yy+DEN*4*j)

def dist(pair):
    a,b=pair
    return (a[0]-b[0])**2+(a[1]-b[1])**2

def emit():
    cfg=[]
    for i,j in combinations(range(11),2):
        lower,upper=bounds(NODES[i],NODES[j])
        if lower<16<upper:
            pairs=list(product(samples(NODES[i]),samples(NODES[j])))
            near=min(pairs,key=dist);far=max(pairs,key=dist)
            assert dist(near)<16*DEN**2 and dist(far)>35*DEN**2
            cfg.append((i,j,near+far))
    lines=['import Cells','','namespace CairoObstruction','open CairoGrid Finset',
           'def tile (i : Fin 11) : Tile := match i.val with']
    for i,(a,b,c) in enumerate(NODES):
        lines.append(f'  | {i if i!=10 else "_"} => ({a},{b},{str(bool(c)).lower()})')
    lines.extend(['','abbrev Four := Dot ℤ × Dot ℤ × Dot ℤ × Dot ℤ',
                  'def cert (i j : Fin 11) : Option Four := match i.val,j.val with'])
    for i,j,vs in cfg:
        vals=','.join(f'({x},{y})' for x,y in vs)
        lines.append(f'  | {i},{j} => some ({vals})')
    lines+=['  | _,_ => none','','end CairoObstruction','']
    Path(__file__).with_name('Witnesses.lean').write_text('\n'.join(lines))

if __name__=='__main__':emit()
