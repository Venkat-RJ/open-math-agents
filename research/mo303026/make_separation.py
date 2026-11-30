"""Emit integral supporting lines for the periodic eight-colouring."""
from itertools import product
from math import gcd
from pathlib import Path
from geometry import polygon

COLORS=[1,0,4,5,1,0,5,4,3,2,6,7,2,3,6,7,0,1,4,5,0,1,5,4,3,2,7,6,2,3,7,6]
def color(i,j,b):
    return COLORS[(i%4)*8+(j%4)*2+b]

def certificate(parity,b,dx,dy,k):
    P=polygon((parity,0,b))
    Q=polygon((parity+dx,dy,k))
    normals=sorted(product(range(-2,3),repeat=2),key=lambda p:sum(v*v for v in p))
    for x,y in normals:
        if gcd(x,y)!=1:continue
        hi=max(x*(u-4*parity)+y*v for u,v in P)
        lo=min(x*(u-4*parity)+y*v for u,v in Q)
        if lo>hi and (lo-hi)**2>=25*(x*x+y*y):
            return x,y,hi,lo-hi
    raise ValueError((parity,b,dx,dy,k))

header="""import Support
namespace CairoEight
open CairoGrid

def pigment (t : Tile) : Fin 8 :=
  let key := ((t.1%4).toNat*4+(t.2.1%4).toNat)*2+t.2.2.toNat
  match key with
"""
out=[header]
for i,c in enumerate(COLORS):
    out.append(f'  | {i} => {c}\n')
out.append('  | _ => 0\n\n')
out.append('def lineData (key : ℕ) : ℤ × ℤ × ℤ × ℤ := match key with\n')
rows={}
count=0
for i,j,b,dx,dy,k in product(range(4),range(4),range(2),range(-2,3),range(-2,3),range(2)):
    if (dx,dy,k)==(0,0,b) or color(i,j,b)!=color(i+dx,j+dy,k):continue
    parity=(i+j)%2
    key=((((parity*2+b)*5+dx+2)*5+dy+2)*2+k)
    rows[key]=certificate(parity,b,dx,dy,k)
    count+=1
for key,(x,y,m,g) in sorted(rows.items()):
    out.append(f'  | {key} => ({x},{y},{m},{g})\n')
out.append("""  | _ => (0,0,0,0)

def firstTile (i j : Fin 4) (b : Bool) : Tile := (i.val,j.val,b)
def secondTile (i j : Fin 4) (u v : Fin 5) (b : Bool) : Tile :=
  (i.val+(u.val:ℤ)-2,j.val+(v.val:ℤ)-2,b)

def witness (i j : Fin 4) (u v : Fin 5) (b k : Bool) : ℤ × ℤ × ℤ × ℤ :=
  let key := ((((i.val+j.val)%2*2+b.toNat)*5+u.val)*5+v.val)*2+k.toNat
  let (x,y,m,g) := lineData key
  (x,y,m+4*i.val*x+4*j.val*y,g)

def separates (t s : Tile) (w : ℤ × ℤ × ℤ × ℤ) : Prop :=
  let n := (w.1,w.2.1)
  let m := w.2.2.1
  let g := w.2.2.2
  0<g ∧ 0<n.1^2+n.2^2 ∧ 25*(n.1^2+n.2^2)≤g^2 ∧
  ∀ k, dot n (corner t k) ≤ m ∧ m+g ≤ dot n (corner s k)

instance (t s : Tile) (w : ℤ × ℤ × ℤ × ℤ) : Decidable (separates t s w) := by unfold separates; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem certificates : ∀ (i j : Fin 4) (u v : Fin 5) (b k : Bool),
    let t := firstTile i j b
    let s := secondTile i j u v k
    pigment t=pigment s → t≠s → separates t s (witness i j u v b k) := by decide

#print axioms certificates
end CairoEight
""")
Path(__file__).with_name('Lines.lean').write_text(''.join(out))
print(f'{len(rows)} supporting-line rows cover {count} neighbouring pairs of distinct equal-colour tiles.')
