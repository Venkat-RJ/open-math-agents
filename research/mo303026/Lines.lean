import Support
namespace CairoEight
open CairoGrid

def pigment (t : Tile) : Fin 8 :=
  let key := ((t.1%4).toNat*4+(t.2.1%4).toNat)*2+t.2.2.toNat
  match key with
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 5
  | 4 => 1
  | 5 => 0
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 2
  | 10 => 6
  | 11 => 7
  | 12 => 2
  | 13 => 3
  | 14 => 6
  | 15 => 7
  | 16 => 0
  | 17 => 1
  | 18 => 4
  | 19 => 5
  | 20 => 0
  | 21 => 1
  | 22 => 5
  | 23 => 4
  | 24 => 3
  | 25 => 2
  | 26 => 7
  | 27 => 6
  | 28 => 2
  | 29 => 3
  | 30 => 7
  | 31 => 6
  | _ => 0

def lineData (key : ℕ) : ℤ × ℤ × ℤ × ℤ := match key with
  | 1 => (0,-1,0,8)
  | 5 => (-2,-1,2,12)
  | 9 => (-1,1,4,8)
  | 20 => (0,-1,0,5)
  | 28 => (0,1,3,5)
  | 41 => (0,-1,0,8)
  | 45 => (2,-1,2,12)
  | 49 => (1,1,4,8)
  | 50 => (-1,-1,4,8)
  | 54 => (-2,1,2,12)
  | 58 => (0,1,0,8)
  | 71 => (0,-1,3,5)
  | 79 => (0,1,0,5)
  | 90 => (1,-1,4,8)
  | 94 => (2,1,2,12)
  | 98 => (0,1,0,8)
  | 101 => (-1,-1,4,8)
  | 104 => (-1,0,3,5)
  | 109 => (-1,1,4,8)
  | 121 => (1,-2,2,12)
  | 129 => (1,2,2,12)
  | 141 => (1,0,0,8)
  | 144 => (1,0,0,5)
  | 149 => (1,0,0,8)
  | 150 => (-1,0,0,8)
  | 155 => (-1,0,0,5)
  | 158 => (-1,0,0,8)
  | 170 => (-1,-2,2,12)
  | 178 => (-1,2,2,12)
  | 190 => (1,-1,4,8)
  | 195 => (1,0,3,5)
  | 198 => (1,1,4,8)
  | _ => (0,0,0,0)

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
