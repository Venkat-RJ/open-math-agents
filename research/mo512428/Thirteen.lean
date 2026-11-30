import Mathlib

namespace ThirteenTriangles

/-- Consecutive edges in clockwise order are `source`, `outer` and `-target`. -/
structure Sector where
  source : ℕ
  outer : ℤ
  target : ℕ
  deriving DecidableEq, Repr

def tiles : List Sector := [
  ⟨3,-1,4⟩, ⟨3,-2,4⟩,
  ⟨4,-2,5⟩, ⟨4,1,9⟩,
  ⟨5,1,6⟩, ⟨9,1,10⟩,
  ⟨6,-1,7⟩, ⟨6,-2,7⟩, ⟨10,-1,11⟩, ⟨10,-2,11⟩,
  ⟨7,2,8⟩, ⟨11,-1,8⟩,
  ⟨8,2,3⟩]

theorem thirteen : tiles.Nodup ∧ tiles.length = 13 := by decide

/-- The offset is measured along the clockwise boundary of the hexagon.
The charge is positive for `true` and negative for `false`. -/
def mark (offset charge : Bool) : ℤ :=
  (if offset then 1 else -1) * (if offset == charge then 1 else 2)

def permits (active charge choice : Bool) : Prop := active = true → charge = choice

/-- A matching signed pair is exactly a continuous black-line crossing with the
opposite-charge requirement whenever BOTH clockwise charges are present. -/
theorem edge_rule (o p a b c d : Bool) :
    (∃ x y : Bool, permits a c x ∧ permits b d y ∧ mark o x + mark p y = 0) ↔
    o ≠ p ∧ (a = true → b = true → c ≠ d) := by
  unfold permits
  cases o <;> cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

structure Edge where
  offset : Bool
  active : Bool
  positive : Bool
  deriving DecidableEq, Repr

def edges : Fin 6 → Edge :=
  ![⟨false,false,true⟩, ⟨false,true,true⟩, ⟨true,true,true⟩,
    ⟨false,false,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩]

/-- The mirror in Figure 1 fixes offsets and which physical edges bear clockwise
arrows, while interchanging their charges. A half-turn aligns the templates. -/
def template (mirrored : Bool) (i : Fin 6) : Edge :=
  if mirrored then let e := edges (i+3); { e with positive := !e.positive }
  else edges i

def options (e : Edge) : List ℤ :=
  if e.active then [mark e.offset e.positive] else [mark e.offset true, mark e.offset false]

/-- A local, deterministic choice of charge for an exterior edge. The offset
breaks the tie when both incident edges allow an arbitrary charge. -/
def choice (a b : Edge) : Bool :=
  if a.active then a.positive else if b.active then !b.positive else a.offset

theorem choose_marks (a b : Edge) (continuity : a.offset ≠ b.offset)
    (clockwise : a.active = true → b.active = true → a.positive ≠ b.positive) :
    mark a.offset (choice a b) ∈ options a ∧
    mark a.offset (choice a b) + mark b.offset (choice b a) = 0 := by
  rcases a with ⟨o,a,c⟩
  rcases b with ⟨p,b,d⟩
  cases o <;> cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [choice,mark,options]

theorem options_rule (a b : Edge) {x y : ℤ} (hx : x ∈ options a) (hy : y ∈ options b)
    (matched : x+y=0) :
    a.offset ≠ b.offset ∧
      (a.active = true → b.active = true → a.positive ≠ b.positive) := by
  rcases a with ⟨o,a,c⟩
  rcases b with ⟨p,b,d⟩
  cases o <;> cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [options,mark] <;> omega

def states (mirrored : Bool) : Fin 6 → ℕ :=
  if mirrored then ![3,4,9,10,11,8] else ![3,4,5,6,7,8]

/-- Every sector choice of either chiral hexagon is a listed triangle. -/
theorem sector_lift (m : Bool) (i : Fin 6) {z : ℤ} (hz : z ∈ options (template m i)) :
    (⟨states m i,z,states m (i+1)⟩ : Sector) ∈ tiles := by
  cases m <;> fin_cases i <;> simp [options, template, edges, states, mark, tiles] at * <;> grind

def paths : ℕ → ℕ → List (List Sector)
  | 0, _ => [[]]
  | n+1, j => (tiles.filter (fun t => t.source == j)).flatMap
      fun t => (paths n t.target).map (t :: ·)

def Follows : ℕ → List Sector → Prop
  | _, [] => True
  | j, t :: ts => t ∈ tiles ∧ t.source = j ∧ Follows t.target ts

theorem mem_paths (j : ℕ) (p : List Sector) :
    p ∈ paths p.length j ↔ Follows j p := by
  induction p generalizing j with
  | nil => simp [paths,Follows]
  | cons t ts ih =>
    simp [paths,Follows,List.mem_flatMap,ih,and_assoc]

/-- `k` specifies an arbitrary rotation of the ring. -/
def isRing (p : List Sector) (m : Bool) (k : Fin 6) : Bool :=
  (List.finRange 6).all fun i => match p[i.val]? with
    | some t => let j := k+i
                decide (t.source = states m j ∧ t.target = states m (j+1) ∧
                        t.outer ∈ options (template m j))
    | none => false

private def decodes (p : List Sector) : Bool :=
  [false,true].any fun m => (List.finRange 6).any (isRing p m)

/-- All six successive radial neighbours are sectors of one admitted hexagon,
provided their two ends match, as they do around a center vertex. -/
theorem six_steps {j : ℕ} {p : List Sector} (length : p.length = 6) (hp : Follows j p)
    (closed : p.getLast?.map Sector.target = some j) :
    ∃ m : Bool, ∃ k : Fin 6, isRing p m k = true := by
  have src : j ∈ List.range 12 := by
    cases p with
    | nil => simp at length
    | cons t ts =>
      obtain ⟨ht,rfl,-⟩ := hp
      have bound : ∀ t ∈ tiles, t.source < 12 := by decide
      exact List.mem_range.mpr (bound t ht)
  have complete : (List.range 12).all (fun j => (paths 6 j).all (fun p => decide (p.getLast?.map Sector.target = some j) == false || decodes p)) = true := by decide
  have hmem := (mem_paths j p).mpr hp
  rw [length] at hmem
  have good := List.all_eq_true.mp (List.all_eq_true.mp complete j src) p hmem
  simpa [closed, decodes, List.any_eq_true] using good

/-- The outer mark can never be confused with a radial key. -/
theorem disjoint_marks : ∀ t ∈ tiles, t.outer.natAbs ≤ 2 ∧
    3 ≤ t.source ∧ 3 ≤ t.target := by decide

end ThirteenTriangles

#print axioms ThirteenTriangles.edge_rule
#print axioms ThirteenTriangles.choose_marks
#print axioms ThirteenTriangles.options_rule
#print axioms ThirteenTriangles.sector_lift
#print axioms ThirteenTriangles.six_steps
