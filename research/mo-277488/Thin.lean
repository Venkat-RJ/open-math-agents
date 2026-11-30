import Mathlib

/-! A diameter bound for uniformly thin triangles in a finite transitive graph.
The diameter comparison was proved by Itai Benjamini and Oded Schramm (2012).
Source question: https://mathoverflow.net/questions/277488 -/

namespace MO277488
open SimpleGraph

/-- Every vertex on the chosen side of any triangle of shortest walks lies within δ
edges of one of the other two sides. -/
def Thin {V : Type*} (G : SimpleGraph V) (δ : ℕ) : Prop :=
  ∀ a b z : V, ∀ p : G.Walk a b, ∀ q : G.Walk a z, ∀ r : G.Walk b z,
    p.length = G.dist a b → q.length = G.dist a z → r.length = G.dist b z →
    ∀ m ∈ p.support, ∃ w, (w ∈ q.support ∨ w ∈ r.support) ∧ G.dist m w ≤ δ

theorem shortest_through {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    {x y w : V} {p : G.Walk x y} (hp : p.length = G.dist x y) (hw : w ∈ p.support) :
    G.dist x w + G.dist w y = G.dist x y := by
  classical
  have h1 := G.dist_le (p.takeUntil w hw)
  have h2 := G.dist_le (p.dropUntil w hw)
  have h3 := congrArg Walk.length (p.take_spec hw)
  rw [Walk.length_append] at h3
  exact le_antisymm (by omega) (hc.dist_triangle ..)

/-- Constant eccentricity holds for the vertex metric of a finite vertex-transitive
graph. It also suffices even if the graph has no transitive automorphism action. -/
theorem diameter_bound {V : Type*} [Nonempty V] {G : SimpleGraph V} (hc : G.Connected)
    {D δ : ℕ} (upper : ∀ x y, G.dist x y ≤ D) (far : ∀ x, ∃ y, G.dist x y = D)
    (thin : Thin G δ) : D ≤ 4*δ+1 := by
  classical
  let a := Classical.arbitrary V
  obtain ⟨b,hb⟩ := far a
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let m := p.getVert (D/2)
  obtain ⟨z,hz⟩ := far m
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist a z
  obtain ⟨r,hr⟩ := hc.exists_walk_length_eq_dist b z
  have lx : G.dist a m ≤ D/2 := by
    have h := G.dist_le (p.take (D/2))
    simp [m,hp,hb] at h ⊢
    omega
  have ly : G.dist m b ≤ D-D/2 := by
    simpa [m,hp,hb] using G.dist_le (p.drop (D/2))
  have mid := hc.dist_triangle (u := a) (v := m) (w := b)
  have hma := G.dist_comm (u := m) (v := a)
  have hbm := G.dist_comm (u := b) (v := m)
  obtain ⟨w,wherew,close⟩ := thin a b z p q r hp hq hr m (p.getVert_mem_support _)
  have mz := hc.dist_triangle (u := m) (v := w) (w := z)
  have wm := G.dist_comm (u := w) (v := m)
  rcases wherew with ha | hy
  · have part := shortest_through hc hq ha
    have tri := hc.dist_triangle (u := a) (v := w) (w := m)
    have cap := upper a z
    omega
  · have part := shortest_through hc hr hy
    have tri := hc.dist_triangle (u := b) (v := w) (w := m)
    have cap := upper b z
    omega

theorem iso_distance {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (e : G ≃g G)
    (x y : V) : G.dist (e x) (e y) = G.dist x y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist (e x) (e y)
  have a := G.dist_le (p.map e.toHom)
  have b := G.dist_le (q.map e.symm.toHom)
  simpa [hp,hq] using le_antisymm (by simpa [hp] using a) (by simpa [hq] using b)

/-- In a finite vertex-transitive graph, all pairwise distances obey the thin-triangle bound. -/
theorem transitive_bound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hc : G.Connected) (tr : ∀ a b : V, ∃ e : G ≃g G, e a=b) {δ : ℕ}
    (thin : Thin G δ) (x y : V) : G.dist x y ≤ 4*δ+1 := by
  classical
  obtain ⟨⟨a,b⟩,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset (V×V))
    (fun p => G.dist p.1 p.2) Finset.univ_nonempty
  let D := G.dist a b
  have all u v : G.dist u v ≤ D := maximal (u,v) (Finset.mem_univ _)
  have far u : ∃ v, G.dist u v = D := by
    obtain ⟨e,he⟩ := tr a u
    exact ⟨e b,he ▸ iso_distance hc e a b⟩
  exact (all x y).trans (diameter_bound hc all far thin)

/-- Left translations act transitively on every undirected Cayley graph. -/
theorem cayley_transitive {H : Type*} [Group H] (S : Set H) (a b : H) :
    ∃ e : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S, e a=b := by
  let g := b*a⁻¹
  let e : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S :=
    { toEquiv := Equiv.mulLeft g, map_rel_iff' := fun {_ _} => SimpleGraph.mulCayley_adj_mul_iff_right }
  refine ⟨e,?_⟩
  change b*a⁻¹*a=b
  simp [mul_assoc]

theorem cayley_bound {H : Type*} [Group H] [Fintype H] (S : Set H)
    (hc : (SimpleGraph.mulCayley S).Connected) {δ : ℕ} (thin : Thin (SimpleGraph.mulCayley S) δ)
    (x y : H) : (SimpleGraph.mulCayley S).dist x y ≤ 4*δ+1 :=
  transitive_bound hc (cayley_transitive S) thin x y

end MO277488
