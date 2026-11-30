import Mathlib

/-! The minimum-order directed cage from MathOverflow 248003. Vertices and edges
have natural-number labels. A nonempty edge set contains an undirected cycle
exactly when it contains a nonempty even subgraph. We use the binary cycle
space: the incidence vector vanishes against every binary vertex labeling. Its
minimum nonzero weight is the usual undirected girth, including loops (weight
one) and parallel edges (weight two). -/
namespace DirectedCage
open Finset

structure Graph where
  vertices : Finset ℕ
  edges : Finset ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  ends : ∀ e ∈ edges, u e ∈ vertices ∧ v e ∈ vertices

def flux (u v : ℕ → ℕ) (C : Finset ℕ) (x : ℕ → ZMod 2) : ZMod 2 :=
  ∑ e ∈ C, (x (u e) - x (v e))

def Graph.closed (G : Graph) (C : Finset ℕ) : Prop := ∀ x, flux G.u G.v C x = 0

def Graph.long (G : Graph) (g : ℕ) : Prop :=
  ∀ C ⊆ G.edges, C.Nonempty → G.closed C → g ≤ C.card

def Graph.exact (G : Graph) (g : ℕ) : Prop :=
  G.long g ∧ ∃ C ⊆ G.edges, C.Nonempty ∧ G.closed C ∧ C.card = g

/-- Each edge leaves its assigned vertex. Slots label its `r` outgoing edges. -/
def Graph.orients (G : Graph) (r : ℕ) : Prop :=
  ∃ f : G.edges ≃ G.vertices × Fin r, ∀ e, (f e).1.1 = G.u e ∨ (f e).1.1 = G.v e

noncomputable def Graph.induced (G : Graph) (T : Finset ℕ) : Graph where
  vertices := T
  edges := G.edges.filter fun e => G.u e ∈ T ∧ G.v e ∈ T
  u := G.u
  v := G.v
  ends := by intro e he; exact (mem_filter.mp he).2

def Graph.restrict (G : Graph) (S : Finset ℕ) (hS : S ⊆ G.edges) : Graph where
  vertices := G.vertices
  edges := S
  u := G.u
  v := G.v
  ends := fun e he => G.ends e (hS he)

theorem Graph.long_induced {G : Graph} {g} (hg : G.long g) (T : Finset ℕ) :
    (G.induced T).long g := by
  intro C hc; exact hg C (hc.trans (filter_subset _ _))

theorem Graph.long_restrict {G : Graph} {g} (hg : G.long g) {S} (hS : S ⊆ G.edges) :
    (G.restrict S hS).long g := by
  intro C hc; exact hg C (hc.trans hS)

/-- The finite prescribed constant outdegree orientation criterion. -/
theorem Graph.orients_of_density (G : Graph) (r : ℕ)
    (total : G.edges.card = G.vertices.card*r)
    (localBound : ∀ T ⊆ G.vertices, (G.induced T).edges.card ≤ T.card*r) : G.orients r := by
  classical
  let options (e : G.edges) : Finset (G.vertices × Fin r) :=
    univ.filter fun z => z.1.1 = G.u e ∨ z.1.1 = G.v e
  have hall (s : Finset G.edges) : s.card ≤ (s.biUnion options).card := by
    let es := s.image Subtype.val
    let T := es.image G.u ∪ es.image G.v
    have te : T ⊆ G.vertices := by
      intro x hx
      rcases mem_union.mp hx with h|h <;> obtain ⟨e,he,rfl⟩ := mem_image.mp h <;>
        obtain ⟨e,_,rfl⟩ := mem_image.mp he
      · exact (G.ends _ e.property).1
      · exact (G.ends _ e.property).2
    have ec : es ⊆ (G.induced T).edges := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨w.property, mem_union_left _ (mem_image_of_mem _ he),
        mem_union_right _ (mem_image_of_mem _ he)⟩
    let pair (z : T × Fin r) : G.vertices × Fin r := (⟨z.1,te z.1.property⟩,z.2)
    have hinj : Function.Injective pair := by
      intro a b h
      exact Prod.ext (Subtype.ext (congrArg (fun z : G.vertices × Fin r => z.1.1) h)) (congrArg (fun z : G.vertices × Fin r => z.2) h)
    have incl : (univ.image pair) ⊆ s.biUnion options := by
      intro z hz
      obtain ⟨⟨v,i⟩,_,rfl⟩ := mem_image.mp hz
      rcases mem_union.mp v.property with hu|hv <;> obtain ⟨e,he,hy⟩ := mem_image.mp ‹_› <;>
        obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      · exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,Or.inl hy.symm⟩⟩
      · exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,Or.inr hy.symm⟩⟩
    calc s.card = es.card := (card_image_of_injective _ Subtype.val_injective).symm
         _ ≤ (G.induced T).edges.card := card_le_card ec
         _ ≤ T.card*r := localBound T te
         _ = (univ.image pair).card := by simp [card_image_of_injective _ hinj]
         _ ≤ _ := card_le_card incl
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  have bf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simpa using total⟩
  exact ⟨Equiv.ofBijective f bf, fun e => (mem_filter.mp (hm e)).2⟩

private def merge (a b x : ℕ) := if x=b then a else x
private def mark (b x : ℕ) : ZMod 2 := if x=b then 1 else 0

private theorem split_flux (u v : ℕ → ℕ) (C : Finset ℕ) (a b : ℕ) (x : ℕ → ZMod 2) :
    flux u v C x = flux (merge a b ∘ u) (merge a b ∘ v) C x + (x b-x a)*flux u v C (mark b) := by
  have split (y : ℕ) : x y = x (merge a b y) + (x b - x a)*mark b y := by
    by_cases h : y = b <;> simp [merge,mark,h]
  simp only [flux, Finset.mul_sum, ← Finset.sum_add_distrib, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro e _
  linear_combination (split (u e)) - (split (v e))

private def Graph.contract (G : Graph) (e : ℕ) (he : e ∈ G.edges) (hne : G.u e ≠ G.v e) : Graph where
  vertices := G.vertices.erase (G.v e)
  edges := G.edges.erase e
  u := merge (G.u e) (G.v e) ∘ G.u
  v := merge (G.u e) (G.v e) ∘ G.v
  ends := by
    intro w hw
    have hv (x) (hx : x ∈ G.vertices) : merge (G.u e) (G.v e) x ∈ G.vertices.erase (G.v e) := by
      by_cases h : x = G.v e
      · simpa [merge,h] using (mem_erase.mpr ⟨hne,(G.ends e he).1⟩)
      · simpa [merge,h] using (mem_erase.mpr ⟨h,hx⟩)
    exact ⟨hv _ (G.ends w (mem_of_mem_erase hw)).1,hv _ (G.ends w (mem_of_mem_erase hw)).2⟩

/-- Contracting preserves the girth bound if no shortest cycle uses the edge. -/
private theorem Graph.long_contract_avoiding {G : Graph} {g : ℕ} (hg : G.long g) {e}
    (he : e ∈ G.edges) (hne : G.u e ≠ G.v e)
    (through : ∀ C ⊆ G.edges, e ∈ C → G.closed C → g < C.card) : (G.contract e he hne).long g := by
  intro C hs hnon hclosed
  let a := G.u e
  let b := G.v e
  have old : C ⊆ G.edges := hs.trans (erase_subset _ _)
  have missing : e ∉ C := fun hh => (mem_erase.mp (hs hh)).1 rfl
  have form (x : ℕ → ZMod 2) : flux G.u G.v C x = (x b-x a)*flux G.u G.v C (mark b) := by
    have h := split_flux G.u G.v C a b x
    have z := hclosed x
    change flux (merge a b ∘ G.u) (merge a b ∘ G.v) C x = 0 at z
    rwa [z,zero_add] at h
  have dichotomy (z : ZMod 2) : z=0 ∨ z=1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases dichotomy (flux G.u G.v C (mark b)) with h|h
  · have cyl : G.closed C := fun x => by simp [form x,h]
    exact hg C old hnon cyl
  · have cyl : G.closed (insert e C) := by
      intro x
      change (∑ t ∈ insert e C, (x (G.u t) - x (G.v t))) = 0
      rw [sum_insert missing]
      change (x a-x b)+flux G.u G.v C x=0
      rw [form x,h,mul_one]; abel
    have q := through (insert e C) (insert_subset he old) (mem_insert_self _ _) cyl
    simpa [card_insert_of_notMem missing] using q

private theorem Graph.nonloop {G : Graph} {g : ℕ} (hg : G.long g) (h : 1 < g) {e} (he : e ∈ G.edges) : G.u e ≠ G.v e := by
  intro hloop
  have cl : G.closed {e} := by intro x; simp [flux,hloop]
  have q := hg {e} (singleton_subset_iff.mpr he) (singleton_nonempty e) cl
  simp at q; omega

/-- An ordinary graph of the specified order, density and minimum girth. -/
def denseOrder (r g n : ℕ) : Prop :=
  0 < n ∧ ∃ G : Graph, G.vertices.card = n ∧ n*r ≤ G.edges.card ∧ G.long g

/-- A constant-outdegree directed graph with underlying girth exactly `g`. -/
def directedOrder (r g n : ℕ) : Prop :=
  0 < n ∧ ∃ G : Graph, G.vertices.card = n ∧ G.orients r ∧ G.exact g

theorem dense_of_directed {r g n} (h : directedOrder r g n) : denseOrder r g n := by
  rcases h with ⟨hn,G,hcard,⟨f,_⟩,hg,_⟩
  refine ⟨hn,G,hcard,?_,hg⟩
  have q := Fintype.card_congr f
  simpa [hcard] using q.symm.le

/-- The smallest positive order reaching `rn` edges and girth at least `g`
has a constant-outdegree orientation and has girth exactly `g`. -/
theorem directed_of_first_dense {r g n : ℕ} (hr : 0 < r) (hg : 3 ≤ g)
    (ht : denseOrder r g n) (first : ∀ m < n, ¬ denseOrder r g m) : directedOrder r g n := by
  classical
  obtain ⟨hn,G,hcard,hden,hl⟩ := ht
  obtain ⟨S,hsub,hsize⟩ := exists_subset_card_eq hden
  let H := G.restrict S hsub
  have cn : H.vertices.card=n := hcard
  have ce : H.edges.card=n*r := hsize
  have gl : H.long g := Graph.long_restrict hl hsub
  have localBound (T : Finset ℕ) (hT : T ⊆ H.vertices) : (H.induced T).edges.card ≤ T.card*r := by
    by_cases empty : T=∅
    · simp [empty,Graph.induced]
    by_cases full : T=H.vertices
    · rw [full,cn,← ce]
      exact card_le_card (filter_subset _ _)
    have lt : T.card < n := cn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,full⟩)
    by_contra! dense
    exact first _ lt ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr empty),H.induced T,rfl,dense.le,Graph.long_induced gl T⟩
  refine ⟨hn,H,cn,H.orients_of_density r (by simpa [cn] using ce) localBound,gl,?_⟩
  by_contra fail
  have strong : H.long (g+1) := by
    intro C hs hp hc
    have low := gl C hs hp hc
    have ne : C.card ≠ g := fun eq => fail ⟨C,hs,hp,hc,eq⟩
    omega
  have hp : 0 < H.edges.card := ce ▸ Nat.mul_pos hn hr
  obtain ⟨e,he⟩ := card_pos.mp hp
  have hne := Graph.nonloop gl (by omega) he
  let K := H.contract e he hne
  have kv : K.vertices.card+1=n := by
    rw [← cn]; exact card_erase_add_one (H.ends e he).2
  have ke : K.edges.card+1=n*r := by
    rw [← ce]; exact card_erase_add_one he
  have kpos : 0 < K.vertices.card := card_pos.mpr ⟨H.u e, mem_erase.mpr ⟨hne,(H.ends e he).1⟩⟩
  have count : K.vertices.card*r ≤ K.edges.card := by
    rw [← kv,add_mul,one_mul] at ke; omega
  exact first _ (by omega) ⟨kpos,K,rfl,count,Graph.long_contract_avoiding gl he hne (fun C hs hc => strong C hs ⟨e,hc⟩)⟩

/-- Exact extremal threshold: searching up to any order `N` gives the same
answer for directed cages and for ordinary undirected graphs of density `r`. -/
theorem threshold {r g : ℕ} (hr : 0 < r) (hg : 3 ≤ g) (N : ℕ) :
    (∃ n ≤ N, directedOrder r g n) ↔ (∃ n ≤ N, denseOrder r g n) := by
  classical
  constructor
  · rintro ⟨n,hn,h⟩; exact ⟨n,hn,dense_of_directed h⟩
  · rintro ⟨n,hn,h⟩
    let ex : ∃ m, denseOrder r g m := ⟨n,h⟩
    exact ⟨Nat.find ex, (Nat.find_min' ex h).trans hn,
      directed_of_first_dense hr hg (Nat.find_spec ex) (fun _ => Nat.find_min ex)⟩

/-- Every edge of a least-order graph with exactly `rn` edges lies on a
shortest cycle avoiding any prescribed set of fewer than `r` other edges. -/
theorem shortest_cycle_avoiding {r g : ℕ} (hg : 3 ≤ g) (G : Graph)
    (gl : G.long g) (ce : G.edges.card = G.vertices.card*r)
    (first : ∀ m < G.vertices.card, ¬ denseOrder r g m)
    {e} (he : e ∈ G.edges) (D : Finset ℕ) (hD : D ⊆ G.edges) (hd : D.card < r) (hed : e ∉ D) :
    ∃ C ⊆ G.edges, e ∈ C ∧ Disjoint C D ∧ G.closed C ∧ C.card = g := by
  classical
  by_contra noCycle
  let H := G.restrict (G.edges \ D) (sdiff_subset ..)
  have he' : e ∈ H.edges := mem_sdiff.mpr ⟨he,hed⟩
  have hl : H.long g := Graph.long_restrict gl (sdiff_subset ..)
  have ne := Graph.nonloop hl (by omega) he'
  have through (C : Finset ℕ) (hC : C ⊆ H.edges) (ec : e ∈ C) (cl : H.closed C) : g < C.card := by
    have low := hl C hC ⟨e,ec⟩ cl
    have gt : C.card ≠ g := by
      intro eq
      exact noCycle ⟨C,hC.trans (sdiff_subset ..),ec, Finset.disjoint_left.mpr
        (fun x hx => (mem_sdiff.mp (hC hx)).2),cl,eq⟩
    omega
  let K := H.contract e he' ne
  have kl : K.long g := Graph.long_contract_avoiding hl he' ne through
  have kv : K.vertices.card+1=G.vertices.card := card_erase_add_one (H.ends e he').2
  have ke : K.edges.card+1=H.edges.card := card_erase_add_one he'
  have kc : H.edges.card+D.card = G.edges.card := by
    change (G.edges \ D).card + D.card = G.edges.card
    rw [card_sdiff_of_subset hD]; exact Nat.sub_add_cancel (card_le_card hD)
  have kpos : 0 < K.vertices.card := card_pos.mpr ⟨H.u e,mem_erase.mpr ⟨ne,(H.ends e he').1⟩⟩
  have count : K.vertices.card*r ≤ K.edges.card := by
    rw [ce,← kv,add_mul,one_mul] at kc; omega
  exact first _ (by omega) ⟨kpos,K,rfl,count,kl⟩

/-- For the question's outdegree two, a minimum graph has at least two
separate girth cycles through every edge. -/
theorem two_shortest_cycles {g : ℕ} (hg : 3 ≤ g) (G : Graph) (gl : G.long g)
    (ce : G.edges.card = G.vertices.card*2)
    (first : ∀ m < G.vertices.card, ¬ denseOrder 2 g m) {e} (he : e ∈ G.edges) :
    ∃ C ⊆ G.edges, ∃ B ⊆ G.edges, C ≠ B ∧ e ∈ C ∧ e ∈ B ∧
      G.closed C ∧ G.closed B ∧ C.card = g ∧ B.card = g := by
  classical
  obtain ⟨C,cs,ec,_,cl,cc⟩ := shortest_cycle_avoiding hg G gl ce first he ∅ (empty_subset _) (by simp) (by simp)
  have pos : 0 < (C.erase e).card := by have h := card_erase_add_one ec; omega
  obtain ⟨f,hf⟩ := card_pos.mp pos
  have ff := mem_erase.mp hf
  obtain ⟨B,bs,eb,dis,bl,bc⟩ := shortest_cycle_avoiding hg G gl ce first he {f}
    (singleton_subset_iff.mpr (cs ff.2)) (by simp) (by simpa [eq_comm] using ff.1)
  have fnot : f ∉ B := fun h => disjoint_left.mp dis h (mem_singleton_self _)
  exact ⟨C,cs,B,bs,(fun h => fnot (h ▸ ff.2)),ec,eb,cl,bl,cc,bc⟩

end DirectedCage
