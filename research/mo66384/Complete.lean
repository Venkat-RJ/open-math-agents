import Mathlib

/-!
# Minimal-edge graph with diameter two and bounded maximum degree

Source: https://mathoverflow.net/questions/66384
Credit: @Venkat-RJ

Given a vertex count and an upper bound on degree, find a simple undirected
graph of diameter exactly two with the fewest edges, if one exists. The
author specifically asks for degree bound four and reports a search up to
eight vertices. The table below gives the proposed answers through the
order-15 maximum mentioned in the question.

The general part requires a computable finder for all orders and degree
bounds. Its result is zero when no graph exists, or one plus a binary
adjacency code for an optimal graph. Each unordered pair of distinct
vertices uses the bit indexed by its increasing pair in row-major order.
-/

namespace OMA.S_mo_66384

def graphOfCode (n code : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u < v ∧ code.testBit (u.val*n+v.val) = true)

def qualifies {n : ℕ} (D : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ D) ∧
  (∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) ∧
  ∃ u v, u≠v ∧ ¬G.Adj u v

def degreeFourTable : List ℕ := [2,3,4,7,9,11,14,15,18,21,24,28,30]

end OMA.S_mo_66384

namespace SparseDiameterTwo

def packed (n C : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u<v ∧ C.testBit (u.val*n+v.val)=true)

instance (n C : ℕ) : DecidableRel (packed n C).Adj := by
  unfold packed
  infer_instance

def checked (n C size : ℕ) : Prop :=
  (∀ v : Fin n, (packed n C).degree v ≤ 4) ∧
  (∀ u v : Fin n, u=v ∨ (packed n C).Adj u v ∨
      ∃ w : Fin n, (packed n C).Adj u w ∧ (packed n C).Adj w v) ∧
  (∃ u v : Fin n, u≠v ∧ ¬(packed n C).Adj u v) ∧
  (∑ v : Fin n, (packed n C).degree v) = 2*size

instance (n C e : ℕ) : Decidable (checked n C e) := by unfold checked; infer_instance

set_option maxRecDepth 8000 in
theorem witness3 : checked 3 36 2 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness4 : checked 4 2184 3 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness5 : checked 5 541200 4 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness6 : checked 6 8588312 7 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness7 : checked 7 17382780976 9 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness8 : checked 8 70921733841008 11 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness9 : checked 9 4616211659877433520 14 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness10 : checked 10 865395228448997960 15 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness11 : checked 11 154780293097448120813683808 18 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness12 : checked 12 162298898165501369193161191720080 21 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness13 : checked 13 340303146250854275842706110516939986208 24 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness14 : checked 14 4543517257857976542106282373951760 28 := by decide +kernel

set_option maxRecDepth 8000 in
theorem witness15 : checked 15 27223627829526512657047553413743801009936 30 := by decide +kernel

end SparseDiameterTwo


namespace SparseDiameterTwo

/-- A two-step covering bound at a vertex. Every neighbor other than the
root can reach at most D-1 further vertices beyond that first step. -/
theorem ball_degrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (u : Fin n) :
    n ≤ 1+∑ w ∈ G.neighborFinset u,G.degree w := by
  let N := G.neighborFinset u
  let B (w : Fin n) := insert w ((G.neighborFinset w).erase u)
  have hsub : Finset.univ ⊆ insert u (N.biUnion B) := by
    intro v _
    rcases hdiam u v with h|ha|⟨w,hw,hwv⟩
    · simp [h]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨v,(G.mem_neighborFinset u v).mpr ha,Finset.mem_insert_self _ _⟩
    · by_cases hu : v=u
      · simp [hu]
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨w,(G.mem_neighborFinset u w).mpr hw,
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu,(G.mem_neighborFinset w v).mpr hwv⟩)⟩
  have hb (w) (hw : w ∈ N) : (B w).card ≤ G.degree w := by
    have ha := (G.mem_neighborFinset u w).mp hw
    have hmem := (G.mem_neighborFinset w u).mpr ha.symm
    have hdel := Finset.card_erase_add_one hmem
    have h := Finset.card_insert_le w ((G.neighborFinset w).erase u)
    change (insert w ((G.neighborFinset w).erase u)).card ≤ G.degree w
    exact h.trans hdel.le

  have upper : ∑ w ∈ N,(B w).card ≤ ∑ w ∈ N,G.degree w := Finset.sum_le_sum hb
  have cover := Finset.card_le_card hsub
  have hcount := Finset.card_biUnion_le (s:=N) (t:=B)
  have hone := Finset.card_insert_le u (N.biUnion B)
  simp only [Finset.card_univ,Fintype.card_fin] at cover
  change n ≤ 1 + ∑ w ∈ N,G.degree w
  omega

theorem ball_card {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ D)
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (u : Fin n) :
    n ≤ 1+D*G.degree u := by
  have upper : (∑ w ∈ G.neighborFinset u,G.degree w) ≤ ∑ _ ∈ G.neighborFinset u,D :=
    Finset.sum_le_sum (fun w _ => hd w)
  simp only [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at upper
  change (∑ w ∈ G.neighborFinset u,G.degree w) ≤ G.degree u * D at upper
  rw [Nat.mul_comm (G.degree u) D] at upper
  have bound := ball_degrees G hdiam u
  omega

theorem neighbor_degree_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ u, ∑ w ∈ G.neighborFinset u,G.degree w) = ∑ w, G.degree w*G.degree w := by
  simp_rw [G.neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [show ∀ u : Fin n, G.Adj u w ↔ G.Adj w u from fun u => G.adj_comm u w]
  rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
  simp

theorem sum_degrees_squared {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    n*n ≤ n+∑ v : Fin n, G.degree v*G.degree v := by
  have low := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => ball_degrees G hdiam u)
  simp only [Finset.sum_const,Finset.sum_add_distrib,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at low
  rwa [neighbor_degree_sum G] at low

theorem low_order {n : ℕ} (hn : 6≤n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ 4)
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    n*n + 7*n ≤ 12*G.edgeFinset.card := by
  have each (v) : G.degree v*G.degree v+8 ≤ 6*G.degree v := by
    have h := ball_card G hd hdiam v
    have hmax := hd v
    have hmin : 2≤G.degree v := by omega
    interval_cases hdeg : G.degree v <;> decide
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at all
  change (∑ v,G.degree v*G.degree v)+n*8 ≤ 6*(2*G.edgeFinset.card) at all
  have sq := sum_degrees_squared G hdiam
  omega

theorem medium_order {n : ℕ} (hn : 10≤n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ 4)
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    n*n + 11*n ≤ 14*G.edgeFinset.card := by
  have each (v) : G.degree v*G.degree v+12 ≤ 7*G.degree v := by
    have h := ball_card G hd hdiam v
    have hmax := hd v
    have hmin : 3≤G.degree v := by omega
    interval_cases hdeg : G.degree v <;> decide
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at all
  change (∑ v,G.degree v*G.degree v)+n*12 ≤ 7*(2*G.edgeFinset.card) at all
  have sq := sum_degrees_squared G hdiam
  omega

theorem all_four {n : ℕ} (hn : 14≤n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ 4)
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    G.edgeFinset.card = 2*n := by
  have hs (v) : G.degree v=4 := by
    have := ball_card G hd hdiam v
    have := hd v
    omega
  have hand := G.sum_degrees_eq_twice_card_edges
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hand
  change n*4=2*G.edgeFinset.card at hand
  omega

theorem tree_lower {n : ℕ} (hn : 0<n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    n ≤ G.edgeFinset.card+1 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc : G.Connected := by
    refine ⟨?_⟩
    intro u v
    rcases hdiam u v with rfl|h|⟨w,hu,hv⟩
    · exact .rfl
    · exact h.reachable
    · exact hu.reachable.trans hv.reachable
  have h := hc.card_vert_le_card_edgeSet_add_one
  simpa [Nat.card_eq_fintype_card, G.edgeFinset_card] using h

set_option maxHeartbeats 1000000 in
theorem eight_lower (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ 4)
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    11≤G.edgeFinset.card := by
  by_contra! he
  have mind (v) : 2≤G.degree v := by have := ball_card G hd hdiam v; omega
  have each (v) : G.degree v*G.degree v+8 ≤ 6*G.degree v := by
    have h := mind v
    have h' := hd v
    interval_cases hv : G.degree v <;> decide
  have hsq := sum_degrees_squared G hdiam
  have hsum := G.sum_degrees_eq_twice_card_edges
  have tighten (t : ℕ) (h : (∑ v, (G.degree v*G.degree v+8))+t ≤ ∑ v, 6*G.degree v) :
      (∑ v,G.degree v*G.degree v)+64+t ≤ 12*G.edgeFinset.card := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,hsum] at h
    omega
  have sqUpper := tighten 0 (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each v))
  have hnot (v : Fin 8) : G.degree v≠3 := by
    intro h3
    have hh : (∑ v, (G.degree v*G.degree v+8)) < ∑ v, 6*G.degree v :=
      Finset.sum_lt_sum (fun w _ => each w) ⟨v,Finset.mem_univ _,by rw [h3];decide⟩
    have := tighten 1 hh
    omega
  have heven (v) : G.degree v≡0 [MOD 2] := by
    have := mind v
    have := hd v
    have := hnot v
    change G.degree v%2=0
    omega
  have h8 (u) : 8≤∑ v ∈ G.neighborFinset u, G.degree v := by
    have := ball_degrees G hdiam u
    have hmod := Nat.ModEq.sum_zero (s:=G.neighborFinset u) (fun v _ => heven v)
    change (∑ v ∈ G.neighborFinset u, G.degree v)%2=0 at hmod
    omega
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => h8 u)
  rw [neighbor_degree_sum G] at htotal
  simp at htotal
  omega

/-- Exact lower bounds at the orders for which local distance counting and
the handshaking identity are already sufficient. -/
theorem explicit_lower {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ 4)
    (hdiam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    (3≤n ∧ n≤5 → n≤G.edgeFinset.card+1) ∧
    (n=6 → 7≤G.edgeFinset.card) ∧ (n=7 → 9≤G.edgeFinset.card) ∧
    (n=10 → 15≤G.edgeFinset.card) ∧ (n=11 → 18≤G.edgeFinset.card) ∧
    (n=14 → G.edgeFinset.card=28) ∧ (n=15 → G.edgeFinset.card=30) := by
  refine ⟨fun hh => tree_lower (by omega) G hdiam,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl; have := low_order (by decide) G hd hdiam; omega
  · rintro rfl; have := low_order (by decide) G hd hdiam; omega
  · rintro rfl; have := medium_order (by decide) G hd hdiam; omega
  · rintro rfl; have := medium_order (by decide) G hd hdiam; omega
  · rintro rfl; exact all_four (by decide) G hd hdiam
  · rintro rfl; exact all_four (by decide) G hd hdiam

end SparseDiameterTwo


namespace SparseDiameterTwo

/-- When the sum of neighbor degrees exactly fills the second-neighborhood
bound at u, each vertex different from u has a unique first step of length
one or two from u. -/
theorem unique_first {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (diam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
    {u : Fin n} (full : n=1+∑ w ∈ G.neighborFinset u,G.degree w)
    {v a b : Fin n} (hv : v≠u) (ha : G.Adj u a) (hb : G.Adj u b)
    (hav : v=a ∨ G.Adj a v) (hbv : v=b ∨ G.Adj b v) : a=b := by
  let N := G.neighborFinset u
  let B (w : Fin n) := insert w ((G.neighborFinset w).erase u)
  let P := N.sigma (α:=fun _ => Fin n) B
  have bcard (w) (hm : w∈N) : (B w).card=G.degree w := by
    have ha := (G.mem_neighborFinset u w).mp hm
    have h := Finset.card_erase_add_one ((G.mem_neighborFinset w u).mpr ha.symm)
    have hnot : w∉(G.neighborFinset w).erase u := by simp
    exact (Finset.card_insert_of_notMem hnot).trans h
  have pcard : P.card = ∑ w ∈ G.neighborFinset u,G.degree w := by
    change (N.sigma B).card=_
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl bcard
  have ok {w z : Fin n} (hw : G.Adj u w) (hz : z≠u) (hs : z=w ∨ G.Adj w z) :
      (Sigma.mk w z : Sigma fun _ : Fin n => Fin n) ∈ P := by
    apply Finset.mem_sigma.mpr
    refine ⟨(G.mem_neighborFinset u w).mpr hw,?_⟩
    rcases hs with rfl|hh
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz,(G.mem_neighborFinset w z).mpr hh⟩)
  have im : P.image (fun v => v.2) = Finset.univ.erase u := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨w,y⟩,hm,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hw,hy⟩ := Finset.mem_sigma.mp hm
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      change y≠u
      change y∈insert w ((G.neighborFinset w).erase u) at hy
      rcases Finset.mem_insert.mp hy with h|h
      · exact h ▸ ((G.mem_neighborFinset u w).mp hw).ne.symm
      · exact (Finset.mem_erase.mp h).1
    · intro hz
      have h := (Finset.mem_erase.mp hz).1
      rcases diam u z with hh|hh|⟨w,hw,hwz⟩
      · exact False.elim (h hh.symm)
      · exact Finset.mem_image.mpr ⟨⟨z,z⟩,ok hh h (Or.inl rfl),rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨w,z⟩,ok hw h (Or.inr hwz),rfl⟩
  have hcard : (P.image (fun v => v.2)).card = P.card := by
    rw [im,pcard,Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,Fintype.card_fin]
    omega
  have eq := (Finset.card_image_iff.mp hcard) (ok ha hv hav) (ok hb hv hbv) rfl
  exact congrArg Sigma.fst eq

end SparseDiameterTwo


namespace SparseDiameterTwo

/-- Number of vertices by degree and handshake count in a graph whose
degrees lie between two and four. -/
theorem degree_counts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lo : ∀ v, 2≤G.degree v) (hi : ∀ v, G.degree v≤4) :
    let c := fun k : ℕ => (Finset.univ.filter (fun v => G.degree v=k)).card
    n = c 2+c 3+c 4 ∧ 2*G.edgeFinset.card = 2*c 2+3*c 3+4*c 4 := by
  dsimp only
  have each v : (1:ℕ) = (if G.degree v=2 then 1 else 0) +
      (if G.degree v=3 then 1 else 0) + (if G.degree v=4 then 1 else 0) := by
    have := lo v
    have := hi v
    interval_cases h : G.degree v <;> decide
  have count := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => each v)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Finset.sum_add_distrib,Finset.sum_boole] at count
  have weighted v : G.degree v = 2*(if G.degree v=2 then 1 else 0) +
      3*(if G.degree v=3 then 1 else 0) + 4*(if G.degree v=4 then 1 else 0) := by
    have := lo v
    have := hi v
    interval_cases h : G.degree v <;> decide
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => weighted v)
  simp only [G.sum_degrees_eq_twice_card_edges,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_boole] at t
  exact ⟨count,t⟩

theorem tight_at_low {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v≤4)
    (diam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
    (hn : n=1+4*d) (u : Fin n) (hu : G.degree u=d) :
    n=1+∑ w ∈ G.neighborFinset u,G.degree w ∧ ∀ w, G.Adj u w → G.degree w=4 := by
  have h := ball_degrees G diam u
  have sz : ∑ _ ∈ G.neighborFinset u, (4:ℕ) = d*4 := by
    simp only [Finset.sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,hu]
    rfl
  have upper := Finset.sum_le_sum (s:=G.neighborFinset u) (fun w _ => hd w)
  rw [sz] at upper
  refine ⟨by omega,?_⟩
  intro w hw
  by_contra hne
  have hh := Finset.sum_lt_sum (s:=G.neighborFinset u) (fun w _ => hd w)
    ⟨w,(G.mem_neighborFinset u w).mpr hw,lt_of_le_of_ne (hd w) hne⟩
  rw [sz] at hh
  omega

/-- An intersecting family of two-element sets inside a four-element
universe has at most as many members as points in its support. -/
theorem four_pair_count :
    ∀ s ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2).powerset,
      (∀ a ∈ s, ∀ b ∈ s, (a ∩ b).Nonempty) → s.card ≤ (s.biUnion id).card := by
  let bad (s : Finset (Finset (Fin 4))) : Prop :=
    (s.biUnion id).card < s.card ∧
      ((s.product s).filter (fun z => (z.1∩z.2).card=0)).card=0
  have empty : (((Finset.univ : Finset (Fin 4)).powersetCard 2).powerset.filter bad) = ∅ := by
    dsimp only [bad]
    decide +kernel
  intro s hs hi
  by_contra! h
  have hdis : (s.product s).filter (fun z => (z.1∩z.2).card=0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hm
    obtain ⟨hab,hh⟩ := Finset.mem_filter.mp hm
    have ha := Finset.mem_product.mp hab
    have hpos := Finset.card_pos.mpr (hi _ ha.1 _ ha.2)
    omega
  have hb : bad s := ⟨h,by rw [hdis];simp⟩
  have false_mem := Finset.mem_filter.mpr ⟨hs,hb⟩
  rw [empty] at false_mem
  simp at false_mem

theorem small_intersecting_pairs {α : Type} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α ≤ 4) (s : Finset (Finset α))
    (hs : ∀ A ∈ s, A.card=2) (hi : ∀ A ∈ s, ∀ B ∈ s, (A∩B).Nonempty) :
    s.card ≤ Fintype.card α := by
  let e : α ↪ Fin 4 := (Fintype.equivFin α).toEmbedding.trans
      (Fin.castLEEmb hα)
  let t := s.image (fun A => A.map e)
  have ht : t ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2).powerset := by
    apply Finset.mem_powerset.mpr
    intro A hm
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using hs C hC⟩
  have inter (A) (ha : A∈t) (B) (hb : B∈t) : (A∩B).Nonempty := by
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x,hx⟩ := hi C hC D hD
    exact ⟨e x,Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨x,(Finset.mem_inter.mp hx).1,rfl⟩,
      Finset.mem_map.mpr ⟨x,(Finset.mem_inter.mp hx).2,rfl⟩⟩⟩
  have hsupport : t.biUnion id ⊆ Finset.univ.map e := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hcount := (four_pair_count t ht inter).trans (Finset.card_le_card hsupport)
  have hsiz : t.card = s.card := Finset.card_image_of_injective _ (Finset.map_injective e)
  simpa [hsiz] using hcount

end SparseDiameterTwo


namespace SparseDiameterTwo

/-- Count ordered adjacent pairs from L to H in the two possible orders. -/
theorem cross_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L H : Finset (Fin n)) :
    (∑ v ∈ L, (H.filter (G.Adj v)).card) = ∑ w ∈ H,(L.filter (G.Adj w)).card := by
  have count (s : Finset (Fin n)) (w : Fin n) : (s.filter (G.Adj w)).card = ∑ v ∈ s, (if G.Adj w v then 1 else 0) := by simp
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj u w
  · simp [h,h.symm]
  · have h' : ¬ G.Adj w u := fun hh => h hh.symm
    simp [h,h']

theorem selected_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (w) : (H.filter (G.Adj w)).card ≤ G.degree w := by
  change _ ≤ (G.neighborFinset w).card
  apply Finset.card_le_card
  intro v hv
  exact (G.mem_neighborFinset w v).mpr (Finset.mem_filter.mp hv).2

theorem neighbor_weight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lo : ∀ v,3≤G.degree v) (hi : ∀ v,G.degree v≤4) (u) :
    let H := Finset.univ.filter (fun v => G.degree v=4)
    (∑ w ∈ G.neighborFinset u,G.degree w) = 3*G.degree u + (H.filter (G.Adj u)).card := by
  dsimp only
  have t (w) : G.degree w = 3 + (if G.degree w=4 then 1 else 0) := by
    have := lo w
    have := hi w
    split <;> omega
  have eq := Finset.sum_congr (s₁:=G.neighborFinset u) rfl (fun w _ => t w)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,nsmul_eq_mul] at eq
  have filt : (G.neighborFinset u).filter (fun w => G.degree w=4) =
      (Finset.univ.filter (fun w => G.degree w=4)).filter (G.Adj u) := by
    ext w
    simp [G.mem_neighborFinset,and_comm]
  rw [eq]
  change G.degree u*3 + ((G.neighborFinset u).filter (fun w => G.degree w=4)).card = _
  rw [filt,Nat.mul_comm (G.degree u) 3]

/-- Bound the number of incidences counted from the low and high sides. -/
theorem cross_at_least {n k D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L H : Finset (Fin n)) (low : ∀ v ∈ L,k≤(H.filter (G.Adj v)).card)
    (high : ∀ w ∈ H,G.degree w≤D) : k*L.card ≤ D*H.card := by
  have c := Finset.sum_le_sum low
  have h := Finset.sum_le_sum (s:=H) (fun w hw => (selected_card G L w).trans (high w hw))
  rw [cross_count] at c
  rw [Finset.sum_const,nsmul_eq_mul] at c h
  change L.card*k ≤ _ at c
  change _ ≤ H.card*D at h
  exact (Nat.mul_comm k L.card).le.trans ((c.trans h).trans (Nat.mul_comm H.card D).le)

end SparseDiameterTwo


namespace SparseDiameterTwo

theorem nine_lower (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v≤4)
    (diam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    14≤G.edgeFinset.card := by
  by_contra! he
  let L := Finset.univ.filter (fun v => G.degree v=2)
  let H := Finset.univ.filter (fun v => G.degree v=4)
  let M := Finset.univ.filter (fun v => G.degree v=3)
  have lo (v) : 2≤G.degree v := by have := ball_card G hd diam v; omega
  obtain ⟨sz,inc⟩ := degree_counts G lo hd
  change 9 = L.card+M.card+H.card at sz
  change 2*G.edgeFinset.card = 2*L.card+3*M.card+4*H.card at inc
  have high_small : H.card ≤ 4 := by omega
  have low_large : H.card < L.card := by omega
  have tight (u : L) := tight_at_low (d:=2) G hd diam (by decide) u.1 (Finset.mem_filter.mp u.2).2
  let B (u : L) : Finset H := (G.neighborFinset u.1).subtype (fun w => w∈H)
  have mem {u : L} {w : H} : w ∈ B u ↔ G.Adj u.1 w.1 := by
    simp [B,G.mem_neighborFinset]
  have image_back (u : L) : (B u).map (Function.Embedding.subtype _) = G.neighborFinset u.1 := by
    dsimp only [B]
    rw [Finset.subtype_map]
    apply Finset.filter_true_of_mem
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(tight u).2 w ((G.mem_neighborFinset _ _).mp hw)⟩
  have size (u : L) : (B u).card=2 := by
    have h := congrArg Finset.card (image_back u)
    rw [Finset.card_map, G.card_neighborFinset_eq_degree] at h
    exact h.trans (Finset.mem_filter.mp u.2).2
  have uniq : Function.Injective B := by
    intro u v heq
    by_contra hne
    have hvu : v.1≠u.1 := fun hh => hne (Subtype.ext hh.symm)
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [size];decide : 1<(B u).card)
    have ha' : a∈B v := heq ▸ ha
    have hb' : b∈B v := heq ▸ hb
    have eq := unique_first G diam (tight u).1 hvu (mem.mp ha) (mem.mp hb)
      (Or.inr (mem.mp ha').symm) (Or.inr (mem.mp hb').symm)
    exact hab (Subtype.ext eq)
  let F := Finset.univ.image B
  have pair_size (A) (h : A∈F) : A.card=2 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact size u
  have common (A) (hA : A∈F) (C) (hC : C∈F) : (A∩C).Nonempty := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hC
    rcases diam u.1 v.1 with heq|had|⟨w,hw,hwv⟩
    · have eq : u=v := Subtype.ext heq
      subst v
      simpa using (Finset.card_pos.mp (by rw [size];decide : 0<(B u).card))
    · have h4 := (tight u).2 _ had
      have h2 := (Finset.mem_filter.mp v.2).2
      omega
    · let Y : H := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(tight u).2 _ hw⟩⟩
      exact ⟨Y,Finset.mem_inter.mpr ⟨mem.mpr hw,mem.mpr hwv.symm⟩⟩
  have bound := small_intersecting_pairs (α:=H) (by simpa using high_small) F pair_size common
  have hfl : F.card = L.card := by
    dsimp only [F]
    rw [Finset.card_image_of_injective _ uniq,Finset.card_univ,Fintype.card_coe]
  rw [hfl,Fintype.card_coe] at bound
  omega

end SparseDiameterTwo


namespace SparseDiameterTwo

theorem twelve_lower (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v≤4)
    (diam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) :
    21≤G.edgeFinset.card := by
  by_contra! he
  let L := Finset.univ.filter (fun v => G.degree v=3)
  let H := Finset.univ.filter (fun v => G.degree v=4)
  have lo (v) : 3≤G.degree v := by have := ball_card G hd diam v; omega
  obtain ⟨ht,hi⟩ := degree_counts G (fun v => (by have := lo v;omega)) hd
  have hz : (Finset.univ.filter (fun v => G.degree v=2)).card=0 := by
    apply Finset.card_eq_zero.mpr
    ext v
    simp [show G.degree v ≠ 2 by have := lo v;omega]
  dsimp only at ht hi
  rw [hz] at ht hi
  change 12=0+L.card+H.card at ht
  change 2*G.edgeFinset.card=2*0+3*L.card+4*H.card at hi
  have low (v) (hm : v∈L) : 2≤(H.filter (G.Adj v)).card := by
    have h := ball_degrees G diam v
    have hw := neighbor_weight G lo hd v
    change (∑ w ∈ G.neighborFinset v,G.degree w) = 3*G.degree v+(H.filter (G.Adj v)).card at hw
    have hv := (Finset.mem_filter.mp hm).2
    omega
  have c := cross_at_least G L H low (fun v _ => hd v)
  have lcard : L.card=8 := by omega
  have hcard : H.card=4 := by omega
  have cap : (∑ v ∈ L,(H.filter (G.Adj v)).card)≤16 := by
    rw [cross_count]
    have t := Finset.sum_le_sum (s:=H) (fun w _ => (selected_card G L w).trans (hd w))
    simpa [hcard] using t
  have exact_two (u : L) : (H.filter (G.Adj u.1)).card=2 := by
    have hu := low u.1 u.2
    by_contra! h
    have v := Finset.sum_lt_sum low ⟨u.1,u.2,lt_of_le_of_ne hu (Ne.symm h)⟩
    simp [lcard] at v
    omega
  let B (u : L) : Finset H := Finset.univ.filter (fun w => G.Adj u.1 w.1)
  have mem {u : L} {w : H} : w∈B u ↔ G.Adj u.1 w.1 := by simp [B]
  have size (u : L) : (B u).card=2 := by
    have eq : (B u).map (Function.Embedding.subtype _) = H.filter (G.Adj u.1) := by
      ext w
      constructor
      · intro hw
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_filter.mpr ⟨x.2,mem.mp hx⟩
      · intro hw
        obtain ⟨hh,ha⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_map.mpr ⟨⟨w,hh⟩,mem.mpr ha,rfl⟩
    have hh := congrArg Finset.card eq
    rw [Finset.card_map,exact_two] at hh
    exact hh
  have full (u : L) : 12=1+∑ w ∈ G.neighborFinset u.1,G.degree w := by
    rw [neighbor_weight G lo hd]
    change 12 = 1+(3*G.degree u.1+(H.filter (G.Adj u.1)).card)
    rw [exact_two,(Finset.mem_filter.mp u.2).2]
  have uniq : Function.Injective B := by
    intro u v heq
    by_contra hne
    have hvu : v.1≠u.1 := fun hh => hne (Subtype.ext hh.symm)
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [size];decide : 1<(B u).card)
    have ha' : a∈B v := heq ▸ ha
    have hb' : b∈B v := heq ▸ hb
    have eq := unique_first G diam (full u) hvu (mem.mp ha) (mem.mp hb)
        (Or.inr (mem.mp ha').symm) (Or.inr (mem.mp hb').symm)
    exact hab (Subtype.ext eq)
  have sub : Finset.univ.image B ⊆ (Finset.univ : Finset H).powersetCard 2 := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size u⟩
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ uniq,Finset.card_univ,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_coe,lcard,hcard] at cnt
  exact (by decide : ¬8≤Nat.choose 4 2) cnt

end SparseDiameterTwo


namespace SparseDiameterTwo

theorem thirteen_lower (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v≤4)
    (diam : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w,G.Adj u w ∧ G.Adj w v) :
    24≤G.edgeFinset.card := by
  by_contra! he
  let L := Finset.univ.filter (fun u => G.degree u=3)
  let H := Finset.univ.filter (fun u => G.degree u=4)
  have lo (v) : 3≤G.degree v := by have := ball_card G hd diam v; omega
  obtain ⟨ht,hi⟩ := degree_counts G (fun v => (by have := lo v;omega)) hd
  have hz : (Finset.univ.filter (fun v => G.degree v=2)).card=0 := by
    apply Finset.card_eq_zero.mpr
    ext v
    simp [show G.degree v ≠ 2 by have := lo v;omega]
  dsimp only at ht hi
  rw [hz] at ht hi
  change 13=0+L.card+H.card at ht
  change 2*G.edgeFinset.card=2*0+3*L.card+4*H.card at hi
  have tight (u) (hu : G.degree u=3) := tight_at_low (d:=3) G hd diam (by decide) u hu
  have low (v) (hv : v∈L) : (H.filter (G.Adj v)).card=3 := by
    have h3 := (Finset.mem_filter.mp hv).2
    have set_eq : H.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      exact ⟨fun a => (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp a).2,
        fun b => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(tight v h3).2 _
          ((G.mem_neighborFinset v w).mp b)⟩,(G.mem_neighborFinset v w).mp b⟩⟩
    rw [set_eq,G.card_neighborFinset_eq_degree,h3]
  have c := cross_at_least G L H (fun v hv => (low v hv).ge) (fun v _ => hd v)
  have lcard : L.card=6 := by omega
  have hcard : H.card=7 := by omega
  have high (w) (hw : w∈H) : (L.filter (G.Adj w)).card≤2 := by
    have hw4 := (Finset.mem_filter.mp hw).2
    let N := G.neighborFinset w
    let T (v) := if G.degree v=3 then (G.neighborFinset v).erase w else {v}
    have ha {v} (hv : v∈N) : G.Adj w v := (G.mem_neighborFinset w v).mp hv
    have direct {a b : Fin 13} (aw : G.Adj a w) (bw : G.Adj b w) (h3 : G.degree a=3)
        (ab : G.Adj a b) : False := by
      have eq := unique_first G diam (tight a h3).1 aw.ne.symm aw ab (Or.inl rfl) (Or.inr bw)
      exact bw.ne eq.symm
    have dis : (N : Set (Fin 13)).PairwiseDisjoint T := by
      intro a haN b hbN hab
      apply Finset.disjoint_left.mpr
      intro y hya hyb
      have aw := (ha haN).symm
      have bw := (ha hbN).symm
      by_cases a3 : G.degree a=3 <;> by_cases b3 : G.degree b=3
      · have ya := Finset.mem_erase.mp (by simpa [T,a3] using hya : y∈(G.neighborFinset a).erase w)
        have yb := Finset.mem_erase.mp (by simpa [T,b3] using hyb : y∈(G.neighborFinset b).erase w)
        have eq := unique_first G diam (tight a a3).1 (Ne.symm hab) aw
            ((G.mem_neighborFinset a y).mp ya.2) (Or.inr bw.symm) (Or.inr ((G.mem_neighborFinset b y).mp yb.2).symm)
        exact ya.1 eq.symm
      · have yb : y=b := by simpa [T,b3] using hyb
        subst y
        have ya := Finset.mem_erase.mp (by simpa [T,a3] using hya : b∈(G.neighborFinset a).erase w)
        exact direct aw bw a3 ((G.mem_neighborFinset a b).mp ya.2)
      · have ya : y=a := by simpa [T,a3] using hya
        subst y
        have yb := Finset.mem_erase.mp (by simpa [T,b3] using hyb : a∈(G.neighborFinset b).erase w)
        exact direct bw aw b3 ((G.mem_neighborFinset b a).mp yb.2)
      · have ya : y=a := by simpa [T,a3] using hya
        have yb : y=b := by simpa [T,b3] using hyb
        exact hab (ya.symm.trans yb)
    have sub : N.biUnion T ⊆ H.erase w := by
      intro y hy
      obtain ⟨v,hv,hy⟩ := Finset.mem_biUnion.mp hy
      by_cases hv3 : G.degree v=3
      · have h := Finset.mem_erase.mp (by simpa [T,hv3] using hy : y∈(G.neighborFinset v).erase w)
        exact Finset.mem_erase.mpr ⟨h.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(tight v hv3).2 _
          ((G.mem_neighborFinset v y).mp h.2)⟩⟩
      · have hy' : y=v := by simpa [T,hv3] using hy
        subst y
        exact Finset.mem_erase.mpr ⟨(ha hv).ne.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := lo v;have := hd v;omega⟩⟩
    have weight (v) (hv : v∈N) : (T v).card=1+(if G.degree v=3 then 1 else 0) := by
      by_cases hh : G.degree v=3
      · have h := Finset.card_erase_add_one ((G.mem_neighborFinset v w).mpr (ha hv).symm)
        rw [G.card_neighborFinset_eq_degree,hh] at h
        simp only [T,hh,if_pos];omega
      · simp [T,hh]
    have cap := Finset.card_le_card sub
    rw [Finset.card_biUnion dis,Finset.card_erase_of_mem hw,hcard] at cap
    have total := Finset.sum_congr (s₁:=N) rfl weight
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,nsmul_eq_mul] at total
    have block : N.filter (fun v => G.degree v=3) = L.filter (G.Adj w) := by
      ext v
      simp [N,L,G.mem_neighborFinset,and_comm]
    change (∑ v∈N,(T v).card) = G.degree w*1+(N.filter (fun v => G.degree v=3)).card at total
    rw [block,hw4] at total
    omega
  have upper := Finset.sum_le_sum high
  have lower := Finset.sum_congr (s₁:=L) rfl low
  rw [cross_count,Finset.sum_const,nsmul_eq_mul] at lower
  rw [Finset.sum_const,nsmul_eq_mul] at upper
  change (∑ w∈H, (L.filter (G.Adj w)).card) = L.card*3 at lower
  change (∑ w∈H, (L.filter (G.Adj w)).card) ≤ H.card*2 at upper
  omega

end SparseDiameterTwo


namespace SparseDiameterTwo

/-- The optimal degree-four edge counts at orders 3 through 15. The upper
bound in every entry is a concrete adjacency code checked in Lean. -/
theorem practical_table (i : Fin 13) :
    let n := i.val+3
    let e := ([2,3,4,7,9,11,14,15,18,21,24,28,30] : List ℕ)[i.val]!
    ∃ code : ℕ, checked n code e ∧
      (packed n code).edgeFinset.card=e ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v,G.degree v≤4) →
        (∀ u v, u=v ∨ G.Adj u v ∨ ∃ w,G.Adj u w ∧ G.Adj w v) →
        e≤G.edgeFinset.card := by
  have attained {n code e : ℕ} (h : checked n code e) :
      (packed n code).edgeFinset.card=e := by
    have t := h.2.2.2
    rw [(packed n code).sum_degrees_eq_twice_card_edges] at t
    omega
  fin_cases i
  · refine ⟨36,witness3,attained witness3,?_⟩
    intro G inst maxdeg diam
    have h := tree_lower (by decide : 0<3) G diam
    change 2 ≤ G.edgeFinset.card
    omega
  · refine ⟨2184,witness4,attained witness4,?_⟩
    intro G inst maxdeg diam
    have h := tree_lower (by decide : 0<4) G diam
    change 3 ≤ G.edgeFinset.card
    omega
  · refine ⟨541200,witness5,attained witness5,?_⟩
    intro G inst maxdeg diam
    have h := tree_lower (by decide : 0<5) G diam
    change 4 ≤ G.edgeFinset.card
    omega
  · refine ⟨8588312,witness6,attained witness6,?_⟩
    intro G inst maxdeg diam
    have h := low_order (by decide : 6≤6) G maxdeg diam
    change 7 ≤ G.edgeFinset.card
    omega
  · refine ⟨17382780976,witness7,attained witness7,?_⟩
    intro G inst maxdeg diam
    have h := low_order (by decide : 6≤7) G maxdeg diam
    change 9 ≤ G.edgeFinset.card
    omega
  · refine ⟨70921733841008,witness8,attained witness8,?_⟩
    intro G inst maxdeg diam
    exact eight_lower G maxdeg diam
  · refine ⟨4616211659877433520,witness9,attained witness9,?_⟩
    intro G inst maxdeg diam
    exact nine_lower G maxdeg diam
  · refine ⟨865395228448997960,witness10,attained witness10,?_⟩
    intro G inst maxdeg diam
    have h := medium_order (by decide : 10≤10) G maxdeg diam
    change 15 ≤ G.edgeFinset.card
    omega
  · refine ⟨154780293097448120813683808,witness11,attained witness11,?_⟩
    intro G inst maxdeg diam
    have h := medium_order (by decide : 10≤11) G maxdeg diam
    change 18 ≤ G.edgeFinset.card
    omega
  · refine ⟨162298898165501369193161191720080,witness12,attained witness12,?_⟩
    intro G inst maxdeg diam
    exact twelve_lower G maxdeg diam
  · refine ⟨340303146250854275842706110516939986208,witness13,attained witness13,?_⟩
    intro G inst maxdeg diam
    exact thirteen_lower G maxdeg diam
  · refine ⟨4543517257857976542106282373951760,witness14,attained witness14,?_⟩
    intro G inst maxdeg diam
    exact (all_four (by decide : 14≤14) G maxdeg diam).ge
  · refine ⟨27223627829526512657047553413743801009936,witness15,attained witness15,?_⟩
    intro G inst maxdeg diam
    exact (all_four (by decide : 14≤15) G maxdeg diam).ge

end SparseDiameterTwo

namespace SparseGraphSearch

def Adj (n c u v : ℕ) : Prop :=
  (u<v ∧ c.testBit (u*n+v)=true) ∨ (v<u ∧ c.testBit (v*n+u)=true)

instance (n c u v : ℕ) : Decidable (Adj n c u v) := by unfold Adj; infer_instance

def deg (n c u : ℕ) : ℕ := ((Finset.range n).filter (Adj n c u)).card

def score (n c : ℕ) : ℕ := ∑ u ∈ Finset.range n, deg n c u

def Good (n D c : ℕ) : Prop :=
  (∀ u<n, deg n c u ≤ D) ∧
  (∀ u<n, ∀ v<n, u=v ∨ Adj n c u v ∨ ∃ w<n, Adj n c u w ∧ Adj n c w v) ∧
  ∃ u<n, ∃ v<n, u≠v ∧ ¬Adj n c u v

instance (n D c : ℕ) : Decidable (Good n D c) := by unfold Good; infer_instance

def choose (n D c best : ℕ) : ℕ :=
  if Good n D c ∧ (best=0 ∨ score n c ≤ score n (best-1)) then c+1 else best

def scan (n D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => choose n D k (scan n D k)

def findGraph (n D : ℕ) : ℕ := scan n D (2^(n*n))

theorem scan_correct (n D k : ℕ) :
    (scan n D k=0 ∧ ∀ c<k, ¬Good n D c) ∨
    ∃ b, scan n D k=b+1 ∧ b<k ∧ Good n D b ∧ ∀ c<k,Good n D c → score n b ≤ score n c := by
  induction k with
  | zero => exact Or.inl ⟨rfl,by omega⟩
  | succ k ih =>
    rw [scan]
    rcases ih with ⟨hz,hno⟩|⟨b,hb,hbk,hgood,hmin⟩
    · rw [hz]
      by_cases h : Good n D k
      · right
        refine ⟨k,by simp [choose,h],by omega,h,?_⟩
        intro c hc hg
        by_cases he : c=k
        · subst c; exact le_rfl
        · exact (hno c (by omega) hg).elim
      · left
        refine ⟨by simp [choose,h],?_⟩
        intro c hc hg
        by_cases he : c=k
        · exact h (he ▸ hg)
        · exact hno c (by omega) hg
    · rw [hb]
      by_cases hh : Good n D k ∧ score n k ≤ score n b
      · right
        refine ⟨k,by simp [choose,hh.1,hh.2],by omega,hh.1,?_⟩
        intro c hc hg
        by_cases he : c=k
        · subst c;exact le_rfl
        · exact hh.2.trans (hmin c (by omega) hg)
      · right
        refine ⟨b,by simp [choose,hh],by omega,hgood,?_⟩
        intro c hc hg
        by_cases he : c=k
        · subst c
          exact Nat.le_of_not_ge (fun hk => hh ⟨hg,hk⟩)
        · exact hmin c (by omega) hg

end SparseGraphSearch

namespace SparseGraphSearch

open OMA.S_mo_66384

theorem decoded_adj {n c : ℕ} (u v : Fin n) :
    (graphOfCode n c).Adj u v ↔ Adj n c u.val v.val := by
  change (u ≠ v ∧ _) ↔ _
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rintro rfl
    rcases h with h | h <;> exact (Nat.lt_irrefl _ h.1)

private theorem degree_ncard {n c : ℕ} (u : Fin n) :
    deg n c u.val = ((graphOfCode n c).neighborSet u).ncard := by
  classical
  let ns := (graphOfCode n c).neighborFinset u
  have mapped : ns.map Fin.valEmbedding = (Finset.range n).filter (Adj n c u.val) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.isLt,(decoded_adj u v).mp (((graphOfCode n c).mem_neighborFinset u v).mp hv)⟩
    · rintro ⟨hx,ha⟩
      exact ⟨⟨x,hx⟩,((graphOfCode n c).mem_neighborFinset u _).mpr ((decoded_adj u _).mpr ha),rfl⟩
  rw [deg,← mapped,Finset.card_map,Set.ncard_eq_toFinset_card']
  rfl

theorem good_iff {n D c : ℕ} :
    Good n D c ↔ qualifies D (graphOfCode n c) := by
  constructor
  · rintro ⟨degree,radius,⟨x,hx,y,hy,ne,notAdj⟩⟩
    refine ⟨fun u => (degree_ncard u) ▸ degree u.val u.isLt,?_,?_⟩
    · intro u v
      rcases radius u.val u.isLt v.val v.isLt with h | h | ⟨w,hw,ha,hb⟩
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl ((decoded_adj u v).mpr h))
      · exact Or.inr (Or.inr ⟨⟨w,hw⟩,(decoded_adj u _).mpr ha,(decoded_adj _ v).mpr hb⟩)
    · exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => ne (congrArg Fin.val h),fun h => notAdj ((decoded_adj _ _).mp h)⟩
  · rintro ⟨degree,radius,⟨u,v,ne,notAdj⟩⟩
    refine ⟨fun a ha => (degree_ncard (c := c) (⟨a,ha⟩ : Fin n)).symm ▸ degree ⟨a,ha⟩,?_,?_⟩
    · intro a ha b hb
      rcases radius ⟨a,ha⟩ ⟨b,hb⟩ with h | h | ⟨w,h₁,h₂⟩
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (Or.inl ((decoded_adj _ _).mp h))
      · exact Or.inr (Or.inr ⟨w.val,w.isLt,(decoded_adj _ _).mp h₁,(decoded_adj _ _).mp h₂⟩)
    · exact ⟨u.val,u.isLt,v.val,v.isLt,fun h => ne (Fin.ext h),fun h => notAdj ((decoded_adj _ _).mpr h)⟩

theorem score_eq (n c : ℕ) : score n c = 2*(graphOfCode n c).edgeSet.ncard := by
  classical
  rw [score,← Fin.sum_univ_eq_sum_range]
  have h : ∀ u : Fin n, deg n c u.val = (graphOfCode n c).degree u := by
    intro u
    rw [degree_ncard,Set.ncard_eq_toFinset_card']
    rfl
  simp_rw [h]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges,Set.ncard_eq_toFinset_card']
  rfl

theorem encode_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ c < 2^(n*n), graphOfCode n c = G := by
  classical
  let bits := (Finset.range (n*n)).filter fun i =>
    ∃ u v : Fin n, i = u.val*n+v.val ∧ G.Adj u v
  let c := Finset.equivBitIndices.symm bits
  have bit (i : ℕ) : c.testBit i = true ↔ i ∈ bits := by
    have e : Finset.equivBitIndices c = bits := Finset.equivBitIndices.apply_symm_apply bits
    rw [← e]
    simp [Finset.equivBitIndices_apply]
  have bound : c < 2^(n*n) := by
    by_contra! h
    obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
    have := (Finset.mem_range.mp (Finset.mem_filter.mp ((bit i).mp hb)).1)
    omega
  have seen (u v : Fin n) : c.testBit (u.val*n+v.val) = true ↔ G.Adj u v := by
    rw [bit]
    change _ ∈ Finset.filter _ (Finset.range (n*n)) ↔ _
    rw [Finset.mem_filter,Finset.mem_range]
    have addr : u.val*n+v.val < n*n := by
      calc u.val*n+v.val < u.val*n+n := Nat.add_lt_add_left v.isLt _
           _ = (u.val+1)*n := (Nat.succ_mul _ _).symm
           _ ≤ n*n := Nat.mul_le_mul_right n u.isLt
    refine ⟨?_,fun ha => ⟨addr,u,v,rfl,ha⟩⟩
    rintro ⟨_,a,b,eq,ha⟩
    have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
    rw [Nat.mul_comm u.val n,Nat.mul_comm a.val n] at eq
    have he₁ : (n*u.val+v.val)/n = (n*a.val+b.val)/n := congrArg (fun k : ℕ => k / n) eq
    have he₂ : (n*u.val+v.val)%n = (n*a.val+b.val)%n := congrArg (fun k : ℕ => k % n) eq
    simp only [Nat.mul_add_div hn,Nat.div_eq_of_lt v.isLt,Nat.div_eq_of_lt b.isLt,
      Nat.add_zero] at he₁
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt v.isLt,Nat.mod_eq_of_lt b.isLt] at he₂
    rwa [Fin.ext he₁,Fin.ext he₂]
  refine ⟨c,bound,?_⟩
  ext u v
  rw [decoded_adj,Adj,seen,seen]
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.2.symm
  · intro ha
    rcases lt_or_gt_of_ne (fun h : u.val = v.val => ha.ne (Fin.ext h)) with h | h
    · exact Or.inl ⟨h,ha⟩
    · exact Or.inr ⟨h,ha.symm⟩

end SparseGraphSearch

namespace SparseGraphSearch

variable {α : Type} [Primcodable α]

private theorem pr_forall {k : α→ℕ} {P : α→ℕ→Prop} (hk : Primrec k)
    (hp : PrimrecPred fun z : α×ℕ => P z.1 z.2) : PrimrecPred fun x => ∀ i<k x, P x i := by
  have hr : PrimrecRel (fun (i : ℕ) (x : α) => P x i) :=
    hp.comp (Primrec.snd.pair Primrec.fst)
  exact (hr.forall_mem_list.comp (Primrec.list_range.comp hk) Primrec.id).of_eq (by simp)

private theorem pr_exists {k : α→ℕ} {P : α→ℕ→Prop} (hk : Primrec k)
    (hp : PrimrecPred fun z : α×ℕ => P z.1 z.2) : PrimrecPred fun x => ∃ i<k x, P x i := by
  have hr : PrimrecRel (fun (i : ℕ) (x : α) => P x i) :=
    hp.comp (Primrec.snd.pair Primrec.fst)
  exact (hr.exists_mem_list.comp (Primrec.list_range.comp hk) Primrec.id).of_eq (by simp)

private theorem pr_sum {k : α→ℕ} {f : α→ℕ→ℕ} (hk : Primrec k)
    (hf : Primrec fun z : α×ℕ => f z.1 z.2) :
    Primrec fun x => ∑ i ∈ Finset.range (k x), f x i := by
  have step : Primrec₂ fun (a : α) (p : ℕ×ℕ) => p.2+f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  apply (Primrec.nat_rec' hk (Primrec.const 0) step).of_eq
  intro x
  induction k x with
  | zero => simp
  | succ j ih => simpa [Finset.sum_range_succ] using congrArg (fun z : ℕ => z+f x j) ih

private theorem pr_bit {a i : α→ℕ} (ha : Primrec a) (hi : Primrec i) :
    Primrec fun x => (a x).testBit (i x) := by
  have hstep : Primrec₂ (fun (_ : α) (x : ℕ) => Nat.div2 x) := Primrec.nat_div2.comp Primrec.snd
  have h := Primrec.nat_bodd.comp (Primrec.nat_iterate hi ha hstep)
  apply h.of_eq
  intro x
  have eq (k c : ℕ) : ((Nat.div2^[k]) c).bodd = c.testBit k := by
    induction k generalizing c with
    | zero => rfl
    | succ j ih => simpa [Function.iterate_succ_apply,Nat.testBit_succ,Nat.div2_val] using ih c.div2
  exact eq _ _

private theorem pr_pow2 {k : α→ℕ} (hk : Primrec k) : Primrec fun x => 2^(k x) := by
  have step : Primrec₂ fun (_ : α) (p : ℕ×ℕ) => p.2*2 :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)
  apply (Primrec.nat_rec' hk (Primrec.const 1) step).of_eq
  intro x
  induction k x with
  | zero => rfl
  | succ j ih => simpa [pow_succ] using congrArg (fun z : ℕ => z*2) ih

private theorem pr_adj {n c u v : α→ℕ} (hn : Primrec n) (hc : Primrec c)
    (hu : Primrec u) (hv : Primrec v) : PrimrecPred fun x => Adj (n x) (c x) (u x) (v x) := by
  exact ((Primrec.nat_lt.comp hu hv).and (Primrec.eq.comp (pr_bit hc
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hu hn) hv)) (Primrec.const true))).or
    ((Primrec.nat_lt.comp hv hu).and (Primrec.eq.comp (pr_bit hc
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hv hn) hu)) (Primrec.const true)))

private theorem pr_deg {n c u : α→ℕ} (hn : Primrec n) (hc : Primrec c) (hu : Primrec u) :
    Primrec fun x => deg (n x) (c x) (u x) := by
  have h : Primrec fun x : α×ℕ =>
      if Adj (n x.1) (c x.1) (u x.1) x.2 then 1 else 0 :=
    Primrec.ite (pr_adj (hn.comp .fst) (hc.comp .fst) (hu.comp .fst) .snd) (.const 1) (.const 0)
  exact (pr_sum (f:=fun x i => if Adj (n x) (c x) (u x) i then 1 else 0) hn h).of_eq (by intro x;simp [deg])

private theorem pr_score {n c : α→ℕ} (hn : Primrec n) (hc : Primrec c) :
    Primrec fun x => score (n x) (c x) := pr_sum hn (pr_deg (hn.comp .fst) (hc.comp .fst) .snd)

private theorem pr_good {n D c : α→ℕ} (hn : Primrec n) (hD : Primrec D) (hc : Primrec c) :
    PrimrecPred fun x => Good (n x) (D x) (c x) := by
  unfold Good
  apply PrimrecPred.and
  · apply pr_forall hn
    exact Primrec.nat_le.comp (pr_deg (hn.comp .fst) (hc.comp .fst) .snd) (hD.comp .fst)
  apply PrimrecPred.and
  · apply pr_forall hn
    apply pr_forall (hn.comp .fst)
    apply PrimrecPred.or (Primrec.eq.comp (Primrec.snd.comp .fst) .snd)
    apply PrimrecPred.or (pr_adj ((hn.comp .fst).comp .fst) ((hc.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)
    apply pr_exists ((hn.comp .fst).comp .fst)
    apply PrimrecPred.and
    · exact pr_adj (((hn.comp .fst).comp .fst).comp .fst) (((hc.comp .fst).comp .fst).comp .fst)
          ((Primrec.snd.comp .fst).comp .fst) .snd
    · exact pr_adj (((hn.comp .fst).comp .fst).comp .fst) (((hc.comp .fst).comp .fst).comp .fst)
          .snd (Primrec.snd.comp .fst)
  · apply pr_exists hn
    apply pr_exists (hn.comp .fst)
    exact (Primrec.eq.comp (Primrec.snd.comp .fst) .snd).not.and
      (pr_adj ((hn.comp .fst).comp .fst) ((hc.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd).not

private theorem pr_choose {n D c b : α→ℕ} (hn : Primrec n) (hD : Primrec D) (hc : Primrec c)
    (hb : Primrec b) : Primrec fun x => choose (n x) (D x) (c x) (b x) :=
  Primrec.ite ((pr_good hn hD hc).and ((Primrec.eq.comp hb (.const 0)).or
    (Primrec.nat_le.comp (pr_score hn hc) (pr_score hn (Primrec.nat_sub.comp hb (.const 1)))) ))
    (Primrec.nat_add.comp hc (.const 1)) hb

private theorem pr_scan {n D k : α→ℕ} (hn : Primrec n) (hD : Primrec D) (hk : Primrec k) :
    Primrec fun x => scan (n x) (D x) (k x) := by
  have st : Primrec₂ fun (x : α) (p : ℕ×ℕ) => choose (n x) (D x) p.1 p.2 :=
    pr_choose (hn.comp .fst) (hD.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  apply (Primrec.nat_rec' hk (.const 0) st).of_eq
  intro x
  induction k x with
  | zero => rfl
  | succ j ih => simpa [scan] using congrArg (choose (n x) (D x) j) ih

theorem computable_finder : Computable₂ findGraph := by
  apply Primrec₂.to_comp
  exact pr_scan Primrec.fst Primrec.snd (pr_pow2 (Primrec.nat_mul.comp .fst .fst))

end SparseGraphSearch

namespace SparseGraphSearch

open OMA.S_mo_66384

theorem finder_correct (n D : ℕ) :
    (findGraph n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
    ∀ code, findGraph n D = code+1 → qualifies D (graphOfCode n code) ∧
      ∀ G : SimpleGraph (Fin n), qualifies D G →
        (graphOfCode n code).edgeSet.ncard ≤ G.edgeSet.ncard := by
  have info := scan_correct n D (2^(n*n))
  change (findGraph n D=0 ∧ _) ∨ ∃ b, findGraph n D=b+1 ∧ _ at info
  rcases info with ⟨hz,hn⟩|⟨b,hb,hbound,hgood,hmin⟩
  · refine ⟨⟨fun _ => ?_,fun _ => hz⟩,?_⟩
    · rintro ⟨G,hG⟩
      obtain ⟨c,hc,e⟩ := encode_graph G
      exact hn c hc (good_iff.mpr (e ▸ hG))
    · intro c hc
      omega
  · have existsG : ∃ G : SimpleGraph (Fin n), qualifies D G :=
      ⟨_,good_iff.mp hgood⟩
    refine ⟨⟨fun h => by omega,fun hn => (hn existsG).elim⟩,?_⟩
    intro c hc
    have eq : c=b := by omega
    subst c
    refine ⟨good_iff.mp hgood,?_⟩
    intro G hG
    obtain ⟨a,ha,e⟩ := encode_graph G
    have best := hmin a ha (good_iff.mpr (e ▸ hG))
    rw [score_eq,score_eq,e] at best
    omega

private theorem ncard_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

private theorem ncard_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

theorem whole : ∃ findGraph : ℕ → ℕ → ℕ, Computable₂ findGraph ∧
    (∀ n D, (findGraph n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
      ∀ code, findGraph n D = code+1 → qualifies D (graphOfCode n code) ∧
        ∀ G : SimpleGraph (Fin n), qualifies D G →
          (graphOfCode n code).edgeSet.ncard ≤ G.edgeSet.ncard) ∧
    ∀ i : Fin 13, ∃ code, findGraph (i.val+3) 4 = code+1 ∧
      (graphOfCode (i.val+3) code).edgeSet.ncard = degreeFourTable[i.val]! := by
  refine ⟨findGraph,computable_finder,finder_correct,?_⟩
  intro i
  let n := i.val+3
  let e := degreeFourTable[i.val]!
  obtain ⟨c,hc,size,lower⟩ := SparseDiameterTwo.practical_table i
  change SparseDiameterTwo.checked n c e at hc
  change (SparseDiameterTwo.packed n c).edgeFinset.card=e at size
  change ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], _ → _ → e≤G.edgeFinset.card at lower
  let W := SparseDiameterTwo.packed n c
  have good : qualifies 4 W :=
    ⟨fun v => (ncard_neighbors W v).le.trans (hc.1 v),hc.2.1,hc.2.2.1⟩
  have hsome : findGraph n 4 ≠ 0 := fun hh => (finder_correct n 4).1.mp hh ⟨W,good⟩
  let b := findGraph n 4-1
  have hb : findGraph n 4=b+1 := by dsimp [b];omega
  refine ⟨b,hb,?_⟩
  obtain ⟨hg,hmin⟩ := (finder_correct n 4).2 b hb
  have best := hmin W good
  rw [ncard_edges W] at best
  change (graphOfCode n b).edgeSet.ncard ≤ (SparseDiameterTwo.packed n c).edgeFinset.card at best
  rw [size] at best
  classical
  have bound := lower (graphOfCode n b) (fun v => by simpa only [← ncard_neighbors (graphOfCode n b) v] using hg.1 v) hg.2.1
  change (graphOfCode n b).edgeSet.ncard = e
  exact best.antisymm (by simpa only [ncard_edges (graphOfCode n b)] using bound)

end SparseGraphSearch

#print axioms SparseGraphSearch.whole
