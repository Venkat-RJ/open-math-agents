import Mathlib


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

#print axioms SparseDiameterTwo.explicit_lower
#print axioms SparseDiameterTwo.eight_lower
#print axioms SparseDiameterTwo.witness15
