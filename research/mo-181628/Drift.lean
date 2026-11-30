import Mathlib

/-! Short paths in the deleted graph and the finite probability estimate behind MO 181628. -/

namespace MO181628

open SimpleGraph MeasureTheory
open scoped ENNReal

/-- A shortest walk to any vertex closer than u stays entirely in the graph without u. -/
theorem shorter_walk_avoids {V : Type*} (G : SimpleGraph V) {v u w : V}
    (p : G.Walk v w) (h : p.length < G.dist v u) : u ∉ p.support := by
  classical
  intro hu
  exact (not_lt_of_ge (le_trans (G.dist_le (p.takeUntil u hu)) (p.length_takeUntil_le_length hu))) h

/-- The ball in the graph remaining after u is removed, including its root. -/
def deletedBall {V : Type*} (G : SimpleGraph V) (u v : V) (r : ℕ) : Set V :=
  {w | ∃ (hv : v ≠ u) (hw : w ≠ u),
    ∃ q : (G.induce {x | x ≠ u}).Walk ⟨v,hv⟩ ⟨w,hw⟩, q.length ≤ r}

/-- All neighbors that are closer to v lie in the same ball computed without any u-edges. -/
theorem closer_neighbors_subset {V : Type*} (G : SimpleGraph V) {u v : V} {r : ℕ}
    (h : G.dist v u ≤ r + 1) (hr : G.Reachable v u) :
    {w | G.Adj u w ∧ G.dist v w < G.dist v u} ⊆ G.neighborSet u ∩ deletedBall G u v r := by
  classical
  rintro w ⟨huw, hw⟩
  have hreach := hr.trans huw.reachable
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have ha := shorter_walk_avoids G p (hp.trans_lt hw)
  have hs : ∀ x ∈ p.support, x ∈ ({x | x ≠ u} : Set V) := by
    rintro x hx rfl
    exact ha hx
  let hf := p.induce {x | x ≠ u} hs
  refine ⟨huw, hs _ p.start_mem_support, hs _ p.end_mem_support, hf, ?_⟩
  have hl := congrArg SimpleGraph.Walk.length (p.map_induce hs)
  have heq : hf.length = p.length := by
    change ((p.induce _ hs).map _).length = _ at hl
    rw [SimpleGraph.Walk.length_map] at hl
    exact hl
  omega

/-- A union bound for a random incidence set on a fixed exposed ball. -/
theorem incidence_tail {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Finset V) (k : ℕ) (p : ℝ≥0∞) (star : Ω → Finset V)
    (h : ∀ S ∈ B.powersetCard k, μ {ω | S ⊆ star ω} ≤ p ^ k) :
    μ {ω | k ≤ ((star ω) ∩ B).card} ≤ B.card.choose k * p ^ k := by
  classical
  calc
    _ ≤ μ (⋃ S ∈ B.powersetCard k, {ω | S ⊆ star ω}) := by
      apply measure_mono
      intro ω hω
      obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq hω
      exact Set.mem_iUnion.2 ⟨S, Set.mem_iUnion.2 ⟨Finset.mem_powersetCard.2
        ⟨fun a ha => (Finset.mem_inter.1 (hS ha)).2, hs⟩,
        fun a ha => (Finset.mem_inter.1 (hS ha)).1⟩⟩
    _ ≤ ∑ S ∈ B.powersetCard k, μ {ω | S ⊆ star ω} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ B.powersetCard k, p ^ k := Finset.sum_le_sum h
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

open ProbabilityTheory unitInterval

/-- Fresh edge indicators, one independent Bernoulli variable at each possible endpoint. -/
noncomputable def starLaw (V : Type*) [Fintype V] (p : unitInterval) : Measure (V → Bool) :=
  Measure.pi (fun _ : V => bernoulliMeasure true false p)

/-- The vertices reached by the fresh edges. -/
def active {V : Type*} [Fintype V] (ω : V → Bool) : Finset V :=
  Finset.univ.filter fun v => ω v

/-- Requiring a fixed collection of fresh edges has probability exactly p to its cardinality. -/
theorem star_contains {V : Type*} [Fintype V] (p : unitInterval) (S : Finset V) :
    starLaw V p {ω | S ⊆ active ω} = (toNNReal p : ℝ≥0∞) ^ S.card := by
  classical
  have h : {ω | S ⊆ active ω} = (S : Set V).pi (fun _ => ({true} : Set Bool)) := by
    ext ω
    simp [Set.mem_pi, active, Finset.subset_iff]
  rw [h, starLaw, Measure.pi_pi_finset]
  simp

/-- Conditioning on the graph which does not touch u permits an arbitrary exposed ball B. -/
theorem exposed_ball_tail {V H : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν] (p : unitInterval)
    (B : H → Finset V) (M k : ℕ) (hM : ∀ h, (B h).card ≤ M)
    (hmeas : MeasurableSet {x : H × (V → Bool) | k ≤ (active x.2 ∩ B x.1).card}) :
    (ν.prod (starLaw V p)) {x : H × (V → Bool) | k ≤ (active x.2 ∩ B x.1).card} ≤
      M.choose k * (toNNReal p : ℝ≥0∞)^k := by
  let : IsProbabilityMeasure (starLaw V p) := by unfold starLaw; infer_instance
  rw [Measure.prod_apply hmeas]
  calc
    _ ≤ ∫⁻ _ : H, (M.choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k ∂ν := by
      apply lintegral_mono
      intro z
      apply (incidence_tail (starLaw V p) (B z) k (toNNReal p) active ?_).trans
      · exact mul_le_mul_left (by exact_mod_cast Nat.choose_le_choose k (hM z)) _
      · intro S hS
        rw [star_contains, (Finset.mem_powersetCard.1 hS).2]
    _ = _ := by simp

/-- Reattaching u to a revealed graph. Its still-unrevealed incident edges are omega. -/
def attach {V : Type*} (H : SimpleGraph V) (ω : V → Bool) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some w => ω w = true
    | some w, none => ω w = true
    | some v, some w => H.Adj v w
  symm := ⟨by rintro (_ | v) (_ | w) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | v) <;> simp⟩

/-- A finite breadth-first ball including its center. -/
noncomputable def ballSet {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ → V → Finset V := by
  classical
  exact fun r => Nat.rec (fun v => {v}) (fun _ prior v =>
    {v} ∪ (H.neighborFinset v).biUnion prior) r

theorem walk_endpoint_in_ball {V : Type*} [Fintype V] (H : SimpleGraph V)
    {v w : V} (q : H.Walk v w) {r : ℕ} (h : q.length ≤ r) : w ∈ ballSet H r v := by
  classical
  induction r generalizing v w with
  | zero =>
    have hw : v = w := q.eq_of_length_eq_zero (by omega)
    simp [ballSet, hw]
  | succ r ih =>
    cases q with
    | nil => simp [ballSet]
    | cons h₁ q =>
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.2 ⟨_, (H.mem_neighborFinset _ _).2 h₁, ih q (by simpa using h)⟩

/-- Cardinal bound using only the maximum degree of the revealed graph. -/
theorem card_ballSet {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (degree : ∀ v, H.degree v ≤ D) (r : ℕ) (v : V) :
    (ballSet H r v).card ≤ ∑ j ∈ Finset.range (r + 1), D ^ j := by
  classical
  induction r generalizing v with
  | zero => simp [ballSet]
  | succ r ih =>
    have heq : ballSet H (r + 1) v = {v} ∪ (H.neighborFinset v).biUnion (ballSet H r) := by
      ext w
      simp [ballSet, SimpleGraph.mem_neighborFinset]
    rw [heq]
    calc
      _ ≤ 1 + ((H.neighborFinset v).biUnion (ballSet H r)).card := by
        simpa using Finset.card_union_le ({v} : Finset V) ((H.neighborFinset v).biUnion (ballSet H r))
      _ ≤ 1 + ∑ w ∈ H.neighborFinset v, (ballSet H r w).card := Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _w ∈ H.neighborFinset v, ∑ j ∈ Finset.range (r+1), D^j :=
        Nat.add_le_add_left (Finset.sum_le_sum fun w _ => ih w) 1
      _ ≤ 1 + D * (∑ j ∈ Finset.range (r+1), D^j) := by
        simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        gcongr
        exact degree v
      _ = _ := by
        rw [Finset.sum_range_succ' _ (r+1), Finset.mul_sum]
        simp [pow_succ', add_comm]

/-- A walk avoiding the added vertex projects back to the original graph without changing length. -/
def forgetRoot {V : Type*} (H : SimpleGraph V) (ω : V → Bool) :
    ((attach H ω).induce {x | x ≠ none}) →g H where
  toFun z := z.1.get (Option.isSome_iff_ne_none.2 z.2)
  map_rel' := by
    rintro ⟨(_ | a), ha⟩ ⟨(_ | b), hb⟩ hab <;> first | contradiction | exact hab

/-- Reattaching arbitrary u-edges cannot produce a closer neighbor outside the revealed ball. -/
theorem attach_closer {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (ω : V → Bool)
    {v w : V} {r : ℕ} (hr : (attach H ω).Reachable (some v) none)
    (hnear : (attach H ω).dist (some v) none ≤ r+1)
    (hadj : (attach H ω).Adj none (some w))
    (hclose : (attach H ω).dist (some v) (some w) < (attach H ω).dist (some v) none) :
    w ∈ active ω ∩ ballSet H r v := by
  classical
  obtain ⟨_, hv, hw, q, hq⟩ := closer_neighbors_subset (attach H ω) hnear hr ⟨hadj,hclose⟩
  refine Finset.mem_inter.2 ⟨?_, ?_⟩
  · simpa [active] using (show ω w = true from hadj)
  · exact walk_endpoint_in_ball H (q.map (forgetRoot H ω)) (by simpa using hq)

/-- Degree cutoff for the exposed graph before any incident edge is sampled. -/
def degreeBounded {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) : Prop := by
  classical exact ∀ v : V, H.degree v ≤ D

/-- Neighbors of the added vertex that reduce the distance to the specified center. -/
noncomputable def closer {V : Type*} [Fintype V] (H : SimpleGraph V) (ω : V → Bool) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (attach H ω).Adj none (some w) ∧
    (attach H ω).dist (some v) (some w) < (attach H ω).dist (some v) none

private instance graphMeasurableSingleton {V : Type*} [Finite V] : MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have h := (measurableSet_singleton G.edgeSet).preimage SimpleGraph.measurable_edgeSet
    simpa [Set.preimage, SimpleGraph.edgeSet_eq_iff] using h

/-- A per-pair drift bound for a G(n−1,p) graph with its independent last star restored. -/
theorem attached_pair_tail {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (v : V) (D r k : ℕ) :
    ((SimpleGraph.binomialRandom V p).prod (starLaw V p))
      {x : SimpleGraph V × (V → Bool) |
        degreeBounded x.1 D ∧ (attach x.1 x.2).Reachable (some v) none ∧
        (attach x.1 x.2).dist (some v) none ≤ r+1 ∧ k ≤ (closer x.1 x.2 v).card} ≤
      ((∑ j ∈ Finset.range (r+1), D^j).choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k := by
  classical
  let B (H : SimpleGraph V) := if degreeBounded H D then ballSet H r v else ∅
  have hb (H : SimpleGraph V) : (B H).card ≤ ∑ j ∈ Finset.range (r+1), D^j := by
    dsimp [B]
    split_ifs with h
    · exact card_ballSet H D h r v
    · simp
  apply le_trans (measure_mono ?_) (exposed_ball_tail
    (SimpleGraph.binomialRandom V p) p B _ k hb ?_)
  · rintro ⟨H, ω⟩ ⟨hd, hr, hnear, hk⟩
    change k ≤ (active ω ∩ B H).card
    apply hk.trans (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨ha, hc⟩ := (Finset.mem_filter.1 hw).2
    simpa [B, hd] using attach_closer H ω hr hnear ha hc
  · exact .of_discrete

end MO181628
