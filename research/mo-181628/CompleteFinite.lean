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

namespace MO181628

open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-- Operations on the two types of undirected edges, inside H or incident to the newly added u. -/
private theorem star_edge_counts {V : Type*} [Fintype V] (H : SimpleGraph V) (ω : V → Bool) :
    (attach H ω).edgeSet.ncard = H.edgeSet.ncard + (active ω).card := by
  classical
  let lift := Sym2.map (@some V)
  let stem (v : V) : Sym2 (Option V) := s(none, some v)
  have hl : Function.Injective lift := Sym2.map.injective (Option.some_injective _)
  have hs : Function.Injective stem := by intro i j h; simpa [stem, Sym2.eq_iff] using h
  have hn : Disjoint (H.edgeFinset.image lift) ((active ω).image stem) := by
    apply Finset.disjoint_left.2
    intro e he h
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 he
    obtain ⟨b,_,h⟩ := Finset.mem_image.1 h
    simp [lift,stem,Sym2.map_mk] at h
  have he : (attach H ω).edgeFinset = H.edgeFinset.image lift ∪ (active ω).image stem := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      cases a <;> cases b <;>
        simp [attach,active,lift,stem,Sym2.exists,Sym2.map_mk,
          SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      constructor
      · intro h
        exact ⟨_, _, h, Or.inl ⟨rfl,rfl⟩⟩
      · rintro ⟨_, _, ha, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        · exact ha
        · exact ha.symm
  have cardeq (J : SimpleGraph V) : J.edgeSet.ncard = J.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, J.card_edgeSet]
  have cardeq' (J : SimpleGraph (Option V)) : J.edgeSet.ncard = J.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, J.card_edgeSet]
  rw [cardeq', cardeq, he, Finset.card_union_of_disjoint hn,
    Finset.card_image_of_injective _ hl, Finset.card_image_of_injective _ hs]

/-- The independent fresh-edge vector has its expected binomial weight. -/
private theorem star_singleton {V : Type*} [Fintype V] (p : unitInterval) (ω : V → Bool) :
    starLaw V p {ω} = (toNNReal p : ℝ≥0∞)^(active ω).card *
      (toNNReal (σ p) : ℝ≥0∞)^(Fintype.card V - (active ω).card) := by
  classical
  have h : ({ω} : Set (V → Bool)) = Set.univ.pi (fun i => {ω i}) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [h,starLaw,Measure.pi_pi]
  have hv (i : V) : bernoulliMeasure true false p {ω i} =
      if ω i then (toNNReal p : ℝ≥0∞) else toNNReal (σ p) := by
    cases h' : ω i <;> simp
  simp_rw [hv]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter (fun i => ¬ ω i = true)) = Finset.univ \ active ω := by
    ext i
    simp [active]
  rw [hc]
  simp [active, Finset.card_sdiff_of_subset]

/-- Every graph decomposes uniquely into its root-free induced graph and its root's neighbors. -/
private noncomputable def decomposition {V : Type*} : SimpleGraph V × (V → Bool) ≃ SimpleGraph (Option V) := by
  classical
  exact
    { toFun := fun x => attach x.1 x.2
      invFun := fun G => (G.comap some, fun v => decide (G.Adj none (some v)))
      left_inv := by
        rintro ⟨H,ω⟩
        apply Prod.ext
        · ext i j
          rfl
        · funext v
          cases h : ω v <;> simp [attach,h]
      right_inv := by
        intro G
        ext u v
        cases u <;> cases v <;> simp [attach, SimpleGraph.comap, G.adj_comm] }

/-- The exposed graph and independent restored star give precisely the native mathematical
library's binomial random graph law on the enlarged vertex set. -/
theorem restore_law {V : Type*} [Fintype V] (p : unitInterval) :
    Measure.map (fun x : SimpleGraph V × (V → Bool) => attach x.1 x.2)
      ((SimpleGraph.binomialRandom V p).prod (starLaw V p)) =
    SimpleGraph.binomialRandom (Option V) p := by
  classical
  let : IsProbabilityMeasure (starLaw V p) := by unfold starLaw; infer_instance
  apply Measure.ext_of_singleton
  intro J
  obtain ⟨⟨H,ω⟩,rfl⟩ := decomposition.surjective J
  change (Measure.map decomposition _) {decomposition (H,ω)} = _
  rw [Measure.map_apply (by exact Measurable.of_discrete) (measurableSet_singleton _)]
  have pre : decomposition ⁻¹' {decomposition (H,ω)} = {(H,ω)} := by
    ext x; simp
  rw [pre, ← Set.singleton_prod_singleton, Measure.prod_prod]
  change _ = SimpleGraph.binomialRandom (Option V) p {attach H ω}
  rw [SimpleGraph.binomialRandom_singleton, star_singleton, SimpleGraph.binomialRandom_singleton,
      star_edge_counts]
  simp only [Nat.card_eq_fintype_card,Fintype.card_option]
  let n := Fintype.card V
  have he : H.edgeSet.ncard ≤ n.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, H.card_edgeSet]
    exact H.card_edgeFinset_le_card_choose_two
  have ha : (active ω).card ≤ n := Finset.card_le_univ _
  have hsub : (n+1).choose 2 - (H.edgeSet.ncard+(active ω).card) =
      (n.choose 2 - H.edgeSet.ncard) + (n - (active ω).card) := by
    rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right]
    change n + n.choose 2 - _ = _
    omega
  rw [hsub, pow_add, pow_add]
  ac_rfl

noncomputable def nativeCloser {V : Type*} [Fintype V] (G : SimpleGraph (Option V)) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => G.Adj none (some w) ∧ G.dist (some v) (some w) < G.dist (some v) none

/-- The same per-pair estimate directly in Mathlib's standard G(n,p) law. -/
theorem native_pair_tail {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (v : V) (D r k : ℕ) :
    SimpleGraph.binomialRandom (Option V) p
      {G | degreeBounded (G.comap some) D ∧ G.Reachable (some v) none ∧
        G.dist (some v) none ≤ r+1 ∧
        k ≤ (nativeCloser G v).card} ≤
      ((∑ j ∈ Finset.range (r+1), D^j).choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k := by
  classical
  rw [← restore_law p, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have same : (fun x : SimpleGraph V × (V → Bool) => attach x.1 x.2) ⁻¹'
      {G | degreeBounded (G.comap some) D ∧ G.Reachable (some v) none ∧
        G.dist (some v) none ≤ r+1 ∧ k ≤ (nativeCloser G v).card} =
      {x : SimpleGraph V × (V → Bool) | degreeBounded x.1 D ∧
        (attach x.1 x.2).Reachable (some v) none ∧ (attach x.1 x.2).dist (some v) none ≤ r+1 ∧
        k ≤ (closer x.1 x.2 v).card} := by
    ext ⟨H,ω⟩
    have hi : (attach H ω).comap some = H := by ext i j; rfl
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,hi]
    rfl
  rw [same]
  exact attached_pair_tail p v D r k

end MO181628

namespace MO181628
open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

noncomputable def pull {A B : Type*} (e : A ≃ B) : SimpleGraph B ≃ SimpleGraph A where
  toFun G := G.comap e
  invFun H := H.comap e.symm
  left_inv G := by ext i j; simp [SimpleGraph.comap]
  right_inv H := by ext i j; simp [SimpleGraph.comap]

/-- Relabelling a finite binomial random graph preserves its law. -/
theorem relabel_law {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : unitInterval) :
    Measure.map (pull e) (SimpleGraph.binomialRandom B p) = SimpleGraph.binomialRandom A p := by
  classical
  apply Measure.ext_of_singleton
  intro J
  obtain ⟨G,rfl⟩ := (pull e).surjective J
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have pre : pull e ⁻¹' {pull e G} = {G} := by ext x; simp
  rw [pre, SimpleGraph.binomialRandom_singleton, SimpleGraph.binomialRandom_singleton]
  have iso : (pull e G) ≃g G := {toEquiv := e, map_rel_iff' := Iff.rfl}
  have hc : (pull e G).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      (pull e G).card_edgeSet, G.card_edgeSet]
    exact iso.card_edgeFinset_eq
  rw [hc,Nat.card_congr e]

/-- An induced subgraph preserves the stated maximum-degree upper bound. -/
theorem degreeBounded_comap {A B : Type*} [Fintype A] [Fintype B] (e : A ↪ B)
    {G : SimpleGraph B} {D : ℕ} (hG : degreeBounded G D) : degreeBounded (G.comap e) D := by
  classical
  intro v
  apply le_trans _ (hG (e v))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn e
  · intro x hx
    exact (G.mem_neighborFinset _ _).2 (((G.comap e).mem_neighborFinset _ _).1 hx)
  · exact e.injective.injOn

/-- The bad-pair event, in coordinates designating the candidate vertex as the restored vertex. -/
def badPair {V : Type*} [Fintype V] [DecidableEq V] (u : V) (v : {x : V // x ≠ u})
    (r k : ℕ) (G : SimpleGraph V) : Prop :=
  let J := pull (Equiv.optionSubtypeNe u) G
  J.Reachable (some v) none ∧ J.dist (some v) none ≤ r+1 ∧ k ≤ (nativeCloser J v).card

theorem labeled_pair_tail {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (u : V) (v : {x : V // x ≠ u}) (D r k : ℕ) :
    SimpleGraph.binomialRandom V p {G | degreeBounded G D ∧ badPair u v r k G} ≤
      ((∑ j ∈ Finset.range (r+1), D^j).choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k := by
  classical
  let e := Equiv.optionSubtypeNe u
  have h := native_pair_tail p v D r k
  rw [← relabel_law e p, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at h
  apply (measure_mono ?_).trans h
  rintro G ⟨hd, hb⟩
  refine ⟨?_,hb⟩
  exact degreeBounded_comap (Function.Embedding.some.trans e.toEmbedding) hd

/-- Finite all-pairs failure bound in the standard G(n,p) distribution. -/
theorem all_pairs_tail {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (D r k : ℕ) :
    SimpleGraph.binomialRandom V p {G | ∃ u v, badPair u v r k G} ≤
      SimpleGraph.binomialRandom V p {G | ¬ degreeBounded G D} +
      (Fintype.card V : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) *
      (((∑ j ∈ Finset.range (r+1), D^j).choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k) := by
  classical
  let μ := SimpleGraph.binomialRandom V p
  let q := ((∑ j ∈ Finset.range (r+1), D^j).choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k
  let E (u : V) (v : {x : V // x ≠ u}) : Set (SimpleGraph V) :=
    {G | degreeBounded G D ∧ badPair u v r k G}
  have sub : {G : SimpleGraph V | ∃ u v, badPair u v r k G} ⊆
      {G | ¬ degreeBounded G D} ∪ (⋃ u, ⋃ v, E u v) := by
    rintro G ⟨u,v,hv⟩
    by_cases hd : degreeBounded G D
    · exact Or.inr <| Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨v,hd,hv⟩⟩
    · exact Or.inl hd
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  apply add_le_add_right
  calc
    μ (⋃ u, ⋃ v, E u v) ≤ ∑ u : V, μ (⋃ v, E u v) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ u : V, ∑ v, μ (E u v) := Finset.sum_le_sum fun u _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ u : V, ∑ _v : {x : V // x ≠ u}, q := by
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => labeled_pair_tail p u v D r k
    _ = _ := by simp [q,Fintype.card_subtype_compl, nsmul_eq_mul, mul_assoc]
end MO181628

namespace MO181628
open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

private theorem dist_iso {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (v w : A) : H.dist (f v) (f w) = G.dist v w := by
  by_cases hvw : G.Reachable v w
  · have ht := hvw.map f.toHom
    obtain ⟨s,hs⟩ := hvw.exists_walk_length_eq_dist
    obtain ⟨t,ht⟩ := ht.exists_walk_length_eq_dist
    apply Nat.le_antisymm
    · simpa [hs] using H.dist_le (s.map f.toHom)
    · simpa [ht] using G.dist_le (t.map f.symm.toHom)
  · rw [G.dist_eq_zero_of_not_reachable hvw,H.dist_eq_zero_of_not_reachable]
    exact fun h => hvw (SimpleGraph.Iso.reachable_iff.mp h)

noncomputable def closerSet {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.Adj u w ∧ G.dist v w < G.dist v u

theorem badPair_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u : V) (v : {x : V // x ≠ u}) (r k : ℕ) :
    badPair u v r k G ↔ G.Reachable v u ∧ G.dist v u ≤ r+1 ∧ k ≤ (closerSet G u v).card := by
  classical
  let e := Equiv.optionSubtypeNe u
  let J := pull e G
  let f : J ≃g G := {toEquiv := e, map_rel_iff' := Iff.rfl}
  have rel (w t) : G.Reachable (e w) (e t) ↔ J.Reachable w t := SimpleGraph.Iso.reachable_iff (φ := f)
  have di (w t) : G.dist (e w) (e t) = J.dist w t := dist_iso f w t
  let emb : {x : V // x ≠ u} ↪ V := Function.Embedding.subtype _
  have card : (nativeCloser J v).map emb = closerSet G u v := by
    ext w
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      change _ ∈ Finset.univ.filter _ at hz ⊢
      obtain ⟨ha,hd⟩ := (Finset.mem_filter.1 hz).2
      apply Finset.mem_filter.2
      exact ⟨Finset.mem_univ _, (show G.Adj u z from ha), (di _ _).trans_lt (hd.trans_eq (di _ _).symm)⟩
    · intro hw
      obtain ⟨ha,hd⟩ := (Finset.mem_filter.1 hw).2
      let z : {x : V // x ≠ u} := ⟨w,ha.ne.symm⟩
      refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact ha
      · exact (di (some v) (some z)).symm.trans_lt (hd.trans_eq (di (some v) none))
  have hcard := congrArg Finset.card card
  rw [Finset.card_map] at hcard
  change (J.Reachable (some v) none ∧ J.dist (some v) none ≤ r + 1 ∧ _) ↔ _
  rw [← rel (some v) none, ← di (some v) none, hcard]
  rfl

/-- A finite bound for the original question, directly in terms of ordinary graph distances. -/
theorem graph_drift_bound {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval) (D r k : ℕ) :
    SimpleGraph.binomialRandom V p
      {G | ∃ u v, v ≠ u ∧ G.Reachable v u ∧ G.dist v u ≤ r+1 ∧ k ≤ (closerSet G u v).card} ≤
      SimpleGraph.binomialRandom V p {G | ¬ degreeBounded G D} +
      (Fintype.card V : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) *
      (((∑ j ∈ Finset.range (r+1), D^j).choose k : ℝ≥0∞) * (toNNReal p : ℝ≥0∞)^k) := by
  apply (measure_mono ?_).trans (all_pairs_tail p D r k)
  rintro G ⟨u,v,hvu,h⟩
  exact ⟨u,⟨v,hvu⟩,(badPair_iff G u ⟨v,hvu⟩ r k).2 h⟩
end MO181628
