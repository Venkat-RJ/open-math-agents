import Mathlib

/-!
# Can torsion generate a finitely generated linear pro-p group with no open solvable subgroup?

Source: https://mathoverflow.net/questions/443826
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

The two coefficient rings are the p-adic integers and the formal power series
over the prime field, with their usual topologies. A topological group is
identified with a closed linear subgroup through a closed embedding. A
compact Hausdorff totally disconnected group is pro-p precisely when each
quotient by an open normal subgroup is a p-group. Topological generation is
expressed by containment in closed subgroups. Solvability is abstract derived
length, as in the source.
-/
namespace OMA.S_mo_443826
open Topology
open scoped PowerSeries.WithPiTopology

def Generates {G : Type} [Group G] [TopologicalSpace G] (s : Set G) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → s ⊆ H → H = ⊤

def RingClaim (p : ℕ) (R : Type) [CommRing R] [TopologicalSpace R] : Prop :=
  ∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G],
    (∃ f : G →* Matrix.GeneralLinearGroup (Fin n) R, IsClosedEmbedding f) →
    (∀ H : OpenNormalSubgroup G, IsPGroup p (G ⧸ H.toSubgroup)) →
    (∃ s : Finset G, Generates (s : Set G)) →
    (∀ H : OpenSubgroup G, ¬ Group.IsSolvable H) →
    ¬ Generates {x : G | IsOfFinOrder x}

end OMA.S_mo_443826

namespace TorsionSeries
open Matrix Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev SL (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R
abbrev u {R : Type*} [CommRing R] (t : R) : SL R :=
  Matrix.SpecialLinearGroup.transvection (i:=0) (j:=1) (by decide) t
abbrev l {R : Type*} [CommRing R] (t : R) : SL R :=
  Matrix.SpecialLinearGroup.transvection (i:=1) (j:=0) (by decide) t

def generated {R : Type*} [CommRing R] (t : R) : Subgroup (SL R) := Subgroup.closure {u t,l t}

theorem trans_pow {R : Type*} [CommRing R] {i j : Fin 2} (ij : i≠j) (t : R) (k : ℕ) :
    Matrix.SpecialLinearGroup.transvection ij t ^ k = Matrix.SpecialLinearGroup.transvection ij ((k:R)*t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
    exact Subtype.ext (Matrix.transvection_mul_transvection_same i j ij _ _)

theorem torsion_generator {R : Type*} [CommRing R] [CharP R 5] (t : R) :
    u t ^ 5 = 1 ∧ l t ^ 5 = 1 := by
  have h : (5:R) = 0 := CharP.cast_eq_zero R 5
  simp [u,l,trans_pow,h]

theorem map_trans {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {i j : Fin 2} (ij : i≠j) (t : R) : Matrix.SpecialLinearGroup.map f (Matrix.SpecialLinearGroup.transvection ij t) =
      Matrix.SpecialLinearGroup.transvection ij (f t) := by
  apply Subtype.ext
  change f.mapMatrix (1 + Matrix.single i j t) = 1 + Matrix.single i j (f t)
  rw [map_add,map_one]
  congr 1
  ext a b
  by_cases ha : i=a <;> by_cases hb : j=b <;> simp_all [RingHom.mapMatrix_apply]

theorem image_generated {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) :
    (generated t).map (Matrix.SpecialLinearGroup.map f) = generated (f t) := by
  simp [generated,MonoidHom.map_closure,u,l,map_trans,Set.image_insert_eq]

theorem generate_field : generated (1:F) = ⊤ := by
  apply top_unique
  intro A _
  refine Matrix.SL2.transvection_induction (fun A => A ∈ generated (1:F)) ?_ ?_ A
  · intro i j h c
    have cu : u c ∈ generated (1:F) := by
      have a : u (1:F) ∈ generated (1:F) := Subgroup.subset_closure (k:=({u (1:F),l (1:F)} : Set (SL F))) (by simp)
      have q := (generated (1:F)).pow_mem a c.val
      simpa [u,trans_pow] using q
    have cl : l c ∈ generated (1:F) := by
      have a : l (1:F) ∈ generated (1:F) := Subgroup.subset_closure (k:=({u (1:F),l (1:F)} : Set (SL F))) (by simp)
      have q := (generated (1:F)).pow_mem a c.val
      simpa [l,trans_pow] using q
    fin_cases i <;> fin_cases j <;> first | exact cu | exact cl | exact (h rfl).elim
  · intro _ _; exact (generated (1:F)).mul_mem

theorem nonsolvable_field : ¬ Group.IsSolvable (SL F) := by
  let : Group.IsPerfect (SL F) := ⟨Matrix.SL2.commutator_eq_top (a:=(2:F)) (by decide) (by decide)⟩
  have : Nontrivial (SL F) := ⟨⟨u 1,1,by
    intro eq
    have h := congrArg (fun a : SL F => a 0 1) eq
    simp [u,Matrix.SpecialLinearGroup.transvection_coe] at h⟩⟩
  exact Group.IsPerfect.not_isSolvable _

theorem nonsolvable_polynomial : ¬ Group.IsSolvable (generated (Polynomial.X : F[X])) := by
  let f := Matrix.SpecialLinearGroup.map (n:=Fin 2) (Polynomial.evalRingHom (1:F))
  let H := generated (Polynomial.X : F[X])
  have h : H.map f = ⊤ := by simpa [H,f,generate_field] using image_generated (Polynomial.evalRingHom (1:F)) (Polynomial.X : F[X])
  have r : Function.Surjective (f.comp H.subtype) := by
    apply MonoidHom.range_eq_top.mp
    simpa [MonoidHom.range_comp] using h
  intro _; exact nonsolvable_field (Group.isSolvable_of_surjective r)

theorem nonsolvable_series : ¬ Group.IsSolvable (generated (PowerSeries.X : PowerSeries F)) := by
  let f := Matrix.SpecialLinearGroup.map (n:=Fin 2) (Polynomial.coeToPowerSeries.ringHom (R:=F))
  let H := generated (Polynomial.X : F[X])
  have h : H.map f = generated (PowerSeries.X : PowerSeries F) := by
    simpa [H,f] using image_generated (Polynomial.coeToPowerSeries.ringHom (R:=F)) (Polynomial.X : F[X])
  have inj : Function.Injective f := by
    intro a b hab; apply Matrix.SpecialLinearGroup.ext; intro i j
    exact (Polynomial.coe_injective F) (congrArg (fun z : SL (PowerSeries F) => z i j) hab)
  let ψ := f.subgroupMap H
  intro solv
  rw [← h] at solv
  exact nonsolvable_polynomial (Group.isSolvable_of_isSolvable_injective (f:=ψ) (fun a b q => Subtype.ext (inj (congrArg Subtype.val q))))

end TorsionSeries

namespace TorsionCongruence
open Matrix Filter Topology
open scoped PowerSeries.WithPiTopology
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev R := PowerSeries F
abbrev M := Matrix (Fin 2) (Fin 2) R
abbrev S := Matrix.SpecialLinearGroup (Fin 2) R

instance : CharP R 5 := charP_of_injective_ringHom (PowerSeries.C (R:=F)).injective 5
instance : CompactSpace R := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → F))
instance : TotallyDisconnectedSpace R := inferInstanceAs (TotallyDisconnectedSpace ((Unit →₀ ℕ) → F))
instance : CompactSpace M := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → R))
instance : TotallyDisconnectedSpace M := inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → R))
instance : CompactSpace S := Matrix.SpecialLinearGroup.isClosedEmbedding_val.compactSpace
instance : TotallyDisconnectedSpace S := inferInstanceAs (TotallyDisconnectedSpace (Subtype _))

/-- Reduction of the entries modulo the formal variable. -/
noncomputable abbrev reduction : S →* Matrix.SpecialLinearGroup (Fin 2) F :=
  Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff

theorem matrix_bounds (A : S) (h : reduction A = 1) :
    ∃ B : M, A.1 = 1 + (PowerSeries.X : R) • B := by
  classical
  have dv (i j : Fin 2) : PowerSeries.X ∣ (A.1-1 : M) i j := by
    apply PowerSeries.X_dvd_iff.mpr
    have h' := congrArg (fun a : Matrix.SpecialLinearGroup (Fin 2) F => a i j) h
    change PowerSeries.constantCoeff (A i j) = (1 : Matrix (Fin 2) (Fin 2) F) i j at h'
    rw [Matrix.sub_apply,map_sub,h']
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  choose B hB using dv
  refine ⟨B,?_⟩
  apply Matrix.ext; intro i j
  have q := hB i j
  change A i j - (1:M) i j = PowerSeries.X*B i j at q
  change A i j = (1:M) i j + PowerSeries.X*B i j
  rw [← q]; abel

/-- Every element of the principal congruence group tends to the identity
along its successive fifth powers in the coefficient topology. -/
theorem fifth_powers_tend (A : S) (h : reduction A = 1) :
    Tendsto (fun k : ℕ => A ^ 5^k) atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := matrix_bounds A h
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto F ..).mpr
  intro d
  apply tendsto_atTop_of_eventually_const
  intro k hk
  have exp : d < 5^k := lt_trans hk (Nat.lt_pow_self (by decide : 1 < 5))
  have form : (A^(5^k)).1 = 1 + (PowerSeries.X^(5^k) : R) • (B^(5^k)) := by
    rw [Matrix.SpecialLinearGroup.coe_pow,hB,add_pow_char_pow_of_commute 5 k (Commute.one_left _),one_pow,smul_pow]
  change (PowerSeries.coeff d) ((A^(5^k)).1 i j) = (PowerSeries.coeff d) ((1:M) i j)
  rw [form,Matrix.add_apply,map_add,Matrix.smul_apply,smul_eq_mul,PowerSeries.coeff_X_pow_mul',if_neg (not_le.mpr exp),add_zero]

/-- Every continuous homomorphic image in a discrete group is a 5-group. -/
theorem quotients_pgroup (H : Subgroup S) (hH : H ≤ reduction.ker)
    (Q : Type*) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : H →* Q) (fc : Continuous f) (sur : Function.Surjective f) : IsPGroup 5 Q := by
  intro q
  obtain ⟨a,rfl⟩ := sur q
  have tend : Tendsto (fun k : ℕ => a ^ 5^k) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr; exact fifth_powers_tend a.val (hH a.property)
  have ft := (fc.tendsto 1).comp tend
  rw [nhds_discrete,tendsto_pure] at ft
  have ev := ft.exists
  obtain ⟨k,hk⟩ := ev
  exact ⟨k,by simpa using hk⟩

end TorsionCongruence

namespace TorsionExample
open TorsionSeries TorsionCongruence Matrix Topology
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
open scoped PowerSeries.WithPiTopology
noncomputable abbrev X := (PowerSeries.X : TorsionCongruence.R)
noncomputable abbrev W := (TorsionSeries.generated X).topologicalClosure

instance : CompactSpace W := isCompact_iff_compactSpace.mp (TorsionSeries.generated X).isClosed_topologicalClosure.isCompact
instance : TotallyDisconnectedSpace W := inferInstanceAs (TotallyDisconnectedSpace (Subtype _))

theorem principal : W ≤ reduction.ker := by
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le _).mpr
    intro a ha
    rcases ha with h|h
    · rw [h]; change Matrix.SpecialLinearGroup.map _ _ = 1
      rw [map_trans]; simp
    · have h' : a=l X := h; rw [h']; change Matrix.SpecialLinearGroup.map _ _ = 1
      rw [map_trans]; simp
  · exact isClosed_singleton.preimage (PowerSeries.WithPiTopology.continuous_constantCoeff TorsionSeries.F).specialLinearGroup_map

theorem finite_quotients (N : OpenNormalSubgroup W) : IsPGroup 5 (W ⧸ N.toSubgroup) := by
  let : DiscreteTopology (W ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  exact quotients_pgroup W principal _ (QuotientGroup.mk' _) continuous_quotient_mk' (QuotientGroup.mk'_surjective _)

theorem no_solvable_open (U : OpenSubgroup W) : ¬ Group.IsSolvable U := by
  intro sol
  obtain ⟨N,hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one U.isClopen U.one_mem
  have sub : N.toSubgroup ≤ U.toSubgroup := hN
  have nsol : Group.IsSolvable N.toSubgroup := Group.isSolvable_of_isSolvable_injective
    (f:=Subgroup.inclusion sub) (Subgroup.inclusion_injective _)
  let : Finite (W ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let : Group.IsNilpotent (W ⧸ N.toSubgroup) := (finite_quotients N).isNilpotent
  let : Group.IsSolvable W := (Group.isSolvable_iff_subgroup_quotient _).mpr ⟨nsol,inferInstance⟩
  exact nonsolvable_series (Group.isSolvable_of_isSolvable_injective
    (f:=Subgroup.inclusion (generated X).le_topologicalClosure) (Subgroup.inclusion_injective _))

noncomputable def genU : W := ⟨u X,(generated X).le_topologicalClosure (Subgroup.subset_closure (by simp))⟩
noncomputable def genL : W := ⟨l X,(generated X).le_topologicalClosure (Subgroup.subset_closure (by simp))⟩

theorem exponent : genU^5 = 1 ∧ genL^5 = 1 :=
  ⟨Subtype.ext (torsion_generator X).1,Subtype.ext (torsion_generator X).2⟩

theorem closed_generators (H : Subgroup W) (hc : IsClosed (H : Set W))
    (hu : genU ∈ H) (hl : genL ∈ H) : H = ⊤ := by
  let E := H.map W.subtype
  have ec : IsClosed (E : Set TorsionCongruence.S) :=
    (generated X).isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  have incl : W ≤ E := by
    apply Subgroup.topologicalClosure_minimal _ _ ec
    apply (Subgroup.closure_le _).mpr
    intro a ha
    rcases ha with h|h
    · exact ⟨genU,hu,h.symm⟩
    · have h' : a=l X := h; exact ⟨genL,hl,h'.symm⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,eq⟩ := incl a.property
  exact (Subtype.ext eq : b=a) ▸ hb

/-- The ambient closed matrix embedding has dimension two. -/
noncomputable def embedding : W →* Matrix.GeneralLinearGroup (Fin 2) TorsionCongruence.R :=
  Matrix.SpecialLinearGroup.toGL.comp W.subtype

theorem closed_embedding : IsClosedEmbedding embedding :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.comp (generated X).isClosed_topologicalClosure.isClosedEmbedding_subtypeVal

end TorsionExample

namespace TorsionExample
open OMA.S_mo_443826
open scoped PowerSeries.WithPiTopology

/-- Even restricting the coefficient ring to F₅[[T]] falsifies the proposed implication. -/
theorem series_counterexample : ¬ RingClaim 5 (PowerSeries (ZMod 5)) := by
  classical
  intro c
  have fg : ∃ s : Finset W, Generates (s : Set W) := by
    refine ⟨{genU,genL},?_⟩
    intro H hc incl
    exact closed_generators H hc (incl (by simp)) (incl (by simp))
  have tors : Generates {a : W | IsOfFinOrder a} := by
    intro H hc incl
    have hu : IsOfFinOrder genU := isOfFinOrder_iff_pow_eq_one.mpr ⟨5,by decide,exponent.1⟩
    have hl : IsOfFinOrder genL := isOfFinOrder_iff_pow_eq_one.mpr ⟨5,by decide,exponent.2⟩
    exact closed_generators H hc (@incl genU hu) (@incl genL hl)
  exact c 2 W ⟨embedding,closed_embedding⟩ finite_quotients fg no_solvable_open tors

theorem disproof : ¬ (∀ (p : ℕ) [Fact p.Prime], RingClaim p (PadicInt p) ∧ RingClaim p (PowerSeries (ZMod p))) := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact series_counterexample (h 5).2
end TorsionExample
