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

namespace TorsionAllCongruence
open Matrix Filter Topology
open scoped PowerSeries.WithPiTopology
variable (p : ℕ) [Fact p.Prime]
abbrev F := ZMod p
abbrev R := PowerSeries (F p)
abbrev M := Matrix (Fin 3) (Fin 3) (R p)
abbrev S := Matrix.SpecialLinearGroup (Fin 3) (R p)

instance : CharP (R p) p := charP_of_injective_ringHom (PowerSeries.C (R:=F p)).injective p
instance : CompactSpace (R p) := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → (F p)))
instance : TotallyDisconnectedSpace (R p) := inferInstanceAs (TotallyDisconnectedSpace ((Unit →₀ ℕ) → (F p)))
instance : CompactSpace (M p) := inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → (R p)))
instance : TotallyDisconnectedSpace (M p) := inferInstanceAs (TotallyDisconnectedSpace (Fin 3 → Fin 3 → (R p)))
instance : CompactSpace (S p) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.compactSpace
instance : TotallyDisconnectedSpace (S p) := inferInstanceAs (TotallyDisconnectedSpace (Subtype _))

/-- Reduction of the entries modulo the formal variable. -/
noncomputable abbrev reduction : S p →* Matrix.SpecialLinearGroup (Fin 3) (F p) :=
  Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff

theorem matrix_bounds (A : S p) (h : reduction p A = 1) :
    ∃ B : M p, A.1 = 1 + (PowerSeries.X : R p) • B := by
  classical
  have dv (i j : Fin 3) : PowerSeries.X ∣ (A.1-1 : M p) i j := by
    apply PowerSeries.X_dvd_iff.mpr
    have h' := congrArg (fun a : Matrix.SpecialLinearGroup (Fin 3) (F p) => a i j) h
    change PowerSeries.constantCoeff (A i j) = (1 : Matrix (Fin 3) (Fin 3) (F p)) i j at h'
    rw [Matrix.sub_apply,map_sub,h']
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  choose B hB using dv
  refine ⟨B,?_⟩
  apply Matrix.ext; intro i j
  have q := hB i j
  change A i j - (1:M p) i j = PowerSeries.X*B i j at q
  change A i j = (1:M p) i j + PowerSeries.X*B i j
  rw [← q]; abel

/-- Every element of the principal congruence group tends to the identity
along its successive p-power iterates in the coefficient topology. -/
theorem prime_powers_tend (A : S p) (h : reduction p A = 1) :
    Tendsto (fun k : ℕ => A ^ p^k) atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := matrix_bounds p A h
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto (F p) ..).mpr
  intro d
  apply tendsto_atTop_of_eventually_const
  intro k hk
  have exp : d < p^k := lt_trans hk (Nat.lt_pow_self ((Fact.out : p.Prime).one_lt))
  have form : (A^(p^k)).1 = 1 + (PowerSeries.X^(p^k) : R p) • (B^(p^k)) := by
    rw [Matrix.SpecialLinearGroup.coe_pow,hB,add_pow_char_pow_of_commute p k (Commute.one_left _),one_pow,smul_pow]
  change (PowerSeries.coeff d) ((A^(p^k)).1 i j) = (PowerSeries.coeff d) ((1:M p) i j)
  rw [form,Matrix.add_apply,map_add,Matrix.smul_apply,smul_eq_mul,PowerSeries.coeff_X_pow_mul',if_neg (not_le.mpr exp),add_zero]

/-- Every continuous homomorphic image in a discrete group is a p-group. -/
theorem quotients_pgroup (H : Subgroup (S p)) (hH : H ≤ (reduction p).ker)
    (Q : Type*) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : H →* Q) (fc : Continuous f) (sur : Function.Surjective f) : IsPGroup p Q := by
  intro q
  obtain ⟨a,rfl⟩ := sur q
  have tend : Tendsto (fun k : ℕ => a ^ p^k) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr; exact prime_powers_tend p a.val (hH a.property)
  have ft := (fc.tendsto 1).comp tend
  rw [nhds_discrete,tendsto_pure] at ft
  have ev := ft.exists
  obtain ⟨k,hk⟩ := ev
  exact ⟨k,by simpa using hk⟩

end TorsionAllCongruence

namespace TorsionAll
open Matrix TorsionAllCongruence Topology
open scoped commutatorElement PowerSeries.WithPiTopology
variable (p : ℕ) [Fact p.Prime]
abbrev Pair := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}
noncomputable abbrev E {A : Type*} [CommRing A] (ij : Pair) (a : A) :=
  SpecialLinearGroup.transvection ij.2 a
noncomputable abbrev gen (ij : Pair) : S p := E ij PowerSeries.X
noncomputable abbrev subgroup := (Subgroup.closure (Set.range (gen p))).topologicalClosure

theorem steinberg {A : Type*} [CommRing A] {i k j : Fin 3}
    (ik : i ≠ k) (kj : k ≠ j) (ij : i ≠ j) (a b : A) :
    ⁅SpecialLinearGroup.transvection ik a, SpecialLinearGroup.transvection kj b⁆ = SpecialLinearGroup.transvection ij (a*b) := by
  have eq : SpecialLinearGroup.transvection ik a * SpecialLinearGroup.transvection kj b =
      SpecialLinearGroup.transvection ij (a*b) * SpecialLinearGroup.transvection kj b * SpecialLinearGroup.transvection ik a := by
    apply Subtype.ext
    simp [SpecialLinearGroup.transvection_coe,add_mul,mul_add,
      single_mul_single_of_ne _ _ _ _ kj.symm,single_mul_single_of_ne _ _ _ _ ij.symm,add_comm,add_left_comm,add_assoc]
  rw [commutatorElement_def,eq]; group

theorem derived_trans (d : ℕ) (ij : Pair) : ∃ a : subgroup p,
    a ∈ derivedSeries (subgroup p) d ∧ a.val = E ij (PowerSeries.X ^ (2^d) : R p) := by
  induction d generalizing ij with
  | zero =>
    refine ⟨⟨gen p ij, (Subgroup.closure _).le_topologicalClosure (Subgroup.subset_closure (Set.mem_range_self _))⟩,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨⟨i,j⟩,hij⟩ := ij
    have exists_k : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by decide
    obtain ⟨k,hik,hkj⟩ := exists_k i j
    obtain ⟨a,ha,ea⟩ := ih ⟨(i,k),hik⟩
    obtain ⟨b,hb,eb⟩ := ih ⟨(k,j),hkj⟩
    refine ⟨⁅a,b⁆,Subgroup.commutator_mem_commutator ha hb,?_⟩
    change ⁅a.val,b.val⁆ = _
    rw [ea,eb,steinberg hik hkj hij,← pow_add]; congr 2; omega

theorem nonsolvable : ¬ Group.IsSolvable (subgroup p) := by
  rintro ⟨d,hd⟩
  let ij : Pair := ⟨(0,1),by decide⟩
  obtain ⟨a,hm,ha⟩ := derived_trans p d ij
  rw [hd,Subgroup.mem_bot] at hm
  have eq : E ij (PowerSeries.X ^ (2^d) : R p) = 1 := by rw [← ha,hm]; rfl
  have coeff := congrArg (fun m : S p => m 0 1) eq
  simp [ij,E,SpecialLinearGroup.transvection_coe] at coeff

end TorsionAll

namespace TorsionAll
open Matrix Topology TorsionAllCongruence OMA.S_mo_443826
open scoped PowerSeries.WithPiTopology
variable (p : ℕ) [Fact p.Prime]

instance : CompactSpace (subgroup p) := isCompact_iff_compactSpace.mp (Subgroup.closure _).isClosed_topologicalClosure.isCompact
instance : TotallyDisconnectedSpace (subgroup p) := inferInstanceAs (TotallyDisconnectedSpace (Subtype _))

theorem principal : subgroup p ≤ (reduction p).ker := by
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le _).mpr
    rintro x ⟨a,rfl⟩
    change Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff (E a PowerSeries.X) = (1 : Matrix.SpecialLinearGroup (Fin 3) (F p))
    apply Subtype.ext
    change PowerSeries.constantCoeff.mapMatrix (1 + Matrix.single _ _ PowerSeries.X) = 1
    rw [map_add,map_one]; apply add_eq_left.mpr
    apply Matrix.ext; intro i j
    by_cases hi : a.1.1=i <;> by_cases hj : a.1.2=j <;> simp_all [RingHom.mapMatrix_apply]
  · exact isClosed_singleton.preimage (PowerSeries.WithPiTopology.continuous_constantCoeff (F p)).specialLinearGroup_map

theorem finite_quotients (N : OpenNormalSubgroup (subgroup p)) : IsPGroup p (subgroup p ⧸ N.toSubgroup) := by
  let : DiscreteTopology (subgroup p ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  exact quotients_pgroup p _ (principal p) _ (QuotientGroup.mk' _) continuous_quotient_mk' (QuotientGroup.mk'_surjective _)

theorem no_solvable_open (U : OpenSubgroup (subgroup p)) : ¬ Group.IsSolvable U := by
  intro sol
  obtain ⟨N,hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one U.isClopen U.one_mem
  have nsol : Group.IsSolvable N.toSubgroup := Group.isSolvable_of_isSolvable_injective
    (f:=Subgroup.inclusion (show N.toSubgroup ≤ U.toSubgroup from hN)) (Subgroup.inclusion_injective _)
  let : Finite (subgroup p ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let : Group.IsNilpotent (subgroup p ⧸ N.toSubgroup) := (finite_quotients p N).isNilpotent
  exact nonsolvable p ((Group.isSolvable_iff_subgroup_quotient _).mpr ⟨nsol,inferInstance⟩)

noncomputable def element (ij : Pair) : subgroup p :=
  ⟨gen p ij,(Subgroup.closure _).le_topologicalClosure (Subgroup.subset_closure (Set.mem_range_self ij))⟩

theorem gen_pow {A : Type*} [CommRing A] (ij : Pair) (a : A) (k : ℕ) : (E ij a)^k = E ij ((k:A)*a) := by
  induction k with
  | zero => simp [E]
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
    exact Subtype.ext (Matrix.transvection_mul_transvection_same _ _ ij.2 _ _)

theorem torsion (ij : Pair) : IsOfFinOrder (element p ij) := by
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨p,(Fact.out : p.Prime).pos,Subtype.ext ?_⟩
  change (E ij (PowerSeries.X : R p))^p=1
  rw [gen_pow,CharP.cast_eq_zero (R p) p,zero_mul]
  exact SpecialLinearGroup.transvection_coeff_zero ij.2

theorem generates : Generates (Set.range (element p)) := by
  intro H hc inclus
  let W := subgroup p
  let G := H.map W.subtype
  have closed : IsClosed (G : Set (S p)) :=
    (Subgroup.closure _).isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  have incl : W ≤ G := by
    apply Subgroup.topologicalClosure_minimal _ _ closed
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨ij,rfl⟩; exact ⟨element p ij,inclus (Set.mem_range_self _),rfl⟩
  apply top_unique; intro a _
  obtain ⟨b,hb,eq⟩ := incl a.property
  exact (Subtype.ext eq : b=a) ▸ hb

/-- In dimension three the positive-characteristic assertion fails at every prime. -/
theorem every_prime : ¬ RingClaim p (PowerSeries (ZMod p)) := by
  classical
  intro c
  let embed := Matrix.SpecialLinearGroup.toGL.comp (subgroup p).subtype
  have closed : IsClosedEmbedding embed :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.comp (Subgroup.closure _).isClosed_topologicalClosure.isClosedEmbedding_subtypeVal
  have fg : ∃ s : Finset (subgroup p), Generates (s : Set (subgroup p)) := by
    refine ⟨Finset.univ.image (element p),?_⟩; simpa using generates p
  have tg : Generates {a : subgroup p | IsOfFinOrder a} := by
    intro H hc inc; apply generates p H hc
    rintro x ⟨ij,rfl⟩; exact @inc (element p ij) (torsion p ij)
  exact c 3 (subgroup p) ⟨embed,closed⟩ (finite_quotients p) fg (no_solvable_open p) tg

end TorsionAll
