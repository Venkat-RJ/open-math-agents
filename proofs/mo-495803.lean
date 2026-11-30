import OMAStatements.S_mo_495803
import Mathlib

/-!
# An irreducible complex representation detecting a cyclic subgroup

Source: https://mathoverflow.net/questions/495803
Credit: @Venkat-RJ
The statement translated by @Aryan-Poonacha asks for a central kernel intersection
for a nonnormal cyclic subgroup. This proof obtains a trivial intersection for every
cyclic subgroup of every finite nonabelian group.
It uses a faithful character on the cyclic subgroup and Maschke's theorem on the
complex group algebra. See the accompanying argument for the induced representation
interpretation of the argument.
-/

namespace CyclicDetection

open scoped MonoidAlgebra
open MonoidAlgebra

noncomputable def faithfulCharacter (H : Type*) [Group H] [Finite H] [IsCyclic H] : H →* ℂˣ :=
  (rootsOfUnity (Nat.card H) ℂ).subtype.comp
    (mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card H)).symm).toMonoidHom

theorem faithfulCharacter_injective (H : Type*) [Group H] [Finite H] [IsCyclic H] :
    Function.Injective (faithfulCharacter H) := by
  exact Subtype.val_injective.comp (MulEquiv.injective _)

variable {G : Type*} [Group G] [Finite G]

noncomputable def weight (H : Subgroup G) (χ : H →* ℂˣ) (x : G) : ℂ := by
  classical
  exact if hx : x ∈ H then ((χ (⟨x,hx⟩ : H))⁻¹ : ℂˣ) else 0

noncomputable def vector (H : Subgroup G) (χ : H →* ℂˣ) : ℂ[G] := by
  classical
  letI := Fintype.ofFinite G
  exact .ofCoeff (Finsupp.equivFunOnFinite.symm (weight H χ))

@[simp] theorem coeff_vector (H : Subgroup G) (χ : H →* ℂˣ) (x : G) :
    (vector H χ).coeff x = weight H χ x := by classical simp [vector]

omit [Finite G] in
theorem weight_one (H : Subgroup G) (χ : H →* ℂˣ) : weight H χ 1 = 1 := by
  classical
  simp only [weight,dif_pos H.one_mem]
  change (((χ 1)⁻¹ : ℂˣ) : ℂ) = 1
  simp

theorem translate (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    of ℂ G (h : G) * vector H χ = (χ h : ℂ) • vector H χ := by
  classical
  ext x
  simp only [of_apply,coeff_single_mul_apply,one_mul,coeff_vector,coeff_smul,Finsupp.smul_apply,
    smul_eq_mul]
  by_cases hx : x ∈ H
  · have hmem := H.mul_mem (H.inv_mem h.property) hx
    simp only [weight,dif_pos hmem,dif_pos hx]
    change (((χ (h⁻¹ * (⟨x,hx⟩ : H)))⁻¹ : ℂˣ) : ℂ) = _
    simp [mul_comm]
  · have hnot : (h:G)⁻¹ * x ∉ H := by
      intro hm
      have := H.mul_mem h.property hm
      exact hx (by simpa using this)
    simp [weight,hx,hnot]

theorem outside_moves_vector (H : Subgroup G) (χ : H →* ℂˣ) {c : G} (hc : c ∉ H) :
    of ℂ G c * vector H χ ≠ vector H χ := by
  intro he
  have h := congrArg (fun v : ℂ[G] => v.coeff c) he
  simp [of_apply,weight,hc] at h

theorem nonidentity_moves_vector (H : Subgroup G) (χ : H →* ℂˣ)
    (hχ : Function.Injective χ) {c : G} (hc : c ≠ 1) :
    of ℂ G c * vector H χ ≠ vector H χ := by
  by_cases hm : c ∈ H
  · intro he
    let h : H := ⟨c,hm⟩
    have hs : (χ h : ℂ) • vector H χ = vector H χ := (translate H χ h).symm.trans he
    have val := congrArg (fun v : ℂ[G] => v.coeff 1) hs
    have one : (χ h : ℂ) = 1 := by
      simpa only [coeff_smul,Finsupp.smul_apply,coeff_vector,weight_one,smul_eq_mul,mul_one] using val
    exact hc (congrArg Subtype.val (hχ (show χ h = χ 1 by apply Units.ext; simpa using one)))
  · exact outside_moves_vector H χ hm

omit [Finite G] in
theorem nonidentity_commutator (hn : ¬ ∀ a b : G, a*b = b*a) :
    ∃ a b : G, a*b*a⁻¹*b⁻¹ ≠ 1 := by
  by_contra! h
  apply hn
  intro a b
  calc
    a*b = (a*b*a⁻¹*b⁻¹)*(b*a) := by group
    _ = b*a := by rw [h a b,one_mul]

end CyclicDetection


open scoped MonoidAlgebra

namespace CyclicDetection

universe u
variable {G : Type u} [Group G] [Finite G]

theorem faithful_constituent (g : G) (hn : ¬ ∀ a b : G, a*b = b*a) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), 2 ≤ Module.finrank ℂ V ∧ ρ.IsIrreducible ∧
        ∀ x ∈ Subgroup.zpowers g, ρ x = 1 → x = 1 := by
  classical
  let _ := Fintype.ofFinite G
  let R := MonoidAlgebra ℂ G
  let H := Subgroup.zpowers g
  let χ := faithfulCharacter H
  let v := vector H χ
  obtain ⟨a,b,hc⟩ := nonidentity_commutator hn
  let c := a*b*a⁻¹*b⁻¹
  let δ := MonoidAlgebra.of ℂ G
  have hd : δ c * v ≠ v := nonidentity_moves_vector H χ (faithfulCharacter_injective H) hc
  obtain ⟨s,e,_,hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R R
  have diff : ∃ j : s, e (δ c * v) j ≠ e v j := by
    by_contra! h
    exact hd (e.injective (DFinsupp.ext h))
  obtain ⟨j,hj⟩ := diff
  let P := j.1
  let q : R →ₗ[R] P := (DFinsupp.lapply j).comp e.toLinearMap
  let V := RestrictScalars ℂ R P
  let A : AddCommGroup V := inferInstanceAs (AddCommGroup (RestrictScalars ℂ ℂ[G] j.1))
  let M : @Module ℂ V _ A.toAddCommMonoid := inferInstanceAs (Module ℂ (RestrictScalars ℂ ℂ[G] j.1))
  let _ : AddCommMonoid V := A.toAddCommMonoid
  let ρ : Representation ℂ G V := Representation.ofModule (k := ℂ) (G := G) P
  let qv (w : R) : V := (RestrictScalars.addEquiv ℂ R P).symm (q w)
  let emb : V →ₗ[ℂ] R :=
    { toFun := fun w => (w : P).1
      map_add' := fun _ _ => rfl
      map_smul' := fun t w => by
        change (algebraMap ℂ R t) * (w : P).1 = t • (w : P).1
        exact (Algebra.smul_def t _).symm }
  have fd : @FiniteDimensional ℂ V _ A M :=
    Module.Finite.of_injective emb (fun _ _ h => Subtype.ext h)
  have equivariant (t : G) (w : R) : ρ t (qv w) = qv (δ t * w) := by
    change δ t • q w = q (δ t • w)
    exact (q.map_smul (δ t) w).symm
  have scalar (t : ℂ) (w : R) : qv (t • w) = t • qv w := by
    change q (t • w) = algebraMap ℂ R t • q w
    rw [← q.map_smul,Algebra.smul_def]
    rfl
  change qv (δ c * v) ≠ qv v at hj
  have moves : ρ c (qv v) ≠ qv v := equivariant c v ▸ hj
  have nonzero : qv v ≠ 0 := fun hv => moves (by simp [hv])
  have : Nontrivial V := ⟨⟨qv v,0,nonzero⟩⟩
  have deg : 2 ≤ Module.finrank ℂ V := by
    by_contra! small
    have dp := Module.finrank_pos (R := ℂ) (M := V)
    have one : Module.finrank ℂ V = 1 := by omega
    obtain ⟨x,hx,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (ρ a)
    obtain ⟨y,hy,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (ρ b)
    have ab : ρ (a*b) = ρ (b*a) := by
      rw [map_mul,map_mul,hx,hy]
      ext w
      simp [mul_comm,smul_smul]
    have triv : ρ c = 1 := calc
      ρ c = ρ (a*b) * ρ (a⁻¹*b⁻¹) := by rw [← map_mul]; simp [c,mul_assoc]
      _ = ρ (b*a) * ρ (a⁻¹*b⁻¹) := by rw [ab]
      _ = 1 := by rw [← map_mul]; simp [mul_assoc]
    exact moves (by rw [triv]; rfl)
  refine ⟨V,A,M,fd,ρ,deg,
    (Representation.isSimpleModule_iff_irreducible_ofModule P).mp (hs j),?_⟩
  intro x hx trivial
  let h : H := ⟨x,hx⟩
  have ev : ρ x (qv v) = (χ h : ℂ) • qv v := by
    rw [equivariant, show δ x * v = (χ h : ℂ) • v from translate H χ h,scalar]
  rw [trivial] at ev
  have sch : (χ h : ℂ) = 1 := by
    apply (smul_left_injective ℂ nonzero)
    simpa using ev.symm
  have he : h = 1 := faithfulCharacter_injective H (by apply Units.ext; simpa using sch)
  exact congrArg Subtype.val he

end CyclicDetection

theorem OMA.solution : type_of% @OMA.S_mo_495803.main := by
  intro G _ _ nonabelian g _
  obtain ⟨V,A,M,F,ρ,degree,irreducible,faithful⟩ :=
    CyclicDetection.faithful_constituent g nonabelian
  refine ⟨V,A,M,F,ρ,degree,irreducible,?_⟩
  intro x hx hρ
  rw [faithful x hx hρ]
  exact (Subgroup.center G).one_mem
