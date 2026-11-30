import Mathlib

/-!
# Equal outside tensor factors in recoupling
Source: https://mathoverflow.net/questions/499881
-/

namespace MO499881

open scoped TensorProduct
section Outer
variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

abbrev LeftSpace (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :=
  (A ⊗[ℂ] B) ⊗[ℂ] A
abbrev RightSpace (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :=
  A ⊗[ℂ] (B ⊗[ℂ] A)

noncomputable def reassoc : LeftSpace A B ≃ₗ[ℂ] RightSpace A B := TensorProduct.assoc ℂ A B A

/-- The symmetry-compatible identification reverses both legs of a fusion tree. -/
noncomputable def mirror : LeftSpace A B ≃ₗ[ℂ] RightSpace A B :=
  (TensorProduct.comm ℂ (A ⊗[ℂ] B) A).trans
    (TensorProduct.congr (LinearEquiv.refl ℂ A) (TensorProduct.comm ℂ A B))

noncomputable def exchange : LeftSpace A B ≃ₗ[ℂ] LeftSpace A B := reassoc.trans mirror.symm

@[simp] theorem exchange_tmul (a c : A) (b : B) :
    exchange ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = (c ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] a := by
  simp [exchange,reassoc,mirror]

theorem exchange_involutive : Function.Involutive (exchange (A := A) (B := B)) := by
  have eq : exchange.toLinearMap.comp exchange.toLinearMap = LinearMap.id (R := ℂ) (M := LeftSpace A B) := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp
  intro x
  exact LinearMap.congr_fun eq x

noncomputable def action (f : A →ₗ[ℂ] A) (g : B →ₗ[ℂ] B) : LeftSpace A B →ₗ[ℂ] LeftSpace A B :=
  TensorProduct.map (TensorProduct.map f g) f

/-- The outside exchange commutes with the diagonal representation. -/
theorem exchange_action (f : A →ₗ[ℂ] A) (g : B →ₗ[ℂ] B) (x : LeftSpace A B) :
    exchange (action f g x) = action f g (exchange x) := by
  have eq : exchange.toLinearMap.comp (action f g) = (action f g).comp exchange.toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp [action]
  exact LinearMap.congr_fun eq x

/-- Postcomposing an intertwiner with the exchange preserves equivariance. -/
theorem exchange_intertwiner {Γ M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Γ → A →ₗ[ℂ] A) (τ : Γ → B →ₗ[ℂ] B) (σ : Γ → M →ₗ[ℂ] M)
    (h : M →ₗ[ℂ] LeftSpace A B)
    (intertwines : ∀ g m, h (σ g m) = action (ρ g) (τ g) (h m)) :
    ∀ g m, (exchange.toLinearMap.comp h) (σ g m) =
      action (ρ g) (τ g) ((exchange.toLinearMap.comp h) m) := by
  intro g m
  simpa [intertwines] using exchange_action (ρ g) (τ g) (h m)

/-- In common left-channel coordinates the identified recoupling still squares to one. -/
theorem channel_involution {L R : Type*} [AddCommGroup L] [Module ℂ L]
    [AddCommGroup R] [Module ℂ R] (l : L ≃ₗ[ℂ] LeftSpace A B) (r : R ≃ₗ[ℂ] RightSpace A B) :
    let Φ := (l.trans reassoc).trans r.symm
    let J := (l.trans mirror).trans r.symm
    Function.Involutive (Φ.trans J.symm) := by
  intro Φ J x
  change l.symm (mirror.symm (r (r.symm (reassoc (l
    (l.symm (mirror.symm (r (r.symm (reassoc (l x))))))))))) = x
  simp only [LinearEquiv.apply_symm_apply]
  exact (congrArg l.symm (exchange_involutive (l x))).trans (l.symm_apply_apply x)

/-- The ordinary left multiplicity space of the indicated group representation. -/
abbrev Multiplicity {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M) :=
  σ.IntertwiningMap ((ρ.tprod τ).tprod ρ)

/-- Outer-factor exchange restricted to the actual space of group intertwiners. -/
noncomputable def onMultiplicity {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M)
    (h : Multiplicity ρ τ σ) : Multiplicity ρ τ σ where
  toLinearMap := exchange.toLinearMap.comp h.toLinearMap
  isIntertwining' g := by
    ext m
    have hh := LinearMap.congr_fun (h.isIntertwining' g) m
    change h (σ g m) = action (ρ g) (τ g) (h m) at hh
    change exchange (h (σ g m)) = action (ρ g) (τ g) (exchange (h m))
    rw [hh,exchange_action]

theorem multiplicity_involution {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M) :
    Function.Involutive (onMultiplicity ρ τ σ) := by
  intro h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro m
  exact exchange_involutive (h m)

end Outer

noncomputable def phase (a b : ℕ) : ℂ := if (a,b) = (1,2) then Complex.I else 1

/-- A fusion from characters a and b to character a+b on the unit circle. -/
noncomputable def fusion (a b : ℕ) : (ℂ ⊗[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  phase a b • (TensorProduct.lid ℂ ℂ).toLinearMap

@[simp] theorem fusion_tmul (a b : ℕ) (x y : ℂ) :
    fusion a b (x ⊗ₜ[ℂ] y) = phase a b * (x*y) := by simp [fusion]

theorem unitary_phase (a b : ℕ) : ‖phase a b‖ = 1 := by
  unfold phase
  split <;> simp

/-- The chosen fusion map intertwines the actual circle characters. -/
theorem fusion_equivariant (a b : ℕ) (z : Circle) (x y : ℂ) :
    fusion a b (((z : ℂ)^a*x) ⊗ₜ[ℂ] ((z : ℂ)^b*y)) =
      (z : ℂ)^(a+b) * fusion a b (x ⊗ₜ[ℂ] y) := by
  simp [pow_add]
  ring

theorem fusion_normalized (a b : ℕ) :
    ‖fusion a b ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))‖ = 1 := by simp [unitary_phase]

/-- Left and right compositions in the channels 1,2,1→4 differ by i, even on all vectors. -/
theorem phased_channels (x y z : ℂ) :
    fusion 3 1 ((fusion 1 2 (x ⊗ₜ[ℂ] y)) ⊗ₜ[ℂ] z) =
    Complex.I * fusion 1 3 (x ⊗ₜ[ℂ] (fusion 2 1 (y ⊗ₜ[ℂ] z))) := by
  norm_num [phase]
  ring

theorem phased_not_involutive : ¬ Function.Involutive (fun x : ℂ => Complex.I*x) := by
  intro h
  have h1 := h 1
  norm_num [Complex.I_mul_I] at h1

/-- Circle characters in the native representation structure. -/
noncomputable def character (a : ℕ) : Representation ℂ Circle ℂ where
  toFun z := (z : ℂ)^a • LinearMap.id
  map_one' := by ext; simp
  map_mul' z w := by ext; simp [mul_pow,smul_smul,mul_comm]

theorem character_unitary (a : ℕ) (z : Circle) (x : ℂ) : ‖character a z x‖ = ‖x‖ := by
  simp [character, Circle.norm_coe]

theorem character_continuous (a : ℕ) (x : ℂ) : Continuous (fun z : Circle => character a z x) := by
  change Continuous (fun z : Submonoid.unitSphere ℂ => z.val^a*x)
  exact (continuous_subtype_val.pow a).mul continuous_const

theorem character_irreducible (a : ℕ) : (character a).IsIrreducible := by
  change IsSimpleOrder (Subrepresentation (character a))
  let : Nontrivial (Subrepresentation (character a)) :=
    ⟨⟨⊥,⊤, fun eq => bot_ne_top (congrArg Subrepresentation.toSubmodule eq : (⊥ : Submodule ℂ ℂ) = ⊤)⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hn
  rcases eq_bot_or_eq_top W.toSubmodule with h | h
  · exact (hn (Subrepresentation.toSubmodule_injective h)).elim
  · exact Subrepresentation.toSubmodule_injective h

/-- The change-of-coordinates scalar in multiplicity-one channels with equal outer labels. -/
noncomputable def coefficient (γ : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  (γ i j * γ (i+j) i) / (γ j i * γ i (j+i))

theorem unitary_gauge_counterexample : ∃ γ : ℕ → ℕ → ℂ,
    (∀ a b, ‖γ a b‖ = 1) ∧ (∀ a, γ 0 a = 1 ∧ γ a 0 = 1) ∧
    (coefficient γ 1 2)^2 ≠ 1 := by
  refine ⟨phase,unitary_phase,fun a => ?_,?_⟩
  · simp [phase]
  · norm_num [coefficient,phase,Complex.I_sq]

/-- Each phased fusion intertwines the bundled tensor-product circle representation. -/
theorem fusion_is_intertwiner (a b : ℕ) (z : Circle) :
    (fusion a b).comp ((character a).tprod (character b) z) =
    (character (a+b) z).comp (fusion a b) := by
  apply TensorProduct.ext'
  intro x y
  simpa [character] using fusion_equivariant a b z x y


/-- Mirror-compatible recoupling on multiplicity spaces is involutive. Independently
normalized unitary fusion coordinates can instead give a scalar with square different from one. -/
theorem answer :
    (∀ (Γ A B M : Type*) [Group Γ] [AddCommGroup A] [Module ℂ A]
      [AddCommGroup B] [Module ℂ B] [AddCommGroup M] [Module ℂ M]
      (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M)
      (h : Multiplicity ρ τ σ), ∃ t : Multiplicity ρ τ σ,
        (∀ m, t m = exchange (h m)) ∧ (∀ m, exchange (t m) = h m)) ∧
    (∃ F : ℕ → ℕ → ((ℂ ⊗[ℂ] ℂ) →ₗ[ℂ] ℂ),
      (∀ a b, ‖F a b ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))‖ = 1) ∧
      (∀ a b (z : Circle) (x y : ℂ),
        F a b (((z : ℂ)^a*x) ⊗ₜ[ℂ] ((z : ℂ)^b*y)) =
          (z : ℂ)^(a+b) * F a b (x ⊗ₜ[ℂ] y)) ∧
      (∃ i j : ℕ,
        let one := (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
        let l := F (i+j) i (F i j one ⊗ₜ[ℂ] 1)
        let r := F i (j+i) (1 ⊗ₜ[ℂ] F j i one)
        (l/r)^2 ≠ 1)) := by
  constructor
  · intro Γ A B M _ _ _ _ _ _ _ ρ τ σ h
    exact ⟨onMultiplicity ρ τ σ h, fun _ => rfl, fun m => exchange_involutive (h m)⟩
  · refine ⟨fusion, fusion_normalized, fusion_equivariant, 1, 2, ?_⟩
    norm_num [phase, Complex.I_sq]

end MO499881
