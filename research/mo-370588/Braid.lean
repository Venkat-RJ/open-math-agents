import Mathlib

/-! Signed symmetrization for the A₂ problem of MathOverflow 370588.
Source: https://mathoverflow.net/questions/370588 -/

namespace MO370588

abbrev I := Fin 3
abbrev W := Equiv.Perm I
abbrev Triple := I × I × I
abbrev Term := ℤ × Triple

/-- Labels a,b,t correspond to the positive roots e₀-e₁,e₁-e₂,e₀-e₂. -/
def pair : I → I × I := ![(0,1),(1,2),(0,2)]
def vector (a k : I) : ℤ := (if k=(pair a).1 then 1 else 0) - (if k=(pair a).2 then 1 else 0)
def refl (a : I) : W := Equiv.swap (pair a).1 (pair a).2
def simple (a : I) : Prop := a=0 ∨ a=1
instance : DecidablePred simple := fun a => inferInstanceAs (Decidable (a=0 ∨ a=1))

def length (w : W) : ℕ := (Finset.univ.filter (fun p : I × I => p.1 < p.2 ∧ w p.2 < w p.1)).card

def target : W := Equiv.swap 0 2

/-- Each left multiplication is a reflection and increases Coxeter length by one. -/
def path (p : Triple) : Prop :=
  let x := refl p.2.2
  let y := refl p.2.1 * x
  let z := refl p.1 * y
  length x=1 ∧ length y=2 ∧ length z=3 ∧ z=target
instance (p : Triple) : Decidable (path p) := by unfold path; infer_instance

/-- Identify the positive representative and sign of sₐ(b). -/
def action (a b : I) : ℤ × I :=
  let x := refl a (pair b).1
  let y := refl a (pair b).2
  let t : I := if min x y=0 then (if max x y=1 then 0 else 2) else 1
  (if x<y then 1 else -1,t)

theorem actual_root_action : ∀ a b k : I, (action a b).1 * vector (action a b).2 k =
    vector b (refl a k) := by decide

def braid₁ (x : Term) : Term :=
  let r := action x.2.1 x.2.2.1
  (x.1*r.1,r.2,x.2.1,x.2.2.2)

def braid₂ (x : Term) : Term :=
  let r := action x.2.2.1 x.2.2.2
  (x.1*r.1,x.2.1,r.2,x.2.2.1)

def word (ws : List Bool) (p : Term) : Term :=
  ws.foldr (fun b v => if b then braid₂ v else braid₁ v) p

def lifts : List (List Bool) :=
  [[],[false],[true],[false,true],[true,false],[false,true,false]]

def perm (ws : List Bool) : W := (ws.map (fun b => if b then refl 1 else refl 0)).prod

/-- The six listed words give one reduced lift of each permutation of tensor factors. -/
theorem reduced_lifts : (lifts.map perm).Nodup ∧ (∀ w : W, w ∈ lifts.map perm) ∧
    (∀ v ∈ lifts, v.length=length (perm v)) := by decide

theorem braid_relation : ∀ p : Triple,
    word [false,true,false] (1,p) = word [true,false,true] (1,p) := by decide

/-- The coefficient on each positive-root basis tensor of the quantum symmetrizer. -/
def coefficient (p j : Triple) : ℤ :=
  ((lifts.map fun w =>
    let t := word w (1,p)
    if t.2 = j then t.1 else 0)).sum

def generating (p : Triple) : Prop :=
  path p ∧ ∀ j : Triple, coefficient p j = if path j then 1 else 0
instance (p : Triple) : Decidable (generating p) := by unfold generating; infer_instance

def witness : Triple := (0,2,1)
def chains : List Triple := [(0,2,1),(1,0,1),(1,2,0),(0,1,0)]

theorem precisely_four_chains : chains.Nodup ∧ ∀ p : Triple, path p ↔ p ∈ chains := by decide

theorem six_terms : (lifts.map (fun w => word w (1,witness))) =
    [(1,0,2,1),(1,1,0,1),(-1,0,0,2),(1,0,0,2),(1,1,2,0),(1,0,1,0)] := by decide

theorem all_four_generate : ∀ p : Triple, path p → generating p := by decide

theorem nonsimple_generator : ∃ p : Triple, generating p ∧ ¬ (simple p.1 ∧ simple p.2.1 ∧ simple p.2.2) := by
  exact ⟨witness,by decide,by decide⟩


open scoped TensorProduct

abbrev V := I → ℂ
abbrev T := V ⊗[ℂ] (V ⊗[ℂ] V)

noncomputable def rootBasis : Module.Basis I ℂ V := Pi.basisFun ℂ I
noncomputable def tensorBasis : Module.Basis Triple ℂ T :=
  rootBasis.tensorProduct (rootBasis.tensorProduct rootBasis)

noncomputable def value (t : Term) : T := (t.1 : ℂ) • tensorBasis t.2

noncomputable def braided (s : Bool) : T →ₗ[ℂ] T :=
  tensorBasis.constr ℂ (fun t => value (if s then braid₂ (1,t) else braid₁ (1,t)))

theorem braided_basis (s : Bool) (t : Triple) : braided s (tensorBasis t) =
    value (if s then braid₂ (1,t) else braid₁ (1,t)) :=
  Module.Basis.constr_basis .. 

theorem braided_value (s : Bool) (x : Term) :
    braided s (value x) = value (if s then braid₂ x else braid₁ x) := by
  rcases x with ⟨k,t⟩
  cases s <;> simp [value,braided_basis,braid₁,braid₂,mul_smul]

noncomputable def braidWord : List Bool → (T →ₗ[ℂ] T)
  | [] => LinearMap.id
  | s :: ss => (braided s).comp (braidWord ss)

theorem word_value (ws : List Bool) (x : Term) : braidWord ws (value x) = value (word ws x) := by
  induction ws with
  | nil => rfl
  | cons s ss ih => simp [braidWord,word] at ih ⊢; rw [ih,braided_value]

/-- Equality in the actual third tensor power over the complex numbers. -/
theorem tensor_identity :
    (lifts.map (fun w => braidWord w (tensorBasis witness))).sum =
    (chains.map (fun t => tensorBasis t)).sum := by
  have h1 : value (1,witness) = tensorBasis witness := by simp [value]
  simp only [←h1,word_value]
  have h := congrArg (fun xs : List Term => (xs.map value).sum) six_terms
  simp only [List.map_map] at h
  simp only [← Function.comp_def] at *
  rw [h]
  norm_num [value,chains]
  change (- (1 : ℂ)) • tensorBasis (0,0,2) + _ = _
  calc
    _ = -tensorBasis (0,0,2) + (tensorBasis (0,0,2) +
        (tensorBasis (1,2,0) + tensorBasis (0,1,0))) :=
      congrArg (· + _) (neg_one_smul ℂ (tensorBasis (0,0,2)))
    _ = _ := by abel

/-- A nonsimple generating path for the longest element in type A₂, with the
Woronowicz symmetrizer computed in the ordinary tensor power. -/
theorem answer :
    (∃ p : Triple, generating p ∧ ¬ (simple p.1 ∧ simple p.2.1 ∧ simple p.2.2)) ∧
    (lifts.map (fun w => braidWord w (tensorBasis witness))).sum =
      (chains.map (fun t => tensorBasis t)).sum ∧
    (∀ p : Triple, path p ↔ p ∈ chains) :=
  ⟨nonsimple_generator,tensor_identity,precisely_four_chains.2⟩

end MO370588
