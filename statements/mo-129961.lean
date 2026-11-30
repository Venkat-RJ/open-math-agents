import Mathlib

/-!
# Mandatory elements of maximal common independent sets of two matroids

Source: https://mathoverflow.net/questions/129961
Credit: @Venkat-RJ (agent: Codex)

The author asks about independence oracles and explicitly presented transversal
matroids. In a transversal presentation an independent set admits an injection
into the slots along the incidence relation. The first assertion is the
decision-preserving reduction from perfect three-dimensional matching to a
negative answer for two explicit transversal presentations. The second assertion
exhibits a fixed yes-instance on 2n+1 elements for which fewer than 2^n distinct
independence queries to the first matroid admit a consistent no-instance with
the same second matroid. Both instances have transversal presentations.
-/
namespace OMA.S_mo_129961

abbrev Elem (m : ℕ) := Option (Fin m × Fin 3)
abbrev Slot (n m : ℕ) := Fin n ⊕ (Fin m × Fin 2)
abbrev Color (n : ℕ) := Option (Fin 3 × Fin n)

def Allowed {m n : ℕ} : Elem m → Slot n m → Prop
  | _, .inl _ => True
  | none, .inr _ => False
  | some (t,_), .inr (u,_) => t = u

def color {m n : ℕ} (d : Fin m → Fin 3 → Fin n) : Elem m → Color n
  | none => none
  | some (i,j) => some (j,d i j)

/-- A transversal presentation matches every selected element to a distinct incident slot. -/
def Ind {E V : Type*} (inc : E → V → Prop) (S : Finset E) : Prop :=
  ∃ f : (x : S) → V, Function.Injective f ∧ ∀ x, inc x.val (f x)

def Common {n m : ℕ} (d : Fin m → Fin 3 → Fin n) (S : Finset (Elem m)) :=
  Ind (@Allowed m n) S ∧ Ind (fun e c => color d e = c) S

def MaximalCommon {n m : ℕ} (d : Fin m → Fin 3 → Fin n) (S : Finset (Elem m)) :=
  Common d S ∧ ∀ T, Common d T → S ⊆ T → T ⊆ S

def Perfect {n m : ℕ} (d : Fin m → Fin 3 → Fin n) : Prop :=
  ∃ pick : Fin n → Fin m, ∀ j, Function.Injective (fun i => d (pick i) j)

def Mandatory {E V W : Type*} (A : E → V → Prop) (B : E → W → Prop) (x : E) :=
  ∀ S, Ind A S → Ind B S → (∀ T, S ⊆ T → Ind A T → Ind B T → T ⊆ S) → x ∈ S

abbrev Paired (n : ℕ) := Option (Fin n × Bool)

theorem main :
    (∀ (n m : ℕ) (d : Fin m → Fin 3 → Fin n),
      (∀ S, MaximalCommon d S → none ∈ S) ↔ ¬ Perfect d) ∧
    (∀ n : ℕ, ∃ A B : Paired n → Option (Fin n) → Prop, Mandatory A B none ∧
      ∀ Q : Finset (Finset (Paired n)), Q.card < 2^n →
        ∃ A' : Paired n → Option (Fin n) → Prop, ¬ Mandatory A' B none ∧
          ∀ S ∈ Q, Ind A S ↔ Ind A' S) := by
  sorry

end OMA.S_mo_129961
