import Witness

namespace PartialActionExtension

abbrev Table (r n : ℕ) := List (Fin r × Fin n × Fin n)

def arrows (r n : ℕ) : Table r n := (List.finRange r).flatMap fun i =>
  (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (i,a,b)

@[simp] theorem mem_arrows {r n} (t : Fin r × Fin n × Fin n) : t ∈ arrows r n := by
  rcases t with ⟨i,a,b⟩
  simp [arrows,List.mem_flatMap,List.mem_map]

def tableRel {r n : ℕ} (T : Table r n) (i : Fin r) (a b : Fin n) : Prop :=
  (i,a,b) ∈ T

instance {r n} (T : Table r n) (i a b) : Decidable (tableRel T i a b) :=
  inferInstanceAs (Decidable (_ ∈ T))

/-- Only inputs that describe partial bijections are sent to the oracle. -/
def valid {r n : ℕ} (T : Table r n) : Prop :=
  ∀ i a b c, (tableRel T i a b → tableRel T i a c → b = c) ∧
    (tableRel T i b a → tableRel T i c a → b = c)

instance {r n : ℕ} (T : Table r n) : Decidable (valid T) := by unfold valid; infer_instance

instance {r n} (T : Table r n) (l : Fin r × Bool) (a b) :
    Decidable (signed (tableRel T) l a b) := by unfold signed; split <;> infer_instance

instance travelDec {r n} (T : Table r n) (w : Word (Fin r)) (a b : Fin n) :
    Decidable (Travel (tableRel T) w a b) := by
  induction w generalizing a b with
  | nil => exact inferInstanceAs (Decidable (a=b))
  | cons l w ih =>
    change Decidable (∃ z : Fin n, signed (tableRel T) l a z ∧ Travel (tableRel T) w z b)
    letI (z : Fin n) : Decidable (Travel (tableRel T) w z b) := ih z b
    infer_instance

def marked {r n} (T : Table r n) (W : List (Word (Fin r))) (v : Word (Fin r)) : Bool :=
  (List.finRange n).any fun o => (List.finRange n).any fun q =>
    decide (o ≠ q) && W.all (fun w => decide (Travel (tableRel T) w o o)) &&
      decide (Travel (tableRel T) v o q)

theorem marked_iff {r n} (T : Table r n) (W : List (Word (Fin r))) (v : Word (Fin r)) :
    marked T W v = true ↔
    ∃ o q, o ≠ q ∧ (∀ w ∈ W, Travel (tableRel T) w o o) ∧ Travel (tableRel T) v o q := by
  simp [marked, List.any_eq_true, List.all_eq_true, and_assoc]

abbrev Oracle (r : ℕ) := (n : ℕ) → Table r n → Bool

/-- Executable finite search using the supplied decision oracle for extension. -/
def search {r} (answer : Oracle r) (W : List (Word (Fin r))) (v : Word (Fin r)) : Bool :=
  (List.range (diagramBound W v + 1)).any fun n => (arrows r n).sublists.any fun T =>
    decide (valid T) && marked T W v && answer n T

variable {G : Type*} [Group G]

def CorrectOracle {r} (s : Fin r → G) (answer : Oracle r) : Prop :=
  ∀ n T, valid T → (answer n T = true ↔ ∃ A : Action G (Fin n), Extends A s (tableRel T))

theorem valid_of_extends {r n} {T : Table r n} {A : Action G (Fin n)} {s : Fin r → G}
    (h : Extends A s (tableRel T)) : valid T := by
  intro i a b c
  exact ⟨fun x y => A.functional ((h i a b).mpr x) ((h i a c).mpr y),
    fun x y => A.functional (A.inverse.mp ((h i b a).mpr x)) (A.inverse.mp ((h i c a).mpr y))⟩

theorem oracle_search_correct {r} (s : Fin r → G) (answer : Oracle r)
    (correct : CorrectOracle s answer) (W : List (Word (Fin r))) (v : Word (Fin r)) :
    search answer W v = true ↔ wordValue s v ∉ wordSubgroup s W := by
  rw [subgroup_nonmembership_iff_finite_diagram]
  simp only [search,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,List.mem_sublists,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨n,hn,T,_,⟨good,test⟩,ha⟩
    obtain ⟨o,q,diff,loops,walk⟩ := (marked_iff T W v).mp test
    exact ⟨n,hn,tableRel T,o,q,diff,loops,walk,
      extension_iff_generated.mp ((correct n T good).mp ha)⟩
  · classical
    rintro ⟨n,hn,D,o,q,diff,loops,walk,A,ext,_⟩
    let T : Table r n := (arrows r n).filter fun t => D t.1 t.2.1 t.2.2
    have same : tableRel T = D := by
      funext i a b
      exact propext (by simp [tableRel,T])
    have ext' : Extends A s (tableRel T) := by rwa [same]
    have good := valid_of_extends ext'
    refine ⟨n,hn,T,List.filter_sublist,⟨good,(marked_iff T W v).mpr ?_⟩,
      (correct n T good).mpr ⟨A,ext'⟩⟩
    simpa [same] using (show ∃ u z, u ≠ z ∧ (∀ w ∈ W, Travel D w u u) ∧ Travel D v u z
      from ⟨o,q,diff,loops,walk⟩)

end PartialActionExtension
#print axioms PartialActionExtension.oracle_search_correct
