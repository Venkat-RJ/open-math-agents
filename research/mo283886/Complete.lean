import Mathlib

/-!
# Minimum edge colors with bounded local palettes

Source: https://mathoverflow.net/questions/283886
Credit: @Venkat-RJ

The source leaves open whether a triangle is a sequence of three edges.
The flag allows both conventions, in each case using three distinct edges.
A local bound of s means that at most s different colors occur at any vertex.
The result asks for an executable minimum, including the possibility that
no coloring satisfies the conditions.
-/

namespace OMA.S_mo_283886

abbrev Edge (n : ℕ) := Sym2 (Fin n)

/-- Store the finite simple graph by its set of unordered, nondiagonal edges. -/
def Simple {n : ℕ} (G : Finset (Edge n)) : Prop := ∀ e ∈ G, ¬ e.IsDiag

def degree {n : ℕ} (G : Finset (Edge n)) (v : Fin n) : ℕ :=
  (G.filter (fun e => v ∈ e)).card

def IsSequence {n : ℕ} (closed : Bool) (a b c d : Fin n) : Prop :=
  a ≠ c ∧ b ≠ d ∧ (closed = true ∨ a ≠ d)

/-- An edge coloring with k available colors, under the two conditions in the question. -/
def Admissible {n : ℕ} (G : Finset (Edge n)) (closed : Bool) (s k : ℕ)
    (f : Edge n → ℕ) : Prop :=
  (∀ e ∈ G, f e < k) ∧
  (∀ v : Fin n, ((G.filter (fun e => v ∈ e)).image f).card ≤ s) ∧
  (∀ a b c d : Fin n, IsSequence closed a b c d →
    s(a,b) ∈ G → s(b,c) ∈ G → s(c,d) ∈ G →
    ¬ (f s(a,b) = f s(b,c) ∧ f s(b,c) = f s(c,d)))

variable {n : ℕ}

def touch (C : Finset (Edge n)) (v : Fin n) : ℕ :=
  if ∃ e ∈ C, v ∈ e then 1 else 0

def good (closed : Bool) (C : Finset (Edge n)) : Prop :=
  ∀ a b c d : Fin n, IsSequence closed a b c d →
    s(a,b) ∈ C → s(b,c) ∈ C → s(c,d) ∉ C

instance decidableSequence (closed : Bool) (a b c d : Fin n) :
    Decidable (IsSequence closed a b c d) := by unfold IsSequence; infer_instance

instance decidableGood (closed : Bool) (C : Finset (Edge n)) :
    Decidable (good closed C) := by
  unfold good
  repeat' refine @Fintype.decidableForallFintype _ _ (fun _ => ?_) _
  infer_instance


/-- Remove an entire color class. Every vertex it touches spends one local color. -/
def search (closed : Bool) : ℕ → Finset (Edge n) → (Fin n → ℕ) → Bool
  | 0, S, _ => decide (S = ∅)
  | k+1, S, b => decide (∃ C ∈ S.powerset, good closed C ∧
      (∀ v, touch C v ≤ b v) ∧ search closed k (S \ C) (fun v => b v - touch C v) = true)

def candidates (n : ℕ) (G : Finset (Edge n)) (closed : Bool) (s : ℕ) : Finset ℕ :=
  (Finset.range (G.card + 1)).filter (fun k => search closed k G (fun _ => s))

def solve (n : ℕ) (G : Finset (Edge n)) (closed : Bool) (s : ℕ) : Option ℕ :=
  let T := candidates n G closed s
  if h : T.Nonempty then some (T.min' h) else none


/-- The explicit color-class recurrence returns the exact minimum for the given graph. -/
def ExactMinimum : Prop :=
    ∀ n G closed s, Simple G → (∃ v, s < degree G v) →
      ((solve n G closed s = none ↔ ∀ k, ¬ ∃ f, Admissible G closed s k f) ∧
       (∀ k, solve n G closed s = some k ↔
         (∃ f, Admissible G closed s k f) ∧
           ∀ j < k, ¬ ∃ f, Admissible G closed s j f))

end OMA.S_mo_283886

namespace LocalPalette
open OMA.S_mo_283886


variable {n : ℕ}
abbrev E := Edge n

def palette (S : Finset (E (n := n))) (v : Fin n) (f : E → ℕ) :=
  (S.filter (fun e => v ∈ e)).image f

def Valid (S : Finset (E (n := n))) (closed : Bool) (b : Fin n → ℕ)
    (k : ℕ) (f : Edge n → ℕ) : Prop :=
  (∀ e ∈ S, f e < k) ∧ (∀ v, (palette S v f).card ≤ b v) ∧
    (∀ a b' c d : Fin n, IsSequence closed a b' c d →
      s(a,b') ∈ S → s(b',c) ∈ S → s(c,d) ∈ S →
      ¬ (f s(a,b') = f s(b',c) ∧ f s(b',c) = f s(c,d)))

private theorem class_split (S C : Finset (E (n := n))) (v : Fin n) (k : ℕ)
    (f g : E → ℕ) (hC : C ⊆ S) (hin : ∀ e ∈ C, g e = k)
    (hout : ∀ e ∈ S \ C, g e = f e) (hlow : ∀ e ∈ S \ C, f e < k) :
    (palette S v g).card = (palette (S \ C) v f).card + touch C v := by
  have uneq : k ∉ palette (S \ C) v f := by
    intro h
    obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
    exact (hlow e (Finset.mem_filter.mp he).1).ne eq
  by_cases h : ∃ e ∈ C, v ∈ e
  · have heq : palette S v g = insert k (palette (S \ C) v f) := by
      ext x
      constructor
      · rintro hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hs, hv⟩ := Finset.mem_filter.mp he
        by_cases hc : e ∈ C
        · exact Finset.mem_insert.mpr (Or.inl (hin e hc))
        · have hm := Finset.mem_sdiff.mpr ⟨hs,hc⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨e,Finset.mem_filter.mpr ⟨hm,hv⟩,(hout e hm).symm⟩)
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hh
        · obtain ⟨e,he,hv⟩ := h
          exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨hC he,hv⟩,hin e he⟩
        · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hh
          obtain ⟨hs,hv⟩ := Finset.mem_filter.mp he
          exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hs).1,hv⟩,hout e hs⟩
    rw [heq,Finset.card_insert_of_notMem uneq]
    simp [touch,h]
  · have heq : palette S v g = palette (S \ C) v f := by
      ext x
      constructor
      · rintro hx
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hs,hv⟩ := Finset.mem_filter.mp he
        have hm := Finset.mem_sdiff.mpr ⟨hs,fun hc => h ⟨e,hc,hv⟩⟩
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨hm,hv⟩,(hout e hm).symm⟩
      · intro hx
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hs,hv⟩ := Finset.mem_filter.mp he
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hs).1,hv⟩,hout e hs⟩
    simp [heq,touch,h]

private theorem memSearch (closed : Bool) (k : ℕ) (S : Finset (E (n := n))) (b : Fin n → ℕ) :
    search closed (k+1) S b = true ↔ ∃ C ⊆ S, good closed C ∧
      (∀ v, touch C v ≤ b v) ∧
      search closed k (S \ C) (fun v => b v - touch C v) = true := by
  simp only [search,decide_eq_true_eq,Finset.mem_powerset]

theorem search_correct (closed : Bool) (k : ℕ) (S : Finset (E (n := n))) (b : Fin n → ℕ) :
    search closed k S b = true ↔ ∃ f, Valid S closed b k f := by
  induction k generalizing S b with
  | zero =>
    simp only [search,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp [Valid,palette]⟩
    · rintro ⟨f,hf,-⟩
      exact Finset.eq_empty_iff_forall_notMem.mpr fun e he => Nat.not_lt_zero _ (hf e he)
  | succ k ih =>
    rw [memSearch]
    constructor
    · rintro ⟨C,hC,hgood,hb,hs⟩
      obtain ⟨f,hf,hpal,hseq⟩ := (ih _ _).mp hs
      let g : E → ℕ := fun e => if e ∈ C then k else f e
      have gin : ∀ e ∈ C, g e = k := fun e he => by simp [g,he]
      have gout : ∀ e ∈ S \ C, g e = f e := fun e he => by
        simp [g,(Finset.mem_sdiff.mp he).2]
      refine ⟨g,?_,?_,?_⟩
      · intro e he
        by_cases hc : e ∈ C
        · simp [g,hc]
        · have hm := Finset.mem_sdiff.mpr ⟨he,hc⟩
          rw [gout e hm]; exact Nat.lt_succ_of_lt (hf e hm)
      · intro v
        rw [class_split S C v k f g hC gin gout hf]
        have h1 := hpal v
        dsimp at h1
        have h2 := hb v
        omega
      · intro a v c d seq ha hv hd hcolors
        have pos {e : E} (he : e ∈ S) : g e = k ↔ e ∈ C := by
          constructor
          · intro h
            by_contra hc
            have hm := Finset.mem_sdiff.mpr ⟨he,hc⟩
            exact (hf e hm).ne ((gout e hm).symm.trans h)
          · exact gin e
        by_cases hæ : g s(a,v) = k
        · exact hgood a v c d seq ((pos ha).mp hæ)
            ((pos hv).mp (hcolors.1.symm.trans hæ))
            ((pos hd).mp (hcolors.2.symm.trans (hcolors.1.symm.trans hæ)))
        · have x := Finset.mem_sdiff.mpr ⟨ha,fun h => hæ ((pos ha).mpr h)⟩
          have y := Finset.mem_sdiff.mpr ⟨hv,fun h => hæ (hcolors.1.trans ((pos hv).mpr h))⟩
          have z := Finset.mem_sdiff.mpr ⟨hd,fun h =>
            hæ (hcolors.1.trans (hcolors.2.trans ((pos hd).mpr h)))⟩
          exact hseq a v c d seq x y z ⟨(gout _ x).symm.trans
            (hcolors.1.trans (gout _ y)),(gout _ y).symm.trans (hcolors.2.trans (gout _ z))⟩
    · rintro ⟨f,hf,hpal,hseq⟩
      let C := S.filter (fun e => f e = k)
      have hsub : C ⊆ S := Finset.filter_subset _ _
      have eqk : ∀ e ∈ C, f e = k := fun _ he => (Finset.mem_filter.mp he).2
      have hlow : ∀ e ∈ S \ C, f e < k := by
        intro e he
        obtain ⟨hs,hc⟩ := Finset.mem_sdiff.mp he
        have h1 := hf e hs
        have h2 : f e ≠ k := fun hh => hc (Finset.mem_filter.mpr ⟨hs,hh⟩)
        omega
      have split (v : Fin n) := class_split S C v k f f hsub eqk (fun _ _ => rfl) hlow
      refine ⟨C,hsub,?_,?_,(ih _ _).mpr ⟨f,hlow,?_,?_⟩⟩
      · intro a v c d seq ha hv hd
        exact hseq a v c d seq (hsub ha) (hsub hv) (hsub hd)
          ⟨(eqk _ ha).trans (eqk _ hv).symm,(eqk _ hv).trans (eqk _ hd).symm⟩
      · intro v; have := hpal v; have := split v; omega
      · intro v; dsimp; have := hpal v; have := split v; omega
      · intro a v c d seq ha hv hd
        exact hseq a v c d seq (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hv).1
          (Finset.mem_sdiff.mp hd).1

private theorem compress {G : Finset (Edge n)} {closed : Bool} {s k : ℕ}
    {f : Edge n → ℕ} (hf : Admissible G closed s k f) :
    ∃ g, Admissible G closed s G.card g := by
  let P := G.image f
  let h : ℕ → ℕ := fun x =>
    if hx : x ∈ P then ((P.orderIsoOfFin rfl).symm ⟨x,hx⟩).val else 0
  have mem {e : Edge n} (he : e ∈ G) : f e ∈ P := Finset.mem_image_of_mem f he
  have inj {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hh : h a = h b) : a = b := by
    simp only [h,dif_pos ha,dif_pos hb] at hh
    have h2 := (P.orderIsoOfFin rfl).symm.injective (Fin.ext hh)
    exact congrArg Subtype.val h2
  refine ⟨h ∘ f,?_,?_,?_⟩
  · intro e he
    simp only [Function.comp_apply,h,dif_pos (mem he)]
    exact lt_of_lt_of_le (Fin.isLt _) (Finset.card_image_le)
  · intro v
    rw [← Finset.image_image]
    exact Finset.card_image_le.trans (hf.2.1 v)
  · intro a b c d seq hab hbc hcd bad
    exact hf.2.2 a b c d seq hab hbc hcd
      ⟨inj (mem hab) (mem hbc) bad.1,inj (mem hbc) (mem hcd) bad.2⟩

private theorem mem_candidates (G : Finset (Edge n)) (closed : Bool) (s k : ℕ) :
    k ∈ candidates n G closed s ↔ k ≤ G.card ∧ ∃ f, Admissible G closed s k f := by
  simp only [candidates,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact and_congr_right fun _ => search_correct _ _ _ _

theorem minimum (n : ℕ) (G : Finset (Edge n)) (closed : Bool) (s : ℕ) :
    (solve n G closed s = none ↔ ∀ k, ¬ ∃ f, Admissible G closed s k f) ∧
    (∀ k, solve n G closed s = some k ↔
      (∃ f, Admissible G closed s k f) ∧ ∀ j < k, ¬ ∃ f, Admissible G closed s j f) := by
  let T := candidates n G closed s
  have mem := mem_candidates G closed s
  constructor
  · constructor
    · intro hn k ⟨f,hf⟩
      have hT : T.Nonempty := ⟨G.card,(mem _).mpr ⟨le_rfl,compress hf⟩⟩
      simp [solve,hT,T] at hn
    · intro hn
      have hT : ¬ T.Nonempty := fun ⟨k,hk⟩ => hn k ((mem _).mp hk).2
      exact dif_neg hT
  · intro k
    constructor
    · intro h
      by_cases hT : T.Nonempty
      · have eq : T.min' hT = k := Option.some.inj ((dif_pos hT).symm.trans h)
        have hk := (mem _).mp (eq ▸ T.min'_mem hT)
        refine ⟨hk.2,?_⟩
        intro j hj hf
        have hm : j ∈ T := (mem _).mpr ⟨le_trans hj.le hk.1,hf⟩
        exact Nat.not_le_of_lt hj (eq ▸ T.min'_le j hm)
      · rw [show solve n G closed s = none from dif_neg hT] at h
        contradiction
    · rintro ⟨⟨f,hf⟩,minimal⟩
      have hk : k ≤ G.card := by
        by_contra! h
        exact minimal G.card h (compress hf)
      have hkT : k ∈ T := (mem _).mpr ⟨hk,⟨f,hf⟩⟩
      have hT : T.Nonempty := ⟨k,hkT⟩
      have eq : T.min' hT = k := (T.min'_eq_iff hT k).mpr ⟨hkT,by
        intro j hj
        by_contra! lt
        exact minimal j lt ((mem _).mp hj).2⟩
      exact (dif_pos hT).trans (congrArg some eq)

end LocalPalette

namespace LocalPalette
theorem full : OMA.S_mo_283886.ExactMinimum :=
  fun n G closed s _ _ => minimum n G closed s
#print axioms full
end LocalPalette
