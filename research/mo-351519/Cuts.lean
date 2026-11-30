import Mathlib

/-! Cuts for the layered digraph in MathOverflow 351519.
Source: https://mathoverflow.net/questions/351519
-/

namespace MO351519

/-- Free vertices in the first layer, followed by full sizes of later layers. -/
def score (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => min a b + score (b - min a b) bs

def greedy (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => min a b :: greedy (b - min a b) bs

/-- Each strip spends one vertex from each of its two layers. -/
inductive Fits : ℕ → List ℕ → List ℕ → Prop where
  | nil (a) : Fits a [] []
  | cons {a b x rest xs} : x ≤ a → x ≤ b → Fits (b-x) rest xs →
      Fits a (b::rest) (x::xs)

theorem score_lipschitz (ns : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    score a ns ≤ score b ns ∧ score b ns ≤ score a ns + (b-a) := by
  induction ns generalizing a b with
  | nil => simp [score]
  | cons n ns ih =>
    have hn : n - min b n ≤ n - min a n := by omega
    obtain ⟨h₁,h₂⟩ := ih hn
    simp only [score]
    omega

theorem feasible_le {a ns xs} (f : Fits a ns xs) : xs.sum ≤ score a ns := by
  induction f with
  | nil => simp [score]
  | @cons a b x rest xs ha hb _ ih =>
    have h : b-min a b ≤ b-x := by omega
    have ⟨_,h'⟩ := score_lipschitz rest h
    simp only [List.sum_cons,score]
    omega

theorem greedy_optimum (a : ℕ) (ns : List ℕ) :
    Fits a ns (greedy a ns) ∧ (greedy a ns).sum = score a ns := by
  induction ns generalizing a with
  | nil => exact ⟨Fits.nil a,rfl⟩
  | cons b ns ih =>
    obtain ⟨hf,hs⟩ := ih (b-min a b)
    exact ⟨Fits.cons (min_le_left ..) (min_le_right ..) hf,by simp [greedy,score,hs]⟩

abbrev Population := ℕ × ℕ

def budgets (p : Population) : List Population → List ℕ
  | [] => []
  | q :: qs => min p.1 q.2 :: budgets q qs

/-- Cutting every possible tail or every possible head gives an admissible allocation. -/
theorem budgets_fit (p : Population) (ps : List Population) {a : ℕ} (ha : p.1 ≤ a) :
    Fits a (ps.map (fun q => q.1+q.2)) (budgets p ps) := by
  induction ps generalizing p a with
  | nil => exact Fits.nil a
  | cons q qs ih =>
    apply Fits.cons
    · exact le_trans (min_le_left ..) ha
    · exact le_trans (min_le_right ..) (by dsimp; omega)
    · exact ih q (by dsimp; omega)

theorem budgets_upper (p : Population) (ps : List Population) :
    (budgets p ps).sum ≤ score (p.1+p.2) (ps.map (fun q => q.1+q.2)) :=
  feasible_le (budgets_fit p ps (by omega))

abbrev Edge := ℕ × ℕ
abbrev Cut := ℕ ⊕ ℕ

def Precedes (a b : Edge) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

theorem comparable {xs : List Edge} (h : xs.Pairwise Precedes)
    {a b : Edge} (ha : a ∈ xs) (hb : b ∈ xs) : Precedes a b ∨ Precedes b a := by
  induction xs with
  | nil => simp at ha
  | cons e es ih =>
    obtain ⟨he,hs⟩ := List.pairwise_cons.mp h
    simp only [List.mem_cons] at ha hb
    rcases ha with hxa | ha <;> rcases hb with hxb | hb
    · simp [hxa,hxb,Precedes]
    · exact Or.inl (hxa ▸ he _ hb)
    · exact Or.inr (hxb ▸ he _ ha)
    · exact ih hs ha hb

def Covers (cs : Finset Cut) (xs : List Edge) : Prop :=
  ∀ e ∈ xs, Sum.inl e.1 ∈ cs ∨ Sum.inr e.2 ∈ cs

def Matching (xs : List Edge) := xs.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2)

theorem matching_bound {xs : List Edge} (hm : Matching xs) (cs : Finset Cut)
    (hc : Covers cs xs) : xs.length ≤ cs.card := by
  induction xs generalizing cs with
  | nil => simp
  | cons e es ih =>
    obtain ⟨he,hs⟩ := List.pairwise_cons.mp hm
    obtain h | h := hc e (by simp)
    · have bound := ih hs (cs.erase (.inl e.1)) (by
        intro f hf
        rcases hc f (by simp [hf]) with hl | hr
        · exact Or.inl (Finset.mem_erase.mpr ⟨by simpa using (he f hf).1.symm,hl⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨by simp,hr⟩))
      rw [Finset.card_erase_of_mem h] at bound
      have := Finset.card_pos.mpr ⟨_,h⟩
      simpa only [List.length_cons] using (by omega : es.length+1 ≤ cs.card)
    · have bound := ih hs (cs.erase (.inr e.2)) (by
        intro f hf
        rcases hc f (by simp [hf]) with hl | hr
        · exact Or.inl (Finset.mem_erase.mpr ⟨by simp,hl⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨by simpa using (he f hf).2.symm,hr⟩))
      rw [Finset.card_erase_of_mem h] at bound
      have := Finset.card_pos.mpr ⟨_,h⟩
      simpa only [List.length_cons] using (by omega : es.length+1 ≤ cs.card)

/-- Retain the edges disjoint from the edge under consideration. -/
def remainder (e : Edge) (es : List Edge) :=
  es.filter fun f => decide (f.1 ≠ e.1 ∧ f.2 ≠ e.2)

def chosen (e : Edge) (es : List Edge) : Cut :=
  if es.any (fun f => decide (f.1=e.1 ∧ f.2≠e.2)) then .inl e.1 else .inr e.2

theorem chosen_covers {e : Edge} {es : List Edge} (hs : (e::es).Pairwise Precedes) :
    ∀ f ∈ e::es, f ∉ remainder e es →
      Sum.inl f.1 = chosen e es ∨ Sum.inr f.2 = chosen e es := by
  obtain ⟨he,ht⟩ := List.pairwise_cons.mp hs
  intro f hf hn
  unfold chosen
  split_ifs with hc
  · left
    simp only [Sum.inl.injEq]
    rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · simp only [List.any_eq_true,decide_eq_true_eq] at hc
      obtain ⟨g,hg,hgx,hgy⟩ := hc
      have gg := he g hg
      have ff := he f hf
      have co := comparable ht hf hg
      simp only [remainder,List.mem_filter,decide_eq_true_eq] at hn
      unfold Precedes at *
      grind
  · right
    simp only [Sum.inr.injEq]
    rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · simp only [List.any_eq_true,decide_eq_true_eq] at hc
      simp only [remainder,List.mem_filter,decide_eq_true_eq] at hn
      grind

/-- Return a cover and an equally large matching of bad edges in a given strip. -/
def solve : List Edge → Finset Cut × List Edge
  | [] => (∅,[])
  | e :: es =>
    let r := solve (remainder e es)
    (insert (chosen e es) r.1,e :: r.2)
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)


theorem certify (xs : List Edge) (hs : xs.Pairwise Precedes) :
    Covers (solve xs).1 xs ∧ Matching (solve xs).2 ∧
    (∀ e ∈ (solve xs).2, e ∈ xs) ∧ (solve xs).1.card ≤ (solve xs).2.length := by
  cases hxs : xs with
  | nil => simp [Covers,Matching,solve]
  | cons e es =>
    rw [hxs] at hs
    have ih := certify (remainder e es) ((List.pairwise_cons.mp hs).2.filter _)
    obtain ⟨hc,hm,hin,hsize⟩ := ih
    rw [solve]
    refine ⟨?_,?_,?_,?_⟩
    · intro f hf
      by_cases hr : f ∈ remainder e es
      · rcases hc f hr with hl | hr
        · exact Or.inl (Finset.mem_insert_of_mem hl)
        · exact Or.inr (Finset.mem_insert_of_mem hr)
      · rcases chosen_covers hs f hf hr with h | h
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl h))
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl h))
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hm⟩
      intro f hf
      have hf' := hin f hf
      simp only [remainder,List.mem_filter,decide_eq_true_eq] at hf'
      exact ⟨hf'.2.1.symm,hf'.2.2.symm⟩
    · intro f hf
      rcases List.mem_cons.mp hf with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (List.mem_of_mem_filter (hin f h)))
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right hsize 1)
termination_by xs.length
decreasing_by subst_vars; exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- The computed cuts remove every bad edge and every other successful plan costs at least as much. -/
theorem solve_optimal (xs : List Edge) (hs : xs.Pairwise Precedes) :
    Covers (solve xs).1 xs ∧ ∀ cs, Covers cs xs → (solve xs).1.card ≤ cs.card := by
  obtain ⟨hc,hm,hin,hsize⟩ := certify xs hs
  exact ⟨hc,fun cs h => hsize.trans (matching_bound hm cs (fun e he => h e (hin e he)))⟩


theorem strip_upper (xs : List Edge) (hs : xs.Pairwise Precedes) {a b : ℕ}
    (bound : ∀ e ∈ xs, e.1 < a ∧ e.2 < b) : (solve xs).1.card ≤ min a b := by
  have opt := (solve_optimal xs hs).2
  apply le_min
  · let c : Finset Cut := (Finset.range a).image Sum.inl
    have hc : Covers c xs := fun e he => Or.inl (Finset.mem_image.mpr ⟨e.1,
      Finset.mem_range.mpr (bound e he).1,rfl⟩)
    exact (opt c hc).trans (Finset.card_image_le.trans (Finset.card_range a).le)
  · let c : Finset Cut := (Finset.range b).image Sum.inr
    have hc : Covers c xs := fun e he => Or.inr (Finset.mem_image.mpr ⟨e.2,
      Finset.mem_range.mpr (bound e he).2,rfl⟩)
    exact (opt c hc).trans (Finset.card_image_le.trans (Finset.card_range b).le)

def diagonal (n : ℕ) : List Edge := (List.range n).map (fun j => (j,j))

theorem diagonal_sorted (n : ℕ) : (diagonal n).Pairwise Precedes := by
  apply List.pairwise_map.mpr
  exact List.pairwise_le_range.imp fun h => ⟨h,h⟩

theorem diagonal_length (n : ℕ) : (solve (diagonal n)).1.card = n := by
  have bound : ∀ e ∈ diagonal n, e.1 < n ∧ e.2 < n := by
    intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_range.mp hk,List.mem_range.mp hk⟩
  have hm : Matching (diagonal n) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => ⟨h.ne,h.ne⟩
  apply le_antisymm
  · simpa using strip_upper (diagonal n) (diagonal_sorted n) bound
  · simpa [diagonal] using matching_bound hm _ (solve_optimal _ (diagonal_sorted n)).1

/-- In a strip, vertices are identified by their horizontal ranks among the marked tails
and unmarked heads, separately. Only edges requiring a cut are retained. -/
inductive Diagram : Population → List Population → Type where
  | nil (p) : Diagram p []
  | cons {p q ps} (es : List Edge) (ordered : es.Pairwise Precedes)
      (within : ∀ e ∈ es, e.1 < p.1 ∧ e.2 < q.2) (tail : Diagram q ps) : Diagram p (q::ps)

def cost {p ps} : Diagram p ps → ℕ
  | .nil _ => 0
  | .cons es _ _ t => (solve es).1.card + cost t

theorem cost_le {p ps} (g : Diagram p ps) : cost g ≤ (budgets p ps).sum := by
  induction g with
  | nil => simp [cost,budgets]
  | cons es hs hb t ih =>
    exact Nat.add_le_add (strip_upper es hs hb) ih

/-- Realize the optimum by ordered matching edges, leaving at least r unmarked input
vertices available to the preceding strip. -/
theorem attain (n r : ℕ) (hr : r ≤ n) (ns : List ℕ) :
    ∃ p ps, p.1+p.2=n ∧ r ≤ p.2 ∧ ps.map (fun q : Population => q.1+q.2)=ns ∧
      ∃ g : Diagram p ps, cost g = score (n-r) ns := by
  induction ns generalizing n r with
  | nil =>
    exact ⟨(0,n),[],by simp,hr,rfl,.nil _,rfl⟩
  | cons b ns ih =>
    let x := min (n-r) b
    obtain ⟨q,ps,hq,free,hps,g,hg⟩ := ih b x (min_le_right ..)
    have ordered := diagonal_sorted x
    have hb : ∀ e ∈ diagonal x, e.1 < x ∧ e.2 < q.2 := by
      intro e he
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_range.mp hk,(List.mem_range.mp hk).trans_le free⟩
    have hx : x ≤ n-r := min_le_left .. 
    refine ⟨(x,n-x),q::ps,by dsimp; omega,by dsimp; omega,by simp [hq,hps],
      .cons (diagonal x) ordered hb g,?_⟩
    simp [cost,diagonal_length,hg,score,x]

/-- For every list of layer sizes score bounds all instances and is attained by one. -/
theorem worst_case (n : ℕ) (ns : List ℕ) :
    IsGreatest {k | ∃ p ps, p.1+p.2=n ∧ ps.map (fun q : Population => q.1+q.2)=ns ∧
      ∃ g : Diagram p ps, cost g = k} (score n ns) := by
  constructor
  · obtain ⟨p,ps,hp,_,hps,g,h⟩ := attain n 0 (by omega) ns
    exact ⟨p,ps,hp,hps,g,by simpa using h⟩
  · rintro k ⟨p,ps,hp,hps,g,rfl⟩
    simpa [←hp,←hps] using (cost_le g).trans (budgets_upper p ps)

/-- A directed vertex cut has only one relevant strip. Plans therefore specify its
rank on the tail or head side in that strip. -/
abbrev Plan := List (Finset Cut)

def successful {p ps} : Diagram p ps → Plan → Prop
  | .nil _, cs => cs = []
  | .cons _ _ _ _, [] => False
  | .cons es _ _ t, c :: cs => Covers c es ∧ successful t cs

def plan {p ps} : Diagram p ps → Plan
  | .nil _ => []
  | .cons es _ _ t => (solve es).1 :: plan t

def count (cs : Plan) : ℕ := (cs.map Finset.card).sum

theorem diagram_optimal {p ps} (g : Diagram p ps) :
    successful g (plan g) ∧ count (plan g) = cost g ∧
      ∀ cs, successful g cs → cost g ≤ count cs := by
  induction g with
  | nil =>
    exact ⟨rfl,rfl,fun _ _ => Nat.zero_le _⟩
  | cons es hs hb t ih =>
    obtain ⟨hv,he,hm⟩ := ih
    have ⟨valid,opt⟩ := solve_optimal es hs
    refine ⟨⟨valid,hv⟩,?_,?_⟩
    · simpa [plan,count,cost] using congrArg ((solve es).1.card + ·) he
    · rintro (_ | ⟨c,cs⟩) h
      · exact h.elim
      · exact Nat.add_le_add (opt c h.1) (hm cs h.2)

/-- Edges with strictly reversed endpoints meet at the same interior height. -/
theorem interior_crossing {a b c d : ℝ} (h₀ : a<c) (h₁ : d<b) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ (1-t)*a+t*b=(1-t)*c+t*d := by
  have hp : 0 < (c-a)+(b-d) := by linarith
  refine ⟨(c-a)/((c-a)+(b-d)),div_pos (by linarith) hp,?_,?_⟩
  · exact (div_lt_one hp).mpr (by linarith)
  · field_simp
    ring

/-- The rank model follows from the original straight segments: their endpoint ranks
cannot be inverted if their open segments are disjoint. -/
theorem ordered_of_disjoint {a b c d : ℝ} (h₀ : a<c)
    (hne : ∀ t : ℝ, 0<t → t<1 → (1-t)*a+t*b≠(1-t)*c+t*d) : b≤d := by
  by_contra! h
  obtain ⟨t,ht,ht',he⟩ := interior_crossing h₀ h
  exact hne t ht ht' he

/-- Joining two increasingly ordered sets of points realizes a noncrossing matching. -/
theorem ordered_disjoint {a b c d : ℝ} (h₀ : a<c) (h₁ : b<d)
    {t : ℝ} (ht : 0<t) (ht' : t<1) : (1-t)*a+t*b<(1-t)*c+t*d :=
  add_lt_add (mul_lt_mul_of_pos_left h₀ (by linarith)) (mul_lt_mul_of_pos_left h₁ ht)

/-- Maximum inspected items in two tail scans at each iteration, including the
selected edge. This bounds the tests made by any and filter on the lists. -/
def scanBudget : List Edge → ℕ
  | [] => 0
  | e :: es => 2*(es.length+1) + scanBudget (remainder e es)
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem quadratic_scan (xs : List Edge) : scanBudget xs ≤ xs.length*(xs.length+1) := by
  cases hxs : xs with
  | nil => simp [scanBudget]
  | cons e es =>
    have ih := quadratic_scan (remainder e es)
    have he : (remainder e es).length ≤ es.length := List.length_filter_le ..
    have hp := Nat.mul_le_mul he (Nat.add_le_add_right he 1)
    simp only [scanBudget,List.length_cons]
    nlinarith only [ih,hp]
termination_by xs.length
decreasing_by subst_vars; exact Nat.lt_succ_of_le (List.length_filter_le ..)


def Minimum {p ps} (g : Diagram p ps) (k : ℕ) : Prop :=
  IsLeast {u | ∃ cs, successful g cs ∧ count cs = u} k

theorem minimum_cost {p ps} (g : Diagram p ps) : Minimum g (cost g) := by
  obtain ⟨hp,he,ho⟩ := diagram_optimal g
  refine ⟨⟨plan g,hp,he⟩,?_⟩
  rintro k ⟨cs,hv,rfl⟩
  exact ho cs hv

/-- Execute the cuts in their listed order. A cut removes the edges at its specified end. -/
def execute (es : List Edge) : List Cut → List Edge
  | [] => es
  | c :: cs => execute (es.filter fun e => decide (c ≠ .inl e.1 ∧ c ≠ .inr e.2)) cs

theorem mem_execute (es : List Edge) (cs : List Cut) (e : Edge) :
    e ∈ execute es cs ↔ e ∈ es ∧ Sum.inl e.1 ∉ cs ∧ Sum.inr e.2 ∉ cs := by
  induction cs generalizing es with
  | nil => simp [execute]
  | cons c cs ih =>
    simp only [execute,ih,List.mem_filter,decide_eq_true_eq,List.mem_cons]
    tauto

theorem execute_empty (es : List Edge) (cs : List Cut) :
    execute es cs = [] ↔ Covers cs.toFinset es := by
  constructor
  · intro h e he
    by_contra! hn
    have hm : e ∈ execute es cs := (mem_execute es cs e).mpr
      ⟨he,by simpa using hn.1,by simpa using hn.2⟩
    simp [h] at hm
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨he,ht,hh⟩ := (mem_execute es cs e).mp he
    rcases h e he with hl | hr
    · exact ht (List.mem_toFinset.mp hl)
    · exact hh (List.mem_toFinset.mp hr)

/-- Exact worst case in cut operations, an explicit optimum plan for each diagram,
and a quadratic bound on edge-list inspections after sorting. -/
theorem answer :
    (∀ n ns, IsGreatest {k | ∃ p ps, p.1+p.2=n ∧
      ps.map (fun q : Population => q.1+q.2)=ns ∧ ∃ g : Diagram p ps, Minimum g k}
      (score n ns)) ∧
    (∀ {p ps} (g : Diagram p ps), successful g (plan g) ∧ Minimum g (count (plan g))) ∧
    (∀ xs, scanBudget xs ≤ xs.length*(xs.length+1)) := by
  refine ⟨?_,?_,quadratic_scan⟩
  · intro n ns
    obtain ⟨hw,hub⟩ := worst_case n ns
    obtain ⟨p,ps,hp,hps,g,hg⟩ := hw
    refine ⟨⟨p,ps,hp,hps,g,hg ▸ minimum_cost g⟩,?_⟩
    rintro k ⟨p',ps',hp',hps',g',hk⟩
    exact hub ⟨p',ps',hp',hps',g',(minimum_cost g').unique hk⟩
  · intro p ps g
    obtain ⟨hs,he,_⟩ := diagram_optimal g
    exact ⟨hs,he.symm ▸ minimum_cost g⟩

end MO351519
