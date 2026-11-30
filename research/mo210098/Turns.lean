import Mathlib

namespace StanleyTurn

abbrev Word := ℕ → ℝ
def up (m i : ℕ) : Prop := i/m%2=0
instance (m i : ℕ) : Decidable (up m i) := inferInstanceAs (Decidable (i/m%2=0))
def step (m i : ℕ) (a b : ℝ) : Prop := if up m i then a < b else b < a

/-- Indices i < k in a window, strictly increasing in their original order. -/
structure Indices (a : ℕ → ℕ) (lo hi k : ℕ) : Prop where
  loc : ∀ i < k, lo ≤ a i ∧ a i < hi
  inc : ∀ i j, i < j → j < k → a i < a j

def Hit (w : Word) (m n k : ℕ) : Prop :=
  ∃ a, Indices a 0 n k ∧ ∀ i, i+1 < k → step m i (w (a i)) (w (a (i+1)))

def Chain (w : Word) (lo hi k : ℕ) (ok : ℝ → Prop) (r : ℝ → ℝ → Prop) : Prop :=
  ∃ a, Indices a lo hi k ∧ (∀ i < k, ok (w (a i))) ∧ ∀ i, i+1 < k → r (w (a i)) (w (a (i+1)))
abbrev inc (x y : ℝ) := x  <  y
abbrev dec (x y : ℝ) := x > y
abbrev anyVal := fun _ : ℝ => True

theorem first_run {m i : ℕ} (h : i < m) : up m i := by simp [up,Nat.div_eq_of_lt h]
theorem second {m i : ℕ} (hm : 0 < m) (h : m ≤ i) (h' : i < 2*m) : ¬ up m i := by
  have e : i/m=1 := (Nat.div_eq_iff hm).mpr ⟨by omega,by omega⟩
  simp [up,e]

theorem chain_order {a : ℕ → ℝ} {k : ℕ} (h : ∀ i, i+1 < k → a i < a (i+1)) :
    ∀ i j, i ≤ j → j < k → a i ≤ a j := by
  intro i j hij
  induction j with
  | zero =>
    intro _
    have e : i=0 := by omega
    simp [e]
  | succ j ih =>
    intro hj
    by_cases e : i=j+1
    · simp [e]
    · exact le_trans (ih (by omega) (by omega)) (h j hj).le

theorem initial_iff {w : Word} {m n k : ℕ} (hk : k ≤ m+1) :
    Hit w m n k ↔ Chain w 0 n k anyVal inc := by
  constructor
  · rintro ⟨a,A,h⟩
    refine ⟨a,A,fun _ _ => trivial,?_⟩
    intro i hi; simpa [step,first_run (show i < m by omega),inc] using h i hi
  · rintro ⟨a,A,_,h⟩
    refine ⟨a,A,?_⟩
    intro i hi; simpa [step,first_run (show i < m by omega),inc] using h i hi

/-- A long enough up/down prefix either peaks before the cut or has its
descending tail entirely after the cut. -/
theorem upper_cut {w : Word} {m n j r : ℕ} (hm : 0 < m) (hr : r ≤ m)
    (h : Hit w m n (m+1+r)) :
    Chain w 0 j (m+1) anyVal inc ∨ Chain w j n r anyVal dec := by
  obtain ⟨a,A,H⟩ := h
  by_cases he : a m < j
  · left; refine ⟨a,⟨?_,?_⟩,fun _ _ => trivial,?_⟩
    · intro i hi; refine ⟨Nat.zero_le _,?_⟩
      rcases lt_or_eq_of_le (show i ≤ m by omega) with l|e
      · exact lt_trans (A.inc _ _ l (by omega)) he
      · simpa [e] using he
    · intro i l hil hl; exact A.inc i l hil (by omega)
    · intro i hi; simpa [step,first_run (show i < m by omega),inc] using H i (by omega)
  · right
    let b (i : ℕ) := a (m+1+i)
    refine ⟨b,⟨?_,?_⟩,fun _ _ => trivial,?_⟩
    · intro i hi
      exact ⟨le_trans (Nat.le_of_not_gt he) (A.inc m _ (by omega) (by omega)).le,(A.loc (m+1+i) (by omega)).2⟩
    · intro i l hil hl; exact A.inc _ _ (by omega) (by omega)
    · intro i hi
      have hn := second hm (show m ≤ m+1+i by omega) (show m+1+i < 2*m by omega)
      have edge := H (m+1+i) (by omega)
      rw [step,if_neg hn] at edge
      simpa [b,dec,Nat.add_assoc] using edge

theorem lower_cut {w : Word} {m n j r : ℕ} {c : ℝ} (hm : 0 < m) (hr : r ≤ m) (hj : j ≤ n)
    (pre : Chain w 0 j (m+1) anyVal inc)
    (low : ¬ Chain w 0 n (m+1) (·  ≤  c) inc)
    (suf : Chain w j n r (·  ≤  c) dec) :
    Hit w m n (m+1+r) := by
  obtain ⟨a,A,_,ha⟩ := pre
  obtain ⟨b,B,hB,hb⟩ := suf
  have high : c < w (a m) := by
    by_contra! h
    apply low
    exact ⟨a,⟨fun i hi => ⟨(A.loc _ hi).1,lt_of_lt_of_le (A.loc _ hi).2 hj⟩,A.inc⟩,
      fun i hi => le_trans (chain_order ha i m (by omega) (by omega)) h,ha⟩
  let f (i : ℕ) := if i ≤ m then a i else b (i-(m+1))
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases e : i ≤ m
    · exact ⟨Nat.zero_le _,by simpa [f,e] using lt_of_lt_of_le (A.loc i (by omega)).2 hj⟩
    · exact ⟨Nat.zero_le _,by simpa [f,e] using (B.loc (i-(m+1)) (by omega)).2⟩
  · intro i l hil hl
    by_cases el : l ≤ m
    · simp [f,el,show i ≤ m by omega]; exact A.inc _ _ hil (by omega)
    · by_cases ei : i ≤ m
      · simp [f,ei,el]; exact lt_of_lt_of_le (A.loc _ (by omega)).2 (B.loc _ (by omega)).1
      · simp [f,ei,el]; exact B.inc _ _ (by omega) (by omega)
  · intro i hi
    rcases lt_trichotomy i m with h|rfl|h
    · simpa [f,step,first_run h,show i ≤ m by omega,show i+1 ≤ m by omega] using ha i (by omega)
    · have e := (hB 0 (by omega)).trans_lt high
      simpa [f,step,second hm (le_refl _) (by omega),dec] using e
    · have d := hb (i-(m+1)) (by omega)
      have e : i+1-(m+1)=i-(m+1)+1 := by omega
      simpa [f,step,second hm (show m ≤ i by omega) (by omega),show ¬ i ≤ m by omega,
        show ¬ i+1 ≤ m by omega,e,dec] using d

#print axioms initial_iff
#print axioms upper_cut
#print axioms lower_cut
end StanleyTurn
