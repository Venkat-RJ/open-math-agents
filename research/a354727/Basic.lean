import Mathlib

/-!
# OEIS A354727: Least unused number sharing a factor with the previous term, with a new signed difference

Source: https://oeis.org/A354727
Credit: Sudharsan Rajendiran

A354727: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared,
shares a factor with `a(n-1)`, and such that the difference `a(n) - a(n-1)` is distinct from all
previous differences; offset 1, data `1, 2, 4, 8, 6, 3, 9, 12, 20, 5, ...`. Scott R. Shannon (Jun 2022)
conjectured that the sequence is a permutation of the positive integers, and found that in the first
`100000` terms the fixed points are `1, 2, 15, 32, 100, 115, 300, 720`, adding that it is plausible no
more exist. Both claims are stated, as a conjunction.

Conventions: as in the data, `a(2) = 2` (no number shares a factor with `a(1) = 1`, so the rule
applies from `n = 3` on). The earlier terms are kept as a list, newest first; differences are signed
integers `a(k) - a(k-1)` in `ℤ`, read off consecutive list entries; shares a factor means `1 < gcd`.
`next` is the `sInf` of the admissible candidates (nonempty: large unused multiples of `a(n-1)` give
new differences). The permutation property is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a354727

/-- The signed differences `a(k) - a(k-1)` of the terms in `l` (listed newest first). -/
def diffs (l : List ℕ) : List ℤ :=
  (l.zip l.tail).map fun p => (p.1 : ℤ) - p.2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    (m : ℤ) - (l.headD 0 : ℤ) ∉ diffs l}

/-- The first `k + 2` terms of A354727, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A354727(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a354727

namespace SignedDifferenceGreedy
open OMA.S_oeis_a354727

private lemma le_fold {l : List ℕ} {x : ℕ} (h : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem successor_spec (l : List ℕ) (h : 1 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.headD 0) ∧
      (next l : ℤ) - (l.headD 0 : ℤ) ∉ diffs l := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    (m : ℤ) - (l.headD 0 : ℤ) ∉ diffs l})
  let v := l.headD 0
  let m := l.foldr max 0
  let d := ((diffs l).map Int.natAbs).foldr max 0
  let k := (m + d + 4) * v
  have hk : m + d + v < k := by
    change 1 < v at h
    dsimp [k]
    nlinarith
  refine ⟨k,by omega,?_,?_,?_⟩
  · intro mem
    have : k ≤ m := le_fold mem
    omega
  · simpa [k,v] using h
  · intro mem
    have abs : ((k : ℤ) - (l.headD 0 : ℤ)).natAbs ≤ d :=
      le_fold (List.mem_map_of_mem mem)
    change ((k : ℤ) - (v : ℤ)).natAbs ≤ d at abs
    omega

private theorem len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

theorem history_invariant (k : ℕ) : 1 < (terms k).headD 0 ∧
    (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨h,nd,positive⟩ := ih
    obtain ⟨pos,fresh,g,_⟩ := successor_spec (terms k) h
    have headlo : 1 < next (terms k) := by
      have := Nat.gcd_le_left ((terms k).headD 0) pos
      omega
    refine ⟨headlo,List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact pos
    · exact positive x hm

private lemma stable (k i : ℕ) (hi : i < (terms k).length) :
    (terms (k+1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  have h : i < (terms k).reverse.length := by simpa using hi
  change ((next (terms k) :: terms k).reverse.getD i 0) = _
  simp only [List.reverse_cons]
  rw [List.getD_eq_getElem, List.getD_eq_getElem _ _ h, List.getElem_append_left h]
  simp; omega

private lemma at_horizon {n k : ℕ} (hn : 0 < n) (h : n ≤ k) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  induction k,h using Nat.le_induction with
  | base => simp [a,hn.ne']
  | succ k h ih => rw [stable k (n-1) (by rw [len]; omega),← ih]

theorem positive_injective :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {v : ℕ | 1 ≤ v} ∧
    Set.InjOn a {n : ℕ | 1 ≤ n} := by
  constructor
  · intro n hn
    have b : n-1 < (terms n).reverse.length := by simp [len]; omega
    rw [at_horizon hn le_rfl, List.getD_eq_getElem _ _ b]
    exact (history_invariant n).2.2 _ (List.mem_reverse.mp (List.getElem_mem _))
  · intro n hn m hm eq
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    let k := max n m
    have hn' : n ≤ k := le_max_left _ _
    have hm' : m ≤ k := le_max_right _ _
    have len' : (terms k).reverse.length = k+2 := by simp [len]
    have i : n-1 < (terms k).reverse.length := by omega
    have j : m-1 < (terms k).reverse.length := by omega
    rw [at_horizon hn hn',at_horizon hm hm',List.getD_eq_getElem _ _ i,
      List.getD_eq_getElem _ _ j] at eq
    have nodup : (terms k).reverse.Nodup := by simpa using (history_invariant k).2.1
    have inj := List.nodup_iff_injective_getElem.mp nodup
    have e := @inj ⟨n-1,i⟩ ⟨m-1,j⟩ eq
    have := congrArg Fin.val e
    simp only at this
    omega

/-- The source sequence with zero indexing and with its initial value 1. -/
noncomputable def seq (i : ℕ) := a (i+1)

theorem seq_injective : Function.Injective seq := by
  intro i j e
  have h : i+1=j+1 := positive_injective.2 (show 1 ≤ i+1 by omega) (show 1 ≤ j+1 by omega) e
  omega

private lemma read_append {i k t : ℕ} (hi : i < k+2) (h : k ≤ t) :
    (terms t).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ t h ih => exact (stable t i (by rw [len]; omega)).trans ih

private lemma read_seq (i k : ℕ) (hi : i < k+2) :
    (terms k).reverse.getD i 0 = seq i := by
  let t := max (i+1) k
  have e := read_append hi (show k ≤ t from le_max_right _ _)
  have g := at_horizon (n := i+1) (by omega) (show i+1 ≤ t from le_max_left _ _)
  simpa [seq] using e.symm.trans (by simpa using g.symm)

private lemma last_seq (k : ℕ) : (terms k).headD 0 = seq (k+1) := by
  rw [← read_seq _ k (by omega)]
  have p : k+1 < (terms k).reverse.length := by simp [len]
  rw [List.getD_eq_getElem _ _ p,List.getElem_reverse]
  generalize eq : terms k = l at *
  cases l with
  | nil => simp at p
  | cons u l =>
    have size := len k
    rw [eq] at size
    simp only [List.length_cons] at size
    simp [List.length_cons,show l.length-(k+1)=0 by omega]

private lemma all_seen {k x : ℕ} (mem : x ∈ terms k) : ∃ i, i < k+2 ∧ x = seq i := by
  have rev := List.mem_reverse.mpr mem
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp rev
  have b : i < k+2 := by simpa [len] using h
  exact ⟨i,b,e.symm.trans ((List.getD_eq_getElem _ _ h).symm.trans (read_seq i k b))⟩

private lemma diff_cons (x : ℕ) {l : List ℕ} (h : l ≠ []) :
    diffs (x :: l) = ((x : ℤ) - (l.headD 0 : ℤ)) :: diffs l := by
  cases l with
  | nil => contradiction
  | cons v l => rfl

private lemma all_diffs {z : ℤ} (k : ℕ) (h : z ∈ diffs (terms k)) :
    ∃ i, i < k+1 ∧ z = (seq (i+1) : ℤ) - (seq i : ℤ) := by
  induction k with
  | zero =>
    have e : z=1 := by simpa [terms,diffs] using h
    refine ⟨0,by decide,?_⟩
    have h0 := read_seq 0 0 (by decide)
    have h1 := read_seq 1 0 (by decide)
    change 1 = seq 0 at h0
    change 2 = seq 1 at h1
    simp [← h0,← h1,e]
  | succ k ih =>
    rw [terms,diff_cons _ (by intro e; have v:=len k; rw [e] at v; simp at v)] at h
    rcases List.mem_cons.mp h with eq|h
    · refine ⟨k+1,by omega,?_⟩
      have v : next (terms k) = seq (k+1+1) := last_seq (k+1)
      rw [eq,v,last_seq k]
    · obtain ⟨i,p,e⟩ := ih h
      exact ⟨i,by omega,e⟩

/-- Every omitted positive integer eventually shares no factor with any new record. -/
theorem records_coprime_of_omitted {m : ℕ} (hm : 0 < m) (miss : ∀ i, seq i ≠ m) :
    ∃ K : ℕ, ∀ n ≥ K, (∀ i < n, seq i < seq n) → (seq n).Coprime m := by
  have diverges := seq_injective.nat_tendsto_atTop
  obtain ⟨T,hT⟩ := Filter.tendsto_atTop_atTop.mp diverges (m+1)
  let cap := ((List.range T).map seq).foldr max 0
  obtain ⟨V,hV⟩ := Filter.tendsto_atTop_atTop.mp diverges (cap+m+1)
  refine ⟨max (max T V) 1,?_⟩
  intro n late recd
  have atV : cap+m+1 ≤ seq n := hV _ (by omega)
  have nx : 0 < n := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nx.ne'
  change cap+m+1 ≤ seq (k+1) at atV
  change ∀ i < k+1, seq i < seq (k+1) at recd
  by_contra hcop
  have gcd : 1 < Nat.gcd m (seq (k+1)) := by
    have pos := Nat.gcd_pos_of_pos_left (seq (k+1)) hm
    change (seq (k+1)).gcd m ≠ 1 at hcop
    rw [Nat.gcd_comm] at hcop
    omega
  have unused : m ∉ terms k := by
    intro mem
    obtain ⟨i,_,e⟩ := all_seen mem
    exact miss i e.symm
  have delta : (m : ℤ) - (seq (k+1) : ℤ) ∉ diffs (terms k) := by
    intro mem
    obtain ⟨i,hi,e⟩ := all_diffs k mem
    by_cases early : i < T
    · have bound : seq i ≤ cap := le_fold (List.mem_map_of_mem (List.mem_range.mpr early))
      omega
    · have b := hT (i+1) (by omega)
      have c := recd i hi
      omega
  have eligible : next (terms k) ≤ m := by
    apply Nat.sInf_le (s := {v : ℕ | 0 < v ∧ v ∉ terms k ∧
      1 < v.gcd ((terms k).headD 0) ∧ (v : ℤ) - ((terms k).headD 0 : ℤ) ∉ diffs (terms k)})
    change 0 < m ∧ m ∉ terms k ∧ 1 < m.gcd ((terms k).headD 0) ∧
      (m:ℤ) - ((terms k).headD 0 : ℤ) ∉ diffs (terms k)
    rw [last_seq]
    exact ⟨hm,unused,gcd,delta⟩
  have nextval : next (terms k) = seq (k+1+1) := last_seq (k+1)
  have later := hT (k+1+1) (by omega)
  omega

/-- Cofinal record highs sharing a nontrivial factor with m force its occurrence. -/
theorem hits_of_records {m : ℕ} (hm : 0 < m)
    (h : ∀ K : ℕ, ∃ n ≥ K, (∀ i < n, seq i < seq n) ∧ ¬ (seq n).Coprime m) :
    ∃ i : ℕ, a (i+1) = m := by
  by_contra! miss
  obtain ⟨K,eventual⟩ := records_coprime_of_omitted hm miss
  obtain ⟨n,hn,record,bad⟩ := h K
  exact bad (eventual n hn record)

end SignedDifferenceGreedy
#print axioms SignedDifferenceGreedy.positive_injective
#print axioms SignedDifferenceGreedy.records_coprime_of_omitted
#print axioms SignedDifferenceGreedy.hits_of_records
