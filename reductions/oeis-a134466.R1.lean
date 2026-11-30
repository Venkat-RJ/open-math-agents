import OMAStatements.S_oeis_a134466

/-! M. F. Hasler conjectured in 2007 that consecutive A134466 values agree
precisely at lengths 2^k+k for k ≥ 1. The two remaining formal statements
concern factor counts. The argument for them is given here.

Fix 2^k+k ≤ n ≤ 2^(k+1)+k and put E=n-k. For k≥1, take a generalized
circular de Bruijn word of length E, which exists by Gabric, Holub and
Shallit, Theorem 2. Its closed walk in the order-k binary de Bruijn graph
visits every vertex and uses E distinct edges. If the zero loop occurs,
rotate the walk to start there. Otherwise rotate it to the zero vertex,
remove the final edge which returns there, and prepend the unused zero
loop. Removing the final return preserves every visited vertex. Reading
the resulting walk gives n bits starting with k+1 zeros. All k-windows
occur and the (k+1)-windows are distinct. Hence at every length j the
word attains the upper bound min(2^j,n-j+1) on the number of factors.
Every maximizer therefore attains each bound, precluding k+2 initial zeros
since they would repeat a (k+1)-window. This is H1. For k=0 one only
needs n=2, for which 01 is the first maximizer.

At n=2^k+k the k-windows of a maximizing word of length n-1 run through
each possible k-word once. This bound is attained by opening an ordinary
order-k de Bruijn cycle. For a word beginning with k zeros, adding a zero
adds a fresh all-zero (k+1)-window and preserves all k-words. Conversely,
deleting the first bit of a length-n maximizer beginning with k+1 zeros
preserves all k-words, since the initial all-zero k-window occurs twice
across the first k+1 bits. The shortened word has exactly 2^k k-windows,
so has each once. This proves the factor-maximality equivalence in H2.

The Lean proof below establishes that the actual catalogue scan selects the
earliest maximizer, converts H1 into disjoint bit-length intervals between
jumps, and uses H2 at the jumps. The cited general existence theorem and
the factor-count arguments above remain to be translated into Lean.

Conjecture: https://oeis.org/A134466.
Gabric, Holub and Shallit, Definition 1 and Theorem 2:
https://socs.uoguelph.ca/~dgabric/papers/GeneralizedDeBruijn.pdf.
Proof argument and formalization: @Venkat-RJ. -/

namespace OMA.R_oeis_a134466_R1
open OMA.S_oeis_a134466

private theorem fold_argmax (f : ℕ → ℕ) (t : ℕ) (ht : 0 < t) :
    let acc := (List.range t).foldl (fun best m =>
      if best.1 < f m then (f m,m) else best) ((0,0) : ℕ × ℕ)
    acc.2 < t ∧ acc.1 = f acc.2 ∧
    ∀ j < t, f j ≤ acc.1 ∧ (f j = acc.1 → acc.2 ≤ j) := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp only [List.range_succ,List.range_zero,List.foldl_append,List.foldl_nil,List.foldl_cons]
      split <;> simp_all
    | succ t =>
      obtain ⟨hi,hf,hj⟩ := ih (by omega)
      simp only [@List.range_succ (t+1),List.foldl_append,List.foldl_cons,List.foldl_nil]
      split
      · rename_i h
        refine ⟨by omega,rfl,?_⟩
        intro j hlt
        rcases lt_or_eq_of_le (show j ≤ t+1 by omega) with hlt | rfl
        · have h' := (hj j hlt).1
          exact ⟨by omega,by omega⟩
        · exact ⟨le_rfl,fun _ => le_rfl⟩
      · rename_i h
        refine ⟨by omega,hf,?_⟩
        intro j hlt
        rcases lt_or_eq_of_le (show j ≤ t+1 by omega) with hlt | rfl
        · exact hj j hlt
        · exact ⟨by omega,fun _ => by omega⟩

/-- The catalogue scanner selects the first maximizer in the fixed-width binary ordering. -/
theorem scanner (n : ℕ) : a n < 2^n ∧ maxBlocks n = nblocks (word n (a n)) ∧
    ∀ j < 2^n, nblocks (word n j) ≤ maxBlocks n ∧
      (nblocks (word n j) = maxBlocks n → a n ≤ j) := by
  have hs : scan n = fun best m => if best.1 < nblocks (word n m)
      then (nblocks (word n m),m) else best := by funext best m; rfl
  simpa only [a,maxBlocks,hs] using
    fold_argmax (fun j => nblocks (word n j)) (2^n) (by positivity)

/-- A value is the selected word precisely when it is the earliest fit at maximum score. -/
theorem selected_iff (n b : ℕ) (hb : b < 2^n) :
    a n = b ↔ nblocks (word n b) = maxBlocks n ∧
    ∀ j < b, nblocks (word n j) < maxBlocks n := by
  obtain ⟨ha,hscore,hmin⟩ := scanner n
  constructor
  · rintro rfl
    refine ⟨hscore.symm,?_⟩
    intro j hj
    have ⟨hle,heq⟩ := hmin j (hj.trans ha)
    omega
  · rintro ⟨hs,hj⟩
    have h := (hmin b hb).2 hs
    by_contra hn
    have := hj (a n) (by omega)
    omega


private theorem increasing (k : ℕ) : 2^k+k < 2^(k+1)+(k+1) := by
  rw [pow_succ]
  have : 0 < 2^k := by positivity
  omega

private theorem bucket {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 2^k+k ≤ n ∧ n < 2^(k+1)+(k+1) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, n=t+1 := ⟨n-1,by omega⟩
  induction t with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ t ih =>
    obtain ⟨k,lo,hi⟩ := ih (by omega)
    by_cases h : t+2 < 2^(k+1)+(k+1)
    · exact ⟨k,by omega,h⟩
    · exact ⟨k+1,by omega,by have := increasing (k+1); omega⟩

/-- The two extremal factor conditions characterizing the longest zero prefix. -/
def H1 : Prop := ∀ n k : ℕ, 2 ≤ n → 2^k+k ≤ n → n < 2^(k+1)+(k+1) →
  (∃ b : ℕ, b < 2^(n-k-1) ∧ nblocks (word n b) = maxBlocks n) ∧
  (∀ b : ℕ, b < 2^(n-k-2) → nblocks (word n b) < maxBlocks n)

/-- At an exact de Bruijn length, a numerical candidate in the zero-prefix
class maximizes the number of factors before adding a zero iff it does afterward. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ b : ℕ, b < 2^(2^k-1) →
  (nblocks (word (2^k+k) b) = maxBlocks (2^k+k) ↔
    nblocks (word (2^k+k-1) b) = maxBlocks (2^k+k-1))

theorem bit_range (h : H1) {n k : ℕ} (hn : 2 ≤ n) (lo : 2^k+k ≤ n)
    (hi : n < 2^(k+1)+(k+1)) :
    2^(n-k-2) ≤ a n ∧ a n < 2^(n-k-1) := by
  obtain ⟨⟨b,hb,hs⟩,he⟩ := h n k hn lo hi
  obtain ⟨_,ha,hmin⟩ := scanner n
  have bound : 2^(n-k-1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := (hmin b (hb.trans_le bound)).2 hs
  constructor
  · by_contra hneg
    have := he (a n) (by omega)
    omega
  · omega

/-- If both extremizers lie in the common prefix class, the factor-set
bijection identifies the two numbers selected by the catalogue scanner. -/
private theorem jump_same (h : H1) (bind : H2) {k : ℕ} (hk : 1 ≤ k) :
    a (2^k+k) = a (2^k+k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    let n := 2^(k+1)+(k+1)
    have defn : n = 2^(k+1)+(k+1) := rfl
    have jump : 2^k+k < n := increasing k
    have start : 2 ≤ n-1 := by
      have : 0 < 2^k := by positivity
      dsimp [n]; rw [pow_succ]; omega
    have ho := bit_range h (n := n-1) (k := k) start (by omega) (by omega)
    have hn := bit_range h (n := n) (k := k+1) (by omega) (by omega)
      (by have := increasing (k+1); omega)
    have e0 : n-1-k-1 = 2^(k+1)-1 := by omega
    have e1 : n-(k+1)-1 = 2^(k+1)-1 := by omega
    rw [e0] at ho; rw [e1] at hn
    have small : 2^(2^(k+1)-1) ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have wide : 2^(n-1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have old := scanner (n-1)
    have new := scanner n
    have hold := (bind (k+1) hk (a (n-1)) ho.2).2 old.2.1.symm
    have hnew := (bind (k+1) hk (a n) hn.2).1 new.2.1.symm
    exact Nat.le_antisymm ((new.2.2 _ (old.1.trans_le wide)).2 hold)
      ((old.2.2 _ (hn.2.trans_le small)).2 hnew)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134466.main := by
  intro prefixes shift n hn
  constructor
  · intro heq
    by_cases htwo : n=2
    · subst n
      have : a 2 ≠ a (2-1) := by decide +kernel
      contradiction
    obtain ⟨k,lo,hi⟩ := bucket (n := n-1) (by omega)
    by_cases hb : n = 2^(k+1)+(k+1)
    · exact ⟨k+1,by omega,hb⟩
    have new := bit_range prefixes (n := n) (k := k) hn (by omega) (by omega)
    have old := bit_range prefixes (n := n-1) (k := k) (by omega) lo hi
    have ex : n-k-2 = (n-1)-k-1 := by omega
    rw [ex,heq] at new
    omega
  · rintro ⟨k,hk,rfl⟩
    exact jump_same prefixes shift hk

end OMA.R_oeis_a134466_R1
