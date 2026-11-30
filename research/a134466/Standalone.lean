import OMAStatements.S_oeis_a134466

/-!
# The equality cases of the A134466 conjecture

M. F. Hasler conjectured in 2007 that consecutive values coincide precisely at widths
2^k+k with k≥1. The unconditional theorem `A134466Equality.all_jumps` proves that
each stated width is an equality. The theorem `A134466Equality.shift` proves the
full boundary transfer for the optimizing binary words. The converse follows from
`A134466Equality.criterion` given the generalized cyclic de Bruijn theorem at the
strictly intermediate lengths. This file leaves that cyclic existence result as a
hypothesis. The theorem is proved in the mathematical literature.

Formalization: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex.
Conjecture: M. F. Hasler, https://oeis.org/A134466.
Generalized words: D. Gabric, Š. Holub and J. Shallit, Theorem 2,
https://socs.uoguelph.ca/~dgabric/papers/GeneralizedDeBruijn.pdf.
Full construction: Gabric et al., https://arxiv.org/abs/1903.05442.
Finite graph source: Michael Siebert (@xor2k), see the attribution in the graph section.
The Apache-2.0 repository license and accompanying NOTICE apply to that section.
-/


namespace A134466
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

end A134466

namespace A134466
open OMA.S_oeis_a134466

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

end A134466

namespace A134466
open OMA.S_oeis_a134466

@[simp] theorem length_word (n b : ℕ) : (word n b).length = n := by simp [word]

theorem word_succ (n b : ℕ) :
    word (n+1) b = ((b / 2^n) % 2 == 1) :: word n b := by
  unfold word
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_sub_cancel, Nat.sub_zero, List.cons.injEq,
    true_and]
  apply List.map_congr_left
  intro i hi
  apply congrArg (fun j : ℕ => (b / 2^j) % 2 == 1)
  omega

theorem word_period (n b : ℕ) : word n (2^n+b) = word n b := by
  unfold word
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  let j := n-1-i
  have hj : j < n := by dsimp [j]; omega
  change ((2^n+b) / 2^j % 2 == 1) = (b / 2^j % 2 == 1)
  have he : n = j+1+(n-(j+1)) := by omega
  rw [Nat.add_div_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : j ≤ n))]
  have hp : (2:ℕ)^n / 2^j = 2^(n-(j+1))*2 := by
    conv_lhs => rw [he, pow_add, pow_succ]
    rw [show 2^j * 2 * 2^(n-(j+1)) = 2^j * (2^(n-(j+1))*2) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [hp, Nat.mul_add_mod_self_right]

def encode : List Bool → ℕ
  | [] => 0
  | false :: s => encode s
  | true :: s => 2^s.length + encode s

theorem encode_lt (w : List Bool) : encode w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [List.length_cons, encode, pow_succ] <;> omega

theorem word_encode (w : List Bool) : word w.length (encode w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h := encode_lt w
    have hpow : 0 < (2:ℕ)^w.length := by positivity
    cases b
    · simp [encode, word_succ, Nat.div_eq_of_lt h, ih]
    · have hdiv : (2^w.length + encode w) / 2^w.length = 1 := by
        rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self hpow, Nat.div_eq_of_lt h]
      simp [encode, word_succ, hdiv, word_period, ih]

theorem word_prepend_zeros (q r b : ℕ) (hb : b < 2^q) :
    word (q+r) b = List.replicate r false ++ word q b := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb' : b < 2^(q+r) := hb.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [← Nat.add_assoc, word_succ, Nat.div_eq_of_lt hb', List.replicate_succ, ih]
    rfl

theorem encode_zeros (r : ℕ) (w : List Bool) :
    encode (List.replicate r false ++ w) = encode w := by
  induction r with
  | zero => rfl
  | succ r ih => simpa only [List.replicate_succ,List.cons_append,encode] using ih

end A134466

namespace A134466Factors
open OMA.S_oeis_a134466

def slice (w : List Bool) (j i : ℕ) : List Bool := (w.drop i).take j

def positions (w : List Bool) (j : ℕ) := Finset.range (w.length+1-j)

def windows (w : List Bool) (j : ℕ) := (positions w j).image (slice w j)

def Complete (w : List Bool) (k : ℕ) :=
  ∀ u : List Bool, u.length = k → u ∈ windows w k

def Distinct (w : List Bool) (k : ℕ) :=
  Set.InjOn (slice w k) ↑(positions w k)

def words (j : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin j → Bool)).image List.ofFn

@[simp] theorem mem_positions {w : List Bool} {j i : ℕ} :
    i ∈ positions w j ↔ i < w.length+1-j := Finset.mem_range

theorem mem_windows {w u : List Bool} {j : ℕ} :
    u ∈ windows w j ↔ ∃ i, i < w.length+1-j ∧ slice w j i = u := by simp [windows]

theorem length_slice (w : List Bool) {j i : ℕ} (hi : i < w.length+1-j) :
    (slice w j i).length = j := by simp [slice]; omega

theorem mem_words {u : List Bool} {j : ℕ} : u ∈ words j ↔ u.length = j := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    simp
  · rintro rfl
    exact Finset.mem_image.mpr ⟨u.get, Finset.mem_univ _, List.ofFn_get _⟩

@[simp] theorem card_words (j : ℕ) : (words j).card = 2^j := by
  simp [words, Finset.card_image_of_injective _ List.ofFn_injective]

theorem windows_subset (w : List Bool) (j : ℕ) : windows w j ⊆ words j := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_windows.mp hv
  exact mem_words.mpr (length_slice w hi)

theorem mem_blocks {w u : List Bool} :
    u ∈ blocks w ↔ u ∈ windows w u.length := by
  constructor
  · intro hu
    obtain ⟨⟨i,j⟩, h, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpair,hij⟩ := Finset.mem_filter.mp h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hpair
    have hp : i < w.length+1 := Finset.mem_range.mp hi
    have hq : j < w.length+1 := Finset.mem_range.mp hj
    change i ≤ j at hij
    have hl : ((w.drop i).take (j-i)).length = j-i := by simp; omega
    rw [hl]
    exact mem_windows.mpr ⟨i,by omega,rfl⟩
  · intro hu
    obtain ⟨i,hi,he⟩ := mem_windows.mp hu
    exact Finset.mem_image.mpr ⟨(i,i+u.length),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,by dsimp; omega⟩,
      by simpa [slice] using he⟩

theorem count_by_length (w : List Bool) :
    nblocks w = ∑ j ∈ Finset.range (w.length+1), (windows w j).card := by
  unfold nblocks
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.range (w.length+1)) (f := List.length) (by
    intro u hu
    obtain ⟨i, hi, _⟩ := mem_windows.mp (mem_blocks.mp hu)
    exact Finset.mem_range.mpr (by omega))]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h, rfl⟩
    exact mem_blocks.mp h
  · intro h
    have hl := mem_words.mp (windows_subset w j h)
    exact ⟨mem_blocks.mpr (hl ▸ h),hl⟩

def bound (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n+1), min (2^j) (n+1-j)

theorem windows_bound (w : List Bool) (j : ℕ) :
    (windows w j).card ≤ min (2^j) (w.length+1-j) := by
  apply le_min
  · simpa using Finset.card_le_card (windows_subset w j)
  · simpa [windows,positions] using Finset.card_image_le (s := positions w j) (f := slice w j)

theorem bound_iff (w : List Bool) : nblocks w = bound w.length ↔
    ∀ j ∈ Finset.range (w.length+1), (windows w j).card = min (2^j) (w.length+1-j) := by
  rw [count_by_length]
  exact Finset.sum_eq_sum_iff_of_le (fun j _ => windows_bound w j)

theorem count_le_bound (w : List Bool) : nblocks w ≤ bound w.length := by
  rw [count_by_length]
  exact Finset.sum_le_sum fun j _ => windows_bound w j

theorem complete_iff (w : List Bool) (j : ℕ) :
    Complete w j ↔ (windows w j).card = 2^j := by
  constructor
  · intro h
    have he : windows w j = words j := Finset.Subset.antisymm (windows_subset _ _) (fun u hu =>
      h u (mem_words.mp hu))
    rw [he,card_words]
  · intro h
    have he := Finset.eq_of_subset_of_card_le (windows_subset w j) (by rw [card_words,h])
    exact fun u hu => he ▸ mem_words.mpr hu

theorem distinct_iff (w : List Bool) (j : ℕ) :
    Distinct w j ↔ (windows w j).card = w.length+1-j := by
  simpa [Distinct,windows,positions] using
    (Finset.card_image_iff (s := positions w j) (f := slice w j)).symm

theorem complete_down {w : List Bool} {j k : ℕ} (h : Complete w k) (hj : j ≤ k) :
    Complete w j := by
  intro u hu
  let v := u ++ List.replicate (k-j) false
  have hv : v.length = k := by simp [v,hu]; omega
  obtain ⟨i,hi,he⟩ := mem_windows.mp (h v hv)
  refine mem_windows.mpr ⟨i,by omega,?_⟩
  have eq := congrArg (List.take j) he
  have hl : u.length ≤ k := hu ▸ hj
  simpa [slice,List.take_take,v,← hu,Nat.min_eq_left hl] using eq

theorem distinct_up {w : List Bool} {j k : ℕ} (h : Distinct w k) (hj : k ≤ j) :
    Distinct w j := by
  intro i hi i' hi' he
  have h₁ := mem_positions.mp hi
  have h₂ := mem_positions.mp hi'
  apply h (mem_positions.mpr (by omega)) (mem_positions.mpr (by omega))
  simpa [slice,List.take_take,Nat.min_eq_left hj] using congrArg (List.take k) he

theorem bound_of_complete_distinct {w : List Bool} {k : ℕ}
    (c : Complete w k) (d : Distinct w (k+1)) : nblocks w = bound w.length := by
  apply (bound_iff w).mpr
  intro j hj
  have ub := windows_bound w j
  by_cases h : j ≤ k
  · have hb := (complete_iff w j).mp (complete_down c h)
    omega
  · have hb := (distinct_iff w j).mp (distinct_up d (by omega))
    omega

theorem complete_of_bound {w : List Bool} {k : ℕ}
    (h : nblocks w = bound w.length) (hl : 2^k ≤ w.length+1-k) : Complete w k := by
  have hp : 0 < (2:ℕ)^k := by positivity
  apply (complete_iff w k).mpr
  simpa [Nat.min_eq_left hl] using (bound_iff w).mp h k (Finset.mem_range.mpr (by omega))

theorem distinct_of_bound {w : List Bool} {k : ℕ} (hk : k ≤ w.length)
    (h : nblocks w = bound w.length) (hu : w.length+1-k ≤ 2^k) : Distinct w k := by
  apply (distinct_iff w k).mpr
  simpa [Nat.min_eq_right hu] using (bound_iff w).mp h k (Finset.mem_range.mpr (by omega))

theorem maximum_of_bound {w : List Bool} (h : nblocks w = bound w.length) :
    maxBlocks w.length = bound w.length := by
  obtain ⟨_,hscore,hmax⟩ := A134466.scanner w.length
  have upper := count_le_bound (word w.length (a w.length))
  rw [A134466.length_word,←hscore] at upper
  have lower := (hmax (A134466.encode w) (A134466.encode_lt w)).1
  rw [A134466.word_encode,h] at lower
  exact upper.antisymm lower

end A134466Factors

namespace A134466Cycle

def window {E : ℕ} [NeZero E] (x : Fin E → Bool) (i : Fin E) (j : ℕ) : Fin j → Bool :=
  fun t => x ⟨(i.val+t.val)%E, Nat.mod_lt _ (NeZero.pos E)⟩

def advance {E : ℕ} [NeZero E] (i : Fin E) (j : ℕ) : Fin E :=
  ⟨(i.val+j)%E,Nat.mod_lt _ (NeZero.pos E)⟩

private theorem advance_zero {E} [NeZero E] (i : Fin E) : advance i 0 = i := by
  apply Fin.ext
  simp [advance,Nat.mod_eq_of_lt i.isLt]

private theorem advance_add {E} [NeZero E] (i : Fin E) (a b : ℕ) :
    advance (advance i a) b = advance i (a+b) := by
  apply Fin.ext
  simp [advance,Nat.mod_add_mod,Nat.add_assoc]

/-- Spell the binary circle from the first letters of a directed closed trail.
The input names the actual edges in walk order. The overlap condition includes
the closing pair because the edge positions are indexed modulo E. -/
theorem circle_of_closed_trail {E k : ℕ} [NeZero E]
    (edge : Fin E → Fin (k+1) → Bool)
    (overlap : ∀ i (t : Fin k), edge i t.succ = edge (advance i 1) t.castSucc)
    (spans : Function.Surjective (fun i (t : Fin k) => edge i t.castSucc))
    (simple : Function.Injective edge) :
    ∃ x : Fin E → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1)) := by
  let x : Fin E → Bool := fun i => edge i 0
  have letter (j : ℕ) (hj : j ≤ k) (i : Fin E) :
      edge i ⟨j,by omega⟩ = x (advance i j) := by
    induction j generalizing i with
    | zero => rw [advance_zero]; rfl
    | succ j ih =>
      let t : Fin k := ⟨j,by omega⟩
      have h := overlap i t
      change edge i ⟨j+1,by omega⟩ = edge (advance i 1) ⟨j,by omega⟩ at h
      rw [h,ih (by omega),advance_add,Nat.add_comm 1]
  have exact_window (i : Fin E) : window x i (k+1) = edge i := by
    funext t
    exact (letter t.val (by omega) i).symm
  refine ⟨x,?_,?_⟩
  · intro u
    obtain ⟨i,hi⟩ := spans u
    refine ⟨i,?_⟩
    funext t
    exact (letter t.val (by omega) i).symm.trans (congrFun hi t)
  · intro i j h
    apply simple
    rwa [← exact_window,← exact_window]

end A134466Cycle

/-!
Finite trail and binary de Bruijn graph lemmas adapted from the Lean proof of
A079559 by Michael Siebert (@xor2k), commit f91c5a65c449e9907b5e84e08b13209179cce6b7.
https://github.com/lefttosolve2/open-math-agents/blob/f91c5a65c449e9907b5e84e08b13209179cce6b7/proofs/oeis-a079559.lean

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0. See the accompanying
third-party LICENSE and NOTICE. This extract omits unrelated lemmas and
changes the namespace and visibility of the declarations.
-/

namespace A134466Upstream
open Finset
section Digraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Balanced (src dst : E → V) (S : Finset E) : Prop :=
  ∀ v : V, (S.filter (fun e => dst e = v)).card = (S.filter (fun e => src e = v)).card

def IsTrail (src dst : E → V) (L : List E) : Prop :=
  L.Nodup ∧ L.IsChain (fun e₁ e₂ => dst e₁ = src e₂)

def IsClosedTrail (src dst : E → V) (L : List E) : Prop :=
  IsTrail src dst L ∧ ∃ h : L ≠ [], dst (L.getLast h) = src (L.head h)

lemma trail_degree_balance (src dst : E → V) (L : List E) (hL : L ≠ [])
    (hch : L.IsChain (fun e₁ e₂ => dst e₁ = src e₂)) (v : V) :
    (L.filter (fun e => decide (dst e = v))).length + (if src (L.head hL) = v then 1 else 0) =
    (L.filter (fun e => decide (src e = v))).length + (if dst (L.getLast hL) = v then 1 else 0) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons e₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, List.filter_cons, List.filter_nil,
        List.length_nil]
      by_cases h1 : dst e₁ = v <;> by_cases h2 : src e₁ = v <;> simp [h1, h2]
    | cons e₂ rest' =>
      have hne : e₂ :: rest' ≠ [] := List.cons_ne_nil _ _
      have h12 : dst e₁ = src e₂ := List.isChain_cons_cons.mp hch |>.1
      have hch' : (e₂ :: rest').IsChain (fun a b => dst a = src b) := List.isChain_cons_cons.mp hch |>.2
      have hrec := ih hne hch'
      simp only [List.head_cons, List.getLast_cons hne, List.filter_cons] at hrec ⊢
      by_cases h1 : dst e₁ = v <;> by_cases h2 : src e₁ = v
      · simp [h1, h2, ← h12] at hrec ⊢; omega
      · simp [h1, h2, ← h12] at hrec ⊢; omega
      · simp [h1, h2, ← h12] at hrec ⊢; omega
      · simp [h1, h2, ← h12] at hrec ⊢; omega

lemma closedTrail_balanced (src dst : E → V) (C : List E)
    (hC : IsClosedTrail src dst C) : Balanced src dst C.toFinset := by
  rcases hC with ⟨⟨hnodup, hch⟩, hne, hcl⟩
  intro v
  have hbal := trail_degree_balance src dst C hne hch v
  rw [hcl] at hbal
  have hlen : (C.filter (fun e => dst e = v)).length = (C.filter (fun e => src e = v)).length := by
    omega
  have hcard : ∀ (p : E → Bool), (C.toFinset.filter (fun e => p e)).card = (C.filter p).length := by
    intro p
    rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnodup.filter p)]
  have h1 := hcard (fun e => decide (dst e = v))
  have h2 := hcard (fun e => decide (src e = v))
  simp only [decide_eq_true_eq] at h1 h2
  rw [h1, h2]
  exact hlen

lemma balanced_sdiff (src dst : E → V) {S : Finset E} {C : List E}
    (hS : Balanced src dst S) (hC : IsClosedTrail src dst C) (hsub : C.toFinset ⊆ S) :
    Balanced src dst (S \ C.toFinset) := by
  have hCb := closedTrail_balanced src dst C hC
  intro v
  have hdisj : ∀ (p : E → Prop) [DecidablePred p],
      ((S \ C.toFinset).filter p).card + (C.toFinset.filter p).card = (S.filter p).card := by
    intro p _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
    congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨he, _⟩, hp⟩ | ⟨he, hp⟩)
      · exact ⟨he, hp⟩
      · exact ⟨hsub he, hp⟩
    · rintro ⟨he, hp⟩
      by_cases hmem : e ∈ C.toFinset
      · exact Or.inr ⟨hmem, hp⟩
      · exact Or.inl ⟨⟨he, hmem⟩, hp⟩
  have h1 := hdisj (fun e => dst e = v)
  have h2 := hdisj (fun e => src e = v)
  have h3 := hS v
  have h4 := hCb v
  omega

/-- Extract a closed trail starting with `e₀` inside any balanced edge set `S` containing `e₀`. -/
lemma extract_closed_trail (src dst : E → V) (S : Finset E)
    (hS : Balanced src dst S) (e₀ : E) (he₀ : e₀ ∈ S) :
    ∃ C : List E, IsClosedTrail src dst C ∧ (∀ e ∈ C, e ∈ S) ∧ C.head? = some e₀ := by
  -- Strong induction on `n = S.card - P.length` starting from `P = [e₀]`
  suffices haux : ∀ n (P : List E), IsTrail src dst P → (∀ e ∈ P, e ∈ S) →
      P.head? = some e₀ → S.card - P.length ≤ n →
      ∃ C : List E, IsClosedTrail src dst C ∧ (∀ e ∈ C, e ∈ S) ∧ C.head? = some e₀ by
    exact haux S.card [e₀] ⟨List.nodup_singleton e₀, List.isChain_singleton e₀⟩
      (by simp [he₀]) rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro P ⟨hnodup, hch⟩ hsub hhead hle
    have hne : P ≠ [] := by intro h; simp [h] at hhead
    have hcard : P.toFinset.card = S.card := by
      have h1 : P.toFinset ⊆ S := fun e he => hsub e (List.mem_toFinset.mp he)
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hnodup] at h2 ⊢
      omega
    have hPeq : P.toFinset = S :=
      Finset.eq_of_subset_of_card_le (fun e he => hsub e (List.mem_toFinset.mp he)) (by omega)
    -- Since `P.toFinset = S`, `P` is balanced at every vertex, hence `dst P.getLast = src P.head`!
    have hcl : dst (P.getLast hne) = src (P.head hne) := by
      by_contra hneq
      have hbal := trail_degree_balance src dst P hne hch (dst (P.getLast hne))
      have h1 : src (P.head hne) ≠ dst (P.getLast hne) := Ne.symm hneq
      simp only [if_neg h1, ↓reduceIte] at hbal
      have hSbal := hS (dst (P.getLast hne))
      rw [← hPeq] at hSbal
      have hcard' : ∀ (p : E → Prop) [DecidablePred p],
          (P.toFinset.filter p).card = (P.filter (fun e => decide (p e))).length := by
        intro p _
        have hfeq : P.toFinset.filter p = (P.filter (fun e => decide (p e))).toFinset := by
          ext e; simp
        rw [hfeq, List.toFinset_card_of_nodup (hnodup.filter _)]
      have hc1 := hcard' (fun e => dst e = dst (P.getLast hne))
      have hc2 := hcard' (fun e => src e = dst (P.getLast hne))
      rw [hc1, hc2] at hSbal
      omega
    exact ⟨P, ⟨⟨hnodup, hch⟩, hne, hcl⟩, hsub, hhead⟩
  | succ n ih =>
    intro P ⟨hnodup, hch⟩ hsub hhead hle
    have hne : P ≠ [] := by intro h; simp [h] at hhead
    by_cases hcl : dst (P.getLast hne) = src (P.head hne)
    · exact ⟨P, ⟨⟨hnodup, hch⟩, hne, hcl⟩, hsub, hhead⟩
    · -- There is an unused edge in `S` leaving `u = dst (P.getLast hne)`!
      set u := dst (P.getLast hne)
      have hbal := trail_degree_balance src dst P hne hch u
      have hneq : src (P.head hne) ≠ u := Ne.symm hcl
      have hequ : dst (P.getLast hne) = u := rfl
      rw [if_neg hneq, if_pos hequ] at hbal
      have hcard' : ∀ (p : E → Prop) [DecidablePred p],
          (P.toFinset.filter p).card = (P.filter (fun e => decide (p e))).length := by
        intro p _
        have hfeq : P.toFinset.filter p = (P.filter (fun e => decide (p e))).toFinset := by
          ext e; simp
        rw [hfeq, List.toFinset_card_of_nodup (hnodup.filter _)]
      have hc1 := hcard' (fun e => dst e = u)
      have hc2 := hcard' (fun e => src e = u)
      have hsubF : P.toFinset ⊆ S := fun e he => hsub e (List.mem_toFinset.mp he)
      have hle_dst : (P.toFinset.filter (fun e => dst e = u)).card ≤
          (S.filter (fun e => dst e = u)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsubF)
      have hlt_src : (P.toFinset.filter (fun e => src e = u)).card <
          (S.filter (fun e => src e = u)).card := by
        rw [← hS u, hc2]; rw [hc1] at hle_dst; omega
      have hex : ∃ e' ∈ S, src e' = u ∧ e' ∉ P := by
        by_contra hall
        push_neg at hall
        have hsub' : S.filter (fun e => src e = u) ⊆ P.toFinset.filter (fun e => src e = u) := by
          intro e he
          simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
          exact ⟨hall e he.1 he.2, he.2⟩
        have := Finset.card_le_card hsub'
        omega
      rcases hex with ⟨e', he'S, he'src, he'nP⟩
      have hP'nodup : (P ++ [e']).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton e', fun a ha b hb => by
          simp at hb; subst hb; exact fun h => he'nP (h ▸ ha)⟩
      have hP'ch : (P ++ [e']).IsChain (fun a b => dst a = src b) := by
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton e', ?_⟩
        intro a ha b hb
        rw [List.getLast?_eq_some_getLast hne] at ha
        injection ha with ha; subst ha
        simp at hb; subst hb
        exact he'src.symm
      have hP'head : (P ++ [e']).head? = some e₀ := by
        cases P with
        | nil => exact absurd rfl hne
        | cons x xs => simpa using hhead
      have hP'sub : ∀ e ∈ P ++ [e'], e ∈ S := by
        intro e he; simp at he; rcases he with h | rfl; exact hsub e h; exact he'S
      have hP'le : S.card - (P ++ [e']).length ≤ n := by
        have hPlen : P.length < S.card := by
          have : P.toFinset ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsubF, fun h => by
            rw [← h] at he'S; exact he'nP (List.mem_toFinset.mp he'S)⟩
          have hlt := Finset.card_lt_card this
          rwa [List.toFinset_card_of_nodup hnodup] at hlt
        simp; omega
      exact ih (P ++ [e']) ⟨hP'nodup, hP'ch⟩ hP'sub hP'head hP'le

/-- Rotate a closed trail `T` so that it starts with a given edge `e ∈ T`. -/
lemma rotate_closed_trail (src dst : E → V) {T : List E}
    (hT : IsClosedTrail src dst T) {e : E} (he : e ∈ T) :
    ∃ T' : List E, IsClosedTrail src dst T' ∧ T'.head? = some e ∧
      T'.length = T.length ∧ (∀ x, x ∈ T' ↔ x ∈ T) := by
  rcases List.append_of_mem he with ⟨l₁, l₂, rfl⟩
  rcases hT with ⟨⟨hnodup, hch⟩, hne, hcl⟩
  set T' := (e :: l₂) ++ l₁
  have hmem : ∀ x, x ∈ T' ↔ x ∈ l₁ ++ e :: l₂ := by
    intro x; simp [T']; tauto
  have hlen : T'.length = (l₁ ++ e :: l₂).length := by simp [T']; omega
  have hhead : T'.head? = some e := rfl
  have hnodup' : T'.Nodup := by
    rw [List.nodup_append] at hnodup ⊢
    rcases hnodup with ⟨h1, h2, hd⟩
    exact ⟨h2, h1, fun a ha b hb h => hd b hb a ha h.symm⟩
  have hch_split := List.isChain_append.mp hch
  have hch1 : l₁.IsChain (fun a b => dst a = src b) := hch_split.1
  have hch2 : (e :: l₂).IsChain (fun a b => dst a = src b) := hch_split.2.1
  have hch_link := hch_split.2.2
  have hne2 : e :: l₂ ≠ [] := List.cons_ne_nil _ _
  have hT'ne : T' ≠ [] := List.append_ne_nil_of_left_ne_nil hne2 _
  have hch' : T'.IsChain (fun a b => dst a = src b) := by
    rw [List.isChain_append]
    refine ⟨hch2, hch1, ?_⟩
    intro a ha b hb
    cases l₁ with
    | nil => simp at hb
    | cons x xs =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hlast : (x :: xs ++ e :: l₂).getLast hne = (e :: l₂).getLast hne2 :=
        List.getLast_append_of_ne_nil _ hne2
      rw [List.getLast?_eq_some_getLast hne2] at ha
      injection ha with ha; subst ha
      rw [← hlast, hcl]
      rfl
  have hcl' : dst (T'.getLast hT'ne) = src (T'.head hT'ne) := by
    cases l₁ with
    | nil =>
      simpa [T'] using hcl
    | cons x xs =>
      have hne1 : x :: xs ≠ [] := List.cons_ne_nil _ _
      have hlast : T'.getLast hT'ne = (x :: xs).getLast hne1 :=
        List.getLast_append_of_ne_nil _ hne1
      rw [hlast]
      have hlink := hch_link ((x :: xs).getLast hne1)
        (Option.mem_def.mpr (List.getLast?_eq_some_getLast hne1)) e (Option.mem_def.mpr rfl)
      exact hlink
  exact ⟨T', ⟨⟨hnodup', hch'⟩, hT'ne, hcl'⟩, hhead, hlen, hmem⟩

/-- Splice two edge-disjoint closed trails `T` and `D` that share a vertex (`src e = src d`). -/
lemma splice_closed_trails (src dst : E → V) {T D : List E}
    (hT : IsClosedTrail src dst T) (hD : IsClosedTrail src dst D)
    (hdisj : ∀ x, x ∈ T → x ∉ D)
    {e : E} (he : e ∈ T) (hd : ∃ hDne : D ≠ [], src (D.head hDne) = src e) :
    ∃ T' : List E, IsClosedTrail src dst T' ∧
      T'.length = T.length + D.length ∧ (∀ x, x ∈ T' ↔ x ∈ T ∨ x ∈ D) := by
  rcases rotate_closed_trail src dst hT he with ⟨T₁, hT₁, hT₁head, hT₁len, hT₁mem⟩
  rcases hT₁ with ⟨⟨hn1, hch1⟩, hne1, hcl1⟩
  rcases hD with ⟨⟨hn2, hch2⟩, hne2, hcl2⟩
  rcases hd with ⟨_, hsrc⟩
  have hT₁_src : src (T₁.head hne1) = src e := by
    have : T₁.head hne1 = e := by
      rw [List.head?_eq_some_head hne1] at hT₁head; injection hT₁head
    rw [this]
  refine ⟨T₁ ++ D, ?_, by simp [hT₁len], fun x => by simp [hT₁mem]⟩
  have hnodup : (T₁ ++ D).Nodup := by
    rw [List.nodup_append]
    exact ⟨hn1, hn2, fun a ha b hb h => hdisj a ((hT₁mem a).mp ha) (h ▸ hb)⟩
  have hch : (T₁ ++ D).IsChain (fun a b => dst a = src b) := by
    rw [List.isChain_append]
    refine ⟨hch1, hch2, ?_⟩
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast hne1] at ha; injection ha with ha; subst ha
    rw [List.head?_eq_some_head hne2] at hb; injection hb with hb; subst hb
    rw [hcl1, hT₁_src, hsrc]
  have hne : T₁ ++ D ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hcl : dst ((T₁ ++ D).getLast hne) = src ((T₁ ++ D).head hne) := by
    rw [List.getLast_append_of_ne_nil _ hne2, hcl2, hsrc, ← hT₁_src,
        List.head_append_of_ne_nil hne1]
  exact ⟨⟨hnodup, hch⟩, hne, hcl⟩

/-- Eulerian cycle theorem for strongly connected balanced finite digraphs. -/
lemma exists_euler_cycle (src dst : E → V)
    (hBal : Balanced src dst Finset.univ)
    (hNonempty : Nonempty E)
    (hConn : ∀ u v : V, ∃ P : List E, P.IsChain (fun a b => dst a = src b) ∧
      (P = [] ∧ u = v ∨ ∃ h : P ≠ [], src (P.head h) = u ∧ dst (P.getLast h) = v)) :
    ∃ T : List E, IsClosedTrail src dst T ∧ ∀ e : E, e ∈ T := by
  -- Helper: strong induction on `(Finset.univ \ T.toFinset).card`
  suffices haux : ∀ n (T : List E), IsClosedTrail src dst T →
      (Finset.univ \ T.toFinset).card ≤ n →
      ∃ T' : List E, IsClosedTrail src dst T' ∧ ∀ e : E, e ∈ T' by
    rcases hNonempty with ⟨e₀⟩
    rcases extract_closed_trail src dst Finset.univ hBal e₀ (Finset.mem_univ e₀) with ⟨T₀, hT₀, _, _⟩
    exact haux (Fintype.card E) T₀ hT₀ (by
      calc (Finset.univ \ T₀.toFinset).card ≤ (Finset.univ : Finset E).card :=
            Finset.card_le_card Finset.sdiff_subset
        _ = Fintype.card E := Finset.card_univ)
  intro n
  induction n with
  | zero =>
    intro T hT hle
    have hemp : Finset.univ \ T.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨T, hT, fun e => ?_⟩
    by_contra hne
    have : e ∈ Finset.univ \ T.toFinset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simpa using hne⟩
    rw [hemp] at this
    exact Finset.notMem_empty e this
  | succ n ih =>
    intro T hT hle
    set S := Finset.univ \ T.toFinset
    by_cases hSemp : S = ∅
    · refine ⟨T, hT, fun e => ?_⟩
      by_contra hne
      have : e ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simpa using hne⟩
      rw [hSemp] at this
      exact Finset.notMem_empty e this
    · -- Find an edge `e₁ ∈ S` whose `src e₁` is `src e` for some `e ∈ T`!
      have hex_bridge : ∃ e₁ ∈ S, ∃ e ∈ T, src e₁ = src e := by
        rcases Finset.nonempty_iff_ne_empty.mpr hSemp with ⟨e_any, he_any⟩
        rcases hT.2 with ⟨hTne, _⟩
        set v₀ := src (T.head hTne)
        rcases hConn v₀ (src e_any) with ⟨P, hPch, hP⟩
        rcases hP with ⟨_, heqv⟩ | ⟨hPne, hPhead, hPlast⟩
        · exact ⟨e_any, he_any, T.head hTne, List.head_mem hTne, heqv.symm⟩
        · -- Walk along `P` from `v₀` (visited by `T`) to `src e_any`; either `src e_any` is visited by `T`
          -- or there is a first edge of `P` whose `src` is visited by `T` and which is NOT in `T`!
          by_cases hlast : ∃ e ∈ T, src e = src e_any
          · rcases hlast with ⟨e, heT, hsrc⟩
            exact ⟨e_any, he_any, e, heT, hsrc.symm⟩
          · -- Prove by induction on `P`: if `src P.head` is in `src '' T` and `dst P.getLast` is NOT in `src '' T`,
            -- then some edge `e₁ ∈ P` has `e₁ ∈ S` and `src e₁ ∈ src '' T`!
            have hTclosed_vert : ∀ e ∈ T, ∃ e' ∈ T, src e' = dst e := by
              intro e he
              rcases rotate_closed_trail src dst hT he with ⟨T₁, ⟨⟨_, hch1⟩, hne1, hcl1⟩, hhead1, _, hmem1⟩
              cases T₁ with
              | nil => exact absurd rfl hne1
              | cons a rest =>
                simp at hhead1; subst hhead1
                cases rest with
                | nil =>
                  exact ⟨a, he, hcl1.symm⟩
                | cons b bs =>
                  have hab : dst a = src b := (List.isChain_cons_cons.mp hch1).1
                  exact ⟨b, (hmem1 b).mp (by simp), hab.symm⟩
            have hwalk : ∀ (Q : List E) (hQne : Q ≠ []),
                Q.IsChain (fun a b => dst a = src b) →
                (∃ e ∈ T, src e = src (Q.head hQne)) →
                ¬ (∃ e ∈ T, src e = dst (Q.getLast hQne)) →
                ∃ e₁ ∈ S, ∃ e ∈ T, src e₁ = src e := by
              intro Q
              induction Q with
              | nil => intro h; exact absurd rfl h
              | cons q qs ihQ =>
                intro _ hQch hstart hnotend
                by_cases hqT : q ∈ T
                · rcases hTclosed_vert q hqT with ⟨e', he'T, hsrc'⟩
                  cases qs with
                  | nil =>
                    exact absurd ⟨e', he'T, hsrc'⟩ hnotend
                  | cons q₂ qs₂ =>
                    have hq12 : dst q = src q₂ := (List.isChain_cons_cons.mp hQch).1
                    exact ihQ (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hQch).2
                      ⟨e', he'T, hsrc'.trans hq12⟩ hnotend
                · rcases hstart with ⟨e, heT, hsrc⟩
                  exact ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, by simpa using hqT⟩,
                    e, heT, hsrc.symm⟩
            exact hwalk P hPne hPch
              ⟨T.head hTne, List.head_mem hTne, hPhead.symm⟩
              (by rwa [hPlast])
      rcases hex_bridge with ⟨e₁, he₁S, e, heT, hsrc⟩
      have hSbal : Balanced src dst S := balanced_sdiff src dst hBal hT (Finset.subset_univ _)
      rcases extract_closed_trail src dst S hSbal e₁ he₁S with ⟨D, hD, hDsub, hDhead⟩
      have hDne : D ≠ [] := hD.2.1
      have hDhead_eq : D.head hDne = e₁ := by
        rw [List.head?_eq_some_head hDne] at hDhead; injection hDhead
      have hdisj : ∀ x, x ∈ T → x ∉ D := by
        intro x hxT hxD
        have hxS := hDsub x hxD
        simp [S] at hxS
        exact hxS hxT
      rcases splice_closed_trails src dst hT hD hdisj heT ⟨hDne, by rw [hDhead_eq, hsrc]⟩ with
        ⟨T', hT', hT'len, hT'mem⟩
      have hlt : (Finset.univ \ T'.toFinset).card < S.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at hx ⊢
          intro hxT; exact hx ((hT'mem x).mpr (Or.inl hxT))
        · intro heq
          have he₁_in : e₁ ∈ Finset.univ \ T'.toFinset := by rw [heq]; exact he₁S
          simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at he₁_in
          exact he₁_in ((hT'mem e₁).mpr (Or.inr (hDhead_eq ▸ List.head_mem hDne)))
      exact ih T' hT' (by omega)

end Digraph

/-! ### De Bruijn graphs `G_m` and bit encoding -/

def toBits : (m : ℕ) → ℕ → List Bool
  | 0, _ => []
  | m + 1, n => toBits m (n / 2) ++ [n % 2 == 1]

lemma toBits_length (m n : ℕ) : (toBits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [toBits, ih]

lemma toBits_mod (m n : ℕ) : toBits m (n % 2 ^ m) = toBits m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [toBits]
    congr 1
    · have hdiv : n % 2 ^ (m + 1) / 2 = (n / 2) % 2 ^ m := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [hdiv, ih]
    · have hmod : n % 2 ^ (m + 1) % 2 = n % 2 := by
        have hdvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
        exact Nat.mod_mod_of_dvd n hdvd
      rw [hmod]

lemma toBits_succ_cons (m n : ℕ) :
    toBits (m + 1) n = (n / 2 ^ m % 2 == 1) :: toBits m (n % 2 ^ m) := by
  induction m generalizing n with
  | zero => simp [toBits]
  | succ m ih =>
    rw [toBits, ih (n / 2)]
    simp only [List.cons_append]
    congr 1
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
    · rw [toBits_mod, toBits_mod]
      rfl

lemma toBits_inj {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : toBits m a = toBits m b) : a = b := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    simp only [toBits] at h
    have h1 := List.append_inj_left' h (by simp [toBits_length])
    have h2 := List.append_inj_right' h (by simp [toBits_length])
    simp only [List.cons.injEq, and_true] at h2
    have hdiv : a / 2 = b / 2 := ih (by omega) (by omega) h1
    have hmod : a % 2 = b % 2 := by
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> simp [ha, hb] at h2 ⊢
    omega

lemma toBits_surj (m : ℕ) (u : List Bool) (hu : u.length = m) :
    ∃ n < 2 ^ m, toBits m n = u := by
  induction m generalizing u with
  | zero =>
    cases u with
    | nil => exact ⟨0, by decide, rfl⟩
    | cons _ _ => simp at hu
  | succ m ih =>
    cases u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton l b =>
      simp at hu
      rcases ih l hu with ⟨n, hn, hnl⟩
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      refine ⟨2 * n + if b then 1 else 0, ?_, ?_⟩
      · cases b <;> simp <;> omega
      · cases b
        · simp [toBits, hnl]
        · simp [toBits, hnl, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

def dbSrc (m : ℕ) (e : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨e.val / 2, by have := e.isLt; have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := (by ring); omega⟩

def dbDst (m : ℕ) (e : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨e.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))⟩

lemma db_balanced (m : ℕ) : Balanced (dbSrc m) (dbDst m) Finset.univ := by
  intro v
  have h1 : (Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbSrc m e = v)).card = 2 := by
    have hset : Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbSrc m e = v) =
        {⟨2 * v.val, by have := v.isLt; rw [pow_succ]; omega⟩,
         ⟨2 * v.val + 1, by have := v.isLt; rw [pow_succ]; omega⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, dbSrc, Fin.ext_iff]
      omega
    rw [hset, Finset.card_pair]
    intro h; injection h with h; omega
  have h2 : (Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbDst m e = v)).card = 2 := by
    have hset : Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbDst m e = v) =
        {⟨v.val, by have := v.isLt; rw [pow_succ]; omega⟩,
         ⟨v.val + 2 ^ m, by have := v.isLt; rw [pow_succ]; omega⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, dbDst, Fin.ext_iff]
      have hv := v.isLt
      have he := e.isLt
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      constructor
      · intro hm
        have hlt2 : e.val / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by linarith)
        have hdm := Nat.div_add_mod e.val (2 ^ m)
        have hq : e.val / 2 ^ m = 0 ∨ e.val / 2 ^ m = 1 := by
          revert hlt2; generalize e.val / 2 ^ m = q; intro hq; omega
        rcases hq with h0 | h1
        · left; rw [h0] at hdm; omega
        · right; rw [h1] at hdm; omega
      · rintro (h | h)
        · rw [h, Nat.mod_eq_of_lt hv]
        · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    rw [hset, Finset.card_pair]
    intro h; injection h with h
    have : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    omega
  rw [h1, h2]

lemma db_connected (m : ℕ) (u v : Fin (2 ^ m)) :
    ∃ P : List (Fin (2 ^ (m + 1))), P.IsChain (fun a b => dbDst m a = dbSrc m b) ∧
      (P = [] ∧ u = v ∨ ∃ h : P ≠ [], dbSrc m (P.head h) = u ∧ dbDst m (P.getLast h) = v) := by
  by_cases huv : u = v
  · exact ⟨[], List.isChain_nil, Or.inl ⟨rfl, huv⟩⟩
  · -- Shift in the `m` bits of `v` one by one starting from `u`!
    -- Build `step j` for `j = 0..m`: `val j = (u * 2^j + v / 2^(m - j)) % 2^m`.
    -- Actually easier: prove by induction on `k` that for any `u`, there is a path of length `k`
    -- from `u` to `(u * 2^k + r) % 2^m` for any `r < 2^k`!
    suffices hstep : ∀ k (u : Fin (2 ^ m)) (r : ℕ), r < 2 ^ k → 0 < k →
        ∃ P : List (Fin (2 ^ (m + 1))), P.IsChain (fun a b => dbDst m a = dbSrc m b) ∧
          ∃ h : P ≠ [], dbSrc m (P.head h) = u ∧
            (dbDst m (P.getLast h)).val = (u.val * 2 ^ k + r) % 2 ^ m by
      by_cases hm : m = 0
      · subst hm
        have hu := u.isLt; have hv := v.isLt
        exact absurd (Fin.ext (by simp at hu hv; omega)) huv
      · rcases hstep m u v.val v.isLt (by omega) with ⟨P, hPch, hPne, hPs, hPd⟩
        refine ⟨P, hPch, Or.inr ⟨hPne, hPs, Fin.ext ?_⟩⟩
        rw [hPd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro u r hr _
      cases k with
      | zero =>
        have hr2 : r < 2 := by simpa using hr
        let e : Fin (2 ^ (m + 1)) := ⟨2 * u.val + r, by have := u.isLt; rw [pow_succ]; omega⟩
        refine ⟨[e], List.isChain_singleton e, List.cons_ne_nil _ _, Fin.ext ?_, ?_⟩
        · change (2 * u.val + r) / 2 = u.val; omega
        · change (2 * u.val + r) % 2 ^ m = (u.val * 2 ^ 1 + r) % 2 ^ m
          congr 1; ring
      | succ k' =>
        have hq : r / 2 < 2 ^ (k' + 1) := by
          have h1 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
          omega
        rcases ih u (r / 2) hq (by omega) with ⟨P, hPch, hPne, hPs, hPd⟩
        set w := dbDst m (P.getLast hPne)
        let e : Fin (2 ^ (m + 1)) := ⟨2 * w.val + r % 2, by have := w.isLt; rw [pow_succ]; omega⟩
        refine ⟨P ++ [e], ?_, List.append_ne_nil_of_left_ne_nil hPne _, ?_, ?_⟩
        · rw [List.isChain_append]
          refine ⟨hPch, List.isChain_singleton e, fun a ha b hb => ?_⟩
          rw [List.getLast?_eq_some_getLast hPne] at ha; injection ha with ha; subst ha
          simp at hb; subst hb
          exact Fin.ext (by change w.val = (2 * w.val + r % 2) / 2; omega)
        · rw [List.head_append_of_ne_nil hPne]; exact hPs
        · rw [List.getLast_append_singleton]
          change (2 * w.val + r % 2) % 2 ^ m = (u.val * 2 ^ (k' + 2) + r) % 2 ^ m
          rw [hPd, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          congr 1
          have h1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
          have h2 : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
          calc 2 * (u.val * 2 ^ (k' + 1) + r / 2) + r % 2
              = u.val * (2 * 2 ^ (k' + 1)) + (2 * (r / 2) + r % 2) := by ring
            _ = u.val * 2 ^ (k' + 2) + r := by rw [← h1, ← h2]

/-- Every `G_m` (`m ≥ 1`) has a Hamiltonian closed trail (length `2^m`, visiting all `2^m` vertices). -/
lemma db_hamiltonian_cycle (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : List (Fin (2 ^ (m + 1))), IsClosedTrail (dbSrc m) (dbDst m) H ∧
      H.length = 2 ^ m ∧ ∀ v : Fin (2 ^ m), ∃ e ∈ H, dbSrc m e = v := by
  cases m with
  | zero => omega
  | succ m' =>
    -- Use Eulerian cycle of `G_{m'}` (edges = `Fin (2^(m'+1))` = vertices of `G_{m'+1}`!)
    have hneE : Nonempty (Fin (2 ^ (m' + 1))) := ⟨⟨0, by positivity⟩⟩
    rcases exists_euler_cycle (dbSrc m') (dbDst m') (db_balanced m') hneE (db_connected m') with
      ⟨C, ⟨⟨hCnodup, hCch⟩, hCne, hCcl⟩, hCall⟩
    have hClen : C.length = 2 ^ (m' + 1) := by
      have h1 : C.toFinset = Finset.univ := by
        ext e; simp [hCall e]
      have h2 := congrArg Finset.card h1
      rw [List.toFinset_card_of_nodup hCnodup, Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    -- Map consecutive pairs `(v_i, v_{i+1})` (cyclically) of `C` to edges of `G_{m'+1}`:
    -- edge `lift v₁ v₂ := 2 * v₁ + v₂ % 2` has `dbSrc (m'+1) = v₁` and `dbDst (m'+1) = v₂`
    -- whenever `dbDst m' v₁ = dbSrc m' v₂`!
    let liftEdge : Fin (2 ^ (m' + 1)) → Fin (2 ^ (m' + 1)) → Fin (2 ^ (m' + 2)) :=
      fun v₁ v₂ => ⟨2 * v₁.val + v₂.val % 2, by
        have := v₁.isLt; have hpow : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := (by ring); omega⟩
    have hlift_src : ∀ v₁ v₂, dbSrc (m' + 1) (liftEdge v₁ v₂) = v₁ := fun v₁ v₂ =>
      Fin.ext (by change (2 * v₁.val + v₂.val % 2) / 2 = v₁.val; omega)
    have hlift_dst : ∀ v₁ v₂, dbDst m' v₁ = dbSrc m' v₂ →
        dbDst (m' + 1) (liftEdge v₁ v₂) = v₂ := by
      intro v₁ v₂ hlink
      apply Fin.ext
      change (2 * v₁.val + v₂.val % 2) % 2 ^ (m' + 1) = v₂.val
      have h1 : v₁.val % 2 ^ m' = v₂.val / 2 := congrArg Fin.val hlink
      have hv2 := v₂.isLt
      have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
      have hdiv : (2 * v₁.val) % (2 * 2 ^ m') = 2 * (v₁.val % 2 ^ m') := Nat.mul_mod_mul_left 2 v₁.val (2 ^ m')
      have hlt : 2 * (v₁.val % 2 ^ m') + v₂.val % 2 < 2 ^ (m' + 1) := by omega
      have hmod1 : (2 * v₁.val) % 2 ^ (m' + 1) = 2 * (v₁.val % 2 ^ m') := by
        simpa [← hpow] using hdiv
      have hmod2 : (v₂.val % 2) % 2 ^ (m' + 1) = v₂.val % 2 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod, hmod1, hmod2, Nat.mod_eq_of_lt hlt]
      omega
    -- Build `H` of length `C.length` using `List.ofFn`!
    let H : List (Fin (2 ^ (m' + 2))) :=
      List.ofFn (fun i : Fin C.length =>
        liftEdge (C[i.val]) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hCne))))
    have hHlen : H.length = 2 ^ (m' + 1) := by simp [H, hClen]
    have hCpos : 0 < C.length := List.length_pos_of_ne_nil hCne
    have hHne : H ≠ [] := by
      intro h; have := congrArg List.length h; rw [hHlen] at this; simp at this
    have hClink : ∀ i : ℕ, (hi : i < C.length) →
        dbDst m' C[i] = dbSrc m' (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
      intro i hi
      by_cases hlast : i + 1 < C.length
      · have hidx : C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[i + 1]'hlast := by
          congr 1; exact Nat.mod_eq_of_lt hlast
        rw [hidx]
        exact List.isChain_iff_getElem.mp hCch i hlast
      · have hieq : i = C.length - 1 := by omega
        have hmod : (i + 1) % C.length = 0 := by
          rw [show i + 1 = C.length by omega, Nat.mod_self]
        have hidx0 : C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[0]'hCpos := by
          congr 1
        rw [hidx0]
        have h1 : C[i] = C.getLast hCne := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : C[0]'hCpos = C.head hCne := (List.head_eq_getElem hCne).symm
        rw [h1, h2]
        exact hCcl
    refine ⟨H, ⟨⟨?_, ?_⟩, hHne, ?_⟩, hHlen, ?_⟩
    · -- `H.Nodup` (since `dbSrc (m'+1) H[i] = C[i]` and `C.Nodup`!)
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hi' : i < C.length := by simpa [H] using hi
      have hj' : j < C.length := by simpa [H] using hj
      have hsrc := congrArg (dbSrc (m' + 1)) heq
      simp only [H, List.getElem_ofFn, hlift_src] at hsrc
      have hij := List.nodup_iff_injective_getElem.mp hCnodup
        (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hsrc
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    · -- `H.IsChain`
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i + 1 < C.length := by simpa [H] using hi
      simp only [H, List.getElem_ofFn]
      rw [hlift_dst _ _ (hClink i (by omega)), hlift_src]
      congr 1; exact Nat.mod_eq_of_lt hi'
    · -- Closed: `dbDst (H.getLast) = dbSrc (H.head)`
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simp only [H, List.length_ofFn, List.getElem_ofFn]
      rw [hlift_dst _ _ (hClink (C.length - 1) (by omega)), hlift_src]
      have hmod : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hCpos, Nat.mod_self]
      congr 1
    · -- Visits every vertex `v : Fin (2^(m'+1))`
      intro v
      have hvC := hCall v
      rcases List.getElem_of_mem hvC with ⟨i, hi, rfl⟩
      refine ⟨H[i]'(by simp [H, hi]), List.getElem_mem _, ?_⟩
      simp [H, hlift_src]

end A134466Upstream

namespace A134466Cycle

open A134466Upstream

/-- Read a fixed-width binary expansion as a function on positions. -/
private def letters {k} (n : Fin (2^k)) (i : Fin k) : Bool :=
  (toBits k n.val)[i.val]'(by rw [toBits_length]; exact i.isLt)

private theorem letters_injective (k : ℕ) : Function.Injective (@letters k) := by
  intro a b h
  apply Fin.ext
  apply toBits_inj a.isLt b.isLt
  apply List.ext_getElem (by simp only [toBits_length])
  intro i hi _
  exact congrFun h ⟨i,by simpa only [toBits_length] using hi⟩

private theorem letters_surjective (k : ℕ) : Function.Surjective (@letters k) := by
  intro u
  obtain ⟨n,hn,hbits⟩ := toBits_surj k (List.ofFn u) (List.length_ofFn)
  refine ⟨⟨n,hn⟩,?_⟩
  funext i
  simp [letters,hbits]

private theorem letters_src {k} (e : Fin (2^(k+1))) (t : Fin k) :
    letters e t.castSucc = letters (dbSrc k e) t := by
  unfold letters
  simp only [toBits,Fin.val_castSucc]
  rw [List.getElem_append_left (by simpa only [toBits_length] using t.isLt)]
  rfl

private theorem letters_dst {k} (e : Fin (2^(k+1))) (t : Fin k) :
    letters e t.succ = letters (dbDst k e) t := by
  unfold letters
  simp only [toBits_succ_cons k,Fin.val_succ,List.getElem_cons_succ]
  rfl

/-- A numbered closed trail in the binary de Bruijn graph gives an actual circle.
Its edges are the cyclic windows of width k+1, and the trail visits every k-word. -/
theorem circle_of_numbered_trail (k E : ℕ) [NeZero E]
    (H : List (Fin (2^(k+1)))) (hc : IsClosedTrail (dbSrc k) (dbDst k) H)
    (len : H.length = E) (spans : ∀ v, ∃ e ∈ H, dbSrc k e = v) :
    ∃ x : Fin E → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1)) := by
  let get : Fin E → Fin (2^(k+1)) := fun i => H.get (Fin.cast len.symm i)
  have links (i : Fin E) : dbDst k (get i) = dbSrc k (get (advance i 1)) := by
    by_cases hn : i.val+1 < E
    · have hn' : i.val+1 < H.length := by omega
      have hv : (advance i 1).val = i.val+1 := Nat.mod_eq_of_lt hn
      change dbDst k H[i.val] = dbSrc k H[(advance i 1).val]
      simpa only [hv] using List.isChain_iff_getElem.mp hc.1.2 i.val hn'
    · have hi := i.isLt
      have hEq : i.val+1 = E := by omega
      have hv : (advance i 1).val = 0 := by simp [advance,hEq]
      obtain ⟨h,close⟩ := hc.2
      rw [List.getLast_eq_getElem h,List.head_eq_getElem h] at close
      have hl : H.length-1 = i.val := by omega
      change dbDst k H[i.val] = dbSrc k H[(advance i 1).val]
      simpa only [hv,hl] using close
  apply circle_of_closed_trail (fun i => letters (get i))
  · intro i t
    rw [letters_dst,letters_src,links]
  · intro u
    obtain ⟨v,rfl⟩ := letters_surjective k u
    obtain ⟨e,hm,he⟩ := spans v
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
    refine ⟨Fin.cast len j,?_⟩
    funext t
    change letters (get (Fin.cast len j)) t.castSucc = letters v t
    rw [letters_src]
    have hget : get (Fin.cast len j) = e := hj
    rw [hget,he]
  · intro i j he
    have hv := letters_injective (k+1) he
    have hij := (List.nodup_iff_injective_get.mp hc.1.1) hv
    exact Fin.ext (congrArg (fun a : Fin H.length => a.val) hij)

theorem power_cycle (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : Fin (2^k) → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1)) := by
  obtain ⟨H,hc,hl,hs⟩ := db_hamiltonian_cycle k hk
  exact circle_of_numbered_trail k _ H hc hl hs

/-- Every binary k-word occurs exactly once on a classical de Bruijn circle. -/
theorem classical_cycle (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : Fin (2^k) → Bool, Function.Bijective (fun i => window x i k) := by
  obtain ⟨x,hs,_⟩ := power_cycle k hk
  exact ⟨x,(Fintype.bijective_iff_surjective_and_card _).2 ⟨hs,by simp⟩⟩

theorem upper_power_cycle (k : ℕ) :
    ∃ x : Fin (2^(k+1)) → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1)) := by
  obtain ⟨x,hi,hs⟩ := classical_cycle (k+1) (by omega)
  refine ⟨x,?_,hi⟩
  intro u
  obtain ⟨i,h⟩ := hs (Fin.lastCases false u)
  refine ⟨i,?_⟩
  funext j
  exact (congrFun h j.castSucc).trans (Fin.lastCases_castSucc ..)

end A134466Cycle

namespace A134466Linearize
open OMA.S_oeis_a134466 A134466Factors A134466Cycle

def line {E : ℕ} [NeZero E] (x : Fin E → Bool) (s : Fin E) (N : ℕ) : List Bool :=
  List.ofFn fun t : Fin N => x (advance s t.val)

@[simp] theorem length_line {E : ℕ} [NeZero E] (x : Fin E → Bool) (s : Fin E) (N : ℕ) :
    (line x s N).length = N := List.length_ofFn ..

theorem slice_line {E : ℕ} [NeZero E] (x : Fin E → Bool) (s : Fin E) {N j i : ℕ}
    (h : i+j ≤ N) :
    slice (line x s N) j i = List.ofFn (window x (advance s i) j) := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro t ht ht'
    simp only [slice, line, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      window, advance]
    congr 2
    simp [Nat.mod_add_mod, Nat.add_assoc]

theorem initial_line {E : ℕ} [NeZero E] (x : Fin E → Bool) (s : Fin E) {N j : ℕ}
    (h : j ≤ N) : (line x s N).take j = List.ofFn (window x s j) := by
  have he := slice_line x s (i := 0) (by simpa using h)
  have hs : advance s 0 = s := Fin.ext (by simp [advance,Nat.mod_eq_of_lt])
  simpa [slice,hs] using he

theorem advance_eq_add {E : ℕ} [NeZero E] (s t : Fin E) : advance s t.val = s+t := rfl

theorem covers {E k N : ℕ} [NeZero E] (x : Fin E → Bool) (s : Fin E)
    (h : Function.Surjective (fun i => window x i k)) (hn : E+k-1 ≤ N) :
    Complete (line x s N) k := by
  intro u hu
  let f : Fin k → Bool := fun i => u[i.val]'(by omega)
  have hf : List.ofFn f = u := by
    subst k
    exact List.ofFn_getElem
  obtain ⟨r,hr⟩ := h f
  change window x r k = f at hr
  let t : Fin E := r-s
  have ht : advance s t.val = r := by rw [advance_eq_add]; dsimp [t]; abel
  have hb := t.isLt
  exact mem_windows.mpr ⟨t.val,by rw [length_line]; omega,
    (slice_line x s (by omega)).trans (by rw [ht,hr,hf])⟩

theorem simple {E j N : ℕ} [NeZero E] (x : Fin E → Bool) (s : Fin E)
    (h : Function.Injective (fun i => window x i j)) (hn : N+1-j ≤ E) :
    Distinct (line x s N) j := by
  intro i hi i' hi' he
  have h₁ := mem_positions.mp hi
  have h₂ := mem_positions.mp hi'
  rw [length_line] at h₁ h₂
  rw [slice_line x s (by omega), slice_line x s (by omega)] at he
  have eq := h (List.ofFn_injective he)
  let t : Fin E := ⟨i,by omega⟩
  let t' : Fin E := ⟨i',by omega⟩
  change advance s t.val = advance s t'.val at eq
  simp only [advance_eq_add,add_left_cancel_iff] at eq
  exact congrArg Fin.val eq

theorem prepend_complete {w : List Bool} {k : ℕ} (hc : Complete w k) (b : Bool) :
    Complete (b::w) k := by
  intro u hu
  obtain ⟨i,hi,he⟩ := mem_windows.mp (hc u hu)
  exact mem_windows.mpr ⟨i+1,by rw [List.length_cons]; omega,
    by simpa [slice] using he⟩

theorem prepend_distinct {w : List Bool} {j : ℕ} (hj : j ≤ w.length+1)
    (hd : Distinct w j) (b : Bool) (fresh : (b::w).take j ∉ windows w j) :
    Distinct (b::w) j := by
  intro i hi i' hi' he
  have h₁ := mem_positions.mp hi
  have h₂ := mem_positions.mp hi'
  rw [List.length_cons] at h₁ h₂
  have ne (a : ℕ) (ha : a+1 < w.length+1+1-j)
      (eq : (b::w).take j = slice w j a) : False :=
    fresh (mem_windows.mpr ⟨a,by omega,eq.symm⟩)
  cases i with
  | zero =>
    cases i' with
    | zero => rfl
    | succ i' => exact (ne _ h₂ (by simpa [slice] using he)).elim
  | succ i =>
    cases i' with
    | zero => exact (ne _ h₁ (by simpa [slice] using he.symm)).elim
    | succ i' =>
      apply congrArg Nat.succ
      apply hd (mem_positions.mpr (by omega)) (mem_positions.mpr (by omega))
      simpa [slice] using he

theorem prefixed {E k : ℕ} [NeZero E] (x : Fin E → Bool)
    (hc : Function.Surjective (fun i => window x i k))
    (hd : Function.Injective (fun i => window x i (k+1))) :
    ∃ w : List Bool, w.length = E+k ∧ w.take (k+1) = List.replicate (k+1) false ∧
      Complete w k ∧ Distinct w (k+1) := by
  have ep := NeZero.pos E
  by_cases loop : ∃ s : Fin E, window x s (k+1) = fun _ => false
  · obtain ⟨s,hs⟩ := loop
    refine ⟨line x s (E+k), length_line .., ?_, covers x s hc (by omega),
      simple x s hd (by omega)⟩
    rw [initial_line x s (by omega),hs,List.ofFn_const]
  · obtain ⟨s,hs⟩ := hc (fun _ => false)
    change window x s k = (fun _ => false) at hs
    let w := line x s (E+k-1)
    have lw : w.length = E+k-1 := length_line ..
    have zero : (false::w).take (k+1) = List.replicate (k+1) false := by
      rw [List.take_succ_cons,List.replicate_succ]
      congr 1
      rw [initial_line x s (by omega),hs,List.ofFn_const]
    refine ⟨false::w,by rw [List.length_cons,lw]; omega,zero,
      prepend_complete (covers x s hc le_rfl) _,?_⟩
    apply prepend_distinct (by simp only [length_line]; omega) (simple x s hd (by omega))
    intro h
    obtain ⟨i, hi, he⟩ := mem_windows.mp h
    rw [lw] at hi
    rw [zero,←List.ofFn_const] at he
    have he' := (slice_line x s (show i+(k+1) ≤ E+k-1 by omega)).symm.trans he
    exact loop ⟨advance s i,List.ofFn_injective he'⟩

theorem max_power (k : ℕ) (hk : 1 ≤ k) : maxBlocks (2^k+k) = bound (2^k+k) := by
  obtain ⟨x,hc,hd⟩ := power_cycle k hk
  obtain ⟨w,hl,_,wc,wd⟩ := prefixed x hc hd
  simpa [hl] using maximum_of_bound (bound_of_complete_distinct wc wd)

theorem max_before_power (k : ℕ) (hk : 1 ≤ k) :
    maxBlocks (2^k+k-1) = bound (2^k+k-1) := by
  obtain ⟨x,hc⟩ := classical_cycle k hk
  let s : Fin (2^k) := 0
  have wc := covers x s hc.surjective (N := 2^k+k-1) le_rfl
  have ep : 0 < (2:ℕ)^k := by positivity
  have wd := simple x s hc.injective (N := 2^k+k-1) (by omega)
  simpa using maximum_of_bound (bound_of_complete_distinct wc (distinct_up wd (by omega)))

end A134466Linearize

namespace A134466PrefixBoundary

open OMA.S_oeis_a134466 A134466 A134466Factors

private theorem slice_cons_succ (a : Bool) (s : List Bool) (k i : ℕ) :
    slice (a::s) k (i+1) = slice s k i := by simp [slice]

private theorem take_slice (s : List Bool) (k i : ℕ) :
    (slice s (k+1) i).take k = slice s k i := by simp [slice,List.take_take]

private theorem drop_slice (s : List Bool) (k i : ℕ) :
    (slice s (k+1) i).drop 1 = slice s k (i+1) := by
  simp only [slice,List.drop_take,List.drop_drop,Nat.add_sub_cancel]

private theorem same_front (k : ℕ) (tail : List Bool) :
    slice (false :: (List.replicate k false ++ tail)) k 0 =
      slice (List.replicate k false ++ tail) k 0 := by
  change ((false::List.replicate k false) ++ tail).take k = (List.replicate k false ++ tail).take k
  rw [← List.replicate_succ]
  simp [List.take_append,List.take_replicate]

private theorem complete_prefix {s : List Bool} {k : ℕ}
    (z : slice (false::s) k 0 = slice s k 0) (hlen : k ≤ s.length) :
    Complete (false::s) k ↔ Complete s k := by
  constructor
  · intro h u hu
    obtain ⟨i,hi,he⟩ := mem_windows.mp (h u hu)
    cases i with
    | zero => exact mem_windows.mpr ⟨0,by omega,z.symm.trans he⟩
    | succ i =>
      simp only [List.length_cons] at hi
      exact mem_windows.mpr ⟨i,by omega,(slice_cons_succ false s k i).symm.trans he⟩
  · intro h u hu
    obtain ⟨i,hi,he⟩ := mem_windows.mp (h u hu)
    exact mem_windows.mpr ⟨i+1,by simp only [List.length_cons];omega,(slice_cons_succ false s k i).trans he⟩

private theorem prefix_distinct {s : List Bool} {k : ℕ}
    (z : slice (false::s) k 0 = slice s k 0) (d : Distinct s k) :
    Distinct (false::s) (k+1) := by
  have no (j : ℕ) (hj : j < s.length-k)
      (eq : slice (false::s) (k+1) 0 = slice (false::s) (k+1) (j+1)) : False := by
    have a := congrArg (List.take k) eq
    rw [take_slice,take_slice,z,slice_cons_succ] at a
    have b := congrArg (List.drop 1) eq
    rw [drop_slice,drop_slice,slice_cons_succ,slice_cons_succ] at b
    have same := d (mem_positions.mpr (show j < s.length+1-k by omega))
      (mem_positions.mpr (show j+1 < s.length+1-k by omega)) (a.symm.trans b)
    omega
  intro i hi j hj eq
  change i ∈ positions (false::s) (k+1) at hi
  change j ∈ positions (false::s) (k+1) at hj
  simp only [mem_positions,List.length_cons] at hi hj
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (no j (by omega) eq).elim
  | succ i =>
    cases j with
    | zero => exact (no i (by omega) eq.symm).elim
    | succ j =>
      apply congrArg Nat.succ
      have dd := distinct_up d (Nat.le_succ k)
      apply dd (mem_positions.mpr (by omega)) (mem_positions.mpr (by omega))
      simpa only [slice_cons_succ] using eq

private theorem prefix_bound_iff (k : ℕ) (tail : List Bool) (s : List Bool)
    (hs : s = List.replicate k false ++ tail) (hlen : s.length+1 = 2^k+k) :
    nblocks (false::s) = bound (false::s).length ↔ nblocks s = bound s.length := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have z : slice (false::s) k 0 = slice s k 0 := by rw [hs]; exact same_front k tail
  have hc := complete_prefix z (by omega)
  constructor
  · intro h
    have c := hc.mp (complete_of_bound h (by simp only [List.length_cons];omega))
    have d : Distinct s k := (distinct_iff s k).mpr (by rw [(complete_iff s k).mp c];omega)
    exact bound_of_complete_distinct c (distinct_up d (Nat.le_succ k))
  · intro h
    have c := hc.mpr (complete_of_bound h (by omega))
    have d := distinct_of_bound (k:=k) (by omega) h (by omega)
    exact bound_of_complete_distinct c (prefix_distinct z d)

theorem h2_of_power
    (hNew : ∀ k : ℕ, 1≤k → maxBlocks (2^k+k)=bound (2^k+k))
    (hOld : ∀ k : ℕ, 1≤k → maxBlocks (2^k+k-1)=bound (2^k+k-1)) : H2 := by
  intro k hk b hb
  let N := 2^k+k
  let q := 2^k-1
  let s := word (N-1) b
  let tail := word q b
  have hp : 0 < (2:ℕ)^k := by positivity
  have hN : N = 2^k+k := rfl
  have hq : q = 2^k-1 := rfl
  have hs : s = List.replicate k false ++ tail := by
    dsimp only [s,tail]
    rw [show N-1=q+k by omega]
    exact word_prepend_zeros q k b hb
  have hword : word N b = false::s := by
    have eq := word_prepend_zeros q (k+1) b hb
    rw [show q+(k+1)=N by omega,List.replicate_succ,List.cons_append,←hs] at eq
    exact eq
  have hnew : maxBlocks N=bound N := hNew k hk
  have hold : maxBlocks (N-1) = bound (N-1) := hOld k hk
  have len : s.length = N-1 := length_word _ _
  change nblocks (word N b) = maxBlocks N ↔ nblocks s = maxBlocks (N-1)
  rw [hnew,hold,hword]
  have main := prefix_bound_iff k tail s hs (by omega)
  simpa only [List.length_cons,len,show N-1+1=N by omega] using main

end A134466PrefixBoundary

namespace A134466Equality
open OMA.S_oeis_a134466 A134466 A134466Factors A134466Cycle A134466Linearize

/-- The unconditionally verified boundary transfer for every power of two. -/
theorem shift : A134466.H2 := A134466PrefixBoundary.h2_of_power max_power max_before_power

theorem small_witness {E k : ℕ} [NeZero E] (x : Fin E → Bool)
    (hc : Function.Surjective (fun i => window x i k))
    (hd : Function.Injective (fun i => window x i (k+1))) :
    ∃ b < 2^(E-1), nblocks (word (E+k) b) = maxBlocks (E+k) := by
  obtain ⟨w,hl,hz,c,d⟩ := prefixed x hc hd
  have hb := bound_of_complete_distinct c d
  have hm := maximum_of_bound hb
  have hw : w = List.replicate (k+1) false ++ w.drop (k+1) := by
    rw [←hz,List.take_append_drop]
  have he : encode w = encode (w.drop (k+1)) := by
    conv_lhs => rw [hw,encode_zeros]
  have small := encode_lt (w.drop (k+1))
  rw [List.length_drop,hl,show E+k-(k+1)=E-1 by omega,←he] at small
  exact ⟨encode w,small,by rw [←hl,word_encode,hb,hm]⟩

/-- Hasler's predicted repetitions all occur, at every k ≥ 1. -/
theorem all_jumps (k : ℕ) (hk : 1 ≤ k) : a (2^k+k) = a (2^k+k-1) := by
  obtain ⟨x,hc,hd⟩ := power_cycle k hk
  obtain ⟨b,hb,hbest⟩ := small_witness x hc hd
  let n := 2^k+k
  let M := 2^(2^k-1)
  have small : M ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
  have wide : 2^(n-1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  have hn := scanner n
  have hp := scanner (n-1)
  have best_old := (shift k hk b hb).mp hbest
  have hb' : b < M := hb
  have new_small : a n < M := ((hn.2.2 _ ((hb'.trans_le small).trans_le wide)).2 hbest).trans_lt hb'
  have old_small : a (n-1) < M := ((hp.2.2 _ (hb'.trans_le small)).2 best_old).trans_lt hb'
  have from_old := (shift k hk (a (n-1)) old_small).mpr hp.2.1.symm
  have from_new := (shift k hk (a n) new_small).mp hn.2.1.symm
  exact Nat.le_antisymm ((hn.2.2 _ (hp.1.trans_le wide)).2 from_old)
    ((hp.2.2 _ (new_small.trans_le small)).2 from_new)

theorem no_long_prefix {w : List Bool} {k : ℕ} (d : Distinct w (k+1)) (s : List Bool) :
    w ≠ List.replicate (k+2) false ++ s := by
  rintro rfl
  have hlen : (List.replicate (k+2) false ++ s).length = k+2+s.length := by simp
  have he (i : ℕ) (hi : i ≤ 1) :
      slice (List.replicate (k+2) false ++ s) (k+1) i = List.replicate (k+1) false := by
    apply List.ext_getElem
    · rw [length_slice _ (by omega : i < (List.replicate (k+2) false ++ s).length+1-(k+1))]
      simp
    · intro t ht ht'
      have htbound : t < k+1 := by simpa using ht'
      simp only [slice, List.getElem_take,List.getElem_drop]
      rw [List.getElem_append_left (by simp; omega)]
      simp
  have eq := d (mem_positions.mpr (by omega : 0 < (List.replicate (k+2) false ++ s).length+1-(k+1)))
    (mem_positions.mpr (by omega : 1 < (List.replicate (k+2) false ++ s).length+1-(k+1)))
    ((he 0 (by omega)).trans (he 1 (by omega)).symm)
  omega

def IntermediateCycles : Prop := ∀ k E, 1 ≤ k → 2^k < E → E < 2^(k+1) →
  ∃ x : Fin E → Bool, ∀ hE : 0 < E, letI : NeZero E := ⟨by omega⟩
    Function.Surjective (fun i => window x i k) ∧ Function.Injective (fun i => window x i (k+1))

private theorem at_endpoint (k E m : ℕ) [NeZero E] [NeZero m] (he : E = m)
    (h : ∃ x : Fin m → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1))) :
    ∃ x : Fin E → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1)) := by
  subst E
  exact h

theorem prefix_from_cycles (cycles : IntermediateCycles) : A134466.H1 := by
  intro n k hn lo hi
  by_cases hk : k=0
  · subst k
    have he : n=2 := by norm_num at lo hi; omega
    subst n
    constructor
    · exact ⟨1,by decide,by decide +kernel⟩
    · intro b hb
      have he : b=0 := by norm_num at hb; omega
      subst b
      decide +kernel
  let E := n-k
  have hk' : 1 ≤ k := by omega
  have lo' : 2^k ≤ E := by dsimp [E]; omega
  have hi' : E ≤ 2^(k+1) := by dsimp [E]; omega
  have hk2 : 2 ≤ 2^k := Nat.le_of_lt_succ (by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hk'
    simpa using Nat.lt_succ_of_le this)
  have ep : 0 < E := by omega
  let _ : NeZero E := ⟨by omega⟩
  have exists_cycle : ∃ x : Fin E → Bool, Function.Surjective (fun i => window x i k) ∧
      Function.Injective (fun i => window x i (k+1)) := by
    rcases eq_or_lt_of_le lo' with he|he
    · exact at_endpoint k E _ he.symm (power_cycle k hk')
    rcases eq_or_lt_of_le hi' with htop|htop
    · exact at_endpoint k E _ htop (upper_power_cycle k)
    obtain ⟨x,hx⟩ := cycles k E hk' he htop
    exact ⟨x,hx ep⟩
  obtain ⟨x,hc,hd⟩ := exists_cycle
  have en : E+k = n := by dsimp [E]; omega
  obtain ⟨b,hb,hm⟩ := small_witness x hc hd
  refine ⟨⟨b,hb,en ▸ hm⟩,?_⟩
  intro b hb
  have hwidth : n-k-2 + (k+2) = n := by omega
  have powmono : 2^(n-k-2) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have ub := ((scanner n).2.2 b (hb.trans_le powmono)).1
  by_contra he
  have hbest : nblocks (word n b) = maxBlocks n := by omega
  obtain ⟨u,hlen,_,c,d⟩ := prefixed x hc hd
  have hu := maximum_of_bound (bound_of_complete_distinct c d)
  rw [hlen,en] at hu
  have wlen := A134466.length_word n b
  have d' := distinct_of_bound (w := word n b) (k := k+1) (by omega)
    (by rw [wlen,hbest,hu]) (by rw [wlen]; omega)
  have hw := word_prepend_zeros (n-k-2) (k+2) b hb
  rw [hwidth] at hw
  exact no_long_prefix d' _ hw

theorem criterion : IntermediateCycles → type_of% @OMA.S_oeis_a134466.main :=
  fun h => A134466.main (prefix_from_cycles h) shift

end A134466Equality
