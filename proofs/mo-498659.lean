import OMAStatements.S_mo_498659
import Mathlib

/-!
# The emitter of an optimal ternary-grid cover

Original question by Marco Ripà: https://mathoverflow.net/questions/498659.
New proof of the emitter restriction and formalization by Venkat-RJ. The
previously published capacity theorem and its Lean author are credited below.
-/

/-!
# Hypercubic capacity for unrestricted real polygonal chains

The capacity results below are by Aldo Roberto Pessolano and Marco Ripà,
Theorem 2.9 of https://arxiv.org/html/2611.28108v1#S2.SS2.
Lean sources by Aldo Roberto Pessolano from the technical supplement
https://doi.org/10.5281/zenodo.24145830, geometry_kernel_sources_v1_2.zip.

For Lean 4.33.1 two simplifier names were updated and one heartbeat
setting was scoped to its original theorem. Modules were combined.
The original license follows.

MIT License

Copyright (c) 2026 Aldo Roberto Pessolano

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
Finite sets below are the grid points visited by individual segments or blocks.
No geometric capacity or search result is introduced as an axiom.
-/
namespace Ripa

variable {α : Type*} [DecidableEq α]

/-- Points belonging to the chosen block but to none of the other blocks. -/
def privatePoints (selected rest : Finset α) : Finset α := selected \ rest

/-- Exact accounting after removing a block, including all nonlocal overlaps. -/
theorem card_private_add_rest (selected rest : Finset α) :
    (privatePoints selected rest).card + rest.card = (selected ∪ rest).card := by
  have hi := Finset.card_union_add_card_inter selected rest
  have hd := Finset.card_sdiff_add_card_inter selected rest
  unfold privatePoints
  omega

/-- Removing a block: a lower bound on the whole and upper bound on the rest
give a necessary lower bound on the block's globally private points. -/
theorem private_card_lower_bound (selected rest : Finset α) (target bound : ℕ)
    (htarget : target ≤ (selected ∪ rest).card) (hrest : rest.card ≤ bound) :
    target ≤ (privatePoints selected rest).card + bound := by
  have h := card_private_add_rest selected rest
  omega

/-- This is the pruning inequality with two complementary chains. -/
theorem private_card_lower_bound_two (selected left right : Finset α)
    (target leftBound rightBound : ℕ)
    (htarget : target ≤ (selected ∪ (left ∪ right)).card)
    (hl : left.card ≤ leftBound) (hr : right.card ≤ rightBound) :
    target ≤ (privatePoints selected (left ∪ right)).card + leftBound + rightBound := by
  have hu := Finset.card_union_le left right
  have h := private_card_lower_bound selected (left ∪ right) target
    (leftBound + rightBound) htarget (by omega)
  omega

/-- Future segments can only remove points from the currently private set. -/
theorem privatePoints_antitone_rest (selected oldRest newRest : Finset α)
    (h : oldRest ⊆ newRest) :
    privatePoints selected newRest ⊆ privatePoints selected oldRest := by
  intro x hx
  simp only [privatePoints, Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1, fun hold => hx.2 (h hold)⟩

/-- Justification for rejecting a partial path before all its future segments
are known. The conclusion holds for every completion, not a sampled one. -/
theorem safe_private_pruning (selected oldRest newRest : Finset α) (needed : ℕ)
    (h : oldRest ⊆ newRest)
    (hsmall : (privatePoints selected oldRest).card < needed) :
    ¬ needed ≤ (privatePoints selected newRest).card := by
  have hc := Finset.card_le_card (privatePoints_antitone_rest selected oldRest newRest h)
  omega

/-- Tightness of the sum of two capacity bounds forces disjointness and
individual tightness. This is the key combinatorial step at every even cut. -/
theorem tight_union_forces_disjoint (left right : Finset α) (a b : ℕ)
    (hl : left.card ≤ a) (hr : right.card ≤ b)
    (ht : a + b ≤ (left ∪ right).card) :
    left.card = a ∧ right.card = b ∧ Disjoint left right ∧
      (left ∪ right).card = a + b := by
  have hi := Finset.card_union_add_card_inter left right
  have hz : (left ∩ right).card = 0 := by omega
  have hd : Disjoint left right := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    exact hz
  exact ⟨by omega, by omega, hd, by omega⟩

end Ripa

/-!
The exact-pair reduction is a theorem about arbitrary finite sets. Geometric
minimality enters ONLY through the explicitly stated proper-even-cut bounds.
For the manuscript take d = 2*M - 1, where M is the second-largest side.
-/
namespace Ripa
variable {α : Type*} [DecidableEq α]

/-- Union of the point sets of segments indexed a,...,b-1. -/
def block (A : ℕ → Finset α) (a b : ℕ) : Finset α :=
  (Finset.Ico a b).biUnion A

theorem block_split (A : ℕ → Finset α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    block A a c = block A a b ∪ block A b c := by
  unfold block
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.union_biUnion]

theorem block_mono (A : ℕ → Finset α) {a b c d : ℕ}
    (hac : a ≤ c) (hdb : d ≤ b) : block A c d ⊆ block A a b := by
  intro x hx
  simp only [block, Finset.mem_biUnion, Finset.mem_Ico] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, ⟨by omega, by omega⟩, hxi⟩

/-- What minimality supplies at proper even cuts; it is an assumption here,
not an axiom or a formalized geometric theorem. -/
def EvenCutBounds (A : ℕ → Finset α) (d t : ℕ) : Prop :=
  ∀ j, 0 < j → j < t →
    (block A 0 (2*j)).card ≤ d*j + 1 ∧
    (block A (2*j) (2*t)).card ≤ d*(t-j) + 1

/-- Every proper even cut is disjoint and saturates both capacities. -/
theorem even_cut_saturation (A : ℕ → Finset α) (d t j : ℕ)
    (hb : EvenCutBounds A d t)
    (hc : d*t + 1 < (block A 0 (2*t)).card)
    (hj0 : 0 < j) (hjt : j < t) :
    (block A 0 (2*j)).card = d*j + 1 ∧
    (block A (2*j) (2*t)).card = d*(t-j) + 1 ∧
    Disjoint (block A 0 (2*j)) (block A (2*j) (2*t)) ∧
    (block A 0 (2*t)).card = d*t + 2 := by
  have hs := block_split A (a:=0) (b:=2*j) (c:=2*t) (by omega) (by omega)
  have harith : d*j + 1 + (d*(t-j) + 1) = d*t + 2 := by
    calc
      _ = d*(j+(t-j)) + 2 := by ring
      _ = _ := by rw [Nat.add_sub_of_le (Nat.le_of_lt hjt)]
  obtain ⟨hl, hr⟩ := hb j hj0 hjt
  have htarget : d*j + 1 + (d*(t-j) + 1) ≤
      (block A 0 (2*j) ∪ block A (2*j) (2*t)).card := by
    rw [← hs, harith]
    omega
  obtain ⟨hl', hr', hd, hu⟩ := tight_union_forces_disjoint
    (block A 0 (2*j)) (block A (2*j) (2*t)) (d*j+1) (d*(t-j)+1) hl hr htarget
  exact ⟨hl', hr', hd, by rw [hs, hu, harith]⟩

/-- Any two distinct consecutive pairs of the hypothetical minimum
counterexample have disjoint point sets, in every dimension. -/
theorem consecutive_pairs_disjoint (A : ℕ → Finset α) (d t : ℕ)
    (hb : EvenCutBounds A d t)
    (hc : d*t + 1 < (block A 0 (2*t)).card)
    (i j : ℕ) (hi : i < t) (hj : j < t) (hne : i ≠ j) :
    Disjoint (block A (2*i) (2*(i+1))) (block A (2*j) (2*(j+1))) := by
  have ordered : ∀ i j : ℕ, i < j → j < t →
      Disjoint (block A (2*i) (2*(i+1))) (block A (2*j) (2*(j+1))) := by
    intro i j hij hjt
    have cut := (even_cut_saturation A d t j hb hc (by omega) hjt).2.2.1
    exact cut.mono (block_mono A (by omega) (by omega))
      (block_mono A (by omega) (by omega))
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ordered i j hij hj
  · exact (ordered j i hji hi).symm

/-- Both end pairs have d+1 points. -/
theorem end_pair_sizes (A : ℕ → Finset α) (d t : ℕ) (ht : 2 ≤ t)
    (hb : EvenCutBounds A d t)
    (hc : d*t + 1 < (block A 0 (2*t)).card) :
    (block A 0 2).card = d+1 ∧ (block A (2*(t-1)) (2*t)).card = d+1 := by
  have first := (even_cut_saturation A d t 1 hb hc (by omega) (by omega)).1
  have last := (even_cut_saturation A d t (t-1) hb hc (by omega) (by omega)).2.1
  have hsub : t-(t-1) = 1 := by omega
  simpa [hsub] using And.intro first last

/-- Each interior pair has exactly d points, the difference of consecutive
saturated even-prefix capacities. -/
theorem interior_pair_size (A : ℕ → Finset α) (d t i : ℕ)
    (hb : EvenCutBounds A d t)
    (hc : d*t + 1 < (block A 0 (2*t)).card)
    (hi0 : 0 < i) (hit : i+1 < t) :
    (block A (2*i) (2*(i+1))).card = d := by
  have cut := even_cut_saturation A d t i hb hc hi0 (by omega)
  have next := even_cut_saturation A d t (i+1) hb hc (by omega) hit
  have hd : Disjoint (block A 0 (2*i)) (block A (2*i) (2*(i+1))) :=
    cut.2.2.1.mono_right (block_mono A (by omega) (by omega))
  have hs := block_split A (a:=0) (b:=2*i) (c:=2*(i+1)) (by omega) (by omega)
  have hsum := Finset.card_union_of_disjoint hd
  rw [← hs, next.1, cut.1] at hsum
  have harith : d*(i+1) = d*i+d := by ring
  omega

/-- The three allowed interior pair types, including their exact overlap.
The cardinality and at-most-one-intersection hypotheses are explicit. -/
theorem interior_pair_types (left right : Finset α) (M : ℕ) (hM : 1 ≤ M)
    (hl0 : M-1 ≤ left.card) (hl1 : left.card ≤ M)
    (hr0 : M-1 ≤ right.card) (hr1 : right.card ≤ M)
    (hu : (left ∪ right).card = 2*M-1)
    (hi : (left ∩ right).card ≤ 1) :
    (left.card = M ∧ right.card = M ∧ (left ∩ right).card = 1) ∨
    (left.card = M ∧ right.card = M-1 ∧ Disjoint left right) ∨
    (left.card = M-1 ∧ right.card = M ∧ Disjoint left right) := by
  have heq := Finset.card_union_add_card_inter left right
  have hz : (left ∩ right).card = 0 → Disjoint left right := by
    intro h
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    exact h
  by_cases hl : left.card = M
  · by_cases hr : right.card = M
    · exact Or.inl ⟨hl, hr, by omega⟩
    · exact Or.inr (Or.inl ⟨hl, by omega, hz (by omega)⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, hz (by omega)⟩)

/-- The three possible first-pair types; reversing the pair gives the end. -/
theorem end_pair_types (left right : Finset α) (M : ℕ) (hM : 1 ≤ M)
    (hl0 : M ≤ left.card) (hl1 : left.card ≤ M+1)
    (hr0 : M-1 ≤ right.card) (hr1 : right.card ≤ M)
    (hu : (left ∪ right).card = 2*M)
    (hi : (left ∩ right).card ≤ 1) :
    (left.card = M ∧ right.card = M ∧ Disjoint left right) ∨
    (left.card = M+1 ∧ right.card = M ∧ (left ∩ right).card = 1) ∨
    (left.card = M+1 ∧ right.card = M-1 ∧ Disjoint left right) := by
  have heq := Finset.card_union_add_card_inter left right
  have hz : (left ∩ right).card = 0 → Disjoint left right := by
    intro h
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    exact h
  by_cases hl : left.card = M
  · exact Or.inl ⟨hl, by omega, hz (by omega)⟩
  · by_cases hr : right.card = M
    · exact Or.inr (Or.inl ⟨by omega, hr, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, hz (by omega)⟩)

end Ripa

/-!
The link to the original problem: arbitrary REAL vertices, the standard
closed segment, all grid points, no artificial bounding box or rationality
hypothesis. A chain is represented by one ordered sequence of vertices.
-/
namespace Ripa

def gridPoint {n k : ℕ} (p : Fin k → Fin n) : Fin k → ℝ :=
  fun j => (p j).val

def Covers (n k r : ℕ) (v : ℕ → Fin k → ℝ) : Prop :=
  ∀ p : Fin k → Fin n, ∃ i : ℕ, i < r ∧
    gridPoint p ∈ segment ℝ (v i) (v (i+1))

def Coverable (n k r : ℕ) : Prop := ∃ v, Covers n k r v

/-- This extension concerns unrestricted chains. It deliberately asserts
nothing about preservation of a trail or acquisition of a new grid node. -/
theorem covers_mono_length (n k r s : ℕ) (v : ℕ → Fin k → ℝ)
    (hrs : r ≤ s) (h : Covers n k r v) : Covers n k s v := by
  intro p
  obtain ⟨i,hi,hp⟩ := h p
  exact ⟨i,lt_of_lt_of_le hi hrs,hp⟩

theorem coverable_mono_length (n k r s : ℕ) (hrs : r ≤ s)
    (h : Coverable n k r) : Coverable n k s := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,covers_mono_length n k r s v hrs hv⟩

/-- Segment point sets are indexed by grid coordinates. This avoids
deciding equality of arbitrary reals when doing the finite bookkeeping. -/
noncomputable def segmentPoints (n k : ℕ) (v : ℕ → Fin k → ℝ) (i : ℕ) :
    Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter fun p => gridPoint p ∈ segment ℝ (v i) (v (i+1))

theorem grid_index_count (n k : ℕ) : Fintype.card (Fin k → Fin n) = n^k := by
  simp

/-- Equivalence between the actual real-geometric covering question and
the finite union used by the abstract counting lemmas. -/
theorem covers_iff_block_eq_univ (n k r : ℕ) (v : ℕ → Fin k → ℝ) :
    Covers n k r v ↔ block (segmentPoints n k v) 0 r = Finset.univ := by
  classical
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro p
    obtain ⟨i, hi, hp⟩ := h p
    simp only [block, Finset.mem_biUnion, Finset.mem_Ico, segmentPoints,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, ⟨Nat.zero_le i, hi⟩, hp⟩
  · intro h p
    have hp : p ∈ block (segmentPoints n k v) 0 r := by rw [h]; exact Finset.mem_univ p
    simp only [block, Finset.mem_biUnion, Finset.mem_Ico, segmentPoints,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨i, hi, hm⟩ := hp
    exact ⟨i, hi.2, hm⟩

end Ripa

/-!
Two dimension-independent arithmetic cores of the cubic geometric argument.
The hypotheses specifying the progression of grid nodes / external turns are
explicit. LatticeLine and SegmentRich now derive unit progressions and local
turn data from arbitrary rich real segments. SegmentIntervals, FullSegmentAnchor
and ExternalRun connect these modular statements to entire real chains.
-/
namespace Ripa

/-- If at least n-1 equally spaced integer nodes fit in a side of length n,
where n≥4, every integer coordinate step is -1, 0 or 1. -/
theorem unit_coordinate_step (n q a d : ℤ) (hn : 4 ≤ n) (hq : n-1 ≤ q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ n-1)
    (hb0 : 0 ≤ a+(q-1)*d) (hb1 : a+(q-1)*d ≤ n-1) :
    d = -1 ∨ d = 0 ∨ d = 1 := by
  have hq0 : 0 ≤ q-1 := by omega
  have hlo : -1 ≤ d := by
    by_contra h
    have hneg : 0 ≤ -d-2 := by omega
    have hp := mul_nonneg hq0 hneg
    nlinarith
  have hhi : d ≤ 1 := by
    by_contra h
    have hpos : 0 ≤ d-2 := by omega
    have hp := mul_nonneg hq0 hpos
    nlinarith
  omega

def InIntegerCube {k : ℕ} (n : ℤ) (p : Fin k → ℤ) : Prop :=
  ∀ j, 0 ≤ p j ∧ p j < n

/-- Residues uniquely identify grid points; the dimension is arbitrary. -/
theorem cube_residue_unique {k : ℕ} (n : ℤ) (p q : Fin k → ℤ)
    (hp : InIntegerCube n p) (hq : InIntegerCube n q)
    (he : ∀ j, p j % n = q j % n) : p = q := by
  funext j
  have h := he j
  simpa only [Int.emod_eq_of_lt (hp j).1 (hp j).2,
    Int.emod_eq_of_lt (hq j).1 (hq j).2] using h

/-- Turns separated by n times an integer direction retain the same residue. -/
theorem external_turn_residue {k : ℕ} (n : ℤ)
    (v step : ℕ → Fin k → ℤ) (r : ℕ)
    (hs : ∀ i, i < r → ∀ j, v (i+1) j = v i j + n*step i j) :
    ∀ i, i ≤ r → ∀ j, v i j % n = v 0 j % n := by
  intro i
  induction i with
  | zero => intro _ j; rfl
  | succ i ih =>
    intro hi j
    rw [hs i (by omega) j]
    simpa [Int.add_emod, Int.mul_emod] using ih (by omega) j

/-- The common-node conclusion in the external-turn invariant. Terminal
full-segment far endpoints are n steps from their turns and lie in the cube.
No enumeration or bound on the number of coordinates is used. -/
theorem external_run_common_node {k : ℕ} (n : ℤ)
    (v step : ℕ → Fin k → ℤ) (r : ℕ) (p q u w : Fin k → ℤ)
    (hs : ∀ i, i < r → ∀ j, v (i+1) j = v i j + n*step i j)
    (hp : InIntegerCube n p) (hq : InIntegerCube n q)
    (hend0 : ∀ j, p j = v 0 j + n*u j)
    (hendr : ∀ j, q j = v r j + n*w j) : p = q := by
  apply cube_residue_unique n p q hp hq
  intro j
  rw [hend0 j, hendr j]
  simpa [Int.add_emod, Int.mul_emod] using
    (external_turn_residue n v step r hs r (by omega) j).symm

end Ripa

/-!
Recovering integer unit directions from many lattice points on an arbitrary
REAL affine line. No rational direction or primitive lattice step is assumed.
-/
namespace Ripa

/-- A side containing at least n-1 distinct coordinates, n≥4, has two
successive integers. Translation by one gives a short counting proof. -/
theorem dense_integer_side_has_adjacent (n : ℤ) (S : Finset ℤ)
    (hn : 4 ≤ n) (hc : n-1 ≤ (S.card : ℤ))
    (hb : ∀ a ∈ S, 0 ≤ a ∧ a < n) :
    ∃ a, a ∈ S ∧ a+1 ∈ S := by
  classical
  by_contra h
  have hd : Disjoint S (S.image (fun a => a+1)) := by
    apply Finset.disjoint_left.mpr
    intro b hbS hbI
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hbI
    apply h
    exact ⟨a,ha,he.symm ▸ hbS⟩
  have hi : (S.image (fun a => a+1)).card = S.card := by
    apply Finset.card_image_of_injective
    intro a b he
    change a+1 = b+1 at he
    omega
  have hs : S ∪ S.image (fun a => a+1) ⊆ Finset.Icc 0 n := by
    intro b hm
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hm with hS | hI
    · have h := hb b hS
      omega
    · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hI
      have h := hb a ha
      omega
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,hi] at hh
  have hz : ((Finset.Icc (0:ℤ) n).card : ℤ) = n+1 := by
    simpa using Int.card_Icc_of_le 0 n (show (0:ℤ) ≤ n+1 by omega)
  have hcast : (S.card:ℤ)+(S.card:ℤ) ≤ ((Finset.Icc (0:ℤ) n).card:ℤ) := by
    exact_mod_cast hh
  omega

/-- The extreme coordinates of a finite integer set span at least its
cardinality minus one. -/
theorem integer_set_span (S : Finset ℤ) (hS : S.Nonempty) :
    (S.card:ℤ)-1 ≤ S.max' hS - S.min' hS := by
  have hs : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨S.min'_le a ha,S.le_max' a ha⟩
  have hh := Finset.card_le_card hs
  have he : ((Finset.Icc (S.min' hS) (S.max' hS)).card:ℤ) =
      S.max' hS+1-S.min' hS :=
    Int.card_Icc_of_le (S.min' hS) (S.max' hS) (by have := S.min'_le_max' hS; omega)
  have hcast : (S.card:ℤ) ≤ ((Finset.Icc (S.min' hS) (S.max' hS)).card:ℤ) := by
    exact_mod_cast hh
  omega

def OnIntegerLine {k : ℕ} (v w : Fin k → ℝ) (p : Fin k → ℤ) : Prop :=
  ∃ t : ℝ, ∀ j, (p j:ℝ) = v j+t*w j

/-- A nonconstant coordinate is injective on the lattice points of a
real affine line. -/
theorem line_coordinate_injective {k : ℕ} (S : Finset (Fin k → ℤ))
    (v w : Fin k → ℝ) (j₀ : Fin k) (hw : w j₀ ≠ 0)
    (hline : ∀ p ∈ S, OnIntegerLine v w p) :
    Set.InjOn (fun p : Fin k → ℤ => p j₀) (S : Set (Fin k → ℤ)) := by
  intro p hp q hq he
  obtain ⟨t,ht⟩ := hline p hp
  obtain ⟨u,hu⟩ := hline q hq
  have htj := ht j₀
  have huj := hu j₀
  change p j₀ = q j₀ at he
  rw [he] at htj
  have heprod : t*w j₀ = u*w j₀ := by linarith
  have htu : t = u := mul_right_cancel₀ hw heprod
  funext j
  have hpj := ht j
  have hqj := hu j
  rw [htu] at hpj
  have hreal : (p j:ℝ) = (q j:ℝ) := hpj.trans hqj.symm
  exact_mod_cast hreal

/-- Two lattice points differing by one in a coordinate supply an integer
parameter for EVERY lattice point on their real line. -/
theorem line_progression_of_unit_coordinate {k : ℕ} (v w : Fin k → ℝ)
    (p q r : Fin k → ℤ) (j₀ : Fin k)
    (hp : OnIntegerLine v w p) (hq : OnIntegerLine v w q)
    (hr : OnIntegerLine v w r) (hpq : q j₀ - p j₀ = 1) :
    ∀ j, r j = p j + (r j₀-p j₀)*(q j-p j) := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨u,hu⟩ := hq
  obtain ⟨s,hs⟩ := hr
  have hpiv : (u-t)*w j₀ = 1 := by
    have he : (q j₀:ℝ)-(p j₀:ℝ) = 1 := by exact_mod_cast hpq
    rw [ht j₀,hu j₀] at he
    nlinarith only [he]
  intro j
  have hd : ((q j-p j:ℤ):ℝ) = (u-t)*w j := by
    push_cast
    rw [ht j,hu j]
    ring
  have hr0 : ((r j₀-p j₀:ℤ):ℝ) = (s-t)*w j₀ := by
    push_cast
    rw [ht j₀,hs j₀]
    ring
  have heq : ((r j-p j:ℤ):ℝ) =
      ((r j₀-p j₀:ℤ):ℝ)*((q j-p j:ℤ):ℝ) := by
    calc
      ((r j-p j:ℤ):ℝ) = (s-t)*w j := by
        push_cast
        rw [ht j,hs j]
        ring
      _ = ((s-t)*w j)*((u-t)*w j₀) := by rw [hpiv]; ring
      _ = ((s-t)*w j₀)*((u-t)*w j) := by ring
      _ = ((r j₀-p j₀:ℤ):ℝ)*((q j-p j:ℤ):ℝ) := by rw [hr0,hd]
  have hi : r j-p j = (r j₀-p j₀)*(q j-p j) := by exact_mod_cast heq
  omega

/-- The integer difference normalizes the original real line direction. -/
theorem line_direction_of_unit_coordinate {k : ℕ} (v w : Fin k → ℝ)
    (p q : Fin k → ℤ) (j₀ : Fin k)
    (hp : OnIntegerLine v w p) (hq : OnIntegerLine v w q)
    (hpq : q j₀-p j₀ = 1) :
    ∀ j, w j = w j₀*((q j-p j:ℤ):ℝ) := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨u,hu⟩ := hq
  have hpiv : (u-t)*w j₀ = 1 := by
    have he : (q j₀:ℝ)-(p j₀:ℝ) = 1 := by exact_mod_cast hpq
    rw [ht j₀,hu j₀] at he
    nlinarith only [he]
  intro j
  have hd : ((q j-p j:ℤ):ℝ) = (u-t)*w j := by
    push_cast
    rw [ht j,hu j]
    ring
  rw [hd]
  calc
    w j = ((u-t)*w j₀)*w j := by rw [hpiv]; ring
    _ = w j₀*((u-t)*w j) := by ring

/-- A real line carrying at least n-1 nodes of an n-sided integer cube,
n≥4, has an integer direction with only -1, 0, 1 components. All its
lattice nodes have integer parameters in that direction. -/
theorem rich_line_unit_progression {k : ℕ} (n : ℤ) (S : Finset (Fin k → ℤ))
    (v w : Fin k → ℝ) (j₀ : Fin k) (hn : 4 ≤ n)
    (hc : n-1 ≤ (S.card:ℤ)) (hw : w j₀ ≠ 0)
    (hgrid : ∀ p ∈ S, InIntegerCube n p)
    (hline : ∀ p ∈ S, OnIntegerLine v w p) :
    ∃ p ∈ S, ∃ d : Fin k → ℤ, d j₀ = 1 ∧
      (∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1) ∧
      (∀ r ∈ S, ∀ j, r j = p j + (r j₀-p j₀)*d j) ∧
      (∀ j, w j = w j₀*(d j:ℝ)) := by
  classical
  let T := S.image (fun p => p j₀)
  have hcard : T.card = S.card :=
    Finset.card_image_of_injOn (line_coordinate_injective S v w j₀ hw hline)
  have hTc : n-1 ≤ (T.card:ℤ) := by rw [hcard]; exact hc
  have hTb : ∀ a ∈ T, 0 ≤ a ∧ a < n := by
    intro a ha
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ha
    rw [← he]
    exact hgrid p hp j₀
  obtain ⟨a,ha,has⟩ := dense_integer_side_has_adjacent n T hn hTc hTb
  obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,hqa⟩ := Finset.mem_image.mp has
  have hpq : q j₀-p j₀ = 1 := by omega
  let d := fun j => q j-p j
  have hprog : ∀ r ∈ S, ∀ j, r j = p j+(r j₀-p j₀)*d j := by
    intro r hr
    exact line_progression_of_unit_coordinate v w p q r j₀
      (hline p hp) (hline q hq) (hline r hr) hpq
  have hne : T.Nonempty := ⟨a,ha⟩
  obtain ⟨lo,hlo,helo⟩ := Finset.mem_image.mp (T.min'_mem hne)
  obtain ⟨hi,hhi,hehi⟩ := Finset.mem_image.mp (T.max'_mem hne)
  have hspan := integer_set_span T hne
  have hcount : n-1 ≤ hi j₀-lo j₀+1 := by omega
  refine ⟨p,hp,d,hpq,?_,hprog,?_⟩
  swap
  · exact line_direction_of_unit_coordinate v w p q j₀ (hline p hp) (hline q hq) hpq
  intro j
  have hloG := hgrid lo hlo j
  have hhiG := hgrid hi hhi j
  have hdiff : hi j = lo j+(hi j₀-lo j₀)*d j := by
    rw [hprog hi hhi j,hprog lo hlo j]
    ring
  apply unit_coordinate_step n (hi j₀-lo j₀+1) (lo j) (d j) hn hcount
  · exact hloG.1
  · omega
  · simpa only [add_sub_cancel_right, ← hdiff] using hhiG.1
  · have hh : hi j ≤ n-1 := by omega
    simpa only [add_sub_cancel_right, ← hdiff] using hh

end Ripa

/-!
Local real geometry at a common vertex. Grid samples are integer arithmetic
progressions directed AWAY from the vertex. Their first selected sample need
not be the first grid point met: no such minimality is silently assumed.
SegmentRich derives these data from an arbitrary rich real segment.
-/
namespace Ripa

structure RichRay (n : ℤ) (k : ℕ) (v : Fin k → ℝ) where
  base : Fin k → ℤ
  dir : Fin k → ℤ
  count : ℤ
  count_lower : n-1 ≤ count
  distance : ℝ
  distance_nonneg : 0 ≤ distance
  base_eq : ∀ j, (base j : ℝ) = v j + distance * (dir j : ℝ)
  base_in_cube : InIntegerCube n base
  far_in_cube : InIntegerCube n (fun j => base j + (count-1)*dir j)
  unit : ∀ j, dir j = -1 ∨ dir j = 0 ∨ dir j = 1
  nonzero : ∃ j, dir j ≠ 0

/-- Two rich rays extending in opposite directions in a shared active
coordinate cannot both fit inside a side of length n≥4. -/
theorem rich_rays_shared_coordinate {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (hn : 4 ≤ n) (A B : RichRay n k v) (j : Fin k) :
    A.dir j = 0 ∨ B.dir j = 0 ∨ A.dir j = B.dir j := by
  have hnR : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have haR : (n:ℝ)-1 ≤ (A.count:ℝ) := by exact_mod_cast A.count_lower
  have hbR : (n:ℝ)-1 ≤ (B.count:ℝ) := by exact_mod_cast B.count_lower
  have a0 : (0:ℝ) ≤ (A.base j:ℝ) + ((A.count:ℝ)-1)*(A.dir j:ℝ) := by
    exact_mod_cast (A.far_in_cube j).1
  have a1 : (A.base j:ℝ) + ((A.count:ℝ)-1)*(A.dir j:ℝ) ≤ (n:ℝ)-1 := by
    have h := (A.far_in_cube j).2
    change A.base j + (A.count-1)*A.dir j < n at h
    have hi : A.base j + (A.count-1)*A.dir j ≤ n-1 := by omega
    exact_mod_cast hi
  have b0 : (0:ℝ) ≤ (B.base j:ℝ) + ((B.count:ℝ)-1)*(B.dir j:ℝ) := by
    exact_mod_cast (B.far_in_cube j).1
  have b1 : (B.base j:ℝ) + ((B.count:ℝ)-1)*(B.dir j:ℝ) ≤ (n:ℝ)-1 := by
    have h := (B.far_in_cube j).2
    change B.base j + (B.count-1)*B.dir j < n at h
    have hi : B.base j + (B.count-1)*B.dir j ≤ n-1 := by omega
    exact_mod_cast hi
  have ae := A.base_eq j
  have be := B.base_eq j
  have ap := A.distance_nonneg
  have bp := B.distance_nonneg
  rcases A.unit j with ha | ha | ha <;>
    rcases B.unit j with hb | hb | hb <;>
    simp_all <;> linarith

/-- Unless both direction vectors coincide, some coordinate is active on
exactly one of the rays. -/
theorem rich_rays_exclusive_coordinate {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (hn : 4 ≤ n) (A B : RichRay n k v) (hne : A.dir ≠ B.dir) :
    ∃ j, (A.dir j ≠ 0 ∧ B.dir j = 0) ∨ (A.dir j = 0 ∧ B.dir j ≠ 0) := by
  by_contra h
  apply hne
  funext j
  have hshared := rich_rays_shared_coordinate hn A B j
  have hj : ¬ ((A.dir j ≠ 0 ∧ B.dir j = 0) ∨ (A.dir j = 0 ∧ B.dir j ≠ 0)) := by
    intro hh
    exact h ⟨j,hh⟩
  rcases hshared with ha | hb | he
  · by_cases hzero : B.dir j = 0
    · omega
    · exact False.elim (hj (Or.inr ⟨ha,hzero⟩))
  · by_cases hzero : A.dir j = 0
    · omega
    · exact False.elim (hj (Or.inl ⟨hzero,hb⟩))
  · exact he

/-- An integer coordinate fixed by the other line determines the distance
along a unit coordinate as an integer. -/
theorem ray_distance_integer_at_fixed_coordinate {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A B : RichRay n k v) (j : Fin k)
    (ha : A.dir j ≠ 0) (hb : B.dir j = 0) :
    ∃ a : ℤ, A.distance = (a:ℝ) := by
  have ae := A.base_eq j
  have be := B.base_eq j
  simp only [hb, Int.cast_zero, mul_zero, add_zero] at be
  rcases A.unit j with hu | hu | hu
  · refine ⟨B.base j - A.base j, ?_⟩
    simp only [hu, Int.cast_neg, Int.cast_one, mul_neg_one] at ae
    push_cast
    linarith
  · exact False.elim (ha hu)
  · refine ⟨A.base j - B.base j, ?_⟩
    simp only [hu, Int.cast_one, mul_one] at ae
    push_cast
    linarith

theorem vertex_integer_of_integer_distance {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A : RichRay n k v) (a : ℤ) (ha : A.distance = (a:ℝ)) :
    ∃ z : Fin k → ℤ, ∀ j, v j = (z j:ℝ) := by
  refine ⟨fun j => A.base j - a*A.dir j, ?_⟩
  intro j
  have h := A.base_eq j
  rw [ha] at h
  push_cast
  linarith

/-- The common real vertex is an integer vector. The hypothesis concerns
direction inequality, not an imposed integrality or a bounded search box. -/
theorem rich_turn_integer {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (hn : 4 ≤ n) (A B : RichRay n k v) (hne : A.dir ≠ B.dir) :
    ∃ z : Fin k → ℤ, ∀ j, v j = (z j:ℝ) := by
  obtain ⟨j, hj⟩ := rich_rays_exclusive_coordinate hn A B hne
  rcases hj with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨a, he⟩ := ray_distance_integer_at_fixed_coordinate A B j ha hb
    exact vertex_integer_of_integer_distance A a he
  · obtain ⟨b, he⟩ := ray_distance_integer_at_fixed_coordinate B A j hb ha
    exact vertex_integer_of_integer_distance B b he

/-- Any selected integer node on a unit ray from an integer turn has an
integer parameter, even when it is not the nearest grid node. -/
theorem ray_distance_integer_at_integer_vertex {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ)) :
    ∃ a : ℤ, A.distance = (a:ℝ) := by
  obtain ⟨j,hj⟩ := A.nonzero
  have he := A.base_eq j
  rw [hv j] at he
  rcases A.unit j with hd | hd | hd
  · refine ⟨z j - A.base j, ?_⟩
    simp only [hd, Int.cast_neg, Int.cast_one, mul_neg_one] at he
    push_cast
    linarith
  · exact False.elim (hj hd)
  · refine ⟨A.base j - z j, ?_⟩
    simp only [hd, Int.cast_one, mul_one] at he
    push_cast
    linarith

theorem ray_distance_positive_outside {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (hout : ¬ InIntegerCube n z) (a : ℤ) (ha : A.distance = (a:ℝ)) : 1 ≤ a := by
  have hnonneg : 0 ≤ a := by
    have h := A.distance_nonneg
    rw [ha] at h
    exact_mod_cast h
  have hne : a ≠ 0 := by
    intro hzero
    apply hout
    intro j
    have he := A.base_eq j
    rw [hv j,ha,hzero] at he
    simp only [Int.cast_zero, zero_mul, add_zero] at he
    have hsame : A.base j = z j := by exact_mod_cast he
    rw [← hsame]
    exact A.base_in_cube j
  omega

/-- An exclusive active coordinate, fixed inside the cube on the other ray,
forces this selected base node to be exactly one step from an exterior turn. -/
theorem ray_distance_one_exclusive {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A B : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (hout : ¬ InIntegerCube n z) (j : Fin k)
    (ha : A.dir j ≠ 0) (hb : B.dir j = 0) : A.distance = 1 := by
  obtain ⟨a,he⟩ := ray_distance_integer_at_fixed_coordinate A B j ha hb
  have hpos := ray_distance_positive_outside A z hv hout a he
  have ae := A.base_eq j
  have be := B.base_eq j
  simp only [hb,Int.cast_zero,mul_zero,add_zero] at be
  rw [← be,he] at ae
  have ai : A.base j = B.base j + a*A.dir j := by exact_mod_cast ae
  have b0 := (B.base_in_cube j).1
  have b1 := (B.base_in_cube j).2
  have a0 := (A.far_in_cube j).1
  have a1 := (A.far_in_cube j).2
  change 0 ≤ A.base j + (A.count-1)*A.dir j at a0
  change A.base j + (A.count-1)*A.dir j < n at a1
  have hc := A.count_lower
  have hone : a = 1 := by
    rcases A.unit j with hd | hd | hd
    · rw [hd] at ai a0 a1
      simp only [mul_neg_one] at ai a0 a1
      omega
    · exact False.elim (ha hd)
    · rw [hd] at ai a0 a1
      simp only [mul_one] at ai a0 a1
      omega
  simpa [hone] using he

theorem turn_box_of_one_step {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (ha : A.distance = 1) : ∀ j, -1 ≤ z j ∧ z j ≤ n := by
  intro j
  have h := A.base_eq j
  rw [hv j,ha,one_mul] at h
  have hi : A.base j = z j + A.dir j := by exact_mod_cast h
  have h0 := (A.base_in_cube j).1
  have h1 := (A.base_in_cube j).2
  rcases A.unit j with hd | hd | hd <;> omega

/-- The bounded box for exterior rich turns is a consequence of the ray
data, not a search-space restriction. -/
theorem rich_turn_box {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (hn : 4 ≤ n) (A B : RichRay n k v) (hne : A.dir ≠ B.dir)
    (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (hout : ¬ InIntegerCube n z) : ∀ j, -1 ≤ z j ∧ z j ≤ n := by
  obtain ⟨j,hj⟩ := rich_rays_exclusive_coordinate hn A B hne
  rcases hj with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact turn_box_of_one_step A z hv (ray_distance_one_exclusive A B z hv hout j ha hb)
  · exact turn_box_of_one_step B z hv (ray_distance_one_exclusive B A z hv hout j hb ha)

/-- Scalar check retaining both boundary values -1 and n. -/
theorem integer_one_step_in_side (n z d a : ℤ) (ha : 1 ≤ a)
    (hz0 : -1 ≤ z) (hz1 : z ≤ n)
    (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hp0 : 0 ≤ z+a*d) (hp1 : z+a*d < n) :
    0 ≤ z+d ∧ z+d < n := by
  rcases hd with h | h | h <;> subst d <;> simp_all <;> omega

/-- On EITHER ray the one-step point is a grid point, even if the chosen
sample base skips it. This avoids assuming that the selected base is first. -/
theorem ray_one_step_in_cube {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (hout : ¬ InIntegerCube n z) (hbox : ∀ j, -1 ≤ z j ∧ z j ≤ n) :
    InIntegerCube n (fun j => z j + A.dir j) := by
  obtain ⟨a,ha⟩ := ray_distance_integer_at_integer_vertex A z hv
  have hpos := ray_distance_positive_outside A z hv hout a ha
  intro j
  have h := A.base_eq j
  rw [hv j,ha] at h
  have hi : A.base j = z j + a*A.dir j := by exact_mod_cast h
  have hc := A.base_in_cube j
  rw [hi] at hc
  exact integer_one_step_in_side n (z j) (A.dir j) a hpos
    (hbox j).1 (hbox j).2 (A.unit j) hc.1 hc.2

/-- The one-step grid point is genuinely on the finite incident segment
between the turn and the selected base, not merely on its supporting line. -/
theorem ray_one_step_on_segment {n : ℤ} {k : ℕ} {v : Fin k → ℝ}
    (A : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (hout : ¬ InIntegerCube n z) :
    (fun j => ((z j + A.dir j:ℤ):ℝ)) ∈
      segment ℝ v (fun j => (A.base j:ℝ)) := by
  obtain ⟨a,ha⟩ := ray_distance_integer_at_integer_vertex A z hv
  have hpos := ray_distance_positive_outside A z hv hout a ha
  have haR : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast hpos
  have ha0 : (0:ℝ) < (a:ℝ) := by linarith
  have hdiv : (1:ℝ)/(a:ℝ) ≤ 1 := (div_le_one ha0).mpr haR
  refine ⟨1-1/(a:ℝ), 1/(a:ℝ), sub_nonneg.mpr hdiv, by positivity, by ring, ?_⟩
  funext j
  change (1-1/(a:ℝ))*v j + (1/(a:ℝ))*(A.base j:ℝ) = ((z j + A.dir j:ℤ):ℝ)
  rw [A.base_eq j, hv j, ha]
  push_cast
  field_simp
  ring

/-- No integer lattice point occurs at a strict fractional unit parameter.
This supplies the missing 'first' assertion independently of sample choice. -/
theorem no_grid_before_unit_step {k : ℕ} (z d p : Fin k → ℤ) (t : ℝ)
    (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hnz : ∃ j, d j ≠ 0) (ht0 : 0 < t) (ht1 : t < 1)
    (he : ∀ j, (p j:ℝ) = (z j:ℝ) + t*(d j:ℝ)) : False := by
  obtain ⟨j,hj⟩ := hnz
  have h := he j
  rcases hd j with hdir | hdir | hdir
  · simp only [hdir, Int.cast_neg, Int.cast_one, mul_neg_one] at h
    have h0 : (0:ℝ) < ((z j - p j:ℤ):ℝ) := by push_cast; linarith
    have h1 : ((z j - p j:ℤ):ℝ) < 1 := by push_cast; linarith
    have a0 : 0 < z j - p j := by exact_mod_cast h0
    have a1 : z j - p j < 1 := by exact_mod_cast h1
    omega
  · exact hj hdir
  · simp only [hdir, Int.cast_one, mul_one] at h
    have h0 : (0:ℝ) < ((p j - z j:ℤ):ℝ) := by push_cast; linarith
    have h1 : ((p j - z j:ℤ):ℝ) < 1 := by push_cast; linarith
    have a0 : 0 < p j - z j := by exact_mod_cast h0
    have a1 : p j - z j < 1 := by exact_mod_cast h1
    omega

end Ripa

/-! Bridge from arbitrary real segments to the local rich-ray model. -/
namespace Ripa

/-- Standard closed-segment membership supplies a nonnegative affine
parameter, without rationality or integrality restrictions. -/
theorem integer_point_segment_parameter {k : ℕ} (v u : Fin k → ℝ)
    (p : Fin k → ℤ) (hp : (fun j => (p j:ℝ)) ∈ segment ℝ v u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, (p j:ℝ) = v j+t*(u j-v j) := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hp
  refine ⟨b,hb,by linarith,?_⟩
  intro j
  have hj := congrFun he j
  change a*v j+b*u j = (p j:ℝ) at hj
  have hae : a = 1-b := by linarith
  rw [hae] at hj
  nlinarith only [hj]

/-- Two distinct lattice points on a real affine line force some
nonconstant coordinate, including when the ambient dimension is arbitrary. -/
theorem line_has_nonzero_coordinate {k : ℕ} (S : Finset (Fin k → ℤ))
    (v w : Fin k → ℝ) (hc : 1 < S.card)
    (hline : ∀ p ∈ S, OnIntegerLine v w p) : ∃ j, w j ≠ 0 := by
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨t,ht⟩ := hline p hp
  obtain ⟨s,hs⟩ := hline q hq
  by_contra h
  push Not at h
  apply hne
  funext j
  have hpj := ht j
  have hqj := hs j
  rw [h j,mul_zero,add_zero] at hpj hqj
  exact_mod_cast hpj.trans hqj.symm

/-- Every sufficiently rich REAL segment supplies the local ray data.
Its direction is oriented away from the given endpoint. The chosen base
is on the actual segment, and the direction scale is strictly positive. -/
theorem rich_ray_of_real_segment {k : ℕ} (n : ℤ) (S : Finset (Fin k → ℤ))
    (v u : Fin k → ℝ) (hn : 4 ≤ n) (hc : n-1 ≤ (S.card:ℤ))
    (hgrid : ∀ p ∈ S, InIntegerCube n p)
    (hseg : ∀ p ∈ S, (fun j => (p j:ℝ)) ∈ segment ℝ v u) :
    ∃ A : RichRay n k v, A.base ∈ S ∧
      ∃ scale : ℝ, 0 < scale ∧ ∀ j, u j-v j = scale*(A.dir j:ℝ) := by
  classical
  let w := fun j => u j-v j
  have hline : ∀ p ∈ S, OnIntegerLine v w p := by
    intro p hp
    obtain ⟨t,_,_,ht⟩ := integer_point_segment_parameter v u p (hseg p hp)
    exact ⟨t,ht⟩
  obtain ⟨j₀,hw⟩ := line_has_nonzero_coordinate S v w (by omega) hline
  obtain ⟨p,hp,d,hd₀,hd,hprog,hdir⟩ :=
    rich_line_unit_progression n S v w j₀ hn hc hw hgrid hline
  let T := S.image (fun r => r j₀)
  have hcard : T.card = S.card :=
    Finset.card_image_of_injOn (line_coordinate_injective S v w j₀ hw hline)
  have hne : T.Nonempty := ⟨p j₀,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  obtain ⟨lo,hlo,helo⟩ := Finset.mem_image.mp (T.min'_mem hne)
  obtain ⟨hi,hhi,hehi⟩ := Finset.mem_image.mp (T.max'_mem hne)
  have hspan := integer_set_span T hne
  have hcount : n-1 ≤ hi j₀-lo j₀+1 := by rw [hcard] at hspan; omega
  have hdiff : ∀ j, hi j = lo j+(hi j₀-lo j₀)*d j := by
    intro j
    rw [hprog hi hhi j,hprog lo hlo j]
    ring
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · obtain ⟨t,ht,_,hte⟩ := integer_point_segment_parameter v u hi (hseg hi hhi)
    let A : RichRay n k v := {
      base := hi
      dir := fun j => -d j
      count := hi j₀-lo j₀+1
      count_lower := hcount
      distance := -(t*w j₀)
      distance_nonneg := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht hneg.le)
      base_eq := by
        intro j
        have he := hte j
        change (hi j:ℝ) = v j+t*w j at he
        rw [hdir j] at he
        push_cast
        nlinarith only [he]
      base_in_cube := hgrid hi hhi
      far_in_cube := by
        have hf : (fun j => hi j+(hi j₀-lo j₀+1-1)*(-d j)) = lo := by
          funext j
          rw [hdiff j]
          ring
        rw [hf]
        exact hgrid lo hlo
      unit := by
        intro j
        rcases hd j with h | h | h <;> simp [h]
      nonzero := ⟨j₀,by simp [hd₀]⟩ }
    refine ⟨A,hhi,-w j₀,by linarith,?_⟩
    intro j
    change w j = -w j₀*((-d j:ℤ):ℝ)
    rw [hdir j]
    push_cast
    ring
  · obtain ⟨t,ht,_,hte⟩ := integer_point_segment_parameter v u lo (hseg lo hlo)
    let A : RichRay n k v := {
      base := lo
      dir := d
      count := hi j₀-lo j₀+1
      count_lower := hcount
      distance := t*w j₀
      distance_nonneg := mul_nonneg ht hpos.le
      base_eq := by
        intro j
        have he := hte j
        change (lo j:ℝ) = v j+t*w j at he
        rw [hdir j] at he
        nlinarith only [he]
      base_in_cube := hgrid lo hlo
      far_in_cube := by
        have hf : (fun j => lo j+(hi j₀-lo j₀+1-1)*d j) = hi := by
          funext j
          simpa using (hdiff j).symm
        rw [hf]
        exact hgrid hi hhi
      unit := hd
      nonzero := ⟨j₀,by rw [hd₀]; norm_num⟩ }
    exact ⟨A,hlo,w j₀,hpos,hdir⟩

/-- Noncollinearity of the actual real segments, rather than inequality of
two artificially chosen integer directions, supplies the turn hypothesis. -/
theorem rich_rays_of_noncollinear_segments {k : ℕ} (n : ℤ)
    (S T : Finset (Fin k → ℤ)) (v u w : Fin k → ℝ) (hn : 4 ≤ n)
    (hcS : n-1 ≤ (S.card:ℤ)) (hcT : n-1 ≤ (T.card:ℤ))
    (hgS : ∀ p ∈ S, InIntegerCube n p) (hgT : ∀ p ∈ T, InIntegerCube n p)
    (hsS : ∀ p ∈ S, (fun j => (p j:ℝ)) ∈ segment ℝ v u)
    (hsT : ∀ p ∈ T, (fun j => (p j:ℝ)) ∈ segment ℝ v w)
    (hturn : ¬ ∃ c : ℝ, ∀ j, u j-v j = c*(w j-v j)) :
    ∃ A B : RichRay n k v, A.base ∈ S ∧ B.base ∈ T ∧ A.dir ≠ B.dir := by
  obtain ⟨A,ha,s,hs,hA⟩ := rich_ray_of_real_segment n S v u hn hcS hgS hsS
  obtain ⟨B,hb,t,ht,hB⟩ := rich_ray_of_real_segment n T v w hn hcT hgT hsT
  refine ⟨A,B,ha,hb,?_⟩
  intro he
  apply hturn
  refine ⟨s/t,?_⟩
  intro j
  rw [hA j,hB j,he]
  field_simp

/-- Integrality of a turn is now derived from arbitrary REAL incident
segments and their actual grid nodes. No ray or lattice progression data
are premises of this theorem. -/
theorem real_rich_turn_integer {k : ℕ} (n : ℤ)
    (S T : Finset (Fin k → ℤ)) (v u w : Fin k → ℝ) (hn : 4 ≤ n)
    (hcS : n-1 ≤ (S.card:ℤ)) (hcT : n-1 ≤ (T.card:ℤ))
    (hgS : ∀ p ∈ S, InIntegerCube n p) (hgT : ∀ p ∈ T, InIntegerCube n p)
    (hsS : ∀ p ∈ S, (fun j => (p j:ℝ)) ∈ segment ℝ v u)
    (hsT : ∀ p ∈ T, (fun j => (p j:ℝ)) ∈ segment ℝ v w)
    (hturn : ¬ ∃ c : ℝ, ∀ j, u j-v j = c*(w j-v j)) :
    ∃ z : Fin k → ℤ, ∀ j, v j = (z j:ℝ) := by
  obtain ⟨A,B,_,_,hne⟩ := rich_rays_of_noncollinear_segments n S T v u w
    hn hcS hcT hgS hgT hsS hsT hturn
  exact rich_turn_integer hn A B hne

/-- The exterior box [-1,n]^k follows from real segment incidence. Its
bounds are conclusions, never a restriction on permitted turning points. -/
theorem real_exterior_rich_turn_box {k : ℕ} (n : ℤ)
    (S T : Finset (Fin k → ℤ)) (v u w : Fin k → ℝ) (hn : 4 ≤ n)
    (hcS : n-1 ≤ (S.card:ℤ)) (hcT : n-1 ≤ (T.card:ℤ))
    (hgS : ∀ p ∈ S, InIntegerCube n p) (hgT : ∀ p ∈ T, InIntegerCube n p)
    (hsS : ∀ p ∈ S, (fun j => (p j:ℝ)) ∈ segment ℝ v u)
    (hsT : ∀ p ∈ T, (fun j => (p j:ℝ)) ∈ segment ℝ v w)
    (hturn : ¬ ∃ c : ℝ, ∀ j, u j-v j = c*(w j-v j))
    (hout : ∃ j, v j < 0 ∨ (n:ℝ)-1 < v j) :
    ∃ z : Fin k → ℤ, (∀ j, v j = (z j:ℝ)) ∧ (∀ j, -1 ≤ z j ∧ z j ≤ n) := by
  obtain ⟨A,B,_,_,hne⟩ := rich_rays_of_noncollinear_segments n S T v u w
    hn hcS hcT hgS hgT hsS hsT hturn
  obtain ⟨z,hz⟩ := rich_turn_integer hn A B hne
  have hzout : ¬ InIntegerCube n z := by
    intro hgrid
    obtain ⟨j,hj⟩ := hout
    have hz0 : (0:ℝ) ≤ (z j:ℝ) := by exact_mod_cast (hgrid j).1
    have hz1 : (z j:ℝ) ≤ (n:ℝ)-1 := by
      have hi : z j ≤ n-1 := by have := (hgrid j).2; omega
      exact_mod_cast hi
    rw [hz j] at hj
    rcases hj with hj | hj <;> linarith
  exact ⟨z,hz,rich_turn_box hn A B hne z hz hzout⟩

/-- The unit-step node belongs to the ORIGINAL real segment, not merely
to its supporting line or to an unconstrained auxiliary ray. -/
theorem rich_ray_first_node_on_real_segment {n : ℤ} {k : ℕ} {v u : Fin k → ℝ}
    (A : RichRay n k v) (z : Fin k → ℤ) (hv : ∀ j, v j = (z j:ℝ))
    (hout : ¬ InIntegerCube n z) (hbox : ∀ j, -1 ≤ z j ∧ z j ≤ n)
    (hbase : (fun j => (A.base j:ℝ)) ∈ segment ℝ v u) :
    InIntegerCube n (fun j => z j+A.dir j) ∧
    (fun j => ((z j+A.dir j:ℤ):ℝ)) ∈ segment ℝ v u ∧
    ¬ ∃ (t : ℝ) (p : Fin k → ℤ), 0 < t ∧ t < 1 ∧
      ∀ j, (p j:ℝ) = v j+t*(A.dir j:ℝ) := by
  refine ⟨ray_one_step_in_cube A z hv hout hbox,?_,?_⟩
  · exact (convex_segment (𝕜 := ℝ) v u).segment_subset (left_mem_segment ℝ v u) hbase
      (ray_one_step_on_segment A z hv hout)
  · rintro ⟨t,p,ht0,ht1,he⟩
    apply no_grid_before_unit_step z A.dir p t A.unit A.nonzero ht0 ht1
    intro j
    simpa only [hv j] using he j

end Ripa

/-! Exact lattice intervals on real segments. Completeness of a supplied
node set is kept explicit: arbitrary samples cannot determine its length. -/
namespace Ripa

def integerPoint {k : ℕ} (z : Fin k → ℤ) : Fin k → ℝ := fun j => (z j:ℝ)

/-- A unit coordinate forces the real parameter of an integer lattice
point to be integer, regardless of its sign or distance. -/
theorem unit_line_parameter_integer {k : ℕ} (z d p : Fin k → ℤ) (t : ℝ)
    (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1) (hnz : ∃ j, d j ≠ 0)
    (he : ∀ j, (p j:ℝ) = (z j:ℝ)+t*(d j:ℝ)) :
    ∃ a : ℤ, t = (a:ℝ) := by
  obtain ⟨j,hj⟩ := hnz
  have h := he j
  rcases hd j with hdir | hdir | hdir
  · refine ⟨z j-p j,?_⟩
    norm_num [hdir] at h
    push_cast
    linarith
  · exact False.elim (hj hdir)
  · refine ⟨p j-z j,?_⟩
    norm_num [hdir] at h
    push_cast
    linarith

/-- Exact parametrization of all lattice points on an integer-endpoint
real segment with a unit direction. -/
theorem integer_segment_parameter_iff {k : ℕ} (z d p : Fin k → ℤ) (L : ℤ)
    (hL : 0 < L) (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hnz : ∃ j, d j ≠ 0) :
    integerPoint p ∈ segment ℝ (integerPoint z) (integerPoint (fun j => z j+L*d j)) ↔
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ L ∧ p = fun j => z j+a*d j := by
  constructor
  · intro hm
    obtain ⟨t,ht0,ht1,ht⟩ := integer_point_segment_parameter
      (integerPoint z) (integerPoint (fun j => z j+L*d j)) p hm
    have he : ∀ j, (p j:ℝ) = (z j:ℝ)+(t*(L:ℝ))*(d j:ℝ) := by
      intro j
      have h := ht j
      simp only [integerPoint,Int.cast_add,Int.cast_mul] at h
      nlinarith only [h]
    obtain ⟨a,ha⟩ := unit_line_parameter_integer z d p (t*(L:ℝ)) hd hnz he
    have hLR : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
    have ha0 : 0 ≤ a := by
      have h : (0:ℝ) ≤ (a:ℝ) := by rw [← ha]; positivity
      exact_mod_cast h
    have haL : a ≤ L := by
      have h : (a:ℝ) ≤ (L:ℝ) := by rw [← ha]; nlinarith
      exact_mod_cast h
    refine ⟨a,ha0,haL,?_⟩
    funext j
    have h := he j
    rw [ha] at h
    exact_mod_cast h
  · rintro ⟨a,ha0,haL,rfl⟩
    have hLR : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
    have haR : (0:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha0
    have haLR : (a:ℝ) ≤ (L:ℝ) := by exact_mod_cast haL
    have hfrac : (a:ℝ)/(L:ℝ) ≤ 1 := (div_le_one hLR).mpr haLR
    refine ⟨1-(a:ℝ)/(L:ℝ),(a:ℝ)/(L:ℝ),sub_nonneg.mpr hfrac,
      div_nonneg haR hLR.le,by ring,?_⟩
    funext j
    change (1-(a:ℝ)/(L:ℝ))*(z j:ℝ)+((a:ℝ)/(L:ℝ))*((z j+L*d j:ℤ):ℝ) =
      ((z j+a*d j:ℤ):ℝ)
    push_cast
    field_simp
    ring

/-- Integer cube membership is preserved at intermediate parameters.
No restriction on the size of the integer direction is needed here. -/
theorem integer_progression_between_in_cube {k : ℕ} (n : ℤ) (z d : Fin k → ℤ)
    (lo hi a : ℤ) (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hfirst : InIntegerCube n (fun j => z j+lo*d j))
    (hlast : InIntegerCube n (fun j => z j+hi*d j)) :
    InIntegerCube n (fun j => z j+a*d j) := by
  intro j
  have hl := hfirst j
  have hh := hlast j
  change 0 ≤ z j+lo*d j ∧ z j+lo*d j < n at hl
  change 0 ≤ z j+hi*d j ∧ z j+hi*d j < n at hh
  change 0 ≤ z j+a*d j ∧ z j+a*d j < n
  by_cases hd : 0 ≤ d j
  · have h1 := mul_le_mul_of_nonneg_right hlo hd
    have h2 := mul_le_mul_of_nonneg_right hhi hd
    constructor <;> linarith
  · have h1 := mul_le_mul_of_nonpos_right hlo (le_of_lt (lt_of_not_ge hd))
    have h2 := mul_le_mul_of_nonpos_right hhi (le_of_lt (lt_of_not_ge hd))
    constructor <;> linarith

/-- If the endpoints are exterior and their inward unit neighbours are
in the grid, the grid nodes are EXACTLY parameters 1 through L-1. -/
theorem exterior_segment_nodes_iff {k : ℕ} (n L : ℤ) (z d p : Fin k → ℤ)
    (hL : 2 ≤ L) (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hnz : ∃ j, d j ≠ 0)
    (hout0 : ¬ InIntegerCube n z)
    (houtL : ¬ InIntegerCube n (fun j => z j+L*d j))
    (hfirst : InIntegerCube n (fun j => z j+d j))
    (hlast : InIntegerCube n (fun j => z j+(L-1)*d j)) :
    (InIntegerCube n p ∧ integerPoint p ∈
      segment ℝ (integerPoint z) (integerPoint (fun j => z j+L*d j))) ↔
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ L-1 ∧ p = fun j => z j+a*d j := by
  constructor
  · rintro ⟨hgrid,hseg⟩
    obtain ⟨a,ha0,haL,he⟩ :=
      (integer_segment_parameter_iff z d p L (by omega) hd hnz).mp hseg
    have haN : a ≠ 0 := by
      intro h
      have hp : p = z := by simpa [h] using he
      exact hout0 (hp ▸ hgrid)
    have haM : a ≠ L := by
      intro h
      subst a
      exact houtL (he ▸ hgrid)
    exact ⟨a,by omega,by omega,he⟩
  · rintro ⟨a,ha0,haL,rfl⟩
    constructor
    · exact integer_progression_between_in_cube n z d 1 (L-1) a ha0 haL
        (by simpa using hfirst) hlast
    · exact (integer_segment_parameter_iff z d _ L (by omega) hd hnz).mpr
        ⟨a,by omega,by omega,rfl⟩

/-- Exact cardinality from actual segment/grid incidence. The completeness
hypothesis hS rules out silently treating a sample as the full node set. -/
theorem exterior_segment_card {k : ℕ} (n L : ℤ) (z d : Fin k → ℤ)
    (S : Finset (Fin k → ℤ))
    (hL : 2 ≤ L) (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hnz : ∃ j, d j ≠ 0)
    (hout0 : ¬ InIntegerCube n z)
    (houtL : ¬ InIntegerCube n (fun j => z j+L*d j))
    (hfirst : InIntegerCube n (fun j => z j+d j))
    (hlast : InIntegerCube n (fun j => z j+(L-1)*d j))
    (hS : ∀ p, p ∈ S ↔ InIntegerCube n p ∧ integerPoint p ∈
      segment ℝ (integerPoint z) (integerPoint (fun j => z j+L*d j))) :
    (S.card:ℤ) = L-1 := by
  classical
  have he : S = (Finset.Icc 1 (L-1)).image (fun a => fun j => z j+a*d j) := by
    ext p
    rw [hS p,exterior_segment_nodes_iff n L z d p hL hd hnz hout0 houtL hfirst hlast]
    simp only [Finset.mem_image,Finset.mem_Icc]
    constructor
    · rintro ⟨a,ha0,haL,he⟩
      exact ⟨a,⟨ha0,haL⟩,he.symm⟩
    · rintro ⟨a,⟨ha0,haL⟩,he⟩
      exact ⟨a,ha0,haL,he.symm⟩
  have hinj : Function.Injective (fun a : ℤ => fun j => z j+a*d j) := by
    intro a b hab
    obtain ⟨j,hj⟩ := hnz
    have heq := congrFun hab j
    change z j+a*d j = z j+b*d j at heq
    exact mul_right_cancel₀ hj (by linarith)
  rw [he,Finset.card_image_of_injective _ hinj]
  simpa using Int.card_Icc_of_le 1 (L-1) (by omega)

/-- Exterior endpoints in the proven box force their inward neighbours
into the grid as soon as the segment contains one grid node. -/
theorem unit_segment_inward_nodes {k : ℕ} (n L : ℤ) (z d p : Fin k → ℤ)
    (hL : 0 < L) (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hnz : ∃ j, d j ≠ 0)
    (hout0 : ¬ InIntegerCube n z)
    (houtL : ¬ InIntegerCube n (fun j => z j+L*d j))
    (hbox0 : ∀ j, -1 ≤ z j ∧ z j ≤ n)
    (hboxL : ∀ j, -1 ≤ z j+L*d j ∧ z j+L*d j ≤ n)
    (hgrid : InIntegerCube n p)
    (hseg : integerPoint p ∈
      segment ℝ (integerPoint z) (integerPoint (fun j => z j+L*d j))) :
    2 ≤ L ∧ InIntegerCube n (fun j => z j+d j) ∧
      InIntegerCube n (fun j => z j+(L-1)*d j) := by
  obtain ⟨a,ha0,haL,he⟩ := (integer_segment_parameter_iff z d p L hL hd hnz).mp hseg
  have haN : a ≠ 0 := by
    intro h
    have hp : p = z := by simpa [h] using he
    exact hout0 (hp ▸ hgrid)
  have haM : a ≠ L := by
    intro h
    subst a
    exact houtL (he ▸ hgrid)
  have ha1 : 1 ≤ a := by omega
  have ha2 : 1 ≤ L-a := by omega
  refine ⟨by omega,?_,?_⟩
  · intro j
    have hc := hgrid j
    have hj := congrFun he j
    change p j = z j+a*d j at hj
    rw [hj] at hc
    exact integer_one_step_in_side n (z j) (d j) a ha1 (hbox0 j).1 (hbox0 j).2
      (hd j) hc.1 hc.2
  · intro j
    have hc := hgrid j
    have hj := congrFun he j
    change p j = z j+a*d j at hj
    have hsample : z j+L*d j+(L-a)*(-d j) = p j := by rw [hj]; ring
    have hstep : z j+L*d j+(-d j) = z j+(L-1)*d j := by ring
    have hunit : -d j = -1 ∨ -d j = 0 ∨ -d j = 1 := by
      rcases hd j with h | h | h <;> simp [h]
    have hh := integer_one_step_in_side n (z j+L*d j) (-d j) (L-a) ha2
      (hboxL j).1 (hboxL j).2 hunit (by simpa only [hsample] using hc.1)
      (by simpa only [hsample] using hc.2)
    simpa only [hstep] using hh

/-- For a rich segment with two exterior integer endpoints in the proven
box, its endpoint difference is exactly (number of nodes + 1) unit steps.
The direction is derived from REAL segment incidence. -/
theorem rich_exterior_segment_length {k : ℕ} (n : ℤ)
    (S : Finset (Fin k → ℤ)) (z z' : Fin k → ℤ) (hn : 4 ≤ n)
    (hc : n-1 ≤ (S.card:ℤ))
    (hout0 : ¬ InIntegerCube n z) (hout1 : ¬ InIntegerCube n z')
    (hbox0 : ∀ j, -1 ≤ z j ∧ z j ≤ n) (hbox1 : ∀ j, -1 ≤ z' j ∧ z' j ≤ n)
    (hS : ∀ p, p ∈ S ↔ InIntegerCube n p ∧
      integerPoint p ∈ segment ℝ (integerPoint z) (integerPoint z')) :
    ∃ d : Fin k → ℤ, (∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1) ∧
      (∃ j, d j ≠ 0) ∧ ∀ j, z' j = z j+((S.card:ℤ)+1)*d j := by
  obtain ⟨A,ha,scale,hscale,hdir⟩ := rich_ray_of_real_segment n S
    (integerPoint z) (integerPoint z') hn hc
    (fun p hp => ((hS p).mp hp).1) (fun p hp => ((hS p).mp hp).2)
  have he : ∀ j, (z' j:ℝ) = (z j:ℝ)+scale*(A.dir j:ℝ) := by
    intro j
    have h := hdir j
    change (z' j:ℝ)-(z j:ℝ) = scale*(A.dir j:ℝ) at h
    linarith
  obtain ⟨L,hL⟩ := unit_line_parameter_integer z A.dir z' scale A.unit A.nonzero he
  have hL0 : 0 < L := by rw [hL] at hscale; exact_mod_cast hscale
  have hz : z' = fun j => z j+L*A.dir j := by
    funext j
    have h := he j
    rw [hL] at h
    exact_mod_cast h
  have hsample := (hS A.base).mp ha
  have houtL : ¬ InIntegerCube n (fun j => z j+L*A.dir j) := by rw [← hz]; exact hout1
  have hboxL : ∀ j, -1 ≤ z j+L*A.dir j ∧ z j+L*A.dir j ≤ n := by
    intro j
    have h := congrFun hz j
    change z' j = z j+L*A.dir j at h
    simpa only [h] using hbox1 j
  have hseg : integerPoint A.base ∈ segment ℝ (integerPoint z)
      (integerPoint (fun j => z j+L*A.dir j)) := by rw [← hz]; exact hsample.2
  obtain ⟨hL2,hfirst,hlast⟩ := unit_segment_inward_nodes n L z A.dir A.base hL0
    A.unit A.nonzero hout0 houtL hbox0 hboxL hsample.1 hseg
  have hcard : (S.card:ℤ) = L-1 := exterior_segment_card n L z A.dir S hL2 A.unit A.nonzero
    hout0 houtL hfirst hlast (by intro p; rw [← hz]; exact hS p)
  refine ⟨A.dir,A.unit,A.nonzero,?_⟩
  intro j
  have h := congrFun hz j
  change z' j = z j+L*A.dir j at h
  have hlen : (S.card:ℤ)+1 = L := by omega
  simpa only [hlen] using h

/-- The modular step used by the external-turn invariant now follows
from the exact geometric node count, not from an assumed length. -/
theorem rich_exterior_segment_modular_step {k : ℕ} (n : ℤ)
    (S : Finset (Fin k → ℤ)) (z z' : Fin k → ℤ) (hn : 4 ≤ n)
    (hc : (S.card:ℤ) = n-1)
    (hout0 : ¬ InIntegerCube n z) (hout1 : ¬ InIntegerCube n z')
    (hbox0 : ∀ j, -1 ≤ z j ∧ z j ≤ n) (hbox1 : ∀ j, -1 ≤ z' j ∧ z' j ≤ n)
    (hS : ∀ p, p ∈ S ↔ InIntegerCube n p ∧
      integerPoint p ∈ segment ℝ (integerPoint z) (integerPoint z')) :
    ∃ d : Fin k → ℤ, ∀ j, z' j = z j+n*d j := by
  obtain ⟨d,_,_,hd⟩ := rich_exterior_segment_length n S z z' hn hc.ge
    hout0 hout1 hbox0 hbox1 hS
  refine ⟨d,?_⟩
  intro j
  simpa [hc] using hd j

end Ripa

/-! Local geometry for the ternary cube. All parameters are real and
the dimension is unrestricted. Directions are differences of two nodes;
neither primitiveness nor integer turning points is assumed. -/
namespace Ripa

set_option maxHeartbeats 2000000 in
/-- A nonzero two-coordinate determinant divisible by 3 forces two
outward, two-node ternary rays to start at their shared endpoint.
There are only five possible values of each direction coordinate.
The finite split below leaves 80 nonzero determinants divisible by 3;
each surviving case is an inequality over arbitrary real parameters. -/
theorem ternary_bad_determinant (a b c f d e g h : ℤ) (s t : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 2) (had : 0 ≤ a+d ∧ a+d ≤ 2)
    (hb : 0 ≤ b ∧ b ≤ 2) (hbe : 0 ≤ b+e ∧ b+e ≤ 2)
    (hc : 0 ≤ c ∧ c ≤ 2) (hcg : 0 ≤ c+g ∧ c+g ≤ 2)
    (hf : 0 ≤ f ∧ f ≤ 2) (hfh : 0 ≤ f+h ∧ f+h ≤ 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : (a:ℝ)-s*d = (b:ℝ)-t*e)
    (hy : (c:ℝ)-s*g = (f:ℝ)-t*h)
    (hn : d*h-e*g ≠ 0) (hm : ((d*h-e*g:ℤ):ZMod 3) = 0) :
    s = 0 ∧ t = 0 := by
  have hdiv : (3:ℤ) ∣ d*h-e*g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hm
  have hd : -2 ≤ d ∧ d ≤ 2 := by omega
  have he : -2 ≤ e ∧ e ≤ 2 := by omega
  have hg : -2 ≤ g ∧ g ≤ 2 := by omega
  have hh : -2 ≤ h ∧ h ≤ 2 := by omega
  have haR : (0:ℝ) ≤ a ∧ (a:ℝ) ≤ 2 := by exact_mod_cast ha
  have hadR : (0:ℝ) ≤ (a:ℝ)+d ∧ (a:ℝ)+d ≤ 2 := by exact_mod_cast had
  have hbR : (0:ℝ) ≤ b ∧ (b:ℝ) ≤ 2 := by exact_mod_cast hb
  have hbeR : (0:ℝ) ≤ (b:ℝ)+e ∧ (b:ℝ)+e ≤ 2 := by exact_mod_cast hbe
  have hcR : (0:ℝ) ≤ c ∧ (c:ℝ) ≤ 2 := by exact_mod_cast hc
  have hcgR : (0:ℝ) ≤ (c:ℝ)+g ∧ (c:ℝ)+g ≤ 2 := by exact_mod_cast hcg
  have hfR : (0:ℝ) ≤ f ∧ (f:ℝ) ≤ 2 := by exact_mod_cast hf
  have hfhR : (0:ℝ) ≤ (f:ℝ)+h ∧ (f:ℝ)+h ≤ 2 := by exact_mod_cast hfh
  obtain ⟨hd0,hd1⟩ := hd
  obtain ⟨he0,he1⟩ := he
  obtain ⟨hg0,hg1⟩ := hg
  obtain ⟨hh0,hh1⟩ := hh
  interval_cases d <;> interval_cases e <;> interval_cases g <;> interval_cases h
  all_goals try norm_num at hn
  all_goals norm_num at hdiv
  all_goals push_cast at hx hy hadR hbeR hcgR hfhR
  all_goals constructor <;> linarith

end Ripa

namespace Ripa

def ternaryPoint {k : ℕ} (p : Fin k → ℤ) : Fin k → ZMod 3 := fun j => (p j:ZMod 3)

/-- Reduction is injective on the original ternary grid. -/
theorem ternary_point_injective_on_grid {k : ℕ} (p q : Fin k → ℤ)
    (hp : InIntegerCube 3 p) (hq : InIntegerCube 3 q)
    (he : ternaryPoint p = ternaryPoint q) : p = q := by
  funext j
  have h := congrFun he j
  change (p j:ZMod 3) = (q j:ZMod 3) at h
  have hpj := hp j
  have hqj := hq j
  have hv := congrArg ZMod.val h
  have hcast := congrArg (fun a : ℕ => (a:ℤ)) hv
  rw [ZMod.val_intCast,ZMod.val_intCast] at hcast
  norm_num only [Nat.cast_ofNat] at hcast
  rwa [Int.emod_eq_of_lt hpj.1 hpj.2,Int.emod_eq_of_lt hqj.1 hqj.2] at hcast

def ternaryLine {k : ℕ} (a d : Fin k → ℤ) : Finset (Fin k → ZMod 3) :=
  Finset.univ.image (fun t : ZMod 3 => fun j => (a j:ZMod 3)+t*(d j:ZMod 3))

theorem ternary_line_card_le {k : ℕ} (a d : Fin k → ℤ) :
    (ternaryLine a d).card ≤ 3 := by
  exact (Finset.card_image_le).trans (by simp [ZMod.card])

/-- Real collinearity of integer nodes can be reduced modulo 3 using
one direction coordinate that is nonzero in the field. -/
theorem ternary_line_contains_real_node {k : ℕ} (a d p : Fin k → ℤ)
    (i : Fin k) (hi : (d i:ZMod 3) ≠ 0) (t : ℝ)
    (hp : ∀ j, (p j:ℝ) = (a j:ℝ)+t*(d j:ℝ)) :
    ternaryPoint p ∈ ternaryLine a d := by
  apply Finset.mem_image.mpr
  refine ⟨((p i:ZMod 3)-(a i:ZMod 3))/(d i:ZMod 3),Finset.mem_univ _,?_⟩
  funext j
  have heR : ((p j:ℝ)-(a j:ℝ))*(d i:ℝ) =
      ((p i:ℝ)-(a i:ℝ))*(d j:ℝ) := by rw [hp j,hp i]; ring
  have heI : (p j-a j)*d i = (p i-a i)*d j := by exact_mod_cast heR
  have he := congrArg (fun z : ℤ => (z:ZMod 3)) heI
  push_cast at he
  change (a j:ZMod 3)+(((p i:ZMod 3)-(a i:ZMod 3))/(d i:ZMod 3))*(d j:ZMod 3) = (p j:ZMod 3)
  field_simp
  linear_combination -he

/-- An invertible two-coordinate determinant gives an intersection of
the reduced affine lines. The real intersection need not be integral. -/
theorem ternary_intersection_of_good_minor {k : ℕ} (a b d e : Fin k → ℤ)
    (s t : ℝ) (heq : ∀ l, (b l:ℝ)-(a l:ℝ) = -s*(d l:ℝ)+t*(e l:ℝ))
    (i j : Fin k) (hn : ((d i*e j-d j*e i:ℤ):ZMod 3) ≠ 0) :
    ∃ p, p ∈ ternaryLine a d ∧ p ∈ ternaryLine b e := by
  let D : ℤ := d i*e j-d j*e i
  let X : ℤ := (b i-a i)*e j-(b j-a j)*e i
  let Y : ℤ := (b i-a i)*d j-(b j-a j)*d i
  have hD : (D:ZMod 3) ≠ 0 := hn
  have hcoord : ∀ l, (D:ZMod 3)*((b l:ZMod 3)-(a l:ZMod 3)) =
      (X:ZMod 3)*(d l:ZMod 3)-(Y:ZMod 3)*(e l:ZMod 3) := by
    intro l
    have hR : ((d i:ℝ)*(e j:ℝ)-(d j:ℝ)*(e i:ℝ))*((b l:ℝ)-(a l:ℝ)) =
        (((b i:ℝ)-(a i:ℝ))*(e j:ℝ)-((b j:ℝ)-(a j:ℝ))*(e i:ℝ))*(d l:ℝ)-
        (((b i:ℝ)-(a i:ℝ))*(d j:ℝ)-((b j:ℝ)-(a j:ℝ))*(d i:ℝ))*(e l:ℝ) := by
      rw [heq l,heq i,heq j]
      ring
    have hI : D*(b l-a l) = X*d l-Y*e l := by
      dsimp [D,X,Y]
      exact_mod_cast hR
    exact_mod_cast congrArg (fun z : ℤ => (z:ZMod 3)) hI
  let p : Fin k → ZMod 3 := fun l => (a l:ZMod 3)+((X:ZMod 3)/(D:ZMod 3))*(d l:ZMod 3)
  refine ⟨p,Finset.mem_image.mpr ⟨(X:ZMod 3)/(D:ZMod 3),Finset.mem_univ _,rfl⟩,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(Y:ZMod 3)/(D:ZMod 3),Finset.mem_univ _,?_⟩
  funext l
  dsimp [p]
  have h := hcoord l
  field_simp
  linear_combination h

/-- Collinear real supports give intersecting completed field lines as
well; no noncollinearity restriction is left in the final turn lemma. -/
theorem ternary_intersection_of_zero_minors {k : ℕ} (a b d e : Fin k → ℤ)
    (s t : ℝ) (heq : ∀ l, (b l:ℝ)-(a l:ℝ) = -s*(d l:ℝ)+t*(e l:ℝ))
    (i : Fin k) (hi : (d i:ZMod 3) ≠ 0)
    (hminor : ∀ j, d i*e j-d j*e i = 0) :
    ∃ p, p ∈ ternaryLine a d ∧ p ∈ ternaryLine b e := by
  refine ⟨ternaryPoint b,?_,?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨((b i:ZMod 3)-(a i:ZMod 3))/(d i:ZMod 3),Finset.mem_univ _,?_⟩
    funext j
    have hR : ((b j:ℝ)-(a j:ℝ))*(d i:ℝ) =
        ((b i:ℝ)-(a i:ℝ))*(d j:ℝ) := by
      have hh : (d i:ℝ)*(e j:ℝ)-(d j:ℝ)*(e i:ℝ) = 0 := by exact_mod_cast hminor j
      rw [heq j,heq i]
      linear_combination t*hh
    have hI : (b j-a j)*d i = (b i-a i)*d j := by exact_mod_cast hR
    have hF := congrArg (fun z : ℤ => (z:ZMod 3)) hI
    push_cast at hF
    change (a j:ZMod 3)+(((b i:ZMod 3)-(a i:ZMod 3))/(d i:ZMod 3))*(d j:ZMod 3) = (b j:ZMod 3)
    field_simp
    linear_combination -hF
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by ext j; simp [ternaryPoint]⟩

/-- Two distinct shared points determine the same affine field line. -/
theorem ternary_line_subset_of_two_shared {k : ℕ} (a d b e : Fin k → ℤ)
    (p q : Fin k → ZMod 3) (hpq : p ≠ q)
    (hpa : p ∈ ternaryLine a d) (hqa : q ∈ ternaryLine a d)
    (hpb : p ∈ ternaryLine b e) (hqb : q ∈ ternaryLine b e) :
    ternaryLine a d ⊆ ternaryLine b e := by
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hpa
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hqa
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hpb
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hqb
  have hn : u-t ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    apply hpq
    rw [← ht,← hu,he]
  intro z hz
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
  refine Finset.mem_image.mpr ⟨s+((x-t)/(u-t))*(w-s),Finset.mem_univ _,?_⟩
  funext j
  have h1 := (congrFun ht j).trans (congrFun hs j).symm
  have h2 := (congrFun hu j).trans (congrFun hw j).symm
  have h3 := congrFun hx j
  change (a j:ZMod 3)+t*(d j:ZMod 3) = (b j:ZMod 3)+s*(e j:ZMod 3) at h1
  change (a j:ZMod 3)+u*(d j:ZMod 3) = (b j:ZMod 3)+w*(e j:ZMod 3) at h2
  change (a j:ZMod 3)+x*(d j:ZMod 3) = z j at h3
  change (b j:ZMod 3)+(s+(x-t)/(u-t)*(w-s))*(e j:ZMod 3) = z j
  rw [← h3]
  field_simp
  linear_combination -(u-x)*h1-(x-t)*h2

theorem ternary_completions_unique {k : ℕ} (S : Finset (Fin k → ℤ))
    (a d b e : Fin k → ℤ) (hc : 2 ≤ S.card)
    (hgrid : ∀ p ∈ S, InIntegerCube 3 p)
    (hA : ∀ p ∈ S, ternaryPoint p ∈ ternaryLine a d)
    (hB : ∀ p ∈ S, ternaryPoint p ∈ ternaryLine b e) :
    ternaryLine a d = ternaryLine b e := by
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hn : ternaryPoint p ≠ ternaryPoint q := by
    intro h
    exact hne (ternary_point_injective_on_grid p q (hgrid p hp) (hgrid q hq) h)
  apply Finset.Subset.antisymm
  · exact ternary_line_subset_of_two_shared a d b e _ _ hn (hA p hp) (hA q hq) (hB p hp) (hB q hq)
  · exact ternary_line_subset_of_two_shared b e a d _ _ hn (hB p hp) (hB q hq) (hA p hp) (hA q hq)

end Ripa

namespace Ripa

/-- Two ternary grid nodes, oriented away from a real endpoint. The
base may be any nearer sample, not necessarily the first grid node. -/
structure TernaryRay (k : ℕ) (v : Fin k → ℝ) where
  base : Fin k → ℤ
  dir : Fin k → ℤ
  base_in_cube : InIntegerCube 3 base
  far_in_cube : InIntegerCube 3 (fun j => base j+dir j)
  nonzero : ∃ j, dir j ≠ 0
  parameter : ℝ
  parameter_nonneg : 0 ≤ parameter
  vertex_eq : ∀ j, v j = (base j:ℝ)-parameter*(dir j:ℝ)

/-- Ordering two genuine segment parameters constructs the ray data,
including a positive direction scale. -/
theorem ternary_ray_of_ordered_samples {k : ℕ} (v u : Fin k → ℝ)
    (p q : Fin k → ℤ) (s t : ℝ) (hp : InIntegerCube 3 p) (hq : InIntegerCube 3 q)
    (hne : p ≠ q) (hs : 0 ≤ s) (hst : s < t)
    (hps : ∀ j, (p j:ℝ) = v j+s*(u j-v j))
    (hqt : ∀ j, (q j:ℝ) = v j+t*(u j-v j)) :
    ∃ A : TernaryRay k v, ∃ c : ℝ, 0 < c ∧
      ∀ j, u j-v j = c*(A.dir j:ℝ) := by
  have hn : t-s ≠ 0 := by linarith
  have hdiff : ∀ j, (q j:ℝ)-(p j:ℝ) = (t-s)*(u j-v j) := by
    intro j
    rw [hqt j,hps j]
    ring
  let A : TernaryRay k v := {
    base := p
    dir := fun j => q j-p j
    base_in_cube := hp
    far_in_cube := by simpa using hq
    nonzero := by
      by_contra h
      push Not at h
      apply hne
      funext j
      exact (sub_eq_zero.mp (h j)).symm
    parameter := s/(t-s)
    parameter_nonneg := div_nonneg hs (by linarith)
    vertex_eq := by
      intro j
      push_cast
      rw [hdiff j]
      field_simp
      nlinarith only [hps j]
  }
  refine ⟨A,1/(t-s),by positivity,?_⟩
  intro j
  change u j-v j = (1/(t-s))*((q j-p j:ℤ):ℝ)
  push_cast
  rw [hdiff j]
  field_simp

/-- Every real segment containing two distinct ternary grid nodes
provides a ray. Degenerate real segments are excluded by the two nodes,
not by an additional geometric assumption. -/
theorem ternary_ray_of_real_segment {k : ℕ} (S : Finset (Fin k → ℤ))
    (v u : Fin k → ℝ) (hc : 2 ≤ S.card)
    (hgrid : ∀ p ∈ S, InIntegerCube 3 p)
    (hseg : ∀ p ∈ S, integerPoint p ∈ segment ℝ v u) :
    ∃ A : TernaryRay k v, ∃ c : ℝ, 0 < c ∧
      ∀ j, u j-v j = c*(A.dir j:ℝ) := by
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨s,hs,_,hps⟩ := integer_point_segment_parameter v u p (hseg p hp)
  obtain ⟨t,ht,_,hqt⟩ := integer_point_segment_parameter v u q (hseg q hq)
  have hst : s ≠ t := by
    intro h
    apply hne
    funext j
    have hh : (p j:ℝ) = (q j:ℝ) := by rw [hps j,hqt j,h]
    exact_mod_cast hh
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact ternary_ray_of_ordered_samples v u p q s t (hgrid p hp) (hgrid q hq)
      hne hs hlt hps hqt
  · exact ternary_ray_of_ordered_samples v u q p t s (hgrid q hq) (hgrid p hp)
      hne.symm ht hgt hqt hps

end Ripa

namespace Ripa

theorem ternary_ray_nonzero_mod3 {k : ℕ} {v : Fin k → ℝ} (A : TernaryRay k v) :
    ∃ i, (A.dir i:ZMod 3) ≠ 0 := by
  obtain ⟨i,hi⟩ := A.nonzero
  refine ⟨i,?_⟩
  have ha := A.base_in_cube i
  have hb := A.far_in_cube i
  change 0 ≤ A.base i+A.dir i ∧ A.base i+A.dir i < 3 at hb
  have hlo : -2 ≤ A.dir i := by omega
  have hhi : A.dir i ≤ 2 := by omega
  intro h
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A.dir i) 3).mp h
  apply hi
  norm_num only [Nat.cast_ofNat] at hz
  omega

/-- Completed field lines of two arbitrary two-node ternary rays with
a common REAL endpoint intersect. This includes collinear supports and
all rational or irrational endpoint coordinates. -/
theorem ternary_rays_intersect_mod3 {k : ℕ} {v : Fin k → ℝ}
    (A B : TernaryRay k v) :
    ∃ p, p ∈ ternaryLine A.base A.dir ∧ p ∈ ternaryLine B.base B.dir := by
  have heq : ∀ l, (B.base l:ℝ)-(A.base l:ℝ) =
      -A.parameter*(A.dir l:ℝ)+B.parameter*(B.dir l:ℝ) := by
    intro l
    have ha := A.vertex_eq l
    have hb := B.vertex_eq l
    linarith
  by_cases hex : ∃ i j, A.dir i*B.dir j-A.dir j*B.dir i ≠ 0
  · obtain ⟨i,j,hij⟩ := hex
    by_cases hmod : ((A.dir i*B.dir j-A.dir j*B.dir i:ℤ):ZMod 3) = 0
    · have hg : ∀ (C : TernaryRay k v) l, 0 ≤ C.base l ∧ C.base l ≤ 2 := by
        intro C l
        have h := C.base_in_cube l
        omega
      have hf : ∀ (C : TernaryRay k v) l,
          0 ≤ C.base l+C.dir l ∧ C.base l+C.dir l ≤ 2 := by
        intro C l
        have h := C.far_in_cube l
        change 0 ≤ C.base l+C.dir l ∧ C.base l+C.dir l < 3 at h
        omega
      have hdet : A.dir i*B.dir j-B.dir i*A.dir j ≠ 0 := by simpa [mul_comm] using hij
      have hmod' : ((A.dir i*B.dir j-B.dir i*A.dir j:ℤ):ZMod 3) = 0 := by
        simpa [mul_comm] using hmod
      obtain ⟨hs,ht⟩ := ternary_bad_determinant
        (A.base i) (B.base i) (A.base j) (B.base j)
        (A.dir i) (B.dir i) (A.dir j) (B.dir j) A.parameter B.parameter
        (hg A i) (hf A i) (hg B i) (hf B i)
        (hg A j) (hf A j) (hg B j) (hf B j)
        A.parameter_nonneg B.parameter_nonneg
        ((A.vertex_eq i).symm.trans (B.vertex_eq i))
        ((A.vertex_eq j).symm.trans (B.vertex_eq j)) hdet hmod'
      have hab : A.base = B.base := by
        funext l
        have h := heq l
        rw [hs,ht] at h
        norm_num at h
        exact_mod_cast (sub_eq_zero.mp h).symm
      refine ⟨ternaryPoint A.base,?_,?_⟩
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by ext l; simp [ternaryPoint]⟩
      · rw [hab]
        exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by ext l; simp [ternaryPoint]⟩
    · exact ternary_intersection_of_good_minor A.base B.base A.dir B.dir
        A.parameter B.parameter heq i j hmod
  · push Not at hex
    obtain ⟨i,hi⟩ := ternary_ray_nonzero_mod3 A
    exact ternary_intersection_of_zero_minors A.base B.base A.dir B.dir
      A.parameter B.parameter heq i hi (hex i)

/-- Every lattice node on the actual real segment lies in the completed
field line, even when only two nodes were used to construct the ray. -/
theorem ternary_segment_in_completed_line {k : ℕ} (v u : Fin k → ℝ)
    (A : TernaryRay k v) (c : ℝ)
    (hdir : ∀ j, u j-v j = c*(A.dir j:ℝ)) (p : Fin k → ℤ)
    (hp : integerPoint p ∈ segment ℝ v u) :
    ternaryPoint p ∈ ternaryLine A.base A.dir := by
  obtain ⟨t,_,_,ht⟩ := integer_point_segment_parameter v u p hp
  obtain ⟨i,hi⟩ := ternary_ray_nonzero_mod3 A
  apply ternary_line_contains_real_node A.base A.dir p i hi (t*c-A.parameter)
  intro j
  rw [ht j,hdir j,A.vertex_eq j]
  ring

end Ripa

/-! The residue anchor on a full terminal segment, from real incidence. -/
namespace Ripa

/-- An exterior box coordinate forces an inward unit direction and fixes
the allowable parameter interval to 1,...,n. -/
theorem outside_unit_ray_coordinate {k : ℕ} (n a : ℤ) (z d : Fin k → ℤ)
    (ha : 0 ≤ a) (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hout : ¬ InIntegerCube n z) (hbox : ∀ j, -1 ≤ z j ∧ z j ≤ n)
    (hp : InIntegerCube n (fun j => z j+a*d j)) :
    ∃ j, (z j = -1 ∧ d j = 1) ∨ (z j = n ∧ d j = -1) := by
  have hbad : ∃ j, ¬ (0 ≤ z j ∧ z j < n) := by
    by_contra h
    apply hout
    intro j
    by_contra hj
    exact h ⟨j,hj⟩
  obtain ⟨j,hj⟩ := hbad
  have hb := hbox j
  have hgrid := hp j
  change 0 ≤ z j+a*d j ∧ z j+a*d j < n at hgrid
  refine ⟨j,?_⟩
  rcases hd j with h | h | h <;> rw [h] at hgrid <;> simp only [mul_neg_one,mul_zero,mul_one] at hgrid
  · right; exact ⟨by omega,h⟩
  · omega
  · left; exact ⟨by omega,h⟩

/-- A full collection of nodes on such an integer ray must contain its
n-th node. Completeness of S is not required: n nodes already fill the side. -/
theorem full_unit_ray_anchor {k : ℕ} (n : ℤ) (z d : Fin k → ℤ)
    (S : Finset (Fin k → ℤ)) (hn : 0 < n) (hc : n ≤ (S.card:ℤ))
    (hd : ∀ j, d j = -1 ∨ d j = 0 ∨ d j = 1)
    (hout : ¬ InIntegerCube n z) (hbox : ∀ j, -1 ≤ z j ∧ z j ≤ n)
    (hgrid : ∀ p ∈ S, InIntegerCube n p)
    (hparams : ∀ p ∈ S, ∃ a : ℤ, 0 ≤ a ∧ ∀ j, p j = z j+a*d j) :
    ∃ p ∈ S, ∀ j, p j = z j+n*d j := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨sample,hm⟩ := hne
  obtain ⟨a,ha,he⟩ := hparams sample hm
  have hs : InIntegerCube n (fun j => z j+a*d j) := by
    have hf : sample = fun j => z j+a*d j := funext he
    rw [← hf]
    exact hgrid sample hm
  obtain ⟨j₀,hj⟩ := outside_unit_ray_coordinate n a z d ha hd hout hbox hs
  let param := fun p : Fin k → ℤ => (p j₀-z j₀)*d j₀
  have hnormal : ∀ p ∈ S, ∀ j, p j = z j+param p*d j := by
    intro p hp
    obtain ⟨b,_,hb⟩ := hparams p hp
    have hpiv := hb j₀
    have hp : param p = b := by
      dsimp [param]
      rw [hpiv]
      rcases hj with ⟨_,hdj⟩ | ⟨_,hdj⟩ <;> rw [hdj] <;> ring
    rw [hp]
    exact hb
  have hbounds : ∀ p ∈ S, 1 ≤ param p ∧ param p ≤ n := by
    intro p hp
    have hb := hgrid p hp j₀
    have he := hnormal p hp j₀
    rcases hj with ⟨hz,hdj⟩ | ⟨hz,hdj⟩ <;>
      rw [hz,hdj] at he <;> simp only [mul_one,mul_neg_one] at he <;> omega
  let P := S.image param
  have hsubset : P ⊆ Finset.Icc 1 n := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_Icc.mpr (hbounds p hp)
  have hinj : Set.InjOn param (S : Set (Fin k → ℤ)) := by
    intro p hp q hq he
    funext j
    rw [hnormal p hp j,hnormal q hq j,he]
  have hcard : P.card = S.card := Finset.card_image_of_injOn hinj
  have heq : P = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le hsubset
    have hrange : ((Finset.Icc (1:ℤ) n).card:ℤ) = n := by
      simpa using Int.card_Icc_of_le 1 n (by omega)
    have hcast : ((Finset.Icc (1:ℤ) n).card:ℤ) ≤ (P.card:ℤ) := by rw [hrange,hcard]; exact hc
    exact_mod_cast hcast
  have hnP : n ∈ P := by rw [heq]; exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  obtain ⟨p,hp,hpn⟩ := Finset.mem_image.mp hnP
  refine ⟨p,hp,?_⟩
  intro j
  simpa only [hpn] using hnormal p hp j

/-- A full real segment leaving an exterior integer turn in the proven
box contains a grid node congruent to that turn modulo n. -/
theorem real_full_segment_anchor {k : ℕ} (n : ℤ) (S : Finset (Fin k → ℤ))
    (z : Fin k → ℤ) (u : Fin k → ℝ) (hn : 4 ≤ n) (hc : n ≤ (S.card:ℤ))
    (hout : ¬ InIntegerCube n z) (hbox : ∀ j, -1 ≤ z j ∧ z j ≤ n)
    (hgrid : ∀ p ∈ S, InIntegerCube n p)
    (hseg : ∀ p ∈ S, integerPoint p ∈ segment ℝ (integerPoint z) u) :
    ∃ p ∈ S, ∃ d : Fin k → ℤ, ∀ j, p j = z j+n*d j := by
  obtain ⟨A,_,scale,hscale,hdir⟩ := rich_ray_of_real_segment n S (integerPoint z) u
    hn (by omega) hgrid hseg
  have hparams : ∀ p ∈ S, ∃ a : ℤ, 0 ≤ a ∧ ∀ j, p j = z j+a*A.dir j := by
    intro p hp
    obtain ⟨t,ht,_,he⟩ := integer_point_segment_parameter (integerPoint z) u p (hseg p hp)
    have hpR : ∀ j, (p j:ℝ) = (z j:ℝ)+(t*scale)*(A.dir j:ℝ) := by
      intro j
      have h := he j
      rw [hdir j] at h
      change (p j:ℝ) = (z j:ℝ)+t*(scale*(A.dir j:ℝ)) at h
      nlinarith only [h]
    obtain ⟨a,ha⟩ := unit_line_parameter_integer z A.dir p (t*scale) A.unit A.nonzero hpR
    have ha0 : 0 ≤ a := by
      have h : (0:ℝ) ≤ (a:ℝ) := by rw [← ha]; positivity
      exact_mod_cast h
    refine ⟨a,ha0,?_⟩
    intro j
    have h := hpR j
    rw [ha] at h
    exact_mod_cast h
  obtain ⟨p,hp,he⟩ := full_unit_ray_anchor n z A.dir S (by omega) hc A.unit hout hbox hgrid hparams
  exact ⟨p,hp,A.dir,he⟩

end Ripa

namespace Ripa

/-- All grid nodes of the actual closed real segment, not a sample. -/
def ExactSegmentNodes {k : ℕ} (n : ℤ) (S : Finset (Fin k → ℤ))
    (v u : Fin k → ℝ) : Prop :=
  ∀ p, p ∈ S ↔ InIntegerCube n p ∧ integerPoint p ∈ segment ℝ v u

/-- The elementary line capacity follows from an injective coordinate. -/
theorem integer_line_card_le {k : ℕ} (n : ℤ) (S : Finset (Fin k → ℤ))
    (v w : Fin k → ℝ) (j₀ : Fin k) (hn : 0 ≤ n) (hw : w j₀ ≠ 0)
    (hgrid : ∀ p ∈ S, InIntegerCube n p)
    (hline : ∀ p ∈ S, OnIntegerLine v w p) : (S.card:ℤ) ≤ n := by
  classical
  have hi : (S.image (fun p => p j₀)).card = S.card :=
    Finset.card_image_of_injOn (line_coordinate_injective S v w j₀ hw hline)
  have hs : S.image (fun p => p j₀) ⊆ Finset.Icc 0 (n-1) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hg := hgrid p hp j₀
    exact Finset.mem_Icc.mpr ⟨hg.1,by omega⟩
  have hc := Finset.card_le_card hs
  rw [hi] at hc
  have hr : ((Finset.Icc (0:ℤ) (n-1)).card:ℤ) = n := by
    simpa using Int.card_Icc_of_le 0 (n-1) (by omega)
  have hh : (S.card:ℤ) ≤ ((Finset.Icc (0:ℤ) (n-1)).card:ℤ) := by exact_mod_cast hc
  omega

/-- Disjoint rich node sets on consecutive segments exclude collinearity. -/
theorem disjoint_rich_segments_noncollinear {k : ℕ} (n : ℤ)
    (S T : Finset (Fin k → ℤ)) (v u w : Fin k → ℝ) (hn : 4 ≤ n)
    (hcS : n-1 ≤ (S.card:ℤ)) (hcT : n-1 ≤ (T.card:ℤ))
    (hgS : ∀ p ∈ S, InIntegerCube n p) (hgT : ∀ p ∈ T, InIntegerCube n p)
    (hsS : ∀ p ∈ S, integerPoint p ∈ segment ℝ v u)
    (hsT : ∀ p ∈ T, integerPoint p ∈ segment ℝ v w) (hdis : Disjoint S T) :
    ¬ ∃ c : ℝ, ∀ j, u j-v j = c*(w j-v j) := by
  classical
  rintro ⟨c,hc⟩
  let dir := fun j => w j-v j
  have hlineT : ∀ p ∈ T, OnIntegerLine v dir p := by
    intro p hp
    obtain ⟨t,_,_,ht⟩ := integer_point_segment_parameter v w p (hsT p hp)
    exact ⟨t,ht⟩
  have hlineS : ∀ p ∈ S, OnIntegerLine v dir p := by
    intro p hp
    obtain ⟨t,_,_,ht⟩ := integer_point_segment_parameter v u p (hsS p hp)
    refine ⟨t*c,?_⟩
    intro j
    have h := ht j
    rw [hc j] at h
    change (p j:ℝ) = v j+(t*c)*(w j-v j)
    nlinarith only [h]
  obtain ⟨j,hj⟩ := line_has_nonzero_coordinate T v dir (by omega) hlineT
  have hbound := integer_line_card_le n (S ∪ T) v dir j (by omega) hj
    (by intro p hp; rcases Finset.mem_union.mp hp with hs | ht
        · exact hgS p hs
        · exact hgT p ht)
    (by intro p hp; rcases Finset.mem_union.mp hp with hs | ht
        · exact hlineS p hs
        · exact hlineT p ht)
  rw [Finset.card_union_of_disjoint hdis,Nat.cast_add] at hbound
  omega

/-- A turn of consecutive rich segments with NO shared grid node must
be exterior, integer and inside the derived box. Completeness of both
node sets is essential to infer exteriority. -/
theorem disjoint_rich_real_turn {k : ℕ} (n : ℤ)
    (S T : Finset (Fin k → ℤ)) (v u w : Fin k → ℝ) (hn : 4 ≤ n)
    (hcS : n-1 ≤ (S.card:ℤ)) (hcT : n-1 ≤ (T.card:ℤ))
    (hS : ExactSegmentNodes n S v u) (hT : ExactSegmentNodes n T v w)
    (hdis : Disjoint S T) :
    ∃ z : Fin k → ℤ, (∀ j, v j = (z j:ℝ)) ∧ ¬ InIntegerCube n z ∧
      (∀ j, -1 ≤ z j ∧ z j ≤ n) := by
  have hgS := fun p hp => ((hS p).mp hp).1
  have hgT := fun p hp => ((hT p).mp hp).1
  have hsS := fun p hp => ((hS p).mp hp).2
  have hsT := fun p hp => ((hT p).mp hp).2
  have hturn := disjoint_rich_segments_noncollinear n S T v u w hn hcS hcT hgS hgT hsS hsT hdis
  obtain ⟨A,B,_,_,hne⟩ := rich_rays_of_noncollinear_segments n S T v u w
    hn hcS hcT hgS hgT hsS hsT hturn
  obtain ⟨z,hz⟩ := rich_turn_integer hn A B hne
  have hv : integerPoint z = v := by funext j; exact (hz j).symm
  have hzout : ¬ InIntegerCube n z := by
    intro hzgrid
    have hs : z ∈ S := (hS z).mpr ⟨hzgrid,by rw [hv]; exact left_mem_segment ℝ v u⟩
    have ht : z ∈ T := (hT z).mpr ⟨hzgrid,by rw [hv]; exact left_mem_segment ℝ v w⟩
    exact Finset.disjoint_left.mp hdis hs ht
  exact ⟨z,hz,hzout,rich_turn_box hn A B hne z hz hzout⟩

/-- Exact node sets do not depend on which endpoint is named first. -/
theorem exact_segment_nodes_symm {k : ℕ} (n : ℤ) (S : Finset (Fin k → ℤ))
    (v u : Fin k → ℝ) (h : ExactSegmentNodes n S v u) : ExactSegmentNodes n S u v := by
  intro p
  simpa only [segment_symm ℝ u v] using h p

/-- Full-to-full external-turn invariant for an arbitrary real chain.
The intermediate lengths, integer turns, box and residue anchors are all
derived from actual node sets. No turn normal form is an input premise. -/
theorem real_external_run_common_node {k : ℕ} (n : ℤ) (r : ℕ)
    (v : ℕ → Fin k → ℝ) (S : ℕ → Finset (Fin k → ℤ)) (hn : 4 ≤ n)
    (hS : ∀ i, i ≤ r+1 → ExactSegmentNodes n (S i) (v i) (v (i+1)))
    (hfull0 : (S 0).card = n.toNat) (hfull1 : (S (r+1)).card = n.toNat)
    (hmid : ∀ i, i < r → ((S (i+1)).card:ℤ) = n-1)
    (hdis : ∀ i, i ≤ r → Disjoint (S i) (S (i+1))) :
    ∃ p, p ∈ S 0 ∧ p ∈ S (r+1) := by
  classical
  have hncast : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hc0 : ((S 0).card:ℤ) = n := by rw [hfull0,hncast]
  have hc1 : ((S (r+1)).card:ℤ) = n := by rw [hfull1,hncast]
  have hrich : ∀ i, i ≤ r+1 → n-1 ≤ ((S i).card:ℤ) := by
    intro i hi
    by_cases h0 : i = 0
    · subst i; omega
    by_cases h1 : i = r+1
    · subst i; omega
    have he := hmid (i-1) (by omega)
    have heq : i-1+1 = i := by omega
    rw [heq] at he
    omega
  have hturns : ∀ i : ℕ, ∃ z : Fin k → ℤ, i ≤ r →
      (∀ j, v (i+1) j = (z j:ℝ)) ∧ ¬ InIntegerCube n z ∧
      (∀ j, -1 ≤ z j ∧ z j ≤ n) := by
    intro i
    by_cases hi : i ≤ r
    · obtain ⟨z,hz⟩ := disjoint_rich_real_turn n (S i) (S (i+1)) (v (i+1)) (v i) (v (i+2))
        hn (hrich i (by omega)) (hrich (i+1) (by omega))
        (exact_segment_nodes_symm n (S i) (v i) (v (i+1)) (hS i (by omega)))
        (by simpa [Nat.add_assoc] using hS (i+1) (by omega)) (hdis i hi)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => 0,fun hh => False.elim (hi hh)⟩
  choose z hz using hturns
  have hv : ∀ i, i ≤ r → v (i+1) = integerPoint (z i) := by
    intro i hi
    funext j
    exact (hz i hi).1 j
  have hsteps : ∀ i, ∃ d : Fin k → ℤ, i < r → ∀ j, z (i+1) j = z i j+n*d j := by
    intro i
    by_cases hi : i < r
    · have hnode : ∀ p, p ∈ S (i+1) ↔ InIntegerCube n p ∧ integerPoint p ∈
          segment ℝ (integerPoint (z i)) (integerPoint (z (i+1))) := by
        intro p
        have he := hS (i+1) (by omega) p
        rw [hv i (by omega),hv (i+1) (by omega)] at he
        exact he
      obtain ⟨d,hd⟩ := rich_exterior_segment_modular_step n (S (i+1)) (z i) (z (i+1))
        hn (hmid i hi) (hz i (by omega)).2.1 (hz (i+1) (by omega)).2.1
        (hz i (by omega)).2.2 (hz (i+1) (by omega)).2.2 hnode
      exact ⟨d,fun _ => hd⟩
    · exact ⟨fun _ => 0,fun hh => False.elim (hi hh)⟩
  choose d hd using hsteps
  have hstart : ExactSegmentNodes n (S 0) (integerPoint (z 0)) (v 0) := by
    have he := exact_segment_nodes_symm n (S 0) (v 0) (v 1) (hS 0 (by omega))
    simpa only [hv 0 (by omega)] using he
  have hend : ExactSegmentNodes n (S (r+1)) (integerPoint (z r)) (v (r+2)) := by
    have he := hS (r+1) (by omega)
    rw [hv r (by omega)] at he
    simpa [Nat.add_assoc] using he
  obtain ⟨p,hp,u,hu⟩ := real_full_segment_anchor n (S 0) (z 0) (v 0) hn hc0.ge
    (hz 0 (by omega)).2.1 (hz 0 (by omega)).2.2
    (fun p hp => ((hstart p).mp hp).1) (fun p hp => ((hstart p).mp hp).2)
  obtain ⟨q,hq,w,hw⟩ := real_full_segment_anchor n (S (r+1)) (z r) (v (r+2)) hn hc1.ge
    (hz r (by omega)).2.1 (hz r (by omega)).2.2
    (fun p hp => ((hend p).mp hp).1) (fun p hp => ((hend p).mp hp).2)
  have hpq := external_run_common_node n z d r p q u w hd
    ((hstart p).mp hp).1 ((hend q).mp hq).1 hu hw
  exact ⟨p,hp,hpq ▸ hq⟩

end Ripa

/-! A short induction alternative to witness forests for the capacity
inequality. These statements apply to arbitrary families of finite sets. -/
namespace Ripa
variable {α : Type*} [DecidableEq α]

theorem block_shift (A : ℕ → Finset α) (a l : ℕ) :
    block (fun i => A (a+i)) 0 l = block A a (a+l) := by
  ext p
  simp only [block,Finset.mem_biUnion,Finset.mem_Ico]
  constructor
  · rintro ⟨i,⟨_,hi⟩,hp⟩
    exact ⟨a+i,⟨by omega,by omega⟩,hp⟩
  · rintro ⟨i,⟨ha,hi⟩,hp⟩
    refine ⟨i-a,⟨Nat.zero_le _,by omega⟩,?_⟩
    have he : a+(i-a) = i := by omega
    simpa only [he] using hp

def ProperBlockBounds (A : ℕ → Finset α) (m d : ℕ) : Prop :=
  ∀ a b, a ≤ b → b ≤ m → b-a < m → (block A a b).card ≤ (b-a)*d+1

/-- A least counterexample cannot have any repeated node, even across
nonadjacent segments: cutting between two incidences gives a contradiction. -/
theorem minimal_capacity_pairwise_disjoint (A : ℕ → Finset α) (m d : ℕ)
    (hb : ProperBlockBounds A m d) (hbad : m*d+1 < (block A 0 m).card) :
    ∀ i j, i < j → j < m → Disjoint (A i) (A j) := by
  intro i j hij hj
  have hl := hb 0 j (by omega) (by omega) (by omega)
  have hr := hb j m (by omega) le_rfl (by omega)
  have hs := block_split A (a:=0) (b:=j) (c:=m) (by omega) (by omega)
  have hprod : j*d+(m-j)*d = m*d := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  have htarget : (j*d+1)+((m-j)*d+1) ≤ (block A 0 j ∪ block A j m).card := by
    rw [← hs]
    omega
  obtain ⟨_,_,hdis,_⟩ := tight_union_forces_disjoint (block A 0 j) (block A j m)
    (j*d+1) ((m-j)*d+1) (by simpa using hl) hr htarget
  apply hdis.mono
  · intro p hp
    simp only [block,Finset.mem_biUnion,Finset.mem_Ico]
    exact ⟨i,⟨by omega,hij⟩,hp⟩
  · intro p hp
    simp only [block,Finset.mem_biUnion,Finset.mem_Ico]
    exact ⟨j,⟨le_rfl,hj⟩,hp⟩

/-- A least counterexample cannot contain a piece smaller than the
baseline d: the two complementary blocks absorb its missing point. -/
theorem minimal_capacity_no_poor (A : ℕ → Finset α) (m d : ℕ)
    (hb : ProperBlockBounds A m d) (hbad : m*d+1 < (block A 0 m).card) :
    ∀ i, i < m → d ≤ (A i).card := by
  intro i hi
  by_contra h
  have hsmall : (A i).card < d := by omega
  have hl := hb 0 i (by omega) (by omega) (by omega)
  have hr := hb (i+1) m (by omega) le_rfl (by omega)
  have hs0 := block_split A (a:=0) (b:=i) (c:=m) (by omega) (by omega)
  have hs1 := block_split A (a:=i) (b:=i+1) (c:=m) (by omega) (by omega)
  have hsingle : block A i (i+1) = A i := by simp [block]
  rw [hs1,hsingle] at hs0
  have hu0 := Finset.card_union_le (block A 0 i) (A i ∪ block A (i+1) m)
  have hu1 := Finset.card_union_le (A i) (block A (i+1) m)
  rw [← hs0] at hu0
  have hprod : i*d+(m-(i+1))*d+d = m*d := by
    calc
      _ = (i+(m-(i+1))+1)*d := by ring
      _ = _ := by congr 1; omega
  simp only [Nat.sub_zero] at hl
  omega

/-- With at most one piece exceeding d, the union has the required bound.
This is the final counting step after eliminating minimal counterexamples. -/
theorem block_card_at_most_one_full (A : ℕ → Finset α) (m d : ℕ)
    (hcap : ∀ i, i < m → (A i).card ≤ d+1)
    (hunique : ∀ i j, i < m → j < m → (A i).card = d+1 → (A j).card = d+1 → i = j) :
    (block A 0 m).card ≤ m*d+1 := by
  classical
  have hu : (block A 0 m).card ≤ ∑ i ∈ Finset.range m, (A i).card := by
    simpa [block,Nat.Ico_zero_eq_range] using
      (Finset.card_biUnion_le (s:=Finset.range m) (t:=A))
  by_cases hex : ∃ j, j < m ∧ (A j).card = d+1
  · obtain ⟨j,hj,hfull⟩ := hex
    have hbound : ∀ i ∈ Finset.range m, (A i).card ≤ d+(if i = j then 1 else 0) := by
      intro i hi
      have him := Finset.mem_range.mp hi
      by_cases he : i = j
      · subst i; simpa using hcap j hj
      · have hn : (A i).card ≠ d+1 := by
          intro h
          exact he (hunique i j him hj h hfull)
        simp only [if_neg he,Nat.add_zero]
        have hc := hcap i him
        omega
    have hh := Finset.sum_le_sum hbound
    have he : (∑ i ∈ Finset.range m, (d+(if i = j then 1 else 0))) = m*d+1 := by
      simp [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,hj]
    rw [he] at hh
    omega
  · have hbound : ∀ i ∈ Finset.range m, (A i).card ≤ d := by
      intro i hi
      have him := Finset.mem_range.mp hi
      have hc := hcap i him
      have hn : (A i).card ≠ d+1 := by intro h; exact hex ⟨i,him,h⟩
      omega
    have hh := Finset.sum_le_sum hbound
    simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] at hh
    omega

end Ripa

namespace Ripa

/-- Every real segment, including a degenerate one, contains at most n
nodes of the cubic grid. -/
theorem real_segment_node_card_le {k : ℕ} (n : ℕ) (S : Finset (Fin k → ℤ))
    (v u : Fin k → ℝ) (hn : 1 ≤ n)
    (hgrid : ∀ p ∈ S, InIntegerCube (n:ℤ) p)
    (hseg : ∀ p ∈ S, integerPoint p ∈ segment ℝ v u) : S.card ≤ n := by
  by_cases hc : S.card ≤ 1
  · omega
  let w := fun j => u j-v j
  have hline : ∀ p ∈ S, OnIntegerLine v w p := by
    intro p hp
    obtain ⟨t,_,_,ht⟩ := integer_point_segment_parameter v u p (hseg p hp)
    exact ⟨t,ht⟩
  obtain ⟨j,hj⟩ := line_has_nonzero_coordinate S v w (by omega) hline
  have hh := integer_line_card_le (n:ℤ) S v w j (by omega) hj hgrid hline
  exact_mod_cast hh

/-- In a rich chain with pairwise disjoint node sets there is at most
one full segment. Consecutive full indices are chosen by a finite minimum;
the already formalized real external-run invariant then contradicts
disjointness. -/
theorem disjoint_rich_chain_full_unique {k : ℕ} (n m : ℕ)
    (v : ℕ → Fin k → ℝ) (S : ℕ → Finset (Fin k → ℤ)) (hn : 4 ≤ n)
    (hS : ∀ i, i < m → ExactSegmentNodes (n:ℤ) (S i) (v i) (v (i+1)))
    (hrich : ∀ i, i < m → n-1 ≤ (S i).card)
    (hdis : ∀ i j, i < j → j < m → Disjoint (S i) (S j)) :
    ∀ i j, i < m → j < m → (S i).card = n → (S j).card = n → i = j := by
  classical
  have hcap : ∀ i, i < m → (S i).card ≤ n := by
    intro i hi
    exact real_segment_node_card_le n (S i) (v i) (v (i+1)) (by omega)
      (fun p hp => ((hS i hi p).mp hp).1) (fun p hp => ((hS i hi p).mp hp).2)
  have ordered : ∀ i j, i < j → j < m → (S i).card = n → (S j).card = n → False := by
    intro i j hij hj hfi hfj
    let F := (Finset.Ioc i j).filter (fun b => (S b).card = n)
    have hne : F.Nonempty := ⟨j,by simp [F,hij,hfj]⟩
    let b := F.min' hne
    have hb : b ∈ F := F.min'_mem hne
    have hbdata : i < b ∧ b ≤ j ∧ (S b).card = n := by
      simpa [F,and_assoc] using hb
    have hnfull : ∀ a, i < a → a < b → (S a).card ≠ n := by
      intro a ha hab hfa
      have haF : a ∈ F := by simp [F,ha,show a ≤ j by omega,hfa]
      have hba : b ≤ a := F.min'_le a haF
      omega
    let r := b-i-1
    have hend : i+(r+1) = b := by dsimp [r]; omega
    have hnodes : ∀ a, a ≤ r+1 → ExactSegmentNodes (n:ℤ) (S (i+a))
        (v (i+a)) (v (i+(a+1))) := by
      intro a ha
      have hm : i+a < m := by omega
      simpa [Nat.add_assoc] using hS (i+a) hm
    have hmid : ∀ a, a < r → ((S (i+(a+1))).card:ℤ) = (n:ℤ)-1 := by
      intro a ha
      have hia : i < i+(a+1) := by omega
      have hab : i+(a+1) < b := by omega
      have hm : i+(a+1) < m := by omega
      have hh := hrich (i+(a+1)) hm
      have hc := hcap (i+(a+1)) hm
      have he := hnfull (i+(a+1)) hia hab
      omega
    obtain ⟨p,hp0,hp1⟩ := real_external_run_common_node (n:ℤ) r
      (fun a => v (i+a)) (fun a => S (i+a)) (by omega) hnodes
      (by simpa using hfi) (by simpa only [hend,Int.toNat_natCast] using hbdata.2.2)
      hmid (by intro a ha; exact hdis (i+a) (i+(a+1)) (by omega) (by omega))
    have hp : p ∈ S i := by simpa using hp0
    have hq : p ∈ S b := by simpa only [hend] using hp1
    exact Finset.disjoint_left.mp (hdis i b hbdata.1 (by omega)) hp hq
  intro i j hi hj hfi hfj
  rcases lt_trichotomy i j with hij | he | hji
  · exact False.elim (ordered i j hij hj hfi hfj)
  · exact he
  · exact False.elim (ordered j i hji hi hfj hfi)

/-- Cubic capacity for n≥4 and arbitrary finite dimension, arbitrary real
vertices, self-intersections and degenerate segments. This proof invokes
no capacity premise or enumeration: strong induction supplies all proper
subchain bounds used by MinimalCapacity. -/
theorem real_cubic_capacity {k : ℕ} (n m : ℕ) (hn : 4 ≤ n)
    (v : ℕ → Fin k → ℝ) (S : ℕ → Finset (Fin k → ℤ))
    (hS : ∀ i, i < m → ExactSegmentNodes (n:ℤ) (S i) (v i) (v (i+1))) :
    (block S 0 m).card ≤ m*(n-1)+1 := by
  classical
  induction m using Nat.strong_induction_on generalizing v S with
  | h m ih =>
    have hproper : ProperBlockBounds S m (n-1) := by
      intro a b hab hbm hlen
      have hshift : ∀ i, i < b-a → ExactSegmentNodes (n:ℤ) (S (a+i))
          (v (a+i)) (v (a+(i+1))) := by
        intro i hi
        simpa [Nat.add_assoc] using hS (a+i) (by omega)
      have hcap := ih (b-a) hlen (fun i => v (a+i)) (fun i => S (a+i)) hshift
      rw [block_shift] at hcap
      have he : a+(b-a) = b := by omega
      simpa only [he] using hcap
    by_contra h
    have hbad : m*(n-1)+1 < (block S 0 m).card := by omega
    have hrich := minimal_capacity_no_poor S m (n-1) hproper hbad
    have hdis := minimal_capacity_pairwise_disjoint S m (n-1) hproper hbad
    have hcap : ∀ i, i < m → (S i).card ≤ (n-1)+1 := by
      intro i hi
      have hh := real_segment_node_card_le n (S i) (v i) (v (i+1)) (by omega)
        (fun p hp => ((hS i hi p).mp hp).1) (fun p hp => ((hS i hi p).mp hp).2)
      omega
    have hunique := disjoint_rich_chain_full_unique n m v S hn hS hrich hdis
    have hbound := block_card_at_most_one_full S m (n-1) hcap
      (by intro i j hi hj hfi hfj; apply hunique i j hi hj <;> omega)
    omega

end Ripa

/-! Closing the link to the original finite-grid, arbitrary-real-vertex
covering problem. No externally supplied node sets occur in the final
capacity statement. -/
namespace Ripa

def integerGridPoint {n k : ℕ} (p : Fin k → Fin n) : Fin k → ℤ :=
  fun j => ((p j).val:ℤ)

theorem integer_grid_point_injective (n k : ℕ) :
    Function.Injective (@integerGridPoint n k) := by
  intro p q he
  funext j
  apply Fin.ext
  have h := congrFun he j
  change ((p j).val:ℤ) = ((q j).val:ℤ) at h
  exact_mod_cast h

theorem integer_grid_point_real {n k : ℕ} (p : Fin k → Fin n) :
    integerPoint (integerGridPoint p) = gridPoint p := by
  funext j
  simp [integerPoint,integerGridPoint,gridPoint]

noncomputable def integerSegmentPoints (n k : ℕ) (v : ℕ → Fin k → ℝ) (i : ℕ) :
    Finset (Fin k → ℤ) := by
  classical
  exact (segmentPoints n k v i).image integerGridPoint

/-- The generated finite set contains every grid node of the actual real
segment. Arbitrary integer vectors in the cube are converted back to Fin n. -/
theorem integer_segment_points_exact (n k : ℕ) (v : ℕ → Fin k → ℝ) (i : ℕ) :
    ExactSegmentNodes (n:ℤ) (integerSegmentPoints n k v i) (v i) (v (i+1)) := by
  classical
  intro q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hseg : gridPoint p ∈ segment ℝ (v i) (v (i+1)) := by
      simpa only [segmentPoints,Finset.mem_filter,Finset.mem_univ,true_and] using hp
    refine ⟨?_,?_⟩
    · intro j
      change 0 ≤ ((p j).val:ℤ) ∧ ((p j).val:ℤ) < (n:ℤ)
      exact ⟨by omega,by exact_mod_cast (p j).isLt⟩
    · simpa only [integer_grid_point_real] using hseg
  · rintro ⟨hq,hseg⟩
    let p : Fin k → Fin n := fun j => ⟨(q j).toNat,by have := hq j; omega⟩
    have he : integerGridPoint p = q := by
      funext j
      change (((q j).toNat:ℕ):ℤ) = q j
      exact Int.toNat_of_nonneg (hq j).1
    have hreal : gridPoint p = integerPoint q := by rw [← integer_grid_point_real,he]
    have hp : p ∈ segmentPoints n k v i := by
      simp only [segmentPoints,Finset.mem_filter,Finset.mem_univ,true_and]
      rwa [hreal]
    exact Finset.mem_image.mpr ⟨p,hp,he⟩

/-- Passing from finite grid indices to integer vectors preserves the
union and its exact cardinality. -/
theorem integer_segment_block_card (n k m : ℕ) (v : ℕ → Fin k → ℝ) :
    (block (integerSegmentPoints n k v) 0 m).card =
      (block (segmentPoints n k v) 0 m).card := by
  classical
  have he : block (integerSegmentPoints n k v) 0 m =
      (block (segmentPoints n k v) 0 m).image integerGridPoint := by
    ext q
    simp only [block,Finset.mem_biUnion,integerSegmentPoints,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,p,hp,he⟩
      exact ⟨p,⟨i,hi,hp⟩,he⟩
    · rintro ⟨p,⟨i,hi,hp⟩,he⟩
      exact ⟨i,hi,p,hp,he⟩
  rw [he,Finset.card_image_of_injective _ (integer_grid_point_injective n k)]

/-- The full cubic capacity bound in the project's original real-segment
model, for n≥4 and arbitrary finite dimension. -/
theorem grid_chain_capacity (n k m : ℕ) (v : ℕ → Fin k → ℝ) (hn : 4 ≤ n) :
    (block (segmentPoints n k v) 0 m).card ≤ m*(n-1)+1 := by
  have h := real_cubic_capacity n m hn v (integerSegmentPoints n k v)
    (fun i _ => integer_segment_points_exact n k v i)
  rwa [integer_segment_block_card] at h

/-- Necessary segment count for an actual cover. This consequence has
only the geometric cover and n≥4 as mathematical premises. -/
theorem covering_chain_capacity_bound (n k m : ℕ) (v : ℕ → Fin k → ℝ)
    (hn : 4 ≤ n) (hcover : Covers n k m v) : n^k ≤ m*(n-1)+1 := by
  have hc := grid_chain_capacity n k m v hn
  have he := (covers_iff_block_eq_univ n k m v).mp hcover
  rw [he,Finset.card_univ,grid_index_count] at hc
  exact hc

/-- The classical lower bound 21 is a corollary, not the stronger
computational exclusions of 21 or 22. -/
theorem coverable_four_three_requires_21 (m : ℕ) (h : Coverable 4 3 m) : 21 ≤ m := by
  obtain ⟨v,hv⟩ := h
  have hc := covering_chain_capacity_bound 4 3 m v (by omega) hv
  norm_num at hc
  omega

theorem coverable_five_three_requires_31 (m : ℕ) (h : Coverable 5 3 m) : 31 ≤ m := by
  obtain ⟨v,hv⟩ := h
  have hc := covering_chain_capacity_bound 5 3 m v (by omega) hv
  norm_num at hc
  omega

end Ripa

namespace Ripa

/-- Cardinality bound for a chain of finite sets with consecutive
intersections. This counts all repeated points, regardless of distance. -/
theorem intersecting_block_capacity {α : Type*} [DecidableEq α]
    (A : ℕ → Finset α) (m d : ℕ)
    (hc : ∀ i, i < m → (A i).card ≤ d+1)
    (hi : ∀ i, i+1 < m → ∃ p, p ∈ A i ∧ p ∈ A (i+1)) :
    (block A 0 m).card ≤ m*d+1 := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      simpa [block] using hc 0 (by omega)
    have hprev := ih (fun i h => hc i (by omega)) (fun i h => hi i (by omega))
    have hnew := hc m (by omega)
    obtain ⟨p,hp,hq⟩ := hi (m-1) (by omega)
    have hm1 : m-1+1 = m := by omega
    rw [hm1] at hq
    have hpblock : p ∈ block A 0 m := by
      simp only [block,Finset.mem_biUnion,Finset.mem_Ico]
      exact ⟨m-1,⟨by omega,by omega⟩,hp⟩
    have hnon : 1 ≤ ((block A 0 m) ∩ A m).card := by
      exact Finset.card_pos.mpr ⟨p,Finset.mem_inter.mpr ⟨hpblock,hq⟩⟩
    have hsum := Finset.card_union_add_card_inter (block A 0 m) (A m)
    have he := block_split A (a:=0) (b:=m) (c:=m+1) (by omega) (by omega)
    have hsingle : block A m (m+1) = A m := by simp [block]
    rw [hsingle] at he
    rw [he]
    have hmul : (m+1)*d = m*d+d := by ring
    omega

/-- In a rich ternary chain each segment is completed to a three-point
field line. The construction and its consecutive intersections are
derived from the real chain, not supplied as hypotheses. -/
theorem real_ternary_rich_capacity {k : ℕ} (m : ℕ)
    (v : ℕ → Fin k → ℝ) (S : ℕ → Finset (Fin k → ℤ))
    (hrich : ∀ i, i < m → 2 ≤ (S i).card)
    (hgrid : ∀ i, i < m → ∀ p ∈ S i, InIntegerCube 3 p)
    (hseg : ∀ i, i < m → ∀ p ∈ S i, integerPoint p ∈ segment ℝ (v i) (v (i+1))) :
    (block S 0 m).card ≤ 2*m+1 := by
  classical
  have hex : ∀ i : Fin m, ∃ A : TernaryRay k (v i), ∃ c : ℝ, 0 < c ∧
      ∀ j, v (i.val+1) j-v i j = c*(A.dir j:ℝ) := by
    intro i
    exact ternary_ray_of_real_segment (S i) (v i) (v (i.val+1))
      (hrich i i.isLt) (hgrid i i.isLt) (hseg i i.isLt)
  choose A c hpos hdir using hex
  let C : ℕ → Finset (Fin k → ZMod 3) := fun i =>
    if hi : i < m then ternaryLine (A ⟨i,hi⟩).base (A ⟨i,hi⟩).dir else ∅
  have hC : ∀ i (hi : i < m), C i = ternaryLine (A ⟨i,hi⟩).base (A ⟨i,hi⟩).dir := by
    intro i hi
    simp only [C,dif_pos hi]
  have hcontains : ∀ i, i < m → ∀ p ∈ S i, ternaryPoint p ∈ C i := by
    intro i hi p hp
    rw [hC i hi]
    exact ternary_segment_in_completed_line (v i) (v (i+1)) (A ⟨i,hi⟩)
      (c ⟨i,hi⟩) (hdir ⟨i,hi⟩) p (hseg i hi p hp)
  have hbound : ∀ i, i < m → (C i).card ≤ 2+1 := by
    intro i hi
    rw [hC i hi]
    exact ternary_line_card_le _ _
  have hinter : ∀ i, i+1 < m → ∃ p, p ∈ C i ∧ p ∈ C (i+1) := by
    intro i hi1
    have hi : i < m := by omega
    have hreverse : ∀ p ∈ S i, integerPoint p ∈ segment ℝ (v (i+1)) (v i) := by
      intro p hp
      rw [segment_symm]
      exact hseg i hi p hp
    obtain ⟨B,b,_,hb⟩ := ternary_ray_of_real_segment (S i) (v (i+1)) (v i)
      (hrich i hi) (hgrid i hi) hreverse
    have he : C i = ternaryLine B.base B.dir := by
      rw [hC i hi]
      apply ternary_completions_unique (S i) _ _ _ _ (hrich i hi) (hgrid i hi)
      · intro p hp
        simpa only [hC i hi] using hcontains i hi p hp
      · intro p hp
        exact ternary_segment_in_completed_line (v (i+1)) (v i) B b hb p (hreverse p hp)
    rw [he,hC (i+1) hi1]
    exact ternary_rays_intersect_mod3 B (A ⟨i+1,hi1⟩)
  have hcard := intersecting_block_capacity C m 2 hbound hinter
  have hsub : (block S 0 m).image ternaryPoint ⊆ block C 0 m := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
    have him := (Finset.mem_Ico.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨i,hi,hcontains i him q hqi⟩
  have hinj : Set.InjOn (@ternaryPoint k) (block S 0 m) := by
    intro p hp q hq he
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,hj,hqj⟩ := Finset.mem_biUnion.mp hq
    exact ternary_point_injective_on_grid p q
      (hgrid i (Finset.mem_Ico.mp hi).2 p hpi)
      (hgrid j (Finset.mem_Ico.mp hj).2 q hqj) he
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  omega

/-- Full ternary capacity, with arbitrary real vertices and no richness
assumption. Strong induction excludes a poor segment in a least violation. -/
theorem real_ternary_capacity {k : ℕ} (m : ℕ)
    (v : ℕ → Fin k → ℝ) (S : ℕ → Finset (Fin k → ℤ))
    (hS : ∀ i, i < m → ExactSegmentNodes 3 (S i) (v i) (v (i+1))) :
    (block S 0 m).card ≤ 2*m+1 := by
  classical
  induction m using Nat.strong_induction_on generalizing v S with
  | h m ih =>
    have hproper : ProperBlockBounds S m 2 := by
      intro a b hab hbm hlen
      have hshift : ∀ i, i < b-a → ExactSegmentNodes 3 (S (a+i))
          (v (a+i)) (v (a+(i+1))) := by
        intro i hi
        simpa [Nat.add_assoc] using hS (a+i) (by omega)
      have hcap := ih (b-a) hlen (fun i => v (a+i)) (fun i => S (a+i)) hshift
      rw [block_shift] at hcap
      have he : a+(b-a) = b := by omega
      simpa only [he,Nat.mul_comm] using hcap
    by_contra h
    have hbad : m*2+1 < (block S 0 m).card := by omega
    have hrich := minimal_capacity_no_poor S m 2 hproper hbad
    have hc := real_ternary_rich_capacity m v S hrich
      (fun i hi p hp => ((hS i hi p).mp hp).1)
      (fun i hi p hp => ((hS i hi p).mp hp).2)
    omega

/-- Cubic capacity for every n≥3, in the original model with arbitrary
real vertices and standard closed real segments. -/
theorem grid_chain_capacity_all (n k m : ℕ) (v : ℕ → Fin k → ℝ) (hn : 3 ≤ n) :
    (block (segmentPoints n k v) 0 m).card ≤ m*(n-1)+1 := by
  by_cases he : n = 3
  · subst n
    have h := real_ternary_capacity m v (integerSegmentPoints 3 k v)
      (fun i _ => integer_segment_points_exact 3 k v i)
    rw [integer_segment_block_card] at h
    simpa only [show 3-1 = (2:ℕ) by omega,Nat.mul_comm] using h
  · exact grid_chain_capacity n k m v (by omega)

theorem covering_chain_capacity_bound_all (n k m : ℕ) (v : ℕ → Fin k → ℝ)
    (hn : 3 ≤ n) (hcover : Covers n k m v) : n^k ≤ m*(n-1)+1 := by
  have hc := grid_chain_capacity_all n k m v hn
  rw [(covers_iff_block_eq_univ n k m v).mp hcover,Finset.card_univ,grid_index_count] at hc
  exact hc

end Ripa

namespace InteriorEmitter

private abbrev Grid (k : ℕ) := Fin k → Fin 3
private abbrev Space (k : ℕ) := Fin k → ℝ
private def point {k} (x : Grid k) : Space k := fun i => (x i).val
private def centre (k : ℕ) : Grid k := fun _ => 1
private def opposite {k} (x : Grid k) : Grid k := fun i => ⟨2-(x i).val,by have := (x i).isLt; omega⟩
private noncomputable def nodes {k} (A B : Space k) : Finset (Grid k) := by
  classical
  exact Finset.univ.filter fun x => point x ∈ segment ℝ A B

private theorem mem_nodes {k} {A B : Space k} {x : Grid k} :
    x ∈ nodes A B ↔ point x ∈ segment ℝ A B := by classical simp [nodes]

/-- Two different grid nodes on the same directed segment have an order along that segment. -/
private def ordered {k} (A B : Space k) (x y : Grid k) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    (∀ i, A i = point x i + a*(point x i-point y i)) ∧
    (∀ i, B i = point y i + b*(point y i-point x i))

private theorem ordered_of_params {k} {A B : Space k} {x y : Grid k} {t u : ℝ}
    (ht : 0 ≤ t) (hu : u ≤ 1) (htu : t < u)
    (hx : ∀ i, point x i = (1-t)*A i+t*B i)
    (hy : ∀ i, point y i = (1-u)*A i+u*B i) : ordered A B x y := by
  have h : 0 < u-t := sub_pos.mpr htu
  refine ⟨t/(u-t),(1-u)/(u-t),by positivity,div_nonneg (by linarith) h.le,?_,?_⟩
  · intro i; rw [hx,hy]; field_simp; ring
  · intro i; rw [hx,hy]; field_simp; ring

private theorem order_nodes {k} {A B : Space k} {x y : Grid k}
    (hx : x ∈ nodes A B) (hy : y ∈ nodes A B) (ne : x ≠ y) :
    ordered A B x y ∨ ordered A B y x := by
  rw [mem_nodes,segment_eq_image] at hx hy
  obtain ⟨t,ht,hx⟩ := hx
  obtain ⟨u,hu,hy⟩ := hy
  have ex (i) : point x i = (1-t)*A i+t*B i := (congrFun hx i).symm
  have ey (i) : point y i = (1-u)*A i+u*B i := (congrFun hy i).symm
  rcases lt_trichotomy t u with h | h | h
  · exact Or.inl (ordered_of_params ht.1 hu.2 h ex ey)
  · subst u
    exact (ne (by funext i; apply Fin.ext; have ei := (ex i).trans (ey i).symm; unfold point at ei; exact_mod_cast ei)).elim
  · exact Or.inr (ordered_of_params hu.1 ht.2 h ey ex)

private theorem inner_first {k} {A B : Space k} (hi : ∀ i, 0 < A i ∧ A i < 2)
    {x y : Grid k} (h : ordered A B x y) : x = centre k := by
  obtain ⟨a,b,ha,_,ex,_⟩ := h
  funext i
  have e := ex i
  have h₁ := (hi i).1
  have h₂ := (hi i).2
  generalize hx : x i = u at e ⊢
  generalize hy : y i = v at e
  unfold point at e
  rw [hx,hy] at e
  fin_cases u <;> fin_cases v <;> norm_num [centre] at * <;> linarith

private theorem positive_parameter {k} {A : Space k} {x y : Grid k} {a : ℝ}
    (ha : 0 ≤ a) (ex : ∀i,A i = point x i+a*(point x i-point y i))
    (hA : ∀ z : Grid k, A ≠ point z) : 0 < a := by
  apply lt_of_le_of_ne ha
  rintro h
  apply hA x
  funext i
  simpa [← h] using ex i

private def reflValue (b x : Fin 3) : Fin 3 :=
  if b = 0 then ⟨2-x.val,by have := x.isLt;omega⟩ else x

private theorem refl_involutive : ∀ b x : Fin 3, reflValue b (reflValue b x) = x := by decide

private theorem normalized_inactive (x y : Fin 3) (a : ℝ) (ha : 0<a)
    (h : (1:ℝ) = (x.val:ℝ) + a*((x.val:ℝ) - (y.val:ℝ))) : x=1 ∧ y=1 := by
  fin_cases x <;> fin_cases y <;> norm_num at * <;> linarith

private theorem normalized_equal (x y z w : Fin 3) (a B : ℝ) (ha : 0<a) (hb : 2<B)
    (h : B = (x.val:ℝ) + a*((x.val:ℝ) - (y.val:ℝ)))
    (h' : B = (z.val:ℝ) + a*((z.val:ℝ) - (w.val:ℝ))) : x=z ∧ y=w := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> norm_num at * <;> linarith


private theorem normalized_active (b x y : Fin 3) (a T : ℝ) (hb : b ≠ 1)
    (h : (b.val:ℝ)+T*((b.val:ℝ)-1) = (x.val:ℝ)+a*((x.val:ℝ)-(y.val:ℝ))) :
    2+T = ((reflValue b x).val:ℝ)+a*(((reflValue b x).val:ℝ)-((reflValue b y).val:ℝ)) := by
  fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num [reflValue] at * <;> linarith

private def layer {k} (b : Grid k) (t : Fin 3) : Grid k :=
  fun i => if b i = 1 then 1 else reflValue (b i) t

private theorem layer_centre {k} (b : Grid k) : layer b 1 = centre k := by
  funext i
  have h : ∀ u : Fin 3, (if u=1 then 1 else reflValue u 1) = (1:Fin 3) := by decide
  exact h _
private theorem layer_boundary {k} (b : Grid k) : layer b 2 = b := by
  funext i
  have h : ∀ u : Fin 3, (if u=1 then 1 else reflValue u 2) = u := by decide
  exact h _

private theorem outgoing_layer {k} (b : Grid k) {B C : Space k} {x y : Grid k} {T : ℝ}
    (hT : 0 < T) (hB : ∀i, B i = point b i+T*(point b i-1))
    (j : Fin k) (hj : b j ≠ 1) (order : ordered B C x y) :
    x ∈ Finset.univ.image (layer b) ∧ y ∈ Finset.univ.image (layer b) := by
  classical
  obtain ⟨a,a',ha,_,ex,_⟩ := order
  have nb (z : Grid k) : B ≠ point z := by
    intro h
    have h' := (hB j).symm.trans (congrFun h j)
    unfold point at h'
    generalize hb : b j = u at h' hj
    generalize hz : z j = v at h'
    fin_cases u <;> fin_cases v <;> norm_num at * <;> linarith
  have pos := positive_parameter ha ex nb
  have normed i (bi : b i ≠ 1) := normalized_active (b i) (x i) (y i) a T bi ((hB i).symm.trans (ex i))
  have atj := normed j hj
  have vals (i : Fin k) :
      x i = layer b (reflValue (b j) (x j)) i ∧ y i = layer b (reflValue (b j) (y j)) i := by
    by_cases bi : b i=1
    · have eq := (hB i).symm.trans (ex i)
      unfold point at eq
      rw [bi] at eq
      norm_num at eq
      have inactive := normalized_inactive (x i) (y i) a pos eq
      simpa [layer,bi] using inactive
    · have nr := normalized_equal _ _ _ _ _ _ pos (by linarith : 2<2+T) (normed i bi) atj
      simp only [layer,bi,if_false]
      constructor
      · rw [← nr.1,refl_involutive]
      · rw [← nr.2,refl_involutive]
  exact ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,funext fun i => (vals i).1.symm⟩,
         Finset.mem_image.mpr ⟨_,Finset.mem_univ _,funext fun i => (vals i).2.symm⟩⟩

private theorem prefix_geometry {k} (A B C : Space k) (hi : ∀ i,0<A i ∧ A i<2) :
    (nodes A B).card ≤ 2 ∧
      (((nodes A B) \ (nodes B C)).card ≤ 1 ∨ ((nodes A B) ∪ (nodes B C)).card ≤ 3) := by
  classical
  by_cases hs : (nodes A B).card ≤ 1
  · exact ⟨by omega, Or.inl ((Finset.card_le_card Finset.sdiff_subset).trans hs)⟩
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (nodes A B).card)
  have pair : ∃ b ∈ nodes A B, b ≠ centre k ∧ ordered A B (centre k) b := by
    rcases order_nodes hu hv ne with o | o
    · have hc := inner_first hi o
      exact ⟨v,hv,hc ▸ ne.symm,hc ▸ o⟩
    · have hc := inner_first hi o
      exact ⟨u,hu,hc ▸ ne,hc ▸ o⟩
  obtain ⟨b,hb,bc,o⟩ := pair
  have sub : nodes A B ⊆ {centre k,b} := by
    intro z hz
    by_cases eq : z=b
    · simp [eq]
    rcases order_nodes hz hb eq with o'|o'
    · simp [inner_first hi o']
    · exact (bc (inner_first hi o')).elim
  have atmost := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simp only [Finset.card_singleton] at atmost
  refine ⟨atmost,?_⟩
  obtain ⟨a,T,_,hT,_,hB⟩ := o
  have normB (i) : B i = point b i+T*(point b i-1) := by simpa [point,centre] using hB i
  rcases eq_or_lt_of_le hT with ht | pos
  · left
    have eq : B = point b := funext fun i => by simpa [← ht] using normB i
    have bin : b ∈ nodes B C := by rw [mem_nodes,← eq]; exact left_mem_segment _ _ _
    have sdiff : nodes A B \ nodes B C ⊆ {centre k} := by
      intro z hz
      have m := sub (Finset.mem_sdiff.mp hz).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
      exact m.resolve_right (fun he => (Finset.mem_sdiff.mp hz).2 (he ▸ bin))
    simpa using Finset.card_le_card sdiff
  · right
    by_cases small : (nodes B C).card ≤ 1
    · have h := Finset.card_union_le (nodes A B) (nodes B C); omega
    obtain ⟨j,hj⟩ : ∃j,b j ≠ 1 := by contrapose! bc; exact funext bc
    let line := Finset.univ.image (layer b)
    have hsub : nodes A B ∪ nodes B C ⊆ line := by
      intro z hz
      rcases Finset.mem_union.mp hz with old | next
      · have hz' := sub old
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,layer_centre b⟩
        · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,layer_boundary _⟩
      · obtain ⟨w,hw,ne⟩ := Finset.exists_mem_ne (s := nodes B C) (a := z) (by omega)
        rcases order_nodes next hw ne.symm with o'|o'
        · exact (outgoing_layer b pos normB j hj o').1
        · exact (outgoing_layer b pos normB j hj o').2
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa only [Finset.card_univ,Fintype.card_fin] using h

theorem interior_first_two (k : ℕ) (v : ℕ → Fin k → ℝ) (hi : ∀ i,0 < v 0 i ∧ v 0 i < 2) :
    (Ripa.segmentPoints 3 k v 0).card ≤ 2 ∧
      (((Ripa.segmentPoints 3 k v 0) \ (Ripa.segmentPoints 3 k v 1)).card ≤ 1 ∨
        ((Ripa.segmentPoints 3 k v 0) ∪ (Ripa.segmentPoints 3 k v 1)).card ≤ 3) :=
  prefix_geometry (v 0) (v 1) (v 2) hi

end InteriorEmitter

namespace InteriorEmitter

open Ripa

theorem suffix_capacity {k : ℕ} (v : ℕ → Fin k → ℝ) (a l : ℕ) :
    (block (segmentPoints 3 k v) a (a+l)).card ≤ 2*l+1 := by
  have h := grid_chain_capacity_all 3 k l (fun i => v (a+i)) (by decide)
  change (block (fun i => segmentPoints 3 k v (a+i)) 0 l).card ≤ l*2+1 at h
  rw [block_shift] at h
  omega

theorem interior_capacity {k : ℕ} (v : ℕ → Fin k → ℝ) (m : ℕ)
    (h0 : (segmentPoints 3 k v 0).card ≤ 2)
    (hprefix : ((segmentPoints 3 k v 0) \ (segmentPoints 3 k v 1)).card ≤ 1 ∨
      ((segmentPoints 3 k v 0) ∪ (segmentPoints 3 k v 1)).card ≤ 3) :
    (block (segmentPoints 3 k v) 0 m).card ≤ 2*m := by
  classical
  let A := segmentPoints 3 k v
  change (block A 0 m).card ≤ 2*m
  change (A 0).card ≤ 2 at h0
  change (A 0 \ A 1).card ≤ 1 ∨ (A 0 ∪ A 1).card ≤ 3 at hprefix
  cases m with
  | zero => simp [block]
  | succ r =>
    cases r with
    | zero => simpa [block] using h0
    | succ s =>
      have one : block A 0 1 = A 0 := by simp [block]
      have second : block A 1 2 = A 1 := by simp [block]
      have hs1 := block_split A (a:=0) (b:=1) (c:=s+2) (by omega) (by omega)
      rw [one] at hs1
      rcases hprefix with h|h
      · let B := block A 1 (s+2)
        have sub : A 1 ⊆ B := by
          intro x hx
          simp only [B,block,Finset.mem_biUnion,Finset.mem_Ico]
          exact ⟨1,⟨le_rfl,by omega⟩,hx⟩
        have he : A 0 ∪ B = (A 0 \ A 1) ∪ B := by
          ext x
          simp only [Finset.mem_union,Finset.mem_sdiff]
          by_cases hx : x ∈ A 1
          · simp [hx,sub hx]
          · simp [hx]
        have hb := suffix_capacity v 1 (s+1)
        have hB : B.card ≤ 2*(s+1)+1 := by
          simpa only [B,A,show 1+(s+1)=s+2 by omega] using hb
        have hu := Finset.card_union_le (A 0 \ A 1) B
        rw [hs1,he]
        omega
      · have hs2 := block_split A (a:=1) (b:=2) (c:=s+2) (by omega) (by omega)
        rw [second] at hs2
        rw [hs1,hs2,← Finset.union_assoc]
        have hb : (block A 2 (s+2)).card ≤ 2*s+1 := by
          simpa only [A,show 2+s=s+2 by omega] using suffix_capacity v 2 s
        have hu := Finset.card_union_le (A 0 ∪ A 1) (block A 2 (s+2))
        omega

theorem solution_of_prefix
    (hpref : ∀ (k : ℕ) (v : ℕ → Fin k → ℝ), (∀ i, 0 < v 0 i ∧ v 0 i < 2) →
      (segmentPoints 3 k v 0).card ≤ 2 ∧
      (((segmentPoints 3 k v 0) \ (segmentPoints 3 k v 1)).card ≤ 1 ∨
      ((segmentPoints 3 k v 0) ∪ (segmentPoints 3 k v 1)).card ≤ 3)) :
    type_of% @OMA.S_mo_498659.main := by
  intro k hk p _ hcover hi
  let m := (3^k-1)/2
  let v (i : ℕ) := p ⟨min i m,show min i m < m+1 from Nat.lt_succ_of_le (Nat.min_le_right i m)⟩
  have hv (j : Fin (m+1)) : v j.val = p j := by
    have hh := j.isLt
    simp only [v,Nat.min_eq_left (show j.val ≤ m from by omega)]
    rfl
  have hcov : Covers 3 k m v := by
    intro x
    have hx (i : Fin k) : gridPoint x i = 0 ∨ gridPoint x i = 1 ∨ gridPoint x i = 2 := by
      have hlt := (x i).isLt
      have h : (x i).val=0 ∨ (x i).val=1 ∨ (x i).val=2 := by omega
      rcases h with h|h|h <;> simp [gridPoint,h]
    obtain ⟨j,hj⟩ := hcover (gridPoint x) hx
    exact ⟨j.val,j.isLt, by
      rw [show v j.val = p j.castSucc from hv j.castSucc,
        show v (j.val+1) = p j.succ from hv j.succ]
      exact hj⟩
  have hi' : ∀ i,0 < v 0 i ∧ v 0 i < 2 := by
    intro i
    rw [show v 0 = p 0 from hv 0]
    exact hi i
  obtain ⟨hf,hpair⟩ := hpref k v hi'
  have hcard := interior_capacity v m hf hpair
  rw [(covers_iff_block_eq_univ 3 k m v).mp hcov,Finset.card_univ,grid_index_count] at hcard
  have ho : Odd (3^k : ℕ) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨t,ht⟩ := ho
  dsimp [m] at hcard
  omega

end InteriorEmitter

theorem OMA.solution : type_of% @OMA.S_mo_498659.main :=
  InteriorEmitter.solution_of_prefix InteriorEmitter.interior_first_two
