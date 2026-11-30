import Mathlib

/-!
# Gaps in sumsets and difference sets

Source: https://mathoverflow.net/questions/480408/gaps-in-sumsets-and-difference-sets
Credit: @Venkat-RJ

For part (a), rounding to blocks gives a quantitative covering theorem, and an
integer gap forces a large Fourier coefficient at a low frequency with negative
phase at the gap center. For part (b) with finitely many generators, we classify
the gaps at a chosen resolution after removing the small generators. We also
determine the largest spacing on the whole span. These are structural answers
to an open-ended question. The remaining large generator sums may be complex.
-/

namespace OMA.S_mo_480408
open Finset

def tripleDiff (S : Set ℤ) : Set ℤ := {z | ∃ a∈S, ∃ b∈S, ∃ c∈S,
  ∃ d∈S, ∃ e∈S, ∃ f∈S, z=a+b+c-d-e-f}

def bins (m : ℤ) (S : Set ℤ) : Set ℤ := (fun x => x/m) '' S
def paved (m : ℤ) (S : Set ℤ) : Set ℤ := {x | x/m ∈ bins m S}
def avoids (S : Set ℤ) (a b : ℤ) : Prop := ∀ x∈S, x < a ∨ b < x

def plus (A B : Set ℤ) : Set ℤ := {x | ∃ a∈A, ∃ b∈B, x=a+b}
def choices (w : ℤ) : Set ℤ := {z | z= -w ∨ z=0 ∨ z=w}
def signed : List ℤ → Set ℤ
  | [] => {0}
  | w::ws => plus (choices w) (signed ws)

def padded (S : Set ℤ) (L : ℤ) : Set ℤ := {x | ∃ s∈S, s ≤ x ∧ x ≤ s+L}

def regular (L : ℤ) : List ℤ → Prop
  | [] => True
  | w::ws => regular L ws ∧ 0 ≤ w ∧ w ≤ 2*ws.sum+L+1

def maxSpacing : List ℤ → ℤ
  | [] => 0
  | w::ws => max (w-2*ws.sum) (maxSpacing ws)

noncomputable def amp {M : ℕ} [NeZero M] {I : Type*} [Fintype I] (f : I → ZMod M) (k : ZMod M) : ℂ :=
  ∑ i, ZMod.stdAddChar (f i*k)

noncomputable def power {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (k : ZMod M) : ℝ :=
  Complex.normSq (amp ((↑) : A → ZMod M) k)

def residues (M : ℕ) (S : Finset ℤ) : Finset (ZMod M) := S.image (fun s : ℤ => (s : ZMod M))

noncomputable def frequencyDistance {M : ℕ} [NeZero M] (k : ZMod M) : ℝ :=
  min ((k.val:ℝ)/M) (1-(k.val:ℝ)/M)

theorem main :
    (∀ {m a b : ℤ} (hm : m > 0) (S : Set ℤ) (hgap : avoids (tripleDiff S) a b),
    S ⊆ paved m S ∧ avoids (tripleDiff (paved m S)) (a+6*(m-1)) (b-6*(m-1))) ∧
    (∀ {m : ℤ} (hm : m > 0) (S : Set ℤ) (x : ℤ),
    x∈tripleDiff (paved m S) ↔ ∃ q∈tripleDiff (bins m S), -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1)) ∧
    (∀ {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b)
    (H U : List ℤ) (hr : regular L U),
    avoids (signed (H++U)) a b ↔ ∀ c∈signed H, c+U.sum < a ∨ b < c-U.sum) ∧
    (∀ {U : List ℤ} {L : ℤ} (hL : 0≤L)
    (hd : U.Pairwise (fun a b => b≤a)) (hn : ∀ w∈U, 0≤w),
    padded (signed U) L = Set.Icc (-U.sum) (U.sum+L) ↔ maxSpacing U ≤ L+1) ∧
    (∀ {M : ℕ} [NeZero M] {N t : ℤ} {h : ℕ} (S : Finset ℤ)
    (hs : 0 < S.card) (hc : S.card < M) (hr : ∀ s ∈ S, 1 ≤ s ∧ s ≤ N)
    (hsize : 5*N < (M:ℤ)) (hh : 0 < h) (ht : (h:ℤ) ≤ t ∧ t+h-1 ≤ N)
    (hg : avoids (tripleDiff (↑S)) (t-h+1) (t+h-1)),
    let r : ℝ := (S.card:ℝ)/((M:ℝ)-S.card)
    ∃ k : ZMod M, k ≠ 0 ∧
      r ≤ (power (residues M S) k/(S.card:ℝ)^2)^2 ∧
      r ≤ -(ZMod.stdAddChar (-((t:ZMod M)*k))).re ∧
      4*r*(h:ℝ)^2*(frequencyDistance k)^2 ≤ 1) := by
  sorry

end OMA.S_mo_480408
