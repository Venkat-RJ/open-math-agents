import Mathlib

/-! # Constructing Ramsey witnesses with fewer colors
Source: https://mathoverflow.net/questions/77907
Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/
namespace RamseyRegrouping
open Finset

/-- The diagonal is ignored in a coloring of unordered edges. -/
def PairwiseOn {V : Type*} (P : V → V → Prop) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P x y

def Mono {V C : Type*} (f : V → V → C) (c : C) (S : Finset V) :=
  PairwiseOn (fun x y => f x y = c) S

/-- One less than the usual binomial upper bound on a two-color Ramsey number.
The two inputs bound red and blue clique sizes. -/
def two : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a+1,b+1 => 1 + two a (b+1) + two (a+1) b

/-- A coloring using at most q original colors in one new bucket, with all
original monochromatic cliques of size at most s, has at most this many vertices. -/
def bucketBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q+1, s => two s (bucketBound q s)

private theorem insert_pairwise {V : Type*} [DecidableEq V] {P : V → V → Prop}
    (symm : ∀ x y, P x y → P y x) {v : V} {S : Finset V} (h : PairwiseOn P S)
    (hv : ∀ x ∈ S, P v x) : PairwiseOn P (insert v S) := by
  intro x hx y hy hn
  rcases Finset.mem_insert.mp hx with hxx|hxx <;> rcases Finset.mem_insert.mp hy with hyy|hyy
  · exact (hn (hxx.trans hyy.symm)).elim
  · exact hxx ▸ hv y hyy
  · exact hyy ▸ symm v x (hv x hxx)
  · exact h x hxx y hyy hn

private theorem singleton_pairwise {V : Type*} [DecidableEq V] (P : V → V → Prop) (x : V) :
    PairwiseOn P {x} := by intro a ha b hb ne; simp_all

/-- The vertex-neighborhood recursion for the two-color Ramsey bound. -/
theorem two_bound {V : Type*} [DecidableEq V] (P : V → V → Prop)
    (symm : ∀ x y, P x y ↔ P y x) (a b : ℕ) (S : Finset V)
    (red : ∀ T ⊆ S, PairwiseOn P T → T.card ≤ a)
    (blue : ∀ T ⊆ S, PairwiseOn (fun x y => ¬ P x y) T → T.card ≤ b) : S.card ≤ two a b := by
  classical
  induction a generalizing b S with
  | zero =>
    by_contra! hn
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by simpa [two] using hn)
    have := red {v} (Finset.singleton_subset_iff.mpr hv) (singleton_pairwise P v)
    simp at this
  | succ a ia =>
    induction b generalizing S with
    | zero =>
      by_contra! hn
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by simpa [two] using hn)
      have := blue {v} (Finset.singleton_subset_iff.mpr hv) (singleton_pairwise _ v)
      simp at this
    | succ b ib =>
      by_cases empty : S = ∅
      · simp [empty]
      obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      let A := (S.erase v).filter (P v)
      let B := (S.erase v).filter (fun x => ¬ P v x)
      have sa : A ⊆ S.erase v := Finset.filter_subset _ _
      have sb : B ⊆ S.erase v := Finset.filter_subset _ _
      have ra : A.card ≤ two a (b+1) := by
        apply ia
        · intro T ht hT
          have ne : v ∉ T := fun h => (Finset.mem_erase.mp (sa (ht h))).1 rfl
          have ins := insert_pairwise (fun x y => (symm x y).mp) hT
            (fun x hx => (Finset.mem_filter.mp (ht hx)).2)
          have := red (insert v T) (Finset.insert_subset hv (ht.trans (sa.trans (Finset.erase_subset _ _)))) ins
          rw [Finset.card_insert_of_notMem ne] at this
          omega
        · exact fun T h => blue T (h.trans (sa.trans (Finset.erase_subset _ _)))
      have bb : B.card ≤ two (a+1) b := by
        apply ib
        · exact fun T h => red T (h.trans (sb.trans (Finset.erase_subset _ _)))
        · intro T ht hT
          have ne : v ∉ T := fun h => (Finset.mem_erase.mp (sb (ht h))).1 rfl
          have ins := insert_pairwise (P := fun x y => ¬ P x y)
            (fun x y => (symm x y).not.mp) hT (fun x hx => (Finset.mem_filter.mp (ht hx)).2)
          have := blue (insert v T) (Finset.insert_subset hv (ht.trans (sb.trans (Finset.erase_subset _ _)))) ins
          rw [Finset.card_insert_of_notMem ne] at this
          omega
      have hc : A.card + B.card = (S.erase v).card := (S.erase v).card_filter_add_card_filter_not (P v)
      have he := Finset.card_erase_add_one hv
      rw [two]
      omega

/-- Merge any finite bucket of colors. The output changes the coloring itself and
keeps the original vertex labels. -/
theorem palette_bound {V C : Type*} [DecidableEq V] [DecidableEq C] (f : V → V → C)
    (symm : ∀ x y, f x y = f y x) (s : ℕ)
    (small : ∀ c T, Mono f c T → T.card ≤ s) (colors : Finset C) (S : Finset V)
    (used : PairwiseOn (fun x y => f x y ∈ colors) S) : S.card ≤ bucketBound colors.card s := by
  classical
  induction colors using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.card_empty,bucketBound]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hn
    exact Finset.notMem_empty _ (used x hx y hy hn)
  | @insert c cols hc ih =>
    rw [Finset.card_insert_of_notMem hc,bucketBound]
    apply two_bound (fun x y => f x y = c) (fun x y => by rw [symm x y])
    · exact fun T _ ht => small c T ht
    · intro T ht hT
      apply ih T
      intro x hx y hy he
      exact (Finset.mem_insert.mp (used x (ht hx) y (ht hy) he)).resolve_left (hT x hx y hy he)

/-- The transformed coloring just replaces each color with its bucket label. -/
def regroup {V C D : Type*} (f : V → V → C) (g : C → D) := fun x y => g (f x y)

theorem regroup_bound {V C D : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] [DecidableEq D]
    (f : V → V → C) (symm : ∀ x y, f x y = f y x) (g : C → D) (s : ℕ)
    (small : ∀ c T, Mono f c T → T.card ≤ s) (d : D) (S : Finset V)
    (hS : Mono (regroup f g) d S) : S.card ≤ bucketBound ((Finset.univ.filter (fun c => g c = d)).card) s :=
  palette_bound f symm s small _ S (fun x hx y hy hn => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hS x hx y hy hn⟩)


/-- Maximum size of an all-c clique, including the empty clique. -/
noncomputable def cliqueNumber {V C : Type*} [Fintype V] (f : V → V → C) (c : C) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter (Mono f c)).sup Finset.card

theorem clique_le {V C : Type*} [Fintype V] {f : V → V → C} {c : C} {S : Finset V}
    (h : Mono f c S) : S.card ≤ cliqueNumber f c := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem clique_attained {V C : Type*} [Fintype V] (f : V → V → C) (c : C) :
    ∃ S, Mono f c S ∧ S.card = cliqueNumber f c := by
  classical
  let A := (Finset.univ : Finset (Finset V)).filter (Mono f c)
  have empty : Mono f c ∅ := by intro x hx; simp at hx
  obtain ⟨S,hs,hmax⟩ := Finset.exists_max_image A Finset.card
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty⟩⟩
  have hmono := (Finset.mem_filter.mp hs).2
  exact ⟨S,hmono,(clique_le hmono).antisymm (Finset.sup_le hmax)⟩

/-- Lexicographic product. Edges choose the first differing coordinate. -/
def productColor {V W C : Type*} [DecidableEq V] (f : V → V → C) (g : W → W → C)
    (x y : V × W) : C := if x.1 = y.1 then g x.2 y.2 else f x.1 y.1

theorem product_exact {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (f : V → V → C) (g : W → W → C) (c : C) :
    cliqueNumber (productColor f g) c = cliqueNumber f c * cliqueNumber g c := by
  classical
  obtain ⟨S,hm,hs⟩ := clique_attained (productColor f g) c
  apply Nat.le_antisymm
  · have proj : Mono f c (S.image Prod.fst) := by
      intro x hx y hy ne
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      have he : p ≠ q := fun eq => ne (congrArg Prod.fst eq)
      simpa [productColor,ne] using hm p hp q hq he
    have fiber (x : V) : (S.filter (fun p => p.1 = x)).card ≤ cliqueNumber g c := by
      let F := S.filter (fun p => p.1 = x)
      have hinj : Set.InjOn Prod.snd (F : Set (V × W)) := by
        intro p hp q hq eq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) eq
      have hh : Mono g c (F.image Prod.snd) := by
        intro a ha b hb ne
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
        have he : p ≠ q := fun eq => ne (congrArg Prod.snd eq)
        obtain ⟨hps,hpx⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqs,hqx⟩ := Finset.mem_filter.mp hq
        simpa [productColor,hpx.trans hqx.symm] using hm p hps q hqs he
      have bound := clique_le hh
      rwa [Finset.card_image_of_injOn hinj] at bound
    rw [← hs,Finset.card_eq_sum_card_image Prod.fst S]
    calc
      _ ≤ ∑ _x ∈ S.image Prod.fst, cliqueNumber g c := Finset.sum_le_sum (fun x _ => fiber x)
      _ = (S.image Prod.fst).card * cliqueNumber g c := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (clique_le proj)
  · obtain ⟨A,ha,heA⟩ := clique_attained f c
    obtain ⟨B,hb,heB⟩ := clique_attained g c
    have prod : Mono (productColor f g) c (A ×ˢ B) := by
      intro x hx y hy ne
      obtain ⟨hxa,hxb⟩ := Finset.mem_product.mp hx
      obtain ⟨hya,hyb⟩ := Finset.mem_product.mp hy
      by_cases eq : x.1 = y.1
      · exact (if_pos eq).trans (hb _ hxb _ hyb (fun q => ne (Prod.ext eq q)))
      · exact (if_neg eq).trans (ha _ hxa _ hya eq)
    simpa [Finset.card_product,heA,heB] using clique_le prod

universe u

/-- Tuples are constructed recursively to make the first differing coordinate explicit. -/

def Words (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | t+1 => V × Words V t

instance wordsFinite (V : Type*) [Fintype V] : (t : ℕ) → Fintype (Words V t)
  | 0 => inferInstanceAs (Fintype PUnit)
  | t+1 => letI := wordsFinite V t; inferInstanceAs (Fintype (V × Words V t))

def powerColor {V C : Type*} [DecidableEq V] (f : V → V → C) (diagonal : C) :
    (t : ℕ) → Words V t → Words V t → C
  | 0 => fun _ _ => diagonal
  | t+1 => productColor f (powerColor f diagonal t)

theorem words_card (V : Type*) [Fintype V] (t : ℕ) : Fintype.card (Words V t) = (Fintype.card V)^t := by
  induction t with
  | zero => rw [pow_zero]; change Fintype.card PUnit = 1; exact Fintype.card_unique
  | succ t ih =>
    change Fintype.card (V × Words V t) = _
    rw [Fintype.card_prod,ih,pow_succ,Nat.mul_comm]

theorem power_exact {V C : Type*} [Fintype V] [DecidableEq V] (f : V → V → C)
    (diagonal c : C) (t : ℕ) : cliqueNumber (powerColor f diagonal t) c = (cliqueNumber f c)^t := by
  classical
  induction t with
  | zero =>
    obtain ⟨S,_,he⟩ := clique_attained (powerColor f diagonal 0) c
    have one : Fintype.card (Words V 0) = 1 := by change Fintype.card PUnit = 1; exact Fintype.card_unique
    have hi : S.card ≤ 1 := S.card_le_univ.trans one.le
    have all : Mono (powerColor f diagonal 0) c (Finset.univ : Finset (Words V 0)) := by
      intro x _ y _ hn
      exact (hn (@Subsingleton.elim PUnit inferInstance x y)).elim
    have lo := clique_le all
    rw [Finset.card_univ,one] at lo
    rw [pow_zero]
    exact le_antisymm (he ▸ hi) lo
  | succ t ih =>
    change cliqueNumber (productColor f (powerColor f diagonal t)) c = _
    rw [product_exact,ih,pow_succ,Nat.mul_comm]


/-- All powers of a symmetric edge coloring again color unordered edges. -/
theorem power_symm {V C : Type*} [DecidableEq V] (f : V → V → C)
    (hf : ∀ x y, f x y = f y x) (d : C) : ∀ t (x y : Words V t), powerColor f d t x y = powerColor f d t y x
  | 0, _, _ => rfl
  | t+1, x, y => by
    change productColor f (powerColor f d t) x y = productColor f (powerColor f d t) y x
    by_cases h : x.1 = y.1
    · simp [productColor,h,power_symm f hf d t x.2 y.2]
    · simp [productColor,h,Ne.symm h,hf x.1 y.1]

/-- A Greenwood–Gleason three-color witness on the additive group of 16 elements.
Coordinates are four-bit words; the three color classes partition their nonzero differences. -/
def base (x y : Fin 16) : Fin 3 :=
  let e := x.val ^^^ y.val
  if e ∈ ([1,2,4,8,15] : List ℕ) then 0 else
  if e ∈ ([3,5,7,10,11] : List ℕ) then 1 else 2

def merge (c : Fin 3) : Bool := c ≠ 0

def merged := regroup base merge

private theorem base_symm : ∀ x y, base x y = base y x := by decide
private theorem no_triangle : ∀ x y z : Fin 16, x ≠ y → x ≠ z → y ≠ z →
    ¬(base x y = base x z ∧ base x z = base y z) := by decide

theorem original_small (c : Fin 3) (S : Finset (Fin 16)) (h : Mono base c S) : S.card ≤ 2 := by
  by_contra! hn
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp hn
  exact no_triangle x y z xy xz yz ⟨(h x hx y hy xy).trans (h x hx z hz xz).symm,
    (h x hx z hz xz).trans (h y hy z hz yz).symm⟩

private theorem merged_upper (d : Bool) : cliqueNumber merged d ≤ if d then 5 else 2 := by
  obtain ⟨S,h,he⟩ := clique_attained merged d
  have hbound := regroup_bound base base_symm merge 2 original_small d S h
  rw [← he]
  cases d
  · change S.card ≤ 2
    rw [show (Finset.univ.filter (fun c : Fin 3 => merge c = false)).card = 1 by decide] at hbound
    simpa [bucketBound,two] using hbound
  · change S.card ≤ 5
    rw [show (Finset.univ.filter (fun c : Fin 3 => merge c = true)).card = 2 by decide] at hbound
    simpa [bucketBound,two] using hbound

private theorem red_edge : Mono merged false ({0,1} : Finset (Fin 16)) := by
  unfold Mono PairwiseOn; decide
private theorem blue_five : Mono merged true ({0,3,5,9,14} : Finset (Fin 16)) := by
  unfold Mono PairwiseOn; decide

theorem merged_exact : cliqueNumber merged false = 2 ∧ cliqueNumber merged true = 5 := by
  have r := clique_le red_edge
  have b := clique_le blue_five
  rw [show ({0,1} : Finset (Fin 16)).card = 2 by decide] at r
  rw [show ({0,3,5,9,14} : Finset (Fin 16)).card = 5 by decide] at b
  exact ⟨(merged_upper false).antisymm r,(merged_upper true).antisymm b⟩

/-- A concrete 3-to-2 color conversion, with exact maximum clique size in each
color for every lexicographic power. -/
theorem family (t : ℕ) :
    Fintype.card (Words (Fin 16) t) = 16^t ∧
    (∀ x y : Words (Fin 16) t, powerColor merged false t x y = powerColor merged false t y x) ∧
    cliqueNumber (powerColor merged false t) false = 2^t ∧
    cliqueNumber (powerColor merged false t) true = 5^t := by
  refine ⟨by simpa using words_card (Fin 16) t,power_symm _ (fun x y => congrArg merge (base_symm x y)) _ t,?_,?_⟩
  · rw [power_exact,merged_exact.1]
  · rw [power_exact,merged_exact.2]


/-- Convert any many-color finite witness and enlarge it, with exact clique
sizes when the clique sizes after regrouping are known. The final clause
exhibits the resulting two-color family from a classical three-color witness. -/
theorem answer :
    (∀ r k₁ k₂ s (f : Fin r → Fin r → Fin k₁), (∀ x y, f x y = f y x) →
      (∀ c T, Mono f c T → T.card ≤ s) → ∀ (g : Fin k₁ → Fin k₂) (d : Fin k₂) t,
      Fintype.card (Words (Fin r) t) = r^t ∧
      (∀ x y : Words (Fin r) t, powerColor (regroup f g) d t x y = powerColor (regroup f g) d t y x) ∧
      ∀ c, cliqueNumber (powerColor (regroup f g) d t) c = (cliqueNumber (regroup f g) c)^t ∧
        cliqueNumber (powerColor (regroup f g) d t) c ≤
          (bucketBound ((Finset.univ.filter (fun j => g j = c)).card) s)^t) ∧
    (∀ c T, Mono base c T → T.card ≤ 2) ∧
    (∀ t, Fintype.card (Words (Fin 16) t) = 16^t ∧
      (∀ x y : Words (Fin 16) t, powerColor merged false t x y = powerColor merged false t y x) ∧
      cliqueNumber (powerColor merged false t) false = 2^t ∧
      cliqueNumber (powerColor merged false t) true = 5^t) := by
  refine ⟨?_,original_small,family⟩
  intro r k₁ k₂ s f hf hsmall g d t
  refine ⟨by simpa using words_card (Fin r) t,power_symm _ (fun x y => congrArg g (hf x y)) d t,?_⟩
  intro c
  refine ⟨power_exact _ d c t,?_⟩
  rw [power_exact]
  apply Nat.pow_le_pow_left
  obtain ⟨S,hs,he⟩ := clique_attained (regroup f g) c
  rw [← he]
  exact regroup_bound f hf g s hsmall c S hs

end RamseyRegrouping

