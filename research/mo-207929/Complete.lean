import Mathlib

namespace TernarySparsifier
open Finset
abbrev K := ZMod 3
abbrev V (n : ℕ) := Fin n → K
abbrev size (n : ℕ) : ℚ := Fintype.card (V n)

def dot {n} (a x : V n) := ∑ i, a i * x i

theorem dot_add_right {n} (a x d : V n) : dot a (x+d) = dot a x + dot a d := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_add_left {n} (a b d : V n) : dot (a+b) d = dot a d + dot b d := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_surj {n} {d : V n} (hd : d ≠ 0) (t : K) : ∃ b, dot b d = t := by
  have hx : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨i,hi⟩ := hx
  refine ⟨Pi.single i (t / d i),?_⟩
  simp [dot, Pi.single_apply, ite_mul, hi]

def hit (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

theorem dot_count {n} {d : V n} (hd : d ≠ 0) (t : K) :
    (∑ a : V n, hit (dot a d = t)) = size n / 3 := by
  classical
  let f := fun (v : K) => ∑ a : V n, hit (dot a d = v)
  have he (s : K) : f s = f t := by
    obtain ⟨b,hb⟩ := dot_surj hd (t-s)
    apply Fintype.sum_equiv (Equiv.addRight b)
    intro a
    change hit (dot a d = s) = hit (dot (a+b) d = t)
    rw [dot_add_left, hb]
    congr 1
    exact propext (by constructor <;> intro h <;> linear_combination h)
  have h : ∑ s, f s = size n := by
    unfold f
    rw [Finset.sum_comm]
    simp [hit, size]
  calc
    f t = (∑ s : K, f s) / 3 := by simp_rw [he]; simp [ZMod.card]
    _ = _ := by rw [h]

def ap {n} (s : Finset (V n)) (d : V n) : ℚ :=
  ∑ x : V n, hit (x ∈ s ∧ x+d ∈ s ∧ x+d+d ∈ s)

def shade {n} (q : V n → K) (a : V n) (t : K) : Finset (V n) :=
  univ.filter (fun x => q x + dot a x = t)

theorem shades_card {n} (q : V n → K) (a : V n) :
    (∑ t : K, ((shade q a t).card : ℚ)) = size n := by
  classical
  have he (t : K) : ((shade q a t).card : ℚ) = ∑ x, hit (q x + dot a x = t) := by
    simp [shade, hit, sum_boole]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp [hit,size]

def QuadraticRule {n} (q : V n → K) : Prop :=
    ∀ x d, q (x+d+d) + q (x+d) + q x = 2*q d

private theorem triple {n} {q : V n → K} (hr : QuadraticRule q) (a x d : V n) :
    (∑ t : K, hit (x ∈ shade q a t ∧ x+d ∈ shade q a t ∧ x+d+d ∈ shade q a t)) =
      hit (q d = 0 ∧ dot a d = q x - q (x+d)) := by
  classical
  let v := q x + dot a x
  let w := q (x+d) + dot a (x+d)
  let z := q (x+d+d) + dot a (x+d+d)
  have hz : z + w + v = 2*q d := by
    dsimp [v,w,z]; simp only [dot_add_right]
    have h3 (c : K) : 3*c=0 := by decide +revert
    linear_combination hr x d + h3 (dot a x) + h3 (dot a d)
  have hw : w = v ↔ dot a d = q x - q (x+d) := by
    dsimp [v,w]; rw [dot_add_right]; constructor <;> intro h <;> linear_combination h
  have hx : (w = v ∧ z = v) ↔ q d = 0 ∧ dot a d = q x - q (x+d) := by
    rw [← hw]
    have ar (v w z y : K) (hh : z+w+v = 2*y) : (w=v ∧ z=v) ↔ y=0 ∧ w=v := by decide +revert
    exact ar _ _ _ _ hz
  simp only [← hx]
  simp only [shade, mem_filter, mem_univ, true_and]
  change (∑ t : K, hit (v=t ∧ w=t ∧ z=t)) = hit (w=v ∧ z=v)
  rw [sum_eq_single v] <;> simp_all [hit]
  grind

theorem average_step {n} {q : V n → K} (hr : QuadraticRule q) (d : V n) :
    (∑ a : V n, ∑ t : K, ap (shade q a t) d) =
      if d=0 then size n ^ 2 else if q d=0 then size n ^ 2 / 3 else 0 := by
  classical
  by_cases hd : d=0
  · subst d
    have e (s : Finset (V n)) : ap s 0 = (s.card : ℚ) := by simp [ap,hit]
    simp_rw [e, shades_card]
    simp [size, pow_two]
  · simp only [hd, if_false]
    unfold ap
    conv_lhs => enter [2,a]; rw [sum_comm]
    rw [sum_comm]
    simp_rw [triple hr]
    by_cases hq : q d = 0
    · simp only [hq, true_and, if_true]
      simp_rw [dot_count hd]
      simp [size]; ring
    · simp [hq,hit]

theorem nonzero_frequency {n} {q : V n → K} (hr : QuadraticRule q) {d : V n} (hd : q d ≠ 0) :
    size n / 3 ≤ ∑ x : V n, hit (q x ≠ 0) := by
  classical
  let f := fun x : V n => hit (q x ≠ 0)
  have pt (x : V n) : 1 ≤ f x + f (x+d) + f (x+d+d) := by
    have h := hr x d
    by_cases h₀ : q x=0 <;> by_cases h₁ : q (x+d)=0 <;> by_cases h₂ : q (x+d+d)=0 <;>
      simp_all [f,hit]
    exact False.elim ((by decide : (2:K) ≠ 0) h)
  have total := sum_le_sum (s:=univ) (fun x _ => pt x)
  have shift (g : V n → ℚ) : (∑ x, g (x+d)) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight d) g
  have h2 : (∑ x, f (x+d+d)) = ∑ x, f x := (shift (fun x => f (x+d))).trans (shift f)
  simp only [sum_add_distrib, h2, shift, sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  change (Fintype.card (V n) : ℚ)/3 ≤ ∑ x, f x
  linarith
end TernarySparsifier


namespace TernarySparsifier
open Finset
def Mono (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
instance (n) : Fintype (Mono n) := inferInstanceAs (Fintype {p : Fin n × Fin n // p.1 ≤ p.2})
instance (n) : DecidableEq (Mono n) := inferInstanceAs (DecidableEq {p : Fin n × Fin n // p.1 ≤ p.2})
def monoEquiv (n) : Mono n ≃ (j : Fin n) × Fin (j.val+1) where
  toFun p := ⟨p.val.2,⟨p.val.1.val,Nat.lt_succ_of_le p.property⟩⟩
  invFun p := ⟨(⟨p.2.val,by have := p.2.isLt; have := p.1.isLt; omega⟩,p.1),by have := p.2.isLt; exact Nat.le_of_lt_succ this⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mono_card (n) : Fintype.card (Mono n) = n*(n+1)/2 := by
  rw [Fintype.card_congr (monoEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ j : Fin n, (fun u : ℕ => u+1) j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun u : ℕ => u+1) n]
  have h (m : ℕ) : 2*(∑ i ∈ range m, (i+1)) = m*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; nlinarith
  have := h n
  omega

def upper {n} (c : Mono n → K) (i j : Fin n) :=
  if h : i ≤ j then c ⟨(i,j),h⟩ else 0

def bil {n} (c : Mono n → K) (x y : V n) : K := ∑ i, x i * ∑ j, upper c i j * y j
def quad {n} (c : Mono n → K) (x : V n) := bil c x x

theorem bil_left {n} (c : Mono n → K) (x y z : V n) : bil c (x+y) z = bil c x z + bil c y z := by
  simp [bil,add_mul,sum_add_distrib]
theorem bil_right {n} (c : Mono n → K) (x y z : V n) : bil c x (y+z) = bil c x y + bil c x z := by
  simp [bil,mul_add,sum_add_distrib]

theorem quad_rule {n} (c : Mono n → K) : QuadraticRule (quad c) := by
  intro x d
  simp only [quad, bil_left, bil_right]
  have h3 (v : K) : 3*v = 0 := by decide +revert
  linear_combination h3 (bil c x x) + h3 (bil c x d) + h3 (bil c d x) + h3 (bil c d d)

theorem on_basis {n} (c : Mono n → K) (i j : Fin n) :
    bil c (Pi.single i 1) (Pi.single j 1) = upper c i j := by
  simp [bil,Pi.single_apply,ite_mul,mul_ite]

theorem quad_injective (n) : Function.Injective (@quad n) := by
  intro a b e
  funext p
  obtain ⟨⟨i,j⟩,h⟩ := p
  have at_pt (x : V n) : bil a x x = bil b x x := congrFun e x
  have hi := at_pt (Pi.single i 1)
  have hj := at_pt (Pi.single j 1)
  have hc := at_pt (Pi.single i 1 + Pi.single j 1)
  simp only [bil_left, bil_right, on_basis] at hi hj hc
  by_cases he : i=j
  · subst j; simpa [upper] using hi
  · have hn : ¬j ≤ i := fun r => he (le_antisymm h r)
    simp only [upper,dif_pos h,dif_neg hn,dif_pos le_rfl,add_zero] at hc
    simp only [upper,dif_pos le_rfl] at hi hj
    linear_combination hc - hi - hj

theorem vanishing_form {n} (D : Finset (V n)) (hd : D.card < n*(n+1)/2) :
    ∃ (q : V n → K), QuadraticRule q ∧ (∀ d ∈ D, q d=0) ∧ ∃ d, q d≠0 := by
  classical
  let restrict := fun (c : Mono n → K) (d : D) => quad c d.val
  have hcard : Fintype.card (D → K) < Fintype.card (Mono n → K) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, mono_card]
    exact Nat.pow_lt_pow_right (by decide) hd
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt restrict hcard
  let q := fun x => quad a x - quad b x
  refine ⟨q,?_,?_,?_⟩
  · intro x d
    dsimp [q]; linear_combination quad_rule a x d - quad_rule b x d
  · intro d h
    exact sub_eq_zero.mpr (congrFun he ⟨d,h⟩)
  · by_contra! h
    exact hab (quad_injective n (funext (fun d => sub_eq_zero.mp (h d))))

/-- Each point of projective space is represented by its two nonzero vectors. -/
def line {n} (x : V n) : Finset (V n) := {x,-x}
def directions {n} (D : Finset (V n)) : Finset (Finset (V n)) := (D.erase 0).image line

theorem directions_le {n} (D : Finset (V n)) : (directions D).card ≤ D.card :=
  card_image_le.trans (card_le_card (erase_subset _ _))

theorem vanishing_lines {n} (D : Finset (V n)) (h : (directions D).card < n*(n+1)/2) :
    ∃ (q : V n → K), QuadraticRule q ∧ (∀ d∈D, q d=0) ∧ ∃ d, q d≠0 := by
  classical
  have rep (l : directions D) : ∃ x ∈ D.erase 0, line x = l.val :=
    mem_image.mp l.property
  let r : directions D → V n := fun l => (rep l).choose
  have hr (l : directions D) : line (r l) = l.val := (rep l).choose_spec.2
  let E := univ.image r
  have hE : E.card < n*(n+1)/2 := by
    have hh : E.card ≤ Fintype.card (directions D) := by simpa [E] using (card_image_le (s:=univ) (f:=r))
    simpa using lt_of_le_of_lt hh (by simpa using h)
  obtain ⟨q,rule,hz,d,hd⟩ := vanishing_form E hE
  refine ⟨q,rule,?_,d,hd⟩
  intro x hx
  have h0 : q 0=0 := by
    have h := rule 0 0; simp only [add_zero] at h; linear_combination h
  by_cases ex : x=0
  · simpa [ex] using h0
  let l : directions D := ⟨line x, mem_image_of_mem line (mem_erase.mpr ⟨ex,hx⟩)⟩
  have hv := hz (r l) (mem_image_of_mem r (mem_univ _))
  have symm : q (-x)=q x := by
    have hh := rule (-x) x; simp [h0] at hh; linear_combination hh
  have mem : r l ∈ line x := by rw [← show line (r l) = line x from hr l]; simp [line]
  have either : r l=x ∨ r l= -x := by simpa [line] using mem
  rcases either with a | b
  · simpa [a] using hv
  · simpa [b,symm] using hv
end TernarySparsifier


namespace TernarySparsifier
open Finset
def count {n} (D S : Finset (V n)) : ℚ := ∑ d ∈ D, ap S d

/-- The original normalization, including the trivial progression when its step is sampled. -/
def density {n} (D S : Finset (V n)) : ℚ := count D S / ((D.card : ℚ) * S.card)
def approximates {n} (D : Finset (V n)) (ε : ℚ) :=
  ∀ S : Finset (V n), S.Nonempty → |density D S - density univ S| ≤ ε

theorem approx_count {n} {D : Finset (V n)} {ε : ℚ} (hd : D.Nonempty) (ha : approximates D ε)
    (S : Finset (V n)) :
    size n * count D S - (D.card : ℚ) * count univ S ≤ ε * size n * D.card * S.card := by
  classical
  by_cases hs : S.Nonempty
  · have h := (le_abs_self _).trans (ha S hs)
    have hn : (0:ℚ) < size n := Nat.cast_pos.mpr Fintype.card_pos
    have hD : (0:ℚ)< D.card := Nat.cast_pos.mpr (card_pos.mpr hd)
    have hS : (0:ℚ)< S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    dsimp [density] at h
    change count D S/((D.card:ℚ)*S.card) - count univ S/(size n*S.card) ≤ ε at h
    field_simp [hD.ne',hS.ne',hn.ne'] at h
    nlinarith
  · have e : S=∅ := not_nonempty_iff_eq_empty.mp hs
    simp [e,count,ap,hit]

def total {n} (q : V n → K) (D : Finset (V n)) : ℚ :=
  ∑ a : V n, ∑ t : K, count D (shade q a t)

theorem total_eq {n} {q : V n → K} (hr : QuadraticRule q) (D : Finset (V n)) :
    total q D = ∑ d ∈ D, (if d=0 then size n^2 else if q d=0 then size n^2/3 else 0) := by
  unfold total count
  rw [sum_comm_cycle]; simp_rw [average_step hr]

theorem total_lower {n} {q : V n → K} (hr : QuadraticRule q) (D : Finset (V n))
    (hz : ∀d∈D, q d=0) : D.card * (size n^2/3) ≤ total q D := by
  classical
  rw [total_eq hr]
  calc
    _ = ∑ _ ∈ D, size n^2/3 := by simp
    _ ≤ _ := sum_le_sum (fun d h => by rw [if_pos (hz d h)]; split_ifs <;> nlinarith [sq_nonneg (size n)])

theorem total_upper {n} {q : V n → K} (hr : QuadraticRule q) {v : V n} (hv : q v≠0) :
    total q univ ≤ size n^2/3 * (2*size n/3) + 2*size n^2/3 := by
  classical
  have he (d : V n) : (if d=0 then size n^2 else if q d=0 then size n^2/3 else 0) ≤
      size n^2/3 * (1-hit (q d ≠ 0)) + 2*size n^2/3 * hit (d=0) := by
    by_cases h : d=0
    · have hq : q 0=0 := by
        have h := hr 0 0
        simp only [add_zero] at h
        linear_combination h
      simp [h,hq,hit]; linarith
    · by_cases hh : q d=0 <;> simp [h,hh,hit]
  rw [total_eq hr]
  apply (sum_le_sum (fun d _ => he d)).trans
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hz : (∑ d : V n, hit (d=0)) = 1 := by simp [hit]
  rw [hz, mul_one]
  change size n^2/3 * (size n - _) + _ ≤ _
  have h := nonzero_frequency hr hv
  nlinarith [mul_nonneg (sq_nonneg (size n)) (sub_nonneg.mpr h)]

theorem algebraic_obstruction (N M ε A B : ℚ) (hN : 0<N) (hM : 0<M)
    (total : N*A-M*B ≤ ε*N*M*(N*N)) (low : M*(N^2/3) ≤ A)
    (high : B ≤ N^2/3*(2*N/3)+2*N^2/3) : 1/9-2/(3*N) ≤ ε := by
  have h : 1/9*N-2/3 ≤ ε*N := by
    apply le_of_mul_le_mul_left (a:=M*N^2) _ (by positivity)
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr low),mul_nonneg hM.le (sub_nonneg.mpr high)]
  apply le_of_mul_le_mul_right (a:=N) _ hN
  calc
    _ = (1/9)*N-2/3 := by field_simp
    _ ≤ _ := h

theorem obstruction {n} (D : Finset (V n)) {ε : ℚ} (hD : D.Nonempty)
    (hε : approximates D ε) {q : V n → K} (hr : QuadraticRule q) (hz : ∀d∈D, q d=0)
    {v : V n} (hv : q v≠0) : 1/9-2/(3*size n) ≤ ε := by
  classical
  have all := sum_le_sum (s:=univ) (fun (a : V n) _ =>
    sum_le_sum (s:=univ) (fun (t : K) _ => approx_count hD hε (shade q a t)))
  simp only [sum_sub_distrib, ← mul_sum, shades_card] at all
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  change size n * total q D - (D.card:ℚ)*total q univ ≤ ε*size n*D.card*(size n*size n) at all
  have hA := total_lower hr D hz
  have hB := total_upper hr hv
  have hN : 0 < size n := Nat.cast_pos.mpr Fintype.card_pos
  have hM : (0:ℚ)<D.card := Nat.cast_pos.mpr (card_pos.mpr hD)
  exact algebraic_obstruction (size n) _ ε _ _ hN hM all hA hB

theorem quadratic_bound {n} (D : Finset (V n)) {ε : ℚ} (hD : D.Nonempty)
    (hε : approximates D ε) (he : ε < 1/9-2/(3*size n)) : n*(n+1)/2 ≤ D.card := by
  by_contra! h
  obtain ⟨q,hr,hz,v,hv⟩ := vanishing_form D h
  exact (not_le.mpr he) (obstruction D hD hε hr hz hv)
end TernarySparsifier


namespace TernarySparsifier
open Finset

/-- A family of sampled steps may repeat directions. -/
def sampled {I : Type*} [Fintype I] {n} (f : I → V n) (S : Finset (V n)) : ℚ := ∑ i, ap S (f i)

theorem sampled_bound {I : Type*} [Fintype I] [Nonempty I] {n} (f : I → V n) (ε : ℚ)
    (he : ε < 1/9 - 2/(3*size n))
    (ha : ∀ S : Finset (V n), size n * sampled f S - (Fintype.card I : ℚ) * count univ S ≤
      ε * size n * (Fintype.card I : ℚ) * S.card) :
    n*(n+1)/2 ≤ (directions (univ.image f)).card := by
  classical
  by_contra! h
  obtain ⟨q,hr,hz,v,hv⟩ := vanishing_lines (univ.image f) h
  let A := ∑ a : V n, ∑ t : K, sampled f (shade q a t)
  have hl : (Fintype.card I : ℚ)*(size n^2/3) ≤ A := by
    unfold A sampled
    rw [sum_comm_cycle]
    simp_rw [average_step hr]
    calc
      _ = ∑ _ : I, size n^2/3 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => by
        rw [if_pos (hz (f i) (mem_image_of_mem _ (mem_univ i)))]
        split_ifs <;> nlinarith [sq_nonneg (size n)])
  have tot := sum_le_sum (s:=univ) (fun (a : V n) _ =>
    sum_le_sum (s:=univ) (fun (t : K) _ => ha (shade q a t)))
  simp only [sum_sub_distrib, ← mul_sum, shades_card, sum_const, card_univ, nsmul_eq_mul] at tot
  exact (not_le.mpr he) (algebraic_obstruction (size n) _ ε A (total q univ)
    (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos) tot hl (total_upper hr hv))

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
omit [DecidableEq G] in
/-- Each fiber of a surjective group homomorphism has the same size. -/
theorem push_uniform (φ : G →+ V n) (surj : Function.Surjective φ) (h : V n → ℚ) :
    (∑ x : G, h (φ x)) * size n = (Fintype.card G : ℚ) * ∑ v : V n, h v := by
  classical
  have same (y : V n) : (∑ x : G, h (φ x)) = ∑ x : G, h (φ x+y) := by
    obtain ⟨z,rfl⟩ := surj y
    simpa [map_add] using (Equiv.sum_comp (Equiv.addRight z) (fun x => h (φ x))).symm
  have rot (x : G) : (∑ y : V n, h (φ x+y)) = ∑ y, h y := Equiv.sum_comp (Equiv.addLeft (φ x)) h
  calc
    _ = ∑ _ : V n, ∑ x : G, h (φ x) := by simp [size,mul_comm]
    _ = ∑ y : V n, ∑ x : G, h (φ x+y) := sum_congr rfl (fun y _ => same y)
    _ = ∑ x : G, ∑ y : V n, h (φ x+y) := sum_comm
    _ = _ := by simp_rw [rot]; simp

def groupAP (S : Finset G) (d : G) := ∑ x : G, hit (x∈S ∧ x+d∈S ∧ x+d+d∈S)
def groupCount (D S : Finset G) : ℚ := ∑ d ∈ D, groupAP S d
def groupDensity (D S : Finset G) : ℚ := groupCount D S / ((D.card : ℚ)*S.card)
def pull (φ : G →+ V n) (S : Finset (V n)) : Finset G := univ.filter (fun x => φ x ∈ S)

theorem quotient_lower_bound (D : Finset G) (hD : D.Nonempty) (ε : ℚ)
    (ha : ∀ S : Finset G, S.Nonempty → |groupDensity D S - groupDensity univ S| ≤ ε)
    (φ : G →+ V n) (surj : Function.Surjective φ) (he : ε < 1/9 - 2/(3*size n)) :
    n*(n+1)/2 ≤ (directions (D.image φ)).card := by
  classical
  let M : ℚ := D.card
  let H : ℚ := Fintype.card G
  let N : ℚ := size n
  have hM : 0<M := Nat.cast_pos.mpr (card_pos.mpr hD)
  have hH : 0<H := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  let f := fun d : D => φ d.val
  have : Nonempty D := hD.to_subtype
  have im : univ.image f = D.image φ := by ext x; simp [f]
  rw [← im]
  apply sampled_bound f ε he
  intro S
  have pc : ((pull φ S).card : ℚ)*N = H*S.card := by
    have hh := push_uniform φ surj (fun x => hit (x∈S))
    simpa [hit,pull,sum_boole,N,H] using hh
  have step (d : G) : groupAP (pull φ S) d * N = H*ap S (φ d) := by
    have hh := push_uniform φ surj (fun x => hit (x∈S ∧ x+φ d∈S ∧ x+φ d+φ d∈S))
    simpa [groupAP,ap,pull,map_add,N,H] using hh
  have sampled_id : groupCount D (pull φ S) * N = H*sampled f S := by
    unfold groupCount sampled
    rw [sum_mul, mul_sum, ← Finset.sum_attach]
    exact sum_congr rfl (fun i _ => step i)
  have univ_id : groupCount univ (pull φ S)*N*N = H*H*count univ S := by
    unfold groupCount count
    rw [sum_mul]; simp_rw [step]; rw [← mul_sum]
    have hh := push_uniform φ surj (fun d => ap S d)
    change H*(∑ x : G, ap S (φ x))*N = H*H*∑ v, ap S v
    linear_combination H*hh
  by_cases hs : S.Nonempty
  · have hsp : (pull φ S).Nonempty := by
      obtain ⟨v,hv⟩ := hs; obtain ⟨x,rfl⟩ := surj v; exact ⟨x,by simpa [pull] using hv⟩
    have hP : (0:ℚ)<(pull φ S).card := Nat.cast_pos.mpr (card_pos.mpr hsp)
    have hS : (0:ℚ)<S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    have hh := (le_abs_self _).trans (ha (pull φ S) hsp)
    change groupCount D (pull φ S)/(M*(pull φ S).card) -
      groupCount univ (pull φ S)/(H*(pull φ S).card) ≤ ε at hh
    have cs : groupCount D (pull φ S) = H*sampled f S/N := (eq_div_iff hN.ne').2 sampled_id
    have ca : groupCount univ (pull φ S) = H*H*count univ S/(N*N) := by
      apply (eq_div_iff (mul_ne_zero hN.ne' hN.ne')).2; simpa [mul_assoc] using univ_id
    have cp : ((pull φ S).card : ℚ) = H*S.card/N := (eq_div_iff hN.ne').2 pc
    rw [cs,ca,cp] at hh
    have simple : sampled f S/(M*S.card) - count univ S/(N*S.card) ≤ ε := by
      convert hh using 1
      field_simp
    change N*sampled f S - (Fintype.card D : ℚ)*count univ S ≤ ε*N*Fintype.card D*S.card
    rw [Fintype.card_coe]
    change N*sampled f S-M*count univ S ≤ ε*N*M*S.card
    field_simp [hM.ne',hS.ne',hN.ne'] at simple
    nlinarith
  · have e := not_nonempty_iff_eq_empty.mp hs
    simp [e, sampled, count, ap, hit]
end
end TernarySparsifier


namespace TernarySparsifier
open Finset
theorem count_space (n : ℕ) : size n = (3:ℚ)^n := by simp [size,V,ZMod.card]

/-- The error tolerance and counts in the formulation of the question are real numbers. -/
theorem real_quotient_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (hD : D.Nonempty) (ε : ℝ)
    (ha : ∀ S : Finset G, S.Nonempty →
      |(groupDensity D S : ℝ) - (groupDensity univ S : ℝ)| ≤ ε)
    {n : ℕ} (φ : G →+ V n) (surj : Function.Surjective φ)
    (he : ε < 1/9 - 2/(3*(3:ℝ)^n)) : n*(n+1)/2 ≤ (directions (D.image φ)).card := by
  obtain ⟨r,her,hr⟩ := exists_rat_btwn he
  apply quotient_lower_bound D hD r _ φ surj
  · rw [count_space]
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hr
  · intro S hS
    have hh := (ha S hS).trans her.le
    exact_mod_cast hh

/-- A fixed positive error, independent of the finite group and its quotient rank. -/
theorem sixteenth_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (hD : D.Nonempty)
    (ha : ∀ S : Finset G, S.Nonempty →
      |(groupDensity D S : ℝ) - (groupDensity univ S : ℝ)| ≤ 1/16)
    {n : ℕ} (hn : 3≤n) (φ : G →+ V n) (surj : Function.Surjective φ) :
    n*(n+1)/2 ≤ (directions (D.image φ)).card ∧ n*(n+1)/2 ≤ D.card := by
  have pow : (27:ℝ) ≤ 3^n := by
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) hn
    norm_num at h; exact h
  have he : (1:ℝ)/16 < 1/9-2/(3*3^n) := by
    have h : 2/(3*(3:ℝ)^n) ≤ 2/(3*27) := by gcongr
    linarith
  have h := real_quotient_bound D hD _ ha φ surj he
  exact ⟨h,(h.trans (directions_le _)).trans card_image_le⟩

/-- A spanning five-step set in ternary dimension three. -/
def exampleSteps : Finset (V 3) :=
  {![1,0,0], ![0,1,0], ![0,0,1], ![1,0,1], ![0,1,1]}
def exampleTest : Finset (V 3) := univ.filter (fun x => x 0*x 1=0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem explicit_discrepancy : exampleSteps.card = 5 ∧ exampleTest.card = 15 ∧
    groupDensity exampleSteps exampleTest = 17/25 ∧ groupDensity univ exampleTest = 17/45 := by
  decide +kernel

end TernarySparsifier
