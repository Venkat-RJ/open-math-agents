import Mathlib

/-! Kevin Smith's coefficient question, MathOverflow 181449.
Source: https://mathoverflow.net/questions/181449 -/
namespace MO181449
open Finset Polynomial

noncomputable def ev (p : ℕ[X]) (z : ℤ) := eval₂RingHom (Nat.castRingHom ℤ) z p

/-- The kth Lagrange numerator in the variable −z, rescaled to integer coefficients. -/
noncomputable def term (d k : ℕ) : ℕ[X] :=
  C (d.choose k) * (∏ i ∈ range k, (X + C i)) * (∏ i ∈ range (d-k), (X + C (k+1+i)))

noncomputable def family (d N : ℕ) : ℕ[X] :=
  1 + C N * ∑ k ∈ range d, term d (k+1)

theorem eval_term (d k : ℕ) (z : ℤ) : ev (term d k) z =
    (d.choose k : ℤ) * (∏ i ∈ range k, (z+i)) * (∏ i ∈ range (d-k), (z+(k+1+i:ℕ))) := by
  simp [ev,term,eval₂_finsetProd]

theorem eval_family (d N : ℕ) (z : ℤ) : ev (family d N) z =
    1 + (N:ℤ) * ∑ k ∈ range d, ev (term d (k+1)) z := by
  simp [ev,family,eval₂_finsetSum]

theorem term_other {d k j : ℕ} (hj : j ≤ d) (ne : k ≠ j) : ev (term d k) (-(j:ℤ))=0 := by
  rw [eval_term]
  rcases lt_or_gt_of_ne ne with h|h
  · have hz : (∏ i ∈ range (d-k), (-(j:ℤ)+(k+1+i:ℕ)))=0 := by
      apply Finset.prod_eq_zero (i := j-(k+1)) (mem_range.mpr (by omega))
      have q : k+1+(j-(k+1))=j := by omega
      rw [q]; ring
    rw [hz]; ring
  · have hz : (∏ i ∈ range k, (-(j:ℤ)+i))=0 := by
      apply Finset.prod_eq_zero (i := j) (mem_range.mpr h)
      ring
    rw [hz]; ring

theorem term_node {d k : ℕ} (hk : k ≤ d) : ev (term d k) (-(k:ℤ)) =
    (-1:ℤ)^k * d.factorial := by
  rw [eval_term]
  have left : (∏ i ∈ range k, (-(k:ℤ)+i))=(-1:ℤ)^k * k.factorial := by
    rw [←Finset.prod_range_reflect (fun i : ℕ => -(k:ℤ)+i) k]
    calc
      _ = ∏ i ∈ range k, (-1:ℤ)*(i+1) := by
        apply Finset.prod_congr rfl
        intro i hi
        have bound := mem_range.mp hi
        omega
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [prod_const,card_range]
        congr 1
        exact_mod_cast Finset.prod_range_add_one_eq_factorial k
  have right : (∏ i ∈ range (d-k), (-(k:ℤ)+(k+1+i:ℕ)))=(d-k).factorial := by
    calc
      _ = ∏ i ∈ range (d-k), ((i+1:ℕ):ℤ) := by
        apply Finset.prod_congr rfl; intro i hi; push_cast; ring
      _ = _ := by exact_mod_cast Finset.prod_range_add_one_eq_factorial (d-k)
  have f : (d.choose k : ℤ)*k.factorial*(d-k).factorial = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [left,right,←f]; ring

theorem family_zero (d N : ℕ) : ev (family d N) 0=1 := by
  rw [eval_family,Finset.sum_eq_zero]
  · ring
  · intro k hk
    simpa using term_other (d := d) (k := k+1) (j := 0) (by omega) (by omega)

theorem family_node {d k : ℕ} (hp : 0 < k) (hk : k ≤ d) (N : ℕ) :
    ev (family d N) (-(k:ℤ)) = 1+(N:ℤ)*((-1:ℤ)^k*d.factorial) := by
  rw [eval_family,Finset.sum_eq_single (k-1)]
  · rw [show k-1+1=k by omega,term_node hk]
  · intro j hj hne; apply term_other hk; omega
  · intro hn; exact (hn (mem_range.mpr (by omega))).elim

theorem term_plus_one {d k : ℕ} (hk : k ≤ d) :
    ev (term d k) 1 = (d.factorial : ℤ) * ((d+1).choose (k+1)) := by
  rw [eval_term]
  have left : (∏ i ∈ range k, ((1:ℤ)+i)) = k.factorial := by
    simpa [add_comm] using (show (∏ i ∈ range k, ((i:ℤ)+1)) = k.factorial by
      exact_mod_cast Finset.prod_range_add_one_eq_factorial k)
  have right : (∏ i ∈ range (d-k), ((1:ℤ)+(k+1+i:ℕ)))=(k+2).ascFactorial (d-k) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    apply Finset.prod_congr rfl; intro i _; ring
  rw [left,right]
  exact_mod_cast (show d.choose k*k.factorial*(k+2).ascFactorial (d-k) =
      d.factorial*(d+1).choose (k+1) by
    have a := Nat.choose_mul_factorial_mul_factorial hk
    have b := Nat.choose_mul_factorial_mul_factorial (show k+1≤d+1 by omega)
    have c := Nat.factorial_mul_ascFactorial (k+1) (d-k)
    rw [show k+1+(d-k)=d+1 by omega] at c
    rw [show d+1-(k+1)=d-k by omega] at b
    have pr : 0 < (d-k).factorial*(k+1).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right pr
    calc
      _ = (d.choose k*k.factorial*(d-k).factorial) * ((k+1).factorial*(k+2).ascFactorial (d-k)) := by ring
      _ = d.factorial*(d+1).factorial := by rw [a,c]
      _ = _ := by rw [←b]; ring)

def amplitude (d : ℕ) := 2^(d+1)-d-2

theorem binomial_tail (d : ℕ) : (∑ k ∈ range d, (d+1).choose (k+2)) = amplitude d := by
  have h := Nat.sum_range_choose (d+1)
  rw [Finset.sum_range_succ',Finset.sum_range_succ'] at h
  simp only [Nat.zero_add,Nat.choose_zero_right,Nat.choose_one_right] at h
  unfold amplitude
  change (∑ k ∈ range d, (d+1).choose (k+2)) + (d+1) + 1 = 2^(d+1) at h
  omega

theorem family_extrapolation (d N : ℕ) :
    ev (family d N) 1 = 1+(N:ℤ)*d.factorial*amplitude d := by
  rw [eval_family]
  have sum : (∑ k ∈ range d, ev (term d (k+1)) 1) =
      ∑ k ∈ range d, (d.factorial:ℤ)*(d+1).choose (k+2) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact term_plus_one (mem_range.mp hk)
  rw [sum,←Finset.mul_sum]
  have z : (∑ k ∈ range d, ((d+1).choose (k+2):ℤ))=(amplitude d : ℤ) := by exact_mod_cast binomial_tail d
  rw [z]; ring

theorem family_node_bound {d j : ℕ} (hj : j ≤ d) (N : ℕ) :
    |ev (family d N) (-(j:ℤ))| ≤ 1+(N:ℤ)*d.factorial := by
  rcases j with _|k
  · simp [family_zero]; positivity
  · rw [family_node (by omega) hj]
    have h := abs_add_le (1:ℤ) ((N:ℤ)*((-1:ℤ)^(k+1)*d.factorial))
    simpa [abs_mul,abs_pow] using h

/-- In each degree the amplification of these alternating integer polynomials
can approach 2^(d+1)−d−2 arbitrarily closely. -/
theorem lower_approximation (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ j ≤ d,
      ((amplitude d : ℝ)-ε) * |(ev (family d N) (-(j:ℤ)) : ℝ)| ≤ ev (family d N) 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((amplitude d:ℝ)/ε)
  refine ⟨n+1,by omega,?_⟩
  intro j hj
  have hnf : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hN : (0:ℝ) ≤ n+1 := by positivity
  have he' := (div_lt_iff₀ he).mp hn
  have hsize := mul_le_mul_of_nonneg_left hnf hN
  have err := mul_le_mul_of_nonneg_right hsize he.le
  have cap : |(ev (family d (n+1)) (-(j:ℤ)) : ℝ)| ≤ 1+((n:ℝ)+1)*d.factorial := by
    exact_mod_cast family_node_bound hj (n+1)
  rw [family_extrapolation]
  push_cast
  by_cases h : 0 ≤ (amplitude d : ℝ)-ε
  · have p := mul_le_mul_of_nonneg_left cap h
    nlinarith only [p,err,he',he]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (abs_nonneg _)).trans (by positivity)

theorem term_degree {d k : ℕ} (hk : k ≤ d) : (term d k).natDegree = d ∧ term d k ≠ 0 := by
  let L : ℕ[X] := ∏ i ∈ range k, (X + C i)
  let R : ℕ[X] := ∏ i ∈ range (d-k), (X + C (k+1+i))
  have hl : L.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C i
  have hr : R.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have ld : L.natDegree = k := by
    rw [show L = _ from rfl, natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C i)]
    simp only [natDegree_X_add_C, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  have rd : R.natDegree = d-k := by
    rw [show R = _ from rfl, natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  have cp : d.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  have non : C (d.choose k)*L ≠ 0 := mul_ne_zero (C_ne_zero.mpr cp) hl.ne_zero
  change (C (d.choose k)*L*R).natDegree=d ∧ C (d.choose k)*L*R ≠ 0
  rw [natDegree_mul non hr.ne_zero,natDegree_C_mul cp,ld,rd]
  exact ⟨by omega,mul_ne_zero non hr.ne_zero⟩

theorem family_degree {d N : ℕ} (hd : 0 < d) (hn : 0 < N) : (family d N).natDegree=d := by
  let P := ∑ k ∈ range d, term d (k+1)
  have upper : P.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (term_degree (mem_range.mp hk)).1.le
  have c : 0 < (term d 1).coeff d := by
    obtain ⟨h1,h2⟩ := term_degree (show 1≤d by omega)
    have g := Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr h2)
    rw [←coeff_natDegree,h1] at g
    exact g
  have h : (term d 1).coeff d ≤ P.coeff d := by
    dsimp [P]; rw [finsetSum_coeff]
    exact Finset.single_le_sum (f := fun k => (term d (k+1)).coeff d) (fun _ _ => Nat.zero_le _) (mem_range.mpr hd)
  have deg := natDegree_eq_of_le_of_coeff_ne_zero upper (Nat.ne_of_gt (c.trans_le h))
  change (1 + C N * P).natDegree = d
  rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul hn.ne', deg]
  rw [natDegree_one,natDegree_C_mul hn.ne',deg]; exact hd

/-- Formally, f(z)=P(−z) for a natural-coefficient polynomial P and P(0)=1. -/
theorem constant_one (d N : ℕ) : (family d N).coeff 0 = 1 := by
  have h := family_zero d N
  simpa [ev] using h

end MO181449
namespace MO181449
open Finset Polynomial

/-- The finite-difference leading coefficient forces a lower bound on the
maximum of the absolute integer values at 0,…,d. -/
theorem factorial_lower (f : ℤ[X]) (h0 : f ≠ 0) {M : ℤ}
    (hv : ∀ j ≤ f.natDegree, |f.eval (j:ℤ)| ≤ M) :
    (f.natDegree.factorial : ℤ) ≤ (2:ℤ)^f.natDegree*M := by
  let d := f.natDegree
  have diff := congr_fun (Polynomial.fwdDiff_iter_degree_eq_factorial f) (0:ℤ)
  rw [fwdDiff_iter_eq_sum_shift] at diff
  change (∑ i ∈ range (d+1), ((-1:ℤ)^(d-i)*d.choose i) • f.eval (0+i • (1:ℤ))) =
    f.leadingCoeff*(d.factorial : ℤ) at diff
  simp only [zero_add,nsmul_one,zsmul_eq_mul] at diff
  simp only [Int.cast_id] at diff
  have absL : (1:ℤ) ≤ |f.leadingCoeff| := by
    have nz : |f.leadingCoeff| ≠ 0 := abs_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0)
    have h := abs_nonneg f.leadingCoeff
    omega
  calc
    _ ≤ |f.leadingCoeff| * d.factorial := by
      simpa [d] using mul_le_mul_of_nonneg_right absL (show (0:ℤ) ≤ d.factorial by positivity)
    _ = |∑ i ∈ range (d+1), ((-1:ℤ)^(d-i)*d.choose i)*f.eval (i:ℤ)| := by rw [diff,abs_mul]; simp
    _ ≤ ∑ i ∈ range (d+1), |((-1:ℤ)^(d-i)*d.choose i)*f.eval (i:ℤ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (d+1), (d.choose i:ℤ)*M := by
      apply sum_le_sum; intro i hi
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
      exact mul_le_mul_of_nonneg_left (hv i (by dsimp [d] at hi; simpa using hi)) (by positivity)
    _ = _ := by
      rw [←sum_mul]
      have h : (∑ i ∈ range (d+1), (d.choose i:ℤ))=(2:ℤ)^d := by exact_mod_cast Nat.sum_range_choose d
      rw [h]

/-- With fixed constant coefficient one, the term coming from node zero has fixed
size, which sharpens the original extrapolation upper bound. -/
theorem fixed_zero_upper (f : ℤ[X]) (h0 : f.eval 0=1) {M : ℤ}
    (hv : ∀ j ≤ f.natDegree, |f.eval (j:ℤ)| ≤ M) :
    |f.eval (-1)| ≤ (f.natDegree+1:ℕ) + (amplitude f.natDegree:ℤ)*M := by
  let d := f.natDegree
  let c := fun j : ℕ => (-1:ℤ)^(d+1-j)*(d+1).choose j * f.eval (-1+(j:ℤ))
  have diff := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := f) (n := d+1) (by dsimp [d]; omega)) (-1:ℤ)
  rw [fwdDiff_iter_eq_sum_shift] at diff
  have total : (∑ j ∈ range (d+2), c j)=0 := by simpa [c,d,nsmul_one,zsmul_eq_mul] using diff
  rw [sum_range_succ',sum_range_succ'] at total
  change ((∑ i ∈ range d, c (i+2))+c 1)+c 0=0 at total
  have abs0 : |c 0| = |f.eval (-1)| := by simp [c,abs_mul,abs_pow]
  have abs1 : |c 1| = (d+1:ℕ) := by simp [c,abs_mul,abs_pow,h0]; positivity
  have absTail (i : ℕ) (hi : i ∈ range d) :
      |c (i+2)| ≤ ((d+1).choose (i+2):ℤ)*M := by
    have h := hv (i+1) (by change i+1≤d; exact mem_range.mp hi)
    simp only [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
    rw [show -1+((i+2:ℕ):ℤ) = ((i+1:ℕ):ℤ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have opp : c 0 = - ((∑ i ∈ range d, c (i+2))+c 1) := by linarith
  calc
    _ = |(∑ i ∈ range d, c (i+2))+c 1| := by rw [←abs0,opp,abs_neg]
    _ ≤ |∑ i ∈ range d, c (i+2)| + |c 1| := abs_add_le _ _
    _ ≤ (∑ i ∈ range d, |c (i+2)|) + (d+1:ℕ) := by rw [abs1]; gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ i ∈ range d, ((d+1).choose (i+2):ℤ)*M) + (d+1:ℕ) := by gcongr with i hi; exact absTail i hi
    _ = _ := by
      rw [←sum_mul]
      have h : (∑ i ∈ range d, ((d+1).choose (i+2):ℤ))=(amplitude d:ℤ) := by exact_mod_cast binomial_tail d
      rw [h]; ring

/-- An explicit upper bound on the ratio for every integer polynomial of
exact degree d with constant coefficient one. -/
theorem sharp_upper (f : ℤ[X]) (h0 : f.eval 0 = 1) {M : ℤ}
    (hv : ∀ j ≤ f.natDegree, |f.eval (j:ℤ)| ≤ M) :
    |((f.eval (-1:ℤ) : ℤ) : ℝ)| / (M:ℝ) ≤ (amplitude f.natDegree : ℝ) +
      (((f.natDegree : ℝ)+1) * (2:ℝ)^f.natDegree) / f.natDegree.factorial := by
  let d := f.natDegree
  have hn : f ≠ 0 := fun h => by simp [h] at h0
  have hM : (0:ℝ) < M := by
    have h := hv 0 (Nat.zero_le _)
    simp [h0] at h
    exact_mod_cast (show (0:ℤ) < M by omega)
  have hD : (0:ℝ) < d.factorial := by positivity
  have fl : (d.factorial:ℝ) ≤ (2:ℝ)^d * M := by exact_mod_cast factorial_lower f hn hv
  have bound : |((f.eval (-1:ℤ) : ℤ) : ℝ)| ≤ ((d:ℝ)+1) + (amplitude d:ℝ)*M := by
    exact_mod_cast fixed_zero_upper f h0 hv
  have q : ((d:ℝ)+1) ≤ (((d:ℝ)+1)*(2:ℝ)^d / d.factorial)*(M:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hD]
    nlinarith only [mul_le_mul_of_nonneg_left fl (show 0≤(d:ℝ)+1 by positivity)]
  apply (div_le_iff₀ hM).mpr
  change _ ≤ ((amplitude d : ℝ) + (((d : ℝ)+1)*(2:ℝ)^d)/d.factorial) * (M:ℝ)
  rw [add_mul]
  linarith only [bound,q]

/-- In every positive degree such ratios approach amplitude d from below, even
under the source question’s alternating nonnegative integer coefficient constraint.
The polynomial in the question is the displayed natural polynomial evaluated at −z. -/
theorem alternating_examples (d : ℕ) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ[X], P.natDegree=d ∧ P.coeff 0=1 ∧ ∀ j ≤ d,
      ((amplitude d:ℝ)-ε) * |(ev P (-(j:ℤ)) : ℝ)| ≤ ev P 1 := by
  obtain ⟨N, hN, nodes⟩ := lower_approximation d he
  exact ⟨family d N, family_degree hd hN, constant_one .., nodes⟩

end MO181449
namespace MO181449
open Finset Polynomial

noncomputable def signed (p : ℕ[X]) : ℤ[X] := (p.map (Nat.castRingHom ℤ)).comp (-X)

theorem eval_signed (p : ℕ[X]) (z : ℤ) : (signed p).eval z = ev p (-z) := by
  simp [signed,ev,eval_comp,eval₂_eq_eval_map]

theorem degree_signed (p : ℕ[X]) : (signed p).natDegree = p.natDegree := by
  rw [signed,natDegree_comp,natDegree_neg,natDegree_X,mul_one]
  exact natDegree_map_eq_of_injective (f:=Nat.castRingHom ℤ) (fun _ _ h => Int.ofNat_inj.mp h) p

/-- An arbitrary polynomial which vanishes at the first d−s grid nodes has
only s+1 nonzero contributions in its extrapolation formula. -/
theorem vanishing_extrapolation {d s : ℕ} (hs : s ≤ d) (g : ℤ[X]) (hg : g.natDegree ≤ d)
    (hz : ∀ k<d-s, g.eval (k:ℤ)=0) {M : ℤ}
    (hv : ∀ j ≤ d, |g.eval (j:ℤ)| ≤ M) :
    |g.eval (-1)| ≤ (s+1:ℕ) * ((d+1)^s:ℕ) * M := by
  let c := fun j : ℕ => (-1:ℤ)^(d+1-j)*(d+1).choose j * g.eval (-1+(j:ℤ))
  have diff := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := g) (n := d+1) (by omega)) (-1:ℤ)
  rw [fwdDiff_iter_eq_sum_shift] at diff
  have total : (∑ j ∈ range (d+2), c j)=0 := by simpa [c,nsmul_one,zsmul_eq_mul] using diff
  rw [sum_range_succ'] at total
  change (∑ j ∈ range (d+1), c (j+1))+c 0=0 at total
  rw [show d+1=(d-s)+(s+1) by omega,sum_range_add] at total
  have az : ∑ i ∈ range (d-s), c (i+1)=0 := by
    apply sum_eq_zero; intro i hi
    simp [c,hz _ (mem_range.mp hi)]
  rw [az,zero_add] at total
  have ac : |c 0|=|g.eval (-1)| := by simp [c,abs_mul,abs_pow]
  have point (i : ℕ) (hi : i ∈ range (s+1)) :
      |c (d-s+i+1)| ≤ ((d+1)^s:ℕ)*M := by
    have hi' := mem_range.mp hi
    have le : d-s+i+1 ≤ d+1 := by omega
    have ch : (d+1).choose (d-s+i+1) ≤ (d+1)^s := by
      rw [←Nat.choose_symm le]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
    rw [show -1+((d-s+i+1:ℕ):ℤ)=((d-s+i:ℕ):ℤ) by push_cast; ring]
    exact mul_le_mul (by exact_mod_cast ch) (hv _ (by omega)) (abs_nonneg _) (by positivity)
  have opp : c 0 = -(∑ j ∈ range (s+1), c (d-s+j+1)) := by linarith
  calc
    _ = |∑ j ∈ range (s+1), c (d-s+j+1)| := by rw [←ac,opp,abs_neg]
    _ ≤ ∑ j ∈ range (s+1), |c (d-s+j+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (s+1), (((d+1)^s:ℕ):ℤ)*M := sum_le_sum point
    _ = _ := by simp [mul_assoc]

/-- Natural coefficient quotient multiplied by the mandatory zero factors. -/
noncomputable def flat (r : ℕ) (H : ℕ[X]) : ℕ[X] := 1 + (∏ i ∈ range r, (X+C i)) * H

theorem eval_flat (r : ℕ) (H : ℕ[X]) (z : ℤ) :
    ev (flat r H) z = 1 + (∏ i ∈ range r, (z+(i:ℤ))) * ev H z := by
  simp [flat,ev,eval₂_finsetProd]

theorem flat_at_one (r : ℕ) (H : ℕ[X]) : ev (flat r H) 1 = 1+(r.factorial:ℤ)*(H.eval 1:ℕ) := by
  rw [eval_flat]
  have h : (∏ i ∈ range r, ((1:ℤ)+i)) = r.factorial := by
    simpa [add_comm] using (show (∏ i ∈ range r, ((i:ℤ)+1))=r.factorial by
      exact_mod_cast Finset.prod_range_add_one_eq_factorial r)
  rw [h]
  simp [ev,eval₂_at_one]

theorem flat_at_initial {r k : ℕ} (hk : k<r) (H : ℕ[X]) : ev (flat r H) (-(k:ℤ))=1 := by
  rw [eval_flat]
  have hz : (∏ i ∈ range r, (-(k:ℤ)+i))=0 :=
    Finset.prod_eq_zero (i:=k) (mem_range.mpr hk) (by simp)
  simp [hz]

theorem quotient_bound {s k d : ℕ} (hk : k≤d) (H : ℕ[X]) (hH : H.natDegree ≤ s) :
    |ev H (-(k:ℤ))| ≤ (H.eval 1:ℕ) * ((d+1)^s:ℕ) := by
  let p := H.map (Nat.castRingHom ℤ)
  have evp (x : ℤ) : ev H x = p.eval x := by simp [ev,p,eval₂_eq_eval_map]
  have deg : p.natDegree ≤ s := (show p.natDegree ≤ H.natDegree from natDegree_map_le).trans hH
  have ep := Polynomial.eval_eq_sum_range' (p:=p) (n:=s+1) (by omega) (-(k:ℤ))
  rw [evp,ep]
  calc
    _ ≤ ∑ i ∈ range (s+1), |p.coeff i * (-(k:ℤ))^i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (s+1), (H.coeff i:ℤ)*((d+1)^s:ℕ) := by
      apply sum_le_sum; intro i hi
      simp only [p,coeff_map,abs_mul,abs_pow,abs_neg,Int.abs_natCast]
      change |(H.coeff i:ℤ)| * (k:ℤ)^i ≤ _
      rw [Int.abs_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (Nat.pow_le_pow_left (show k ≤ d+1 by omega) i).trans
        (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega))
    _ = _ := by
      rw [←sum_mul]
      have e := Polynomial.eval_eq_sum_range' (p:=H) (n:=s+1) (by omega) (1:ℕ)
      simp only [one_pow,mul_one] at e
      rw [e]; norm_cast

theorem flat_node {d s k : ℕ} (hs : s≤d) (hk : k≤d) (H : ℕ[X]) (hH : H.natDegree ≤ s) :
    |ev (flat (d-s) H) (-(k:ℤ))| ≤ ev (flat (d-s) H) 1 * ((d+1)^(2*s):ℕ) := by
  let r := d-s
  have hc : 1 ≤ (d+1)^(2*s) := Nat.one_le_pow _ _ (by omega)
  rw [flat_at_one]
  by_cases hr : k<r
  · rw [flat_at_initial hr]; simp only [abs_one]
    have q : (1:ℤ) ≤ ((d+1)^(2*s):ℕ) := by exact_mod_cast hc
    nlinarith only [q, mul_nonneg (show (0:ℤ) ≤ (d-s).factorial*(H.eval 1:ℕ) by positivity) (show (0:ℤ) ≤ ((d+1)^(2*s):ℕ) by positivity)]
  · have rk : r≤k := by omega
    have prod : |∏ i ∈ range r, (-(k:ℤ)+i)| = (r.factorial:ℤ)*(k.choose r:ℕ) := by
      rw [Finset.abs_prod]
      have eq : (∏ i ∈ range r, |-(k:ℤ)+i|) = ↑(k.descFactorial r) := by
        rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
        apply prod_congr rfl; intro i hi
        have h := mem_range.mp hi
        rw [Nat.cast_sub (by omega : i ≤ k),abs_of_nonpos (by omega)]; ring
      rw [eq,Nat.descFactorial_eq_factorial_mul_choose]; norm_cast
    have ch : k.choose r ≤ (d+1)^s := by
      rw [←Nat.choose_symm rk]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [r];omega)))
    have c : (k.choose r:ℤ) ≤ ((d+1)^s:ℕ) := by exact_mod_cast ch
    have cp : (0:ℤ) ≤ ((d+1)^s:ℕ) := by positivity
    have a := mul_le_mul_of_nonneg_left c (show (0:ℤ) ≤ r.factorial by positivity)
    have b := quotient_bound hk H hH
    have prodBound := mul_le_mul a b (abs_nonneg _) (by positivity)
    have ident : ((d+1)^(2*s):ℕ) = (d+1)^s*(d+1)^s := by rw [two_mul,pow_add]
    change |ev (flat r H) (-(k:ℤ))| ≤ (1+(r.factorial:ℤ)*(H.eval 1:ℕ))*((d+1)^(2*s):ℕ)
    rw [eval_flat]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,prod,ident]
    push_cast at prodBound ⊢
    have q : (1:ℤ) ≤ (d+1:ℤ)^s*(d+1:ℤ)^s := by exact_mod_cast ident ▸ hc
    nlinarith only [prodBound,q]

theorem flat_degree (r : ℕ) (H : ℕ[X]) :
    (flat r H).natDegree ≤ r+H.natDegree := by
  have h : (∏ i ∈ range r, (X+C i:ℕ[X])).natDegree=r := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C i]
    simp only [natDegree_X_add_C, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by rw [h])))

theorem flat_tail_upper {d s : ℕ} (hs : s<d) (H : ℕ[X]) (hH : H.natDegree ≤ s)
    {M : ℤ} (hm : ∀ k ≤ d, |ev (flat (d-s) H) (-(k:ℤ))| ≤ M) :
    ev (flat (d-s) H) 1 ≤ (1+2*(s+1:ℕ)*((d+1)^s:ℕ))*M := by
  let f := signed (flat (d-s) H)
  let g := f-1
  have hM := hm 0 (Nat.zero_le _)
  rw [flat_at_initial (by omega : 0<d-s)] at hM
  simp only [abs_one] at hM
  have hdeg : g.natDegree ≤ d := by
    apply (natDegree_sub_le ..).trans
    rw [show f.natDegree=_ from degree_signed _,natDegree_one]
    exact max_le ((flat_degree ..).trans (by omega)) (Nat.zero_le _)
  have hz (k : ℕ) (hk : k<d-s) : g.eval (k:ℤ)=0 := by
    simp [g,f,eval_signed,flat_at_initial hk]
  have hb (k : ℕ) (hk : k≤d) : |g.eval (k:ℤ)| ≤ M+1 := by
    simp only [g,f,eval_sub,eval_signed,eval_one]
    exact (abs_sub _ _).trans (by simpa using add_le_add_right (hm k hk) 1)
  have ext := vanishing_extrapolation hs.le g hdeg hz hb
  have he : g.eval (-1)=ev (flat (d-s) H) 1-1 := by simp [g,f,eval_signed]
  rw [he] at ext
  have pos : 0≤ev (flat (d-s) H) 1-1 := by rw [flat_at_one]; simp; positivity
  rw [abs_of_nonneg pos] at ext
  have c := mul_le_mul_of_nonneg_left hM (show (0:ℤ) ≤ (s+1:ℕ)*((d+1)^s:ℕ) by positivity)
  nlinarith only [ext,c,hM]

/-- Maximum of the absolute values of P(−k) over the original grid. -/
noncomputable def gridMax (d : ℕ) (P : ℕ[X]) : ℤ :=
  (range (d+1)).sup' ⟨0, by simp⟩ fun k => |ev P (-(k:ℤ))|

theorem node_le_gridMax {d k : ℕ} (hk : k≤d) (P : ℕ[X]) :
    |ev P (-(k:ℤ))| ≤ gridMax d P :=
  Finset.le_sup' (s:=range (d+1)) (fun i => |ev P (-(i:ℤ))|) (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Both sides of the original amplification ratio under the rising-factorial
coefficient condition. In particular, a fixed quotient degree gives polynomial
bounds independently of the size of its coefficients. -/
theorem flat_ratio {d s : ℕ} (hs : s<d) (H : ℕ[X]) (hH : H.natDegree ≤ s) :
    (1:ℝ)/(d+1:ℝ)^(2*s) ≤
      (ev (flat (d-s) H) 1:ℝ)/(gridMax d (flat (d-s) H):ℝ) ∧
    (ev (flat (d-s) H) 1:ℝ)/(gridMax d (flat (d-s) H):ℝ) ≤
      1+2*((s:ℝ)+1)*(d+1:ℝ)^s := by
  let P := flat (d-s) H
  have mx : gridMax d P ≤ ev P 1 * ((d+1)^(2*s):ℕ) :=
    Finset.sup'_le _ _ (fun k hk => flat_node hs.le (by have := mem_range.mp hk; omega) H hH)
  have mp : (0:ℝ) < (gridMax d P:ℝ) := by
    have h := node_le_gridMax (k:=0) (Nat.zero_le d) P
    change |ev (flat (d-s) H) (-((0:ℕ):ℤ))| ≤ _ at h
    rw [flat_at_initial (by omega : 0<d-s),abs_one] at h
    exact_mod_cast (show (0:ℤ) < gridMax d P by omega)
  have pw : (0:ℝ) < (d+1:ℝ)^(2*s) := by positivity
  constructor
  · apply (div_le_div_iff₀ pw mp).mpr
    rw [one_mul]
    exact_mod_cast mx
  · apply (div_le_iff₀ mp).mpr
    exact_mod_cast flat_tail_upper hs H hH (fun k hk => node_le_gridMax hk P)

end MO181449
namespace MO181449
open Finset Polynomial Filter Topology

/-- The range of the original amplification ratio over the entire alternating
integer coefficient class, in degree exactly d, with constant coefficient one. -/
def ratios (d : ℕ) : Set ℝ :=
  {x | ∃ P : ℕ[X], P.natDegree=d ∧ P.coeff 0=1 ∧
    x = (ev P 1:ℝ)/(gridMax d P:ℝ)}

theorem ratio_upper {d : ℕ} {x : ℝ} (hx : x ∈ ratios d) :
    x ≤ (amplitude d:ℝ) + (((d:ℝ)+1)*2^d)/d.factorial := by
  obtain ⟨P,hp,hc,rfl⟩ := hx
  let f := signed P
  have deg : f.natDegree=d := (degree_signed P).trans hp
  have z : f.eval 0=1 := by simp [f,eval_signed,ev,hc]
  have b (k : ℕ) (hk : k≤f.natDegree) : |f.eval (k:ℤ)| ≤ gridMax d P := by
    rw [deg] at hk
    simpa [f,eval_signed] using node_le_gridMax hk P
  have au := sharp_upper f z b
  rw [deg,show f.eval (-1)=ev P 1 by simp [f,eval_signed]] at au
  have nz : (0:ℤ) ≤ ev P 1 := by simp [ev,eval₂_at_one]
  simpa [abs_of_nonneg (show (0:ℝ) ≤ (ev P 1:ℝ) by exact_mod_cast nz)] using au

theorem ratio_approaches {d : ℕ} (hd : 0<d) {ε : ℝ} (he : 0<ε) :
    ∃ x ∈ ratios d, (amplitude d:ℝ)-ε ≤ x := by
  obtain ⟨P,deg,h0,nodes⟩ := alternating_examples d hd he
  refine ⟨_,⟨P,deg,h0,rfl⟩,?_⟩
  obtain ⟨j,hj,mx⟩ := Finset.exists_mem_eq_sup' (s:=range (d+1)) ⟨0,by simp⟩
    (fun k => |ev P (-(k:ℤ))|)
  change gridMax d P = _ at mx
  have mp : (0:ℝ) < (gridMax d P:ℝ) := by
    have h := node_le_gridMax (k:=0) (Nat.zero_le d) P
    simp [ev,h0] at h
    exact_mod_cast (show (0:ℤ) < gridMax d P by omega)
  apply (le_div_iff₀ mp).mpr
  rw [mx]
  exact_mod_cast nodes j (by have := mem_range.mp hj; omega)

/-- The least upper bound for the entire alternating class is determined up
to an additive error which tends to zero, uniformly over all coefficients. -/
theorem sharp_supremum {d : ℕ} (hd : 0<d) :
    (amplitude d:ℝ) ≤ sSup (ratios d) ∧
    sSup (ratios d) ≤ (amplitude d:ℝ) + (((d:ℝ)+1)*2^d)/d.factorial := by
  have b : BddAbove (ratios d) := ⟨_,fun _ hx => ratio_upper hx⟩
  obtain ⟨x,hx,_⟩ := ratio_approaches hd (show (0:ℝ)<1 by norm_num)
  refine ⟨?_,csSup_le ⟨x,hx⟩ (fun _ h => ratio_upper h)⟩
  by_contra! h
  let ε := ((amplitude d:ℝ)-sSup (ratios d))/2
  have hp : 0<ε := by dsimp [ε]; linarith
  obtain ⟨y,hy,ey⟩ := ratio_approaches hd hp
  have hy' := le_csSup b hy
  dsimp [ε] at ey
  linarith

theorem error_tends_to_zero :
    Tendsto (fun d : ℕ => (((d:ℝ)+1)*2^d)/(d.factorial:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (FloorSemiring.tendsto_pow_div_factorial_atTop (4:ℝ))
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self (n:=n)
  have h' := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^n by positivity)
  simpa only [←mul_pow,show (2:ℝ)*2=4 by norm_num] using h'

/-- The additive error for the worst amplification in the full class tends to zero. -/
theorem supremum_asymptotic :
    Tendsto (fun d : ℕ => sSup (ratios d)-(amplitude d:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ error_tends_to_zero
  · filter_upwards [eventually_gt_atTop 0] with d hd using sub_nonneg.mpr (sharp_supremum hd).1
  · filter_upwards [eventually_gt_atTop 0] with d hd
    linarith only [(sharp_supremum hd).2]

/-- The actual two-sided logarithmic conclusion for polynomial families whose
rising-factorial quotient degrees grow more slowly than d / log(d+1). -/
theorem flat_subexponential (s : ℕ → ℕ) (H : ℕ → ℕ[X])
    (hdeg : ∀ᶠ d in atTop, s d < d ∧ (H d).natDegree ≤ s d)
    (hsmall : Tendsto (fun d : ℕ => ((s d:ℝ)+1)*Real.log (d+1:ℝ)/(d:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => Real.log ((ev (flat (d-s d) (H d)) 1:ℝ) /
      (gridMax d (flat (d-s d) (H d)):ℝ)) / (d:ℝ)) atTop (𝓝 0) := by
  let m := fun d : ℕ => (ev (flat (d-s d) (H d)) 1:ℝ)/(gridMax d (flat (d-s d) (H d)):ℝ)
  change Tendsto (fun d : ℕ => Real.log (m d)/(d:ℝ)) atTop (𝓝 0)
  have blob := hsmall.const_mul 3
  rw [mul_zero] at blob
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using blob.neg) blob
  all_goals filter_upwards [hdeg] with d hd
  all_goals
    obtain ⟨sd,deg⟩ := hd
    obtain ⟨lower,upper⟩ := flat_ratio sd (H d) deg
    let B := (d:ℝ)+1
    have b2 : (2:ℝ)≤B := by dsimp [B]; exact_mod_cast (show 2 ≤ d+1 by omega)
    have bz : (0:ℝ)<B := by linarith
    have b1 : (1:ℝ)≤B := by linarith
    have bpow : (1:ℝ) ≤ B^(s d) := one_le_pow₀ b1
    have sb : ((s d:ℝ)+1)≤B := by dsimp [B]; exact_mod_cast (show s d+1≤d+1 by omega)
    have nz : 0 < m d := (one_div_pos.mpr (pow_pos bz _)).trans_le lower
    have logp : 0≤Real.log B := Real.log_nonneg b1
    have dz : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  · have lo := Real.log_le_log (one_div_pos.mpr (pow_pos bz (2*s d))) lower
    change Real.log (1/B^(2*s d))≤Real.log (m d) at lo
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one,Real.log_pow] at lo
    push_cast at lo
    change -(3*(((s d:ℝ)+1)*Real.log B/(d:ℝ))) ≤ Real.log (m d)/(d:ℝ)
    rw [mul_div_assoc',←neg_div]
    apply div_le_div_of_nonneg_right _ dz.le
    nlinarith only [lo,logp,mul_nonneg (show 0≤(s d:ℝ) by positivity) logp]
  · have hcoeff : 1+2*B ≤ B^3 := by nlinarith only [b2, mul_nonneg (by linarith : 0≤B-2) (sq_nonneg B),sq_nonneg (B-1)]
    have big : m d ≤ B^(s d+3) := by
      apply upper.trans
      change 1+2*((s d:ℝ)+1)*B^(s d) ≤ _
      rw [pow_add]
      nlinarith only [bpow, mul_le_mul_of_nonneg_right hcoeff (pow_pos bz (s d)).le,
        mul_le_mul_of_nonneg_right sb (pow_pos bz (s d)).le]
    have up := Real.log_le_log nz big
    rw [Real.log_pow] at up
    push_cast at up
    change Real.log (m d)/(d:ℝ) ≤ 3*(((s d:ℝ)+1)*Real.log B/(d:ℝ))
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ dz.le
    nlinarith only [up,mul_nonneg (show 0≤(s d:ℝ) by positivity) logp]

end MO181449
