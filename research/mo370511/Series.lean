import Mathlib

open Finset PowerSeries
open scoped ArithmeticFunction.Moebius

namespace MobiusPolyBernoulli

abbrev Series := PowerSeries ℚ

/-- The Taylor series of 1 - exp(-a t). -/
noncomputable def gap (a : ℚ) : Series :=
  1 - PowerSeries.mk fun k => (-a)^k / k.factorial

/-- Remove a common factor t from a series with zero constant coefficient. -/
noncomputable def removeT (f : Series) : Series :=
  PowerSeries.mk fun k => coeff (k+1) f

/-- The composition Li_m(z)/z, expanded for z with zero constant coefficient. -/
noncomputable def polylogFactor (m : ℤ) (z : Series) : Series :=
  PowerSeries.mk fun k => ∑ j ∈ range (k+1), coeff k (z^j) / ((j+1 : ℕ) : ℚ)^m

noncomputable def divisorSeries (m : ℤ) (e d : ℚ) : Series :=
  removeT (gap e) * polylogFactor m (gap e) * (removeT (gap d))⁻¹

noncomputable def generatingSeries (m : ℤ) (n : ℕ) : Series :=
  ∑ d ∈ n.divisors, divisorSeries m (μ d) d

theorem gap_constant (a : ℚ) : constantCoeff (gap a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [gap]

theorem removeT_gap_constant (a : ℚ) : constantCoeff (removeT (gap a)) = a := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [removeT, gap, coeff_mk]

theorem polylogFactor_constant (m : ℤ) (z : Series) :
    constantCoeff (polylogFactor m z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [polylogFactor, coeff_mk]

theorem divisor_constant (m : ℤ) (e d : ℚ) :
    constantCoeff (divisorSeries m e d) = e/d := by
  simp [divisorSeries, constantCoeff_inv, removeT_gap_constant, polylogFactor_constant,
    div_eq_mul_inv]

theorem divisor_sum (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (μ d : ℚ)/(d : ℚ)) = n.totient / (n : ℚ) := by
  have sums : ∀ (t : ℕ), 0 < t → ∑ d ∈ t.divisors, (d.totient : ℚ) = (t : ℚ) := by
    intro t _
    exact_mod_cast Nat.sum_totient t
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (d.totient : ℚ)) (g := fun t => (t : ℚ))).mp sums n hn
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (μ i : ℚ) * (j : ℚ))] at h
  rw [eq_div_iff (by exact_mod_cast hn.ne'), Finset.sum_mul, ← h]
  apply Finset.sum_congr rfl
  intro d hd
  have dp : 0 < d := Nat.pos_of_mem_divisors hd
  have eqn : ((n / d : ℕ) : ℚ) * (d : ℚ) = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [← eqn]
  field_simp

theorem constant_eq_totient_ratio (m : ℤ) (n : ℕ) (hn : 0 < n) :
    constantCoeff (generatingSeries m n) = n.totient / (n : ℚ) := by
  simpa [generatingSeries, divisor_constant] using divisor_sum n hn

theorem no_finite_cardinality (m : ℤ) (n : ℕ) (hn : 1 < n) (K : ℕ) :
    constantCoeff (generatingSeries m n) ≠ (K : ℚ) := by
  rw [constant_eq_totient_ratio m n (by omega)]
  have hpos : (0 : ℚ) < (n.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hlt : (n.totient : ℚ) < (n : ℚ) := by exact_mod_cast Nat.totient_lt n hn
  have hn' : (0 : ℚ) < (n : ℚ) := by positivity
  have upper : (n.totient : ℚ) / n < 1 := (div_lt_one hn').mpr hlt
  have lower : 0 < (n.totient : ℚ) / n := div_pos hpos hn'
  intro eqK
  rw [eqK] at upper lower
  have : K < 1 := by exact_mod_cast upper
  have : 0 < K := by exact_mod_cast lower
  omega

/-- An ordered list of j nonempty polylogarithm blocks receives weight (j+1)^(-m). -/
noncomputable def firstLists (m : ℤ) (z : Series) (k : ℕ) : Series :=
  ∑ j ∈ range (k+1), z^j * C (((j+1 : ℕ) : ℚ)^m)⁻¹

theorem firstLists_agree (m : ℤ) (z : Series) (hz : constantCoeff z = 0) (k : ℕ) :
    (X : Series)^(k+1) ∣ polylogFactor m z - firstLists m z k := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub, sub_eq_zero]
  simp only [polylogFactor, coeff_mk, firstLists, map_sum, coeff_mul_C, div_eq_mul_inv]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  have hij : i < j := by simp at hj; omega
  have hzj := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) j
  rw [(X_pow_dvd_iff.mp hzj) i hij, zero_mul]

/-- Nonempty correction blocks account for the reciprocal of the denominator. -/
noncomputable def correction (d : ℚ) : Series := 1 - C d⁻¹ * removeT (gap d)

noncomputable def secondLists (d : ℚ) (k : ℕ) : Series :=
  (∑ h ∈ range (k+1), (correction d)^h) * C d⁻¹

theorem correction_constant (d : ℚ) (hd : d ≠ 0) : constantCoeff (correction d) = 0 := by
  simp [correction, removeT_gap_constant, hd]

theorem secondLists_agree (d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    (X : Series)^(k+1) ∣ (removeT (gap d))⁻¹ - secondLists d k := by
  let D := removeT (gap d)
  let Q := correction d
  have hu : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by simpa [D, removeT_gap_constant] using hd)
  have hQ : 1 - Q = C d⁻¹ * D := by simp [Q, correction, D]
  have hs : secondLists d k * D = 1 - Q^(k+1) := by
    unfold secondLists
    rw [mul_assoc, ← hQ]
    exact geom_sum_mul_neg Q (k+1)
  have hrem : D⁻¹ - secondLists d k = Q^(k+1) * D⁻¹ := by
    calc
      D⁻¹ - secondLists d k = (1 - secondLists d k * D) * D⁻¹ := by
        rw [sub_mul, one_mul, mul_assoc, hu, mul_one]
      _ = _ := by rw [hs]; ring
  change (X : Series)^(k+1) ∣ D⁻¹ - secondLists d k
  rw [hrem]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (correction_constant d hd)) _) _

/-- Labelled product of a distinguished block, j first blocks, and h correction blocks.
Multiplication by k! turns an ordinary power-series coefficient into a labelled count. -/
noncomputable def blockWeight (m : ℤ) (e d : ℚ) (k : ℕ) : ℚ :=
  (k.factorial : ℚ) * coeff k (removeT (gap e) * firstLists m (gap e) k * secondLists d k)

theorem weighted_divisor (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    (k.factorial : ℚ) * coeff k (divisorSeries m e d) = blockWeight m e d k := by
  let A := removeT (gap e)
  let L := polylogFactor m (gap e)
  let F := firstLists m (gap e) k
  let I := (removeT (gap d))⁻¹
  let G := secondLists d k
  have hx : (X : Series)^(k+1) ∣ A * L * I - A * F * G := by
    have e1 := dvd_mul_of_dvd_right (firstLists_agree m (gap e) (gap_constant e) k) A
    have e2 := dvd_mul_of_dvd_left e1 I
    have e3 := dvd_mul_of_dvd_right (secondLists_agree d hd k) (A * F)
    apply (show A * L * I - A * F * G = A * (L - F) * I + A * F * (I - G) by ring) ▸ dvd_add e2 e3
  have h := X_pow_dvd_iff.mp hx k (by omega)
  rw [map_sub, sub_eq_zero] at h
  exact congrArg ((k.factorial : ℚ) * ·) h

theorem signed_labelled_formula (m : ℤ) (n k : ℕ) :
    (k.factorial : ℚ) * coeff k (generatingSeries m n) =
      ∑ d ∈ n.divisors, blockWeight m (μ d) d k := by
  rw [generatingSeries, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact weighted_divisor _ _ _ (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne') _

/-- Choose the labels of the left component of an ordered pair. -/
def split (f g : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ s ∈ range (k+1), (k.choose s : ℚ) * f s * g (k-s)

def lists (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => fun k => if k = 0 then 1 else 0
  | j+1 => fun k => split (lists f j) f k

def firstBlock (e : ℚ) (r : ℕ) : ℚ := if r = 0 then 0 else -(-e)^r

def distinguished (e : ℚ) (r : ℕ) : ℚ := e * (-e)^r / (r+1)

def correctionBlock (d : ℚ) (r : ℕ) : ℚ :=
  if r = 0 then 0 else -(-d)^r / (r+1)

/-- A formula using only labelled subset choices, finite rational arithmetic, and divisor sums. -/
def countOne (m : ℤ) (e d : ℚ) (k : ℕ) : ℚ :=
  split (split (distinguished e)
    (fun r => ∑ j ∈ range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m))
    (fun r => (∑ h ∈ range (k+1), lists (correctionBlock d) h r) / d) k

noncomputable def labels (f : Series) (k : ℕ) : ℚ := (k.factorial : ℚ) * coeff k f

theorem labels_mul (f g : Series) (k : ℕ) :
    labels (f*g) k = split (labels f) (labels g) k := by
  unfold labels split
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Finset.mem_range_succ_iff.mp hi
  have h : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k-i).factorial : ℚ) = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← h]
  ring

theorem labels_pow (f : Series) (j : ℕ) : labels (f^j) = lists (labels f) j := by
  induction j with
  | zero =>
    funext k
    cases k <;> simp [labels, lists, coeff_one]
  | succ j ih =>
    funext k
    rw [pow_succ, labels_mul, ih, lists]

theorem labels_gap (e : ℚ) : labels (gap e) = firstBlock e := by
  funext k
  cases k with
  | zero => simp [labels, firstBlock, gap]
  | succ n =>
    simp [labels, firstBlock, gap, coeff_one, coeff_mk]
    field_simp

theorem labels_remove (e : ℚ) : labels (removeT (gap e)) = distinguished e := by
  funext k
  simp [labels, removeT, gap, distinguished, coeff_one, coeff_mk, Nat.factorial_succ, pow_succ]
  field_simp

theorem labels_correction (d : ℚ) (hd : d ≠ 0) :
    labels (correction d) = correctionBlock d := by
  funext k
  cases k with
  | zero => simp [labels, coeff_zero_eq_constantCoeff_apply, correction_constant d hd, correctionBlock]
  | succ k =>
    have h := congrFun (labels_remove d) (k+1)
    unfold labels at h
    simp [labels, correction, coeff_one, coeff_C_mul, correctionBlock]
    unfold distinguished at h
    field_simp [hd] at h ⊢
    push_cast at h
    linear_combination -h

theorem labels_first (m : ℤ) (e : ℚ) (k r : ℕ) :
    labels (firstLists m (gap e) k) r =
    ∑ j ∈ range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m := by
  unfold labels firstLists
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_mul_C, ← mul_assoc, ← labels, labels_pow, labels_gap, div_eq_mul_inv]

theorem labels_second (d : ℚ) (hd : d ≠ 0) (k r : ℕ) :
    labels (secondLists d k) r = (∑ h ∈ range (k+1), lists (correctionBlock d) h r) / d := by
  unfold labels secondLists
  rw [coeff_mul_C, ← mul_assoc, map_sum, Finset.mul_sum, div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [← labels, labels_pow, labels_correction d hd]

theorem labelled_subset_count (m : ℤ) (n k : ℕ) :
    labels (generatingSeries m n) k = ∑ d ∈ n.divisors, countOne m (μ d) d k := by
  rw [labels, signed_labelled_formula]
  apply Finset.sum_congr rfl
  intro d hd
  have hp : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  change labels (_ * _) k = _
  unfold countOne
  have hmul (f g : Series) : labels (f*g) = split (labels f) (labels g) := funext (labels_mul f g)
  rw [hmul, hmul, labels_remove, funext (labels_first m (μ d) k),
    funext (labels_second d hp k)]

#print axioms labelled_subset_count
#print axioms signed_labelled_formula
#print axioms constant_eq_totient_ratio
#print axioms no_finite_cardinality

end MobiusPolyBernoulli
