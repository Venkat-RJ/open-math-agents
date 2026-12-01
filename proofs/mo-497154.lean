import OMAStatements.S_mo_497154

/-!
# Prime divisors of the powerful and squarefree parts

The number of prime squares dividing an integer has uniformly bounded average. In
contrast, the count of divisors in a fixed finite set of primes has limiting mean
`∑ 1/p` and variance at most that mean. Euler's divergence of the prime reciprocal
series allows the mean to be arbitrarily large. If an integer has at least as many
prime divisors in its powerful part as in its squarefree part, then it must have an
unusually small finite-prime count or many prime square divisors. The resulting upper
bound on the exceptional proportion tends to zero.

Aleksei Kulikov gave an affirmative argument for Andrej Leško's question using the
normal order of the number of prime divisors. See
<https://mathoverflow.net/questions/497154#comment1294713_497154>.
-/

open Filter Set
open scoped BigOperators Topology

namespace PowerfulDensity

noncomputable def average (x : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range x, f (i+1)) / (x : ℝ)

noncomputable def indicator (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℝ :=
  if P n then 1 else 0

noncomputable def divides (p n : ℕ) : ℝ := indicator (fun m ↦ p ∣ m) n

@[simp] theorem average_const {x : ℕ} (hx : 0 < x) (c : ℝ) :
    average x (fun _ ↦ c) = c := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  simp [average, hx']

@[simp] theorem average_add (x : ℕ) (f g : ℕ → ℝ) :
    average x (fun n ↦ f n + g n) = average x f + average x g := by
  simp [average, Finset.sum_add_distrib, add_div]

@[simp] theorem average_sub (x : ℕ) (f g : ℕ → ℝ) :
    average x (fun n ↦ f n - g n) = average x f - average x g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

@[simp] theorem average_mul (x : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    average x (fun n ↦ f n * c) = average x f * c := by
  simp only [average, ← Finset.sum_mul]
  ring

@[simp] theorem average_const_mul (x : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    average x (fun n ↦ c * f n) = c * average x f := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem average_sum {α : Type*} (x : ℕ) (P : Finset α) (f : α → ℕ → ℝ) :
    average x (fun n ↦ ∑ p ∈ P, f p n) = ∑ p ∈ P, average x (f p) := by
  unfold average
  simp only [Finset.sum_div]
  exact Finset.sum_comm

theorem average_mono (x : ℕ) {f g : ℕ → ℝ}
    (h : ∀ n, 0 < n → n ≤ x → f n ≤ g n) : average x f ≤ average x g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  exact h _ (by omega) (by have := Finset.mem_range.mp hi; omega)

theorem average_indicator (x : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    average x (indicator P) = (((Finset.range x).filter (fun i ↦ P (i+1))).card : ℝ) / (x : ℝ) := by
  simp only [average, indicator, Finset.card_filter, Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P (i+1) <;> simp [h]

theorem average_divides (x p : ℕ) : average x (divides p) = ((x/p : ℕ) : ℝ) / (x : ℝ) := by
  unfold divides
  rw [average_indicator, Nat.card_multiples]

theorem average_divides_le (x p : ℕ) (hp : 0 < p) : average x (divides p) ≤ 1 / (p : ℝ) := by
  rw [average_divides]
  cases x with
  | zero => simp
  | succ x =>
    have hx' : (0 : ℝ) < (x.succ : ℕ) := by positivity
    have hp' : (0 : ℝ) < p := by positivity
    apply (div_le_div_iff₀ hx' hp').mpr
    have h : ((x.succ / p : ℕ) : ℝ) * (p : ℝ) ≤ (x.succ : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self x.succ p
    linarith

theorem tendsto_average_divides (p : ℕ) (hp : 0 < p) :
    Tendsto (fun x ↦ average x (divides p)) atTop (𝓝 (1 / (p : ℝ))) := by
  have hInv : Tendsto (fun x : ℕ ↦ 1 / (x : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp' : (0 : ℝ) < (p : ℝ) := by positivity
  have hLo : ∀ᶠ x : ℕ in atTop, 1/(p : ℝ) - 1/(x : ℝ) ≤ average x (divides p) := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : (0 : ℝ) < (x : ℝ) := by positivity
    have h := Nat.div_add_mod x p
    have h1 : (p : ℝ) * ((x/p : ℕ) : ℝ) + (x % p : ℕ) = (x : ℝ) := by exact_mod_cast h
    have h2 : ((x % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt x hp
    have h3 : (x : ℝ) / p - 1 ≤ ((x/p : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hp').mpr
      nlinarith [h1,h2]
    rw [average_divides]
    calc
      1/(p : ℝ) - 1/(x : ℝ) = ((x : ℝ)/p - 1)/x := by
        field_simp [hx'.ne', hp'.ne']
      _ ≤ ((x/p : ℕ) : ℝ) / x := div_le_div_of_nonneg_right h3 hx'.le
  have hLower := hInv.const_sub (1/(p : ℝ))
  simp only [sub_zero] at hLower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds hLo
    (Eventually.of_forall (fun x ↦ average_divides_le x p hp))

noncomputable def reciprocal (p : ℕ) : ℝ := 1 / (p : ℝ)
noncomputable def center (p n : ℕ) : ℝ := divides p n - reciprocal p
noncomputable def primeCount (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, divides p n
noncomputable def mean (P : Finset ℕ) : ℝ := ∑ p ∈ P, reciprocal p
noncomputable def variance (P : Finset ℕ) (x : ℕ) : ℝ :=
  average x (fun n ↦ (primeCount P n - mean P)^2)

private theorem divides_square (p n : ℕ) : divides p n * divides p n = divides p n := by
  by_cases h : p ∣ n <;> simp [divides,indicator,h]

private theorem divides_mul {p q : ℕ} (h : Nat.Coprime p q) (n : ℕ) :
    divides p n * divides q n = divides (p*q) n := by
  have hh : p*q ∣ n ↔ p ∣ n ∧ q ∣ n := by
    constructor
    · intro h'
      exact ⟨(dvd_mul_right p q).trans h', (dvd_mul_left q p).trans h'⟩
    · exact fun h' ↦ h.mul_dvd_of_dvd_of_dvd h'.1 h'.2
  by_cases hP : p ∣ n <;> by_cases hQ : q ∣ n <;> simp [divides,indicator,hh,hP,hQ]

private theorem covariance_limit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (fun x ↦ average x (fun n ↦ center p n * center q n)) atTop
      (𝓝 (if p=q then reciprocal p - reciprocal p ^ 2 else 0)) := by
  let a := reciprocal p
  let b := reciprocal q
  let t := if p=q then a else a*b
  have hFirst : Tendsto (fun x ↦ average x (fun n ↦ divides p n * divides q n)) atTop (𝓝 t) := by
    by_cases he : p=q
    · subst q
      simpa [divides_square, t, a, reciprocal] using tendsto_average_divides p hp.pos
    · have ht : t = reciprocal (p*q) := by
        simp only [t, he, if_false, a, b, reciprocal, Nat.cast_mul]
        ring
      rw [ht]
      have hC := (Nat.coprime_primes hp hq).mpr he
      simp only [divides_mul hC, reciprocal]
      exact tendsto_average_divides (p*q) (Nat.mul_pos hp.pos hq.pos)
  have hP : Tendsto (fun x ↦ average x (divides p)) atTop (𝓝 a) :=
    tendsto_average_divides p hp.pos
  have hQ : Tendsto (fun x ↦ average x (divides q)) atTop (𝓝 b) :=
    tendsto_average_divides q hq.pos
  have hlim : Tendsto (fun x ↦
      average x (fun n ↦ divides p n * divides q n) - average x (divides p)*b -
        average x (divides q)*a + a*b) atTop (𝓝 (t-a*b-b*a+a*b)) :=
    ((hFirst.sub (hP.mul_const b)).sub (hQ.mul_const a)).add tendsto_const_nhds
  have hVal : t-a*b-b*a+a*b = if p=q then reciprocal p - reciprocal p ^ 2 else 0 := by
    by_cases he : p=q
    · subst q
      simp [t, b, a]
      ring
    · simp only [t, if_neg he]
      ring
  rw [hVal] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hfun : (fun n ↦ center p n * center q n) = fun n ↦
      divides p n * divides q n - divides p n*b - divides q n*a + a*b := by
    funext n
    simp only [center, a, b]
    ring
  rw [hfun]
  simp [average_const (show 0 < x by omega)]

private theorem variance_sum (P : Finset ℕ) (x : ℕ) : variance P x =
    ∑ p ∈ P, ∑ q ∈ P, average x (fun n ↦ center p n * center q n) := by
  have hf : (fun n ↦ (primeCount P n - mean P)^2) =
      fun n ↦ ∑ p ∈ P, ∑ q ∈ P, center p n * center q n := by
    funext n
    simp only [primeCount, mean, ← Finset.sum_sub_distrib, pow_two]
    exact Finset.sum_mul_sum P P (fun p ↦ center p n) (fun p ↦ center p n)
  rw [variance, hf, average_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact average_sum x P (fun q n ↦ center p n * center q n)

/-- On a fixed finite set of primes, the variance tends to the sum of the individual variances. -/
theorem variance_limit (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Tendsto (variance P) atTop (𝓝 (∑ p ∈ P, (reciprocal p - reciprocal p ^ 2))) := by
  have h := tendsto_finsetSum P (fun p hp ↦
    tendsto_finsetSum P (fun q hq ↦ covariance_limit (hP p hp) (hP q hq)))
  have hv : (∑ p ∈ P, ∑ q ∈ P, if p=q then reciprocal p - reciprocal p ^ 2 else 0) =
      ∑ p ∈ P, (reciprocal p - reciprocal p ^ 2) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [hp]
  rw [hv] at h
  exact h.congr (fun x ↦ (variance_sum P x).symm)

theorem exists_large_mean (L : ℝ) : ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) ∧ L < mean P := by
  classical
  let f : ℕ → ℝ := {p | Nat.Prime p}.indicator reciprocal
  have hnon : ∀ n, 0 ≤ f n := fun n ↦ indicator_nonneg (fun _ _ ↦ by unfold reciprocal; positivity) _
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnon).mp
    (show ¬ Summable f from not_summable_one_div_on_primes)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv (L+1))
  let P := (Finset.range N).filter Nat.Prime
  have hEq : mean P = ∑ p ∈ Finset.range N, f p := by
    unfold mean P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [f, hp]
  have hbound : L+1 ≤ mean P := hEq.symm ▸ hN N le_rfl
  exact ⟨P,fun p hp ↦ (Finset.mem_filter.mp hp).2,by linarith⟩

open OMA.S_mo_497154

def powerfulCount (n : ℕ) : ℕ := (pp n).primeFactors.card
def squarefreeCount (n : ℕ) : ℕ := (sqf n).primeFactors.card

def good (n : ℕ) : Prop := powerfulCount n < squarefreeCount n
instance (n : ℕ) : Decidable (good n) := Nat.decLt _ _

noncomputable def bad (n : ℕ) : ℝ := indicator (fun n ↦ ¬ good n) n

private theorem primeFactors_prod_powers (s : Finset ℕ) (a : ℕ → ℕ)
    (hp : ∀ p ∈ s, p.Prime) (ha : ∀ p ∈ s, a p ≠ 0) :
    (∏ p ∈ s, p^(a p)).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have hp' := hp p (Finset.mem_insert_self _ _)
    have ha' := ha p (Finset.mem_insert_self _ _)
    have hs' (q : ℕ) (hq : q ∈ s) := hp q (Finset.mem_insert_of_mem hq)
    have hsa (q : ℕ) (hq : q ∈ s) := ha q (Finset.mem_insert_of_mem hq)
    have hprod : ∏ q ∈ s, q ^ a q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq ↦ pow_ne_zero _ (hs' q hq).ne_zero)
    rw [Finset.prod_insert h, Nat.primeFactors_mul (pow_ne_zero _ hp'.ne_zero) hprod,
      Nat.primeFactors_prime_pow ha' hp', ih hs' hsa]
    simp

theorem powerful_primeFactors (n : ℕ) :
    (pp n).primeFactors = n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p) := by
  apply primeFactors_prod_powers
  · exact fun _ h ↦ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1
  · intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega

theorem squarefree_primeFactors (n : ℕ) :
    (sqf n).primeFactors = n.primeFactors.filter (fun p ↦ n.factorization p = 1) := by
  exact Nat.primeFactors_prod fun p hp ↦ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

theorem factorCount_partition (n : ℕ) : n.primeFactors.card = powerfulCount n + squarefreeCount n := by
  unfold powerfulCount squarefreeCount
  rw [powerful_primeFactors, squarefree_primeFactors]
  have hEq : n.primeFactors.filter (fun p ↦ n.factorization p = 1) =
      n.primeFactors.filter (fun p ↦ ¬ 2 ≤ n.factorization p) := by
    ext p
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hp
    obtain ⟨hp',hpd,hn⟩ := Nat.mem_primeFactors.mp hp
    have hF := hp'.factorization_pos_of_dvd hn hpd
    omega
  rw [hEq, Finset.card_filter_add_card_filter_not]

private theorem powerful_from_primesBelow {n x : ℕ} (hn : 0 < n) (hnx : n ≤ x) :
    (pp n).primeFactors = (x+1).primesBelow.filter (fun p ↦ p^2 ∣ n) := by
  rw [powerful_primeFactors]
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hp,hpd,_⟩,hF⟩
    have hle := Nat.le_of_dvd hn hpd
    exact ⟨⟨by omega,hp⟩,(hp.pow_dvd_iff_le_factorization hn.ne').mpr hF⟩
  · rintro ⟨⟨_,hp⟩,hpd⟩
    exact ⟨⟨hp,(dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hpd,hn.ne'⟩,
      (hp.pow_dvd_iff_le_factorization hn.ne').mp hpd⟩

theorem sum_indicator_card (P : Finset ℕ) (C : ℕ → Prop) [DecidablePred C] :
    (∑ p ∈ P, (if C p then (1 : ℝ) else 0)) = ((P.filter C).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : C p <;> simp [h]

theorem powerful_count_eq_sum {n x : ℕ} (hn : 0 < n) (hnx : n ≤ x) :
    (powerfulCount n : ℝ) = ∑ p ∈ (x+1).primesBelow, divides (p^2) n := by
  rw [powerfulCount, powerful_from_primesBelow hn hnx]
  exact (sum_indicator_card ((x+1).primesBelow) (fun p ↦ p^2 ∣ n)).symm

noncomputable def squareBound : ℝ := ∑' p : ℕ, 1 / (p : ℝ)^2

theorem squareBound_nonneg : 0 ≤ squareBound := tsum_nonneg (fun _ ↦ by positivity)

/-- The average number of prime square divisors is uniformly bounded. -/
theorem average_powerful_le (x : ℕ) : average x (fun n ↦ powerfulCount n) ≤ squareBound := by
  have hAvg : average x (fun n ↦ powerfulCount n) ≤
      average x (fun n ↦ ∑ p ∈ (x+1).primesBelow, divides (p^2) n) :=
    average_mono x (fun n hn hnx ↦ (powerful_count_eq_sum hn hnx).le)
  refine hAvg.trans ?_
  rw [average_sum]
  calc
    _ ≤ ∑ p ∈ (x+1).primesBelow, 1/(p : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Nat.mem_primesBelow.mp hp).2
      simpa using average_divides_le x (p^2) (pow_pos hp'.pos _)
    _ ≤ squareBound :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum _
        (fun p _ ↦ by positivity)

private theorem good_one : ¬ good 1 := by
  simp [good,powerfulCount,squarefreeCount,powerful_primeFactors,squarefree_primeFactors]

private theorem cnt_eq_filtered (x : ℕ) :
    ((Finset.range x).filter (fun i ↦ good (i+1))).card = cnt x := by
  unfold cnt
  apply Finset.card_bij (fun i _ ↦ i+1)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    have hlt := Finset.mem_range.mp h₁
    have h₂' : i ≠ 0 := by
      rintro rfl
      exact good_one h₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩, h₂⟩
  · intro a ha b hb h
    omega
  · intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₂n,hnx⟩ := Finset.mem_Icc.mp h₁
    have he : n-1+1 = n := by omega
    refine ⟨n-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,he⟩
    rwa [he]

theorem average_bad (x : ℕ) (hx : 0 < x) :
    average x bad = 1 - ((cnt x : ℝ) / (x : ℝ)) := by
  have hf : bad = fun n ↦ (1 : ℝ) - indicator good n := by
    funext n
    by_cases h : good n <;> simp [bad, indicator, h]
  rw [hf, average_sub, average_const hx, average_indicator, cnt_eq_filtered]

theorem average_bad_nonneg (x : ℕ) : 0 ≤ average x bad := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  by_cases h : good (i+1) <;> simp [bad, indicator, h]

private theorem primeCount_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : 0 < n) : primeCount P n ≤ (n.primeFactors.card : ℝ) := by
  have hf : primeCount P n = ((P.filter (fun p ↦ p ∣ n)).card : ℝ) := by
    exact sum_indicator_card P (fun p ↦ p ∣ n)
  rw [hf]
  have hsub : P.filter (fun p ↦ p ∣ n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hmem,hdiv⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hmem,hdiv,hn.ne'⟩
  exact_mod_cast Finset.card_le_card hsub

/-- If a number is exceptional, either its finite-prime count is well below the mean, or many
primes divide it to at least the second power. -/
theorem bad_pointwise {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hM : 0 < mean P)
    {n : ℕ} (hn : 0 < n) :
    bad n ≤ (4/(mean P)^2)*(primeCount P n - mean P)^2 + (4/(mean P))*(powerfulCount n : ℝ) := by
  by_cases hg : good n
  · simp only [bad, indicator, hg, not_true_eq_false, if_false]
    positivity
  · have hbad : bad n = 1 := by simp [bad,indicator,hg]
    have hnon : squarefreeCount n ≤ powerfulCount n := by
      simpa only [good, not_lt] using hg
    have hCount : (n.primeFactors.card : ℝ) ≤ (2 : ℝ)*(powerfulCount n : ℝ) := by
      rw [factorCount_partition, Nat.cast_add]
      have hnon' : (squarefreeCount n : ℝ) ≤ (powerfulCount n : ℝ) := by exact_mod_cast hnon
      linarith
    have hSmall : primeCount P n ≤ 2*(powerfulCount n : ℝ) :=
      (primeCount_le hP hn).trans hCount
    rw [hbad]
    by_cases h : primeCount P n ≤ mean P/2
    · have ht : (mean P)^2 ≤ 4 * (primeCount P n-mean P)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ mean P - 2*primeCount P n by linarith)
          (show 0 ≤ 3*mean P - 2*primeCount P n by linarith)]
      have hOne : (1 : ℝ) ≤ (4/(mean P)^2)*(primeCount P n-mean P)^2 := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (by positivity : 0 < (mean P)^2)).mpr (by simpa using ht)
      exact hOne.trans (le_add_of_nonneg_right (by positivity))
    · have hOne : (1 : ℝ) ≤ (4/(mean P))*(powerfulCount n : ℝ) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hM).mpr
        linarith
      exact hOne.trans (le_add_of_nonneg_left (by positivity))

theorem average_bad_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hM : 0 < mean P) (x : ℕ) :
    average x bad ≤ (4/(mean P)^2)*variance P x + (4/(mean P))*squareBound := by
  have h := average_mono x (fun n hn _ ↦ bad_pointwise hP hM hn)
  simp only [average_add, average_const_mul] at h
  have hPowers := mul_le_mul_of_nonneg_left (average_powerful_le x)
    (show 0 ≤ (4 : ℝ)/(mean P) by positivity)
  exact h.trans (add_le_add le_rfl hPowers)

/-- The finite-prime test and the uniform prime-square bound force zero exceptional density. -/
theorem bad_density_zero : Tendsto (fun x : ℕ ↦ average x bad) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr ↦ Eventually.of_forall (fun x ↦ hr.trans_le (average_bad_nonneg x)), ?_⟩
  intro ε hε
  obtain ⟨P,hP,hMlarge⟩ := exists_large_mean (1 + (8+4*squareBound)/ε)
  have hB := squareBound_nonneg
  have hM1 : 1 ≤ mean P := by
    have h : 0 ≤ (8+4*squareBound)/ε := by positivity
    linarith
  have hM : 0 < mean P := by linarith
  have hV := variance_limit P hP
  have hLim : (∑ p ∈ P, (reciprocal p - reciprocal p^2)) ≤ mean P := by
    exact Finset.sum_le_sum (fun p _ ↦ sub_le_self _ (sq_nonneg (reciprocal p)))
  have hLt : ∀ᶠ x : ℕ in atTop, variance P x < mean P+1 :=
    hV.eventually_lt_const (by linarith)
  filter_upwards [hLt] with x hxl
  have h2M : variance P x ≤ 2*mean P := by linarith
  have hVar : (4/(mean P)^2)*variance P x ≤ 8/(mean P) := by
    calc
      _ ≤ (4/(mean P)^2)*(2*mean P) :=
        mul_le_mul_of_nonneg_left h2M (by positivity)
      _ = 8/(mean P) := by field_simp [hM.ne']; ring
  calc
    average x bad ≤ (4/(mean P)^2)*variance P x + (4/(mean P))*squareBound :=
      average_bad_le hP hM x
    _ ≤ 8/(mean P)+(4/(mean P))*squareBound := add_le_add hVar le_rfl
    _ = (8+4*squareBound)/(mean P) := by ring
    _ < ε := (div_lt_iff₀ hM).mpr (by
      have h : (8+4*squareBound)/ε < mean P := by linarith
      have h' := (div_lt_iff₀ hε).mp h
      simpa only [mul_comm (mean P) ε] using h')

end PowerfulDensity

open Filter PowerfulDensity in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  have h := bad_density_zero.const_sub (1 : ℝ)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [average_bad x (by omega), sub_sub_cancel]
