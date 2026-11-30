import OMAStatements.S_oeis_a361469

/-! Antti Karttunen observed that his conjecture for A361469 would exclude
odd members of A065997. We prove the converse and restrict the odd-prime
multiplier case to squares. Source: https://oeis.org/A361469 .
Formalization: @Venkat-RJ. -/
namespace OMA.R_oeis_a361469_R1
open OMA.S_oeis_a361469

private theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    shift (a*b) = shift a * shift b := by
  simp only [shift, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)

private theorem shift_prime {p : ℕ} (hp : p.Prime) : shift p = nextPrime p := by
  simp [shift, hp.factorization]

private theorem shift_odd (n : ℕ) (hn : n ≠ 0) : Odd (shift n) := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp [shift]
  | prime p hp =>
    rw [shift_prime hp]
    obtain ⟨hle, hp'⟩ := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
    apply hp'.odd_of_ne_two
    have := hp.two_le
    omega
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    rw [shift_mul ha hb]
    exact (ia ha).mul (ib hb)

private theorem predecessor {p : ℕ} (hp : p.Prime) (hlarge : 2 < p) :
    ∃ q : ℕ, q.Prime ∧ nextPrime q = p := by
  let s := (Finset.range p).filter Nat.Prime
  have htwo : 2 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlarge, Nat.prime_two⟩
  let q := s.max' ⟨2,htwo⟩
  have hq : q ∈ s := Finset.max'_mem _ _
  obtain ⟨hq_lt,hqp⟩ := Finset.mem_filter.mp hq
  have hqp_lt := Finset.mem_range.mp hq_lt
  have hn := Nat.find_spec (Nat.exists_infinite_primes (q+1))
  have hle : nextPrime q ≤ p := Nat.find_min' _ ⟨by omega,hp⟩
  refine ⟨q,hqp,hle.antisymm ?_⟩
  by_contra! hlt
  have hmem : nextPrime q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hn.2⟩
  have hhi : nextPrime q ≤ q := Finset.le_max' _ _ hmem
  have hlo : q + 1 ≤ nextPrime q := hn.1
  omega

private theorem shift_surj (m : ℕ) (ho : Odd m) : ∃ n : ℕ, 0 < n ∧ shift n = m := by
  induction m using Nat.recOnMul with
  | zero => simp at ho
  | one => exact ⟨1,by decide,by simp [shift]⟩
  | prime p hp =>
    have hlarge : 2 < p := by
      have := hp.two_le
      have := Nat.odd_iff.mp ho
      omega
    obtain ⟨q,hq,h⟩ := predecessor hp hlarge
    exact ⟨q,hq.pos,(shift_prime hq).trans h⟩
  | mul a b ia ib =>
    obtain ⟨hao,hbo⟩ := Nat.odd_mul.mp ho
    obtain ⟨x,hx,ex⟩ := ia hao
    obtain ⟨y,hy,ey⟩ := ib hbo
    exact ⟨x*y,Nat.mul_pos hx hy,by rw [shift_mul hx.ne' hy.ne',ex,ey]⟩

private def sigma (m : ℕ) := ∑ d ∈ m.divisors, d

private theorem sigma_gt {n : ℕ} (hn : 1 < n) : n < sigma n := by
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hsub (by intros; omega)
  rw [Finset.sum_pair (by omega : 1 ≠ n)] at hle
  unfold sigma
  omega

private theorem reduced_prime {m : ℕ} (hm : 1 < m) :
    (A249670 m).Prime ↔ ∃ p : ℕ, p.Prime ∧ sigma m = p*m := by
  let s := sigma m
  let g := Nat.gcd s m
  have hn : 0 < m := by omega
  have hgm : g ∣ m := Nat.gcd_dvd_right _ _
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hs : m < s := sigma_gt hm
  have eg : m/g*g = m := Nat.div_mul_cancel hgm
  have es : s/g*g = s := Nat.div_mul_cancel hgs
  have hpos : 0 < m/g := Nat.div_pos (Nat.le_of_dvd hn hgm) (Nat.gcd_pos_of_pos_right _ hn)
  have hlt : m/g < s/g := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    omega
  change ((s/g)*(m/g)).Prime ↔ _
  constructor
  · intro h
    rcases Nat.prime_mul_iff.mp h with ⟨hp, h1⟩ | ⟨_, h1⟩
    · have heq : g = m := by simpa [h1] using eg
      exact ⟨s/g,hp,by change s = (s/g)*m; rw [← heq]; exact es.symm⟩
    · omega
  · rintro ⟨p,hp,hp'⟩
    have hs' : s = p*m := hp'
    have hg : g = m := Nat.gcd_eq_right (hs' ▸ dvd_mul_left m p)
    simpa [hg,hs',Nat.div_self hn,Nat.mul_div_cancel _ hn] using hp

private theorem a_one_iff (n : ℕ) : a n = 1 ↔ (A249670 (shift n)).Prime := by
  rw [a, ← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_eq_one_iff_prime]

private theorem odd_divisor {d n : ℕ} (ho : Odd n) (hd : d ∣ n) : Odd d := by
  obtain ⟨k,rfl⟩ := hd
  exact (Nat.odd_mul.mp ho).1

private theorem square_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (sigma m)) :
    IsSquare m := by
  have hn : m ≠ 0 := by rintro rfl; simp at hm
  have he : (∑ d ∈ m.divisors, d) ≡ ∑ _d ∈ m.divisors, 1 [MOD 2] := by
    apply Nat.ModEq.sum
    intro d hd
    exact Nat.odd_iff.mp (odd_divisor hm (Nat.dvd_of_mem_divisors hd))
  have hcard : Odd m.divisors.card := by
    have hc : sigma m ≡ m.divisors.card [MOD 2] := by simpa [sigma] using he
    change sigma m % 2 = m.divisors.card % 2 at hc
    exact Nat.odd_iff.mpr (hc.symm.trans (Nat.odd_iff.mp hs))
  rw [Nat.card_divisors hn] at hcard
  have hexp (p : ℕ) (hp : p ∈ m.primeFactors) : m.factorization p % 2 = 0 := by
    have h := Nat.odd_iff.mp (odd_divisor hcard (Finset.dvd_prod_of_mem _ hp))
    omega
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_add]
      congr 1
      have := hexp p hp
      omega

/-- The even prime multiplier asks for the nonexistence of odd perfect numbers. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → Odd m → (∑ d ∈ m.divisors, d) ≠ 2*m

/-- For each odd prime multiplier it suffices to consider odd squares. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → IsSquare m →
  ∀ p : ℕ, p.Prime → 3 ≤ p → (∑ d ∈ m.divisors, d) ≠ p*m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361469.main := by
  intro h1 h2 n hn h
  let m := shift n
  have hm : Odd m := shift_odd n (by omega)
  have hp : (A249670 m).Prime := (a_one_iff n).mp h
  have hm1 : 1 < m := by
    by_contra! hle
    interval_cases m
    · exact (show ¬ Odd (0 : ℕ) by decide) hm
    · exact (show ¬ (A249670 1).Prime by decide +kernel) hp
  obtain ⟨p,hprime,he⟩ := (reduced_prime hm1).mp hp
  by_cases htwo : p = 2
  · exact h1 m hm1 hm (htwo ▸ he)
  · have hpodd := hprime.odd_of_ne_two htwo
    have hs : Odd (sigma m) := he ▸ hpodd.mul hm
    have := hprime.two_le
    exact h2 m hm1 hm (square_of_odd_sigma hm hs) p hprime (by omega) he

/-- The two remaining problems together are also necessary. -/
theorem converse (h : type_of% @OMA.S_oeis_a361469.main) : H1 ∧ H2 := by
  have aux (m : ℕ) (hm : 1 < m) (ho : Odd m) (p : ℕ) (hp : p.Prime) :
      sigma m ≠ p*m := by
    intro he
    obtain ⟨n,hn,en⟩ := shift_surj m ho
    apply h n hn
    apply (a_one_iff n).mpr
    rw [en]
    exact (reduced_prime hm).mpr ⟨p,hp,he⟩
  exact ⟨fun m hm ho => aux m hm ho 2 Nat.prime_two,
    fun m hm ho _ p hp _ => aux m hm ho p hp⟩

end OMA.R_oeis_a361469_R1
