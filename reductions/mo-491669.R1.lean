import OMAStatements.S_mo_491669
import Mathlib

/-!
# Necessary conditions for the Carmichael divisor-sum problem

The original MathOverflow question derives the residue restrictions modulo four
and a bound of more than five prime factors. Max Alekseyev reports testing
Carmichael numbers below 10^22. We exclude all multiples of three, prove
that any surviving example has at least 847 distinct prime factors, and show
that it exceeds 10^3087. The remaining infinite case is H2.

Source: https://mathoverflow.net/questions/491669
-/

/- The squarefreeness and Korselt arguments below adapt the Formal Conjectures
Authors' AgohGiuga.lean, distributed under the Apache License, Version 2.0.
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/AgohGiuga.lean -/
namespace CarmichaelBounds

theorem from_statement {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hF : ∀ a : ℕ, Nat.Coprime a n → a ^ (n-1) ≡ 1 [MOD n]) :
    Squarefree n ∧ ∀ p, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  let Carm (n : ℕ) : Prop := ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

  let Composite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

  have squarefree_of_Carm {a : ℕ} (ha₁ : Composite a) (ha₂ : Carm a) :
      Squarefree a := by
    have ha₂_forall := ha₂
    simp_all [Carm, Composite, a.squarefree_iff_prime_squarefree, Nat.FermatPsp, Nat.ProbablePrime]
    rintro p hp ⟨N, rfl⟩
    apply absurd (ha₂_forall (p * N + 1) ((1).le_add_left _))
    have : Fact p.Prime := ⟨hp⟩
    rw [mul_assoc] at ha₁
    rw [mul_assoc, ← geom_sum_mul_of_one_le ((1).le_add_left (p * N)), p.coprime_mul_iff_left]
    simpa using (mul_dvd_mul_iff_right fun _ ↦ by simp_all only [mul_zero, not_lt_zero]).not.mpr
      ((ZMod.natCast_eq_zero_iff _ _).not.mp (by simp [le_of_lt ha₁.1]))

  have korselt {a : ℕ} (ha₁ : Composite a) (h : Carm a)
      (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) : p - 1 ∣ a - 1 := by
    have h_forall := h
    have : Fact p.Prime := ⟨hp⟩
    let ⟨g, h⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨k, rfl⟩ := hpa
    have hk : k.Coprime p := by
      by_contra hk
      obtain ⟨_, rfl⟩ := not_not.1 <| hp.coprime_iff_not_dvd.not.1 <| mt Nat.Coprime.symm hk
      absurd (squarefree_of_Carm ha₁ h)
      simp [← mul_assoc, mul_comm, Nat.squarefree_mul_iff, ← sq, Nat.squarefree_pow_iff hp.ne_one]
    simp_all [Carm, Nat.FermatPsp, Nat.ProbablePrime, Composite]
    let e : ZMod (p * k) ≃+* ZMod p × ZMod k := ZMod.chineseRemainder hk.symm
    let s : ZMod (p * k) := e.symm (g, 1)
    have : NeZero k := ⟨fun _ => by simp_all⟩
    have : p * k ∣ (e.symm (g, 1)).val ^ (p * k - 1) - 1 := h_forall _ (ZMod.val_pos.2 (by aesop))
      ((ZMod.isUnit_iff_coprime _ _).1 (by simp [Prod.isUnit_iff])).symm
    simp_all [p.totient_prime, sub_eq_zero, ZMod.val_pos, ← ZMod.natCast_eq_zero_iff,
      ← map_pow, ← Units.val_pow_eq_pow_val, ← orderOf_dvd_iff_pow_eq_one,
      orderOf_eq_card_of_forall_mem_zpowers]
  have H : Carm n := by
    intro b hb hbn
    exact ⟨(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hb)).mp (hF b hbn.symm).symm, hc, hn⟩
  exact ⟨squarefree_of_Carm ⟨hn,hc⟩ H, korselt ⟨hn,hc⟩ H⟩

theorem sigma_factor {n : ℕ} (hf : Squarefree n) :
    ArithmeticFunction.sigma 1 n = ∏ p ∈ n.primeFactors, (p+1) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hf.ne_zero]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_eq_one_of_squarefree hf (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp [Finset.sum_range_succ, Nat.add_comm]

theorem twice_le_sigma {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hd : n+1 ∣ ArithmeticFunction.sigma 1 n) : 2*(n+1) ≤ ArithmeticFunction.sigma 1 n := by
  have hmem := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  have hpos : 1 ≤ ∑ x ∈ n.properDivisors, x := Finset.single_le_sum (fun i _ => Nat.zero_le i) hmem
  have hne := mt Nat.sum_properDivisors_eq_one_iff_prime.mp hc
  have hsig : n+1 < ArithmeticFunction.sigma 1 n := by
    simp only [ArithmeticFunction.sigma_apply, pow_one, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  obtain ⟨k,hk⟩ := hd
  have h2 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all
  rw [hk, mul_comm]
  exact Nat.mul_le_mul_left _ h2

private theorem two_primes {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hf : Squarefree n) :
    1 < n.primeFactors.card := by
  have hp := Nat.prod_primeFactors_of_squarefree hf
  by_contra! h
  rcases Nat.eq_zero_or_pos n.primeFactors.card with h0|h0
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hp
    omega
  · obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hmem : p ∈ n.primeFactors := by simp [hp']
    have hprime := Nat.prime_of_mem_primeFactors hmem
    rw [hp', Finset.prod_singleton] at hp
    exact hc (hp ▸ hprime)

private theorem odd_factors {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hf : Squarefree n)
    (hk : ∀ p, p.Prime → p ∣ n → p-1 ∣ n-1) :
    n%2 = 1 ∧ ∀ p ∈ n.primeFactors, p%2=1 := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (two_primes hn hc hf)
  have hodd : n%2 = 1 := by
    by_contra h
    have each (p) (hp : p ∈ n.primeFactors) : p = 2 := by
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h2|ho
      · exact h2
      have hd : 2 ∣ p-1 := by omega
      have hdiv := hd.trans (hk p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      omega
    exact hab ((each a ha).trans (each b hb).symm)
  refine ⟨hodd, fun p hp => ?_⟩
  rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with rfl|ho
  · have hd := Nat.dvd_of_mem_primeFactors hp
    omega
  · omega

private theorem half_product {S : Finset ℕ} (hcard : 1 < S.card)
    (hsmall : ∀ p ∈ S, 3 ≤ p) :
    2*(∏ p ∈ S, ((p+1)/2)) < ∏ p ∈ S, p := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  let R := (S.erase a).erase b
  have rsub : ∀ p ∈ R, p ∈ S := fun p hp => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
  have rpos : 0 < ∏ p ∈ R, p := Finset.prod_pos fun p hp => by have := hsmall _ (rsub _ hp); omega
  have rle : (∏ p ∈ R, ((p+1)/2)) ≤ ∏ p ∈ R, p := by
    exact Finset.prod_le_prod' (fun p hp => by have := hsmall _ (rsub _ hp); omega)
  have ha3 := hsmall a ha
  have hb3 := hsmall b hb
  have ha2 : 2*((a+1)/2) ≤ a+1 := by omega
  have hb2 : 2*((b+1)/2) ≤ b+1 := by omega
  have pair : 2*((a+1)/2)*((b+1)/2) < a*b := by
    nlinarith [Nat.mul_le_mul ha2 hb2, Nat.mul_le_mul (show 1 ≤ a from by omega) (show 3 ≤ b from hb3),
      Nat.mul_le_mul (show 3 ≤ a from ha3) (show 1 ≤ b from by omega),
      Nat.mul_le_mul_left a hb3, Nat.mul_le_mul_left b ha3, Nat.mul_comm b a]
  rw [← Finset.prod_erase_mul _ _ ha, ← Finset.prod_erase_mul _ _ ha,
      ← Finset.prod_erase_mul _ _ hb', ← Finset.prod_erase_mul _ _ hb']
  change 2*((∏ p ∈ R, ((p+1)/2))*((b+1)/2)*((a+1)/2)) < (∏ p ∈ R,p)*b*a
  calc
    _ = (∏ p ∈ R, ((p+1)/2))*(2*((a+1)/2)*((b+1)/2)) := by ring
    _ ≤ (∏ p ∈ R,p)*(2*((a+1)/2)*((b+1)/2)) := Nat.mul_le_mul_right _ rle
    _ < (∏ p ∈ R,p)*(a*b) := Nat.mul_lt_mul_of_pos_left pair rpos
    _ = _ := by ring

theorem residue {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hf : Squarefree n)
    (hk : ∀ p, p.Prime → p ∣ n → p-1 ∣ n-1)
    (hd : n+1 ∣ ArithmeticFunction.sigma 1 n) :
    n%4=3 ∧ ∀ p ∈ n.primeFactors, p%4=3 := by
  obtain ⟨ho,hp⟩ := odd_factors hn hc hf hk
  have hmod : n%4=3 := by
    by_contra h
    have hohalf : Odd ((n+1)/2) := ⟨n/4,by omega⟩
    have hh : (n+1)/2 ∣ ArithmeticFunction.sigma 1 n := dvd_trans (by exact ⟨2,by omega⟩) hd
    rw [sigma_factor hf] at hh
    have hsplit : (∏ p ∈ n.primeFactors, (p+1)) =
        2^n.primeFactors.card * ∏ p ∈ n.primeFactors, ((p+1)/2) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p hpm => by have := hp p hpm; omega)
    rw [hsplit] at hh
    have hquot := (hohalf.coprime_two_right.pow_right _).dvd_of_dvd_mul_left hh
    have hlarge (p) (hm : p ∈ n.primeFactors) : 3 ≤ p := by
      have := (Nat.prime_of_mem_primeFactors hm).two_le
      have := hp p hm
      omega
    have hbound := half_product (two_primes hn hc hf) hlarge
    rw [Nat.prod_primeFactors_of_squarefree hf] at hbound
    have hpos : 0 < ∏ p ∈ n.primeFactors, ((p+1)/2) :=
      Finset.prod_pos fun p hm => by have := hlarge p hm; omega
    have hle := Nat.le_of_dvd hpos hquot
    omega
  refine ⟨hmod, fun p hm => ?_⟩
  have ho' := hp p hm
  by_contra h
  have h4 : 4 ∣ p-1 := by omega
  have hd := h4.trans (hk p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm))
  omega

theorem initial_le (P S : Finset ℕ) (T : ℕ) (hT : 1 ≤ T) (nP : P.card ≤ S.card)
    (small : ∀ p ∈ P, p ≤ T) (large : ∀ p ∈ S, p ∉ P → T ≤ p) :
    (∏ p ∈ P,p) ≤ ∏ p ∈ S,p := by
  have hc : (P \ S).card ≤ (S \ P).card := by
    have a := Finset.card_sdiff_add_card_inter P S
    have b := Finset.card_sdiff_add_card_inter S P
    rw [Finset.inter_comm S P] at b
    omega
  have a : (∏ p ∈ P \ S,p) ≤ T^(P \ S).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => small _ (Finset.mem_sdiff.mp hp).1)
  have b : T^(S \ P).card ≤ ∏ p ∈ S \ P,p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => large _ (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
  rw [← Finset.prod_inter_mul_prod_sdiff P S, ← Finset.prod_inter_mul_prod_sdiff S P,
      Finset.inter_comm S P]
  exact Nat.mul_le_mul_left _ (a.trans ((Nat.pow_le_pow_right hT hc).trans b))



/-- Removing every available factor 3 from the divisor sum rules out every
Carmichael multiple of 3, with no bound on its size. -/
theorem no_three {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hf : Squarefree n)
    (hk : ∀ p, p.Prime → p ∣ n → p-1 ∣ n-1)
    (hd : n+1 ∣ ∏ p ∈ n.primeFactors, (p+1)) : ¬ 3 ∣ n := by
  intro h3
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,by omega⟩
  let S := n.primeFactors.erase 3
  have hp (p) (hm : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm)
  have h2 (p) (hm : p ∈ S) : 2 ≤ p := (hp p hm).two_le
  have hp3 (p) (hm : p ∈ S) : p%3 = 2 := by
    have hne := (Finset.mem_erase.mp hm).1
    have hnot : ¬3 ∣ p := by
      intro hdiv
      rcases (hp p hm).eq_one_or_self_of_dvd 3 hdiv with h|h <;> omega
    have hmod : p%3 ≠ 1 := by
      intro hh
      have hpred : 3 ∣ p-1 := by omega
      have := hpred.trans (hk p (hp p hm) (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hm)))
      omega
    omega
  have hnprod : n = (∏ p ∈ S, p)*3 := by
    rw [← Nat.prod_primeFactors_of_squarefree hf]
    exact (Finset.prod_erase_mul n.primeFactors id h3m).symm
  have hSne : S.Nonempty := by
    by_contra! he
    have heq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by simpa using he)
    rw [heq] at hnprod
    simp only [Finset.prod_empty, one_mul] at hnprod
    exact hc (hnprod ▸ (by decide : Nat.Prime 3))
  obtain ⟨a,ha⟩ := hSne
  have hsprod : (∏ p ∈ S, (p+1)) = 3^S.card * ∏ p ∈ S, ((p+1)/3) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hm => by have := hp3 _ hm; omega)
  have hd' : n+1 ∣ 3^S.card * ((∏ p ∈ S, ((p+1)/3))*4) := by
    rw [← Finset.prod_erase_mul _ _ h3m] at hd
    change n+1 ∣ (∏ p ∈ S, (p+1))*4 at hd
    rwa [hsprod, mul_assoc] at hd
  have hcop : (n+1).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hstripped := (hcop.pow_right _).dvd_of_dvd_mul_left hd'
  let R := S.erase a
  have hsmall : (∏ p ∈ R, ((p+1)/3)) ≤ ∏ p ∈ R, p :=
    Finset.prod_le_prod' (fun p hm => by have := h2 _ (Finset.mem_of_mem_erase hm); omega)
  have ha2 := h2 _ ha
  have hbound : 2*(∏ p ∈ S, ((p+1)/3)) ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_erase_mul _ _ ha, ← Finset.prod_erase_mul _ _ ha]
    change 2*((∏ p ∈ R,((p+1)/3))*((a+1)/3)) ≤ (∏ p ∈ R,p)*a
    rw [mul_left_comm]
    exact Nat.mul_le_mul hsmall (by omega)
  have hpos : 0 < (∏ p ∈ S, ((p+1)/3))*4 := by
    apply Nat.mul_pos _ (by decide)
    exact Finset.prod_pos (fun p hm => by have := h2 _ hm; omega)
  have hle := Nat.le_of_dvd hpos hstripped
  omega

theorem odd_card {n : ℕ} (hf : Squarefree n) (hr : n%4=3)
    (hp : ∀ p ∈ n.primeFactors, p%4=3) : n.primeFactors.card%2=1 := by
  have prod : (∏ p ∈ n.primeFactors, p) ≡ ∏ _ ∈ n.primeFactors, 3 [MOD 4] :=
    Nat.ModEq.prod (fun p hm => (by exact hp p hm : p ≡ 3 [MOD 4]))
  rw [Nat.prod_primeFactors_of_squarefree hf, Finset.prod_const] at prod
  by_contra h
  have he : n.primeFactors.card = 2*(n.primeFactors.card/2) := by omega
  rw [he,pow_mul] at prod
  have hpow := (show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow (n.primeFactors.card/2)
  rw [one_pow] at hpow
  have hbad := prod.trans hpow
  change n%4=1 at hbad
  omega

theorem seven_quotient {n : ℕ} (hf : Squarefree n) (h7 : 7∣n)
    (hd : n+1 ∣ ArithmeticFunction.sigma 1 n)
    (hex : ∃ p ∈ n.primeFactors, p%7=6) : 7*n ≤ ∏ p ∈ n.primeFactors, (p+1) := by
  obtain ⟨p,hm,hp⟩ := hex
  have hdiv : 7∣p+1 := by omega
  have hs : 7 ∣ ArithmeticFunction.sigma 1 n := by
    rw [sigma_factor hf]
    exact hdiv.trans (Finset.dvd_prod_of_mem (fun p => p+1) hm)
  obtain ⟨k,hk⟩ := hd
  rw [hk] at hs
  have hcop : Nat.Coprime 7 (n+1) := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (by omega)
  have hdk := hcop.dvd_of_dvd_mul_left hs
  have hpos : 0 < k := by
    have hsig : 0 < ArithmeticFunction.sigma 1 n := by
      rw [sigma_factor hf]
      exact Finset.prod_pos (fun p _ => by omega)
    by_contra! h
    have : k=0 := by omega
    simp_all
  have hle := Nat.le_of_dvd hpos hdk
  rw [← sigma_factor hf,hk]
  nlinarith



set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem residual_bounds {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (hf : Squarefree n)
    (hk : ∀ p, p.Prime → p∣n → p-1∣n-1) (hd : n+1∣ArithmeticFunction.sigma 1 n)
    (h3 : ¬3∣n) : n%4=3 ∧ (∀ p ∈ n.primeFactors, p%4=3) ∧
    847 ≤ n.primeFactors.card ∧ 10^3087<n := by
  let permitted (b p : ℕ) : Bool :=
    if b == 0 then 7 ≤ p else if b == 1 then 7 ≤ p && p % 7 != 1
    else if b == 2 then 7 ≤ p && p % 7 != 1 && p % 7 != 6 else 11 ≤ p

  let trialDivisors : List ℕ :=
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
     103,107,109,113,127,131,137,139,149]

  let passes (p : ℕ) : Bool := trialDivisors.all (fun d => p == d || p % d != 0)

  have prime_passes {p : ℕ} (hp : p.Prime) : passes p = true := by
    simp only [passes, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    intro d hd
    by_cases hh : p%d=0
    · left
      have hD : ∀ e ∈ trialDivisors, 2 ≤ e := by decide
      exact ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hh)).resolve_left
        (by have := hD _ hd; omega)).symm
    · exact Or.inr hh

  let window (b : ℕ) (T : ℕ) : Finset ℕ :=
    let L := List.range' 3 (T/4+1) 4
    let R := L.filter (fun p => permitted b p && passes p)
    ⟨R, (List.nodup_range' 4 (by decide)).filter _⟩

  have mem_window (b : ℕ) (T p : ℕ) (hT : T%4=3) :
      p ∈ window b T ↔ p%4=3 ∧ p≤T ∧ permitted b p=true ∧ passes p=true := by
    change p ∈ ((List.range' 3 (T/4+1) 4).filter (fun q => permitted b q && passes q)) ↔ _
    rw [List.mem_filter, List.mem_range']
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨i,hi,hh⟩,ha,hp⟩
      exact ⟨by omega, by omega,ha,hp⟩
    · rintro ⟨hr,hp,ha,hs⟩
      exact ⟨⟨p/4, by omega, by omega⟩,ha,hs⟩

  let weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / p

  have weight_pos {p : ℕ} (hp : 0 < p) : 0 < weight p := by unfold weight; positivity

  have one_le_weight {p : ℕ} (hp : 0 < p) : 1 ≤ weight p := by
    dsimp only [weight]
    rw [le_div_iff₀ (by exact_mod_cast hp)]
    linarith

  have weight_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : weight q ≤ weight p := by
    have hq : 0 < q := by omega
    dsimp only [weight]
    rw [div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hp)]
    exact_mod_cast (show (q+1)*p ≤ (p+1)*q by nlinarith)

  /- A set of at most as many factors as the initial admissible primes has no
  larger abundancy product, since (p+1)/p decreases with p. -/
  have envelope (S P : Finset ℕ) (T : ℕ) (ht : 0 < T) (hcard : S.card ≤ P.card)
      (posS : ∀ p ∈ S, 0 < p) (posP : ∀ p ∈ P, 0 < p)
      (small : ∀ p ∈ P, p ≤ T) (large : ∀ p ∈ S, p ∉ P → T ≤ p) :
      ∏ p ∈ S, weight p ≤ ∏ p ∈ P, weight p := by
    classical
    have size : (S \ P).card ≤ (P \ S).card := by
      have h₁ := Finset.card_sdiff_add_card_inter S P
      have h₂ := Finset.card_sdiff_add_card_inter P S
      rw [Finset.inter_comm P S] at h₂
      omega
    have left : ∏ p ∈ S \ P, weight p ≤ weight T ^ (S \ P).card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp
        exact (weight_pos (posS p (Finset.mem_sdiff.mp hp).1)).le
      · intro p hp
        exact weight_anti ht (large p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
    have right : weight T ^ (P \ S).card ≤ ∏ p ∈ P \ S, weight p := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · exact fun _ _ => (weight_pos ht).le
      · intro p hp
        exact weight_anti (posP p (Finset.mem_sdiff.mp hp).1) (small p (Finset.mem_sdiff.mp hp).1)
    rw [← Finset.prod_inter_mul_prod_sdiff S P, ← Finset.prod_inter_mul_prod_sdiff P S,
        Finset.inter_comm P S]
    exact mul_le_mul_of_nonneg_left (left.trans ((pow_le_pow_right₀ (one_le_weight ht) size).trans right))
      (Finset.prod_nonneg fun p hp => (weight_pos (posS _ (Finset.mem_inter.mp hp).1)).le)

  have weight_prod (P : Finset ℕ) :
      (∏ q ∈ P, weight q) = (↑(∏ q ∈ P, (q+1)) : ℚ) / ↑(∏ q ∈ P, q) := by
    simp only [weight, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_add, Nat.cast_one]

  have bound_by_window (b : ℕ) (T : ℕ) (ht : 0<T) (hr : T%4=3)
      {n A : ℕ} (hn : 1<n) (hf : Squarefree n)
      (hres : ∀ p ∈ n.primeFactors, p%4=3)
      (hperm : ∀ p ∈ n.primeFactors, permitted b p=true)
      (hnum : (∏ p ∈ window b T,(p+1)) < A * ∏ p ∈ window b T,p)
      (hab : A*n ≤ ∏ p ∈ n.primeFactors,(p+1)) : (window b T).card < n.primeFactors.card := by
    by_contra! hc
    have hpos (p) (hm : p ∈ window b T) : 0<p := by
      have hh := ((mem_window _ _ _ hr).mp hm).1
      omega
    have hposS (p) (hm : p ∈ n.primeFactors) : 0<p := (Nat.prime_of_mem_primeFactors hm).pos
    have small (p) (hp : p ∈ window b T) := ((mem_window _ _ _ hr).mp hp).2.1
    have large (p) (hp : p ∈ n.primeFactors) (hh : p ∉ window b T) : T≤p := by
      by_contra! hl
      exact hh ((mem_window _ _ _ hr).mpr ⟨hres _ hp,hl.le,hperm _ hp,
        prime_passes (Nat.prime_of_mem_primeFactors hp)⟩)
    have h := envelope n.primeFactors (window b T) T ht hc hposS hpos small large
    rw [weight_prod,weight_prod, Nat.prod_primeFactors_of_squarefree hf] at h
    have hw : 0 < (↑(∏ p ∈ window b T,p) : ℚ) := by exact_mod_cast Finset.prod_pos hpos
    have hq : (↑(∏ p ∈ window b T,(p+1)) : ℚ) / ↑(∏ p ∈ window b T,p) < A :=
      (div_lt_iff₀ hw).mpr (by exact_mod_cast hnum)
    have hn' : 0<(n:ℚ) := by exact_mod_cast (show 0<n by omega)
    have ha : (A:ℚ) ≤ (↑(∏ p ∈ n.primeFactors,(p+1)) : ℚ)/n :=
      (le_div_iff₀ hn').mpr (by exact_mod_cast hab)
    exact (not_lt_of_ge ha) (h.trans_lt hq)

  have seven_possible : let P := window 1 17387
      P.card = 845 ∧ (∏ p ∈ P, (p+1)) < 7 * ∏ p ∈ P, p := by
    dsimp only [window,passes,trialDivisors,permitted]
    decide +kernel

  have seven_avoids : let P := window 2 22367
      P.card = 845 ∧ (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p := by
    dsimp only [window,passes,trialDivisors,permitted]
    decide +kernel

  have large_small : let P := window 3 14327
      P.card = 845 ∧ (∏ p ∈ P, (p+1)) < 2 * ∏ p ∈ P, p := by
    dsimp only [window,passes,trialDivisors,permitted]
    decide +kernel

  have min_value : let P := window 0 14323
      P.card = 845 ∧ 10^3087 < ∏ p ∈ P, p := by
    dsimp only [window,passes,trialDivisors,permitted]
    decide +kernel
  obtain ⟨hr,hres⟩ := residue hn hc hf hk hd
  have hsmall (p) (hm : p∈n.primeFactors) : 7≤p := by
    have hpr := (Nat.prime_of_mem_primeFactors hm).two_le
    have hmod := hres _ hm
    have hne : p≠3 := fun he => h3 (he ▸ Nat.dvd_of_mem_primeFactors hm)
    omega
  have h2 : 2*n ≤ ∏ p∈n.primeFactors, (p+1) := by
    have t := twice_le_sigma hn hc hd
    rw [sigma_factor hf] at t
    omega
  have hsize : 845 < n.primeFactors.card := by
    by_cases h7 : 7∣n
    · have hnot (p) (hm : p∈n.primeFactors) : p%7≠1 := by
        intro hh
        have hs : 7∣p-1 := by omega
        have := hs.trans (hk p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm))
        omega
      by_cases hh : ∃ p ∈ n.primeFactors, p%7=6
      · have hw := bound_by_window 1 17387 (by decide) (by decide) hn hf hres
            (by intro p hm; simp [permitted,hsmall p hm,hnot p hm]) seven_possible.2
            (seven_quotient hf h7 hd hh)
        rwa [seven_possible.1] at hw
      · have hno (p) (hm : p∈n.primeFactors) : p%7≠6 := fun hp => hh ⟨p,hm,hp⟩
        have hw := bound_by_window 2 22367 (by decide) (by decide) hn hf hres
            (by intro p hm; simp [permitted,hsmall p hm,hnot p hm,hno p hm]) seven_avoids.2 h2
        rwa [seven_avoids.1] at hw
    · have hlarge (p) (hm : p∈n.primeFactors) : 11≤p := by
        have hh := hsmall p hm
        have hr := hres p hm
        have hne : p≠7 := fun he => h7 (he ▸ Nat.dvd_of_mem_primeFactors hm)
        omega
      have hw := bound_by_window 3 14327 (by decide) (by decide) hn hf hres
          (by intro p hm; simp [permitted,hlarge p hm]) large_small.2 h2
      rwa [large_small.1] at hw
  have ho := odd_card hf hr hres
  have hstrong : 847≤n.primeFactors.card := by omega
  refine ⟨hr,hres,hstrong,?_⟩
  have hpro := initial_le (window 0 14323) n.primeFactors 14323 (by decide)
      (by rw [min_value.1];omega)
      (fun p hm => ((mem_window _ _ _ (by decide)).mp hm).2.1)
      (fun p hm hh => by
        by_contra! hl
        exact hh ((mem_window _ _ _ (by decide)).mpr ⟨hres p hm,hl.le,
          by simp [permitted,hsmall p hm],prime_passes (Nat.prime_of_mem_primeFactors hm)⟩))
  rw [Nat.prod_primeFactors_of_squarefree hf] at hpro
  exact min_value.2.trans_le hpro

end CarmichaelBounds

namespace OMA.R_mo_491669_R1

open CarmichaelBounds

/-- Exclude the entire class divisible by three, using Korselt's criterion
and the squarefree divisor sum. -/
def H1 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n →
    (∀ p, p.Prime → p∣n → p-1∣n-1) → 3∣n →
    ¬ n+1∣∏ p ∈ n.primeFactors, (p+1)

/-- The remaining case has at least 847 different prime factors, lies
above 10^3087, and has all prime factors congruent to three modulo four. -/
def H2 : Prop := ∀ n : ℕ, 10^3087<n → 847≤n.primeFactors.card →
    Squarefree n → ¬3∣n → n%4=3 → (∀ p ∈ n.primeFactors, p%4=3) →
    (∀ p, p.Prime → p∣n → p-1∣n-1) →
    ¬ n+1∣∏ p ∈ n.primeFactors, (p+1)

theorem multiples_of_three : H1 := by
  intro n hn hc hf hk h3 hd
  exact no_three hn hc hf hk hd h3

theorem main : H1 → H2 → type_of% @OMA.S_mo_491669.main := by
  rintro hthree hrest ⟨n,hn,hc,hF,hd⟩
  obtain ⟨hf,hk⟩ := from_statement hn hc hF
  have hp : n+1∣∏ p ∈ n.primeFactors, (p+1) := sigma_factor hf ▸ hd
  by_cases h3 : 3∣n
  · exact hthree n hn hc hf hk h3 hp
  · obtain ⟨hr,hres,hsize,hl⟩ := residual_bounds hn hc hf hk hd h3
    exact hrest n hl hsize hf h3 hr hres hk hp

end OMA.R_mo_491669_R1
