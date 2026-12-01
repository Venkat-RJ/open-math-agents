import FormalConjectures.Wikipedia.Mersenne

/-! Compare prime multiplicities at the two exponents using Fermat's theorem and LTE. -/

theorem OMA.solution : type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro q p hq hp hdiv
  have hodd := (mersenne_odd.2 hq.ne_zero).of_dvd_nat hdiv
  unfold mersenne at *
  have hfermat := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hodd.coprime_two_left)
  have hgcd := Nat.dvd_gcd hdiv hfermat
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hgcd
  obtain ⟨m, hm⟩ : q ∣ p - 1 := hq.dvd_iff_not_coprime.mpr fun h =>
    hp.not_dvd_one (by simpa [h.gcd_eq_one] using hgcd)
  have hc : p.Coprime (p - 1) := (Nat.coprime_self_sub_right hp.pos).mpr (by simp)
  have hcofactor := hp.coprime_iff_not_dvd.mp (hc.of_dvd_right (hm ▸ dvd_mul_left m q))
  have lift := Nat.emultiplicity_pow_sub_pow hp hodd hdiv
    (hp.coprime_iff_not_dvd.mp (hodd.coprime_two_left.pow_left q).symm) m
  simp only [one_pow, ← pow_mul, ← hm, emultiplicity_eq_zero.mpr hcofactor, add_zero] at lift
  rw [IsWieferichPrime, isWieferichPrimeBase_iff]
  simp [hp, pow_dvd_iff_le_emultiplicity, lift]
