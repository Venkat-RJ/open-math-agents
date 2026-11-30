import Valuations
namespace RamsdenSieve

theorem absolute_class (t : ℚ) (ht : t≠0) :
    ∃ d : ℕ, Squarefree d ∧ ∃ u : ℚ, u≠0 ∧ |t|=d*u^2 := by
  have hp : 0 < t.num.natAbs * t.den := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht)) t.den_pos
  obtain ⟨d,a,_,ha,h,sf⟩ := Nat.sq_mul_squarefree_of_pos hp
  have hnum : (t.num.natAbs:ℚ)=|(t.num:ℚ)|  := by
    calc
      _ = ((t.num.natAbs:ℤ):ℚ) := (Int.cast_natCast t.num.natAbs).symm
      _ = ((|t.num|:ℤ):ℚ) := congrArg (fun a : ℤ => (a:ℚ)) (Int.natCast_natAbs t.num)
      _ = _ := by simp
  have hden : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  have hv : |t|= (t.num.natAbs:ℚ)/t.den := by
    conv_lhs => rw [←t.num_div_den,abs_div]; simp only [abs_of_nonneg (show (0:ℚ)≤t.den by positivity)]
    rw [hnum]
  refine ⟨d,sf,(a:ℚ)/t.den,div_ne_zero (by exact_mod_cast ha.ne') hden,?_⟩
  rw [hv]
  have hh : (a:ℚ)^2*d=t.num.natAbs*t.den := by exact_mod_cast h
  field_simp; linarith only [hh]

theorem finite_classes {t : ℚ} {N : ℤ} (ht : t≠0) (hn : N≠0)
    (evenAway : ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣N → Even (padicValRat p t)) :
    ∃ d : ℕ, Squarefree d ∧ d∣N.natAbs ∧ ∃ u : ℚ, u≠0 ∧ (t=d*u^2 ∨ t= -(d*u^2)) := by
  obtain ⟨d,sf,u,hu,eq⟩ := absolute_class t ht
  have hd := sf.ne_zero
  refine ⟨d,sf,?_,u,hu,?_⟩
  · apply (Nat.factorization_prime_le_iff_dvd hd (Int.natAbs_ne_zero.mpr hn)).mp
    intro p hprime
    by_cases hdiv : p∣d
    · have ed := Nat.factorization_eq_one_of_squarefree sf hprime hdiv
      rw [ed,←hprime.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hn)]
      by_contra hbad
      have hN : ¬(p:ℤ)∣N := by
        intro w; exact hbad (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr w))
      letI : Fact p.Prime := ⟨hprime⟩
      have vd : padicValRat p (d:ℚ)=1 := by
        rw [padicValRat.of_nat,←Nat.factorization_def d hprime,ed]; norm_num
      have va : padicValRat p |t|=padicValRat p t := by
        rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
      have val := congrArg (padicValRat p) eq
      rw [va,padicValRat.mul (by exact_mod_cast hd) (pow_ne_zero _ hu),vd,padicValRat.pow] at val
      obtain ⟨z,hz⟩ := evenAway p hprime hN
      norm_num at val; omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]
  · rcases le_total 0 t with h|h
    · exact Or.inl (by simpa [abs_of_nonneg h] using eq)
    · exact Or.inr (by rw [abs_of_nonpos h] at eq; linarith)

theorem descent (m n : ℤ) {x y : ℚ} (hn : n≠0) (hN : m^4-n^4≠0)
    (h : x^2*y^2+1=(x^2+y^2)*((m:ℚ)/n)^2) :
    ∃ d : ℕ, Squarefree d ∧ d∣(m^4-n^4).natAbs ∧ ∃ u : ℚ, u≠0 ∧
      ((n*x)^2-m^2=d*u^2 ∨ (n*x)^2-m^2= -(d*u^2)) := by
  let t := (n*x)^2-(m:ℚ)^2
  have hn' : (m:ℚ)^4-(n:ℚ)^4≠0 := by exact_mod_cast hN
  have prod := from_surface m n hn x y h
  change t*((n*y)^2-(m:ℚ)^2)=(m:ℚ)^4-(n:ℚ)^4 at prod
  have ht : t≠0 := by intro z; rw [z,zero_mul] at prod; exact hn' prod.symm
  apply finite_classes ht hN
  intro p hp hnP
  letI : Fact p.Prime := ⟨hp⟩
  apply supported p (m^2) (m^4-n^4) (n*x) (n*y) t hN ht hnP
  · dsimp [t]; push_cast; ring
  · push_cast
    have hdiv : (n*y)^2-(m:ℚ)^2=((m:ℚ)^4-n^4)/t := by rw [eq_div_iff ht]; linarith only [prod]
    linarith only [hdiv]

#print axioms finite_classes
#print axioms descent
end RamsdenSieve
