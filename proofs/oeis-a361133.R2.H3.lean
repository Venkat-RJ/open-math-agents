import OMAReductions.R_oeis_a361133_R2

open Filter

namespace GreedyPrimeDensity

/-- A fixed multiple of the prime count plus a fixed additive constant is eventually below n. -/
theorem eventually_affine_primeCounting_lt (A B : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * Nat.primeCounting n + B < n := by
  let K : ℝ := Real.log 4 + 1
  have hreal : ∀ᶠ x : ℝ in atTop, (A : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) + B < x := by
    have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one
    filter_upwards [hcheb, Real.tendsto_log_atTop.eventually_gt_atTop (2 * (A : ℝ) * K),
      eventually_gt_atTop ((2 : ℝ) * B), eventually_ge_atTop (2 : ℝ)] with x hx hlog hxB hx2
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hhalf : (A : ℝ) * K * x / Real.log x < x / 2 := by
      apply (div_lt_iff₀ hlogpos).mpr
      have hmul := mul_lt_mul_of_pos_right hlog hxpos
      nlinarith only [hmul]
    calc
      (A : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) + B
          ≤ (A : ℝ) * K * x / Real.log x + B := by
            rw [mul_assoc (A : ℝ) K x, mul_div_assoc]
            have h := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) A)
            linarith only [h]
      _ < x / 2 + B := by linarith only [hhalf]
      _ < x := by linarith
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal
  filter_upwards [hn] with n h
  simpa only [Function.comp_def, Nat.floor_natCast, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt] using h


end GreedyPrimeDensity

open OMA.S_oeis_a361133 OMA.R_oeis_a361133_R2

namespace A361133Analysis

def Step (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n + 3, a k ≠ v) ∧
    AllowedByDivisibility (a n) (a (n + 1)) (a (n + 2)) v} (a (n + 3))

theorem stepAt {a : ℕ → ℕ} (hs : Step a) (N : ℕ) (hN : 3 ≤ N) :
    IsLeast {v : ℕ | 0 < v ∧ (∀ k < N, a k ≠ v) ∧
      AllowedByDivisibility (a (N - 3)) (a (N - 2)) (a (N - 1)) v} (a N) := by
  have e0 : N - 3 + 3 = N := by omega
  have e1 : N - 3 + 1 = N - 2 := by omega
  have e2 : N - 3 + 2 = N - 1 := by omega
  simpa only [e0, e1, e2] using hs (N - 3)

theorem recent {a : ℕ → ℕ} (hs : Step a) (q : ℕ) (hq : q.Prime) (n : ℕ)
    (hseen : ∃ t ≤ n, q ∣ a t)
    (hmax : ∀ r t : ℕ, r.Prime → t ≤ n → r ∣ a t → r ≤ q) :
    ∃ t ≤ n, n - 2 ≤ t ∧ q ∣ a t := by
  induction n with
  | zero =>
    obtain ⟨t, ht, hd⟩ := hseen
    exact ⟨t, ht, Nat.zero_le _, hd⟩
  | succ n ih =>
    by_cases hcurrent : q ∣ a (n + 1)
    · exact ⟨n + 1, le_rfl, Nat.sub_le _ _, hcurrent⟩
    by_cases hprev : q ∣ a n
    · exact ⟨n, by omega, by omega, hprev⟩
    have hseenPrev : ∃ t ≤ n, q ∣ a t := by
      obtain ⟨t, ht, hd⟩ := hseen
      refine ⟨t, ?_, hd⟩
      by_contra! hh
      have he : t = n + 1 := by omega
      exact hcurrent (he ▸ hd)
    obtain ⟨t, ht, hlow, hd⟩ := ih hseenPrev
      (fun r j hr hj hdiv => hmax r j hr (by omega) hdiv)
    by_cases hnear : n + 1 - 2 ≤ t
    · exact ⟨t, by omega, hnear, hd⟩
    have hN : 3 ≤ n + 1 := by omega
    have ht0 : n + 1 - 3 = t := by omega
    have ht1 : n + 1 - 1 = n := by omega
    have hg : IsGreatest {r : ℕ | InPrimeDifference (a t) (a n) r} q := by
      refine ⟨⟨hq, Or.inl ⟨hd, hprev⟩⟩, ?_⟩
      intro r hr
      rcases hr.2 with h | h
      · exact hmax r t hr.1 (by omega) h.1
      · exact hmax r n hr.1 (by omega) h.1
    have hallowed := (stepAt hs (n + 1) hN).1.2.2
    rw [ht0, ht1] at hallowed
    rcases hallowed with ⟨r, hr, hrd⟩ | ⟨hno, _⟩
    · exact False.elim (hcurrent ((hr.unique hg) ▸ hrd))
    · exact False.elim (hno q hg.1)

theorem coefficientBound {a : ℕ → ℕ} (hs : Step a) (ha : ∀ n, 0 < a n)
    {p T q n : ℕ} (hp : 0 < p) (hq : q.Prime) (hT : ∀ i, p ∣ a i → a i ≤ T)
    (hTp : p ≤ T) (hqT : T < q) (hn : 3 ≤ n) (hqn : q ∣ a n)
    (hmax : ∀ r i : ℕ, r.Prime → i ≤ n → r ∣ a i → r ≤ q) :
    ∃ e : ℕ, a n = q * e ∧ e ≤ 2 * T := by
  obtain ⟨e, he⟩ := hqn
  have hstep := stepAt hs n hn
  obtain ⟨r, hr, hold, hrd, hm⟩ := rulePrime (ha _) hstep.1.2.2
  have hrq : r ≤ q := by
    rcases hold with h | h | h
    · exact hmax r _ hr (Nat.sub_le _ _) h
    · exact hmax r _ hr (Nat.sub_le _ _) h
    · exact hmax r _ hr (Nat.sub_le _ _) h
  by_cases hreq : r = q
  · subst r
    have hunused : ∀ i < n, a i ≠ q * p := by
      intro i _ hi
      have hbd := hT i (hi.symm ▸ dvd_mul_left p q)
      rw [hi] at hbd
      have hle : q ≤ q * p := calc
        q = q * 1 := (mul_one q).symm
        _ ≤ q * p := Nat.mul_le_mul_left q hp
      omega
    have hbound := hstep.2 ⟨Nat.mul_pos hq.pos hp, hunused, hm _ (dvd_mul_right _ _)⟩
    have hcoef := Nat.le_of_mul_le_mul_left (he ▸ hbound) hq.pos
    exact ⟨e, he, by omega⟩
  have hrT : r ≤ T := by
    by_contra! hTr
    have hunused : ∀ i < n, a i ≠ r * p := by
      intro i _ hi
      have hbd := hT i (hi.symm ▸ dvd_mul_left p r)
      rw [hi] at hbd
      have hle : r ≤ r * p := calc
        r = r * 1 := (mul_one r).symm
        _ ≤ r * p := Nat.mul_le_mul_left r hp
      omega
    have hbound := hstep.2 ⟨Nat.mul_pos hr.pos hp, hunused, hm _ (dvd_mul_right _ _)⟩
    have hlarge := Nat.le_of_dvd (ha n)
      (Nat.Prime.dvd_mul_of_dvd_ne hreq hr hq hrd (show q ∣ a n from ⟨e, he⟩))
    exact (Nat.mul_lt_mul_of_pos_left (show p < q by omega) hr.pos).not_ge (hlarge.trans hbound)
  obtain ⟨Q, hQ, hqQ, hQb⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have hunused : ∀ i < n, a i ≠ r * Q := by
    intro i hi heq
    exact hqQ.not_ge (hmax Q i hQ (by omega) (heq.symm ▸ dvd_mul_left Q r))
  have hbound := hstep.2 ⟨Nat.mul_pos hr.pos hQ.pos, hunused, hm _ (dvd_mul_right _ _)⟩
  have hcap : a n ≤ q * (2 * T) := by
    calc
      a n ≤ r * Q := hbound
      _ ≤ r * (2 * q) := Nat.mul_le_mul_left r hQb
      _ ≤ T * (2 * q) := Nat.mul_le_mul_right _ hrT
      _ = q * (2 * T) := by ring
  exact ⟨e, he, Nat.le_of_mul_le_mul_left (he ▸ hcap) hq.pos⟩


theorem indexLowerBound {a : ℕ → ℕ} (hs : Step a) (ha : ∀ n, 0 < a n)
    (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    {q n : ℕ} (hq : q.Prime) (hseen : ∃ t ≤ n, q ∣ a t) : q ≤ n + 3 := by
  classical
  have hex : ∃ t, q ∣ a t := by
    obtain ⟨t, _, ht⟩ := hseen
    exact ⟨t, ht⟩
  let t := Nat.find hex
  have htq : q ∣ a t := Nat.find_spec hex
  have htn : t ≤ n := by
    obtain ⟨u, hu, hdu⟩ := hseen
    exact (Nat.find_min' hex hdu).trans hu
  by_cases hsmall : t < 3
  · have hqv := Nat.le_of_dvd (ha t) htq
    interval_cases t <;> rw [h0, h1, h2] at * <;> omega
  have ht3 : 3 ≤ t := by omega
  have hstep := stepAt hs t ht3
  obtain ⟨r, hr, hold, hrd, hm⟩ := rulePrime (ha _) hstep.1.2.2
  have hrq : r ≠ q := by
    rintro rfl
    rcases hold with hd | hd | hd
    · exact Nat.find_min hex (m := t - 3) (by change t - 3 < t; omega) hd
    · exact Nat.find_min hex (m := t - 2) (by change t - 2 < t; omega) hd
    · exact Nat.find_min hex (m := t - 1) (by change t - 1 < t; omega) hd
  have hlarge := Nat.le_of_dvd (ha t) (Nat.Prime.dvd_mul_of_dvd_ne hrq hr hq hrd htq)
  have hsubset : (Finset.Ico 1 q).image (fun u => r * u) ⊆ (Finset.range t).image a := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hu1, huq⟩ := Finset.mem_Ico.mp hu
    have hvalid : ∃ i < t, a i = r * u := by
      by_contra! hnot
      have hle := hstep.2 ⟨Nat.mul_pos hr.pos hu1, hnot, hm _ (dvd_mul_right r u)⟩
      exact (Nat.mul_lt_mul_of_pos_left huq hr.pos).not_ge (hlarge.trans hle)
    obtain ⟨i, hi, he⟩ := hvalid
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he⟩
  have hcard := (Finset.card_le_card hsubset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (fun u v h => Nat.eq_of_mul_eq_mul_left hr.pos h),
    Nat.card_Ico, Finset.card_range] at hcard
  omega


theorem prefixCardBound {a : ℕ → ℕ} (hinj : Function.Injective a) (N Q C : ℕ)
    (hcharge : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ∃ q e d : ℕ, q.Prime ∧ q ≤ Q ∧ e ≤ C ∧ d ≤ 2 ∧ d ≤ n ∧ a (n - d) = q * e) :
    N ≤ Q.primeCounting * (C + 1) * 3 := by
  classical
  let target := Nat.primesLE Q ×ˢ (Finset.range (C + 1) ×ˢ Finset.range 3)
  have info (i : Fin N) : ∃ t : ℕ × ℕ × ℕ, t ∈ target ∧ t.2.2 ≤ i.val + 1 ∧
      a (i.val + 1 - t.2.2) = t.1 * t.2.1 := by
    obtain ⟨q, e, d, hq, hqQ, he, hd, hdi, ha⟩ := hcharge (i.val + 1) (by omega) i.isLt
    refine ⟨(q, e, d), ?_, hdi, ha⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hqQ, hq⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show e < C + 1 by omega),
        Finset.mem_range.mpr (show d < 3 by omega)⟩⟩
  choose g hg hgd hga using info
  let fn (i : Fin N) : target := ⟨g i, hg i⟩
  have hf : Function.Injective fn := by
    intro i j h
    have hpair : g i = g j := congrArg Subtype.val h
    have hi := hga i
    have hdi := hgd i
    rw [hpair] at hi hdi
    have hsub := hinj (hi.trans (hga j).symm)
    have hdj := hgd j
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective fn hf
  simpa [target, Nat.primesLE_card_eq_primeCounting, Nat.mul_assoc] using hcard

theorem prefixRecord {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n) (h1 : a 1 = 2)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ (∃ i ≤ n, q ∣ a i) ∧
      ∀ r i : ℕ, r.Prime → i ≤ n → r ∣ a i → r ≤ q := by
  let S := {q : ℕ | q.Prime ∧ ∃ i ≤ n, q ∣ a i}
  have hne : S.Nonempty := ⟨2, Nat.prime_two, 1, hn, h1.symm ▸ dvd_rfl⟩
  have hb : BddAbove S := by
    refine ⟨(Finset.range (n + 1)).sup a, ?_⟩
    rintro q ⟨_, i, hi, hd⟩
    exact (Nat.le_of_dvd (hpos i) hd).trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))
  obtain ⟨hq, hs⟩ := Nat.sSup_mem hne hb
  exact ⟨sSup S, hq, hs, fun r i hr hi hd => le_csSup hb ⟨hr, i, hi, hd⟩⟩

theorem factorsUnbounded {a : ℕ → ℕ} (hstep : Step a) (hpos : ∀ n, 0 < a n)
    (hinj : Function.Injective a) (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    (M : ℕ) : ∃ p n : ℕ, p.Prime ∧ M ≤ p ∧ p ∣ a n := by
  by_contra! hnone
  obtain ⟨q, hMq, hq⟩ := Nat.exists_infinite_primes M
  have hb (n : ℕ) : a n ≤ max 3 (M * q) := by
    by_cases hsmall : n < 3
    · have hthree := le_max_left 3 (M * q)
      interval_cases n <;> simp [h0,h1,h2]
    have hns : 3 ≤ n := by omega
    have hsel := stepAt hstep n hns
    obtain ⟨r, hr, _, hrd, hm⟩ := rulePrime (hpos _) hsel.1.2.2
    have hrM : r < M := by
      by_contra! hn
      exact hnone r n hr hn hrd
    have hsmall := hsel.2
      ⟨Nat.mul_pos hr.pos hq.pos, fun i _ hi => hnone q i hq hMq (hi.symm ▸ dvd_mul_left q r),
        hm _ (dvd_mul_right r q)⟩
    exact hsmall.trans ((Nat.mul_le_mul_right q hrM.le).trans (le_max_right _ _))
  have hfinite : (Set.range a).Finite := (Set.finite_Iic (max 3 (M * q))).subset (by
    rintro _ ⟨n,rfl⟩
    exact hb n)
  exact (Set.infinite_range_of_injective hinj) hfinite

theorem factorsRecur {a : ℕ → ℕ} (hstep : Step a) (hpos : ∀ n, 0 < a n)
    (hinj : Function.Injective a) (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
    (density : ∀ A B : ℕ, ∃ M, ∀ q ≥ M, A * q.primeCounting + B < q)
    (p : ℕ) (hp : 0 < p) : Set.Infinite {n : ℕ | p ∣ a n} := by
  by_contra hnot
  have hfinite := Set.not_infinite.mp hnot
  obtain ⟨U, hU⟩ := (hfinite.image a).bddAbove
  let T := max (max p U) 3
  have hT : ∀ i : ℕ, p ∣ a i → a i ≤ T := fun i hi =>
    (hU ⟨i, hi, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hTp : p ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT3 : 3 ≤ T := le_max_right _ _
  obtain ⟨P, iP, hPprime, hP, hiP⟩ := factorsUnbounded hstep hpos hinj h0 h1 h2 (T + 1)
  let C := max (2 * T) ((Finset.range iP).sup a)
  have hcoef (n : ℕ) (hn : 1 ≤ n) :
      ∃ q e d : ℕ, q.Prime ∧ (∃ i ≤ n, q ∣ a i) ∧
        e ≤ C ∧ d ≤ 2 ∧ d ≤ n ∧ a (n - d) = q * e := by
    obtain ⟨q, hq, hseen, hmax⟩ := prefixRecord hpos h1 n hn
    obtain ⟨t, ht, hnear, htdvd⟩ := recent hstep q hq n hseen hmax
    let d := n - t
    have hdt : n - d = t := by dsimp [d]; omega
    have hde : d ≤ 2 := by dsimp [d]; omega
    have hdle : d ≤ n := Nat.sub_le _ _
    by_cases hqT : T < q
    · have ht3 : 3 ≤ t := by
        by_contra! hsmall
        have hnp := Nat.le_of_dvd (hpos t) htdvd
        interval_cases t <;> simp [h0,h1,h2] at hnp <;> omega
      have hmax' (r i : ℕ) (hr : r.Prime) (hi : i ≤ t) (hd : r ∣ a i) : r ≤ q :=
        hmax r i hr (hi.trans ht) hd
      obtain ⟨e, he, heT⟩ := coefficientBound hstep hpos hp hq hT hTp hqT ht3 htdvd hmax'
      exact ⟨q,e,d,hq,hseen,heT.trans (le_max_left _ _),hde,hdle,hdt ▸ he⟩
    · have htiP : t < iP := by
        by_contra! h
        have hpq := hmax P iP hPprime (h.trans ht) hiP
        omega
      obtain ⟨e, he⟩ := htdvd
      have het : e ≤ a t := by
        calc
          e = 1 * e := (one_mul _).symm
          _ ≤ q * e := Nat.mul_le_mul_right e hq.pos
          _ = a t := he.symm
      have hbound := Finset.le_sup (f := a) (Finset.mem_range.mpr htiP)
      exact ⟨q,e,d,hq,hseen,(het.trans hbound).trans (le_max_right _ _),hde,hdle,hdt ▸ he⟩
  obtain ⟨M, hM⟩ := density ((C + 1) * 3) 3
  obtain ⟨pM, N, hpMprime, hpM, hN⟩ := factorsUnbounded hstep hpos hinj h0 h1 h2 M
  have hN1 : 1 ≤ N := by
    by_contra! hh
    have Nzero : N = 0 := by omega
    rw [Nzero, h0] at hN
    exact hpMprime.not_dvd_one hN
  obtain ⟨Q, hQ, hseenQ, hmaxQ⟩ := prefixRecord hpos h1 N hN1
  have hMQ : M ≤ Q := hpM.trans (hmaxQ pM N hpMprime le_rfl hN)
  have hcount : N ≤ Q.primeCounting * (C + 1) * 3 :=
    prefixCardBound hinj N Q C (by
      intro n hn hnN
      obtain ⟨q,e,d,hq,hseen,he,hd,hdn,ha⟩ := hcoef n hn
      obtain ⟨i,hi,hdiv⟩ := hseen
      exact ⟨q,e,d,hq,hmaxQ q i hq (hi.trans hnN) hdiv,he,hd,hdn,ha⟩)
  have hlower := indexLowerBound hstep hpos h0 h1 h2 hQ hseenQ
  have hcontr := hM Q hMQ
  have hbound : N ≤ (C + 1) * 3 * Q.primeCounting := calc
    N ≤ Q.primeCounting * (C + 1) * 3 := hcount
    _ = (C + 1) * 3 * Q.primeCounting := by ring
  omega

end A361133Analysis

/-- A bounded set of multiples would contradict the prime-counting bound. -/
theorem OMA.solution : OMA.R_oeis_a361133_R2.H3 := by
  intro a ha p hp
  obtain ⟨h0, h1, h2, hstep, hpos, hinj⟩ := ha
  apply A361133Analysis.factorsRecur hstep hpos hinj h0 h1 h2 _ p hp
  intro A B
  exact Filter.eventually_atTop.mp (GreedyPrimeDensity.eventually_affine_primeCounting_lt A B)
