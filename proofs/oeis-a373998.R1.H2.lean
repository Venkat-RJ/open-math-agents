import OMAReductions.R_oeis_a373998_R1

open OMA.S_oeis_a373998

namespace A373998

private def admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ m.Coprime (l.getD 0 0) ∧ m.Coprime (l.getD 1 0) ∧
    ∃ z ∈ l.drop 2, 1 < m.gcd z

private def good (l : List ℕ) : Prop :=
  ∃ a b c : ℕ, ∃ tail : List ℕ, l = a :: b :: c :: tail ∧
    1 < a ∧ 1 < b ∧ 1 < c ∧ a.Coprime b ∧ c.Coprime a ∧ c.Coprime b

private theorem next_nonempty {l : List ℕ} (hg : good l) :
    (Set.ofPred (admissible l)).Nonempty := by
  obtain ⟨a, b, c, tail, hl, ha, hb, hc, _, hca, hcb⟩ := hg
  let t := a * b * (l.sum + 1) + 1
  let m := c * t
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  have hcpos : 0 < c := by omega
  have htpos : 0 < t := by dsimp [t]; positivity
  have hbound : l.sum < m := by
    have hmul₁ := Nat.le_mul_of_pos_left (l.sum + 1) (Nat.mul_pos hapos hbpos)
    have hmul₂ := Nat.le_mul_of_pos_left t hcpos
    dsimp [m] at *
    dsimp [t] at *
    omega
  have htcop (k : ℕ) (hk : k ∣ a * b) : t.Coprime k := by
    obtain ⟨u, hu⟩ := hk
    dsimp [t]
    rw [hu, mul_assoc, Nat.coprime_mul_left_add_left]
    exact Nat.coprime_one_left _
  have h₀ : m.Coprime a := Nat.coprime_mul_iff_left.mpr ⟨hca, htcop a (dvd_mul_right a b)⟩
  have h₁ : m.Coprime b := Nat.coprime_mul_iff_left.mpr ⟨hcb, htcop b (dvd_mul_left b a)⟩
  have hdiv : c ∣ m.gcd c := Nat.dvd_gcd (dvd_mul_right c t) (dvd_refl c)
  have hlarge : 1 < m.gcd c :=
    hc.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hcpos) hdiv)
  refine ⟨m, Nat.mul_pos hcpos htpos, fun hm ↦ (Nat.not_le_of_gt hbound) (List.le_sum_of_mem hm),
    ?_, ?_, c, ?_, hlarge⟩
  · simpa only [hl, List.getD_cons_zero] using h₀
  · simpa only [hl, List.getD_cons_succ, List.getD_cons_zero] using h₁
  · simp [hl]

private theorem next_spec {l : List ℕ} (hg : good l) : admissible l (next l) :=
  Nat.sInf_mem (next_nonempty hg)

private theorem next_min {l : List ℕ} {m : ℕ} (hm : admissible l m) : next l ≤ m :=
  Nat.sInf_le hm

private theorem terms_mono {a : ℕ} {n m : ℕ} (h : n ≤ m) (ha : a ∈ terms n) :
    a ∈ terms m := by
  induction m, h using Nat.le_induction with
  | base => exact ha
  | succ m hm ih => exact List.mem_cons_of_mem _ ih

private theorem seed_one (n : ℕ) : 1 ∈ terms n :=
  terms_mono (Nat.zero_le n) (by decide : 1 ∈ terms 0)

private theorem terms_good (n : ℕ) : good (terms n) := by
  induction n with
  | zero => exact ⟨5, 3, 2, [1], rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    have hs := next_spec ih
    obtain ⟨a, b, c, tail, hl, ha, hb, _, hab, _, _⟩ := ih
    have hmore : 1 < next (terms n) :=
      lt_of_le_of_ne hs.1 (Ne.symm fun he ↦ hs.2.1 (he ▸ seed_one n))
    refine ⟨next (terms n), a, b, c :: tail, ?_, hmore, ha, hb, ?_, ?_, hab.symm⟩
    · change next (terms n) :: terms n = _
      rw [hl]
    · simpa only [hl, List.getD_cons_zero] using hs.2.2.1
    · exact (by simpa only [hl, List.getD_cons_succ, List.getD_cons_zero] using hs.2.2.2.1 :
        (next (terms n)).Coprime b).symm

private noncomputable def generated (n : ℕ) : ℕ := (terms n).getD 0 0

private theorem generated_succ (n : ℕ) : generated (n + 1) = next (terms n) := rfl

private theorem getD0_mem (n : ℕ) : (terms n).getD 0 0 ∈ terms n := by
  obtain ⟨a, b, c, tail, hl, _⟩ := terms_good n
  simp [hl]

private theorem getD1_mem (n : ℕ) : (terms n).getD 1 0 ∈ terms n := by
  obtain ⟨a, b, c, tail, hl, _⟩ := terms_good n
  simp [hl]

private theorem old_of_coprime {n m z : ℕ}
    (hz : z ∈ terms n) (hm₀ : m.Coprime ((terms n).getD 0 0))
    (hm₁ : m.Coprime ((terms n).getD 1 0)) (hg : 1 < m.gcd z) :
    z ∈ (terms n).drop 2 := by
  obtain ⟨a, b, c, tail, hl, _⟩ := terms_good n
  rw [hl] at hz ⊢
  rcases List.mem_cons.mp hz with rfl | hz
  · change m.gcd ((terms n).getD 0 0) = 1 at hm₀
    rw [hl] at hm₀
    simp at hm₀
    omega
  · rcases List.mem_cons.mp hz with rfl | hz
    · change m.gcd ((terms n).getD 1 0) = 1 at hm₁
      rw [hl] at hm₁
      simp at hm₁
      omega
    · exact hz

private theorem div_gcd_gt {p m z : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) (hpz : p ∣ z) : 1 < m.gcd z :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hpz))


private def seenFactor (n p : ℕ) : Prop := ∃ z ∈ terms n, p ∣ z

private theorem seenFactor_mono {n m p : ℕ} (h : n ≤ m) (hp : seenFactor n p) :
    seenFactor m p := by
  obtain ⟨z, hz, hdiv⟩ := hp
  exact ⟨z, terms_mono h hz, hdiv⟩

-- If both primes are new as factors, exchanging the larger one for the
-- smaller one keeps the old witness and the two coprimality constraints.
private theorem introduce_smaller {n p q : ℕ} (hp : p.Prime) (hqprime : q.Prime) (hlt : p < q)
    (hq : q ∣ next (terms n)) (hqnew : ¬ seenFactor n q) : seenFactor n p := by
  by_contra! hnew
  obtain ⟨u, hu⟩ := hq
  have hs := next_spec (terms_good n)
  have hu_pos : 0 < u := by
    by_contra! h
    have hzero : u = 0 := by omega
    have hpos := hs.1
    rw [hu, hzero, mul_zero] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have hud : u ∣ next (terms n) := ⟨q, by rw [hu, mul_comm]⟩
  have hc₀ : (p * u).Coprime ((terms n).getD 0 0) := Nat.coprime_mul_iff_left.mpr
    ⟨hp.coprime_iff_not_dvd.mpr (fun hd ↦ hnew ⟨_, getD0_mem n, hd⟩),
      Nat.Coprime.of_dvd_left hud hs.2.2.1⟩
  have hc₁ : (p * u).Coprime ((terms n).getD 1 0) := Nat.coprime_mul_iff_left.mpr
    ⟨hp.coprime_iff_not_dvd.mpr (fun hd ↦ hnew ⟨_, getD1_mem n, hd⟩),
      Nat.Coprime.of_dvd_left hud hs.2.2.2.1⟩
  obtain ⟨z, hz, hg⟩ := hs.2.2.2.2
  have hzmem := List.mem_of_mem_drop hz
  let g := Nat.gcd (next (terms n)) z
  let r := g.minFac
  have hr : r.Prime := Nat.minFac_prime (by change 1 < g at hg; omega)
  have hrg : r ∣ g := Nat.minFac_dvd _
  have hrz : r ∣ z := hrg.trans (Nat.gcd_dvd_right _ _)
  have hrq : ¬ r ∣ q := by
    intro hd
    have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hqprime).mp hd
    exact hqnew ⟨z, hzmem, he ▸ hrz⟩
  have hru : r ∣ u := by
    have hd := hrg.trans (Nat.gcd_dvd_left (next (terms n)) z)
    rw [hu] at hd
    exact (hr.dvd_mul.mp hd).resolve_left hrq
  have hsafe : admissible (terms n) (p * u) :=
    ⟨Nat.mul_pos hp.pos hu_pos, fun hl ↦ hnew ⟨_, hl, dvd_mul_right _ _⟩, hc₀, hc₁,
      z, hz, div_gcd_gt hr (Nat.mul_pos hp.pos hu_pos) (dvd_mul_of_dvd_right hru _) hrz⟩
  exact (not_lt_of_ge (next_min hsafe)) (hu ▸ Nat.mul_lt_mul_of_pos_right hlt hu_pos)

-- A prime which has appeared as a factor wins against every admissible
-- later multiple of itself as long as the prime itself is still unused.
private theorem later_multiple_is_prime {n p : ℕ} (hp : p.Prime)
    (hseen : seenFactor n p) (hnot : p ∉ terms n) (hdiv : p ∣ next (terms n)) : next (terms n) = p := by
  obtain ⟨z, hz, hpz⟩ := hseen
  have hs := next_spec (terms_good n)
  have hc₀ := Nat.Coprime.of_dvd_left hdiv hs.2.2.1
  have hc₁ := Nat.Coprime.of_dvd_left hdiv hs.2.2.2.1
  have hg := div_gcd_gt hp hs.1 hdiv hpz
  have hdrop := old_of_coprime hz hs.2.2.1 hs.2.2.2.1 hg
  exact le_antisymm
    (next_min ⟨hp.pos, hnot, hc₀, hc₁, z, hdrop, div_gcd_gt hp hp.pos (dvd_refl _) hpz⟩)
    (Nat.le_of_dvd hs.1 hdiv)

private theorem seenFactor_at_chosen_prime {n q : ℕ} (hq : q.Prime)
    (he : next (terms n) = q) : ∃ z ∈ (terms n).drop 2, q ∣ z := by
  obtain ⟨z, hz, hg⟩ := (next_spec (terms_good n)).2.2.2.2
  rw [he] at hg
  rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q z) with h1 | hqg
  · omega
  · exact ⟨z, hz, hqg ▸ Nat.gcd_dvd_right q z⟩


private theorem seed_contains_smaller {p q : ℕ} (hp : p.Prime) (hlt : p < q)
    (hq : seenFactor 0 q) : p ∈ terms 0 := by
  obtain ⟨z, hz, hd⟩ := hq
  have hzrange : 0 < z ∧ z ≤ 5 := by simp [terms] at hz; omega
  have hqle := Nat.le_of_dvd hzrange.1 hd
  have hple : p < 5 := hlt.trans_le (hqle.trans hzrange.2)
  interval_cases p <;> simp_all [terms]
  all_goals norm_num at hp

private theorem smaller_seen {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hqseen : seenFactor k q) : seenFactor k p := by
  classical
  have hex : ∃ n, seenFactor n q := ⟨k, hqseen⟩
  have hle := Nat.find_min' hex hqseen
  have hseen := Nat.find_spec hex
  by_cases h0 : Nat.find hex = 0
  · rw [h0] at hseen
    exact ⟨p, terms_mono (Nat.zero_le k) (seed_contains_smaller hp hlt hseen), dvd_rfl⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hprev : ¬ seenFactor r q := Nat.find_min hex (by omega)
  obtain ⟨z, hz, hd⟩ := hseen
  rw [hr] at hz
  rcases List.mem_cons.mp hz with he | hmem
  · exact seenFactor_mono (by omega : r ≤ k) (introduce_smaller hp hq hlt (he.symm ▸ hd) hprev)
  · exact (hprev ⟨z, hmem, hd⟩).elim

-- A prime selected by the greedy rule succeeds every smaller prime.
private theorem earlier_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (he : next (terms n) = q) : p ∈ terms n := by
  obtain ⟨z, hz, hqz⟩ := seenFactor_at_chosen_prime hq he
  cases n with
  | zero => exact seed_contains_smaller hp hlt ⟨z, List.mem_of_mem_drop hz, hqz⟩
  | succ n =>
    cases n with
    | zero =>
      have hz0 : z ∈ (terms 0).drop 1 := hz
      exact terms_mono (Nat.zero_le 1)
        (seed_contains_smaller hp hlt ⟨z, List.mem_of_mem_drop hz0, hqz⟩)
    | succ n =>
      have hqseen : seenFactor n q := ⟨z, hz, hqz⟩
      have hpseen := smaller_seen hp hq hlt hqseen
      by_contra! hmiss
      have hmiss' (j : ℕ) (hj : j ≤ n + 2) : p ∉ terms j :=
        fun hmem ↦ hmiss (terms_mono hj hmem)
      have last_coprime (j : ℕ) (hj : n ≤ j) (hj' : j + 1 ≤ n + 2) :
          p.Coprime (next (terms j)) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro hdiv
        have hval := later_multiple_is_prime hp (seenFactor_mono hj hpseen)
          (hmiss' j (by omega)) hdiv
        exact hmiss' (j + 1) hj' (List.mem_cons.mpr (Or.inl hval.symm))
      obtain ⟨w, hw, hpw⟩ := hpseen
      have hadm : admissible (terms (n + 2)) p := ⟨hp.pos, hmiss,
        last_coprime (n + 1) (by omega) le_rfl, last_coprime n le_rfl (by omega),
        w, hw, div_gcd_gt hp hp.pos (dvd_refl _) hpw⟩
      have hle := next_min hadm
      rw [he] at hle
      omega


private theorem a_next {n : ℕ} (hn : 4 < n) : a n = next (terms (n - 5)) := by
  rw [a, if_neg (by omega), if_neg (by omega), show n - 4 = n - 5 + 1 by omega, terms]
  rfl

private theorem small_prime_seed {p : ℕ} (hp : p.Prime) (h : p ≤ 5) : p ∈ terms 0 := by
  interval_cases p <;> simp_all [terms]
  all_goals norm_num at hp

theorem prime_order : OMA.R_oeis_a373998_R1.H2 := by
  intro i j hi hj hpi hpj hlt
  by_contra! hji
  have hjlt : j < i := lt_of_le_of_ne hji (fun h ↦ (Nat.lt_irrefl (a i)) (h ▸ hlt))
  by_cases hj4 : j ≤ 4
  · have hjval : a j ≤ 5 := by interval_cases j <;> decide
    by_cases hi4 : i ≤ 4
    · interval_cases i <;> interval_cases j <;> simp_all [a]
    · have hseed := small_prime_seed hpi (hlt.le.trans hjval)
      rw [a_next (by omega : 4 < i)] at hseed
      exact (next_spec (terms_good (i - 5))).2.1 (terms_mono (Nat.zero_le _) hseed)
  · have hpast := earlier_primes hpi hpj hlt (a_next (by omega : 4 < j)).symm
    rw [a_next (by omega : 4 < i)] at hpast
    exact (next_spec (terms_good (i - 5))).2.1 (terms_mono (by omega) hpast)

end A373998

theorem OMA.solution : OMA.R_oeis_a373998_R1.H2 := A373998.prime_order
