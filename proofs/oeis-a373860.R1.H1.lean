import OMAReductions.R_oeis_a373860_R1

open OMA.S_oeis_a373860

namespace A373860

private def admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)

private theorem admissible_nonempty {l : List ℕ} (h : 1 < partner l) :
    (Set.ofPred (admissible l)).Nonempty := by
  let z := (l.sum + 1) * partner l
  have hp : 0 < partner l := by omega
  have hz : l.sum < z := by
    have := Nat.le_mul_of_pos_right (l.sum + 1) hp
    omega
  have hg : partner l ≤ Nat.gcd z (partner l) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp)
      (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_refl _))
  exact ⟨z, by omega, fun hz' ↦ (Nat.not_le_of_gt hz) (List.le_sum_of_mem hz'), by omega⟩

private theorem next_spec {l : List ℕ} (h : 1 < partner l) : admissible l (next l) :=
  Nat.sInf_mem (admissible_nonempty h)

private theorem next_min {l : List ℕ} {m : ℕ} (h : admissible l m) : next l ≤ m :=
  Nat.sInf_le h

private theorem partner_good {w : List ℕ} (h : ∀ a ∈ w, 1 < a) :
    1 < partner (w ++ [4, 3, 2, 1]) := by
  cases w with
  | nil => decide
  | cons a w =>
    dsimp [partner]
    rw [List.find?_append]
    cases hw : w.find? (fun x => x % 2 == a % 2) with
    | none =>
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha]
    | some b =>
      exact h b (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hw))

private theorem layout (n : ℕ) :
    ∃ w : List ℕ, terms n = w ++ [4, 3, 2, 1] ∧ ∀ a ∈ w, 1 < a := by
  induction n with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hgreat⟩ := ih
    have hp := partner_good hgreat
    rw [← hw] at hp
    have hs := next_spec hp
    have h1 : 1 ∈ terms n := by simp [hw]
    refine ⟨next (terms n) :: w, by rw [terms, hw]; rfl, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact lt_of_le_of_ne hs.1 (Ne.symm fun h => hs.2.1 (h ▸ h1))
    · exact hgreat a ha

private theorem partner_large (n : ℕ) : 1 < partner (terms n) := by
  obtain ⟨w, hw, h⟩ := layout n
  exact hw ▸ partner_good h

private noncomputable def generated (n : ℕ) : ℕ := (terms n).headD 0

private theorem generated_succ (n : ℕ) : generated (n + 1) = next (terms n) := rfl

private theorem generated_mem (n : ℕ) : generated n ∈ terms n := by
  cases n with
  | zero => decide
  | succ n => simp [terms, generated]

private theorem terms_mono {a : ℕ} {n m : ℕ} (h : n ≤ m) (ha : a ∈ terms n) :
    a ∈ terms m := by
  induction m, h using Nat.le_induction with
  | base => exact ha
  | succ m hm ih => exact List.mem_cons_of_mem _ ih

private theorem generated_avoid (n : ℕ) : generated (n + 1) ∉ terms n :=
  (next_spec (partner_large n)).2.1

private theorem generated_injective : Function.Injective generated := by
  suffices h : ∀ ⦃n m : ℕ⦄, n < m → generated n ≠ generated m by
    intro n m he
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact (h hlt he).elim
    · exact heq
    · exact (h hgt he.symm).elim
  intro n m hn hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact generated_avoid k (hm ▸ terms_mono (by omega : n ≤ k) (generated_mem n))

private theorem eventually_large (M : ℕ) : ∃ N : ℕ, ∀ n ≥ N, M < generated n := by
  have hf := (Set.finite_Iic M).preimage generated_injective.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra! h
  exact (by omega : ¬ n ≤ N) (hN h)

private theorem term_classification (n x : ℕ) (hx : x ∈ terms n) :
    x ∈ ([4, 3, 2, 1] : List ℕ) ∨ ∃ i ≤ n, generated i = x := by
  induction n with
  | zero => exact Or.inl hx
  | succ n ih =>
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inr ⟨n + 1, le_rfl, h.symm⟩
    · rcases ih h with hseed | ⟨i, hi, he⟩
      · exact Or.inl hseed
      · exact Or.inr ⟨i, hi.trans (Nat.le_succ n), he⟩

private theorem partner_same (n : ℕ)
    (h : generated n % 2 = generated (n + 1) % 2) :
    partner (terms (n + 1)) = generated n := by
  cases n with
  | zero => simp [partner, terms, generated, List.find?_cons] at h ⊢; simp [← h]
  | succ n =>
    change (List.find? (fun x => x % 2 == generated (n + 1 + 1) % 2)
      (generated (n + 1) :: terms n)).getD 0 = generated (n + 1)
    simp [h]

-- If even values stop, late odd values must all be prime. Two successive odd
-- heads then reuse the same prime, which is incompatible with the greedy rule.
private theorem even_late (N : ℕ) : ∃ n ≥ N, Even (generated n) := by
  by_contra! hn
  let M := 4 + ∑ n ∈ Finset.range N, generated n
  have hbound (n z : ℕ) (hz : z ∈ terms n) (he : Even z) : z ≤ M := by
    rcases term_classification n z hz with hseed | ⟨i, hi, rfl⟩
    · have : z ≤ 4 := by simp at hseed; omega
      dsimp [M]
      omega
    · have hiN : i < N := by by_contra! h; exact hn i h he
      have hsum := Finset.single_le_sum (f := generated) (fun x _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hiN)
      dsimp [M]
      omega
  let W := 2 * (M + 1).factorial
  have hW : M < W := by
    have := Nat.self_le_factorial (M + 1)
    omega
  have hWnot (n : ℕ) : W ∉ terms n := by
    intro hw
    have hle := hbound n W hw (⟨(M + 1).factorial, by dsimp [W]; omega⟩ : Even W)
    omega
  obtain ⟨L, hL⟩ := eventually_large W
  have late_prime (n : ℕ) (hNL : max N L ≤ n) : (generated (n + 1)).Prime := by
    let y := partner (terms n)
    let p := y.minFac
    have hy : 1 < y := partner_large n
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpy : p ∣ y := Nat.minFac_dvd y
    have hsel (z : ℕ) (hzpos : 0 < z) (hz : z ∉ terms n) (hdiv : p ∣ z) :
        generated (n + 1) ≤ z := by
      have hg : p ≤ Nat.gcd z y :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hzpos) (Nat.dvd_gcd hdiv hpy)
      exact next_min ⟨hzpos, hz, hp.one_lt.trans_le hg⟩
    have hbig : M < p := by
      by_contra! h
      exact (Nat.not_le_of_gt (hL (n + 1) (by omega)))
        (hsel W (by omega) (hWnot n)
          (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega)) 2))
    have hsmall : generated (n + 1) ≤ 2 * p :=
      hsel (2 * p) (by have := hp.pos; omega)
        (fun h ↦ (by omega : ¬ 2 * p ≤ M) (hbound n _ h ⟨p, by omega⟩))
        (dvd_mul_left p 2)
    let g := Nat.gcd (generated (n + 1)) y
    let q := g.minFac
    have hg : 1 < g := (next_spec (partner_large n)).2.2
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqg : q ∣ g := Nat.minFac_dvd _
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqg.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨t, ht⟩ := hqg.trans (Nat.gcd_dvd_left _ _)
    have ho := Nat.not_even_iff_odd.mp (hn (n + 1) (by omega))
    have htodd : Odd t := Odd.of_dvd_nat ho ⟨q, by rw [ht, mul_comm]⟩
    have ht1 : t = 1 := by
      by_contra! h
      have ht3 : 3 ≤ t := by obtain ⟨k, hk⟩ := htodd; omega
      have hmul := Nat.mul_le_mul_left q ht3
      have hqpos := hq.pos
      omega
    simpa [ht1, ht] using hq
  let n := max N L
  have h₁ := late_prime n le_rfl
  have h₂ := late_prime (n + 2) (by dsimp [n]; omega)
  have heq : generated (n + 1) % 2 = generated (n + 2) % 2 := by
    rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hn (n + 1) (by dsimp [n]; omega))),
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hn (n + 2) (by dsimp [n]; omega)))]
  have hd := (next_spec (partner_large (n + 2))).2.2
  rw [partner_same (n + 1) heq] at hd
  change 1 < Nat.gcd (generated (n + 3)) (generated (n + 1)) at hd
  have hdiv : generated (n + 1) ∣ generated (n + 3) := by
    have hg := h₁.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (generated (n + 3)) (generated (n + 1)))
    rcases hg with h | h
    · exact (by omega : False).elim
    · rw [← h]
      exact Nat.gcd_dvd_left _ _
  have hne := generated_injective.ne (by omega : n + 1 ≠ n + 3)
  exact hne ((Nat.prime_dvd_prime_iff_eq h₁ h₂).mp hdiv)

private theorem even_partner (n : ℕ) (he : Even (generated n)) :
    Even (partner (terms n)) := by
  unfold partner
  cases hfind : (terms n).tail.find? (fun x => x % 2 == (terms n).headD 0 % 2) with
  | none => exact ⟨0, rfl⟩
  | some x =>
    have hx := List.find?_some hfind
    have hz := Nat.even_iff.mp he
    change (terms n).headD 0 % 2 = 0 at hz
    exact Nat.even_iff.mpr ((beq_iff_eq.mp hx).trans hz)

private theorem even_present (m : ℕ) (hpos : 0 < m) (he : Even m) :
    ∃ n, m ∈ terms n := by
  by_contra! hnone
  obtain ⟨N, hN⟩ := eventually_large m
  obtain ⟨n, hn, heven⟩ := even_late N
  have hparity := even_partner n heven
  have hg : 2 ≤ Nat.gcd m (partner (terms n)) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
      (Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hparity))
  exact (Nat.not_le_of_gt (hN (n + 1) (by omega))) (next_min ⟨hpos, hnone n, hg⟩)

private theorem terms_has_head (n : ℕ) : ∃ l, terms n = generated n :: l := by
  cases n with
  | zero => exact ⟨[3, 2, 1], rfl⟩
  | succ n => exact ⟨terms n, rfl⟩

private theorem find_even_after {i n : ℕ} (hi : i ≤ n) (he : Even (generated i))
    (hgap : ∀ j, i < j → j ≤ n → ¬Even (generated j)) :
    (terms n).find? (fun x => x % 2 == 0) = some (generated i) := by
  induction n, hi using Nat.le_induction with
  | base =>
    obtain ⟨l, hl⟩ := terms_has_head i
    rw [hl]
    simp [Nat.even_iff.mp he]
  | succ n hi ih =>
    have ho : generated (n + 1) % 2 ≠ 0 := fun h ↦ hgap (n + 1) (by omega)
      le_rfl (Nat.even_iff.mpr h)
    change (generated (n + 1) :: terms n).find? (fun x => x % 2 == 0) = some (generated i)
    simp [ho, ih (fun j hj hj' ↦ hgap j hj (hj'.trans (Nat.le_succ n)))]

-- All even values occur. An even value divisible by the least prime factor of
-- the target eventually serves as a partner, forcing the target by minimality.
private theorem every_positive_present (m : ℕ) (hpos : 0 < m) : ∃ n, m ∈ terms n := by
  classical
  by_cases h : m = 1
  · exact ⟨0, by simp [h, terms]⟩
  by_contra! hmiss
  obtain ⟨N, hN⟩ := eventually_large m
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime h
  have hpm : p ∣ m := Nat.minFac_dvd m
  let e := 2 * (p * ((terms N).sum + 1))
  have heven : Even e := ⟨p * ((terms N).sum + 1), by dsimp [e]; omega⟩
  have helarge : (terms N).sum < e := by
    have hp' := Nat.le_mul_of_pos_left ((terms N).sum + 1) hp.pos
    dsimp [e]
    omega
  have hepos : 0 < e := (Nat.zero_le _).trans_lt helarge
  have henot : e ∉ terms N := fun hh ↦ (Nat.not_le_of_gt helarge) (List.le_sum_of_mem hh)
  obtain ⟨k, hk⟩ := even_present e hepos heven
  obtain ⟨i, hi, heq⟩ : ∃ i ≤ k, generated i = e := by
    rcases term_classification k e hk with hseed | hfound
    · exact (henot (terms_mono (Nat.zero_le N) hseed)).elim
    · exact hfound
  have hiN : N < i := by
    by_contra! hle
    exact henot (heq ▸ terms_mono hle (generated_mem i))
  have hb : ∃ j, i < j ∧ Even (generated j) := by
    obtain ⟨j, hj, he⟩ := even_late (i + 1)
    exact ⟨j, by omega, he⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hb ≠ 0 from
    ((Nat.zero_le _).trans_lt (Nat.find_spec hb).1).ne')
  have hs : i < j + 1 ∧ Even (generated (j + 1)) := by simpa only [hj] using Nat.find_spec hb
  have hg : ∀ k, i < k → k ≤ j → ¬Even (generated k) := by
    intro k hk hkj he
    have hl := Nat.find_min' hb (show i < k ∧ Even (generated k) from ⟨hk, he⟩)
    omega
  have hfind := find_even_after (by omega : i ≤ j) (heq.symm ▸ heven) hg
  have hpart : partner (terms (j + 1)) = e := by
    change ((terms j).find? (fun x => x % 2 == generated (j + 1) % 2)).getD 0 = e
    rw [Nat.even_iff.mp hs.2, hfind]
    exact heq
  have hpdiv : p ∣ e := by unfold e; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hg : 1 < Nat.gcd m (partner (terms (j + 1))) := by
    rw [hpart]
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
      (Nat.dvd_gcd hpm hpdiv))
  have hmin : generated (j + 2) ≤ m := next_min ⟨hpos, hmiss (j + 1), hg⟩
  exact (Nat.not_le_of_gt (hN (j + 2) (by omega))) hmin

private theorem terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih => exact List.nodup_cons.mpr ⟨generated_avoid n, ih⟩

private noncomputable def chronological : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n + 3 => generated n

private theorem chronological_idx (n j : ℕ) (h : j < n + 4) :
    (terms n).reverse.getD j 0 = chronological j := by
  induction n with
  | zero => interval_cases j <;> rfl
  | succ n ih =>
    change ((next (terms n) :: terms n).reverse).getD j 0 = chronological j
    rw [List.reverse_cons]
    have hlen : (terms n).reverse.length = n + 4 := by simp [terms_length]
    by_cases hj : j < n + 4
    · rw [List.getD_append _ _ _ _ (by omega), ih hj]
    · rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      have he : j = n + 4 := by omega
      subst j
      simp only [Nat.sub_self]
      rfl

private theorem a_eq_chronological (n : ℕ) : a n = chronological (n - 1) := by
  exact chronological_idx n (n - 1) (by omega)

private theorem chronological_inj : Function.Injective chronological := by
  intro i j he
  let n := max i j
  have hi : i < (terms n).reverse.length := by simp [terms_length, n]; omega
  have hj : j < (terms n).reverse.length := by simp [terms_length, n]; omega
  have h := (chronological_idx n i (by dsimp [n]; omega)).trans
      (he.trans (chronological_idx n j (by dsimp [n]; omega)).symm)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (terms_nodup n))).mp h

private theorem all_pos (n m : ℕ) (hm : m ∈ terms n) : 0 < m := by
  obtain ⟨w, hw, hp⟩ := layout n
  rw [hw, List.mem_append] at hm
  rcases hm with hm | hm
  · exact (Nat.zero_lt_succ 0).trans (hp m hm)
  · simp at hm
    omega

theorem permutation : OMA.R_oeis_a373860_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    change 1 ≤ a n
    apply all_pos n
    have h : n - 1 < (terms n).reverse.length := by simp [terms_length]; omega
    rw [a, List.getD_eq_getElem _ _ h]
    exact List.mem_reverse.mp (List.getElem_mem h)
  · intro n hn m hm he
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    rw [a_eq_chronological, a_eq_chronological] at he
    have := chronological_inj he
    omega
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨n, hn⟩ := every_positive_present m hm
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hn)
    have hlen : i < n + 4 := by simpa [terms_length] using hi
    refine ⟨i + 1, by simp, ?_⟩
    rw [a_eq_chronological, Nat.add_sub_cancel]
    rw [← chronological_idx n i hlen, List.getD_eq_getElem _ _ hi, h]

end A373860

theorem OMA.solution : OMA.R_oeis_a373860_R1.H1 := A373860.permutation
