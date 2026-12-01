import OMAReductions.R_oeis_a374645_R1

/-!
# The greedy sequence A374645 has no repeated terms

The append rule always has a witness. A previous term links the last value to a
prime which does not divide it. Sufficiently large powers of this prime are unused
and admissible. The previous term witnessing the new choice still links the new
last value to a prime of the old last value, so the invariant persists.
-/

namespace GreedyCoprimeSequence

open OMA.S_oeis_a374645

private def HasSuccessor (l : List ℕ) : Prop :=
  ∃ t ∈ l.dropLast, ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ ¬ p ∣ l.getLastD 0 ∧
    1 < Nat.gcd t (l.getLastD 0)

private theorem gcd_gt_one_of_prime_dvd {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hx0 : 0 < x) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx0) (Nat.dvd_gcd hx hy))

private theorem hasSuccessor_initial : HasSuccessor [1,6,2] :=
  ⟨6,by decide,3,by decide,by decide,by decide,by decide⟩

private theorem candidates_nonempty (l : List ℕ) (hl : HasSuccessor l) :
    {n : ℕ | 1 ≤ n ∧ n ∉ l ∧ Ok l n}.Nonempty := by
  obtain ⟨t,ht,p,hp,hpt,hpn,htg⟩ := hl
  let k := l.sum + 1
  have hk : k ≠ 0 := by simp [k]
  have hmpos : 0 < p^k := pow_pos hp.pos _
  have hsum : l.sum < p^k := by
    calc
      l.sum ≤ k := Nat.le_succ _
      _ < 2^k := Nat.lt_two_pow_self
      _ ≤ p^k := Nat.pow_le_pow_left hp.two_le k
  refine ⟨p^k,hmpos,fun hmem ↦ hsum.not_ge (List.le_sum_of_mem hmem),?_⟩
  exact ⟨hp.coprime_pow_of_not_dvd hpn,t,ht,htg,
    gcd_gt_one_of_prime_dvd hp (dvd_pow_self p hk) hpt hmpos⟩

private theorem hasSuccessor_append {l : List ℕ} {m : ℕ} (hm : Ok l m) :
    HasSuccessor (l ++ [m]) := by
  obtain ⟨hCop,t,ht,htl,htm⟩ := hm
  obtain ⟨p,hp,hpG⟩ := Nat.exists_prime_and_dvd htl.ne'
  have hpt := hpG.trans (Nat.gcd_dvd_left t (l.getLastD 0))
  have hpl := hpG.trans (Nat.gcd_dvd_right t (l.getLastD 0))
  have hpm : ¬ p ∣ m := by
    intro hpd
    have hd := Nat.dvd_gcd hpl hpd
    rw [hCop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hmem : t ∈ (l ++ [m]).dropLast := by
    simpa [List.dropLast_append_cons] using List.mem_of_mem_dropLast ht
  refine ⟨t,hmem,p,hp,hpt,?_⟩
  rw [List.getLastD_concat]
  exact ⟨hpm,by simpa [Nat.gcd_comm] using htm⟩

private theorem tab_good (n : ℕ) : HasSuccessor (tab n) ∧ (tab n).Nodup := by
  induction n with
  | zero => exact ⟨hasSuccessor_initial,by decide⟩
  | succ n ih =>
    let m := sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m}
    have hm : 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m :=
      Nat.sInf_mem (candidates_nonempty (tab n) ih.1)
    change HasSuccessor (tab n ++ [m]) ∧ (tab n ++ [m]).Nodup
    refine ⟨hasSuccessor_append hm.2.2,List.nodup_append.mpr ⟨ih.2,by simp,?_⟩⟩
    intro u hu v hv
    have he : v = m := by simpa using hv
    subst v
    exact fun eq ↦ hm.2.1 (eq ▸ hu)

private theorem tab_length (n : ℕ) : (tab n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tab, List.length_append, ih]
    simp

private theorem tab_getD_stable {k m n : ℕ} (hmn : m ≤ n) (hk : k < (tab m).length) :
    (tab n).getD k 0 = (tab m).getD k 0 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hk' : k < (tab n).length := by
      rw [tab_length] at hk ⊢
      omega
    rw [tab, List.getD_append _ _ _ _ hk', ih]

/-- All positive indices can be compared inside one duplicate-free finite prefix. -/
theorem term_injective : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j := by
  intro i j hi hj he
  let n := max i j
  have hL (k : ℕ) : k-1 < (tab (k-1)).length := by rw [tab_length]; omega
  have hiN : i-1 ≤ n := by dsimp [n]; omega
  have hjN : j-1 ≤ n := by dsimp [n]; omega
  have hiL : i-1 < (tab n).length := by rw [tab_length]; omega
  have hjL : j-1 < (tab n).length := by rw [tab_length]; omega
  have he' : (tab n).getD (i-1) 0 = (tab n).getD (j-1) 0 := by
    rw [tab_getD_stable hiN (hL i),tab_getD_stable hjN (hL j)]
    exact he
  rw [List.getD_eq_getElem _ _ hiL,List.getD_eq_getElem _ _ hjL] at he'
  have he'' := (tab_good n).2.getElem_inj_iff.mp he'
  omega

end GreedyCoprimeSequence

theorem OMA.solution : OMA.R_oeis_a374645_R1.H1 := GreedyCoprimeSequence.term_injective
