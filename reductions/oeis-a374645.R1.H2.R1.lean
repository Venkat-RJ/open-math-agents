import OMAReductions.R_oeis_a374645_R1

/-!
Each missing integer greater than one has an earlier term connecting a prime that
divides it to a prime that does not. A sufficiently large power of the second prime
would allow the missing integer to be chosen. This reduces surjectivity to prime powers.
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

private def candidates (l : List ℕ) : Set ℕ := {n | 1 ≤ n ∧ n ∉ l ∧ Ok l n}

private noncomputable def chosen (n : ℕ) : ℕ := sInf (candidates (tab n))

private theorem chosen_mem (n : ℕ) : chosen n ∈ candidates (tab n) :=
  Nat.sInf_mem (candidates_nonempty (tab n) (tab_good n).1)

private theorem tab_succ_chosen (n : ℕ) : tab (n+1) = tab n ++ [chosen n] := rfl

private theorem tab_mem_mono {j k m : ℕ} (hjk : j ≤ k) (hm : m ∈ tab j) :
    m ∈ tab k := by
  induction k, hjk using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    rw [tab_succ_chosen]
    exact List.mem_append.mpr (Or.inl ih)

private theorem chosen_self_mem (n : ℕ) : chosen n ∈ tab (n+1) := by
  simp [tab_succ_chosen]

private theorem chosen_injective : Function.Injective chosen := by
  intro i j h
  rcases lt_trichotomy i j with hij | heq | hji
  · have hm := tab_mem_mono (Nat.succ_le_of_lt hij) (chosen_self_mem i)
    exact False.elim ((chosen_mem j).2.1 (h ▸ hm))
  · exact heq
  · have hm := tab_mem_mono (Nat.succ_le_of_lt hji) (chosen_self_mem j)
    exact False.elim ((chosen_mem i).2.1 (h.symm ▸ hm))

private theorem eventually_chosen_gt (M : ℕ) : ∃ B : ℕ, ∀ n ≥ B, M < chosen n := by
  have hfin : (chosen ⁻¹' Set.Iic M).Finite :=
    (Set.finite_Iic M).preimage chosen_injective.injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B+1, fun n hn => ?_⟩
  by_contra! hh
  have hb := hB (show n ∈ chosen ⁻¹' Set.Iic M from hh)
  omega

private theorem last_succ (n : ℕ) : (tab (n+1)).getLastD 0 = chosen n := by
  rw [tab_succ_chosen, List.getLastD_concat]

private theorem member_before_last {i n t : ℕ} (h : i < n) (hm : t ∈ tab i) :
    t ∈ (tab n).dropLast := by
  cases n with
  | zero => omega
  | succ n =>
    rw [tab_succ_chosen, List.dropLast_append_cons]
    simpa using tab_mem_mono (Nat.le_of_lt_succ h) hm

private theorem index_of_mem (N m : ℕ) (hm : m ∈ tab N) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have heq : (tab i).getD i 0 = (tab N).getD i 0 := by
    rcases le_total i N with h | h
    · exact (tab_getD_stable h (by rw [tab_length]; omega)).symm
    · exact tab_getD_stable h hi
  refine ⟨i + 1, by omega, ?_⟩
  change (tab i).getD i 0 = m
  rw [heq, List.getD_eq_getElem _ _ hi]
  exact he

end GreedyCoprimeSequence

namespace OMA.R_oeis_a374645_R1_H2_R1

open OMA.S_oeis_a374645
open GreedyCoprimeSequence

/-- A past term connects a prime factor of `m` to a prime outside `m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ N t p q : ℕ, t ∈ tab N ∧ p.Prime ∧ q.Prime ∧
    p ∣ m ∧ p ∣ t ∧ q ∣ t ∧ ¬q ∣ m

/-- Every positive power of every prime occurs. -/
def H2 : Prop :=
  ∀ q k : ℕ, q.Prime → 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = q ^ k

/-- Any sufficiently large prime power from the bridge makes a missing `m` admissible. -/
theorem main : H1 → H2 → OMA.R_oeis_a374645_R1.H2 := by
  intro hbridge hpowers m hm
  by_cases h₁ : m = 1
  · subst m
    exact ⟨1, le_rfl, rfl⟩
  by_contra hmiss
  obtain ⟨N, t, p, q, ht, hp, hq, hpm, hpt, hqt, hqm⟩ := hbridge m (by omega)
  obtain ⟨C, hC⟩ := eventually_chosen_gt m
  let K := max (N + 1) C
  let k := (tab K).sum + 1
  let x := q ^ k
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hxbound : (tab K).sum < x := calc
    (tab K).sum ≤ k := Nat.le_succ _
    _ < 2 ^ k := Nat.lt_two_pow_self
    _ ≤ x := Nat.pow_le_pow_left hq.two_le k
  obtain ⟨j, _, hj⟩ := hpowers q k hq hk
  have hprefix : ∃ J : ℕ, x ∈ tab J := by
    refine ⟨j - 1, ?_⟩
    have hlen : j - 1 < (tab (j - 1)).length := by rw [tab_length]; omega
    change (tab (j - 1)).getD (j - 1) 0 = x at hj
    rw [List.getD_eq_getElem _ _ hlen] at hj
    exact List.mem_iff_getElem.mpr ⟨j - 1, hlen, hj⟩
  let J := Nat.find hprefix
  have hJ : x ∈ tab J := Nat.find_spec hprefix
  have hK : K < J := by
    by_contra! h
    exact hxbound.not_ge (List.le_sum_of_mem (tab_mem_mono h hJ))
  have hJpos : J ≠ 0 := by omega
  have hlast : (tab J).getLastD 0 = x := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hJpos
    have hnew := hJ
    rw [hi, tab_succ_chosen] at hnew
    rcases List.mem_append.mp hnew with hbefore | hnew
    · have hle : J ≤ i := Nat.find_min' hprefix hbefore
      omega
    · rw [hi, last_succ]
      exact (List.mem_singleton.mp hnew).symm
  have hbefore : N < J := by
    have hn : N + 1 ≤ K := le_max_left _ _
    omega
  have hCJ : C ≤ J := (le_max_right _ _).trans hK.le
  have hqdiv : q ∣ x := dvd_pow_self q (by omega : k ≠ 0)
  have hxpos : 0 < x := pow_pos hq.pos k
  have hpos : 0 < m := by omega
  have hallowed : m ∈ candidates (tab J) := by
    refine ⟨hm, fun hmj => hmiss (index_of_mem J m hmj), ?_, t,
      member_before_last hbefore ht, ?_, gcd_gt_one_of_prime_dvd hp hpm hpt hpos⟩
    · rw [hlast]
      exact (hq.coprime_pow_of_not_dvd hqm).symm
    · rw [hlast, Nat.gcd_comm]
      exact gcd_gt_one_of_prime_dvd hq hqdiv hqt hxpos
  exact (hC J hCJ).not_ge (Nat.sInf_le hallowed)

end OMA.R_oeis_a374645_R1_H2_R1
