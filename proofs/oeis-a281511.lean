import OMAStatements.S_oeis_a281511

open OMA.S_oeis_a281511

/-- The offsets 1 and 2 would require three consecutive ones.
The greedy rule forbids the third one by using offset 1 twice. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281511.main) := by
  intro claim
  obtain ⟨n, first, second, third⟩ := claim 1 1 2 (by decide) (by decide) (by decide)
  have len (j : ℕ) : (pre j).length = j := by induction j <;> simp_all [pre]
  have last (j : ℕ) (t : List ℕ) : (pre j ++ a j :: t).getD j 0 = a j := by
    rw [List.getD_append_right _ _ _ _ (by simp [len]), len]
    simp
  have one : (pre (n+2)).getD n 0 = 1 := by
    change ((pre n ++ [a n]) ++ [a (n+1)]).getD n 0 = 1
    simpa only [List.append_assoc, List.singleton_append, last] using first
  have two : (pre (n+2)).getD (n+1) 0 = 1 := (last (n+1) []).trans second
  have member {s : Set ℕ} (hs : sInf s = 1) : 1 ∈ s := by
    rw [← hs]
    exact Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (fun he => by simp [he] at hs))
  exact (member third).2 ⟨n, 1, 1, le_rfl, le_rfl, (len _).symm, one, two, two⟩
