import OMAStatements.S_mo_427999

/-! The ten-point configuration is from PR 60855. The list records only
the zero-sum triples needed to rule out a two-colouring. -/
private def point : Fin 10 → Fin 2 → ZMod 5 :=
  ![![0,1], ![0,2], ![1,4], ![2,0], ![2,2], ![2,3], ![4,0], ![4,2], ![4,3], ![4,4]]

private def triples : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0,1,1),(0,2,6),(1,2,9),(2,5,5),(3,6,6),(3,7,8),(4,6,8),(4,9,9),(5,6,7),(5,8,9)]

private theorem zero_sum :
    triples.all (fun (i,j,k) => decide (point i + point j + point k = 0)) = true := by
  decide +kernel

private theorem monochrome : ∀ c : Fin 10 → Bool,
    triples.any (fun (i,j,k) => c i == c j && c j == c k) = true := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427999.main) := by
  intro h
  let A := Finset.univ.image point
  have no_opposites : ∀ i j : Fin 10, point i ≠ -point j := by decide +kernel
  have disjoint : ∀ x ∈ A, -x ∉ A := by
    intro x hx hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn
    exact no_opposites j i hj
  obtain ⟨B, _, good⟩ := h 2 A disjoint
  have mem (i) : point i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨⟨i,j,k⟩, he, hc⟩ := List.any_eq_true.mp (monochrome (fun t => decide (point t ∈ B)))
  have hs := of_decide_eq_true (List.all_eq_true.mp zero_sum _ he)
  have hm := good _ (mem i) _ (mem j) _ (mem k) hs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hc
  tauto
