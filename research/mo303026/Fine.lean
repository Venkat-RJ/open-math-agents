import Small

namespace CairoColour

noncomputable def address (z : ℂ) : ℤ×ℤ :=
  ((cover z).choose, (cover z).choose_spec.choose)

theorem address_near (z : ℂ) : ‖z-center (address z).1 (address z).2‖ ≤ 17/2 :=
  (cover z).choose_spec.choose_spec

noncomputable def palette (z : ℂ) : Fin 7 := color (address z).1 (address z).2

/-- A monochromatic tile can move either point away from its chosen anchor
by as much as 3/8 in these units. The forbidden distance is 18. -/
theorem robust (a b x y : ℂ) (hx : ‖x-a‖ ≤ 3/8) (hy : ‖y-b‖ ≤ 3/8)
    (hc : palette a=palette b) : ‖x-y‖ ≠ 18 := by
  let ca := center (address a).1 (address a).2
  let cb := center (address b).1 (address b).2
  have ha' : ‖x-ca‖ ≤ 71/8 := by
    have near := address_near a
    calc
      _ ≤ ‖x-a‖ + ‖a-ca‖ := norm_sub_le_norm_sub_add_norm_sub x a ca
      _ ≤ _ := by dsimp [ca]; linarith
  have hb' : ‖y-cb‖ ≤ 71/8 := by
    have near := address_near b
    calc
      _ ≤ ‖y-b‖ + ‖b-cb‖ := norm_sub_le_norm_sub_add_norm_sub y b cb
      _ ≤ _ := by dsimp [cb]; linarith
  intro same
  by_cases hp : address a=address b
  · have eq : ca=cb := by dsimp [ca,cb]; rw [hp]
    have tri := norm_sub_le_norm_sub_add_norm_sub x ca y
    rw [eq,norm_sub_rev cb y] at tri; rw [eq] at ha'; linarith
  · have dist : 36 ≤ ‖ca-cb‖ := separated hc (by simpa using hp)
    have t1 := norm_sub_le_norm_sub_add_norm_sub ca x cb
    have t2 := norm_sub_le_norm_sub_add_norm_sub x y cb
    rw [norm_sub_rev ca x] at t1
    linarith

/-- Applies to any family of tiles of radius at most 1/48 around its anchors,
including boundary points. One unit in the plane is 18 lattice units. -/
theorem fine_tiling {ι : Type*} (tiles : ι → Set ℂ) (anchor : ι → ℂ)
    (radius : ∀ i, ∀ x∈tiles i, ‖x-anchor i‖ ≤ 1/48) :
    ∃ colors : ι → Fin 7, ∀ i j, colors i=colors j → ∀ x∈tiles i, ∀ y∈tiles j, ‖x-y‖ ≠ 1 := by
  refine ⟨fun i => palette (18*anchor i),?_⟩
  intro i j c x hx y hy same
  have scale (a b : ℂ) : ‖18*a-18*b‖=18*‖a-b‖ := by rw [←mul_sub,norm_mul]; norm_num
  apply robust (18*anchor i) (18*anchor j) (18*x) (18*y) _ _ c
  · rw [scale,same]; norm_num
  · rw [scale]; linarith [radius i x hx]
  · rw [scale]; linarith [radius j y hy]

#print axioms robust
#print axioms fine_tiling
end CairoColour
