import Holes

namespace Blocks
open Finset

abbrev right : Cell := (1,0)
abbrev up : Cell := (0,1)
def links (d : Cell) (A : Shape) := A.filter (fun p => p+d∈A)

theorem links_bound (A : Shape) (v : Cell) (key score : Cell → ℤ)
    (same : ∀ p, key (p+v)=key p) (inc : ∀ p, score (p+v)=score p+1) :
    (links v A).card + (A.image key).card ≤ A.card := by
  have hh : A.image key ⊆ (A \ links v A).image key := by
    rintro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.1 hk
    let F := A.filter (fun b => key b = key a)
    have hne : F.Nonempty := ⟨a,mem_filter.2 ⟨ha,rfl⟩⟩
    obtain ⟨t,ht,high⟩ := F.exists_max_image score hne
    obtain ⟨hta,htk⟩ := mem_filter.1 ht
    have hnext : t+v ∉ A := by
      intro h
      have hh := high (t+v) (mem_filter.2 ⟨h,(same t).trans htk⟩)
      rw [inc] at hh; omega
    exact mem_image.2 ⟨t,mem_sdiff.2 ⟨hta,by simp [links,hnext]⟩,htk⟩
  have h₁ := (card_le_card hh).trans card_image_le
  have h₂ := card_sdiff_add_card_eq_card (filter_subset (fun p => p+v∈A) A)
  change (A \ links v A).card + (links v A).card = A.card at h₂
  omega

theorem anchor_links (A : Shape) : anchors square A = links right (links up A) := by
  ext ⟨x,y⟩
  simp only [anchors,square,links,mem_filter,shift,image_insert,image_singleton,
    insert_subset_iff,singleton_subset_iff,Prod.mk_add_mk,add_zero,zero_add,add_comm]
  tauto

/-- Every occupied row below the top has an upward adjacency to the next row. -/
theorem row_crossing (A : Shape) (hc : Connected A) (hA : A.Nonempty) :
    (A.image Prod.snd).card ≤ ((links up A).image Prod.snd).card+1 := by
  obtain ⟨m,hm,hmax⟩ := A.exists_max_image Prod.snd hA
  have hm' : m.2 ∈ A.image Prod.snd := mem_image.2 ⟨m,hm,rfl⟩
  have hs : (A.image Prod.snd).erase m.2 ⊆ (links up A).image Prod.snd := by
    intro y hy
    obtain ⟨hne,hrow⟩ := mem_erase.1 hy
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hrow
    have hlt : p.2 < m.2 := lt_of_le_of_ne (hmax _ hp) hne
    let T := A.filter (fun a => a.2 ≤ p.2)
    have hT : T ⊂ A := (filter_subset _ _).ssubset_of_ne (by
      intro eq; have hh : m ∈ T := by change m ∈ A.filter _; rw [eq]; exact hm
      exact (not_le_of_gt hlt) (mem_filter.1 hh).2)
    obtain ⟨a,ha,b,hb,hout,hedge⟩ := hc T hT ⟨p,mem_filter.2 ⟨hp,le_rfl⟩⟩
    obtain ⟨ha',hay⟩ := mem_filter.1 ha
    have hby : p.2 < b.2 := lt_of_not_ge (fun h => hout (mem_filter.2 ⟨hb,h⟩))
    obtain ⟨x,z⟩ := a
    obtain ⟨u,v⟩ := b
    simp only [near,steps,Prod.mk_sub_mk,mem_insert,mem_singleton,Prod.mk.injEq] at hedge
    have hq : (x,z)+up = (u,v) := by ext <;> dsimp <;> omega
    exact mem_image.2 ⟨(x,z),mem_filter.2 ⟨ha',hq ▸ hb⟩,by dsimp at *; omega⟩
  have hh := card_le_card hs
  rw [card_erase_of_mem hm'] at hh; omega

theorem block_bound (A : Shape) (hc : Connected A) (hA : A.Nonempty) :
    (anchors square A).card + (A.image Prod.fst).card + (A.image Prod.snd).card ≤ A.card+1 := by
  have hv := links_bound A up Prod.fst Prod.snd (by intro p; simp) (by intro; rfl)
  have hh := links_bound (links up A) right Prod.snd Prod.fst (by intro p; simp) (by intro; rfl)
  have hr := row_crossing A hc hA
  rw [anchor_links]; omega

theorem box_capacity (A : Shape) : A.card ≤ (A.image Prod.fst).card * (A.image Prod.snd).card := by
  rw [←card_product]
  apply card_le_card
  intro p hp
  exact mem_product.2 ⟨mem_image.2 ⟨p,hp,rfl⟩,mem_image.2 ⟨p,hp,rfl⟩⟩

#print axioms block_bound
#print axioms box_capacity
end Blocks
