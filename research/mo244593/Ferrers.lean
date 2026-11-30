import Bounds

namespace Blocks
open Finset

def positive (p : Cell) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2
def Below (q p : Cell) : Prop := positive q ∧ q.1≤p.1 ∧ q.2≤p.2
def Lower (A : Shape) : Prop := ∀ p∈A, ∀ q, Below q p → q∈A

noncomputable def rect (w h : ℕ) : Shape := Ico (0:ℤ) w ×ˢ Ico (0:ℤ) h
noncomputable def hook (w h : ℕ) : Shape := (rect w h).filter (fun p => p.1=0 ∨ p.2=0)

theorem in_rect {p : Cell} {w h : ℕ} :
    p∈ rect w h ↔ (0≤p.1 ∧ p.1<w) ∧ (0≤p.2 ∧ p.2<h) := by
  simp [rect]

theorem rect_lower (w h : ℕ) : Lower (rect w h) := by
  intro p hp q hq
  have := in_rect.1 hp
  apply in_rect.2
  unfold Below positive at hq; omega

theorem hook_lower (w h : ℕ) : Lower (hook w h) := by
  intro p hp q hq
  obtain ⟨hr,ha⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨rect_lower w h p hr q hq,by unfold Below positive at hq; omega⟩

theorem rect_card (w h : ℕ) : (rect w h).card = w*h := by simp [rect,Int.card_Ico]

theorem hook_card {w h : ℕ} (hw : 0<w) (hh : 0<h) : (hook w h).card = w+h-1 := by
  let tail := ({0}:Finset ℤ) ×ˢ Ico (1:ℤ) h
  have hu : hook w h = rect w 1 ∪ tail := by
    ext ⟨x,y⟩
    simp only [hook,mem_filter,in_rect,mem_union,tail,mem_product,mem_singleton,mem_Ico,Nat.cast_one]
    omega
  have hd : Disjoint (rect w 1) tail := by
    apply disjoint_left.2
    rintro ⟨x,y⟩ ha hb
    have := (in_rect.1 ha).2.2
    have h1 : 1 ≤ y := (mem_Ico.1 (mem_product.1 hb).2).1
    omega
  rw [hu,card_union_of_disjoint hd,rect_card]
  simp [tail,Int.card_Ico]; omega

theorem fill_hook {w h t : ℕ} (cap : (hook w h).card+t ≤ w*h) :
    ∃ A : Shape, hook w h ⊆ A ∧ A ⊆ rect w h ∧ Lower A ∧ A.card = (hook w h).card+t := by
  induction t with
  | zero => exact ⟨_,Subset.rfl,filter_subset _ _,hook_lower _ _,by omega⟩
  | succ t ih =>
    obtain ⟨S,hs,hr,hl,hcard⟩ := ih (by omega)
    have hstrict : S ⊂ rect w h := hr.ssubset_of_ne (by
      intro eq; rw [eq,rect_card] at hcard; omega)
    have hdiff : (rect w h \ S).Nonempty := sdiff_nonempty.mpr hstrict.not_ge
    obtain ⟨p,hp,low⟩ := (rect w h \ S).exists_min_image (fun z => z.1+z.2) hdiff
    obtain ⟨hpR,hpS⟩ := mem_sdiff.1 hp
    refine ⟨insert p S,hs.trans (subset_insert _ _),insert_subset hpR hr,?_,?_⟩
    · intro a ha b hb
      rcases mem_insert.1 ha with rfl | h
      · by_cases hbs : b∈S
        · exact mem_insert_of_mem hbs
        · have hbr := rect_lower _ _ _ hpR b hb
          have hle := low _ (mem_sdiff.2 ⟨hbr,hbs⟩)
          exact mem_insert.2 (Or.inl (Prod.ext (by unfold Below at hb; omega)
            (by unfold Below at hb; omega)))
      · exact mem_insert_of_mem (hl _ h _ hb)
    · rw [card_insert_of_notMem hpS,hcard]; omega

theorem touches_lower {S T : Shape} (hl : Lower S) (pos : ∀p∈S, positive p)
    (hst : T ⊆ S) (ht : T.Nonempty) (hz : (0:Cell) ∉ T) :
    ∃ p∈T, ∃ q∈S, q∉T ∧ near p q := by
  obtain ⟨p,hp,low⟩ := T.exists_min_image (fun z => z.1+z.2) ht
  obtain ⟨x,y⟩ := p
  have hpS := hst hp
  obtain ⟨hx,hy⟩ := pos _ hpS
  have hnon : (x,y) ≠ (0:Cell) := fun eq => hz (eq ▸ hp)
  change 0≤x at hx
  change 0≤y at hy
  obtain hxpos | hx0 := hx.lt_or_eq
  · refine ⟨_,hp,(x-1,y),hl _ hpS _ ⟨⟨by dsimp; omega,hy⟩,by dsimp; omega,le_rfl⟩,?_,?_⟩
    · intro h; have hh := low _ h; dsimp at hh; omega
    · simp [near,steps,Prod.mk_sub_mk]
  · have hypos : 0<y := by
      by_contra h; apply hnon; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    refine ⟨_,hp,(x,y-1),hl _ hpS _ ⟨⟨hx,by dsimp; omega⟩,le_rfl,by dsimp; omega⟩,?_,?_⟩
    · intro h; have hh := low _ h; dsimp at hh; omega
    · simp [near,steps,Prod.mk_sub_mk]

theorem lower_connected {S : Shape} (hl : Lower S) (pos : ∀p∈S, positive p) : Connected S := by
  intro T ht hn
  by_cases h : (0:Cell) ∉ T
  · exact touches_lower hl pos ht.subset hn h
  · have hdiff := sdiff_nonempty.mpr ht.not_ge
    obtain ⟨a,ha,b,hb,hbt,hnear⟩ :=
      touches_lower hl pos (sdiff_subset : S\T ⊆ S) hdiff (by simp_all)
    exact ⟨b,by by_contra hh; exact hbt (mem_sdiff.2 ⟨hb,hh⟩),
      a,(mem_sdiff.1 ha).1,(mem_sdiff.1 ha).2,near_symm hnear⟩

theorem lower_holeFree {S : Shape} (hl : Lower S) (pos : ∀p∈S, positive p) : holeFree S = true := by
  rw [holeFree_iff]
  rintro ⟨T,⟨p,hp⟩,hd,hclosed⟩
  let R := T.filter (fun q => q.2 = p.2)
  have hpr : p ∈ R := mem_filter.2 ⟨hp,rfl⟩
  have hR : R.Nonempty := ⟨p,hpr⟩
  obtain ⟨l,hlr,low⟩ := R.exists_min_image Prod.fst hR
  obtain ⟨r,hrr,high⟩ := R.exists_max_image Prod.fst hR
  have take (a : Cell) (ha : a ∈ R) (d : ℤ) (st : (d,0)∈steps)
      (outside : a+(d,0) ∉ R) : a+(d,0) ∈ S := by
    have he : a+(d,0) ∈ neighbors a := (neighbors_spec _ _).2 (by simpa [near] using st)
    rcases mem_union.1 (hclosed _ (mem_filter.1 ha).1 he) with ht|hs
    · exact (outside (mem_filter.2 ⟨ht,by simpa using (mem_filter.1 ha).2⟩)).elim
    · exact hs
  have hleft := take l hlr (-1) (by decide) (by
    intro h; have := low _ h; change l.1 ≤ l.1 + -1 at this; omega)
  have hright := take r hrr 1 (by decide) (by
    intro h; have := high _ h; change r.1+1 ≤ r.1 at this; omega)
  have hlow := low _ hpr
  have hhigh := high _ hpr
  have ⟨hx,hy⟩ := pos _ hleft
  have hly := (mem_filter.1 hlr).2
  have hry := (mem_filter.1 hrr).2
  apply disjoint_left.1 hd hp (hl _ hright p _)
  dsimp [Below,positive] at *
  omega

theorem lower_blocks {A : Shape} {w h : ℕ} (hr : A ⊆ rect w h) (hl : Lower A) :
    shift (1,1) (anchors square A) = A \ hook w h := by
  ext ⟨x,y⟩
  rw [shift_spec]
  change ((x-1,y-1):Cell) ∈ anchors square A ↔ _
  have member (p : Cell) : p∈anchors square A ↔ p∈A ∧ (p+right)∈A ∧ (p+up)∈A ∧ (p+(1,1))∈A := by
    obtain ⟨a,b⟩ := p
    simp only [anchors,square,mem_filter,shift,image_insert,image_singleton,
      insert_subset_iff,singleton_subset_iff,Prod.mk_add_mk,add_zero,add_comm]
    tauto
  rw [member]
  simp only [mem_sdiff,hook,mem_filter,Prod.mk_add_mk,add_zero,sub_add_cancel]
  constructor
  · rintro ⟨ha,_,_,hxy⟩
    have hh := in_rect.1 (hr ha)
    exact ⟨hxy,by rintro ⟨_,eq⟩; dsimp at *; omega⟩
  · rintro ⟨ha,hn⟩
    have hb := in_rect.1 (hr ha)
    have hne : ¬(x=0 ∨ y=0) := fun he => hn ⟨hr ha,he⟩
    refine ⟨hl _ ha _ ?_,hl _ ha _ ?_,hl _ ha _ ?_,ha⟩ <;> dsimp [Below,positive] at * <;> omega

theorem ferrers_witness {w h t : ℕ} (hw : 0<w) (hh : 0<h) (cap : w+h-1+t≤w*h) :
    ∃ A : Shape, Connected A ∧ A.Nonempty ∧ holeFree A=true ∧
      A.card=w+h-1+t ∧ (anchors square A).card=t := by
  obtain ⟨A,hhk,hr,hl,hcard⟩ := fill_hook (w:=w) (h:=h) (t:=t) (by simpa [hook_card hw hh] using cap)
  have hpos (p) (hp : p∈A) : positive p := ⟨(in_rect.1 (hr hp)).1.1,(in_rect.1 (hr hp)).2.1⟩
  have hz : (0:Cell) ∈ hook w h := mem_filter.2 ⟨in_rect.2 (by change (0≤(0:ℤ) ∧ 0<(w:ℤ)) ∧ (0≤(0:ℤ) ∧ 0<(h:ℤ)); omega),Or.inl rfl⟩
  have hdiff := card_sdiff_add_card_eq_card hhk
  rw [← lower_blocks hr hl,shift_card] at hdiff
  exact ⟨A,lower_connected hl hpos,⟨0,hhk hz⟩,lower_holeFree hl hpos,by rwa [hook_card hw hh] at hcard,by omega⟩

#print axioms lower_blocks
#print axioms ferrers_witness
end Blocks
