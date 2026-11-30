import OMAStatements.S_mo_244593
import Mathlib

/-!
# Random polyominoes containing two-by-two squares

Source: https://mathoverflow.net/questions/244593/random-polyominoes-containing-2-times2-squares
Credit: @Venkat-RJ

A shape consists of edge-connected cells of the square lattice. The uniform
sample uses translations as equivalences and retains separate orientations.
The lexicographically least occupied cell is placed at the origin. The area
parameter k for fixed, sample, frequency and mean represents k+1 cells.
A hole is a bounded four-neighbor component of vacant cells.

This exact finite interpretation supplies the mean and positive frequencies
for every area, both with and without holes. Grow starts at a filled square
and adds one adjacent cell per step. Frequency counts shapes with exactly t
full two-by-two squares. Its support is identical in the two samples.
Comparing their limiting means is a separate asymptotic question.
-/

open Finset

namespace OMA.S_mo_244593.Verification

def near (p q : Cell) : Prop := q-p ∈ steps

theorem neighbors_spec (p q : Cell) : q ∈ neighbors p ↔ near p q := by
  constructor
  · rintro h
    obtain ⟨d,hd,rfl⟩ := mem_image.1 h
    simpa [near] using hd
  · intro h
    exact mem_image.2 ⟨q-p,h,sub_add_cancel _ _⟩

theorem near_symm {p q : Cell} (h : near p q) : near q p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [near,steps,Prod.mk_sub_mk,mem_insert,mem_singleton,Prod.mk.injEq] at *
  omega

def Connected (A : Shape) : Prop :=
  ∀ T : Shape, T ⊂ A → T.Nonempty → ∃ p ∈ T, ∃ q ∈ A, q ∉ T ∧ near p q

theorem singleton_connected (p : Cell) : Connected {p} := by
  intro T hs ⟨q,hq⟩
  have he : q=p := mem_singleton.1 (hs.subset hq)
  subst q
  exact (hs.not_ge (singleton_subset_iff.2 hq)).elim

theorem insert_connected {A : Shape} (hA : Connected A) {p q : Cell}
    (hp : p ∈ A) (he : near p q) : Connected (insert q A) := by
  intro T hT hne
  by_cases ha : A ⊆ T
  · have hq : q ∉ T := fun h => hT.not_ge (insert_subset h ha)
    exact ⟨p,ha hp,q,mem_insert_self _ _,hq,he⟩
  · have ht : T ∩ A ⊂ A := by
      apply (inter_subset_right).ssubset_of_ne
      intro eq
      exact ha (by rw [←eq]; exact inter_subset_left)
    by_cases hi : (T ∩ A).Nonempty
    · obtain ⟨a,ha',b,hb,hn,hnear⟩ := hA _ ht hi
      exact ⟨a,(mem_inter.1 ha').1,b,mem_insert_of_mem hb,
        fun h => hn (mem_inter.2 ⟨h,hb⟩),hnear⟩
    · obtain ⟨x,hx⟩ := hne
      rcases mem_insert.1 (hT.subset hx) with rfl | hxa
      · exact ⟨x,hx,p,mem_insert_of_mem hp,fun h => hi ⟨p,mem_inter.2 ⟨h,hp⟩⟩,near_symm he⟩
      · exact (hi ⟨x,mem_inter.2 ⟨hx,hxa⟩⟩).elim

theorem frontier_spec {q : Cell} {A : Shape} :
    q ∈ frontier A ↔ q ∉ A ∧ ∃ p ∈ A, near p q := by
  simp [frontier,neighbors_spec,and_comm]

theorem grow_spec {k : ℕ} {S A : Shape} (hS : Connected S) (hs : S.Nonempty) :
    A ∈ grow k S ↔ S ⊆ A ∧ Connected A ∧ A.card = S.card+k := by
  induction k generalizing S with
  | zero =>
    simp only [grow,mem_singleton,add_zero]
    constructor
    · rintro rfl; exact ⟨Subset.rfl,hS,rfl⟩
    · rintro ⟨h,_,hc⟩; exact (eq_of_subset_of_card_le h hc.le).symm
  | succ k ih =>
    simp only [grow,mem_biUnion]
    constructor
    · rintro ⟨q,hq,hgrow⟩
      obtain ⟨hout,p,hp,hedge⟩ := frontier_spec.1 hq
      obtain ⟨hin,hconn,hcard⟩ := (ih (insert_connected hS hp hedge) (insert_nonempty q S)).1 hgrow
      exact ⟨(subset_insert _ _).trans hin,hconn,by rw [card_insert_of_notMem hout] at hcard; omega⟩
    · rintro ⟨hin,hconn,hcard⟩
      have hproper : S ⊂ A := hin.ssubset_of_ne (by intro he; rw [he] at hcard; omega)
      obtain ⟨p,hp,q,hq,hout,hedge⟩ := hconn S hproper hs
      refine ⟨q,frontier_spec.2 ⟨hout,p,hp,hedge⟩,
        (ih (insert_connected hS hp hedge) (insert_nonempty q S)).2 ⟨insert_subset hq hin,hconn,?_⟩⟩
      rw [card_insert_of_notMem hout]; omega

theorem shift_spec {d p : Cell} {A : Shape} : p ∈ shift d A ↔ p-d ∈ A := by
  constructor
  · intro h; obtain ⟨a,ha,rfl⟩ := mem_image.1 h; simpa using ha
  · intro h; exact mem_image.2 ⟨p-d,h,sub_add_cancel _ _⟩

@[simp] theorem shift_card (d : Cell) (A : Shape) : (shift d A).card = A.card :=
  card_image_of_injective _ (add_left_injective d)

@[simp] theorem shift_add (d e : Cell) (A : Shape) : shift d (shift e A) = shift (e+d) A := by
  ext p
  simp only [shift_spec]
  rw [show p-d-e = p-(e+d) by abel]

@[simp] theorem shift_zero (A : Shape) : shift 0 A = A := by simp [shift]

theorem connected_shift (d : Cell) {A : Shape} (hc : Connected A) : Connected (shift d A) := by
  intro T hT ht
  have hin : shift (-d) T ⊆ A := by
    intro p hp
    have hp' := hT.subset (shift_spec.1 hp)
    exact (by simpa using shift_spec.1 hp')
  have hprop : shift (-d) T ⊂ A := hin.ssubset_of_ne (by
    intro he
    have h := congrArg (shift d) he
    exact hT.ne (by simpa using h))
  obtain ⟨u,hu⟩ := ht
  have hne : (shift (-d) T).Nonempty := ⟨u+(-d),mem_image.2 ⟨u,hu,rfl⟩⟩
  obtain ⟨a,ha,b,hb,hout,he⟩ := hc _ hprop hne
  refine ⟨a+d,by simpa using shift_spec.1 ha,b+d,mem_image.2 ⟨b,hb,rfl⟩,?_,?_⟩
  · intro hh; exact hout (shift_spec.2 (by simpa using hh))
  · simpa [near] using he

theorem rooted_spec {k : ℕ} {A : Shape} :
    A ∈ rooted k ↔ 0 ∈ A ∧ Connected A ∧ A.card = k+1 := by
  simpa [rooted,add_comm] using (grow_spec (A:=A) (k:=k) (singleton_connected 0) (singleton_nonempty 0))

theorem exists_root {A : Shape} (hne : A.Nonempty) : ∃ p ∈ A, Canonical (shift (-p) A) := by
  let L := A.image (fun p => (toLex p : ℤ ×ₗ ℤ))
  have hL : L.Nonempty := hne.image _
  obtain ⟨p,hp,he⟩ := mem_image.1 (L.min'_mem hL)
  refine ⟨p,hp,shift_spec.2 (by simpa using hp),?_⟩
  intro q hq
  have hq' : q+p ∈ A := by simpa using shift_spec.1 hq
  have hle := L.min'_le (toLex (q+p)) (mem_image.2 ⟨q+p,hq',rfl⟩)
  rw [←he] at hle
  change (toLex p : ℤ ×ₗ ℤ) ≤ toLex q + toLex p at hle
  simpa using hle

theorem canonical_unique {A B : Shape} {d : Cell} (ca : Canonical A) (cb : Canonical B)
    (he : shift d A = B) : d = 0 ∧ A = B := by
  have hd : d ∈ B := he ▸ shift_spec.2 (by simpa using ca.1)
  have hneg : -d ∈ A := by
    have hz : 0 ∈ shift d A := he.symm ▸ cb.1
    simpa using shift_spec.1 hz
  have h₁ := cb.2 d hd
  have h₂ := ca.2 (-d) hneg
  change 0 ≤ -(toLex d : ℤ ×ₗ ℤ) at h₂
  have hz : (toLex d : ℤ ×ₗ ℤ) = 0 := le_antisymm (neg_nonneg.mp h₂) h₁
  have hz' : d=0 := congrArg ofLex hz
  exact ⟨hz',by simpa [hz'] using he⟩

theorem anchor_shift {p d : Cell} {P A : Shape} :
    p ∈ anchors P (shift d A) ↔ p-d ∈ anchors P A := by
  simp only [anchors,mem_filter,shift_spec,and_congr_right_iff]
  intro _
  constructor
  · intro h q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hq
    have hv := shift_spec.1 (h (mem_image.2 ⟨u,hu,rfl⟩))
    convert hv using 1; abel
  · intro h q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hq
    apply shift_spec.2
    have hv := h (mem_image.2 ⟨u,hu,rfl⟩)
    convert hv using 1; abel

theorem anchors_translate (P A : Shape) (d : Cell) :
    anchors P (shift d A) = shift d (anchors P A) := by
  ext p
  rw [anchor_shift,shift_spec]

def copies (D : Finset Shape) (P : Shape) :=
  D.biUnion (fun A => (anchors P A).image (fun p => shift (-p) A))

theorem reroot_inj {A B : Shape} {p q : Cell} (ca : Canonical A) (cb : Canonical B)
    (he : shift (-p) A = shift (-q) B) : p=q ∧ A=B := by
  have hh := congrArg (shift q) he
  have he' : shift (-p+q) A = B := by simpa only [shift_add,neg_add_cancel,shift_zero] using hh
  obtain ⟨hz,ha⟩ := canonical_unique ca cb he'
  exact ⟨by simpa using (neg_add_eq_zero.mp hz),ha⟩

theorem copies_card {D : Finset Shape} {P : Shape} (hc : ∀ A∈D, Canonical A) :
    (copies D P).card = ∑ A ∈ D, (anchors P A).card := by
  unfold copies
  rw [card_biUnion]
  · apply sum_congr rfl
    intro A ha
    apply card_image_of_injective
    exact fun p q hh => (reroot_inj (hc A ha) (hc A ha) hh).1
  · intro A ha B hb hne
    apply disjoint_left.2
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_image.1 hx
    obtain ⟨q,_,eq⟩ := mem_image.1 hy
    exact hne (reroot_inj (hc A ha) (hc B hb) eq.symm).2

theorem marked_seed {P : Shape} (hP : Connected P) (hz : (0:Cell) ∈ P)
    (k : ℕ) (H : Shape → Prop) [DecidablePred H]
    (stable : ∀ d A, H (shift d A) ↔ H A) :
    ((grow k P).filter H).card =
      ∑ A ∈ (fixed (P.card+k-1)).filter H, (anchors P A).card := by
  have hpos : 0 < P.card := card_pos.2 ⟨0,hz⟩
  have hn : P.card+k-1+1 = P.card+k := by omega
  suffices eq : (grow k P).filter H = copies ((fixed (P.card+k-1)).filter H) P by
    rw [eq]
    exact copies_card (fun A ha => (mem_filter.1 (mem_filter.1 ha).1).2)
  ext X
  simp only [mem_filter,grow_spec hP ⟨0,hz⟩,copies,mem_biUnion,fixed,rooted_spec,hn]
  constructor
  · rintro ⟨⟨hpx,hcx,hcard⟩,hh⟩
    obtain ⟨p,hp,ca⟩ := exists_root ⟨0,hpx hz⟩
    let A := shift (-p) X
    refine ⟨A,⟨⟨⟨ca.1,connected_shift _ hcx,by simpa [A] using hcard⟩,ca⟩,(stable _ _).2 hh⟩,?_⟩
    apply mem_image.2
    refine ⟨-p,?_,by simp [A]⟩
    apply anchor_shift.2
    simp only [sub_self,anchors,mem_filter,shift_zero]
    exact ⟨hpx hz,hpx⟩
  · rintro ⟨A,⟨⟨⟨_,hc,hcard⟩,_⟩,hh⟩,himg⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.1 himg
    obtain ⟨_,hpx⟩ := mem_filter.1 hp
    refine ⟨⟨?_,connected_shift _ hc,by simpa using hcard⟩,(stable _ _).2 hh⟩
    intro q hq
    apply shift_spec.2
    simpa using hpx (mem_image.2 ⟨q,hq,rfl⟩)

theorem square_connected : Connected square := by
  have hc := singleton_connected ((0,0):Cell)
  have h1 : Connected ({(0,1),(0,0)} : Shape) :=
    insert_connected hc (p:=(0,0)) (by decide) (by unfold near; decide)
  have h2 : Connected ({(1,0),(0,1),(0,0)} : Shape) :=
    insert_connected h1 (p:=(0,0)) (by decide) (by unfold near; decide)
  exact insert_connected h2 (p:=(1,0)) (by decide) (by unfold near; decide)

theorem square_marked (k : ℕ) (H : Shape → Prop) [DecidablePred H]
    (stable : ∀ d A, H (shift d A) ↔ H A) :
    ((grow k square).filter H).card =
      ∑ A ∈ (fixed (k+3)).filter H, (anchors square A).card := by
  have h := marked_seed square_connected (by decide : (0:Cell) ∈ square) k H stable
  have hs : square.card=4 := by decide
  simpa only [hs,show 4+k-1=k+3 by omega] using h

def sealed (A T : Shape) : Prop := ∀ p∈T, neighbors p ⊆ T ∪ A

def HasHole (A : Shape) : Prop :=
  ∃ T : Shape, T.Nonempty ∧ Disjoint T A ∧ sealed A T

theorem hole_shift_one {A : Shape} (d : Cell) (h : HasHole A) : HasHole (shift d A) := by
  obtain ⟨T,⟨p,hp⟩,hdis,hclosed⟩ := h
  refine ⟨shift d T,⟨p+d,mem_image.2 ⟨p,hp,rfl⟩⟩,?_,?_⟩
  · apply disjoint_left.2
    intro x hx hx'
    exact disjoint_left.1 hdis (shift_spec.1 hx) (shift_spec.1 hx')
  · intro x hx y hy
    have hnear := neighbors_spec x y |>.1 hy
    have hn : y-d ∈ neighbors (x-d) := (neighbors_spec _ _).2 (by simpa [near] using hnear)
    rcases mem_union.1 (hclosed _ (shift_spec.1 hx) hn) with ht | ha
    · exact mem_union_left _ (shift_spec.2 ht)
    · exact mem_union_right _ (shift_spec.2 ha)

theorem hole_shift (A : Shape) (d : Cell) : HasHole (shift d A) ↔ HasHole A :=
  ⟨fun h => by simpa using hole_shift_one (-d) h, hole_shift_one d⟩

theorem abs_bound {A : Shape} {p : Cell} (hp : p ∈ A) :
    -(radius A : ℤ) ≤ p.1 ∧ p.1 ≤ radius A ∧ -(radius A : ℤ) ≤ p.2 ∧ p.2 ≤ radius A := by
  have h : p.1.natAbs+p.2.natAbs ≤ radius A := le_sup (f:=fun q : Cell => q.1.natAbs+q.2.natAbs) hp
  have h₁ := Int.natAbs_of_nonneg (a:=p.1)
  have h₂ := Int.natAbs_of_nonneg (a:=p.2)
  have h₃ := Int.natAbs_of_nonneg (a:= -p.1)
  have h₄ := Int.natAbs_of_nonneg (a:= -p.2)
  simp only [Int.natAbs_neg] at h₃ h₄
  omega

theorem in_range {x : ℤ} {r : ℕ} : x ∈ axisRange r ↔ -(r:ℤ) ≤ x ∧ x ≤ r := by
  constructor
  · intro h; obtain ⟨k,hk,rfl⟩ := mem_image.1 h; simp [mem_range] at hk; omega
  · rintro ⟨hlo,hhi⟩
    apply mem_image.2
    exact ⟨(x+r).toNat,mem_range.2 (by omega),by omega⟩

theorem trap_extreme {T A : Shape} (h : sealed A T) {p : Cell} (hp : p∈T)
    (g : Cell → ℤ) (v : Cell) (step : v∈steps) (inc : ∀ t, g (t+v)=g t+1)
    (bound : ∀ a∈A, g a ≤ radius A) : g p < radius A := by
  obtain ⟨t,ht,high⟩ := T.exists_max_image g ⟨p,hp⟩
  have hv : t+v ∈ neighbors t := (neighbors_spec _ _).2 (by simpa [near] using step)
  rcases mem_union.1 (h _ ht hv) with hin|hin
  · have hx := high _ hin; rw [inc] at hx; omega
  · have hx := bound _ hin; rw [inc] at hx; have := high _ hp; omega

theorem trap_inside {T A : Shape} (h : sealed A T) : T ⊆ box A := by
  intro p hp
  have east := trap_extreme h hp Prod.fst (1,0) (by decide) (by intro; rfl) (fun a ha => (abs_bound ha).2.1)
  have west := trap_extreme h hp (fun a => -a.1) (-1,0) (by decide)
    (by intro t; change -(t.1 + -1) = -t.1+1; omega) (fun a ha => by have := (abs_bound ha).1; omega)
  have north := trap_extreme h hp Prod.snd (0,1) (by decide) (by intro; rfl) (fun a ha => (abs_bound ha).2.2.2)
  have south := trap_extreme h hp (fun a => -a.2) (0,-1) (by decide)
    (by intro t; change -(t.2 + -1) = -t.2+1; omega) (fun a ha => by have := (abs_bound ha).2.2.1; omega)
  simp only [box,mem_product,in_range]
  change -p.1 < _ at west
  change -p.2 < _ at south
  omega

theorem interior_spec (A T : Shape) :
    interior A T ⊆ T ∧ sealed A (interior A T) ∧
    ∀ U ⊆ T, sealed A U → U ⊆ interior A T := by
  rw [interior]
  split
  next he =>
    refine ⟨Subset.rfl,?_,fun _ h _ => h⟩
    intro p hp
    exact (mem_filter.1 (he.symm ▸ hp : p ∈ peel A T)).2
  next h =>
    obtain ⟨hin,hseal,hmax⟩ := interior_spec A (peel A T)
    refine ⟨hin.trans (filter_subset _ _),hseal,?_⟩
    intro U hut hu
    apply hmax U _ hu
    intro p hp
    exact mem_filter.2 ⟨hut hp, (hu p hp).trans (Finset.union_subset_union hut Subset.rfl)⟩
termination_by T.card
decreasing_by
  apply card_lt_card ((filter_subset _ _).ssubset_of_ne _)
  assumption

theorem holeFree_iff (A : Shape) : holeFree A = true ↔ ¬HasHole A := by
  have ⟨hin,hseal,hmax⟩ := interior_spec A (box A \ A)
  simp only [holeFree,beq_iff_eq]
  constructor
  · rintro he ⟨T,⟨t,ht⟩,hd,hs⟩
    have hh := hmax T (fun p hp => mem_sdiff.2 ⟨trap_inside hs hp,disjoint_left.1 hd hp⟩) hs ht
    simp [he] at hh
  · intro nh
    by_contra he
    apply nh
    exact ⟨_,nonempty_iff_ne_empty.2 he,disjoint_left.2 (fun _ hx => (mem_sdiff.1 (hin hx)).2),hseal⟩

theorem holeFree_shift (d : Cell) (A : Shape) : holeFree (shift d A) = true ↔ holeFree A = true := by
  simp only [holeFree_iff,hole_shift]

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

theorem sample_stable (d : Cell) (A : Shape) (b : Bool) :
    (!b || holeFree (shift d A)) = true ↔ (!b || holeFree A) = true := by
  cases b <;> simp [holeFree_shift]

theorem small_mean (k : ℕ) (hk : k<3) (b : Bool) : mean k b=0 := by
  have z (A : Shape) (ha : A∈sample k b) : (anchors square A).card=0 := by
    have hn := (rooted_spec.1 (mem_filter.1 (mem_filter.1 ha).1).1).2.2
    apply card_eq_zero.2
    apply eq_empty_iff_forall_notMem.2
    intro p hp
    have hi := card_le_card (mem_filter.1 hp).2
    rw [shift_card,show square.card=4 by decide,hn] at hi
    omega
  have hz : (∑ A ∈ sample k b, ((anchors square A).card : ℚ)) = 0 :=
    sum_eq_zero (fun A ha => by simp [z A ha])
  simp [mean,hz]

theorem exact_mean (k : ℕ) (b : Bool) :
    mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ) := by
  have h := square_marked k (fun A => (!b || holeFree A) = true) (fun d A => sample_stable d A b)
  unfold mean
  congr 1
  exact_mod_cast h.symm

theorem frequency_marked (k t : ℕ) (b : Bool) :
    frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card := by
  let H (A : Shape) := (anchors square A).card=t ∧ (!b || holeFree A)=true
  have hstable d A : H (shift d A) ↔ H A := by
    unfold H; rw [anchors_translate,shift_card,sample_stable]
  have hh := square_marked k H hstable
  have hsum : (∑ A ∈ (fixed (k+3)).filter H, (anchors square A).card) =
      frequency (k+3) t b * t :=
    sum_const_nat (fun A ha => (mem_filter.1 ha).2.1)
  rw [←hsum,←hh]
  congr 1
  ext p
  simp only [H,squareSeed,mem_filter]
  tauto

theorem numeric_bound {n t : ℕ} {A : Shape} (hc : Connected A) (hne : A.Nonempty)
    (hn : A.card=n) (ht : (anchors square A).card=t) :
    t<n ∧ 4*n ≤ (n+1-t)^2 := by
  let w := (A.image Prod.fst).card
  let h := (A.image Prod.snd).card
  have hw : 0<w := card_pos.2 (hne.image _)
  have hh : 0<h := card_pos.2 (hne.image _)
  have hB := block_bound A hc hne
  have hC := box_capacity A
  rw [hn,ht] at hB
  change t+w+h≤n+1 at hB
  rw [hn] at hC
  change n≤w*h at hC
  have hsum : w+h≤n+1-t := by omega
  have hsq : 4*(w*h) ≤ (w+h)^2 := by
    rcases le_total w h with hw|hh
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hw
      rw [hd]; nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
      rw [hd]; nlinarith
  exact ⟨by omega,(Nat.mul_le_mul_left 4 hC).trans (hsq.trans (Nat.pow_le_pow_left hsum 2))⟩

theorem attain {n t : ℕ} (ht : t<n) (sq : 4*n ≤ (n+1-t)^2) :
    ∃ A : Shape, Connected A ∧ A.Nonempty ∧ holeFree A=true ∧ A.card=n ∧
      (anchors square A).card=t := by
  let s := n+1-t
  let w := s/2
  let h := s-w
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hw : 0<w := by dsimp [w]; omega
  have hh : 0<h := by dsimp [w,h]; omega
  have he : w+h-1+t = n := by dsimp [w,h,s]; omega
  have hcap : n ≤ w*h := by
    change 4*n ≤ s^2 at sq
    rcases Nat.mod_two_eq_zero_or_one s with hmod|hmod
    · have hs' : s=2*w := by dsimp [w]; omega
      have hh' : h=w := by dsimp [h]; omega
      rw [hs'] at sq; rw [hh']; nlinarith
    · have hs' : s=2*w+1 := by dsimp [w]; omega
      have hh' : h=w+1 := by dsimp [h]; omega
      rw [hs'] at sq; rw [hh']; nlinarith
  simpa [he] using ferrers_witness (t:=t) hw hh (he ▸ hcap)

theorem support (k t : ℕ) (b : Bool) :
    0 < frequency k t b ↔ t<k+1 ∧ 4*(k+1) ≤ (k+2-t)^2 := by
  rw [frequency,card_pos]
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨hf,ht,_⟩ := mem_filter.1 hA
    obtain ⟨hz,hc,hn⟩ := rooted_spec.1 (mem_filter.1 hf).1
    exact numeric_bound hc ⟨0,hz⟩ hn ht
  · rintro ⟨ht,hsq⟩
    obtain ⟨A,hc,hne,hfree,hn,hq⟩ := attain ht hsq
    obtain ⟨p,hp,ca⟩ := exists_root hne
    refine ⟨shift (-p) A,mem_filter.2 ⟨mem_filter.2 ⟨rooted_spec.2 ⟨ca.1,connected_shift _ hc,
      by simpa using hn⟩,ca⟩,?_,?_⟩⟩
    · simpa only [anchors_translate,shift_card] using hq
    · cases b <;> simp [holeFree_shift,hfree]

end OMA.S_mo_244593.Verification

theorem OMA.solution : type_of% @OMA.S_mo_244593.main := by
  exact ⟨fun k b hk => OMA.S_mo_244593.Verification.small_mean k hk b,
    OMA.S_mo_244593.Verification.exact_mean, OMA.S_mo_244593.Verification.frequency_marked, OMA.S_mo_244593.Verification.support⟩
