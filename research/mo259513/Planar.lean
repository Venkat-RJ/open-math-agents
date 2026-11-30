import Mathlib

namespace PolyLattice.Plane

abbrev Point := ℤ × ℤ

def edge (P : Point → Prop) (a b : Point) : Prop := P a ∧ P b ∧
  ((a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1)) ∨
   (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2)))

abbrev walk (P : Point → Prop) (a b : Point) := Relation.ReflTransGen (edge P) a b

def rowIntervals (P : Point → Prop) : Prop := ∀ y l r x : ℤ,
  P (l,y) → P (r,y) → l ≤ x → x ≤ r → P (x,y)

def bridge (P : Point → Prop) (y : ℤ) : Prop := ∃ x, P (x,y) ∧ P (x,y+1)

theorem reverse {P a b} (h : walk P a b) : walk P b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨u,v,t⟩ := e
    apply Relation.ReflTransGen.head _ ih
    refine ⟨v,u,?_⟩
    rcases t with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨h.symm,k.symm⟩
    · exact Or.inr ⟨h.symm,k.symm⟩

theorem across_row {P} (hP : rowIntervals P) (y l r : ℤ) (hl : P (l,y)) (hr : P (r,y)) :
    walk P (l,y) (r,y) := by
  have forward (a b : ℤ) (ha : P (a,y)) (hb : P (b,y)) (hab : a ≤ b) :
      walk P (a,y) (b,y) := by
    have aux (x : ℤ) (hax : a ≤ x) : x ≤ b → walk P (a,y) (x,y) := by
      induction x,hax using Int.leInduction with
      | base => intro _; exact .refl
      | succ x hx ih =>
        intro hxb
        have px := hP y a b x ha hb hx (by omega)
        have py := hP y a b (x+1) ha hb (by omega) hxb
        exact (ih (by omega)).tail ⟨px,py,Or.inl ⟨rfl,Or.inl rfl⟩⟩
    exact aux b hab le_rfl
  rcases le_total l r with h|h
  · exact forward l r hl hr h
  · exact reverse (forward r l hr hl h)

theorem walk_crosses {P a b} (w : walk P a b) (y : ℤ) (lo : a.2 ≤ y) (hi : y < b.2) :
    bridge P y := by
  by_contra gap
  have stay {p q : Point} (e : edge P p q) (hp : p.2 ≤ y) : q.2 ≤ y := by
    by_contra hq
    obtain ⟨pp,pq,h⟩ := e
    rcases h with h|⟨hx,hy⟩
    · omega
    obtain ⟨px,py⟩ := p
    obtain ⟨qx,qy⟩ := q
    dsimp at *
    have ey : py=y := by omega
    have ey' : qy=y+1 := by omega
    subst qx; subst py; subst qy
    exact gap ⟨px,pp,pq⟩
  have endlo : b.2 ≤ y := by
    clear hi gap
    induction w with
    | refl => exact lo
    | tail _ e ih => exact stay e ih
  omega

theorem criterion (P : Point → Prop) (hP : rowIntervals P) :
    (∀ a, P a → ∀ b, P b → walk P a b) ↔
    ∀ a, P a → ∀ b, P b → ∀ y : ℤ, a.2 ≤ y → y < b.2 → bridge P y := by
  constructor
  · intro all a ha b hb y hl hu
    exact walk_crosses (all a ha b hb) y hl hu
  · intro all a ha b hb
    have forward (p q : Point) (hp : P p) (hq : P q) (hlev : p.2 ≤ q.2) : walk P p q := by
      have aux (y : ℤ) (hy : p.2 ≤ y) :
          y ≤ q.2 → ∀ x, P (x,y) → walk P p (x,y) := by
        induction y,hy using Int.leInduction with
        | base =>
          intro _ x hx
          exact across_row hP _ _ _ hp hx
        | succ y hy ih =>
          intro hq' x hx
          obtain ⟨z,hz,hz'⟩ := all p hp q hq y hy (by omega)
          have reached := ih (by omega) z hz
          have vert : edge P (z,y) (z,y+1) := ⟨hz,hz',Or.inr ⟨rfl,Or.inl rfl⟩⟩
          exact (reached.tail vert).trans (across_row hP _ _ _ hz' hx)
      exact aux q.2 hlev le_rfl q.1 hq
    rcases le_total a.2 b.2 with h|h
    · exact forward a b ha hb h
    · exact reverse (forward b a hb ha h)

/-- An integer-scaled planar facet, including its boundary. -/
structure Facet where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def points (F : Finset Facet) (p : Point) : Prop :=
  ∀ f ∈ F, f.a * p.1 + f.b * p.2 ≤ f.c

theorem polygon_rows (F : Finset Facet) : rowIntervals (points F) := by
  intro y l r x hl hr hxl hxr f hf
  have h1 := hl f hf
  have h2 := hr f hf
  dsimp at h1 h2 ⊢
  rcases le_total 0 f.a with h|h
  · linarith [mul_le_mul_of_nonneg_left hxr h]
  · linarith [mul_le_mul_of_nonpos_left hxl h]

/-- The inequality a bridge at height y must satisfy for this facet. -/
def bridgeLevel (f : Facet) (y : ℤ) : ℤ := f.c - f.b*y - max f.b 0

theorem shared_row_point (F : Finset Facet) (y x : ℤ) :
    (points F (x,y) ∧ points F (x,y+1)) ↔ ∀ f ∈ F, f.a*x ≤ bridgeLevel f y := by
  constructor
  · rintro ⟨h0,h1⟩ f hf
    have ha := h0 f hf
    have hb := h1 f hf
    dsimp at ha hb
    unfold bridgeLevel
    rcases le_total f.b 0 with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · intro all
    constructor <;> intro f hf <;> have h := all f hf <;>
      dsimp only [Prod.fst,Prod.snd] <;> unfold bridgeLevel at h <;>
      have h1 := le_max_left f.b 0 <;> have h2 := le_max_right f.b 0 <;> linarith

/-- Each nonvertical constraint cuts the integer x-axis at an integer endpoint. -/
def low (f : Facet) (y : ℤ) : ℤ := -((bridgeLevel f y) / (-f.a))

def high (f : Facet) (y : ℤ) : ℤ := bridgeLevel f y / f.a

theorem low_iff (f : Facet) (y x : ℤ) (ha : f.a < 0) :
    low f y ≤ x ↔ f.a*x ≤ bridgeLevel f y := by
  have hp : 0 < -f.a := by omega
  calc
    low f y ≤ x ↔ -x ≤ bridgeLevel f y / (-f.a) := by unfold low; omega
    _ ↔ _ := by rw [Int.le_ediv_iff_mul_le hp]; ring_nf

theorem high_iff (f : Facet) (y x : ℤ) (ha : 0 < f.a) :
    x ≤ high f y ↔ f.a*x ≤ bridgeLevel f y := by
  rw [high,Int.le_ediv_iff_mul_le ha,mul_comm]

theorem int_separator {ι : Type} (L U : Finset ι) (f g : ι → ℤ)
    (h : ∀ l ∈ L, ∀ u ∈ U, f l ≤ g u) :
    ∃ t, (∀ l ∈ L, f l ≤ t) ∧ ∀ u ∈ U, t ≤ g u := by
  classical
  by_cases hL : L.Nonempty
  · obtain ⟨a,ha,maxa⟩ := L.exists_max_image f hL
    exact ⟨f a,maxa,h a ha⟩
  by_cases hU : U.Nonempty
  · obtain ⟨a,ha,mina⟩ := U.exists_min_image g hU
    exact ⟨g a,by simp [Finset.not_nonempty_iff_eq_empty.mp hL],mina⟩
  exact ⟨0,by simp [Finset.not_nonempty_iff_eq_empty.mp hL],
    by simp [Finset.not_nonempty_iff_eq_empty.mp hU]⟩

/-- A missing bridge has a certificate using either one horizontal facet or two opposing facets
and an integer z. The latter exclude all integers at and below z, or at and above z+1. -/
theorem missing_bridge (F : Finset Facet) (y : ℤ) :
    ¬ bridge (points F) y ↔
    (∃ f ∈ F, f.a = 0 ∧ bridgeLevel f y < 0) ∨
    ∃ l ∈ F, ∃ u ∈ F, l.a < 0 ∧ 0 < u.a ∧
      ∃ z : ℤ, bridgeLevel l y < l.a*z ∧ bridgeLevel u y < u.a*(z+1) := by
  classical
  constructor
  · intro absent
    by_contra no
    push Not at no
    let L := F.filter fun f => f.a < 0
    let U := F.filter fun f => 0 < f.a
    have agree : ∀ l ∈ L, ∀ u ∈ U, low l y ≤ high u y := by
      intro l hl u hu
      obtain ⟨hlF,hlneg⟩ := Finset.mem_filter.mp hl
      obtain ⟨huF,hupos⟩ := Finset.mem_filter.mp hu
      by_contra hbad
      let z := high u y
      have loFail : ¬ l.a*z ≤ bridgeLevel l y := fun h => hbad ((low_iff _ _ _ hlneg).mpr h)
      have upFail : ¬ u.a*(z+1) ≤ bridgeLevel u y := fun h => (by
        have := (high_iff _ _ _ hupos).mpr h
        dsimp [z] at this
        omega)
      exact upFail (no.2 l hlF u huF hlneg hupos z (lt_of_not_ge loFail))
    obtain ⟨x,hL,hU⟩ := int_separator L U (fun l => low l y) (fun u => high u y) agree
    apply absent
    refine ⟨x,(shared_row_point F y x).mpr ?_⟩
    intro f hf
    rcases lt_trichotomy f.a 0 with hn|hz|hp
    · exact (low_iff _ _ _ hn).mp (hL f (Finset.mem_filter.mpr ⟨hf,hn⟩))
    · simpa [hz] using no.1 f hf hz
    · exact (high_iff _ _ _ hp).mp (hU f (Finset.mem_filter.mpr ⟨hf,hp⟩))
  · rintro (⟨f,hf,hz,hh⟩|⟨l,hl,u,hu,hn,hp,z,hz1,hz2⟩) ⟨x,h0,h1⟩
    · have h := (shared_row_point F y x).mp ⟨h0,h1⟩ f hf
      simp [hz] at h
      omega
    · have h := (shared_row_point F y x).mp ⟨h0,h1⟩
      rcases le_or_gt x z with hb|hb
      · have := mul_le_mul_of_nonpos_left hb hn.le
        linarith [h l hl]
      · have := mul_le_mul_of_nonneg_left (show z+1 ≤ x by omega) hp.le
        linarith [h u hu]

theorem polygon_criterion (F : Finset Facet) :
    (∀ a, points F a → ∀ b, points F b → walk (points F) a b) ↔
    ∀ a, points F a → ∀ b, points F b → ∀ y : ℤ, a.2 ≤ y → y < b.2 → bridge (points F) y :=
  criterion _ (polygon_rows F)

#print axioms polygon_criterion
#print axioms missing_bridge

#print axioms criterion

end PolyLattice.Plane
