import Mathlib

/-! # The sharp nearest-neighbor threshold for implicit minimum spanning trees
Source: https://mathoverflow.net/questions/334613
Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/
namespace NearestMST
open Finset

/-- At each vertex, choose k distinct other vertices of smallest weight.
Equal weights may be resolved independently at different vertices. -/
def Nearest {V W : Type*} [LE W] (w : V → V → W) (k : ℕ) (N : V → Finset V) : Prop :=
  ∀ x, x ∉ N x ∧ (N x).card = k ∧
    ∀ y ∈ N x, ∀ z, z ≠ x → z ∉ N x → w x y ≤ w x z

def Kept {V : Type*} (N : V → Finset V) (x y : V) : Prop := y ∈ N x ∨ x ∈ N y

/-- Every edge crossing a vertex cut has a retained crossing edge of no larger weight. -/
def CutDominates {V W : Type*} [LE W] (w : V → V → W) (N : V → Finset V) : Prop :=
  ∀ (S : Finset V) (x y : V), x ∈ S → y ∉ S →
    ∃ a ∈ S, ∃ b ∉ S, Kept N a b ∧ w a b ≤ w x y

private theorem hit_small {V W : Type*} [DecidableEq V] [Preorder W]
    {w : V → V → W} {k : ℕ} {N : V → Finset V} (hn : Nearest w k N)
    {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hs : S.card ≤ k) :
    ∃ b ∉ S, b ∈ N x ∧ w x b ≤ w x y := by
  classical
  by_cases h : y ∈ N x
  · exact ⟨y,hy,h,le_rfl⟩
  have he : ¬ N x ⊆ S.erase x := by
    intro he
    have hh := Finset.card_le_card he
    rw [(hn x).2.1, Finset.card_erase_of_mem hx] at hh
    have := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  obtain ⟨b,hb,hnS⟩ := Finset.not_subset.mp he
  have hbx : b ≠ x := fun q => (hn x).1 (q ▸ hb)
  have hbs : b ∉ S := fun q => hnS (Finset.mem_erase.mpr ⟨hbx,q⟩)
  exact ⟨b,hbs,hb,(hn x).2.2 b hb y (fun q => hy (q ▸ hx)) h⟩

theorem cut_upper {V W : Type*} [Fintype V] [DecidableEq V] [Preorder W]
    {w : V → V → W} (symm : ∀ a b, w a b = w b a) {N : V → Finset V}
    {k : ℕ} (hn : Nearest w k N) (hk : Fintype.card V / 2 ≤ k) : CutDominates w N := by
  intro S x y hx hy
  by_cases hs : S.card ≤ k
  · obtain ⟨b,hb,hk,hw⟩ := hit_small hn hx hy hs
    exact ⟨x,hx,b,hb,Or.inl hk,hw⟩
  have hcomp : Sᶜ.card ≤ k := by
    have h := Finset.card_compl_add_card S
    omega
  obtain ⟨b,hb,hby,hw⟩ := hit_small hn (Finset.mem_compl.mpr hy)
    (Finset.notMem_compl.mpr hx) hcomp
  exact ⟨b,by simpa using hb,y,hy,Or.inr hby,by simpa only [symm y b, symm y x] using hw⟩

/-- Coordinates of an edge in this finite set may be listed in either order. -/
def Closed {V : Type*} (E : Finset (V × V)) (P : V → Prop) :=
  ∀ x y, (x,y) ∈ E → (P x ↔ P y)

def Linked {V : Type*} (E : Finset (V × V)) (x y : V) :=
  ∀ P, Closed E P → (P x ↔ P y)

def Spans {V : Type*} (E : Finset (V × V)) := ∀ x y, Linked E x y

/-- Weight of a finite set of undirected edges as stored with arbitrary orientations. -/
noncomputable def cost {V : Type*} (w : V → V → ℝ) (E : Finset (V × V)) :=
  ∑ e ∈ E, w e.1 e.2

private theorem link_refl {V : Type*} (E : Finset (V × V)) (x : V) : Linked E x x :=
  fun _ _ => Iff.rfl

private theorem link_symm {V : Type*} {E : Finset (V × V)} {x y : V} (h : Linked E x y) : Linked E y x :=
  fun p hp => (h p hp).symm

private theorem link_trans {V : Type*} {E : Finset (V × V)} {x y z : V}
    (h : Linked E x y) (g : Linked E y z) : Linked E x z := fun p hp => (h p hp).trans (g p hp)

private theorem link_edge {V : Type*} {E : Finset (V × V)} {x y : V} (h : (x,y) ∈ E) : Linked E x y :=
  fun _ hp => hp x y h

private theorem close_restore {V : Type*} [DecidableEq V] {E : Finset (V × V)} {u v : V} {P : V → Prop}
    (h : Closed (E.erase (u,v)) P) (huv : P u ↔ P v) : Closed E P := by
  intro a b hab
  by_cases he : (a,b) = (u,v)
  · cases he
    exact huv
  · exact h a b (Finset.mem_erase.mpr ⟨he,hab⟩)

/-- Removing one edge from a connected graph leaves at most two connected components. -/
private theorem two_components {V : Type*} [DecidableEq V] {E : Finset (V × V)}
    (hc : Spans E) (u v z : V) :
    Linked (E.erase (u,v)) u z ∨ Linked (E.erase (u,v)) v z := by
  let A := E.erase (u,v)
  let P t := Linked A u t ∨ Linked A v t
  have hh : Closed A P := by
    intro a b hab
    have hr := link_edge hab
    constructor
    · rintro (h|h)
      exacts [Or.inl (link_trans h hr),Or.inr (link_trans h hr)]
    · rintro (h|h)
      exacts [Or.inl (link_trans h (link_symm hr)),Or.inr (link_trans h (link_symm hr))]
  have hu : P u := Or.inl (link_refl A u)
  have hv : P v := Or.inr (link_refl A v)
  exact (hc u z P (close_restore hh ⟨fun _ => hv,fun _ => hu⟩)).mp hu

/-- An exchange version of the cut criterion. Starting from any connected edge
set, one may retain connectivity without increasing either cost or edge count. -/
theorem repair {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (nonneg : ∀ x y, 0 ≤ w x y) (N : V → Finset V) (dom : CutDominates w N)
    (E : Finset (V × V)) (hc : Spans E) :
    ∃ F : Finset (V × V), Spans F ∧ cost w F ≤ cost w E ∧ F.card ≤ E.card ∧
      ∀ e ∈ F, Kept N e.1 e.2 := by
  classical
  let bad (e : V × V) := ¬ Kept N e.1 e.2
  generalize hm : (E.filter bad).card = m
  induction m using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases h0 : ∀ e ∈ E, Kept N e.1 e.2
    · exact ⟨E,hc,le_rfl,le_rfl,h0⟩
    push Not at h0
    obtain ⟨⟨u,v⟩,he,hbad⟩ := h0
    let A := E.erase (u,v)
    have hA : (A.filter bad).card < m := by
      have hh : (u,v) ∈ E.filter bad := Finset.mem_filter.mpr ⟨he,hbad⟩
      rw [← hm]
      change (((E.erase (u,v)).filter bad).card < _)
      rw [Finset.filter_erase]
      exact Finset.card_erase_lt_of_mem hh
    have hcost : cost w A + w u v = cost w E := by
      exact Finset.sum_erase_add E (fun e => w e.1 e.2) he
    have hcard : A.card + 1 = E.card := Finset.card_erase_add_one he
    by_cases huv : Linked A u v
    · have hca : Spans A := fun x y P hp => hc x y P (close_restore hp (huv P hp))
      obtain ⟨F,c,p,n,k⟩ := ih _ hA A hca rfl
      exact ⟨F,c,by linarith [nonneg u v],by omega,k⟩
    let S := Finset.univ.filter (Linked A u)
    have hx : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,link_refl A u⟩
    have hy : v ∉ S := fun hv => huv (Finset.mem_filter.mp hv).2
    obtain ⟨a,ha,b,hb,keep,weight⟩ := dom S u v hx hy
    have hua : Linked A u a := (Finset.mem_filter.mp ha).2
    have hvb : Linked A v b := (two_components hc u v b).resolve_left
      (fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hnew : (a,b) ∉ A := fun h => huv (link_trans (link_trans hua (link_edge h)) (link_symm hvb))
    let B := insert (a,b) A
    have hcb : Spans B := by
      intro x y P hp
      have cp : Closed A P := fun i j hij => hp i j (Finset.mem_insert_of_mem hij)
      have ab : P a ↔ P b := hp a b (Finset.mem_insert_self _ _)
      exact hc x y P (close_restore cp (((hua P cp).trans ab).trans (hvb P cp).symm))
    have hB : (B.filter bad).card < m := by
      simpa [B,Finset.filter_insert,bad,keep] using hA
    obtain ⟨F,c,p,n,k⟩ := ih _ hB B hcb rfl
    have hxw : cost w B = w a b + cost w A := Finset.sum_insert hnew
    have hxn : B.card = A.card + 1 := Finset.card_insert_of_notMem hnew
    exact ⟨F,c,by linarith,by omega,k⟩


def graph {V : Type*} (E : Finset (V × V)) : SimpleGraph V := SimpleGraph.fromRel (fun x y => (x,y) ∈ E)

/-- The connectedness predicate above agrees with ordinary graph reachability. -/
theorem linked_iff_reachable {V : Type*} {E : Finset (V × V)} {x y : V} :
    Linked E x y ↔ (graph E).Reachable x y := by
  constructor
  · intro h
    apply (h (fun z => (graph E).Reachable x z) ?_).mp (SimpleGraph.Reachable.refl _)
    intro u v he
    by_cases hh : u = v
    · subst v; rfl
    have ha : (graph E).Adj u v := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hh,Or.inl he⟩
    exact ⟨fun q => q.trans ha.reachable,fun q => q.trans ha.symm.reachable⟩
  · rintro ⟨p⟩ P hp
    induction p with
    | nil => rfl
    | cons a _ ih =>
      obtain ⟨_, ha|ha⟩ := (SimpleGraph.fromRel_adj _ _ _).mp a
      · exact (hp _ _ ha).trans ih
      · exact (hp _ _ ha).symm.trans ih

private theorem link_mono {V : Type*} {E F : Finset (V × V)} (h : E ⊆ F) {x y : V}
    (hl : Linked E x y) : Linked F x y := fun P hp => hl P (fun i j hij => hp i j (h hij))

/-- A Prim trace records only the chosen edges and the vertices already visited. -/
inductive Prim {V : Type*} [DecidableEq V] (w : V → V → ℝ) (root : V) :
    Finset V → Finset (V × V) → Prop
  | start : Prim w root {root} ∅
  | step {S F a b} (prev : Prim w root S F) (ha : a ∈ S) (hb : b ∉ S)
      (light : ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) : Prim w root (insert b S) (insert (a,b) F)

private theorem prim_prefix {V : Type*} [DecidableEq V] {w : V → V → ℝ} {root : V}
    {S F} (run : Prim w root S F) :
    (∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, Linked F x y) := by
  induction run with
  | start => simp [link_refl]
  | @step S F a b _ ha hb _ ih =>
    constructor
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨Finset.mem_insert_of_mem ha,Finset.mem_insert_self _ _⟩
      · obtain ⟨x,y⟩ := ih.1 e he
        exact ⟨Finset.mem_insert_of_mem x,Finset.mem_insert_of_mem y⟩
    · have old {i j : V} (hi : i ∈ S) (hj : j ∈ S) : Linked (insert (a,b) F) i j :=
        link_mono (Finset.subset_insert _ _) (ih.2 _ hi _ hj)
      have new : Linked (insert (a,b) F) a b := link_edge (Finset.mem_insert_self _ _)
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxx|hxx <;> rcases Finset.mem_insert.mp hy with hyy|hyy
      · simpa [hxx,hyy] using link_refl (insert (a,b) F) b
      · simpa only [hxx] using link_trans (link_symm new) (old ha hyy)
      · simpa only [hyy] using link_trans (old hxx ha) new
      · exact old hxx hyy

/-- Add a cheapest crossing edge to a connected competitor while preserving the chosen prefix. -/
private theorem prim_exchange {V : Type*} [DecidableEq V] {w : V → V → ℝ}
    (symm : ∀ x y, w x y = w y x) {S : Finset V} {F E : Finset (V × V)} {a b : V}
    (inside : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) (spanS : ∀ x ∈ S, ∀ y ∈ S, Linked F x y)
    (ha : a ∈ S) (hb : b ∉ S) (light : ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y)
    (connected : Spans E) (sub : F ⊆ E) :
    ∃ G, Spans G ∧ insert (a,b) F ⊆ G ∧ cost w G ≤ cost w E ∧ G.card ≤ E.card := by
  classical
  by_cases done : (a,b) ∈ E
  · exact ⟨E,connected,Finset.insert_subset done sub,le_rfl,le_rfl⟩
  let O := E.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S)
  let P z := Linked O b z
  have off (z) (hz : P z) : z ∉ S := by
    apply (hz (fun x => x ∉ S) ?_).mp hb
    intro x y he
    have h := (Finset.mem_filter.mp he).2
    exact ⟨fun _ => h.2,fun _ => h.1⟩
  have hex : ∃ e ∈ E, ¬ (P e.1 ↔ P e.2) := by
    by_contra! h
    have hp : Closed E P := fun x y he => h (x,y) he
    exact off a ((connected b a P hp).mp (link_refl O b)) ha
  obtain ⟨e,he,hcut⟩ := hex
  have enter (x y : V) (hxy : ((x,y) ∈ E ∨ (y,x) ∈ E)) (hx : P x) (hy : ¬ P y) : y ∈ S := by
    by_contra hys
    rcases hxy with h|h
    · exact hy (link_trans hx (link_edge (Finset.mem_filter.mpr ⟨h,off x hx,hys⟩)))
    · exact hy (link_trans hx (link_symm (link_edge (Finset.mem_filter.mpr ⟨h,hys,off x hx⟩))))
  have choose : ∃ x y, P x ∧ y ∈ S ∧ ((x,y) = e ∨ (y,x) = e) := by
    rcases e with ⟨c,d⟩
    by_cases h : P c
    · exact ⟨c,d,h,enter c d (Or.inl he) h (fun q => hcut ⟨fun _ => q,fun _ => h⟩),Or.inl rfl⟩
    · have hd : P d := by by_contra hd; exact hcut ⟨fun q => (h q).elim,fun q => (hd q).elim⟩
      exact ⟨d,c,hd,enter d c (Or.inr he) hd h,Or.inr rfl⟩
  obtain ⟨x,y,hx,hy,orient⟩ := choose
  have hxn := off x hx
  let A := E.erase e
  let G := insert (a,b) A
  have keepsF : F ⊆ A := by
    intro f hf
    refine Finset.mem_erase.mpr ⟨?_,sub hf⟩
    rintro rfl
    obtain ⟨h1,h2⟩ := inside _ hf
    rcases orient with rfl|rfl <;> exact hxn (by first | exact h1 | exact h2)
  have keepsO : O ⊆ A := by
    intro f hf
    obtain ⟨hef,l,r⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_erase.mpr ⟨?_,hef⟩
    rintro rfl
    rcases orient with rfl|rfl <;> first | exact l hy | exact r hy
  have allA : A ⊆ G := Finset.subset_insert _ _
  have hjoin : Linked G x y := link_trans (link_symm (link_mono (keepsO.trans allA) hx))
    (link_trans (link_symm (link_edge (Finset.mem_insert_self (a,b) A)))
      (link_mono (keepsF.trans allA) (spanS a ha y hy)))
  have hg : Spans G := by
    intro i j Q hQ
    apply connected i j Q
    intro u v huv
    by_cases h : (u,v) = e
    · rcases orient with h'|h'
      · obtain ⟨p,q⟩ := Prod.mk.inj (h.trans h'.symm)
        simpa only [p,q] using hjoin Q hQ
      · obtain ⟨p,q⟩ := Prod.mk.inj (h.trans h'.symm)
        simpa only [p,q] using (hjoin Q hQ).symm
    · exact hQ u v (allA (Finset.mem_erase.mpr ⟨h,huv⟩))
  have hwe : w a b ≤ w e.1 e.2 := by
    rcases orient with rfl|rfl
    · simpa only [symm x y] using light y hy x hxn
    · exact light y hy x hxn
  have no : (a,b) ∉ A := fun h => done (Finset.mem_erase.mp h).2
  have hA : cost w A + w e.1 e.2 = cost w E := Finset.sum_erase_add E (fun q => w q.1 q.2) he
  have hG : cost w G = w a b + cost w A := Finset.sum_insert no
  exact ⟨G,hg,Finset.insert_subset (Finset.mem_insert_self _ _) (keepsF.trans allA),by linarith,
    by rw [show G.card = A.card+1 from Finset.card_insert_of_notMem no,Finset.card_erase_add_one he]⟩

private theorem extend_prefix {V : Type*} [DecidableEq V] {w : V → V → ℝ}
    (symm : ∀ x y, w x y = w y x) {S F} {root : V} (run : Prim w root S F)
    (E : Finset (V × V)) (hc : Spans E) :
    ∃ G, Spans G ∧ F ⊆ G ∧ cost w G ≤ cost w E ∧ G.card ≤ E.card := by
  induction run with
  | start => exact ⟨E,hc,Finset.empty_subset _,le_rfl,le_rfl⟩
  | @step S F a b prev ha hb light ih =>
    obtain ⟨T,ct,ft,wt,nt⟩ := ih
    obtain ⟨G,c,g,p,n⟩ := prim_exchange symm (prim_prefix prev).1 (prim_prefix prev).2 ha hb light ct ft
    exact ⟨G,c,g,p.trans wt,n.trans nt⟩

/-- Tree edge sets have the least cardinality needed to span. Among these,
compare total weights. This characterization also handles negative weights. -/
def MST {V : Type*} (w : V → V → ℝ) (T : Finset (V × V)) : Prop :=
  Spans T ∧ (∀ E : Finset (V × V), Spans E → T.card ≤ E.card) ∧
  ∀ E, Spans E → E.card = T.card → cost w T ≤ cost w E

/-- Signed weights are valid because the exchange never increases edge count. -/
theorem prim_signed {V : Type*} [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (symm : ∀ x y, w x y = w y x) {root : V} {F} (run : Prim w root Finset.univ F) : MST w F := by
  refine ⟨fun x y => (prim_prefix run).2 x (Finset.mem_univ _) y (Finset.mem_univ _),?_,?_⟩
  · intro E hE
    obtain ⟨G,_,sub,_,card⟩ := extend_prefix symm run E hE
    exact (Finset.card_le_card sub).trans card
  · intro E hE hcard
    obtain ⟨G,_,sub,hw,card⟩ := extend_prefix symm run E hE
    have hEq := Finset.eq_of_subset_of_card_le sub (card.trans hcard.le)
    exact hEq ▸ hw

/-- The dense table stores one least-cost parent per unvisited vertex. -/
def Keys {V : Type*} (w : V → V → ℝ) (S : Finset V) (p : V → V) :=
  ∀ y ∉ S, p y ∈ S ∧ ∀ a ∈ S, w (p y) y ≤ w a y

private theorem update_keys {V : Type*} [DecidableEq V] {w : V → V → ℝ}
    {S : Finset V} {p : V → V} (h : Keys w S p) (b : V) :
    Keys w (insert b S) (fun y => if w b y < w (p y) y then b else p y) := by
  intro y hy
  have hys : y ∉ S := fun q => hy (Finset.mem_insert_of_mem q)
  obtain ⟨hp,hmin⟩ := h y hys
  dsimp only
  split_ifs with less
  · refine ⟨Finset.mem_insert_self _ _,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    exacts [le_rfl,less.le.trans (hmin _ ha)]
  · refine ⟨Finset.mem_insert_of_mem hp,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    exacts [le_of_not_gt less,hmin _ ha]

private theorem finish_keys {V : Type*} [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    {root : V} {S F} (run : Prim w root S F) (p : V → V) (keys : Keys w S p) :
    ∃ T, Prim w root Finset.univ T := by
  classical
  generalize hm : Fintype.card V - S.card = m
  induction m using Nat.strong_induction_on generalizing S F p with
  | h m ih =>
    by_cases full : S = Finset.univ
    · exact ⟨F,full ▸ run⟩
    have ex : Sᶜ.Nonempty := Sᶜ.compl_ne_univ_iff_nonempty.mp (by simpa using full)
    obtain ⟨b,memb,least⟩ := Finset.exists_min_image Sᶜ (fun y => w (p y) y) ex
    have hb := Finset.mem_compl.mp memb
    have next := run.step (keys b hb).1 hb (fun x hx y hy =>
      (least y (Finset.mem_compl.mpr hy)).trans ((keys y hy).2 x hx))
    have less : Fintype.card V - (insert b S).card < m := by
      rw [Finset.card_insert_of_notMem hb]
      have hc : S.card < Fintype.card V := S.card_lt_iff_ne_univ.mpr full
      omega
    exact ih _ less next _ (update_keys keys b) rfl

theorem dense_prim {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (symm : ∀ x y, w x y = w y x) (root : V) : ∃ T, Prim w root Finset.univ T ∧ MST w T := by
  have keys : Keys w {root} (fun _ => root) := by simp [Keys]
  obtain ⟨T,run⟩ := finish_keys (Prim.start (w := w) (root := root)) _ keys
  exact ⟨T,run,prim_signed symm run⟩

private theorem cost_shift {V : Type*} (w : V → V → ℝ) (m : ℝ) (E : Finset (V × V)) :
    cost (fun a b => w a b - m) E = cost w E - E.card * m := by simp [cost,Finset.sum_sub_distrib]

/-- The sharp sufficient cutoff also holds for signed weights. -/
theorem upper_signed {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (symm : ∀ x y, w x y = w y x) (root : V) (N : V → Finset V)
    (k : ℕ) (hn : Nearest w k N) (hk : Fintype.card V / 2 ≤ k) :
    ∃ F : Finset (V × V), MST w F ∧ ∀ e ∈ F, Kept N e.1 e.2 := by
  classical
  obtain ⟨T,_,hT⟩ := dense_prim w symm root
  obtain ⟨e,_,low⟩ := Finset.exists_min_image (Finset.univ : Finset (V × V))
    (fun e => w e.1 e.2) ⟨(root,root),Finset.mem_univ _⟩
  let m := w e.1 e.2
  let d a b := w a b - m
  have nonneg a b : 0 ≤ d a b := sub_nonneg.mpr (low (a,b) (Finset.mem_univ _))
  have ds a b : d a b = d b a := congrArg (fun t => t-m) (symm a b)
  have hnew : Nearest d k N := fun x => ⟨(hn x).1,(hn x).2.1,fun y hy z hz no =>
    sub_le_sub_right ((hn x).2.2 y hy z hz no) _⟩
  obtain ⟨F,hc,hcost,hcard,kept⟩ := repair d nonneg N (cut_upper ds hnew hk) T hT.1
  have eqc := Nat.le_antisymm hcard (hT.2.1 F hc)
  have hw : cost w F ≤ cost w T := by
    change cost (fun a b => w a b-m) F ≤ cost (fun a b => w a b-m) T at hcost
    simpa only [cost_shift,eqc,sub_le_sub_iff_right] using hcost
  exact ⟨F,⟨hc,fun E hE => eqc ▸ hT.2.1 E hE,fun E hE he => hw.trans (hT.2.2 E hE (he.trans eqc))⟩,kept⟩


abbrev TwoClouds (l r : ℕ) := Fin l ⊕ Fin r

def bank {l r : ℕ} : TwoClouds l r → Bool
  | .inl _ => false
  | .inr _ => true

def line {l r : ℕ} : TwoClouds l r → ℤ
  | .inl a => a.val
  | .inr a => 3 * ((l : ℤ) + r) + a.val

def lineWeight {l r : ℕ} (a b : TwoClouds l r) : ℕ := (line a - line b).natAbs

private def localSet {l r : ℕ} : TwoClouds l r → Finset (TwoClouds l r)
  | .inl a => (Finset.univ.erase a).map ⟨Sum.inl,Sum.inl_injective⟩
  | .inr a => (Finset.univ.erase a).map ⟨Sum.inr,Sum.inr_injective⟩

private theorem mem_localSet {l r : ℕ} (a b : TwoClouds l r) :
    b ∈ localSet a ↔ bank b = bank a ∧ b ≠ a := by
  cases a <;> cases b <;> simp [localSet,bank]

private theorem local_count {k l r : ℕ} (hl : k < l) (hr : k < r) (x : TwoClouds l r) : k ≤ (localSet x).card := by
  cases x <;> simp [localSet] <;> omega

private theorem closer {l r : ℕ} (a b c : TwoClouds l r) (h : bank b = bank a)
    (g : bank c ≠ bank a) : lineWeight a b < lineWeight a c := by
  cases a with
  | inl a =>
    cases b with
    | inr b => simp [bank] at h
    | inl b =>
      cases c with
      | inl c => simp [bank] at g
      | inr c =>
        have := a.isLt; have := b.isLt; have := c.isLt
        simp [lineWeight,line]; omega
  | inr a =>
    cases b with
    | inl b => simp [bank] at h
    | inr b =>
      cases c with
      | inr c => simp [bank] at g
      | inl c =>
        have := a.isLt; have := b.isLt; have := c.isLt
        simp [lineWeight,line]; omega

theorem line_injective (l r : ℕ) : Function.Injective (@line l r) := by
  intro a b h
  cases a <;> cases b <;> simp [line] at h ⊢ <;> grind [Fin.isLt]

/-- Every nearest-list choice fails once each cluster has strictly more than k vertices.
Set l and r to the two halves of n to obtain the matching lower bound for odd n as well. -/
theorem below_half {k l r : ℕ} (hl : k < l) (hr : k < r) (N : TwoClouds l r → Finset (TwoClouds l r))
    (hn : Nearest lineWeight k N) :
    ¬ ∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2 := by
  classical
  have within (x y : TwoClouds l r) (hy : y ∈ N x) : bank y = bank x := by
    by_contra hbank
    have hpos : 0 < k := (hn x).2.1 ▸ Finset.card_pos.mpr ⟨y,hy⟩
    have hnsub : ¬ localSet x ⊆ (N x).erase y := by
      intro sub
      have a := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hy,(hn x).2.1] at a
      have := local_count hl hr x
      omega
    obtain ⟨z,hz,hnot⟩ := Finset.not_subset.mp hnsub
    obtain ⟨side,ne⟩ := (mem_localSet x z).1 hz
    have hzy : z ≠ y := fun h => hbank (h ▸ side)
    have hzn : z ∉ N x := fun h => hnot (Finset.mem_erase.mpr ⟨hzy,h⟩)
    exact (closer x z y side hbank).not_ge ((hn x).2.2 y hy z ne hzn)
  rintro ⟨E,hE,keep⟩
  let a : TwoClouds l r := .inl ⟨0,by omega⟩
  let b : TwoClouds l r := .inr ⟨0,by omega⟩
  have closed : Closed E (fun x => bank x = false) := by
    intro x y h
    change bank x = false ↔ bank y = false
    rcases keep (x,y) h with g|g
    · rw [within x y g]
    · rw [within y x g]
  exact Bool.noConfusion ((hE a b _ closed).mp rfl)


namespace Fourteen
abbrev V := Fin 14

def position (v : V) : ℕ := if v.val < 7 then v.val else v.val + 14

def d (a b : V) := Nat.dist (position a) (position b)
noncomputable def w (a b : V) : ℝ := d a b

def initial (j : ℕ) : Finset V := Finset.univ.filter (fun a => a.val ≤ j)
def path (j : ℕ) : Finset (V × V) := Finset.univ.filter (fun e => e.1.val < j ∧ e.2.val = e.1.val+1)
def lower (j : Fin 13) : V := ⟨j.val,by omega⟩
def upper (j : Fin 13) : V := ⟨j.val+1,by omega⟩

private theorem updates : ∀ j : Fin 13,
    insert (upper j) (initial j.val) = initial (j.val+1) ∧
    insert (lower j,upper j) (path j.val) = path (j.val+1) ∧
    lower j ∈ initial j.val ∧ upper j ∉ initial j.val := by decide

private theorem smallest_crossing : ∀ j : Fin 13, ∀ x ∈ initial j.val, ∀ y ∉ initial j.val,
    d (lower j) (upper j) ≤ d x y := by decide

private theorem visit (t : ℕ) (ht : t < 14) : Prim w (0 : V) (initial t) (path t) := by
  induction t with
  | zero =>
    have a : initial 0 = {0} := by decide
    have b : path 0 = ∅ := by decide
    rw [a,b]
    exact Prim.start
  | succ t ih =>
    let j : Fin 13 := ⟨t,by omega⟩
    obtain ⟨hu,hf,ha,hb⟩ := updates j
    rw [← hu,← hf]
    exact (ih (by omega)).step ha hb (fun x hx y hy => by unfold w; exact_mod_cast smallest_crossing j x hx y hy)

theorem degree_two_tree : MST w (path 13) ∧
    ∀ v : V, (Finset.univ.filter (fun u : V => (v,u) ∈ path 13 ∨ (u,v) ∈ path 13)).card ≤ 2 := by
  constructor
  · have h := visit 13 (by decide)
    rw [show initial 13 = Finset.univ by decide] at h
    exact prim_signed (fun x y => by simp [w,d,Nat.dist_comm]) h
  · decide


def six (x : V) : Finset V := Finset.univ.filter (fun y => y ≠ x ∧ (x.val < 7 ↔ y.val < 7))

theorem six_nearest : Nearest d 6 six := by unfold Nearest; decide

theorem six_disconnected : ¬∃ E : Finset (V × V), Spans E ∧ ∀ e ∈ E, Kept six e.1 e.2 := by
  rintro ⟨E,hc,hk⟩
  have closed : Closed E (fun x : V => x.val < 7) := by
    intro x y h
    rcases hk (x,y) h with hn|hn
    · exact (Finset.mem_filter.mp hn).2.2
    · exact (Finset.mem_filter.mp hn).2.2.symm
  exact (show ¬ ((7 : V).val < 7) by decide) ((hc 0 7 _ closed).mp (by decide))

end Fourteen


/-- Solve the implicit-weight problem and test its proposed sparsification. The
first two clauses use arbitrary symmetric real weights, including ties. The
last gives the planar counterexample with exactly the six neighbors in the source. -/
theorem answer :
    (∀ n (root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∃ T, Prim w root Finset.univ T ∧ MST w T) ∧
    (∀ n (_root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∀ k (N : Fin n → Finset (Fin n)), Nearest w k N → n / 2 ≤ k →
      ∃ T, MST w T ∧ ∀ e ∈ T, Kept N e.1 e.2) ∧
    (∀ k l r, k < l → k < r → Function.Injective (@line l r) ∧
      ∀ N : TwoClouds l r → Finset (TwoClouds l r), Nearest lineWeight k N →
      ¬∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2) ∧
    (MST Fourteen.w (Fourteen.path 13) ∧
      (∀ v : Fourteen.V, (Finset.univ.filter (fun u : Fourteen.V =>
        (v,u) ∈ Fourteen.path 13 ∨ (u,v) ∈ Fourteen.path 13)).card ≤ 2) ∧
      Nearest Fourteen.d 6 Fourteen.six ∧
      ¬∃ E : Finset (Fourteen.V × Fourteen.V), Spans E ∧ ∀ e ∈ E, Kept Fourteen.six e.1 e.2) := by
  refine ⟨fun _ root w hw => dense_prim w hw root,?_,?_,Fourteen.degree_two_tree.1,
    Fourteen.degree_two_tree.2,Fourteen.six_nearest,Fourteen.six_disconnected⟩
  · intro n root w hw k N hn hk
    exact upper_signed w hw root N k hn (by simpa using hk)
  · intro k l r hl hr
    exact ⟨line_injective l r,fun N hn => below_half hl hr N hn⟩

end NearestMST

