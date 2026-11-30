import OMAStatements.S_mo_448118
import Mathlib

/-!
A counterexample to MathOverflow 448118. The cycle on 2m vertices has
a tree decomposition with bags of size at most three. At radius m−1,
only antipodal pairs fail to be adjacent in its shortest-path neighborhood
graph. Every independent choice of one endpoint per pair gives a maximal
clique, and the resulting 2^m cliques exceed every fixed polynomial bound.

The maximal-clique count for cocktail-party graphs appears in Brimkov et al.,
Homothetic polygons and beyond (2018), https://doi.org/10.1016/j.dam.2018.03.046 .
Graph powers of cycles are studied in Adamaszek, Clique complexes and graph
powers, https://arxiv.org/abs/1104.0433 . The formal statement is by
@romechenko in https://github.com/lefttosolve2/open-math-agents/pull/102122 .
-/

namespace AntipodalCycles

/-- A path closed by an edge from its final vertex to its first. -/
def polygon (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n))
  symm.symm := by tauto
  loopless.irrefl := by simp

theorem path_sub {n : ℕ} : SimpleGraph.pathGraph n ≤ polygon n := by
  intro a b h
  exact ⟨h.ne, (SimpleGraph.pathGraph_adj.mp h).elim Or.inl (fun e => Or.inr (Or.inl e))⟩

theorem reach {n : ℕ} (a b : Fin n) : (polygon n).Reachable a b :=
  ((SimpleGraph.pathGraph_preconnected n).mono path_sub) a b

private def circular {n : ℕ} (a b : Fin n) : ℕ :=
  let gap := (a.val - b.val) + (b.val - a.val)
  min gap (n - gap)

private theorem one_step {n : ℕ} (a : Fin n) {u v : Fin n}
    (h : (polygon n).Adj u v) : circular a v ≤ circular a u + 1 := by
  have ha := a.isLt
  have hu := u.isLt
  have hv := v.isLt
  rcases h.2 with h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> dsimp only [circular] <;> omega

private theorem along_walk {n : ℕ} (a : Fin n) {u v : Fin n}
    (w : (polygon n).Walk u v) : circular a v ≤ circular a u + w.length := by
  induction w with
  | nil => simp
  | cons h t ih =>
    have hs := one_step a h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem inside {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) :
    (polygon n).dist a b ≤ b.val - a.val := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
  have bound : a.val+j < n := hj ▸ b.isLt
  suffices ∀ (i : ℕ) (hi : a.val+i < n),
      (polygon n).dist a ⟨a.val+i,hi⟩ ≤ i by
    have he : b = ⟨a.val+j, bound⟩ := Fin.ext hj
    rw [he]
    simpa using this j bound
  intro i
  induction i with
  | zero => intro hi; simp
  | succ i ih =>
    intro hi
    have hprev : a.val+i < n := by omega
    have e : (polygon n).Adj (⟨a.val+i,hprev⟩ : Fin n) ⟨a.val+i.succ,hi⟩ := by
      constructor
      · intro he; have := congrArg Fin.val he; dsimp at this; omega
      · exact Or.inl rfl
    have hs := e.diff_dist_adj (u := a)
    have step : (polygon n).dist a ⟨a.val+i.succ,hi⟩ ≤
        (polygon n).dist a ⟨a.val+i,hprev⟩ + 1 := by omega
    exact step.trans (Nat.succ_le_succ (ih hprev))

private theorem inside_wrap {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) (hn : 2 ≤ n) :
    (polygon n).dist a b ≤ n - (b.val - a.val) := by
  let start : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have ha := a.isLt
  have hb := b.isLt
  have hleft := inside start a (by simp [start])
  have hright := inside b last (by dsimp [last]; omega)
  have e : (polygon n).Adj start last := by
    change start ≠ last ∧ _
    constructor
    · intro he; have := congrArg Fin.val he; dsimp [start,last] at this; omega
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by dsimp [last]; omega⟩))
  have hlength := SimpleGraph.dist_eq_one_iff_adj.mpr e
  have leftTriangle := (reach start last).dist_triangle_right a
  have rightTriangle := (reach last b).dist_triangle_right a
  rw [SimpleGraph.dist_comm (G := polygon n) (u := a) (v := start)] at leftTriangle
  rw [SimpleGraph.dist_comm (G := polygon n) (u := last) (v := b)] at rightTriangle
  change (polygon n).dist start a ≤ a.val - 0 at hleft
  change (polygon n).dist b last ≤ n - 1 - b.val at hright
  omega

theorem radius {m : ℕ} (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (u ≠ v ∧ (polygon (2*m)).Reachable u v ∧ (polygon (2*m)).dist u v ≤ m-1) ↔
      u ≠ v ∧ u.val+m ≠ v.val ∧ v.val+m ≠ u.val := by
  have hu := u.isLt
  have hv := v.isLt
  obtain ⟨w,hw⟩ := (reach u v).exists_walk_length_eq_dist
  have hl := along_walk u w
  rw [hw] at hl
  simp only [circular, Nat.sub_self, zero_add, zero_min] at hl
  constructor
  · rintro ⟨hne,_,hbound⟩
    exact ⟨hne,by omega,by omega⟩
  · rintro ⟨hne,h₁,h₂⟩
    refine ⟨hne,reach u v,?_⟩
    rcases le_total u.val v.val with huv | hvu
    · have h₃ := inside u v huv
      have h₄ := inside_wrap u v huv (by omega)
      omega
    · rw [SimpleGraph.dist_comm]
      have h₃ := inside v u hvu
      have h₄ := inside_wrap v u hvu (by omega)
      omega

end AntipodalCycles

namespace AntipodalCycles

open SimpleGraph
open scoped Sym2

private theorem path_is_tree (j : ℕ) : (pathGraph (j+1)).IsTree := by
  have hc := pathGraph_connected j
  let edge (i : Fin j) : (pathGraph (j+1)).edgeSet :=
    ⟨s(i.castSucc, i.succ), pathGraph_adj.mpr (Or.inl rfl)⟩
  have surj : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (pathGraph _).Adj a b at he
      rcases pathGraph_adj.mp he with h | h
      · have hb := b.isLt
        let i : Fin j := ⟨a.val,by omega⟩
        have h₁ : i.castSucc = a := Fin.ext rfl
        have h₂ : i.succ = b := Fin.ext h
        exact ⟨i,Subtype.ext (by change s(i.castSucc,i.succ) = s(a,b); rw [h₁,h₂])⟩
      · have ha := a.isLt
        let i : Fin j := ⟨b.val,by omega⟩
        have h₁ : i.castSucc = b := Fin.ext rfl
        have h₂ : i.succ = a := Fin.ext h
        exact ⟨i,Subtype.ext (by change s(i.castSucc,i.succ) = s(a,b); rw [h₁,h₂,Sym2.eq_swap])⟩
  have upper := Nat.card_le_card_of_surjective edge surj
  have lower := hc.card_vert_le_card_edgeSet_add_one
  rw [isTree_iff_connected_and_card]
  refine ⟨hc,?_⟩
  simp only [Nat.card_fin] at upper lower ⊢
  omega

/-- Every bag contains the first vertex and two consecutive vertices of the cycle. -/
private def bag (j : ℕ) (t : Fin (j+1)) : Finset (Fin (j+1)) :=
  {0, t, if h : t.val+1 < j+1 then ⟨t.val+1,h⟩ else 0}

private theorem mem_bag {j : ℕ} (v t : Fin (j+1)) :
    v ∈ bag j t ↔ v.val = 0 ∨ v.val = t.val ∨ t.val+1 = v.val := by
  have hv := v.isLt
  simp only [bag,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
  split_ifs <;> simp only [Fin.val_zero] <;> omega

theorem decomposition {n : ℕ} (hn : 0 < n) :
    ∃ (s : ℕ) (T : SimpleGraph (Fin s)) (B : Fin s → Finset (Fin n)),
      T.IsTree ∧ (∀ t, (B t).card ≤ 2+1) ∧ (∀ v, ∃ t, v ∈ B t) ∧
      (∀ u v, (polygon n).Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
      (∀ v, (T.induce {t | v ∈ B t}).Connected) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨j+1,pathGraph (j+1),bag j,path_is_tree j,?_,?_,?_,?_⟩
  · intro t
    unfold bag
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  · intro v
    exact ⟨v,(mem_bag _ _).mpr (Or.inr (Or.inl rfl))⟩
  · intro u v e
    rcases e.2 with h | h | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨u,(mem_bag _ _).mpr (by tauto),(mem_bag _ _).mpr (by tauto)⟩
    · exact ⟨v,(mem_bag _ _).mpr (by tauto),(mem_bag _ _).mpr (by tauto)⟩
    · exact ⟨v,(mem_bag _ _).mpr (by tauto),(mem_bag _ _).mpr (by tauto)⟩
    · exact ⟨u,(mem_bag _ _).mpr (by tauto),(mem_bag _ _).mpr (by tauto)⟩
  · intro v
    by_cases hv : v.val = 0
    · have he : {t : Fin (j+1) | v ∈ bag j t} = Set.univ := by
        ext t; simp [mem_bag,hv]
      rw [he]
      exact (induceUnivIso _).connected_iff.mpr (pathGraph_connected j)
    · rw [connected_iff_exists_forall_reachable]
      let here : {t : Fin (j+1) | v ∈ bag j t} :=
        ⟨v,(mem_bag _ _).mpr (Or.inr (Or.inl rfl))⟩
      refine ⟨here,?_⟩
      intro w
      have hw := (mem_bag v w.val).mp w.property
      rcases hw with h | h | h
      · exact (hv h).elim
      · have eq : here = w := Subtype.ext (Fin.ext h)
        rw [eq]
      · exact (induce_adj.mpr (pathGraph_adj.mpr (Or.inr h))).reachable

end AntipodalCycles

/-! Choosing a vertex from each pair in a complete multipartite graph
with two vertices in every part. The vertices are numbered 0 through 2m−1,
and each vertex i below m is paired with i+m. -/
namespace AntipodalCliques

def part {m : ℕ} (x : Fin (2*m)) : Fin m :=
  if h : x.val < m then ⟨x.val,h⟩ else ⟨x.val-m,by have := x.isLt; omega⟩

theorem different_parts {m : ℕ} {u v : Fin (2*m)} :
    part u ≠ part v ↔ u ≠ v ∧ u.val+m ≠ v.val ∧ v.val+m ≠ u.val := by
  simp only [ne_eq,Fin.ext_iff,part]
  split_ifs <;> simp only <;> have := u.isLt <;> have := v.isLt <;> omega

private def pick {m : ℕ} (s : Finset (Fin m)) (i : Fin m) : Fin (2*m) :=
  if i∈s then ⟨i.val+m,by have := i.isLt; omega⟩ else ⟨i.val,by have := i.isLt; omega⟩

private theorem part_pick {m : ℕ} (s : Finset (Fin m)) (i : Fin m) :
    part (pick s i) = i := by
  apply Fin.ext
  by_cases h : i∈s <;> simp [part,pick,h,i.isLt]

private def choice {m : ℕ} (s : Finset (Fin m)) := Finset.univ.image (pick s)

private theorem pick_mem {m : ℕ} (s : Finset (Fin m)) (i : Fin m) : pick s i ∈ choice s :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem selected {m : ℕ} {s : Finset (Fin m)} {u : Fin (2*m)} (hu : u∈choice s) :
    pick s (part u) = u := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  rw [part_pick]

private theorem choice_injective {m : ℕ} : Function.Injective (@choice m) := by
  intro s t h
  ext i
  have hm : pick s i ∈ choice t := h ▸ pick_mem s i
  have he := congrArg Fin.val (selected hm)
  rw [part_pick] at he
  by_cases hs : i∈s <;> by_cases ht : i∈t <;> simp [pick,hs,ht] at he ⊢ <;> have := i.isLt <;> omega

theorem count_maximal_cliques {m : ℕ} (G : SimpleGraph (Fin (2*m)))
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ u.val+m ≠ v.val ∧ v.val+m ≠ u.val) :
    2^m ≤ ({s : Finset (Fin (2*m)) | G.IsClique (s : Set (Fin (2*m))) ∧
      ∀ t : Finset (Fin (2*m)), s ⊆ t → G.IsClique (t : Set (Fin (2*m))) → t=s} : Set _).ncard := by
  let M : Set (Finset (Fin (2*m))) := {s | G.IsClique (s : Set _) ∧
    ∀ t : Finset (Fin (2*m)), s ⊆ t → G.IsClique (t : Set _) → t=s}
  have maps (s : Finset (Fin m)) : choice s ∈ M := by
    constructor
    · intro u hu v hv ne
      apply (adj u v).mpr
      apply different_parts.mp
      intro eq
      exact ne ((selected hu).symm.trans ((congrArg (pick s) eq).trans (selected hv)))
    · intro t sub ht
      apply Finset.Subset.antisymm _ sub
      intro v hv
      have pickIn := pick_mem s (part v)
      by_contra outside
      have ne : v ≠ pick s (part v) := by intro h; exact outside (h ▸ pickIn)
      have bad := different_parts.mpr ((adj _ _).mp (ht hv (sub pickIn) ne))
      exact bad (part_pick s (part v)).symm
  have ct := Set.ncard_le_ncard_of_injOn (s:=Set.univ) (t:=M) choice
    (fun s _ => maps s) choice_injective.injOn
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_finset,Fintype.card_fin] using ct

end AntipodalCliques

namespace AntipodalCliques

private theorem square_le_exp (k : ℕ) : (k+4)^2 ≤ 2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+4 = k+4+1 by omega,pow_succ 2 (k+4)]
    calc
      (k+4+1)^2 ≤ (k+4)^2*2 := by nlinarith [Nat.zero_le (k*k)]
      _ ≤ 2^(k+4)*2 := Nat.mul_le_mul_right 2 ih

theorem exponential_witness (C d : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ C*(2*m+1)^d < 2^m := by
  let t := C+d+4
  let m := 2^t
  have tm : t^2 ≤ m := square_le_exp (C+d)
  have large : C+(t+2)*d < t^2 := by dsimp [t]; nlinarith
  have minT : 2 ≤ t := by dsimp [t]; omega
  have minM : 2^2 ≤ m := Nat.pow_le_pow_right (by decide) minT
  refine ⟨m,by omega,?_⟩
  have outer : 2*m+1 ≤ 2^(t+2) := by
    change 2*2^t+1 ≤ 2^(t+2)
    rw [pow_add 2 t 2]
    norm_num
    have := Nat.two_pow_pos t
    omega
  calc
    C*(2*m+1)^d ≤ 2^C*(2^(t+2))^d :=
      Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left outer _)
    _ = 2^(C+(t+2)*d) := by rw [pow_add 2 C ((t+2)*d),pow_mul 2 (t+2) d]
    _ < 2^m := Nat.pow_lt_pow_right (by decide) (large.trans_le tm)

end AntipodalCliques

/-- The radius m−1 power of the 2m-cycle has at least 2^m maximal cliques. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448118.main) := by
  intro hypoth
  obtain ⟨C,d,_,bound⟩ := hypoth 2
  obtain ⟨m,hm,large⟩ := AntipodalCliques.exponential_witness C d
  have upper := bound (2*m) (AntipodalCycles.polygon (2*m))
    (AntipodalCycles.decomposition (by omega)) (m-1)
  apply (Nat.not_lt_of_ge (le_trans ?_ upper)) large
  apply AntipodalCliques.count_maximal_cliques
  exact AntipodalCycles.radius hm
