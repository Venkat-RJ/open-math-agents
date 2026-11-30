import OMAStatements.S_mo_247897
import Mathlib

/-!
# Sharp spanning-tree bounds and a five-leaf optimizer counterexample

Source: https://mathoverflow.net/questions/247897
Credit: @Venkat-RJ

The upper bound uses the fundamental edge cuts behind Wiener's index formula.
For the diversity measures see Halldórsson, Iwano, Katoh and Tokuyama (1999),
https://doi.org/10.1137/S0895480196309791, and Ceccarello et al. (2017),
https://www.research.unipd.it/bitstream/11577/3228063/2/p469-ceccarello.pdf.
-/

open OMA.S_mo_247897

namespace MetricDiversity

variable {X : Type*} [PseudoMetricSpace X]

def star : (n : ℕ) → Growth (n+1)
  | 0 => .root
  | n+1 => .attach (star n) 0

theorem star_weight {n} (v : Fin (n+1) → X) :
    treeWeight (star n) v = ∑ j, dist (v 0) (v j) := by
  induction n with
  | zero => simp [star,treeWeight]
  | succ n ih =>
    rw [star,treeWeight,ih,Fin.sum_univ_castSucc (fun j => dist (v 0) (v j))]
    rfl

theorem star_bound {n} {v : Fin (n+1) → X} {L : ℝ} (h : IsMST v L) :
    (n+1 : ℝ)* L ≤ ∑ i, ∑ j, dist (v i) (v j) := by
  have each (i : Fin (n+1)) : L ≤ ∑ j, dist (v i) (v j) := by
    let σ := Equiv.swap 0 i
    have hs := h.2 (star n) σ
    rw [star_weight] at hs
    simpa only [Function.comp_apply,σ,Equiv.swap_apply_left] using
      hs.trans_eq (Equiv.sum_comp (Equiv.swap 0 i) (fun j => dist (v ((Equiv.swap 0 i) 0)) (v j)))
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)

/-- Every edge gives a fundamental bipartition. Dropping the new leaf recovers all old cuts. -/
theorem cut_cover {n} (t : Growth n) (v : Fin n → X) :
    ∃ (w : Fin n → ℝ) (s : Fin n → Fin n → Bool),
      (∀ e, 0 ≤ w e) ∧ (∑ e, w e) = treeWeight t v ∧
      ∀ i j, dist (v i) (v j) ≤ ∑ e, if s e i = s e j then 0 else w e := by
  induction t with
  | root =>
    refine ⟨fun _ => 0,fun _ _ => false,by simp,by simp [treeWeight],?_⟩
    intro i j
    have hij : i=j := Subsingleton.elim _ _
    simp [hij]
  | @attach n t p ih =>
    obtain ⟨w,s,hw,hs,hc⟩ := ih (fun i => v i.castSucc)
    let last := Fin.last n
    let near : Fin (n+1) → Fin n := Fin.lastCases p id
    let x := dist (v p.castSucc) (v last)
    let w' : Fin (n+1) → ℝ := Fin.lastCases x w
    let s' : Fin (n+1) → Fin (n+1) → Bool :=
      Fin.lastCases (fun i => decide (i=last)) (fun e i => s e (near i))
    refine ⟨w',s',?_,?_,?_⟩
    · intro e
      exact Fin.lastCases (by simp [w',x])
        (fun e => by simpa [w'] using hw e) e
    · simp [w',treeWeight,Fin.sum_univ_castSucc,hs,x,last]
    · intro i j
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [w',s',last,near]
      · simpa [w',s',near,last,x,dist_comm (v p.castSucc) (v (Fin.last n)),add_comm] using
          (dist_triangle (v (Fin.last n)) (v p.castSucc) (v b.castSucc)).trans
            (add_le_add_right (hc p b) (dist (v (Fin.last n)) (v p.castSucc)))
      · simpa [w',s',near,last,x] using
          (dist_triangle (v a.castSucc) (v p.castSucc) (v (Fin.last n))).trans
            (add_le_add_left (hc a p) (dist (v p.castSucc) (v (Fin.last n))))
      · simpa [w',s',near,last] using hc a b

/-- An edge separates at most floor(n² / 4) unordered pairs. -/
theorem cut_bound {n : ℕ} (s : Fin n → Bool) (w : ℝ) (hw : 0 ≤ w) :
    (∑ i, ∑ j, if s i = s j then (0:ℝ) else w) ≤ 2*(n*n/4 : ℕ)*w := by
  let f (i : Fin n) : ℝ := if s i then 1 else 0
  let k := (Finset.univ.filter fun i => s i = true).card
  have hk : k ≤ n := by simpa [k] using (Finset.card_filter_le (s:=Finset.univ) (fun i => s i = true))
  have sumf : (∑ i, f i) = (k:ℝ) := Finset.sum_boole _ _
  have sep (i j : Fin n) : (if s i = s j then (0:ℝ) else w) =
      w*(f i + f j - 2*f i*f j) := by
    cases hi : s i <;> cases hj : s j <;> norm_num [hi,hj,f]
  have bound : k*(n-k) ≤ n*n/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
    zify [hk]
    nlinarith [sq_nonneg ((n:ℤ)-2*k)]
  calc
    _ = ∑ i, w*((n:ℝ)*f i + k - (2*f i)*k) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [sep,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,sumf,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = 2*((k*(n-k) : ℕ):ℝ)*w := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
        sumf,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sub hk]
      ring
    _ ≤ _ := by gcongr

theorem comparison {n} {v : Fin (n+1) → X} {L : ℝ} (h : IsMST v L) :
    (n+1 : ℝ)*L ≤ ∑ i, ∑ j, dist (v i) (v j) ∧
    (∑ i, ∑ j, dist (v i) (v j)) ≤ 2*((n+1)*(n+1)/4 : ℕ)*L := by
  refine ⟨star_bound h,?_⟩
  obtain ⟨t,σ,hs⟩ := h.1
  obtain ⟨w,s,hw,hl,hc⟩ := cut_cover t (v ∘ σ)
  have reindex : (∑ i, ∑ j, dist (v (σ i)) (v (σ j))) = ∑ i, ∑ j, dist (v i) (v j) := by
    calc
      _ = ∑ i, ∑ j, dist (v (σ i)) (v j) := Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp σ (fun j => dist (v (σ i)) (v j))
      _ = _ := Equiv.sum_comp σ (fun i => ∑ j, dist (v i) (v j))
  rw [← reindex,← hs,← hl,Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, ∑ e, if s e i = s e j then (0:ℝ) else w e :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j
    _ = ∑ e, ∑ i, ∑ j, if s e i = s e j then (0:ℝ) else w e := by
        simp_rw [Finset.sum_comm (s:=Finset.univ) (f:=fun j e => if s e _ = s e j then (0:ℝ) else w e)]
        rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun e _ => cut_bound (s e) (w e) (hw e)

/-- Transfer the sharp comparison to original distances when the tree distances lie
between a and b multiples of those original distances. -/
theorem distorted {Y : Type*} [PseudoMetricSpace Y] {n} {v : Fin (n+1) → X}
    (u : Fin (n+1) → Y) {L a b : ℝ} (h : IsMST v L)
    (lo : ∀ i j, a * dist (u i) (u j) ≤ dist (v i) (v j))
    (hi : ∀ i j, dist (v i) (v j) ≤ b * dist (u i) (u j)) :
    (n+1 : ℝ)*L ≤ b * (∑ i, ∑ j, dist (u i) (u j)) ∧
    a * (∑ i, ∑ j, dist (u i) (u j)) ≤ 2*((n+1)*(n+1)/4 : ℕ)*L := by
  obtain ⟨hl,hr⟩ := comparison h
  simp_rw [Finset.mul_sum]
  exact ⟨hl.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hi i j),
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => lo i j).trans hr⟩

def δ (i j : Leaf) : ℕ :=
  if i = j then 0 else if i < 3 ∧ j < 3 then 2 else if 3 ≤ i ∧ 3 ≤ j then 1 else 5

/-- The least weight among rooted trees grown in this particular vertex order.
Every vertex beyond the first attaches to the cheapest earlier vertex. -/
def orderedCost : List Leaf → ℕ
  | [a,b,c,d] => δ a b + min (δ a c) (δ b c) + min (δ a d) (min (δ b d) (δ c d))
  | _ => 0

/-- Delete one leaf. Minimize over all 24 orders of the remaining four. -/
def mst (drop : Leaf) : ℕ :=
  ((((List.finRange 5).erase drop).permutations'.map orderedCost).min?).getD 0

def sumPairs : List Leaf → ℕ
  | [] => 0
  | a :: rest => (rest.map (δ a)).sum + sumPairs rest

def total (drop : Leaf) : ℕ := sumPairs ((List.finRange 5).erase drop)

abbrev greedy := greedyFor δ

instance (l : List Leaf) : Decidable (greedy l) := by
  unfold greedy greedyFor
  split <;> infer_instance

theorem ultrametric : ∀ i j k : Leaf, δ i k ≤ max (δ i j) (δ j k) := by decide +kernel

theorem objectives : ∀ i : Leaf, mst i = (if i < 3 then 8 else 9) ∧
    total i = (if i < 3 then 23 else 21) := by decide +kernel

theorem all_greedy : ((List.finRange 5).permutations'.all fun l =>
    decide (greedy l → (l.getLast! < 3))) = true := by decide +kernel

theorem greedy_skips (l : List Leaf) (hl : l.Perm (List.finRange 5)) (hg : greedy l) :
    l.getLast! < 3 := by
  have h := List.all_eq_true.mp all_greedy l (List.mem_permutations'.mpr hl)
  exact of_decide_eq_true h hg

/-- Unscaled integer coordinates for the five Euclidean points. -/
def icoord (i : Leaf) (j : Fin 7) : ℤ :=
  if i < 3 then if j.val = i.val then 2 else 0
  else if j.val = i.val then 1 else if j = 5 then 3 else if j = 6 then 6 else 0

def coord (i : Leaf) : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun j => (icoord i j : ℝ)

theorem euclidean (i j : Leaf) : dist (coord i) (coord j) = Real.sqrt 2 * δ i j := by
  have h : ∀ a b : Leaf, (∑ k, (icoord a k - icoord b k)^2) = 2*(δ a b : ℤ)^2 := by decide +kernel
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [EuclideanSpace.dist_sq_eq,mul_pow,Real.sq_sqrt (by norm_num)]
  simp only [coord,WithLp.ofLp_toLp,Real.dist_eq,sq_abs]
  exact_mod_cast h i j

def naturalWeight : {n : ℕ} → Growth n → (Fin n → Leaf) → ℕ
  | _, .root, _ => 0
  | _, .attach t p, v => naturalWeight t (fun i => v i.castSucc) + δ (v p.castSucc) (v (Fin.last _))

theorem scaled_tree {n} (t : Growth n) (v : Fin n → Leaf) :
    treeWeight t (coord ∘ v) = Real.sqrt 2 * naturalWeight t v := by
  induction t with
  | root => simp [treeWeight,naturalWeight]
  | @attach n t p ih =>
    have h := ih (fun i => v i.castSucc)
    change treeWeight t (coord ∘ (fun i => v i.castSucc)) + dist (coord (v p.castSucc)) (coord (v (Fin.last n))) = _
    rw [h,euclidean,naturalWeight,Nat.cast_add,mul_add]

def tree4 (p : Fin 2) (q : Fin 3) : Growth 4 := .attach (.attach (.attach .root 0) p) q

theorem tree4_exhaustive (t : Growth 4) : ∃ p q, t = tree4 p q := by
  match t with
  | .attach (.attach (.attach .root i) p) q =>
      have : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨p,q,rfl⟩
  | .attach (.attach (.attach (.attach _ j) _) _) _ => exact Fin.elim0 j

/-- For each deleted leaf, check an explicit minimizer and all valid vertex orders. -/
theorem example_isMST (drop : Leaf) :
    IsMST (coord ∘ remaining drop) (Real.sqrt 2 * mst drop) := by
  have witness : ∀ d : Leaf, naturalWeight (tree4 0 (if d<3 then 2 else 0)) (remaining d) =
      (if d<3 then 8 else 9) := by decide +kernel
  have lower : ∀ (d : Leaf) (a b c z : Fin 4),
      a≠b → a≠c → a≠z → b≠c → b≠z → c≠z →
      ∀ (p : Fin 2) (q : Fin 3), (if d<3 then 8 else 9) ≤
        naturalWeight (tree4 p q) (remaining d ∘ ![a,b,c,z]) := by decide +kernel
  constructor
  · refine ⟨tree4 0 (if drop<3 then 2 else 0),Equiv.refl _,?_⟩
    change treeWeight _ (coord ∘ remaining drop) = _
    rw [scaled_tree,witness,(objectives drop).1]
  · intro t σ
    obtain ⟨p,q,rfl⟩ := tree4_exhaustive t
    change _ ≤ treeWeight _ (coord ∘ (remaining drop ∘ σ))
    rw [scaled_tree]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact_mod_cast (show mst drop ≤ naturalWeight (tree4 p q) (remaining drop ∘ σ) from by
      rw [(objectives drop).1]
      have seq : ![σ 0,σ 1,σ 2,σ 3] = (σ : Fin 4 → Fin 4) := by funext i; fin_cases i <;> rfl
      have h := lower drop (σ 0) (σ 1) (σ 2) (σ 3)
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) p q
      rwa [seq] at h)

/-- The Euclidean ordered-pair sum is twice the listed unordered-pair total, at the same scale. -/
theorem example_total (drop : Leaf) :
    (∑ i : Fin 4, ∑ j : Fin 4, dist (coord (remaining drop i)) (coord (remaining drop j))) =
      Real.sqrt 2 * (2 * total drop) := by
  have h : ∀ d : Leaf, (∑ i : Fin 4, ∑ j : Fin 4, δ (remaining d i) (remaining d j)) =
      2 * total d := by decide +kernel
  simp_rw [euclidean,← Finset.mul_sum]
  congr 1
  exact_mod_cast h drop

end MetricDiversity

open MetricDiversity

theorem OMA.solution : type_of% @OMA.S_mo_247897.main := by
  refine ⟨fun _ _ _ _ _ _ u _ _ _ h lo hi => distorted u h lo hi,
    coord,δ,euclidean,ultrametric,?_,greedy_skips⟩
  intro i
  have hL := example_isMST i
  have hW := example_total i
  rw [(objectives i).1] at hL
  rw [(objectives i).2] at hW
  simpa only [Nat.cast_ite,Nat.cast_ofNat] using And.intro hL hW
