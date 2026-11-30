import Mathlib

/-!
# Balanced independent sets in even rectangular grids

Source: https://mathoverflow.net/questions/141686
Credit: @Venkat-RJ

Question 2 asks for the balanced independence number of an even rectangular grid
or an even toric grid. This theorem gives the exact answer for every ordinary
rectangular grid with open boundaries. Each vertex is a pair of integer grid
coordinates. Two vertices are adjacent exactly when they differ by one step
in one coordinate. Balance refers to the usual two checkerboard color classes.
The size counts all vertices of the selected set.

Boris Bukh's comment on the original question describes the asymptotic
construction using opposite checkerboard phases on two rectangular regions.
The sharp bound is 2mn minus twice the ceiling of min(m,n)/2.
-/

namespace RectangularIndependence

abbrev Grid (m n : ℕ) := Fin (2*m) × Fin (2*n)

def adjacent {m n : ℕ} (x y : Grid m n) : Prop :=
  (x.1.val - y.1.val + (y.1.val - x.1.val)) + (x.2.val - y.2.val + (y.2.val - x.2.val)) = 1

def independent {m n : ℕ} (s : Finset (Grid m n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ adjacent x y

def parity {m n : ℕ} (x : Grid m n) : Bool := decide (x.1.val % 2 = x.2.val % 2)

def countColor {m n : ℕ} (s : Finset (Grid m n)) (b : Bool) : ℕ :=
  (s.filter (fun x => parity x = b)).card

def balanced {m n : ℕ} (s : Finset (Grid m n)) := countColor s true = countColor s false

def attainable (m n : ℕ) : Set ℕ :=
  {k | ∃ s : Finset (Grid m n), independent s ∧ balanced s ∧ s.card = k}

theorem total_color {m n : ℕ} (s : Finset (Grid m n)) :
    s.card = countColor s true + countColor s false := by
  simp only [countColor]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    cases h : parity x <;> simp [h]
  · exact Finset.disjoint_left.mpr (fun x h k => by
      have a := (Finset.mem_filter.mp h).2
      have b := (Finset.mem_filter.mp k).2
      simp_all)

abbrev Blocks (m n : ℕ) := Fin m × Fin n

def gap (a b : ℕ) : ℕ := a - b + (b - a)

private theorem missing_on_line {n : ℕ} (f : Fin n → Option Bool)
    (link : ∀ i j : Fin n, gap i j = 1 → ∀ a b, f i = some a → f j = some b → a = b)
    (c i : Fin n) (a b : Bool) (hc : f c = some a) (hi : f i = some b) (hne : b ≠ a) :
    ∃ j : Fin n, f j = none ∧ gap j c < gap i c := by
  by_cases eq : i = c
  · subst i
    rw [hc] at hi
    exact (hne (Option.some.inj hi).symm).elim
  have next : ∃ j : Fin n, gap i j = 1 ∧ gap j c < gap i c := by
    have ne : i.val ≠ c.val := fun h => eq (Fin.ext h)
    by_cases h : i.val < c.val
    · refine ⟨⟨i.val+1, by have := c.isLt; omega⟩, ?_, ?_⟩ <;> simp only [gap] <;> omega
    · refine ⟨⟨i.val-1, by have := i.isLt; omega⟩, ?_, ?_⟩ <;> simp only [gap] <;> omega
  obtain ⟨j, near, small⟩ := next
  cases hj : f j with
  | none => exact ⟨j, hj, small⟩
  | some z =>
    have e := link i j near b z hi hj
    subst z
    obtain ⟨k, hk, closer⟩ := missing_on_line f link c j a b hc hj hne
    exact ⟨k, hk, closer.trans small⟩
termination_by gap i c

def holes {m n : ℕ} (f : Blocks m n → Option Bool) : Finset (Blocks m n) :=
  Finset.univ.filter (fun x => f x = none)

def fullOf {m n : ℕ} (f : Blocks m n → Option Bool) (b : Bool) : Finset (Blocks m n) :=
  Finset.univ.filter (fun x => f x = some b)

def consistent {m n : ℕ} (f : Blocks m n → Option Bool) : Prop :=
  ∀ u v : Blocks m n, gap u.1 v.1 + gap u.2 v.2 = 1 →
    ∀ a b, f u = some a → f v = some b → a = b

/-- A clean row and column give a checkerboard phase for which opposite full blocks
inject into pairs of different holes. -/
theorem minority_pairs {m n : ℕ} (f : Blocks m n → Option Bool) (co : consistent f)
    (hm : (holes f).card < m) (hn : (holes f).card < n) :
    ∃ b : Bool, (fullOf f b).card ≤ (holes f).card.choose 2 := by
  classical
  let S := holes f
  obtain ⟨r, hr⟩ : ∃ r : Fin m, r ∉ S.image Prod.fst := by
    by_contra! all
    have eq : S.image Prod.fst = Finset.univ := Finset.eq_univ_of_forall all
    have := Finset.card_image_le (s := S) (f := Prod.fst)
    rw [eq, Finset.card_univ, Fintype.card_fin] at this
    dsimp [S] at this
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c ∉ S.image Prod.snd := by
    by_contra! all
    have eq : S.image Prod.snd = Finset.univ := Finset.eq_univ_of_forall all
    have := Finset.card_image_le (s := S) (f := Prod.snd)
    rw [eq, Finset.card_univ, Fintype.card_fin] at this
    dsimp [S] at this
    omega
  have row (j : Fin n) : f (r,j) ≠ none := fun e =>
    hr (Finset.mem_image.mpr ⟨(r,j), by simpa [S, holes] using e, rfl⟩)
  have col (i : Fin m) : f (i,c) ≠ none := fun e =>
    hc (Finset.mem_image.mpr ⟨(i,c), by simpa [S, holes] using e, rfl⟩)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr (row c))
  have hor (i : Fin m) (j k : Fin n) (h : gap j k = 1) :
      ∀ a b, f (i,j) = some a → f (i,k) = some b → a = b :=
    co (i,j) (i,k) (by simpa [gap] using h)
  have ver (j : Fin n) (i k : Fin m) (h : gap i k = 1) :
      ∀ a b, f (i,j) = some a → f (k,j) = some b → a = b :=
    co (i,j) (k,j) (by simpa [gap] using h)
  have eqr (j : Fin n) : f (r,j) = some b := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr (row j))
    by_contra h
    obtain ⟨z, hz, _⟩ := missing_on_line _ (hor r) c j b d hb hd (fun e => h (e ▸ hd))
    exact row z hz
  have eqc (i : Fin m) : f (i,c) = some b := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr (col i))
    by_contra h
    obtain ⟨z, hz, _⟩ := missing_on_line _ (ver c) r i b d hb hd (fun e => h (e ▸ hd))
    exact col z hz
  let A := fullOf f (!b)
  have witnesses (u : A) : ∃ H V : Blocks m n, H ∈ S ∧ V ∈ S ∧ H.1 = u.val.1 ∧
      V.2 = u.val.2 ∧ gap V.1 r < gap H.1 r := by
    have hu : f u.val = some (!b) := (Finset.mem_filter.mp u.property).2
    obtain ⟨j, hj, _⟩ := missing_on_line _ (hor u.val.1) c u.val.2 b (!b) (eqc _) hu
      (by cases b <;> decide)
    obtain ⟨i, hi, hil⟩ := missing_on_line _ (ver u.val.2) r u.val.1 b (!b) (eqr _) hu
      (by cases b <;> decide)
    exact ⟨(u.val.1,j),(i,u.val.2),by simpa [S,holes] using hj,by simpa [S,holes] using hi,
      rfl,rfl,hil⟩
  choose H V hS vS Hrow Vcol rank using witnesses
  have diff (u : A) : H u ≠ V u := by
    intro eq
    have := rank u
    rw [eq] at this
    omega
  let code (u : A) : S.powersetCard 2 :=
    ⟨{H u,V u}, Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,hS,vS],
      Finset.card_pair (diff u)⟩⟩
  have inj : Function.Injective code := by
    intro u v eq
    have hs : ({H u,V u} : Finset _) = {H v,V v} := congrArg Subtype.val eq
    have ha : H u = H v ∨ H u = V v := by
      have h : H u ∈ ({H v,V v} : Finset _) := hs ▸ Finset.mem_insert_self _ _
      simpa using h
    have hv : V u = H v ∨ V u = V v := by
      have h : V u ∈ ({H v,V v} : Finset _) := hs ▸ (by simp : V u ∈ ({H u,V u} : Finset _))
      simpa using h
    rcases ha with e|e <;> rcases hv with e'|e'
    · exact (diff u (e.trans e'.symm)).elim
    · apply Subtype.ext
      exact Prod.ext ((Hrow u).symm.trans ((congrArg Prod.fst e).trans (Hrow v)))
        ((Vcol u).symm.trans ((congrArg Prod.snd e').trans (Vcol v)))
    · have l := rank u
      rw [e,e'] at l
      exact (Nat.lt_asymm l (rank v)).elim
    · exact (diff u (e.trans e'.symm)).elim
  have size := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, Finset.card_powersetCard] at size
  exact ⟨!b, size⟩

abbrev Corner := Fin 2 × Fin 2
abbrev Pattern := Finset Corner

def place {m n : ℕ} (u : Blocks m n) (t : Corner) : Grid m n :=
  (⟨2*u.1.val+t.1.val, by have := u.1.isLt; have := t.1.isLt; omega⟩,
   ⟨2*u.2.val+t.2.val, by have := u.2.isLt; have := t.2.isLt; omega⟩)

def cellsEquiv (m n : ℕ) : Blocks m n × Corner ≃ Grid m n where
  toFun p := place p.1 p.2
  invFun x := ((⟨x.1.val/2, by have := x.1.isLt; omega⟩,⟨x.2.val/2, by have := x.2.isLt; omega⟩),
    (⟨x.1.val%2, by omega⟩,⟨x.2.val%2, by omega⟩))
  left_inv := by
    rintro ⟨⟨i,j⟩,a,b⟩
    have := a.isLt
    have := b.isLt
    apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext <;> simp only [place] <;> omega
  right_inv := by
    intro x
    apply Prod.ext <;> apply Fin.ext <;> simp only [place] <;> omega

def pattern {m n : ℕ} (s : Finset (Grid m n)) (u : Blocks m n) : Pattern :=
  Finset.univ.filter (fun t => place u t ∈ s)

def colorOf (t : Corner) : Bool := decide (t.1 = t.2)

def numberOf (p : Pattern) (b : Bool) : ℕ := (p.filter (fun t => colorOf t = b)).card

def phase (p : Pattern) : Option Bool := if p.card = 2 then some (decide ((0,0) ∈ p)) else none

def admissible (p : Pattern) : Prop :=
  ∀ t ∈ p, ∀ w ∈ p, ¬ ((t.1 = w.1 ∧ t.2 ≠ w.2) ∨ (t.2 = w.2 ∧ t.1 ≠ w.1))

instance (p : Pattern) : Decidable (admissible p) := by unfold admissible; infer_instance

private theorem local_counts : ∀ p : Pattern, admissible p →
    p.card + (if phase p = none then 1 else 0) ≤ 2 ∧
    ∀ b : Bool, numberOf p b ≤ 2*(if phase p = some b then 1 else 0) +
      (if phase p = none then 1 else 0) := by decide

private theorem local_horizontal : ∀ p q : Pattern, admissible p → admissible q →
    (∀ i : Fin 2, (i,1) ∈ p → (i,0) ∉ q) →
    ∀ a b, phase p = some a → phase q = some b → a = b := by decide

private theorem local_vertical : ∀ p q : Pattern, admissible p → admissible q →
    (∀ j : Fin 2, (1,j) ∈ p → (0,j) ∉ q) →
    ∀ a b, phase p = some a → phase q = some b → a = b := by decide

private theorem local_ok {m n : ℕ} {s : Finset (Grid m n)} (hs : independent s)
    (u : Blocks m n) : admissible (pattern s u) := by
  intro t ht w hw e
  apply hs _ ((Finset.mem_filter.mp ht).2) _ ((Finset.mem_filter.mp hw).2)
  have := t.1.isLt
  have := t.2.isLt
  have := w.1.isLt
  have := w.2.isLt
  rcases e with ⟨h,k⟩|⟨h,k⟩
  all_goals
    simp only [Fin.ext_iff] at h k
    simp only [adjacent,place]
    omega

private theorem local_consistent {m n : ℕ} {s : Finset (Grid m n)} (hs : independent s) :
    consistent (fun u => phase (pattern s u)) := by
  have hor (u v : Blocks m n) (hr : u.1 = v.1) (hc : u.2.val + 1 = v.2.val) :=
    local_horizontal (pattern s u) (pattern s v) (local_ok hs u) (local_ok hs v) (by
      intro i hi hj
      apply hs _ ((Finset.mem_filter.mp hi).2) _ ((Finset.mem_filter.mp hj).2)
      simp only [adjacent,place,hr,Fin.val_one,Fin.val_zero]
      omega)
  have ver (u v : Blocks m n) (hr : u.1.val + 1 = v.1.val) (hc : u.2 = v.2) :=
    local_vertical (pattern s u) (pattern s v) (local_ok hs u) (local_ok hs v) (by
      intro j hi hj
      apply hs _ ((Finset.mem_filter.mp hi).2) _ ((Finset.mem_filter.mp hj).2)
      simp only [adjacent,place,hc,Fin.val_one,Fin.val_zero]
      omega)
  intro u v close a b hu hv
  simp only [gap] at close
  have cases : (u.1.val = v.1.val ∧ u.2.val+1 = v.2.val) ∨
      (u.1.val = v.1.val ∧ v.2.val+1 = u.2.val) ∨
      (u.1.val+1 = v.1.val ∧ u.2.val = v.2.val) ∨
      (v.1.val+1 = u.1.val ∧ u.2.val = v.2.val) := by omega
  rcases cases with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact hor u v (Fin.ext x) y _ _ hu hv
  · exact (hor v u (Fin.ext x.symm) y _ _ hv hu).symm
  · exact ver u v x (Fin.ext y) _ _ hu hv
  · exact (ver v u x (Fin.ext y.symm) _ _ hv hu).symm

private theorem sum_cells {m n : ℕ} (p : Grid m n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ u : Blocks m n, (Finset.univ.filter (fun t : Corner => p (place u t))).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type (fun z : Blocks m n × Corner => if p (place z.1 z.2) then 1 else (0:ℕ))]
  exact ((cellsEquiv m n).sum_comp (fun x => if p x then 1 else (0:ℕ))).symm

private theorem count_cells {m n : ℕ} (s : Finset (Grid m n)) (b : Bool) :
    countColor s b = ∑ u : Blocks m n, numberOf (pattern s u) b := by
  have h := sum_cells (fun x => x ∈ s ∧ parity x = b)
  convert h using 1
  · unfold countColor
    congr 1
    ext x
    simp
  · apply Finset.sum_congr rfl
    intro u _
    unfold numberOf pattern
    rw [Finset.filter_filter]
    congr 1
    ext t
    have := t.1.isLt
    have := t.2.isLt
    simp [colorOf,parity,place,Fin.ext_iff,Nat.mod_eq_of_lt t.1.isLt,Nat.mod_eq_of_lt t.2.isLt]

private theorem total_cells {m n : ℕ} (s : Finset (Grid m n)) :
    s.card = ∑ u : Blocks m n, (pattern s u).card := by
  simpa [pattern] using sum_cells (fun x => x ∈ s)

private theorem pair_cost (k : ℕ) : 2*k.choose 2+k ≤ k*k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.choose_two_right]
    simp only [Nat.add_one_sub_one]
    have := Nat.div_mul_le_self ((k+1)*k) 2
    nlinarith

/-- Upper bound for the total number of selected vertices in any balanced
independent set of an even rectangular grid. -/
theorem rectangle_upper {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (s : Finset (Grid m n))
    (hs : independent s) (hb : balanced s) : s.card ≤ 2*(m*(n-1)+m/2) := by
  let f u := phase (pattern s u)
  let k := (holes f).card
  have holeSum : k = ∑ u : Blocks m n, if f u = none then 1 else 0 := Finset.card_filter _ _
  have cap : s.card + k ≤ 2*(m*n) := calc
    _ = ∑ u : Blocks m n, ((pattern s u).card + (if f u = none then 1 else 0)) := by
      rw [Finset.sum_add_distrib,← holeSum,total_cells]
    _ ≤ ∑ _ : Blocks m n, 2 := Finset.sum_le_sum
      (fun u _ => (local_counts _ (local_ok hs u)).1)
    _ = _ := by simp [Blocks,Nat.mul_comm]
  have same (b : Bool) : s.card = 2*countColor s b := by
    have h := total_color s
    unfold balanced at hb
    cases b <;> omega
  have cap' : s.card + m ≤ 2*(m*n) := by
    by_cases small : k < m
    · obtain ⟨b, bound⟩ := minority_pairs f (local_consistent hs) small (small.trans_le hmn)
      have fullSum : (fullOf f b).card = ∑ u : Blocks m n, if f u = some b then 1 else 0 :=
        Finset.card_filter _ _
      have colorBound : countColor s b ≤ 2*(fullOf f b).card + k := calc
        _ = ∑ u : Blocks m n, numberOf (pattern s u) b := count_cells s b
        _ ≤ ∑ u : Blocks m n, (2*(if f u = some b then 1 else 0) + (if f u = none then 1 else 0)) :=
          Finset.sum_le_sum (fun u _ => (local_counts _ (local_ok hs u)).2 b)
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← fullSum,← holeSum]
      change (fullOf f b).card ≤ k.choose 2 at bound
      have low : s.card ≤ 2*(k*k) := by have := same b; have := pair_cost k; omega
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have prod := Nat.mul_le_mul (show k ≤ m' by omega) (small.le.trans hmn)
      rw [Nat.succ_mul m' n]
      omega
    · omega
  have hN : 0 < n := hm.trans_le hmn
  obtain ⟨n',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [Nat.mul_succ, Nat.add_one_sub_one] at cap' ⊢
  have := same true
  omega

private abbrev Slots (m q : ℕ) := (Fin m × Fin q) ⊕ Fin (m/2)

private def rowPair {m q : ℕ} (b : Bool) : Slots m q → ℕ
  | .inl u => u.1
  | .inr r => if b then r.val else m/2+r.val

private def column {m q : ℕ} (b : Bool) : Slots m q → ℕ
  | .inl u => if b then u.2.val else q+2+u.2.val
  | .inr _ => if b then q else q+1

private def point {m q : ℕ} (b : Bool) (x : Slots m q) : Grid m (q+1) := by
  let j := column b x
  let r := rowPair b x
  have hr : r < m := by
    cases x with
    | inl u => exact u.1.isLt
    | inr i => have := i.isLt; cases b <;> simp [r,rowPair] <;> omega
  have hj : j < 2*(q+1) := by
    cases x with
    | inl u => have := u.2.isLt; cases b <;> simp [j,column] <;> omega
    | inr i => cases b <;> simp [j,column] <;> omega
  exact (⟨2*r + (if b then j%2 else 1-j%2), by cases b <;> simp <;> omega⟩, ⟨j,hj⟩)

private theorem point_color {m q : ℕ} (b : Bool) (x : Slots m q) : parity (point b x) = b := by
  cases b <;> simp [parity,point] <;> omega

private theorem point_key {m q : ℕ} (b : Bool) (x : Slots m q) :
    (point b x).1.val / 2 = rowPair b x ∧ (point b x).2.val = column b x := by
  cases b <;> simp [point] <;> omega

private theorem point_inj {m q : ℕ} (b : Bool) : Function.Injective (@point m q b) := by
  intro x y eq
  have hr : rowPair b x = rowPair b y :=
    (point_key b x).1.symm.trans ((congrArg (fun p : Grid m (q+1) => p.1.val/2) eq).trans (point_key b y).1)
  have hc : column b x = column b y :=
    (point_key b x).2.symm.trans ((congrArg (fun p : Grid m (q+1) => p.2.val) eq).trans (point_key b y).2)
  cases x with
  | inl u =>
    have := u.2.isLt
    cases y with
    | inl v =>
      apply congrArg Sum.inl
      apply Prod.ext (Fin.ext hr)
      apply Fin.ext
      cases b <;> simp [column] at hc <;> omega
    | inr v => cases b <;> simp [column] at hc <;> omega
  | inr u =>
    cases y with
    | inl v => have := v.2.isLt; cases b <;> simp [column] at hc <;> omega
    | inr v =>
      apply congrArg Sum.inr
      apply Fin.ext
      cases b <;> simp [rowPair] at hr <;> omega

private theorem same_color_far {m n : ℕ} (x y : Grid m n) (h : parity x = parity y) : ¬ adjacent x y := by
  simp only [parity,decide_eq_decide] at h
  unfold adjacent
  omega

private theorem halves_far {m q : ℕ} (x y : Slots m q) : ¬ adjacent (point true x) (point false y) := by
  intro e
  have ⟨xr,xc⟩ := point_key true x
  have ⟨yr,yc⟩ := point_key false y
  unfold adjacent at e
  cases x with
  | inl u =>
    have := u.2.isLt
    cases y <;> simp [column] at xc yc <;> omega
  | inr i =>
    have := i.isLt
    cases y with
    | inl u => simp [column] at xc yc; omega
    | inr j => simp [rowPair,column] at xr yr xc yc; omega

private def halfSet (m q : ℕ) (b : Bool) : Finset (Grid m (q+1)) :=
  Finset.univ.image (@point m q b)

private theorem half_card (m q : ℕ) (b : Bool) : (halfSet m q b).card = m*q+m/2 := by
  simp [halfSet,Finset.card_image_of_injective _ (point_inj b),Slots]

theorem rectangle_lower (m n : ℕ) (hn : 0 < n) :
    ∃ s : Finset (Grid m n), independent s ∧ balanced s ∧ s.card = 2*(m*(n-1)+m/2) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let s := halfSet m q true ∪ halfSet m q false
  have mem (x : Grid m (q+1)) (b : Bool) : x ∈ halfSet m q b ↔ ∃ u : Slots m q, point b u = x := by
    simp [halfSet]
  have memColor (x : Grid m (q+1)) (b : Bool) (h : x ∈ halfSet m q b) : parity x = b := by
    obtain ⟨u,rfl⟩ := (mem x b).mp h
    exact point_color b u
  have subset (b : Bool) : s.filter (fun x => parity x = b) = halfSet m q b := by
    ext x
    cases b <;> simp only [s,Finset.mem_filter,Finset.mem_union] <;>
      constructor
    all_goals
      first
      | rintro ⟨h,k⟩; rcases h with h|h <;>
        first | exact h | simpa [memColor x _ h] using k
      | intro h; exact ⟨Or.inr h,memColor x _ h⟩
      | intro h; exact ⟨Or.inl h,memColor x _ h⟩
  have ct (b : Bool) : countColor s b = m*q+m/2 := by rw [countColor,subset,half_card]
  refine ⟨s,?_,(ct true).trans (ct false).symm,?_⟩
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact same_color_far x y ((memColor x true hx).trans (memColor y true hy).symm)
    · obtain ⟨u,rfl⟩ := (mem x true).mp hx
      obtain ⟨v,rfl⟩ := (mem y false).mp hy
      exact halves_far u v
    · obtain ⟨u,rfl⟩ := (mem x false).mp hx
      obtain ⟨v,rfl⟩ := (mem y true).mp hy
      intro e
      apply halves_far v u
      unfold adjacent at e ⊢
      omega
    · exact same_color_far x y ((memColor x false hx).trans (memColor y false hy).symm)
  · rw [total_color,ct,ct]
    simp only [Nat.add_one_sub_one]
    omega

private theorem swap_attainable (m n : ℕ) : attainable m n = attainable n m := by
  have imp (i j k : ℕ) (h : k ∈ attainable i j) : k ∈ attainable j i := by
    obtain ⟨s, hs, hb, hk⟩ := h
    let e := (Equiv.prodComm (Fin (2*i)) (Fin (2*j))).toEmbedding
    let t := s.map e
    have pc (x : Grid i j) : parity (e x) = parity x := by
      simp [e,parity,eq_comm]
    have ct (b : Bool) : countColor t b = countColor s b := by
      simp only [countColor,t,Finset.filter_map,Function.comp_def,pc,Finset.card_map]
    refine ⟨t,?_,(ct true).trans (hb.trans (ct false).symm),by simpa [t] using hk⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    intro bad
    apply hs _ hu _ hv
    simpa [e,adjacent,Nat.add_comm] using bad
  ext k
  exact ⟨imp m n k,imp n m k⟩

/-- The sharp balanced independence number for an even rectangular grid. -/
theorem rectangle_maximum (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) := by
  have ordered (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) :
      IsGreatest (attainable i j) (2*(i*(j-1)+i/2)) := by
    refine ⟨rectangle_lower i j (hi.trans_le hij),?_⟩
    intro k h
    obtain ⟨s, hs, hb, rfl⟩ := h
    exact rectangle_upper hi hij s hs hb
  by_cases h : m ≤ n
  · simpa only [min_eq_left h,max_eq_right h] using ordered m n hm h
  · have h' : n ≤ m := by omega
    rw [swap_attainable m n,min_eq_right h',max_eq_left h']
    exact ordered n m hn h'

end RectangularIndependence

#print axioms RectangularIndependence.rectangle_maximum
