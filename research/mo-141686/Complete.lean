import Mathlib

/-!
# Balanced independent sets in even rectangular and toroidal grids

Source: https://mathoverflow.net/questions/141686
Credit: @Venkat-RJ

For Question 2 we determine the largest total number of vertices of an
independent set with equal numbers of both checkerboard colors. On the
2m by 2n grid with 1 ≤ m ≤ n, the answer is 2mn minus twice the ceiling of
m/2 with open boundaries and 2mn minus 2m with periodic boundaries.

Boris Bukh's comment on the question describes a construction using opposite
checkerboard phases. For prior work on full alternating rows and columns and
on square-lattice isoperimetry, see the references in the accompanying proof notes.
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

namespace ToroidalIndependence

def next {k : ℕ} (i : Fin (2*k)) := finRotate (2*k) i

def cycleIndependent {k : ℕ} (s : Finset (Fin (2*k))) : Prop :=
  ∀ i ∈ s, next i ∉ s

private theorem separated {k : ℕ} (s : Finset (Fin (2*k))) (hs : cycleIndependent s) :
    Disjoint s (s.map (finRotate (2*k)).toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j, h, rfl⟩ := Finset.mem_map.mp hj
  exact hs j h hi

theorem cycle_cap {k : ℕ} (s : Finset (Fin (2*k))) (hs : cycleIndependent s) : s.card ≤ k := by
  have h := Finset.card_le_univ (s ∪ s.map (finRotate (2*k)).toEmbedding)
  rw [Finset.card_union_of_disjoint (separated s hs),Finset.card_map,Fintype.card_fin] at h
  omega

theorem full_alternates {k : ℕ} (s : Finset (Fin (2*k))) (hs : cycleIndependent s)
    (full : s.card = k) (i : Fin (2*k)) : next i ∈ s ↔ i ∉ s := by
  have coverage : s ∪ s.map (finRotate (2*k)).toEmbedding = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (separated s hs),Finset.card_map,full,Fintype.card_fin]
    omega
  constructor
  · intro h hi
    exact hs i hi h
  · intro h
    have mem : next i ∈ s ∪ s.map (finRotate (2*k)).toEmbedding := by rw [coverage]; simp
    rcases Finset.mem_union.mp mem with a|a
    · exact a
    · obtain ⟨j, hj, eq⟩ := Finset.mem_map.mp a
      have : j = i := (finRotate (2*k)).injective eq
      exact (h (this ▸ hj)).elim

private theorem next_inside {k : ℕ} {j : ℕ} (hj : j+1 < 2*k) :
    next (⟨j,by omega⟩ : Fin (2*k)) = ⟨j+1,hj⟩ := by
  have gen (t : ℕ) (ht : j+1 < t) :
      finRotate t ⟨j,by omega⟩ = ⟨j+1,ht⟩ := by
    cases t with
    | zero => omega
    | succ t => exact finRotate_of_lt (by omega)
  exact gen _ hj

theorem full_parity {k : ℕ} (s : Finset (Fin (2*k))) (hs : cycleIndependent s)
    (full : s.card = k) (h0 : 0 < 2*k) (i : Fin (2*k)) :
    (i ∈ s ↔ ((i.val % 2 = 0) ↔ (⟨0,h0⟩ : Fin (2*k)) ∈ s)) := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => simp
  | succ j ih =>
    have h := full_alternates s hs full (⟨j,by omega⟩ : Fin (2*k))
    rw [next_inside hj,ih (by omega)] at h
    by_cases e : j%2=0
    · have ne : (j+1)%2 ≠ 0 := by omega
      simpa [e,ne] using h
    · have eq : (j+1)%2 = 0 := by omega
      simpa [e,eq] using h

end ToroidalIndependence

namespace ToroidalIndependence.Plane

abbrev Point := ℤ × ℤ

def right (p : Point) : Point := (p.1+1,p.2)
def up (p : Point) : Point := (p.1,p.2+1)

def widen (s : Finset Point) := s ∪ s.image right
def square (s : Finset Point) := widen s ∪ (widen s).image up

private theorem width_gain (s : Finset Point) :
    s.card + (s.image Prod.snd).card ≤ (widen s).card := by
  classical
  let Y := s.image Prod.snd
  let fiber (y : Y) := (s.filter (fun p => p.2 = y.val)).image Prod.fst
  have ne (y : Y) : (fiber y).Nonempty := by
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp y.property
    exact ⟨p.1,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,ep⟩,rfl⟩⟩
  let top (y : Y) := (fiber y).max' (ne y)
  have original (y : Y) : (top y,y.val) ∈ s := by
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp ((fiber y).max'_mem (ne y))
    obtain ⟨h,eq⟩ := Finset.mem_filter.mp hp
    simpa [← ep,← eq,top] using h
  have outside (y : Y) : (top y+1,y.val) ∉ s := by
    intro h
    have ht : top y+1 ∈ fiber y := Finset.mem_image.mpr ⟨(top y+1,y.val),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
    have le : top y+1 ≤ top y := (fiber y).le_max' _ ht
    omega
  let tag : s ⊕ Y → widen s := fun x => match x with
    | .inl p => ⟨p.val,Finset.mem_union_left _ p.property⟩
    | .inr y => ⟨(top y+1,y.val),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,original y,rfl⟩)⟩
  have inj : Function.Injective tag := by
    rintro (x|y) (x'|y') h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : widen s => p.val) h))
    · have e : x.val = (top y'+1,y'.val) := congrArg Subtype.val h
      exact (outside y' (e ▸ x.property)).elim
    · have e : x'.val = (top y+1,y.val) := congrArg Subtype.val h.symm
      exact (outside y (e ▸ x'.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : widen s => p.val.2) h))
  simpa only [Fintype.card_sum,Fintype.card_coe] using Fintype.card_le_of_injective tag inj

private theorem height_gain (s : Finset Point) :
    s.card + (s.image Prod.fst).card ≤ (s ∪ s.image up).card := by
  let tr := fun p : Point => (p.2,p.1)
  have it : Function.Injective tr := fun p q h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have h := width_gain (s.image tr)
  have col : (s.image tr).image Prod.snd = s.image Prod.fst := by
    rw [Finset.image_image]; rfl
  have wide : widen (s.image tr) = (s ∪ s.image up).image tr := by
    simp only [widen,Finset.image_union,Finset.image_image]
    rfl
  rw [col,wide,Finset.card_image_of_injective _ it,Finset.card_image_of_injective _ it] at h
  exact h

private theorem new_col (s : Finset Point) (hs : s.Nonempty) :
    (s.image Prod.fst).card + 1 ≤ ((widen s).image Prod.fst).card := by
  let X := s.image Prod.fst
  have hx := hs.image (f := Prod.fst)
  let a := X.max' hx
  obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp (X.max'_mem hx)
  have add : a+1 ∈ (widen s).image Prod.fst := Finset.mem_image.mpr
    ⟨right p,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩),by simp [right,a,ep]⟩
  have notin : a+1 ∉ X := by
    intro e
    have : a+1 ≤ a := X.le_max' _ e
    omega
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_mono Prod.fst (show s ⊆ widen s from Finset.subset_union_left),?_⟩
  intro eq
  apply notin
  change a+1 ∈ s.image Prod.fst
  rw [eq]
  exact add

theorem growth (s : Finset Point) (hs : s.Nonempty) :
    s.card + (s.image Prod.fst).card + (s.image Prod.snd).card + 1 ≤ (square s).card := by
  have a := width_gain s
  have b := height_gain (widen s)
  have c := new_col s hs
  unfold square
  omega

theorem projection_area (s : Finset Point) :
    s.card ≤ (s.image Prod.fst).card*(s.image Prod.snd).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩

end ToroidalIndependence.Plane

namespace ToroidalIndependence
open RectangularIndependence

def torIndependent {m n : ℕ} (s : Finset (Grid m n)) : Prop :=
  ∀ p ∈ s, (next p.1,p.2) ∉ s ∧ (p.1,next p.2) ∉ s

def row {m n : ℕ} (s : Finset (Grid m n)) (i : Fin (2*m)) :=
  Finset.univ.filter (fun j : Fin (2*n) => (i,j) ∈ s)

def col {m n : ℕ} (s : Finset (Grid m n)) (j : Fin (2*n)) :=
  Finset.univ.filter (fun i : Fin (2*m) => (i,j) ∈ s)

theorem row_ok {m n : ℕ} {s : Finset (Grid m n)} (hs : torIndependent s) (i : Fin (2*m)) :
    cycleIndependent (row s i) := by
  intro j hj h
  exact (hs (i,j) (Finset.mem_filter.mp hj).2).2 (Finset.mem_filter.mp h).2

theorem col_ok {m n : ℕ} {s : Finset (Grid m n)} (hs : torIndependent s) (j : Fin (2*n)) :
    cycleIndependent (col s j) := by
  intro i hi h
  exact (hs (i,j) (Finset.mem_filter.mp hi).2).1 (Finset.mem_filter.mp h).2

theorem rows_sum {m n : ℕ} (s : Finset (Grid m n)) : (∑ i, (row s i).card) = s.card := by
  simp only [row,Finset.card_filter]
  rw [← Fintype.sum_prod_type (fun p : Grid m n => if p ∈ s then 1 else (0:ℕ))]
  simp

theorem cols_sum {m n : ℕ} (s : Finset (Grid m n)) : (∑ j, (col s j).card) = s.card := by
  simp only [col,Finset.card_filter]
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p : Grid m n => if p ∈ s then 1 else (0:ℕ))]
  simp

theorem axes {m n : ℕ} {s : Finset (Grid m n)} (hm : 0 < m) (hmn : m ≤ n)
    (hs : torIndependent s) (large : 2*m*(n-1) < s.card) :
    ∃ i j, (row s i).card = n ∧ (col s j).card = m := by
  have ir : ∃ i, (row s i).card = n := by
    by_contra! h
    have h' (i) : (row s i).card ≤ n-1 := by have := cycle_cap _ (row_ok hs i); have := h i; omega
    have c := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h' i)
    rw [rows_sum] at c
    simp at c
    omega
  have ic : ∃ j, (col s j).card = m := by
    by_contra! h
    have h' (j) : (col s j).card ≤ m-1 := by have := cycle_cap _ (col_ok hs j); have := h j; omega
    have c := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h' j)
    rw [cols_sum] at c
    simp at c
    have hn : 0 < n := hm.trans_le hmn
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.add_one_sub_one] at c large
    nlinarith
  obtain ⟨i,hi⟩ := ir
  obtain ⟨j,hj⟩ := ic
  exact ⟨i,j,hi,hj⟩

section Rotate

variable {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]

def rotate (d : Grid m n) : Equiv.Perm (Grid m n) := Equiv.addRight d

def centered (s : Finset (Grid m n)) (d : Grid m n) := s.map (rotate d).symm.toEmbedding

@[simp] theorem centered_mem (s : Finset (Grid m n)) (d x : Grid m n) :
    x ∈ centered s d ↔ x+d ∈ s := by simp [centered,rotate]

theorem centered_ok {s : Finset (Grid m n)} (hs : torIndependent s) (d : Grid m n) :
    torIndependent (centered s d) := by
  rcases d with ⟨di,dj⟩
  intro p hp
  simp only [centered_mem] at hp ⊢
  have h := hs (p+(di,dj)) hp
  simpa [next,finRotate_apply,Prod.fst_add,Prod.snd_add,add_assoc,add_comm,add_left_comm,Prod.mk_add_mk] using h

theorem centered_card (s : Finset (Grid m n)) (d : Grid m n) : (centered s d).card = s.card := by
  simp [centered]

private theorem mod2_add {k : ℕ} [NeZero (2*k)] (x y : Fin (2*k)) :
    (x+y).val%2 = (x.val+y.val)%2 := by
  rw [Fin.val_add]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

private theorem rotate_color (x d : Grid m n) :
    parity (x+d) = (if parity d then parity x else !parity x) := by
  unfold parity
  simp only [Prod.fst_add,Prod.snd_add,mod2_add]
  by_cases a : d.1.val%2 = d.2.val%2 <;> by_cases b : x.1.val%2 = x.2.val%2 <;> simp [a,b] <;> omega

theorem centered_count (s : Finset (Grid m n)) (d : Grid m n) (b : Bool) :
    countColor (centered s d) b = countColor s (if parity d then b else !b) := by
    unfold countColor centered
    rw [Finset.filter_map,Finset.card_map]
    congr 1
    ext x
    simp only [Finset.mem_filter,Function.comp_apply,Equiv.coe_toEmbedding]
    have addback : (rotate d).symm x + d = x := (rotate d).apply_symm_apply x
    have cc := rotate_color ((rotate d).symm x) d
    rw [addback] at cc
    cases e : parity d <;> cases b <;> simp_all
theorem centered_balanced {s : Finset (Grid m n)} (hb : balanced s) (d : Grid m n) :
    balanced (centered s d) := by
  unfold balanced
  rw [centered_count,centered_count]
  cases e : parity d <;> simp [e,balanced] at * <;> tauto

theorem centered_axes (s : Finset (Grid m n)) (d : Grid m n) :
    (row (centered s d) 0).card = (row s d.1).card ∧
    (col (centered s d) 0).card = (col s d.2).card := by
  rcases d with ⟨di,dj⟩
  let d : Grid m n := (di,dj)
  constructor
  · have eq : row (centered s d) 0 = (row s d.1).map (Equiv.addRight d.2).symm.toEmbedding := by
      ext j
      simp [row,centered_mem,Prod.mk_add_mk,d]
    simpa only [Finset.card_map] using congrArg Finset.card eq
  · have eq : col (centered s d) 0 = (col s d.2).map (Equiv.addRight d.1).symm.toEmbedding := by
      ext i
      simp [col,centered_mem,Prod.mk_add_mk,d]
    simpa only [Finset.card_map] using congrArg Finset.card eq

end Rotate

end ToroidalIndependence

namespace ToroidalIndependence
open RectangularIndependence Plane

def lattice {m n : ℕ} (x : Grid m n) : Point := (x.1.val,x.2.val)
def offset (b : Bool) : ℤ := if b then 0 else 1
def encode (e : ℤ) (x : Point) : Point := ((x.1+x.2-e)/2,(x.1-x.2-e)/2)
def face (e : ℤ) (w : Point) : Point := (w.1+w.2+e,w.1-w.2)
def vertex (e : ℤ) (w : Point) : Point := (w.1+w.2+e-1,w.1-w.2)

def near (x y : Point) : Prop :=
  (y.1 = x.1+1 ∧ y.2 = x.2) ∨ (y.1 = x.1-1 ∧ y.2 = x.2) ∨
  (y.1 = x.1 ∧ y.2 = x.2+1) ∨ (y.1 = x.1 ∧ y.2 = x.2-1)

private theorem lattice_inj {m n : ℕ} : Function.Injective (@lattice m n) := by
  intro x y eq
  apply Prod.ext <;> apply Fin.ext
  · have h : (x.1.val : ℤ) = y.1.val := congrArg Prod.fst eq
    omega
  · have h : (x.2.val : ℤ) = y.2.val := congrArg Prod.snd eq
    omega

private theorem vertex_inj (e : ℤ) : Function.Injective (vertex e) := by
  intro x y eq
  have h := congrArg Prod.fst eq
  have k := congrArg Prod.snd eq
  simp [vertex] at h k
  apply Prod.ext <;> omega

private theorem face_decode {m n : ℕ} (b : Bool) (x : Grid m n) (h : parity x = b) :
    face (offset b) (encode (offset b) (lattice x)) = lattice x := by
  cases b <;> simp [parity] at h <;> apply Prod.ext <;> simp [face,encode,offset,lattice] <;> omega

private theorem vertex_near (e : ℤ) (w z : Point)
    (h : z = w ∨ z = right w ∨ z = up w ∨ z = up (right w)) : near (face e w) (vertex e z) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [near,face,vertex,right,up] <;> omega

private theorem corner_of_mem (F : Finset Point) {z : Point} (h : z ∈ square F) :
    ∃ w ∈ F, z = w ∨ z = right w ∨ z = up w ∨ z = up (right w) := by
  rcases Finset.mem_union.mp h with a|a
  · rcases Finset.mem_union.mp a with a|a
    · exact ⟨z,a,Or.inl rfl⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp a
      exact ⟨w,hw,Or.inr (Or.inl rfl)⟩
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp a
    rcases Finset.mem_union.mp ht with a|a
    · exact ⟨t,a,Or.inr (Or.inr (Or.inl rfl))⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp a
      exact ⟨w,hw,Or.inr (Or.inr (Or.inr rfl))⟩

def interior {m n : ℕ} (x : Grid m n) : Prop :=
  1 ≤ x.1.val ∧ x.1.val+1 < 2*m ∧ 1 ≤ x.2.val ∧ x.2.val+1 < 2*n

private theorem inside_neighbor {m n : ℕ} (x : Grid m n) (z : Point) (hi : interior x)
    (hz : near (lattice x) z) : ∃ y : Grid m n, lattice y = z ∧ adjacent x y ∧ parity y = !parity x := by
  obtain ⟨i,j,k,l⟩ := hi
  simp only [near,lattice] at hz
  have hr : 0 ≤ z.1 ∧ z.1 < (2*m : ℕ) := by omega
  have hc : 0 ≤ z.2 ∧ z.2 < (2*n : ℕ) := by omega
  let y : Grid m n := (⟨z.1.toNat,by omega⟩,⟨z.2.toNat,by omega⟩)
  have e : lattice y = z := Prod.ext (Int.toNat_of_nonneg hr.1) (Int.toNat_of_nonneg hc.1)
  refine ⟨y,e,?_,?_⟩
  · unfold adjacent
    change x.1.val-z.1.toNat+(z.1.toNat-x.1.val)+(x.2.val-z.2.toNat+(z.2.toNat-x.2.val)) = 1
    omega
  · unfold parity
    change decide (z.1.toNat%2 = z.2.toNat%2) = !(decide (x.1.val%2 = x.2.val%2))
    by_cases h : x.1.val%2 = x.2.val%2 <;> simp [h] <;> omega

/-- Each opposite-parity vertex of the planar square expansion embeds in an
unoccupied cell when the original selected color stays off the cut boundaries. -/
theorem expansion_bound {m n : ℕ} (s : Finset (Grid m n)) (b : Bool)
    (hs : independent s) (inside : ∀ x ∈ s, parity x = b → interior x) :
    ∃ F : Finset Point, F.card = countColor s b ∧
      (square F).card ≤ (Finset.univ.filter (fun x : Grid m n => parity x = !b ∧ x ∉ s)).card := by
  let A := s.filter (fun x => parity x = b)
  let f (x : Grid m n) := encode (offset b) (lattice x)
  let F := A.image f
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    apply lattice_inj
    exact (face_decode b x (Finset.mem_filter.mp hx).2).symm.trans
      ((congrArg (face (offset b)) eq).trans (face_decode b y (Finset.mem_filter.mp hy).2))
  refine ⟨F,Finset.card_image_iff.mpr inj,?_⟩
  let available := Finset.univ.filter (fun x : Grid m n => parity x = !b ∧ x ∉ s)
  have existsCell (z : square F) : ∃ y : available, lattice y.val = vertex (offset b) z.val := by
    obtain ⟨w,hw,nearby⟩ := corner_of_mem F z.property
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨xs,xc⟩ := Finset.mem_filter.mp hx
    have close := vertex_near (offset b) (f x) z.val nearby
    rw [show face (offset b) (f x) = lattice x from face_decode b x xc] at close
    obtain ⟨y,raw,ad,col⟩ := inside_neighbor x _ (inside x xs xc) close
    exact ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,col.trans (congrArg Bool.not xc),
      fun hh => hs x xs y hh ad⟩⟩,raw⟩
  choose g hg using existsCell
  have gi : Function.Injective g := by
    intro z w h
    apply Subtype.ext
    exact vertex_inj _ ((hg z).symm.trans ((congrArg (fun y : available => lattice y.val) h).trans (hg w)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g gi

end ToroidalIndependence

namespace ToroidalIndependence
open RectangularIndependence

private def bandCol {q : ℕ} (b : Bool) (j : Fin q) := j.val + (if b then 1 else q+2)
private def sample {m q : ℕ} (b : Bool) (v : Fin m × Fin q) : Grid m (q+1) :=
  (⟨2*v.1.val + (if b then bandCol b v.2 % 2 else 1-bandCol b v.2 % 2),
    by have := v.1.isLt; cases b <;> simp <;> omega⟩,
   ⟨bandCol b v.2,by have := v.2.isLt; cases b <;> simp [bandCol] <;> omega⟩)

private theorem sample_color {m q : ℕ} (b : Bool) (v : Fin m × Fin q) : parity (sample b v) = b := by
  cases b <;> simp [parity,sample] <;> omega

private theorem sample_injective {m q : ℕ} (b : Bool) : Function.Injective (@sample m q b) := by
  intro x y h
  have hr := congrArg (fun p : Grid m (q+1) => p.1.val) h
  have hc := congrArg (fun p : Grid m (q+1) => p.2.val) h
  apply Prod.ext <;> apply Fin.ext <;> cases b <;> simp [sample,bandCol] at * <;> omega

private def band (m q : ℕ) (b : Bool) : Finset (Grid m (q+1)) := Finset.univ.image (@sample m q b)

private theorem band_size (m q : ℕ) (b : Bool) : (band m q b).card = m*q := by
  simp [band,Finset.card_image_of_injective _ (sample_injective b)]

private theorem step_cases {k : ℕ} (i : Fin (2*k)) :
    ((next i).val = i.val+1) ∨ (i.val+1 = 2*k ∧ (next i).val = 0) := by
  haveI : NeZero (2*k) := i.neZero
  have h := i.isLt
  have zero := NeZero.pos (2*k)
  rw [show next i = i+1 from finRotate_apply i, Fin.val_add,
    Fin.val_one' (2*k),Nat.mod_eq_of_lt (show 1 < 2*k by omega)]
  by_cases small : i.val+1 < 2*k
  · exact Or.inl (Nat.mod_eq_of_lt small)
  · have e : i.val+1=2*k := by omega
    exact Or.inr ⟨e,by rw [e,Nat.mod_self]⟩

private theorem step_changes {m n : ℕ} (x : Grid m n) :
    parity (next x.1,x.2) = !parity x ∧ parity (x.1,next x.2) = !parity x := by
  have u := step_cases x.1
  have v := step_cases x.2
  by_cases eq : x.1.val%2 = x.2.val%2 <;> simp [parity,eq] <;> omega

private theorem combined_ok (m q : ℕ) :
    torIndependent (band m q true ∪ band m q false) := by
  let S := band m q true ∪ band m q false
  have props (x : Grid m (q+1)) (hx : x ∈ S) :
      (parity x = true ∧ 1 ≤ x.2.val ∧ x.2.val ≤ q) ∨
      (parity x = false ∧ q+2 ≤ x.2.val ∧ x.2.val < 2*(q+1)) := by
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨sample_color true v,by simp [sample,bandCol],by
        have := v.2.isLt; simp [sample,bandCol]⟩
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨sample_color false v,by simp [sample,bandCol],(sample false v).2.isLt⟩
  intro p hp
  have a := props p hp
  obtain ⟨vr,hr⟩ := step_changes p
  constructor
  · intro h
    have b := props _ h
    simp only [vr,Bool.not_eq_true',Bool.not_eq_false'] at b
    rcases a with ⟨a,aa,ab⟩|⟨a,aa,ab⟩ <;> rcases b with ⟨b,ba,bb⟩|⟨b,ba,bb⟩ <;> first | omega | simp_all
  · intro h
    have b := props _ h
    have step := step_cases p.2
    simp only [hr,Bool.not_eq_true',Bool.not_eq_false'] at b
    rcases a with ⟨a,aa,ab⟩|⟨a,aa,ab⟩ <;> rcases b with ⟨b,ba,bb⟩|⟨b,ba,bb⟩ <;> first | omega | simp_all

theorem torus_lower (m n : ℕ) (hn : 0 < n) :
    ∃ s : Finset (Grid m n), torIndependent s ∧ balanced s ∧ s.card=2*m*(n-1) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let s := band m q true ∪ band m q false
  have color (x : Grid m (q+1)) (b : Bool) (h : x ∈ band m q b) : parity x = b := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact sample_color b v
  have each (b : Bool) : countColor s b = m*q := by
    have eq : s.filter (fun x => parity x = b) = band m q b := by
      ext x
      cases b <;> simp only [s,Finset.mem_filter,Finset.mem_union] <;> constructor
      all_goals
        first
        | rintro ⟨h,k⟩; rcases h with h|h <;> first | exact h | simp [color x _ h] at k
        | intro h; exact ⟨Or.inr h,color x _ h⟩
        | intro h; exact ⟨Or.inl h,color x _ h⟩
    exact (congrArg Finset.card eq).trans (band_size _ _ b)
  refine ⟨s,combined_ok m q,(each true).trans (each false).symm,?_⟩
  rw [total_color,each,each]
  simp only [Nat.add_one_sub_one]
  ring

end ToroidalIndependence

namespace ToroidalIndependence
open RectangularIndependence Plane

section
variable {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]

private theorem next_edge {k : ℕ} {i j : Fin (2*k)} (h : i.val+1=j.val) : next i = j := by
  have p (t : ℕ) (i j : Fin t) (h : i.val+1=j.val) : finRotate t i = j := by
    cases t with
    | zero => exact Fin.elim0 i
    | succ t =>
      obtain ⟨i,hi⟩ := i
      change i+1 = j.val at h
      have hlt : i < t := by have := j.isLt; omega
      exact (finRotate_of_lt (n:=t) (k:=i) hlt).trans (Fin.ext h)
  exact p _ i j h

private theorem next_wrap {k : ℕ} [NeZero (2*k)] (i : Fin (2*k)) (h : i.val+1 = 2*k) :
    next i = 0 := by
  have h0 := NeZero.pos (2*k)
  apply Fin.ext
  rw [show next i = i+1 from finRotate_apply i,Fin.val_add]
  have hk : 1 < 2*k := by omega
  rw [Fin.val_one' (2*k),Nat.mod_eq_of_lt hk,h,Nat.mod_self]
  rfl

theorem open_of_toric {s : Finset (Grid m n)} (h : torIndependent s) : independent s := by
  intro x hx y hy ey
  have a := h x hx
  have b := h y hy
  unfold adjacent at ey
  have disj : (x.1.val+1=y.1.val ∧ x.2=y.2) ∨ (y.1.val+1=x.1.val ∧ x.2=y.2) ∨
      (x.1=y.1 ∧ x.2.val+1=y.2.val) ∨ (x.1=y.1 ∧ y.2.val+1=x.2.val) := by
    simp only [Fin.ext_iff]
    omega
  rcases disj with ⟨eq,fix⟩|⟨eq,fix⟩|⟨fix,eq⟩|⟨fix,eq⟩
  · exact a.1 (by simpa [next_edge eq,fix] using hy)
  · exact b.1 (by simpa [next_edge eq,← fix] using hx)
  · exact a.2 (by simpa [next_edge eq,fix] using hy)
  · exact b.2 (by simpa [next_edge eq,← fix] using hx)

private theorem isolated_color {s : Finset (Grid m n)} (hs : torIndependent s)
    (hr : (row s 0).card = n) (hc : (col s 0).card = m) :
    ∃ b, ∀ x ∈ s, parity x = b → interior x := by
  let base := decide (((0,0) : Grid m n) ∈ s)
  have rcolor (j : Fin (2*n)) : ((0,j) ∈ s ↔ parity ((0,j) : Grid m n) = base) := by
    have h := full_parity _ (row_ok hs 0) hr (NeZero.pos (2*n)) j
    simp only [row,Finset.mem_filter,Finset.mem_univ,true_and] at h
    change ((0,j) ∈ s ↔ (j.val%2=0 ↔ ((0,0) : Grid m n) ∈ s)) at h
    by_cases mem : ((0,0) : Grid m n) ∈ s <;> by_cases z : j.val % 2 = 0
    all_goals
      have hz : (0 = j.val % 2) ↔ (j.val % 2 = 0) := eq_comm
      simpa [parity,base,mem,z,hz] using h
  have ccolor (i : Fin (2*m)) : ((i,0) ∈ s ↔ parity ((i,0) : Grid m n) = base) := by
    have h := full_parity _ (col_ok hs 0) hc (NeZero.pos (2*m)) i
    simp only [col,Finset.mem_filter,Finset.mem_univ,true_and] at h
    change ((i,0) ∈ s ↔ (i.val%2=0 ↔ ((0,0) : Grid m n) ∈ s)) at h
    by_cases mem : ((0,0) : Grid m n) ∈ s <;> by_cases z : i.val % 2 = 0
    all_goals
      have hz : (0 = i.val % 2) ↔ (i.val % 2 = 0) := eq_comm
      simpa [parity,base,mem,z,hz] using h
  refine ⟨!base,?_⟩
  rintro ⟨i,j⟩ hh opposite
  have differ : parity ((i,j) : Grid m n) ≠ base := by rw [opposite]; cases base <;> decide
  have ri : i ≠ 0 := by
    rintro rfl
    exact differ ((rcolor j).mp hh)
  have cj : j ≠ 0 := by
    rintro rfl
    exact differ ((ccolor i).mp hh)
  have rlast : i.val+1 ≠ 2*m := by
    intro eq
    have odd : i.val % 2 = 1 := by omega
    have e : parity ((0,j) : Grid m n) = base := by
      cases eb : base <;> cases ej : j.val%2 <;> simp [parity,odd,eb,ej] at opposite ⊢ <;> omega
    have bad := (hs (i,j) hh).1
    rw [next_wrap i eq] at bad
    exact bad ((rcolor j).mpr e)
  have clast : j.val+1 ≠ 2*n := by
    intro eq
    have odd : j.val % 2 = 1 := by omega
    have e : parity ((i,0) : Grid m n) = base := by
      cases eb : base <;> cases ei : i.val%2 <;> simp [parity,odd,eb,ei] at opposite ⊢ <;> omega
    have bad := (hs (i,j) hh).2
    rw [next_wrap j eq] at bad
    exact bad ((ccolor i).mpr e)
  have := i.isLt
  have := j.isLt
  have ri0 : i.val ≠ 0 := fun h => ri (Fin.ext h)
  have cj0 : j.val ≠ 0 := fun h => cj (Fin.ext h)
  unfold interior
  dsimp only
  omega

private theorem all_of_color (b : Bool) :
    countColor (Finset.univ : Finset (Grid m n)) b = 2*m*n := by
  let d : Grid m n := (1,0)
  have pos := NeZero.pos (2*m)
  have hd : parity d = false := by
    simp [d,parity,Fin.val_one' (2*m),Nat.mod_eq_of_lt (show 1<2*m by omega)]
  have h := centered_count (Finset.univ : Finset (Grid m n)) d true
  simp [centered,hd] at h
  have size := total_color (Finset.univ : Finset (Grid m n))
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at size
  change 2*m*(2*n) = _ at size
  cases b <;> nlinarith

private theorem complement_count (s : Finset (Grid m n)) (b : Bool) :
    (Finset.univ.filter (fun x : Grid m n => parity x = b ∧ x ∉ s)).card + countColor s b = 2*m*n := by
  let X := Finset.univ.filter (fun x : Grid m n => parity x = b)
  have h := Finset.card_sdiff_add_card_inter X s
  have i : X ∩ s = s.filter (fun x => parity x = b) := by
    ext x; simp [X,and_comm]
  have j : X \ s = Finset.univ.filter (fun x : Grid m n => parity x = b ∧ x ∉ s) := by
    ext x; simp [X]
  rw [i,j] at h
  exact h.trans (all_of_color b)

private theorem product_bound (a b k : ℕ) (h : a+b ≤ 2*k) : a*b ≤ k*k := by
  have q := Nat.mul_le_mul h h
  zify at q ⊢
  nlinarith [sq_nonneg ((a:ℤ)-b)]

theorem torus_upper (hm : 0 < m) (hmn : m ≤ n) (s : Finset (Grid m n))
    (hs : torIndependent s) (hb : balanced s) : s.card ≤ 2*m*(n-1) := by
  by_contra! large
  obtain ⟨i,j,hr,hc⟩ := axes hm hmn hs large
  let t := centered s (i,j)
  have eq : t.card = s.card := centered_card _ _
  have th := centered_ok hs (i,j)
  have tb := centered_balanced hb (i,j)
  obtain ⟨er,ec⟩ := centered_axes s (i,j)
  obtain ⟨b,inside⟩ := isolated_color th (er.trans hr) (ec.trans hc)
  obtain ⟨F,hF,up⟩ := expansion_bound t b (open_of_toric th) inside
  change countColor t true = countColor t false at tb
  have same : countColor t (!b) = countColor t b := by cases b; exact tb; exact tb.symm
  have twice : t.card = 2*F.card := by
    have ht := total_color t
    rw [hF]
    cases b <;> omega
  have Nh := complement_count t (!b)
  rw [same,← hF] at Nh
  have hf : F.Nonempty := Finset.card_pos.mp (by omega)
  have growth := Plane.growth F hf
  have area := Plane.projection_area F
  have big : m*(n-1) < F.card := by
    rw [show 2*m*(n-1)=2*(m*(n-1)) by ring] at large
    omega
  have needed : 2*m ≤ (F.image Prod.fst).card+(F.image Prod.snd).card+1 := by
    by_contra! h
    have lo : (F.image Prod.fst).card+(F.image Prod.snd).card ≤ 2*(m-1) := by omega
    have small := product_bound _ _ _ lo
    have mult := Nat.mul_le_mul (show m-1 ≤ m by omega) (show m-1 ≤ n-1 by omega)
    omega
  have hn := hm.trans_le hmn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.add_one_sub_one,Nat.mul_succ] at big Nh
  rw [Nat.mul_assoc] at Nh
  omega

end

end ToroidalIndependence

namespace ToroidalIndependence
open RectangularIndependence

def torAttainable (m n : ℕ) : Set ℕ :=
  {k | ∃ s : Finset (Grid m n), torIndependent s ∧ balanced s ∧ s.card = k}

private theorem torSwap (m n : ℕ) : torAttainable m n = torAttainable n m := by
  have imp (i j k : ℕ) (h : k ∈ torAttainable i j) : k ∈ torAttainable j i := by
    obtain ⟨s, hs, hb, hk⟩ := h
    let e := (Equiv.prodComm (Fin (2*i)) (Fin (2*j))).toEmbedding
    let t := s.map e
    have pc (x : Grid i j) : parity (e x) = parity x := by simp [e,parity,eq_comm]
    have ct (b : Bool) : countColor t b = countColor s b := by
      simp only [countColor,t,Finset.filter_map,Function.comp_def,pc,Finset.card_map]
    refine ⟨t,?_,(ct true).trans (hb.trans (ct false).symm),by simpa [t] using hk⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    have old := hs u hu
    change ((next u.2,u.1) ∉ t ∧ (u.2,next u.1) ∉ t)
    constructor
    · intro a
      obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp a
      have vEq : v = (u.1,next u.2) := e.injective eq
      exact old.2 (vEq ▸ hv)
    · intro a
      obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp a
      have vEq : v = (next u.1,u.2) := e.injective eq
      exact old.1 (vEq ▸ hv)
  ext k
  exact ⟨imp m n k,imp n m k⟩

theorem torus_maximum (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    IsGreatest (torAttainable m n) (2*min m n*(max m n-1)) := by
  have ordered (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) :
      IsGreatest (torAttainable i j) (2*i*(j-1)) := by
    haveI : NeZero (2*i) := ⟨by omega⟩
    haveI : NeZero (2*j) := ⟨by omega⟩
    refine ⟨torus_lower i j (hi.trans_le hij),?_⟩
    intro k h
    obtain ⟨s, hs, hb, rfl⟩ := h
    exact torus_upper hi hij s hs hb
  by_cases h : m ≤ n
  · simpa only [min_eq_left h,max_eq_right h] using ordered m n hm h
  · have h' : n ≤ m := by omega
    rw [torSwap m n,min_eq_right h',max_eq_left h']
    exact ordered n m hn h'

end ToroidalIndependence

open RectangularIndependence ToroidalIndependence

theorem balanced_grid_maxima : ∀ m n : ℕ, 0 < m → 0 < n →
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) ∧
    IsGreatest (torAttainable m n) (2*min m n*(max m n-1)) := fun m n hm hn =>
  ⟨RectangularIndependence.rectangle_maximum m n hm hn,
   ToroidalIndependence.torus_maximum m n hm hn⟩

#print axioms balanced_grid_maxima
