import Mathlib


/-!
# A linear grid bound for the zero-area-free polygon problem

The construction has an integer base row and two exceptional points directly
above and below a missing point in that row. The signed area of each lobe of a
proper crossing is the determinant of its two sides divided by two.
-/

namespace GridPolygons

abbrev Point := ℝ × ℝ

def det (u v : Point) : ℝ := u.1*v.2-u.2*v.1

def orient (a b c : Point) : ℝ := det (b-a) (c-a)

def blend (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

def proper (a b c d : Point) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

def base (x : ℝ) : Point := (x,1)
def low : Point := (1,0)
def high (m : ℕ) : Point := (1,m)
def crossing : Point := (1,1)

/-- The base x-coordinates are all integers from 0 through n−2 apart from 1. -/
def sites (n : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range (n-1)).erase 1).image fun i => (i,1)) ∪ {(1,0),(1,n)}

theorem sites_card {n : ℕ} (hn : 4 ≤ n) : (sites n).card = n := by
  have h1 : 1 ∈ Finset.range (n-1) := Finset.mem_range.mpr (by omega)
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [sites,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x,(1:ℕ))) from
      fun _ _ h => congrArg Prod.fst h),Finset.card_erase_of_mem h1,Finset.card_range]
    simp [hn0.symm]
    omega
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    simp [hn1.symm] at hz'

theorem sites_fit {n : ℕ} (hn : 4 ≤ n) {v : ℕ × ℕ} (hv : v ∈ sites n) :
    v.1 ≤ n ∧ v.2 ≤ n := by
  rw [sites,Finset.mem_union] at hv
  rcases hv with hv | hv
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have hh := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    dsimp; omega
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> dsimp <;> omega

theorem upper_lobe (n : ℕ) (x : ℝ) :
    |orient crossing (high n) (base x)| = |(n:ℝ)-1| * |x-1| := by
  simp [orient,det,crossing,high,base,abs_mul]

theorem lower_lobe (x : ℝ) : |orient crossing low (base x)| = |x-1| := by
  simp [orient,det,crossing,low,base]

/-- For any choice of the two base neighbors, the upper twice-area exceeds the
lower twice-area. Positivity also excludes a vanished lobe. -/
theorem unequal_lobes {n a b : ℕ} (hn : 4 ≤ n) (ha : a ≠ 1) (hb : b ≠ 1)
    (hlimit : b ≤ n-2) :
    0 < |orient crossing low (base b)| ∧
    |orient crossing low (base b)| < |orient crossing (high n) (base a)| := by
  rw [lower_lobe,upper_lobe]
  have hpos : (0:ℝ) < |(b:ℝ)-1| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hb))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have left : |(b:ℝ)-1| < (n:ℝ)-1 := by
    rw [abs_lt]
    have hb' : b+2 ≤ n := by omega
    have bh : (b:ℝ)+2 ≤ n := by exact_mod_cast hb'
    have nh : (4:ℝ) ≤ n := by exact_mod_cast hn
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]
  have right : (1:ℝ) ≤ |(a:ℝ)-1| := by
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · norm_num
    · have ha' : 2 ≤ a := by omega
      have ha'' : (2:ℝ) ≤ a := by exact_mod_cast ha'
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hn')]
  exact ⟨hpos,left.trans_le (le_mul_of_one_le_right (sub_nonneg.mpr hn') right)⟩

end GridPolygons

namespace GridPolygons

/-- A proper crossing is a transverse intersection in the interior of both
segments. The accompanying orientation predicate is the usual side test. -/
def crosses (a b c d : Point) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ blend a b s = blend c d t ∧ det (b-a) (d-c) ≠ 0

/-- Two distinct x-coordinates on each of two distinct horizontal rows give
a self-crossing quadrilateral with equal, positive triangular areas. -/
theorem two_rows {a b c d y z : ℝ} (hab : a < b) (hcd : c < d) (hy : y < z) :
    ∃ x : Point, crosses (a,y) (d,z) (b,y) (c,z) ∧
      |orient (a,y) (c,z) x| = |orient (b,y) (d,z) x| ∧ 0 < |orient (a,y) (c,z) x| := by
  let D := (b-a)+(d-c)
  have hD : 0 < D := by dsimp [D]; linarith
  let t := (b-a)/D
  have ht : 0 < t := div_pos (sub_pos.mpr hab) hD
  have ht1 : t < 1 := by change (b-a)/D < 1; rw [div_lt_one hD]; dsimp [D]; linarith
  have hmul : t*D = b-a := div_mul_cancel₀ _ hD.ne'
  have eq : blend (a,y) (d,z) t = blend (b,y) (c,z) t := by
    apply Prod.ext
    · dsimp [blend]; dsimp [D] at hmul; linarith only [hmul]
    · rfl
  have hdet : det ((d,z)-(a,y)) ((c,z)-(b,y)) = D*(z-y) := by
    dsimp [det,D]; ring
  let x := blend (a,y) (d,z) t
  refine ⟨x,⟨t,t,ht,ht1,ht,ht1,eq,by rw [hdet]; exact (mul_pos hD (sub_pos.mpr hy)).ne'⟩,?_⟩
  have l : orient (a,y) (c,z) x = -(t*(d-c)*(z-y)) := by
    dsimp [orient,det,x,blend]; ring
  have r : orient (b,y) (d,z) x = t*(d-c)*(z-y) := by
    change orient (b,y) (d,z) (blend (a,y) (d,z) t) = _
    rw [eq]; dsimp [orient,det,blend]; ring
  rw [l,r,abs_neg]
  exact ⟨rfl,abs_pos.mpr (mul_pos (mul_pos ht (sub_pos.mpr hcd)) (sub_pos.mpr hy)).ne'⟩

/-- A four-point obstruction written solely in terms of distinct grid rows. -/
def badRows {m : ℕ} (S : Finset (Fin (m+1) × Fin (m+1))) : Prop :=
  ∃ y z a b c d, y < z ∧ a < b ∧ c < d ∧ (a,y) ∈ S ∧ (b,y) ∈ S ∧ (c,z) ∈ S ∧ (d,z) ∈ S

def row {m : ℕ} (S : Finset (Fin (m+1) × Fin (m+1))) (y : Fin (m+1)) :=
  Finset.univ.filter (fun x => (x,y) ∈ S)

private theorem two_entries {m : ℕ} {S : Finset (Fin (m+1) × Fin (m+1))} {y}
    (h : 1 < (row S y).card) : ∃ a b, a < b ∧ (a,y) ∈ S ∧ (b,y) ∈ S := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
  have ha' : (a,y) ∈ S := (Finset.mem_filter.mp ha).2
  have hb' : (b,y) ∈ S := (Finset.mem_filter.mp hb).2
  rcases lt_or_gt_of_ne hab with lt | gt
  · exact ⟨a,b,lt,ha',hb'⟩
  · exact ⟨b,a,gt,hb',ha'⟩

private theorem at_most_one {m : ℕ} {S : Finset (Fin (m+1) × Fin (m+1))} (ok : ¬ badRows S)
    {y z} (hy : 1 < (row S y).card) (hz : 1 < (row S z).card) : y = z := by
  by_contra ne
  obtain ⟨a,b,ab,ha,hb⟩ := two_entries hy
  obtain ⟨c,d,cd,hc,hd⟩ := two_entries hz
  rcases lt_or_gt_of_ne ne with h | h
  · exact ok ⟨y,z,a,b,c,d,h,ab,cd,ha,hb,hc,hd⟩
  · exact ok ⟨z,y,c,d,a,b,h,cd,ab,hc,hd,ha,hb⟩

theorem grid_lower_bound {m : ℕ} (S : Finset (Fin (m+1) × Fin (m+1))) (ok : ¬ badRows S) :
    S.card ≤ 2*m+1 := by
  let Y : Finset (Fin (m+1)) := Finset.univ
  have sum_eq : S.card = ∑ y ∈ Y, (row S y).card := by
    classical
    calc
      S.card = ∑ y ∈ Y, (S.filter (fun p => p.2 = y)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        have he : S.filter (fun p => p.2 = y) = (row S y).image (fun x => (x,y)) := by
          ext ⟨x,z⟩
          simp [row,eq_comm,and_comm]; rintro rfl; rfl
        rw [he,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  rw [sum_eq]
  by_cases hex : ∃ y, 1 < (row S y).card
  · obtain ⟨y,hy⟩ := hex
    have hyY : y ∈ Y := Finset.mem_univ y
    rw [← Finset.sum_erase_add _ _ hyY]
    have hsmall : ∑ z ∈ Y.erase y, (row S z).card ≤ ∑ _z ∈ Y.erase y, 1 := by
      apply Finset.sum_le_sum
      intro z hz
      by_contra! big
      exact (Finset.ne_of_mem_erase hz) (at_most_one ok big hy)
    have count : (Y.erase y).card = m := by simp [Y,Finset.card_erase_of_mem hyY]
    have hlarge := (row S y).card_le_univ
    simp only [Finset.sum_const,smul_eq_mul,mul_one,count] at hsmall
    simp only [Fintype.card_fin] at hlarge
    omega
  · push Not at hex
    have hsmall := Finset.sum_le_sum (s := Y) (fun z _ => hex z)
    simpa [Y] using hsmall.trans (by simp [Y]; omega)

end GridPolygons

namespace GridPolygons

inductive Label
  | basePoint (x : ℕ)
  | bottom
  | top
deriving DecidableEq

def pos (n : ℕ) : Label → Point
  | .basePoint x => base x
  | .bottom => low
  | .top => high n

def connector (x y : Label) : Prop :=
  (x = .bottom ∧ y = .top) ∨ (x = .top ∧ y = .bottom)

def horizontal (x y : Label) : Prop :=
  ∃ a b, x = .basePoint a ∧ y = .basePoint b

private theorem if_shared {a b c : Point} {s t : ℝ} (hs : 0 < s)
    (h : blend a b s = blend a c t) : det (b-a) (c-a) = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [blend] at hx hy
  have hx' : s*(b.1-a.1) = t*(c.1-a.1) := by linarith
  have hy' : s*(b.2-a.2) = t*(c.2-a.2) := by linarith
  have hd : s * det (b-a) (c-a) = 0 := by
    dsimp [det]; linear_combination (c.2-a.2)*hx' - (c.1-a.1)*hy'
  exact (mul_eq_zero.mp hd).resolve_left hs.ne'

theorem crosses_swap_left {a b c d : Point} (h : crosses a b c d) : crosses b a c d := by
  obtain ⟨s,t,s0,s1,t0,t1,h,hd⟩ := h
  refine ⟨1-s,t,by linarith,by linarith,t0,t1,?_,?_⟩
  · convert h using 1; apply Prod.ext <;> dsimp [blend] <;> ring
  · have : det (a-b) (d-c) = -det (b-a) (d-c) := by dsimp [det]; ring
    simpa only [this,neg_ne_zero] using hd

theorem crosses_symm {a b c d : Point} (h : crosses a b c d) : crosses c d a b := by
  obtain ⟨s,t,s0,s1,t0,t1,h,hd⟩ := h
  refine ⟨t,s,t0,t1,s0,s1,h.symm,?_⟩
  have : det (d-c) (b-a) = -det (b-a) (d-c) := by dsimp [det]; ring
  rwa [this,neg_ne_zero]

private theorem distinct_first {a b c d : Point} (h : crosses a b c d) : a ≠ c := by
  rintro rfl
  obtain ⟨s,t,hs,_,_,_,h,hd⟩ := h
  exact hd (if_shared hs h)

private theorem distinct_four {a b c d : Point} (h : crosses a b c d) :
    a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d :=
  ⟨distinct_first h, distinct_first (crosses_swap_left h),
   (distinct_first (crosses_swap_left (crosses_symm h))).symm,
   (distinct_first (crosses_swap_left (crosses_symm (crosses_swap_left h)))).symm⟩

/-- In every proper crossing of any polygon on these sites, one edge joins the
two off-row vertices and the other runs along the base row. -/
theorem classify_crossing {n : ℕ} (hn : 1 < n) (a b c d : Label)
    (hc : crosses (pos n a) (pos n b) (pos n c) (pos n d)) :
    (connector a b ∧ horizontal c d) ∨ (horizontal a b ∧ connector c d) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := distinct_four hc
  obtain ⟨s,t,hs,hs',ht,ht',eq,hd⟩ := hc
  have hy := congrArg Prod.snd eq
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have sH := mul_pos hs (sub_pos.mpr hn')
  have tH := mul_pos ht (sub_pos.mpr hn')
  have sH' := mul_pos (sub_pos.mpr hs') (sub_pos.mpr hn')
  have tH' := mul_pos (sub_pos.mpr ht') (sub_pos.mpr hn')
  clear eq
  cases a <;> cases b <;> cases c <;> cases d
  all_goals try solve | simp [connector,horizontal]
  all_goals exfalso
  all_goals first
    | exact h₁ rfl
    | exact h₂ rfl
    | exact h₃ rfl
    | exact h₄ rfl
    | (apply hd; solve | simp [pos,base,low,high,det])
    | dsimp [pos,base,low,high,blend] at hy
      linarith only [hy,hs,ht,hs',ht',sH,tH,sH',tH',hn']

theorem a_crossing_exists {n : ℕ} (hn : 4 ≤ n) :
    crosses low (high n) (base 0) (base 2) := by
  have hr : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  refine ⟨1/(n:ℝ),1/2,by positivity,by rw [div_lt_one (by positivity)]; exact hr,
    by norm_num,by norm_num,?_,?_⟩
  · apply Prod.ext <;> dsimp [blend,base,high,low] <;> field_simp <;> ring
  · dsimp [det,high,low,base]; nlinarith

end GridPolygons

namespace GridPolygons

/-- All points of the row y=1 plus a point above and below its middle. -/
def compact (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m+1)).image fun x => (x,1)) ∪ {(m/2,0),(m/2,m)}

theorem compact_card {m : ℕ} (hm : 4 ≤ m) : (compact m).card = m+3 := by
  have h : m ≠ 0 := by omega
  have h' : m ≠ 1 := by omega
  rw [compact,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x,(1:ℕ))) from
      fun _ _ e => congrArg Prod.fst e),Finset.card_range]
    simp [h.symm]
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    simp [h'.symm] at hz'

theorem compact_fit {m : ℕ} (hm : 4 ≤ m) {p : ℕ × ℕ} (h : p ∈ compact m) :
    p.1 ≤ m ∧ p.2 ≤ m := by
  rw [compact,Finset.mem_union] at h
  rcases h with h | h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hx
    dsimp; omega
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> dsimp <;> omega

/-- The two unsigned twice-areas differ for all distinct base neighbors.
A neighbor directly at the crossing simply gives an area of zero on that side. -/
theorem compact_unequal {m a b : ℕ} (hm : 4 ≤ m) (ha : a ≤ m) (hb : b ≤ m) (hne : a ≠ b) :
    |(m:ℝ)-1| * |(a:ℝ)-((m/2:ℕ):ℝ)| ≠ |(b:ℝ)-((m/2:ℕ):ℝ)| := by
  let q := m/2
  have hr : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  change ((m:ℝ)-1)*|(a:ℝ)-(q:ℝ)| ≠ |(b:ℝ)-(q:ℝ)|
  by_cases eq : a=q
  · subst a
    simp only [sub_self,abs_zero,mul_zero]
    exact (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne.symm))).ne
  · have dist : (1:ℝ) ≤ |(a:ℝ)-(q:ℝ)| := by
      rcases lt_or_gt_of_ne eq with h | h
      · have h' : (a:ℝ)+1 ≤ q := by exact_mod_cast (show a+1 ≤ q by omega)
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h' : (q:ℝ)+1 ≤ a := by exact_mod_cast (show q+1 ≤ a by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    have gap₁ : q+2 ≤ b+m := by dsimp [q]; omega
    have gap₂ : b+2 ≤ q+m := by dsimp [q]; omega
    have g₁ : (q:ℝ)+2 ≤ (b:ℝ)+m := by exact_mod_cast gap₁
    have g₂ : (b:ℝ)+2 ≤ (q:ℝ)+m := by exact_mod_cast gap₂
    have small : |(b:ℝ)-(q:ℝ)| < (m:ℝ)-1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (small.trans_le (le_mul_of_one_le_right (sub_nonneg.mpr hr) dist)).ne'

end GridPolygons

namespace GridPolygons

/-- There is at most one triangular cell in each open half-plane. Its
horizontal width is an integer, even when the two exceptional vertices are
adjacent: their joining edge meets the row at the integer x-coordinate 1. -/
theorem separated_areas {h w u v : ℕ} (hw : w < h) (hv : v ≤ w) (hp : 0 < u) :
    v < h*u := by
  exact (hv.trans_lt hw).trans_le (Nat.le_mul_of_pos_right h hp)

theorem triangle_area {x y k h : ℝ} :
    |orient (base x) (base y) (k,1+h)| = |y-x| * |h| := by
  simp [orient,det,base,abs_mul]

theorem widths_differ {n : ℕ} (hn : 4 ≤ n) {a b c d : ℕ} (_ha : a ≤ n-2)
    (_hb : b ≤ n-2) (hab : a ≠ b) (hc : c ≤ n-2) (hd : d ≤ n-2) :
    |orient (base c) (base d) low| < |orient (base a) (base b) (high n)| := by
  have nh : (4:ℝ) ≤ n := by exact_mod_cast hn
  have up : (1:ℝ) ≤ |(b:ℝ)-(a:ℝ)| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  have limc : (c:ℝ)+2 ≤ n := by exact_mod_cast (show c+2 ≤ n by omega)
  have limd : (d:ℝ)+2 ≤ n := by exact_mod_cast (show d+2 ≤ n by omega)
  have small : |(d:ℝ)-(c:ℝ)| < (n:ℝ)-1 := by
    rw [abs_lt]; constructor <;>
      linarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) c]
  have loweq : |orient (base c) (base d) low| = |(d:ℝ)-(c:ℝ)| := by
    simp [orient,det,base,low,abs_sub_comm]
  have hieq : |orient (base a) (base b) (high n)| = |(b:ℝ)-(a:ℝ)| *((n:ℝ)-1) := by
    simp [orient,det,base,high,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)-1 by linarith)]
  rw [loweq,hieq]
  exact small.trans_le (le_mul_of_one_le_left (by linarith) up)

end GridPolygons

namespace GridPolygons

open Set

/-- Coordinates relative to horizontal and vertical legs w and h, with the
crossing at the origin. Signs of the two legs need not be positive. -/
def cell (w h : ℝ) : Set Point :=
  {p | 0 < p.1/w ∧ 0 < p.2/h ∧ p.1/w+p.2/h < 1}

def closedCell (w h : ℝ) : Set Point :=
  {p | 0 ≤ p.1/w ∧ 0 ≤ p.2/h ∧ p.1/w+p.2/h ≤ 1}

def wall (w h : ℝ) : Set Point := closedCell w h \ cell w h

theorem cell_open (w h : ℝ) : IsOpen (cell w h) := by
  exact (isOpen_lt continuous_const (continuous_fst.div_const w)).inter
    ((isOpen_lt continuous_const (continuous_snd.div_const h)).inter
      (isOpen_lt ((continuous_fst.div_const w).add (continuous_snd.div_const h)) continuous_const))

theorem closedCell_closed (w h : ℝ) : IsClosed (closedCell w h) := by
  exact (isClosed_le continuous_const (continuous_fst.div_const w)).inter
    ((isClosed_le continuous_const (continuous_snd.div_const h)).inter
      (isClosed_le ((continuous_fst.div_const w).add (continuous_snd.div_const h)) continuous_const))

theorem cell_convex (w h : ℝ) : Convex ℝ (cell w h) := by
  let x : Point →ₗ[ℝ] ℝ := w⁻¹ • LinearMap.fst ℝ ℝ ℝ
  let y : Point →ₗ[ℝ] ℝ := h⁻¹ • LinearMap.snd ℝ ℝ ℝ
  have cv := (convex_halfSpace_gt x.isLinear 0).inter
    ((convex_halfSpace_gt y.isLinear 0).inter (convex_halfSpace_lt (x+y).isLinear 1))
  simpa [x,y,cell,div_eq_inv_mul,Set.inter_def] using cv

private theorem cell_sub (w h : ℝ) : cell w h ⊆ closedCell w h :=
  fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩

/-- A triangular cell whose sides belong to a polygon trace is a genuine
connected component of its complement if no other trace crosses its interior. -/
theorem cell_component {w h : ℝ} {T : Set Point} (sides : wall w h ⊆ T)
    (clear : Disjoint (cell w h) T) {x : Point} (inside : x ∈ cell w h) :
    connectedComponentIn Tᶜ x = cell w h := by
  have dis : cell w h ⊆ Tᶜ := Set.disjoint_left.mp clear
  apply Set.Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (cell_open w h)
      ⟨x,mem_connectedComponentIn (dis inside),inside⟩
    rintro p ⟨hc,hp⟩
    by_contra outside
    have wallmem : p ∈ wall w h :=
      ⟨closure_minimal (cell_sub w h) (closedCell_closed w h) hc,outside⟩
    exact (connectedComponentIn_subset Tᶜ x hp) (sides wallmem)
  · exact (cell_convex w h).isPreconnected.subset_connectedComponentIn inside dis

def edge (a b : Point) : Set Point := {p | ∃ t ∈ Icc (0:ℝ) 1, p = blend a b t}

private theorem edge_rev (a b : Point) : edge a b = edge b a := by
  apply Set.Subset.antisymm <;> rintro p ⟨t,ht,rfl⟩ <;>
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by apply Prod.ext <;> dsimp [blend] <;> ring⟩

theorem wall_edges {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) :
    wall w h = edge (0,0) (w,0) ∪ edge (0,0) (0,h) ∪ edge (w,0) (0,h) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨hx,hy,hs⟩,hn⟩
    change ¬(0 < x/w ∧ 0 < y/h ∧ x/w+y/h < 1) at hn
    change 0 ≤ x/w at hx
    change 0 ≤ y/h at hy
    change x/w+y/h ≤ 1 at hs
    by_cases zeroX : x/w = 0
    · have zx : x=0 := (div_eq_zero_iff.mp zeroX).resolve_right hw
      exact Or.inl (Or.inr ⟨y/h,⟨hy,by linarith⟩,by apply Prod.ext <;> simp [blend,zx,hh]⟩)
    by_cases zeroY : y/h = 0
    · have zy : y=0 := (div_eq_zero_iff.mp zeroY).resolve_right hh
      exact Or.inl (Or.inl ⟨x/w,⟨hx,by linarith⟩,by apply Prod.ext <;> simp [blend,zy,hw]⟩)
    have sum : x/w + y/h = 1 := le_antisymm hs (by
      by_contra! hlt; exact hn ⟨lt_of_le_of_ne hx (Ne.symm zeroX),lt_of_le_of_ne hy (Ne.symm zeroY),hlt⟩)
    refine Or.inr ⟨y/h,⟨hy,by linarith⟩,?_⟩
    have hx' : 1-y/h = x/w := by linarith
    apply Prod.ext <;> simp [blend,hx',hw,hh]
  · rintro ((⟨t,ht,eq⟩ | ⟨t,ht,eq⟩) | ⟨t,ht,eq⟩) <;>
      have eqx := congrArg Prod.fst eq <;> have eqy := congrArg Prod.snd eq <;>
      simp [blend] at eqx eqy <;>
      simp [wall,closedCell,cell,eqx,eqy,hw,hh,ht.1,ht.2,sub_nonneg.mpr ht.2]

end GridPolygons

namespace GridPolygons

open Set

def baseLine (l r : ℝ) : Set Point := {p | p.2=0 ∧ l ≤ p.1 ∧ p.1 ≤ r}
def polygonWalls (w h v k l r : ℝ) : Set Point := wall w h ∪ wall v k ∪ baseLine l r
def solid (w h v k l r : ℝ) : Set Point := closedCell w h ∪ closedCell v k ∪ baseLine l r

private theorem closed_above {w h : ℝ} (hh : 0 < h) {p : Point} (hp : p ∈ closedCell w h) :
    0 ≤ p.2 := by simpa using (le_div_iff₀ hh).mp hp.2.1

private theorem closed_below {w h : ℝ} (hh : h < 0) {p : Point} (hp : p ∈ closedCell w h) :
    p.2 ≤ 0 := by simpa using (le_div_iff_of_neg hh).mp hp.2.1

private theorem open_above {w h : ℝ} (hh : 0 < h) {p : Point} (hp : p ∈ cell w h) :
    0 < p.2 := by simpa using (lt_div_iff₀ hh).mp hp.2.1

private theorem open_below {w h : ℝ} (hh : h < 0) {p : Point} (hp : p ∈ cell w h) :
    p.2 < 0 := by simpa using (lt_div_iff_of_neg hh).mp hp.2.1

/-- Both open triangular lobes really are faces of the full trace. The
horizontal segment may extend past the feet of either triangle. -/
theorem both_components {w h v k l r : ℝ} (hh : 0<h) (hk : k<0) :
    (∀ p ∈ cell w h, connectedComponentIn (polygonWalls w h v k l r)ᶜ p = cell w h) ∧
    (∀ p ∈ cell v k, connectedComponentIn (polygonWalls w h v k l r)ᶜ p = cell v k) := by
  constructor
  · intro p hp
    apply cell_component (fun _ hx => Or.inl (.inl hx)) _ hp
    apply Set.disjoint_left.mpr
    intro x hx hit
    rcases hit with (hu | hd) | hl
    · exact hu.2 hx
    · exact (open_above hh hx).not_ge (closed_below hk hd.1)
    · exact (open_above hh hx).ne' hl.1
  · intro p hp
    apply cell_component (fun _ hx => Or.inl (.inr hx)) _ hp
    apply Set.disjoint_left.mpr
    intro x hx hit
    rcases hit with (hu | hd) | hl
    · exact (open_below hk hx).not_ge (closed_above hh hu.1)
    · exact hd.2 hx
    · exact (open_below hk hx).ne hl.1

private theorem between_x {w h x y a b : ℝ} (ha : (a,y) ∈ closedCell w h)
    (hb : (b,y) ∈ closedCell w h) (hax : a ≤ x) (hxb : x ≤ b) :
    (x,y) ∈ closedCell w h := by
  change 0 ≤ a/w ∧ 0 ≤ y/h ∧ a/w+y/h ≤ 1 at ha
  change 0 ≤ b/w ∧ 0 ≤ y/h ∧ b/w+y/h ≤ 1 at hb
  change 0 ≤ x/w ∧ 0 ≤ y/h ∧ x/w+y/h ≤ 1
  by_cases h : 0 ≤ w
  · exact ⟨ha.1.trans (div_le_div_of_nonneg_right hax h), ha.2.1,
      (add_le_add_left (div_le_div_of_nonneg_right hxb h) _).trans hb.2.2⟩
  · have anti : Antitone (fun q : ℝ => q/w) := by
      intro q s hs
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right hs (inv_nonpos.mpr (le_of_not_ge h))
    exact ⟨hb.1.trans (anti hxb),hb.2.1,(add_le_add_left (anti hax) _).trans ha.2.2⟩

private theorem on_base {w h a : ℝ} (hw : w ≠ 0) (ha : (a,0) ∈ closedCell w h) :
    min 0 w ≤ a ∧ a ≤ max 0 w := by
  change 0 ≤ a/w ∧ 0 ≤ 0/h ∧ a/w+0/h ≤ 1 at ha
  simp only [zero_div,add_zero] at ha
  rcases lt_or_gt_of_ne hw with neg | pos
  · rw [min_eq_right neg.le,max_eq_left neg.le]
    exact ⟨by simpa using (div_le_iff_of_neg neg).mp ha.2.2,by simpa using (le_div_iff_of_neg neg).mp ha.1⟩
  · rw [min_eq_left pos.le,max_eq_right pos.le]
    exact ⟨by simpa using (le_div_iff₀ pos).mp ha.1,by simpa using (div_le_iff₀ pos).mp ha.2.2⟩

/-- Every horizontal slice of the pair of filled triangles and its baseline
is an interval, including the line through their common crossing. -/
theorem solid_between {w h v k l r : ℝ} (hw : w ≠ 0) (hv : v ≠ 0) (hh : 0<h) (hk : k<0)
    (lw : l ≤ min 0 w) (wr : max 0 w ≤ r) (lv : l ≤ min 0 v) (vr : max 0 v ≤ r)
    {a b x y : ℝ} (ha : (a,y) ∈ solid w h v k l r) (hb : (b,y) ∈ solid w h v k l r)
    (ax : a ≤ x) (xb : x ≤ b) : (x,y) ∈ solid w h v k l r := by
  rcases lt_trichotomy y 0 with neg | rfl | pos
  · have low {t : ℝ} (ht : (t,y) ∈ solid w h v k l r) : (t,y) ∈ closedCell v k := by
      rcases ht with (u | d) | line
      · exact (neg.not_ge (closed_above hh u)).elim
      · exact d
      · exact (neg.ne line.1).elim
    exact Or.inl (.inr (between_x (low ha) (low hb) ax xb))
  · have row {t : ℝ} (ht : (t,0) ∈ solid w h v k l r) : l ≤ t ∧ t ≤ r := by
      rcases ht with (u | d) | line
      · exact ⟨lw.trans (on_base hw u).1,(on_base hw u).2.trans wr⟩
      · exact ⟨lv.trans (on_base hv d).1,(on_base hv d).2.trans vr⟩
      · exact line.2
    exact Or.inr ⟨rfl,(row ha).1.trans ax,xb.trans (row hb).2⟩
  · have up {t : ℝ} (ht : (t,y) ∈ solid w h v k l r) : (t,y) ∈ closedCell w h := by
      rcases ht with (u | d) | line
      · exact u
      · exact (pos.not_ge (closed_below hk d)).elim
      · exact (pos.ne' line.1).elim
    exact Or.inl (.inl (between_x (up ha) (up hb) ax xb))

end GridPolygons

namespace GridPolygons

open Set

/-- A horizontal escape ray in the complement makes the component unbounded. -/
private theorem escape_left {x y : ℝ} {T : Set Point}
    (clear : ∀ t ≤ x, (t,y) ∉ T) : ¬ Bornology.IsBounded (connectedComponentIn Tᶜ (x,y)) := by
  let R : Set Point := Iic x ×ˢ {y}
  have hR : R ⊆ Tᶜ := by rintro ⟨t,z⟩ ⟨ht,hz⟩; have e : z = y := Set.mem_singleton_iff.mp hz; subst z; exact clear t ht
  have path : IsPreconnected R := isPreconnected_Iic.prod isPreconnected_singleton
  have start : (x,y) ∈ R := by simp [R]
  intro hb
  have bounded := hb.subset (path.subset_connectedComponentIn start hR)
  exact not_bddBelow_Iic x (bounded.fst_of_prod (Set.singleton_nonempty y)).bddBelow

private theorem escape_right {x y : ℝ} {T : Set Point}
    (clear : ∀ t ≥ x, (t,y) ∉ T) : ¬ Bornology.IsBounded (connectedComponentIn Tᶜ (x,y)) := by
  let R : Set Point := Ici x ×ˢ {y}
  have hR : R ⊆ Tᶜ := by rintro ⟨t,z⟩ ⟨ht,hz⟩; have e : z = y := Set.mem_singleton_iff.mp hz; subst z; exact clear t ht
  have path : IsPreconnected R := isPreconnected_Ici.prod isPreconnected_singleton
  have start : (x,y) ∈ R := by simp [R]
  intro hb
  have bounded := hb.subset (path.subset_connectedComponentIn start hR)
  exact not_bddAbove_Ici x (bounded.fst_of_prod (Set.singleton_nonempty y)).bddAbove

/-- Each bounded component of the complement of the two triangular walls and
the horizontal segment is exactly one of the two open triangles. -/
theorem bounded_face {w h v k l r : ℝ} (hw : w ≠ 0) (hv : v ≠ 0) (hh : 0<h) (hk : k<0)
    (lw : l ≤ min 0 w) (wr : max 0 w ≤ r) (lv : l ≤ min 0 v) (vr : max 0 v ≤ r)
    (p : Point) (clear : p ∉ polygonWalls w h v k l r)
    (hb : Bornology.IsBounded (connectedComponentIn (polygonWalls w h v k l r)ᶜ p)) :
    connectedComponentIn (polygonWalls w h v k l r)ᶜ p = cell w h ∨
    connectedComponentIn (polygonWalls w h v k l r)ᶜ p = cell v k := by
  let F := solid w h v k l r
  let T := polygonWalls w h v k l r
  have sub : T ⊆ F := by
    intro x hx
    rcases hx with (upper | lower) | line
    · exact Or.inl (.inl upper.1)
    · exact Or.inl (.inr lower.1)
    · exact Or.inr line
  have inside : p ∈ F := by
    by_contra out
    obtain ⟨x,y⟩ := p
    by_cases hasLeft : ∃ a ≤ x, (a,y) ∈ F
    · obtain ⟨a,ha,hin⟩ := hasLeft
      apply (escape_right (T := T) (x := x) (y := y) ?_) hb
      intro t ht hit
      exact out (solid_between hw hv hh hk lw wr lv vr hin (sub hit) ha ht)
    · apply (escape_left (T := T) (x := x) (y := y) ?_) hb
      intro t ht hit
      exact hasLeft ⟨t,ht,sub hit⟩
  rcases inside with (upper | lower) | line
  · apply Or.inl
    apply (both_components hh hk).1
    by_contra hout
    exact clear (.inl (.inl ⟨upper,hout⟩))
  · apply Or.inr
    apply (both_components hh hk).2
    by_contra hout
    exact clear (.inl (.inr ⟨lower,hout⟩))
  · exact (clear (.inr line)).elim

end GridPolygons

namespace GridPolygons

open Set MeasureTheory

private def scale (w h : ℝ) : Point →ₗ[ℝ] Point :=
  (w • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

private theorem scale_det (w h : ℝ) : (scale w h).det = w*h := by
  simp [scale,LinearMap.det_prodMap]

private theorem scale_cell {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) :
    (scale w h) '' (cell 1 1) = cell w h := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,hp,rfl⟩
    change 0 < w*x/w ∧ 0 < h*y/h ∧ w*x/w + h*y/h < 1
    simpa [cell,hw,hh] using hp
  · intro hp
    refine ⟨(p.1/w,p.2/h),by simpa [cell] using hp,?_⟩
    apply Prod.ext
    · change w*(p.1/w)=p.1; field_simp
    · change h*(p.2/h)=p.2; field_simp

theorem cell_volume {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) :
    volume (cell w h) = ENNReal.ofReal |w*h| * volume (cell 1 1) := by
  rw [← scale_cell hw hh,Measure.addHaar_image_linearMap,scale_det]

private theorem unit_pos : 0 < volume (cell 1 1) := by
  apply (cell_open 1 1).measure_pos (μ := volume)
  exact ⟨((1:ℝ)/4,(1:ℝ)/4),by norm_num [cell]⟩

private theorem unit_finite : volume (cell 1 1) ≠ ⊤ := by
  let K : Set Point := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  have sub : cell 1 1 ⊆ K := by
    rintro ⟨x,y⟩ hp
    simp [cell] at hp
    exact ⟨⟨hp.1.le,by linarith [hp.2.1,hp.2.2]⟩,⟨hp.2.1.le,by linarith [hp.1,hp.2.2]⟩⟩
  have finiteK : volume K < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  exact ((measure_mono sub).trans_lt finiteK).ne

theorem unequal_face_volumes {w h v k : ℝ} (hw : w ≠ 0) (hh : h ≠ 0)
    (hv : v ≠ 0) (hk : k ≠ 0) (different : |w*h| ≠ |v*k|) :
    volume (cell w h) ≠ volume (cell v k) := by
  intro eq
  rw [cell_volume hw hh,cell_volume hv hk] at eq
  have unitReal := ENNReal.toReal_pos unit_pos.ne' unit_finite
  have hr := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)] at hr
  exact different ((mul_left_inj' unitReal.ne').mp hr)

end GridPolygons
