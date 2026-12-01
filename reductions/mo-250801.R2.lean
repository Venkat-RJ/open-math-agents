import OMAStatements.S_mo_250801

/-!
The six entangled Diophantine equations reduce to coefficient triples with
squarefree product. First remove square factors and the common gcd. Then move
a prime shared by two coefficients from both into the third. Each such move
preserves squarefree coefficients and common gcd one, while lowering the product.
-/

namespace OMA.R_mo_250801_R2

private def Solvable (k a b c : ℤ) : Prop :=
  ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + k * x 1 ^ 2) + b * (x 2 ^ 2 + k * x 3 ^ 2) +
    c * (x 4 ^ 2 + k * x 5 ^ 2) = a * b * c

private theorem rotate {k a b c : ℤ} (h : Solvable k a b c) : Solvable k b c a := by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 2, x 3, x 4, x 5, x 0, x 1], ?_⟩
  change b * (x 2 ^ 2 + k * x 3 ^ 2) + c * (x 4 ^ 2 + k * x 5 ^ 2) +
    a * (x 0 ^ 2 + k * x 1 ^ 2) = b * c * a
  linear_combination hx

private theorem lift_square_and_common {k a b c u v w g : ℤ} (h : Solvable k a b c) :
    Solvable k (a * u ^ 2 * g) (b * v ^ 2 * g) (c * w ^ 2 * g) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0 * v * w * g, x 1 * v * w * g, x 2 * u * w * g, x 3 * u * w * g,
    x 4 * u * v * g, x 5 * u * v * g], ?_⟩
  change
    (a * u ^ 2 * g) * ((x 0 * v * w * g) ^ 2 + k * (x 1 * v * w * g) ^ 2) +
      (b * v ^ 2 * g) * ((x 2 * u * w * g) ^ 2 + k * (x 3 * u * w * g) ^ 2) +
      (c * w ^ 2 * g) * ((x 4 * u * v * g) ^ 2 + k * (x 5 * u * v * g) ^ 2) =
        (a * u ^ 2 * g) * (b * v ^ 2 * g) * (c * w ^ 2 * g)
  linear_combination (u ^ 2 * v ^ 2 * w ^ 2 * g ^ 3) * hx

private theorem solve_squarefree (k : ℤ)
    (hmove : ∀ a b c p : ℤ, Solvable k a b (c * p) → Solvable k (a * p) (b * p) c)
    (hsolve : ∀ a b c : ℕ, Squarefree (a * b * c) → Solvable k a b c)
    (a b c : ℕ) (hfa : Squarefree a) (hfb : Squarefree b) (hfc : Squarefree c)
    (hgcd : a.gcd (b.gcd c) = 1) : Solvable k a b c := by
  have noCommon {u v w : ℕ} (h : u.gcd (v.gcd w) = 1) :
      ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p ∣ w → False := by
    intro p hp hpu hpv hpw
    have hdvd := Nat.dvd_gcd hpu (Nat.dvd_gcd hpv hpw)
    rw [h] at hdvd
    exact hp.not_dvd_one hdvd
  suffices ∀ n u v w : ℕ, u * v * w = n → Squarefree u → Squarefree v → Squarefree w →
      (∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p ∣ w → False) → Solvable k u v w from
    this (a * b * c) a b c rfl hfa hfb hfc (noCommon hgcd)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have movePrime (u v w : ℕ) (hprod : u * v * w = n) (hu : Squarefree u)
        (hv : Squarefree v) (hw : Squarefree w) (hnc : ¬u.Coprime v)
        (hcommon : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p ∣ w → False) :
        Solvable k u v w := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnc
      have hpu := hpd.trans (Nat.gcd_dvd_left u v)
      have hpv := hpd.trans (Nat.gcd_dvd_right u v)
      have hpw : ¬ p ∣ w := fun hd => hcommon p hp hpu hpv hd
      have hup := Nat.div_mul_cancel hpu
      have hvp := Nat.div_mul_cancel hpv
      have huf := hu.squarefree_of_dvd (Nat.div_dvd_of_dvd hpu)
      have hvf := hv.squarefree_of_dvd (Nat.div_dvd_of_dvd hpv)
      have hwf : Squarefree (w * p) :=
        (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hpw).symm).mpr ⟨hw, hp.squarefree⟩
      have hnew : ∀ q : ℕ, q.Prime → q ∣ u / p → q ∣ v / p → q ∣ w * p → False := by
        intro q hq hqu hqv hqw
        rcases hq.dvd_mul.mp hqw with hw' | hp'
        · exact hcommon q hq (hqu.trans (Nat.div_dvd_of_dvd hpu))
            (hqv.trans (Nat.div_dvd_of_dvd hpv)) hw'
        · have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp hp'
          subst q
          apply Nat.squarefree_iff_prime_squarefree.mp hu p hp
          have hpp : p * p ∣ u / p * p := Nat.mul_dvd_mul hqu (dvd_refl p)
          simpa only [hup] using hpp
      have hsmaller : u / p * (v / p) * (w * p) < n := by
        have hscaled : u / p * (v / p) * (w * p) * p = n := by
          calc
            _ = (u / p * p) * (v / p * p) * w := by ring
            _ = n := by rw [hup, hvp, hprod]
        have hpos : 0 < u / p * (v / p) * (w * p) :=
          Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero huf.ne_zero)
            (Nat.pos_of_ne_zero hvf.ne_zero)) (Nat.pos_of_ne_zero hwf.ne_zero)
        rw [← hscaled]
        simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
      have hsol := ih _ hsmaller _ _ _ rfl huf hvf hwf hnew
      have hmul := hmove (u / p : ℕ) (v / p : ℕ) w p (by exact_mod_cast hsol)
      have huc : ((u / p : ℕ) : ℤ) * (p : ℤ) = (u : ℤ) := by exact_mod_cast hup
      have hvc : ((v / p : ℕ) : ℤ) * (p : ℤ) = (v : ℤ) := by exact_mod_cast hvp
      rwa [huc, hvc] at hmul
    intro u v w hprod hu hv hw hc
    by_cases huv : u.Coprime v
    · by_cases hvw : v.Coprime w
      · by_cases huw : u.Coprime w
        · exact hsolve u v w ((Nat.squarefree_mul (huw.mul_left hvw)).mpr
            ⟨(Nat.squarefree_mul huv).mpr ⟨hu, hv⟩, hw⟩)
        · exact rotate (movePrime w u v (by rw [← hprod]; ring) hw hu hv
            (fun h => huw h.symm) (fun p hp hpw hpu hpv => hc p hp hpu hpv hpw))
      · exact rotate (rotate (movePrime v w u (by rw [← hprod]; ring) hv hw hu hvw
          (fun p hp hpv hpw hpu => hc p hp hpu hpv hpw)))
    · exact movePrime u v w hprod hu hv hw huv hc

/-- A solution at (a, b, cp) gives a solution at (ap, bp, c). -/
def H1 : Prop :=
  ∀ k a b c p : ℤ, Solvable k a b (c * p) → Solvable k (a * p) (b * p) c

/-- It is enough to solve triples whose product is squarefree. -/
def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ a b c : ℕ,
    Squarefree (a * b * c) → Solvable k a b c

theorem main : H1 → H2 → type_of% @OMA.S_mo_250801.main := by
  intro h1 h2 k hk a b c ha hb hc
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  lift c to ℕ using hc.le
  have ha' : 0 < a := by exact_mod_cast ha
  have hb' : 0 < b := by exact_mod_cast hb
  have hc' : 0 < c := by exact_mod_cast hc
  obtain ⟨s, u, hs, _, hsa, hsf⟩ := Nat.sq_mul_squarefree_of_pos ha'
  obtain ⟨t, v, ht, _, htb, htf⟩ := Nat.sq_mul_squarefree_of_pos hb'
  obtain ⟨r, w, hr, _, hrc, hrf⟩ := Nat.sq_mul_squarefree_of_pos hc'
  let g := s.gcd (t.gcd r)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hgtr : g ∣ t.gcd r := Nat.gcd_dvd_right _ _
  have hgt : g ∣ t := hgtr.trans (Nat.gcd_dvd_left _ _)
  have hgr : g ∣ r := hgtr.trans (Nat.gcd_dvd_right _ _)
  have hfree (x : ℕ) (hx : Squarefree x) (hd : g ∣ x) : Squarefree (x / g) :=
    hx.squarefree_of_dvd ⟨g, (Nat.div_mul_cancel hd).symm⟩
  have hgcd : (s / g).gcd ((t / g).gcd (r / g)) = 1 := by
    rw [Nat.gcd_div hgt hgr, Nat.gcd_div hgs hgtr]
    exact Nat.div_self hg
  have hsol := solve_squarefree k (h1 k) (h2 k hk) (s / g) (t / g) (r / g)
    (hfree s hsf hgs) (hfree t htf hgt) (hfree r hrf hgr) hgcd
  have hlift := lift_square_and_common (u := u) (v := v) (w := w) (g := g) hsol
  have rescale (x y z : ℕ) (hd : g ∣ x) (heq : y ^ 2 * x = z) :
      ((x / g : ℕ) : ℤ) * (y : ℤ) ^ 2 * (g : ℤ) = (z : ℤ) := by
    calc
      _ = ((x / g : ℕ) : ℤ) * (g : ℤ) * (y : ℤ) ^ 2 := by ring
      _ = (z : ℤ) := by
        exact_mod_cast (show x / g * g * y ^ 2 = z by rw [Nat.div_mul_cancel hd, mul_comm x, heq])
  have hA := rescale s u a hgs hsa
  have hB := rescale t v b hgt htb
  have hC := rescale r w c hgr hrc
  simpa only [hA, hB, hC, Solvable] using hlift

end OMA.R_mo_250801_R2
