import TurnProbability
namespace StanleyTurn
open Filter Topology

/-- Squeeze a sequence using one-sided families of bounds meeting at a continuous edge. -/
theorem edge_squeeze {p : ℕ → ℝ} {G : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hc : ContinuousAt G t)
    (above : ∀ u, 0 < u → u < t → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (G u)) ∧ ∀ᶠ n in atTop, p n ≤ a n)
    (below : ∀ u, t < u → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (G u)) ∧ ∀ᶠ n in atTop, a n ≤ p n) :
    Tendsto p atTop (𝓝 (G t)) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hc ((G t-l)/2) (by linarith)
    let u := t+δ/2
    have hdist : dist u t < δ := by rw [Real.dist_eq,abs_of_nonneg (by dsimp [u]; linarith)]; dsimp [u]; linarith
    have bound := H hdist
    rw [Real.dist_eq,abs_lt] at bound
    obtain ⟨a,ha,hap⟩ := below u (by dsimp [u]; linarith)
    have good := ha.eventually_const_lt (show l < G u by linarith)
    filter_upwards [hap,good] with n h₁ h₂ using h₂.trans_le h₁
  · intro l hl
    obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hc ((l-G t)/2) (by linarith)
    let e := min (δ/2) (t/2)
    have he : 0 < e := lt_min (by linarith) (by linarith)
    have h₁ : e ≤ δ/2 := min_le_left _ _
    have h₂ : e ≤ t/2 := min_le_right _ _
    have dist : dist (t-e) t < δ := by rw [Real.dist_eq,abs_of_nonpos (by linarith)]; linarith
    have bound := H dist
    rw [Real.dist_eq,abs_lt] at bound
    obtain ⟨a,ha,hap⟩ := above (t-e) (by linarith) (by linarith)
    have good := ha.eventually_lt_const (show G (t-e) < l by linarith)
    filter_upwards [hap,good] with n h₁' h₂' using h₁'.trans_lt h₂'

noncomputable def cutoff (n : ℕ) (u : ℝ) := n-⌊u*(n:ℝ)^(2/3:ℝ)⌋₊
noncomputable def runSize (n : ℕ) (s : ℝ) := ⌊2*Real.sqrt n+s*(n:ℝ)^(1/6:ℝ)⌋₊
noncomputable def extra (n : ℕ) (x : ℝ) := ⌊x*(n:ℝ)^(1/3:ℝ)⌋₊

/-- Inputs are ordinary monotone subsequence probabilities of four rectangles.
They involve no turning-path statistic. -/
structure RectangleInputs (m r : ℕ → ℕ) (F : ℝ → ℝ) (s x : ℝ) : Prop where
  sizes : ∀ᶠ n in atTop, 0 < m n ∧ r n ≤ m n
  prefixLimit : ∀ u, 0 < u → Tendsto (fun n => pref n (cutoff n u) (m n)) atTop (𝓝 (1-F (s+u)))
  shortTail : ∀ u, 0 < u → u < x^2/4 →
    Tendsto (fun n => tail n (cutoff n u) (r n)) atTop (𝓝 0)
  lowPrefix : ∀ c, 0 < c → c < 1 →
    Tendsto (fun n => restricted n (m n) c) atTop (𝓝 0)
  longTail : ∀ u c, 0 < c → c < 1 → x^2/4 < c*u →
    Tendsto (fun n => tailLow n (cutoff n u) (r n) c) atTop (𝓝 1)

theorem first_turn_limit {m r : ℕ → ℕ} {F : ℝ → ℝ} {s x : ℝ} (hx : 0 < x)
    (hf : Continuous F) (inputs : RectangleInputs m r F s x) :
    Tendsto (fun n => 1-turning n (m n) (r n)) atTop (𝓝 (F (s+x^2/4))) := by
  let G (u : ℝ) := 1-F (s+u)
  have ht : 0 < x^2/4 := by positivity
  have hc : ContinuousAt G (x^2/4) := by dsimp [G]; fun_prop
  have main : Tendsto (fun n => turning n (m n) (r n)) atTop (𝓝 (G (x^2/4))) := by
    apply edge_squeeze ht hc
    · intro u hu hux
      refine ⟨fun n => pref n (cutoff n u) (m n)+tail n (cutoff n u) (r n),?_,?_⟩
      · simpa [G] using (inputs.prefixLimit u hu).add (inputs.shortTail u hu hux)
      · filter_upwards [inputs.sizes] with n hn using probability_upper n _ _ _ hn.1 hn.2
    · intro u hu
      have hpos : 0 < u := ht.trans hu
      let c := (x^2/4/u+1)/2
      have hc0 : 0 < c := by dsimp [c]; positivity
      have hc1 : c < 1 := by dsimp [c]; have := (div_lt_one hpos).mpr hu; linarith
      have hcu : x^2/4 < c*u := by dsimp [c]; field_simp; nlinarith
      refine ⟨fun n => pref n (cutoff n u) (m n)-restricted n (m n) c-
          (1-tailLow n (cutoff n u) (r n) c),?_,?_⟩
      · have h := ((inputs.prefixLimit u hpos).sub (inputs.lowPrefix c hc0 hc1)).sub
          (tendsto_const_nhds.sub (inputs.longTail u c hc0 hc1 hcu) (a:=1))
        simpa [G] using h
      · filter_upwards [inputs.sizes] with n hn using probability_lower n _ _ _ c hn.1 hn.2 (Nat.sub_le _ _)
  simpa [G] using (tendsto_const_nhds (x:=1)).sub main

#print axioms edge_squeeze
#print axioms first_turn_limit
end StanleyTurn
