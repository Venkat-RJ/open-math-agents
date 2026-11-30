import OMAStatements.S_mo_455518

-- Reduction mo-455518.R1 of the Sperner property of divisibility ideals
-- Credit: @Venkat-RJ
-- The order-matching criterion is classical. See Richard Stanley,
-- Some applications of algebra to combinatorics, p. 243.
-- https://math.mit.edu/~rstan/pubs/pubfiles/84.pdf

namespace OMA.R_mo_455518_R1

open OMA.S_mo_455518

/-- Below the first largest rank, match each ideal to a containing ideal of the next rank. -/
def H1 : Prop :=
  ∀ n : ℕ, let k := ((List.range (n + 1)).argmax (fun r => ((ideals n).filter (fun D => D.card = r)).card)).getD 0
    ∃ up : Finset ℕ → Finset ℕ,
      (∀ X ∈ ideals n, X.card < k →
          up X ∈ ideals n ∧ (up X).card = X.card + 1 ∧ X ⊆ up X) ∧
      (∀ X ∈ ideals n, ∀ Y ∈ ideals n, X.card = Y.card → X.card < k →
          up X = up Y → X = Y)

/-- Above the first largest rank, match each ideal to a contained ideal of the previous rank. -/
def H2 : Prop :=
  ∀ n : ℕ, let k := ((List.range (n + 1)).argmax (fun r => ((ideals n).filter (fun D => D.card = r)).card)).getD 0
    ∃ down : Finset ℕ → Finset ℕ,
      (∀ X ∈ ideals n, k < X.card →
          down X ∈ ideals n ∧ (down X).card + 1 = X.card ∧ down X ⊆ X) ∧
      (∀ X ∈ ideals n, ∀ Y ∈ ideals n, X.card = Y.card → k < X.card →
          down X = down Y → X = Y)

/-- Following adjacent matchings to distance zero labels each vertex. Each label
has a totally ordered fiber, since equal-distance steps can be cancelled. -/
lemma rank_matching {α : Type*} (part : α → Prop) (dist : α → ℕ)
    (next : α → α) (le : α → α → Prop)
    (refl : ∀ x, le x x) (trans : ∀ {x y z}, le x y → le y z → le x z)
    (step : ∀ {x}, part x → 0 < dist x →
      part (next x) ∧ dist (next x) + 1 = dist x ∧ le x (next x))
    (inj : ∀ {x y}, part x → part y → dist x = dist y →
      0 < dist x → next x = next y → x = y) :
    (∀ x, part x → part (next^[dist x] x) ∧ dist (next^[dist x] x) = 0 ∧ le x (next^[dist x] x)) ∧
    (∀ x y, part x → part y → next^[dist x] x = next^[dist y] y → le x y ∨ le y x) := by
  let label (x : α) := next^[dist x] x
  have label_step {x : α} (hx : part x) (hd : 0 < dist x) : label (next x) = label x := by
    obtain ⟨_, he, _⟩ := step hx hd
    change next^[dist (next x)] (next x) = next^[dist x] x
    rw [← he, Function.iterate_succ_apply]
  have endpoint (t : ℕ) : ∀ x, part x → dist x = t →
      part (label x) ∧ dist (label x) = 0 ∧ le x (label x) := by
    induction t with
    | zero =>
      intro x hx hd
      simpa [label, hd] using And.intro hx (And.intro hd (refl x))
    | succ t ih =>
      intro x hx hd
      have hp : 0 < dist x := by omega
      obtain ⟨hy, he, hr⟩ := step hx hp
      obtain ⟨hl, dz, hh⟩ := ih (next x) hy (by omega)
      rw [← label_step hx hp]
      exact ⟨hl, dz, trans hr hh⟩
  have cancel (t : ℕ) : ∀ x y, part x → part y → dist x = t → dist y = t →
      label x = label y → x = y := by
    induction t with
    | zero =>
      intro x y _ _ dx dy h
      simpa [label, dx, dy] using h
    | succ t ih =>
      intro x y hx hy dx dy h
      have px : 0 < dist x := by omega
      have py : 0 < dist y := by omega
      obtain ⟨hx', ex, _⟩ := step hx px
      obtain ⟨hy', ey, _⟩ := step hy py
      apply inj hx hy (by omega) px
      apply ih (next x) (next y) hx' hy' (by omega) (by omega)
      simpa only [label_step hx px, label_step hy py] using h
  have compare (t : ℕ) : ∀ x y, part x → part y → dist x = t → dist y ≤ t →
      label x = label y → le x y := by
    induction t with
    | zero =>
      intro x y hx hy dx dy h
      have he := cancel 0 x y hx hy dx (by omega) h
      subst y
      exact refl x
    | succ t ih =>
      intro x y hx hy dx dy h
      by_cases eq : dist y = t + 1
      · have he := cancel (t+1) x y hx hy dx eq h
        subst y
        exact refl x
      · have px : 0 < dist x := by omega
        obtain ⟨hy', ex, hr⟩ := step hx px
        apply trans hr
        apply ih (next x) y hy' hy (by omega) (by omega)
        simpa only [label_step hx px] using h
  refine ⟨fun x hx => endpoint _ x hx rfl, ?_⟩
  intro x y hx hy h
  rcases le_total (dist y) (dist x) with ha | hb
  · exact Or.inl (compare _ x y hx hy rfl ha h)
  · exact Or.inr (compare _ y x hy hx rfl hb h.symm)

theorem main : H1 → H2 → type_of% @OMA.S_mo_455518.main := by
  classical
  intro hu hd n A hA ha
  let k := ((List.range (n + 1)).argmax (fun r => ((ideals n).filter (fun D => D.card = r)).card)).getD 0
  obtain ⟨up, us, ui⟩ := hu n
  obtain ⟨down, ds, di⟩ := hd n
  change ∀ X ∈ ideals n, X.card < k → _ at us
  change ∀ X ∈ ideals n, ∀ Y ∈ ideals n, X.card = Y.card → X.card < k → _ at ui
  change ∀ X ∈ ideals n, k < X.card → _ at ds
  change ∀ X ∈ ideals n, ∀ Y ∈ ideals n, X.card = Y.card → k < X.card → _ at di
  let uLabel (X : Finset ℕ) := up^[k - X.card] X
  let dLabel (X : Finset ℕ) := down^[X.card - k] X
  obtain ⟨ue, uc⟩ := rank_matching (fun X : Finset ℕ => X ∈ ideals n ∧ X.card ≤ k)
    (fun X => k - X.card) up (· ⊆ ·) (fun _ => Finset.Subset.rfl) Finset.Subset.trans
    (by
      intro X ⟨hx, hxk⟩ pos
      obtain ⟨hc, he, hr⟩ := us X hx (by omega)
      exact ⟨⟨hc, by omega⟩, by omega, hr⟩)
    (by
      intro X Y ⟨hx, hxk⟩ ⟨hy, hyk⟩ he pos
      exact ui X hx Y hy (by omega) (by omega))
  obtain ⟨de, dc⟩ := rank_matching (fun X : Finset ℕ => X ∈ ideals n ∧ k ≤ X.card)
    (fun X => X.card - k) down (fun X Y => Y ⊆ X)
    (fun _ => Finset.Subset.rfl) (fun hab hbc => Finset.Subset.trans hbc hab)
    (by
      intro X ⟨hx, hxk⟩ pos
      obtain ⟨hc, he, hr⟩ := ds X hx (by omega)
      exact ⟨⟨hc, by omega⟩, by omega, hr⟩)
    (by
      intro X Y ⟨hx, hxk⟩ ⟨hy, hyk⟩ he pos
      exact di X hx Y hy (by omega) (by omega))
  let label (X : Finset ℕ) := if X.card ≤ k then uLabel X else dLabel X
  have endU {X : Finset ℕ} (hx : X ∈ ideals n ∧ X.card ≤ k) :
      uLabel X ∈ ideals n ∧ (uLabel X).card = k ∧ X ⊆ uLabel X := by
    obtain ⟨⟨hm, hk⟩, hz, hs⟩ := ue X hx
    change (uLabel X).card ≤ k at hk
    change k - (uLabel X).card = 0 at hz
    exact ⟨hm, by omega, hs⟩
  have endD {X : Finset ℕ} (hx : X ∈ ideals n ∧ k ≤ X.card) :
      dLabel X ∈ ideals n ∧ (dLabel X).card = k ∧ dLabel X ⊆ X := by
    obtain ⟨⟨hm, hk⟩, hz, hs⟩ := de X hx
    change k ≤ (dLabel X).card at hk
    change (dLabel X).card - k = 0 at hz
    exact ⟨hm, by omega, hs⟩
  refine ⟨k, Finset.card_le_card_of_injOn label ?_ ?_⟩
  · intro X hx
    apply Finset.mem_filter.mpr
    by_cases hk : X.card ≤ k
    · obtain ⟨hm, he, _⟩ := endU ⟨hA hx, hk⟩
      simpa [label, hk] using And.intro hm he
    · obtain ⟨hm, he, _⟩ := endD ⟨hA hx, by omega⟩
      simpa [label, hk] using And.intro hm he
  · intro X hx Y hy he
    by_contra hne
    have noXY : ¬ X ⊆ Y := ha hx hy hne
    have noYX : ¬ Y ⊆ X := ha hy hx (Ne.symm hne)
    by_cases xk : X.card ≤ k <;> by_cases yk : Y.card ≤ k
    · have h' : uLabel X = uLabel Y := by simpa only [label, if_pos xk, if_pos yk] using he
      exact (uc X Y ⟨hA hx, xk⟩ ⟨hA hy, yk⟩ h').elim noXY noYX
    · have h' : uLabel X = dLabel Y := by simpa only [label, if_pos xk, if_neg yk] using he
      have sub := (endU (X := X) ⟨hA hx, xk⟩).2.2
      rw [h'] at sub
      exact noXY (sub.trans (endD (X := Y) ⟨hA hy, by omega⟩).2.2)
    · have h' : dLabel X = uLabel Y := by simpa only [label, if_neg xk, if_pos yk] using he
      have sub := (endU (X := Y) ⟨hA hy, yk⟩).2.2
      rw [← h'] at sub
      exact noYX (sub.trans (endD (X := X) ⟨hA hx, by omega⟩).2.2)
    · have h' : dLabel X = dLabel Y := by simpa only [label, if_neg xk, if_neg yk] using he
      exact (dc X Y ⟨hA hx, by omega⟩ ⟨hA hy, by omega⟩ h').elim noYX noXY

end OMA.R_mo_455518_R1
