import OMAReductions.R_oeis_a393028_R1

/-! Bitset certificate for the bounded-prefix step of A393028.
The two-threshold dynamic program was devised by @minimumnz (desk note 492869).
Here a generic witness lemma checks disjoint unions and shifts before a kernel evaluation. -/

namespace PowerRep

open OMA.S_oeis_a393028

abbrev Rep := List (ℕ × ℕ)

def contribution (p : ℕ × ℕ) : ℕ := p.1 ^ p.2

def Before (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∧ q.2 < p.2

structure Raw (cap exponent n : ℕ) (l : Rep) : Prop where
  allowed : ∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ cap ∧ exponent ≤ p.2
  pairwise : l.Pairwise Before
  total : (l.map contribution).sum = n

lemma Raw.weaken {c d e f n : ℕ} {l : Rep} (h : Raw c e n l) (hc : c ≤ d)
    (he : f ≤ e) : Raw d f n l :=
  ⟨fun p hp => let a := h.allowed p hp; ⟨a.1, a.2.1.trans hc, he.trans a.2.2⟩,
    h.pairwise, h.total⟩

lemma Raw.append {b e n : ℕ} {l : Rep} (h : Raw (b - 1) (e+1) n l) (hb : 2 ≤ b) :
    Raw b e (n + b^e) (l ++ [(b,e)]) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with he | he
    · have a := h.allowed _ he
      exact ⟨a.1, by omega, by omega⟩
    · simp only [List.mem_singleton] at he
      subst p
      exact ⟨hb, le_rfl, le_rfl⟩
  · apply List.pairwise_append.mpr
    refine ⟨h.pairwise, by simp, ?_⟩
    intro p hp q hq
    simp only [List.mem_singleton] at hq
    subst q
    have a := h.allowed p hp
    exact ⟨by omega, by omega⟩
  · simp [contribution, h.total]

structure Bits where
  once : ℕ
  twice : ℕ

def empty : Bits := ⟨0, 0⟩
def seed : Bits := ⟨1, 0⟩
def mask (top : ℕ) : ℕ := (1 <<< (top+1))-1

def merge (s t : Bits) : Bits :=
  ⟨s.once ||| t.once, (s.twice ||| t.twice) ||| (s.once &&& t.once)⟩

def translate (top offset : ℕ) (s : Bits) : Bits :=
  ⟨(s.once <<< offset) &&& mask top, (s.twice <<< offset) &&& mask top⟩

structure Sound (s : Bits) (P : ℕ → Rep → Prop) : Prop where
  once : ∀ n : ℕ, s.once.testBit n = true → ∃ a, P n a
  twice : ∀ n : ℕ, s.twice.testBit n = true → ∃ a b, a ≠ b ∧ P n a ∧ P n b

lemma Sound.empty (P : ℕ → Rep → Prop) : Sound empty P := by
  constructor <;> intro n h <;> simp [PowerRep.empty] at h

lemma Sound.mono {s : Bits} {P Q : ℕ → Rep → Prop} (h : Sound s P)
    (imp : ∀ n l, P n l → Q n l) : Sound s Q := by
  constructor
  · intro n hn
    obtain ⟨a, ha⟩ := h.once n hn
    exact ⟨a, imp _ _ ha⟩
  · intro n hn
    obtain ⟨a, b, hab, ha, hb⟩ := h.twice n hn
    exact ⟨a, b, hab, imp _ _ ha, imp _ _ hb⟩

lemma Sound.merge {s t : Bits} {P Q : ℕ → Rep → Prop} (hs : Sound s P) (ht : Sound t Q)
    (disj : ∀ n a, P n a → Q n a → False) :
    Sound (merge s t) (fun n a => P n a ∨ Q n a) := by
  constructor
  · intro n h
    simp only [PowerRep.merge, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha⟩ := hs.once n h
      exact ⟨a, Or.inl ha⟩
    · obtain ⟨a, ha⟩ := ht.once n h
      exact ⟨a, Or.inr ha⟩
  · intro n h
    simp only [PowerRep.merge, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h₁, h₂⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := hs.twice n h
      exact ⟨a, b, hab, Or.inl ha, Or.inl hb⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := ht.twice n h
      exact ⟨a, b, hab, Or.inr ha, Or.inr hb⟩
    · obtain ⟨a, ha⟩ := hs.once n h₁
      obtain ⟨b, hb⟩ := ht.once n h₂
      exact ⟨a, b, fun h => disj n a ha (h.symm ▸ hb), Or.inl ha, Or.inr hb⟩

lemma Sound.translate {s : Bits} {P Q : ℕ → Rep → Prop} (hs : Sound s P) (top offset : ℕ)
    (f : Rep → Rep) (inj : Function.Injective f) (maps : ∀ n l, P n l → Q (n+offset) (f l)) :
    Sound (translate top offset s) Q := by
  constructor
  · intro n h
    simp only [PowerRep.translate, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨a, ha⟩ := hs.once (n-offset) h.1.2
    exact ⟨f a, Nat.sub_add_cancel h.1.1 ▸ maps _ _ ha⟩
  · intro n h
    simp only [PowerRep.translate, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨a, b, hab, ha, hb⟩ := hs.twice (n-offset) h.1.2
    rw [← Nat.sub_add_cancel h.1.1]
    exact ⟨f a, f b, fun h => hab (inj h), maps _ _ ha, maps _ _ hb⟩

lemma seed_sound (b e : ℕ) : Sound seed (Raw b e) := by
  constructor
  · intro n h
    have hn : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    subst n
    exact ⟨[], by constructor <;> simp⟩
  · intro n h
    simp [seed] at h

abbrev Table (bound : ℕ) := Vector Bits (bound + 1)

def lookup {B : ℕ} (t : Table B) (b : ℕ) : Bits := t[b]?.getD empty

def TableSound {B : ℕ} (t : Table B) (e : ℕ) : Prop :=
  ∀ b ≤ B, Sound (lookup t b) (Raw b e)

def Last (b e n : ℕ) (l : Rep) : Prop :=
  Raw b e n l ∧ ∃ j ≤ b, l.getLast? = some (j,e)

lemma Last.weaken {b c e n : ℕ} {l : Rep} (h : Last b e n l) (hc : b ≤ c) : Last c e n l :=
  ⟨h.1.weaken hc le_rfl, let ⟨j, hj, hlast⟩ := h.2; ⟨j, hj.trans hc, hlast⟩⟩

def newBits {B : ℕ} (top e : ℕ) (t : Table B) : ℕ → Bits
  | 0 => empty
  | b+1 =>
    if 2 ≤ b+1 ∧ (b+1)^e ≤ top then
      merge (newBits top e t b) (translate top ((b+1)^e) (lookup t (min b B)))
    else newBits top e t b

lemma newBits_sound {B top e : ℕ} {t : Table B} (ht : TableSound t (e+1)) (b : ℕ) :
    Sound (newBits top e t b) (Last b e) := by
  induction b with
  | zero => exact Sound.empty _
  | succ b ih =>
    rw [newBits]
    split
    · rename_i h
      let Q := fun n l => Raw (b+1) e n l ∧ l.getLast? = some (b+1,e)
      have hn : Sound (translate top ((b+1)^e) (lookup t (min b B))) Q := by
        apply (ht _ (min_le_right _ _)).translate _ _ (fun l => l ++ [(b+1,e)])
        · intro a b he
          exact List.append_cancel_right he
        · intro n l hl
          have hpre : Raw (b+1-1) (e+1) n l := hl.weaken (by omega) le_rfl
          exact ⟨hpre.append h.1, by simp⟩
      refine (ih.merge hn ?_).mono ?_
      · intro n l ho he
        rcases ho.2 with ⟨j, hj, hlast⟩
        have same := Option.some.inj (hlast.symm.trans he.2)
        have j_eq := congrArg Prod.fst same
        simp at j_eq
        omega
      · intro n l hrep
        rcases hrep with ho | hn'
        · exact ho.weaken (by omega)
        · exact ⟨hn'.1, b+1, le_rfl, hn'.2⟩
    · exact ih.mono (fun _ _ h => h.weaken (by omega))

lemma finalMerge_sound {B top e : ℕ} {t : Table B} (ht : TableSound t (e+1))
    (b c d : ℕ) (hb : b ≤ B) (hbd : b ≤ d) (hcd : c ≤ d) :
    Sound (merge (lookup t b) (newBits top e t c)) (Raw d e) := by
  refine ((ht b hb).merge (newBits_sound ht c) ?_).mono ?_
  · intro n l h₁ h₂
    rcases h₂.2 with ⟨j, _, hj⟩
    have h := (h₁.allowed _ (List.mem_of_getLast? hj)).2.2
    simp at h
  · intro n l h
    exact h.elim (fun r => r.weaken hbd (by omega)) (fun r => r.1.weaken hcd le_rfl)

def layer {B : ℕ} (top e : ℕ) (t : Table B) : Table B :=
  Vector.ofFn (fun b => merge (lookup t b.val) (newBits top e t b.val))

lemma layer_sound {B top e : ℕ} {t : Table B} (h : TableSound t (e+1)) :
    TableSound (layer top e t) e := by
  intro b hb
  simpa [lookup, layer, show b < B+1 by omega] using
    finalMerge_sound (top := top) h b b b hb le_rfl le_rfl

def buildPrefix (B top e : ℕ) : ℕ → Table B
  | 0 => Vector.ofFn (fun _ => seed)
  | k+1 => layer top e (buildPrefix B top (e+1) k)

lemma prefix_sound (B top e k : ℕ) : TableSound (buildPrefix B top e k) e := by
  induction k generalizing e with
  | zero =>
    intro b hb
    simpa [buildPrefix, lookup, show b < B+1 by omega] using seed_sound b e
  | succ k ih => exact layer_sound (ih (e+1))

lemma Raw.isRep {b n : ℕ} {l : Rep} (h : Raw b 2 n l) (hne : l ≠ []) : IsRep n l := by
  refine ⟨hne, fun p hp => ⟨by have := h.allowed p hp; omega, (h.allowed p hp).2.2⟩,
    h.pairwise, h.total, ?_⟩
  cases l with
  | nil => exact (hne rfl).elim
  | cons p t =>
    have a := (h.allowed p (by simp)).1
    simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    omega

def leadingOne (l : Rep) : Rep := (1, (l.head?.map Prod.snd).getD 1 + 1) :: l

lemma leadingOne_injective : Function.Injective leadingOne :=
  fun _ _ h => congrArg List.tail h

lemma Raw.withLeadingOne {B n : ℕ} {l : Rep} (h : Raw B 2 n l) :
    IsRep (n+1) (leadingOne l) ∧ (leadingOne l).head?.map Prod.fst = some 1 := by
  constructor
  · refine ⟨by simp [leadingOne], ?_, ?_, ?_, by simp [leadingOne]⟩
    · intro p hp
      simp only [leadingOne, List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases l with
        | nil => simp
        | cons q t =>
          have hq := (h.allowed q (by simp)).2.2
          simp only [List.head?_cons, Option.map_some, Option.getD_some]
          omega
      · have a := h.allowed p hp
        exact ⟨by omega, a.2.2⟩
    · rw [leadingOne, List.pairwise_cons]
      refine ⟨?_, h.pairwise⟩
      intro p hp
      have a := (h.allowed p hp).1
      refine ⟨by omega, ?_⟩
      cases l with
      | nil => simp at hp
      | cons q t =>
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · have hq := ((List.pairwise_cons.mp h.pairwise).1 p hp).2
          omega
    · have e := h.total
      change (l.map (fun p => p.1 ^ p.2)).sum = n at e
      simp only [leadingOne, List.map_cons, List.sum_cons, one_pow]
      omega
  · simp [leadingOne]

def BoundedPrefix (n : ℕ) (l : Rep) : Prop :=
  IsRep n l ∧ ∀ p ∈ l, p.1 ≤ 50 ∧ 3 ≤ p.2

private lemma plainPrefix {n : ℕ} {l : Rep} (h : Raw 50 3 n l) : BoundedPrefix n l ∨ n ≤ 1 := by
  by_cases he : l = []
  · right
    have hn : n = 0 := by simpa [he, eq_comm] using h.total
    omega
  · left
    refine ⟨(h.weaken le_rfl (by decide)).isRep he, fun p hp => (h.allowed p hp).2⟩

private lemma raisedPrefix {n : ℕ} {l : Rep} (h : Raw 50 3 n l) :
    (BoundedPrefix (n+1) (leadingOne l) ∨ n+1 ≤ 1) ∧ (leadingOne l).head?.map Prod.fst = some 1 := by
  refine ⟨?_, by simp [leadingOne]⟩
  cases l with
  | nil =>
    right
    have hn : n = 0 := by simpa [eq_comm] using h.total
    omega
  | cons p ps =>
    left
    refine ⟨((h.weaken le_rfl (by decide)).withLeadingOne).1, ?_⟩
    intro q hq
    simp only [leadingOne, List.mem_cons, List.head?_cons, Option.map_some, Option.getD_some] at hq
    rcases hq with rfl | he | he
    · exact ⟨by norm_num, by have := (h.allowed p (by simp)).2.2; omega⟩
    · subst q
      exact (h.allowed p (by simp)).2
    · exact (h.allowed q (List.mem_cons_of_mem _ he)).2

private def top : ℕ := 30000000
private def low : ℕ := 737001
private lemma testBit_mask (width i : ℕ) :
    ((1 <<< width)-1).testBit i = decide (i < width) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

private def target : ℕ := ((1 <<< (top+1-low))-1) <<< low

private def raw : Bits := lookup (buildPrefix 50 top 3 22) 50
private def result : Bits := merge raw (translate top 1 raw)

private lemma result_sound : Sound result (fun n l => BoundedPrefix n l ∨ n ≤ 1) := by
  have h : Sound raw (Raw 50 3) := prefix_sound 50 top 3 22 50 le_rfl
  have h' : Sound (translate top 1 raw)
      (fun n l => (BoundedPrefix n l ∨ n ≤ 1) ∧ l.head?.map Prod.fst = some 1) :=
    h.translate top 1 leadingOne leadingOne_injective (fun _ _ h => raisedPrefix h)
  refine (h.merge h' ?_).mono ?_
  · intro n l hl hlead
    cases l with
    | nil => simp at hlead
    | cons p ps =>
      have he := (hl.allowed p (by simp)).1
      have hs := hlead.2
      simp at hs
      omega
  · intro n l hmem
    exact hmem.elim plainPrefix And.left

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem complete : result.twice &&& target = target := by
  decide +kernel

theorem finite_prefix_range : OMA.R_oeis_a393028_R1.H2 := by
  intro n hlow htop
  have ht : target.testBit n = true := by
    simp only [target, Nat.testBit_shiftLeft, testBit_mask, Bool.and_eq_true,
      decide_eq_true_eq]
    dsimp [low, top]
    omega
  have hh := congrArg (fun a : ℕ => a.testBit n) complete
  simp only [Nat.testBit_and, ht, Bool.and_true] at hh
  obtain ⟨a, b, hab, ha, hb⟩ := result_sound.twice n hh
  exact ⟨a, b, hab, ha.resolve_right (by omega), hb.resolve_right (by omega)⟩

end PowerRep

theorem OMA.solution : OMA.R_oeis_a393028_R1.H2 := PowerRep.finite_prefix_range
