import OMAStatements.S_mo_244369
import Mathlib

/-!
# On weight enumerators of codes

Source: https://mathoverflow.net/questions/244369
Credit: @Venkat-RJ

For each pair of exponents, the question asks for a fixed finite field and
a family of linear codes of constant positive dimension-to-length ratio.
The length tends to infinity along the family. We use coordinate-permutation
automorphisms and interpret the displayed bounds as big O and big Omega.
The source writes an upper bound for distance. It gives no strict upper
bound below one for the rate. This statement therefore includes rate one.
The possible requirement of an interior rate changes the answer and is
discussed separately in the linked research note.
-/

open Filter Finset OMA.S_mo_244369
open scoped Topology

namespace OMA.S_mo_244369.Binary

abbrev full (n : ℕ) : Code (ZMod 2) n := ⊤

noncomputable def unitWord {n : ℕ} (i : Fin n) : Word (ZMod 2) n := Pi.single i 1

theorem support_single {n : ℕ} (i : Fin n) : support (unitWord i) = {i} := by
  classical
  ext j
  simp [support, unitWord, Pi.single_apply]

theorem weight_one_iff {n : ℕ} (w : Word (ZMod 2) n) :
    weight w = 1 ↔ ∃ i : Fin n, unitWord i = w := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, ?_⟩
    funext j
    have hm : w j ≠ 0 ↔ j = i := by
      have q := Finset.ext_iff.mp hi j
      simpa [support] using q
    by_cases hij : j = i
    · subst j
      have ht : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      simpa [unitWord] using (ht _ (hm.mpr rfl)).symm
    · simp [unitWord, hij, not_ne_iff.mp (fun h => hij (hm.mp h))]
  · rintro ⟨i,rfl⟩
    simp [weight, support_single]

theorem full_minimum (n : ℕ) (hn : 0 < n) : minimum (full n) 1 := by
  classical
  let i : Fin n := ⟨0,hn⟩
  refine ⟨⟨unitWord i, Submodule.mem_top, ?_, (weight_one_iff _).mpr ⟨i,rfl⟩⟩, ?_⟩
  · intro h
    have h' := congrFun h i
    simp [unitWord] at h'
  · intro w _ hw
    apply Finset.card_pos.mpr
    by_contra he
    apply hw
    funext j
    have hem := Finset.not_nonempty_iff_eq_empty.mp he
    have hj : j ∉ support w := by rw [hem]; simp
    simpa [support] using hj

theorem full_multiplicity (n : ℕ) : multiplicity (full n) 1 = n := by
  classical
  have setEq : {w : Word (ZMod 2) n | w ∈ full n ∧ weight w = 1} =
      unitWord '' (Set.univ : Set (Fin n)) := by
    ext w
    simp [weight_one_iff]
  have inj : Function.Injective (@unitWord n) := by
    intro a b e
    have h := congrArg support e
    simpa [support_single] using h
  rw [multiplicity, setEq, Set.ncard_image_of_injective _ inj]
  simp

theorem full_symmetries (n : ℕ) : symmetries (full n) = n.factorial := by
  simp [symmetries, Fintype.card_perm]

theorem eventually_linear_le_exp (β : ℝ) (hb : 0 < β) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (2 : ℝ)^((n : ℝ)^β) := by
  have he := (isLittleO_log_rpow_atTop hb).bound (Real.log_pos (by norm_num : (1:ℝ)<2))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 1] with n h hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log (by positivity)).symm
       _ ≤ _ := Real.exp_le_exp.mpr h

theorem full_admissible (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    admissible id full (fun _ => 1) α β := by
  refine ⟨tendsto_id,1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_linear_le_exp β hb, eventually_ge_atTop 1] with n hexp hn
  dsimp only [id_eq]
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have dim : Module.finrank (ZMod 2) (full n) = n := by
    simp [full, Word]
  simp only [dim, one_mul, full_multiplicity, full_symmetries, Nat.cast_one, true_and]
  exact ⟨full_minimum n hn, Real.one_le_rpow h1 ha.le, hexp,
    by exact_mod_cast Nat.factorial_le (Nat.sub_le n _)⟩



end OMA.S_mo_244369.Binary

theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hb hba _
  exact ⟨ZMod 2, inferInstance, inferInstance, id, OMA.S_mo_244369.Binary.full, fun _ => 1,
    OMA.S_mo_244369.Binary.full_admissible α β (hb.trans hba) hb⟩
