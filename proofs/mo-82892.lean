import OMAStatements.S_mo_82892
import Mathlib

/-!
# Sparse witnesses for nonzero determinants over finite fields

Source: https://mathoverflow.net/questions/82892
Credit: @Venkat-RJ

At a successful assignment, group polynomial monomials by their exact variable
supports. A minimal support whose total contribution is nonzero already gives
a successful restriction. Apply this to a determinant of degree at most n.
The Hamming-ball interpolation principle appears, for example, in Bhowmick
and Lovett, Claim 5.6 (https://eccc.weizmann.ac.il/report/2014/175/).
-/

namespace LowWeight

open MvPolynomial

variable {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]

def restricted (x : I → K) (S : Finset I) (i : I) : K := if i ∈ S then x i else 0

theorem sparse (P : MvPolynomial I K) (x : I → K) (hx : eval x P ≠ 0) :
    ∃ S : Finset I, S.card ≤ P.totalDegree ∧ eval (restricted x S) P ≠ 0 := by
  classical
  let coeff (d : I →₀ ℕ) := P.coeff d * ∏ i ∈ d.support, x i ^ d i
  let w (T : Finset I) := ∑ d ∈ P.support with d.support = T, coeff d
  have grouped (S : Finset I) : eval (restricted x S) P = ∑ T ∈ S.powerset, w T := by
    rw [eval_eq]
    change _ = ∑ T ∈ S.powerset, ∑ d ∈ P.support with d.support = T, coeff d
    rw [Finset.sum_fiberwise_eq_sum_filter]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases sub : d.support ⊆ S
    · simp only [Finset.mem_powerset,sub,if_true,coeff]
      congr 1
      apply Finset.prod_congr rfl
      exact fun i hi => by simp [restricted,sub hi]
    · obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp sub
      simp only [Finset.mem_powerset,sub,if_false]
      rw [Finset.prod_eq_zero hi (by simp [restricted,miss,Finsupp.mem_support_iff.mp hi]),mul_zero]
  have pos : ∃ k : ℕ, ∃ T : Finset I, T.card = k ∧ w T ≠ 0 := by
    by_contra! h
    have z := grouped Finset.univ
    have un : restricted x Finset.univ = x := funext (fun i => by simp [restricted])
    simp [un,h] at z
    exact hx z
  obtain ⟨S,cardS,ws⟩ := Nat.find_spec pos
  have msmall (T : Finset I) (lt : T.card < S.card) : w T = 0 := by
    by_contra wt
    exact (not_lt_of_ge (Nat.find_min' pos ⟨T,rfl,wt⟩)) (cardS ▸ lt)
  refine ⟨S,?_,?_⟩
  · obtain ⟨d,hd,-⟩ := Finset.exists_ne_zero_of_sum_ne_zero ws
    obtain ⟨mon,eq⟩ := Finset.mem_filter.mp hd
    rw [← eq]
    refine le_trans ?_ (le_totalDegree mon)
    change d.support.card ≤ ∑ i ∈ d.support, d i
    simpa using (Finset.sum_le_sum (s := d.support) (f := fun _ => 1) (g := fun i => d i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  · rw [grouped,Finset.sum_eq_single S]
    · exact ws
    · intro T ht ne
      exact msmall T (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht,ne⟩))
    · simp

end LowWeight

namespace LowWeight

open OMA.S_mo_82892
variable {n : ℕ} {K : Type*} [CommRing K]

theorem encode (S : Finset (Index n)) (lim : S.card ≤ n) (x : Index n → K) :
    ∃ c : Code n K, decode c = restricted x S := by
  classical
  let g : S ↪ Fin n := S.equivFin.toEmbedding.trans (Fin.castLEEmb lim)
  let code (j : Fin n) := (Function.partialInv g j).map (fun a => (a.val,x a.val))
  refine ⟨code,?_⟩
  funext i
  by_cases hi : i ∈ S
  · let z : S := ⟨i,hi⟩
    rw [decode,Finset.sum_eq_single (g z)]
    · simp [code,Function.partialInv_left g.injective,restricted,hi,z]
    · intro j _ ne
      cases h : Function.partialInv g j with
      | none => simp [code,h]
      | some t =>
        have nt : t.val ≠ i := by
          intro eq
          have e : t = z := Subtype.ext eq
          exact ne (((g.injective.isPartialInv t j).mp h).symm.trans (congrArg g e))
        simp [code,h,nt]
    · simp
  · simp only [restricted,hi,if_false,decode]
    apply Finset.sum_eq_zero
    intro j _
    cases h : Function.partialInv g j with
    | none => simp [code,h]
    | some t =>
      have nt : t.val ≠ i := fun eq => hi (eq ▸ t.prop)
      simp [code,h,nt]

end LowWeight

namespace LowWeight

open OMA.S_mo_82892 MvPolynomial
variable {n : ℕ} {K : Type*} [Field K]

noncomputable def symbolic (A : Index n → Fin n → Fin n → K) : Matrix (Fin n) (Fin n) (MvPolynomial (Index n) K) :=
  fun i j => ∑ t, X t * C (A t i j)

theorem degree_le (A : Index n → Fin n → Fin n → K) : (symbolic A).det.totalDegree ≤ n := by
  classical
  have lin (i j : Fin n) : ((symbolic A) i j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul ..).trans (by simp)
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have prodBound :
      (∏ i, symbolic A (σ i) i).totalDegree ≤ n := by
    refine (totalDegree_finsetProd ..).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => 1) (fun i _ => lin (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq | eq
  · simpa [eq] using prodBound
  · simpa [eq,Units.neg_smul] using prodBound

theorem evaluation (A : Index n → Fin n → Fin n → K) (x : Index n → K) :
    eval x (symbolic A).det = (pencil A x).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,Matrix.map_apply,symbolic,pencil]

theorem small_witness (A : Index n → Fin n → Fin n → K) (x : Index n → K) (h : (pencil A x).det ≠ 0) :
    ∃ S : Finset (Index n), S.card ≤ n ∧ (pencil A (restricted x S)).det ≠ 0 := by
  obtain ⟨S,small,success⟩ := sparse (symbolic A).det x (by rwa [evaluation])
  exact ⟨S,small.trans (degree_le A),by rwa [evaluation] at success⟩

end LowWeight

namespace LowWeight

theorem count_of_lt {n p r : ℕ} (hp : 2 ≤ p) (hn : n < p^r) :
    (n*n*p+1)^n ≤ p^((r+r+1)*n) := by
  have sm : n*n*p < p^r*p^r*p := Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self_iff.mpr hn) (by omega)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  simpa [pow_succ,pow_add] using sm

theorem log_bound (n p : ℕ) (hp : 2 ≤ p) :
    (n*n*p+1)^n ≤ p^((2*n.log2+3)*n) := by
  have hl : n < 2^(n.log2+1) := by
    by_cases h : n = 0
    · simp [h]
    · exact (Nat.log2_lt h).mp (by omega)
  simpa [two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    count_of_lt (r := n.log2+1) hp (hl.trans_le (Nat.pow_le_pow_left hp _))

theorem sqrt_bound (n p : ℕ) (hp : 2 ≤ p) :
    (n*n*p+1)^n ≤ p^((4*n.sqrt+5)*n) := by
  let u := n.sqrt + 1
  have h : u ≤ p^u := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hp _)
  have hr : n < p^(u+u) := by
    rw [pow_add]
    exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul h h)
  convert count_of_lt hp hr using 1
  congr 2
  dsimp [u]
  omega

end LowWeight

open OMA.S_mo_82892

theorem OMA.solution : type_of% @OMA.S_mo_82892.main := by
  intro n K _ _
  have count : Fintype.card (Code n K) = (n*n*Fintype.card K+1)^n := by
    simp [Code,Index]
  rw [count]
  refine ⟨?_,rfl,LowWeight.log_bound n _ Fintype.one_lt_card,LowWeight.sqrt_bound n _ Fintype.one_lt_card⟩
  intro A
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨S,lim,good⟩ := LowWeight.small_witness A x hx
    obtain ⟨w,hw⟩ := LowWeight.encode S lim x
    exact ⟨w,by rwa [hw]⟩
  · exact fun ⟨w,hw⟩ => ⟨decode w,hw⟩
