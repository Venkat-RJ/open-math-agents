import Ferrers

namespace Blocks
open Finset

/-- Shape count at a specified area and number of full two-by-two blocks.
The area argument k represents area k+1. -/
def frequency (k t : ℕ) (withoutHoles : Bool) :=
  ((fixed k).filter (fun A => (anchors square A).card = t ∧ (!withoutHoles || holeFree A))).card

def sample (k : ℕ) (withoutHoles : Bool) :=
  (fixed k).filter (fun A => (!withoutHoles || holeFree A) = true)

def squareSeed (k : ℕ) (withoutHoles : Bool) :=
  (grow k square).filter (fun A => (!withoutHoles || holeFree A) = true)

def mean (k : ℕ) (withoutHoles : Bool) : ℚ :=
  (∑ A ∈ sample k withoutHoles, ((anchors square A).card : ℚ)) / (sample k withoutHoles).card

theorem sample_stable (d : Cell) (A : Shape) (b : Bool) :
    (!b || holeFree (shift d A)) = true ↔ (!b || holeFree A) = true := by
  cases b <;> simp [holeFree_shift]

theorem small_mean (k : ℕ) (hk : k<3) (b : Bool) : mean k b=0 := by
  have z (A : Shape) (ha : A∈sample k b) : (anchors square A).card=0 := by
    have hn := (rooted_spec.1 (mem_filter.1 (mem_filter.1 ha).1).1).2.2
    apply card_eq_zero.2
    apply eq_empty_iff_forall_notMem.2
    intro p hp
    have hi := card_le_card (mem_filter.1 hp).2
    rw [shift_card,show square.card=4 by decide,hn] at hi
    omega
  have hz : (∑ A ∈ sample k b, ((anchors square A).card : ℚ)) = 0 :=
    sum_eq_zero (fun A ha => by simp [z A ha])
  simp [mean,hz]

theorem exact_mean (k : ℕ) (b : Bool) :
    mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ) := by
  have h := square_marked k (fun A => (!b || holeFree A) = true) (fun d A => sample_stable d A b)
  unfold mean
  congr 1
  exact_mod_cast h.symm

theorem frequency_marked (k t : ℕ) (b : Bool) :
    frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card := by
  let H (A : Shape) := (anchors square A).card=t ∧ (!b || holeFree A)=true
  have hstable d A : H (shift d A) ↔ H A := by
    unfold H; rw [anchors_translate,shift_card,sample_stable]
  have hh := square_marked k H hstable
  have hsum : (∑ A ∈ (fixed (k+3)).filter H, (anchors square A).card) =
      frequency (k+3) t b * t :=
    sum_const_nat (fun A ha => (mem_filter.1 ha).2.1)
  rw [←hsum,←hh]
  congr 1
  ext p
  simp only [H,squareSeed,mem_filter]
  tauto

theorem numeric_bound {n t : ℕ} {A : Shape} (hc : Connected A) (hne : A.Nonempty)
    (hn : A.card=n) (ht : (anchors square A).card=t) :
    t<n ∧ 4*n ≤ (n+1-t)^2 := by
  let w := (A.image Prod.fst).card
  let h := (A.image Prod.snd).card
  have hw : 0<w := card_pos.2 (hne.image _)
  have hh : 0<h := card_pos.2 (hne.image _)
  have hB := block_bound A hc hne
  have hC := box_capacity A
  rw [hn,ht] at hB
  change t+w+h≤n+1 at hB
  rw [hn] at hC
  change n≤w*h at hC
  have hsum : w+h≤n+1-t := by omega
  have hsq : 4*(w*h) ≤ (w+h)^2 := by
    rcases le_total w h with hw|hh
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hw
      rw [hd]; nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
      rw [hd]; nlinarith
  exact ⟨by omega,(Nat.mul_le_mul_left 4 hC).trans (hsq.trans (Nat.pow_le_pow_left hsum 2))⟩

theorem attain {n t : ℕ} (ht : t<n) (sq : 4*n ≤ (n+1-t)^2) :
    ∃ A : Shape, Connected A ∧ A.Nonempty ∧ holeFree A=true ∧ A.card=n ∧
      (anchors square A).card=t := by
  let s := n+1-t
  let w := s/2
  let h := s-w
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hw : 0<w := by dsimp [w]; omega
  have hh : 0<h := by dsimp [w,h]; omega
  have he : w+h-1+t = n := by dsimp [w,h,s]; omega
  have hcap : n ≤ w*h := by
    change 4*n ≤ s^2 at sq
    rcases Nat.mod_two_eq_zero_or_one s with hmod|hmod
    · have hs' : s=2*w := by dsimp [w]; omega
      have hh' : h=w := by dsimp [h]; omega
      rw [hs'] at sq; rw [hh']; nlinarith
    · have hs' : s=2*w+1 := by dsimp [w]; omega
      have hh' : h=w+1 := by dsimp [h]; omega
      rw [hs'] at sq; rw [hh']; nlinarith
  simpa [he] using ferrers_witness (t:=t) hw hh (he ▸ hcap)

theorem support (k t : ℕ) (b : Bool) :
    0 < frequency k t b ↔ t<k+1 ∧ 4*(k+1) ≤ (k+2-t)^2 := by
  rw [frequency,card_pos]
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨hf,ht,_⟩ := mem_filter.1 hA
    obtain ⟨hz,hc,hn⟩ := rooted_spec.1 (mem_filter.1 hf).1
    exact numeric_bound hc ⟨0,hz⟩ hn ht
  · rintro ⟨ht,hsq⟩
    obtain ⟨A,hc,hne,hfree,hn,hq⟩ := attain ht hsq
    obtain ⟨p,hp,ca⟩ := exists_root hne
    refine ⟨shift (-p) A,mem_filter.2 ⟨mem_filter.2 ⟨rooted_spec.2 ⟨ca.1,connected_shift _ hc,
      by simpa using hn⟩,ca⟩,?_,?_⟩⟩
    · simpa only [anchors_translate,shift_card] using hq
    · cases b <;> simp [holeFree_shift,hfree]

#print axioms small_mean
#print axioms exact_mean
#print axioms frequency_marked
#print axioms support
end Blocks
