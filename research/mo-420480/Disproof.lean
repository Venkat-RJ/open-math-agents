import GroupUndecidability
import OMAStatements.S_mo_420480

/-!
# No uniform extension algorithm exists, even on a singleton

This file imports the MIT-licensed formalization by Marc Kegel, Shana Yunsheng Li
and Qiuyu Ren, commit fb4a401e8fbdba36e7b35c11fde2baa15592e185.
https://github.com/32805433/Adian-Rabin

Their two-generator ten-relator Adian-Rabin family has undecidable triviality.
Three singleton extension tests would determine triviality. The statements
and proofs below give this reduction on the exact encoded project input.
-/

namespace PartialActionUndecidable

open OMA.S_mo_420480 Undecidability

def eraseWord (w : Undecidability.Word 2) : List (ℕ × Bool) := w.map fun l => (l.1.val,l.2)

theorem read_erase (w : Undecidability.Word 2) : readWord 2 (eraseWord w) = w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨i,b⟩
    change readWord 2 ((i.val,b) :: eraseWord w) = (i,b) :: w
    simp only [readWord,List.filterMap_cons,dif_pos i.isLt,Fin.eta]
    exact congrArg (List.cons (i,b)) ih

def encodedRels (P : FP 2 10) : List (List (ℕ × Bool)) :=
  List.ofFn fun i => eraseWord (P.relator i)

def probe (P : FP 2 10) (L : List (Fin 2)) : Input :=
  (2, encodedRels P,1,L.map fun i => (i.val,0,0))

theorem relations_probe (P : FP 2 10) : relations 2 (encodedRels P) = P.relSet := by
  ext g
  change (∃ w ∈ List.ofFn (fun i => eraseWord (P.relator i)), _) ↔ ∃ i, _
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨i,by rwa [read_erase] at he⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simpa only [read_erase] using hi⟩

theorem probe_valid (P : FP 2 10) (L : List (Fin 2)) : Valid (probe P L) := by
  simp only [Valid,probe,encodedRels,List.mem_ofFn,List.mem_map]
  constructor
  · rintro _ ⟨i,rfl⟩ _ hl
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
    exact l.1.isLt
  constructor
  · rintro _ ⟨i,_,rfl⟩
    exact ⟨i.isLt,Nat.zero_lt_one,Nat.zero_lt_one⟩
  · intro i a b c
    constructor <;> rintro ⟨j,_,e⟩ ⟨k,_,f⟩ <;> simp only [Prod.mk.injEq] at e f <;> omega

theorem probe_iff (P : FP 2 10) (L : List (Fin 2)) :
    ExtendsInput (probe P L) ↔ GeneratedExtension (PresentedGroup.of (rels := P.relSet))
      (fun i (_ _ : Fin 1) => i ∈ L) := by
  change GeneratedExtension (PresentedGroup.of (rels := relations 2 (encodedRels P))) _ ↔ _
  rw [relations_probe]
  have h : (fun (i : Fin 2) (u v : Fin 1) => ((i.val,u.val,v.val) : ℕ × ℕ × ℕ) ∈
      L.map (fun i => (i.val,0,0))) = (fun i (_ _ : Fin 1) => i ∈ L) := by
    funext i u v
    have ux := Fin.eq_zero u
    have vx := Fin.eq_zero v
    subst u; subst v
    fin_cases i <;> simp
  change GeneratedExtension (PresentedGroup.of (rels := P.relSet)) (fun (i : Fin 2) (u v : Fin 1) => ((i.val,u.val,v.val) : ℕ × ℕ × ℕ) ∈ L.map (fun i => (i.val,0,0))) ↔ _
  rw [h]

theorem support_identity {G : Type*} [Group G] (s : Fin 2 → G) (L : List (Fin 2))
    (keep : ∀ i, i ∈ L ↔ s i = 1) :
    GeneratedExtension s (fun i (_ _ : Fin 1) => i ∈ L) := by
  let D := fun (i : Fin 2) (_ _ : Fin 1) => i ∈ L
  have val {g : G} {x y : Fin 1} (p : Path s D g x y) : g = 1 := by
    induction p with
    | refl => rfl
    | edge i _ _ h => exact (keep i).mp h
    | rev _ ih => simp [ih]
    | join _ _ ih jh => simp [ih,jh]
  refine ⟨fun g _ _ => g=1, fun _ _ _ _ _ _ => Subsingleton.elim _ _,
    fun x y => ⟨fun _ => Subsingleton.elim _ _,fun _ => rfl⟩,?_,?_,
    fun i _ _ => (keep i).symm,?_⟩
  · intro g _ _; simp
  · intro g h _ _ _ a b; simp [a,b]
  · intro g x y
    refine ⟨fun hg => ?_, val⟩
    rw [hg,Subsingleton.elim x y]
    exact OMA.S_mo_420480.Path.refl _

theorem forbidden {P : FP 2 10} (triv : P.presentsTrivial) {L : List (Fin 2)}
    {i : Fin 2} (out : i ∉ L) : ¬ ExtendsInput (probe P L) := by
  intro ext
  obtain ⟨R,_,identity,_,_,matchGen,_⟩ := (probe_iff P L).mp ext
  let _ := (FP.presentsTrivial_iff_subsingleton P).mp triv
  have gi : (PresentedGroup.of i : P.Group) = 1 := Subsingleton.elim _ _
  apply out
  exact (matchGen i 0 0).mp (gi.symm ▸ (identity 0 0).mpr rfl)

theorem nontrivial_iff (P : FP 2 10) :
    ¬ P.presentsTrivial ↔ ExtendsInput (probe P []) ∨ ExtendsInput (probe P [0]) ∨
      ExtendsInput (probe P [1]) := by
  constructor
  · intro nt
    let s := PresentedGroup.of (rels := P.relSet)
    by_cases h0 : s 0 = 1
    · have h1 : s 1 ≠ 1 := fun h => nt (P.presentsTrivial_of_generator_eq_one (by
        intro i; fin_cases i <;> assumption))
      exact Or.inr (Or.inl ((probe_iff _ _).mpr (support_identity s _ (by
        intro i; fin_cases i <;> simp_all))))
    · by_cases h1 : s 1 = 1
      · exact Or.inr (Or.inr ((probe_iff _ _).mpr (support_identity s _ (by
          intro i; fin_cases i <;> simp_all))))
      · exact Or.inl ((probe_iff _ _).mpr (support_identity s _ (by
          intro i; fin_cases i <;> simp_all)))
  · rintro (h|h|h) triv
    · exact forbidden triv (i:=0) (by decide) h
    · exact forbidden triv (i:=1) (by decide) h
    · exact forbidden triv (i:=0) (by decide) h

theorem eraseWord_computable : Computable eraseWord := by
  apply Primrec.to_comp
  exact Primrec.list_map Primrec.id
    ((Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem probe_computable {A : ℕ → FP 2 10} (eff : FP.Effective A) (L : List (Fin 2)) :
    Computable fun j => probe (A j) L := by
  have rs : Computable fun j => encodedRels (A j) :=
    Computable.list_ofFn fun i => eraseWord_computable.comp (eff.comp Computable.id (Computable.const i))
  exact (Computable.const 2).pair (rs.pair (Computable.const _))

theorem no_uniform_solver : ¬ type_of% @OMA.S_mo_420480.main := by
  rintro ⟨solve,comp,correct⟩
  obtain ⟨A,eff,undec⟩ := exists_two_generator_ten_relator_adian_rabin_family
  let f (L : List (Fin 2)) (j : ℕ) := solve (probe (A j) L)
  have c (L : List (Fin 2)) : Computable (f L) := comp.comp (probe_computable eff L)
  let yes (j : ℕ) := f [] j || (f [0] j || f [1] j)
  have cyc : Computable yes := Primrec.or.to_comp.comp (c []) (Primrec.or.to_comp.comp (c [0]) (c [1]))
  have check : ComputablePred (fun j => yes j = true) :=
    ⟨inferInstance, by simpa using cyc⟩
  apply undec (check.not.of_eq _)
  intro j
  have iff : (yes j = true) ↔ ¬ (A j).presentsTrivial := by
    simp only [yes,f,Bool.or_eq_true,correct _ (probe_valid _ _)]
    exact (nontrivial_iff _).symm
  tauto

end PartialActionUndecidable

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_420480.main :=
  PartialActionUndecidable.no_uniform_solver

#print axioms OMA.disproof
