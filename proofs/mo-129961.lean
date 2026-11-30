import OMAStatements.S_mo_129961
import Mathlib

/-!
# Computational complexity of a mandatory matroid intersection element

Source: https://mathoverflow.net/questions/129961
Credit: @Venkat-RJ

A triple has three ground elements and two private slots. Completing a triple
uses a shared slot. The second transversal enforces distinct coordinate values.
The final section proves an independent exponential oracle lower bound by
reserving one slot for elements outside a hidden set.
-/

namespace SlotAllocation

open OMA.S_mo_129961

variable {n m : ℕ}

def Full (S : Finset (Elem m)) (i : Fin m) := ∀ j, some (i,j) ∈ S
def fullSet (S : Finset (Elem m)) := Finset.univ.filter (fun i => ∀ j : Fin 3, some (i,j) ∈ S)

@[simp] theorem mem_full (S : Finset (Elem m)) (i : Fin m) : i ∈ fullSet S ↔ Full S i := by
  simp [fullSet,Full]

abbrev Load (S : Finset (Elem m)) := (fullSet S) ⊕ { _u : Unit // (none : Elem m) ∈ S }

theorem load_card (S : Finset (Elem m)) :
    Fintype.card (Load S) = (fullSet S).card + if none ∈ S then 1 else 0 := by
  classical
  by_cases h : (none : Elem m) ∈ S
  · simp [Load,h,-mem_full]
  · simp [Load,h,-mem_full]

theorem ind_le (S : Finset (Elem m)) (hS : Ind (@Allowed m n) S) : Fintype.card (Load S) ≤ n := by
  classical
  obtain ⟨f,inj,ok⟩ := hS
  have sharedSeat (i : fullSet S) : ∃ (j : Fin 3) (v : Fin n),
      f ⟨some (i.val,j),(mem_full S i).mp i.prop j⟩ = Sum.inl v := by
    by_contra! h
    have localOnly (j : Fin 3) : ∃ b : Fin 2,
        f ⟨some (i.val,j),(mem_full S i).mp i.prop j⟩ = Sum.inr (i.val,b) := by
      generalize hz : f ⟨some (i.val,j),(mem_full S i).mp i.prop j⟩ = z
      cases z with
      | inl v => exact (h j v hz).elim
      | inr z =>
        obtain ⟨t,b⟩ := z
        have o := ok ⟨some (i.val,j),(mem_full S i).mp i.prop j⟩
        rw [hz] at o
        exact ⟨b,by simp [show i.val = t from o]⟩
    choose a ha using localOnly
    have ia : Function.Injective a := by
      intro j k e
      have v := inj ((ha j).trans ((congrArg (fun z => Sum.inr (α := Fin n) (i.val,z)) e).trans (ha k).symm))
      simpa using congrArg Subtype.val v
    have := Fintype.card_le_of_injective a ia
    norm_num at this
  choose j v hv using sharedSeat
  have spec (a : {_u : Unit // (none : Elem m) ∈ S}) : ∃ c : Fin n, f ⟨none,a.prop⟩ = Sum.inl c := by
    generalize hz : f ⟨none,a.prop⟩ = z
    cases z with
    | inl c => exact ⟨c,rfl⟩
    | inr p =>
      have o := ok ⟨none,a.prop⟩
      rw [hz] at o
      exact False.elim o
  choose u hu using spec
  let toSlot : Load S → Fin n := Sum.elim v u
  have hi : Function.Injective toSlot := by
    intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have e := inj ((hv a).trans ((congrArg (Sum.inl (β := Fin m × Fin 2)) eq).trans (hv b).symm))
        have hab : a.val = b.val := by simpa using congrArg (fun x : S => x.val.map Prod.fst) e
        exact congrArg Sum.inl (Subtype.ext hab)
      | inr b =>
        have e := inj ((hv a).trans ((congrArg (Sum.inl (β := Fin m × Fin 2)) eq).trans (hu b).symm))
        exact (by simpa using congrArg Subtype.val e : False).elim
    | inr a =>
      cases b with
      | inr b => exact congrArg Sum.inr (Subsingleton.elim _ _)
      | inl b =>
        have e := inj ((hu a).trans ((congrArg (Sum.inl (β := Fin m × Fin 2)) eq).trans (hv b).symm))
        exact (by simpa using congrArg Subtype.val e : False).elim
  simpa using Fintype.card_le_of_injective toSlot hi

end SlotAllocation

namespace SlotAllocation

open OMA.S_mo_129961

variable {n m : ℕ}

theorem ind_of_le (S : Finset (Elem m)) (hle : Fintype.card (Load S) ≤ n) :
    Ind (@Allowed m n) S := by
  classical
  let U : Load S ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hle)
  have hpivot (i : Fin m) : ∃ j : Fin 3, some (i,j) ∈ S → i ∈ fullSet S := by
    by_cases h : i ∈ fullSet S
    · exact ⟨0,fun _ => h⟩
    have notAll : ¬ ∀ j : Fin 3, some (i,j) ∈ S := fun h' => h ((mem_full S i).mpr h')
    push Not at notAll
    obtain ⟨j,hj⟩ := notAll
    exact ⟨j,fun e => (hj e).elim⟩
  choose pivot hp using hpivot
  let rem (i : Fin m) := (Finset.univ : Finset (Fin 3)).erase (pivot i)
  let priv (i : Fin m) : rem i ≃ Fin 2 :=
    Finset.equivFinOfCardEq (by simp [rem,Finset.card_erase_of_mem])
  let f : (e : S) → Slot n m := fun e => match e with
    | ⟨none,hx⟩ => .inl (U (.inr ⟨(),hx⟩))
    | ⟨some (i,j),hx⟩ =>
      if hj : j = pivot i then .inl (U (.inl ⟨i,hp i (hj ▸ hx)⟩))
      else .inr (i,priv i ⟨j,by simpa [rem] using hj⟩)
  let dec : Slot n m → Elem m
    | .inl z => match Function.partialInv U z with
      | some (.inl i) => some (i.val,pivot i.val)
      | _ => none
    | .inr (i,u) => some (i,((priv i).symm u).val)
  have inv (e : S) : dec (f e) = e.val := by
    obtain ⟨e,he⟩ := e
    rcases e with _ | ⟨i,j⟩
    · simp [f,dec,Function.partialInv_left U.injective]
    · by_cases hj : j = pivot i
      · subst j
        simp [f,dec,Function.partialInv_left U.injective]
      · simp [f,dec,hj]
  refine ⟨f,fun {a b} eq => Subtype.ext ((inv a).symm.trans ((congrArg dec eq).trans (inv b))),?_⟩
  rintro ⟨(_|⟨i,j⟩),he⟩
  · trivial
  · by_cases h : j = pivot i <;> simp [f,h,Allowed]

theorem allowed_iff (S : Finset (Elem m)) :
    Ind (@Allowed m n) S ↔ (fullSet S).card + (if none ∈ S then 1 else 0) ≤ n := by
  rw [← load_card]
  exact ⟨ind_le S,ind_of_le S⟩

end SlotAllocation

namespace SlotAllocation

open OMA.S_mo_129961

variable {m n : ℕ} (d : Fin m → Fin 3 → Fin n)

def Rainbow (S : Finset (Elem m)) := ∀ e ∈ S, ∀ u ∈ S, color d e = color d u → e = u

theorem rainbow_iff (S : Finset (Elem m)) :
    Ind (fun e c => color d e = c) S ↔ Rainbow d S := by
  constructor
  · rintro ⟨f,hi,ok⟩ e he u hu c
    exact congrArg Subtype.val (hi ((ok ⟨e,he⟩).symm.trans (c.trans (ok ⟨u,hu⟩))))
  · intro r
    exact ⟨fun e => color d e.val,fun {a b} eq => Subtype.ext (r _ a.prop _ b.prop eq),fun _ => rfl⟩

theorem rainbow_insert (S : Finset (Elem m)) (r : Rainbow d S) : Rainbow d (insert none S) := by
  intro a ha b hb eq
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases b with _ | ⟨i,j⟩
    · rfl
    · simp [color] at eq
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · rcases a with _ | ⟨i,j⟩
      · rfl
      · simp [color] at eq
    · exact r _ ha _ hb eq

@[simp] theorem full_insert (S : Finset (Elem m)) : fullSet (insert none S) = fullSet S := by
  ext i
  simp [Full]

theorem coord_injective {S : Finset (Elem m)} (r : Rainbow d S) (j : Fin 3) :
    Function.Injective (fun i : fullSet S => d i.val j) := by
  intro a b eq
  have h := r _ ((mem_full S a).mp a.prop j) _ ((mem_full S b).mp b.prop j) (by simp [color,eq])
  exact Subtype.ext (by simpa using h)

theorem full_le {S : Finset (Elem m)} (r : Rainbow d S) : (fullSet S).card ≤ n := by
  simpa using Fintype.card_le_of_injective _ (coord_injective d r 0)

theorem perfect_of_full {S : Finset (Elem m)} (r : Rainbow d S) (h : n ≤ (fullSet S).card) : Perfect d := by
  let f : Fin n ↪ fullSet S := (Fin.castLEEmb h).trans (fullSet S).equivFin.symm.toEmbedding
  exact ⟨fun i => (f i).val, fun j => (coord_injective d r j).comp f.injective⟩

theorem pack (p : Perfect d) : ∃ S : Finset (Elem m),
    none ∉ S ∧ Rainbow d S ∧ (fullSet S).card = n := by
  classical
  obtain ⟨pick,hpick⟩ := p
  let S : Finset (Elem m) := Finset.univ.image (fun ij : Fin n × Fin 3 => some (pick ij.1,ij.2))
  have memS (e : Elem m) : e ∈ S ↔ ∃ (i : Fin n) (j : Fin 3), some (pick i,j) = e := by
    simp [S]
  have rainbow : Rainbow d S := by
    intro a ha b hb eq
    obtain ⟨i,j,rfl⟩ := (memS _).mp ha
    obtain ⟨i',j',rfl⟩ := (memS _).mp hb
    have eqp : (j,d (pick i) j) = (j',d (pick i') j') := Option.some.inj eq
    have jj := congrArg Prod.fst eqp
    change j = j' at jj
    have dd := congrArg Prod.snd eqp
    subst j'
    have ii := hpick j dd
    rw [ii]
  have full (i : Fin n) : pick i ∈ fullSet S := (mem_full S _).mpr (fun j => (memS _).mpr ⟨i,j,rfl⟩)
  have ip : Function.Injective pick := fun {a b} e => hpick 0 (congrArg (fun t => d t 0) e)
  have lo := Fintype.card_le_of_injective (fun i : Fin n => (⟨pick i,full i⟩ : fullSet S))
    (fun {a b} e => ip (congrArg Subtype.val e))
  refine ⟨S,?_,rainbow,le_antisymm (full_le d rainbow) ?_⟩
  · simp [memS]
  · simpa only [Fintype.card_fin,Fintype.card_coe] using lo

end SlotAllocation

namespace SlotAllocation

open OMA.S_mo_129961

variable {m n : ℕ} (d : Fin m → Fin 3 → Fin n)

theorem hereditary {E V : Type*} {inc : E → V → Prop} {S T : Finset E}
    (st : S ⊆ T) (h : Ind inc T) : Ind inc S := by
  obtain ⟨f,hi,ok⟩ := h
  let g : S → T := fun a => ⟨a.val,st a.prop⟩
  exact ⟨f ∘ g,hi.comp (fun {a b} e => Subtype.ext (congrArg (fun t : T => t.val) e)),fun a => ok (g a)⟩

theorem extend {S : Finset (Elem m)} (hs : Common d S) :
    ∃ M, S ⊆ M ∧ MaximalCommon d M := by
  classical
  let candidates := Finset.univ.filter (fun T : Finset (Elem m) => S ⊆ T ∧ Common d T)
  have mem (T : Finset (Elem m)) : T ∈ candidates ↔ S ⊆ T ∧ Common d T := by simp [candidates]
  obtain ⟨M, hm, biggest⟩ := candidates.exists_max_image Finset.card ⟨S,(mem S).mpr ⟨fun _ h => h,hs⟩⟩
  obtain ⟨sm,cm⟩ := (mem M).mp hm
  refine ⟨M,sm,cm,?_⟩
  intro T ct mt
  exact (Finset.eq_of_subset_of_card_le mt (biggest T ((mem T).mpr ⟨sm.trans mt,ct⟩))).symm.subset

theorem mandatory_iff : (∀ S, MaximalCommon d S → none ∈ S) ↔ ¬ Perfect d := by
  classical
  constructor
  · intro all p
    obtain ⟨S,hn,r,hq⟩ := pack d p
    have common : Common d S := ⟨(allowed_iff S).mpr (by simp [hn,hq]),(rainbow_iff d S).mpr r⟩
    obtain ⟨M,sm,hm⟩ := extend d common
    have xm := all M hm
    have sub : insert none S ⊆ M := Finset.insert_subset xm sm
    have bad := (allowed_iff (insert none S)).mp (hereditary sub hm.1.1)
    simp [hq] at bad
  · intro no S max
    by_contra missing
    have r := (rainbow_iff d S).mp max.1.2
    have lt : (fullSet S).card < n := lt_of_not_ge (fun h => no (perfect_of_full d r h))
    have ci : Common d (insert none S) := by
      refine ⟨(allowed_iff _).mpr ?_,(rainbow_iff d _).mpr (rainbow_insert d S r)⟩
      simpa using lt
    exact missing (max.2 _ ci (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

end SlotAllocation

namespace OracleMatroid

open OMA.S_mo_129961

variable {E : Type*} [DecidableEq E] {n : ℕ}

def Reserved (P : E → Prop) (e : E) : Option (Fin n) → Prop
  | none => P e
  | some _ => True

theorem reserved_iff (P : E → Prop) (S : Finset E) :
    Ind (@Reserved E n P) S ↔ S.card ≤ n ∨ (S.card ≤ n+1 ∧ ∃ e ∈ S, P e) := by
  classical
  constructor
  · rintro ⟨f,hi,ok⟩
    by_cases ex : ∃ e ∈ S, P e
    · exact Or.inr ⟨by simpa using Fintype.card_le_of_injective f hi, ex⟩
    left
    have ordinary (e : S) : ∃ z : Fin n, f e = some z := by
      cases h : f e with
      | some z => exact ⟨z,rfl⟩
      | none =>
        have o := ok e
        rw [h] at o
        exact (ex ⟨e.val,e.prop,o⟩).elim
    choose g hg using ordinary
    have ig : Function.Injective g := fun {a b} eq => hi ((hg a).trans ((congrArg some eq).trans (hg b).symm))
    simpa using Fintype.card_le_of_injective g ig
  · rintro (small | ⟨lim,e,he,ok⟩)
    · let g := S.equivFin.toEmbedding.trans (Fin.castLEEmb small)
      exact ⟨fun x => some (g x),fun {_ _} eq => g.injective (Option.some.inj eq),fun _ => trivial⟩
    · have bound : (S.erase e).card ≤ n := by rw [Finset.card_erase_of_mem he]; omega
      let g := (S.erase e).equivFin.toEmbedding.trans (Fin.castLEEmb bound)
      let f (x : S) : Option (Fin n) :=
        if h : x.val = e then none else some (g ⟨x.val,Finset.mem_erase.mpr ⟨h,x.prop⟩⟩)
      refine ⟨f,?_,?_⟩
      · intro a b eq
        by_cases a' : a.val = e <;> by_cases b' : b.val = e
        · exact Subtype.ext (a'.trans b'.symm)
        · simp [f,a',b'] at eq
        · simp [f,a',b'] at eq
        · simp only [f,dif_neg a',dif_neg b',Option.some.injEq,EmbeddingLike.apply_eq_iff_eq] at eq
          exact Subtype.ext (congrArg (fun x : S.erase e => x.val) eq)
      · intro x
        by_cases h : x.val = e
        · simpa [f,h,Reserved] using ok
        · simp [f,h,Reserved]

theorem free_iff (S : Finset E) : Ind (@Reserved E n (fun _ => True)) S ↔ S.card ≤ n+1 := by
  rw [reserved_iff]
  by_cases empty : S = ∅
  · simp [empty]
  · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    constructor
    · rintro (sm | ⟨lim,_⟩)
      · omega
      · exact lim
    · exact fun lim => Or.inr ⟨lim,e,he,trivial⟩

theorem forbidden_iff (S H : Finset E) (hc : H.card = n+1) :
    Ind (@Reserved E n (fun e => e ∉ H)) S ↔ S.card ≤ n+1 ∧ S ≠ H := by
  rw [reserved_iff]
  constructor
  · rintro (sm | ⟨lim,e,hs,hh⟩)
    · refine ⟨by omega,?_⟩
      rintro rfl
      omega
    · exact ⟨lim,fun eq => hh (eq ▸ hs)⟩
  · rintro ⟨lim,ne⟩
    by_cases sm : S.card ≤ n
    · exact Or.inl sm
    right
    refine ⟨lim,?_⟩
    by_contra! no
    exact ne (Finset.eq_of_subset_of_card_le (fun e he => no e he) (by omega))

end OracleMatroid

namespace OracleMatroid

open OMA.S_mo_129961
variable {n : ℕ}

abbrev OElem (n : ℕ) := Option (Fin n × Bool)
def group (e : OElem n) : Option (Fin n) := e.map Prod.fst

def second (e : OElem n) (s : Option (Fin n)) := group e = s

def Every {E V W : Type*} (A : E → V → Prop) (B : E → W → Prop) (x : E) :=
  ∀ S, Ind A S → Ind B S → (∀ T, S ⊆ T → Ind A T → Ind B T → T ⊆ S) → x ∈ S

theorem paired (S : Finset (OElem n)) :
    Ind second S ↔ Function.Injective (fun e : S => group e.val) := by
  constructor
  · rintro ⟨f,hi,ok⟩ a b eq
    exact hi ((ok a).symm.trans (eq.trans (ok b)))
  · exact fun hi => ⟨_,hi,fun _ => rfl⟩

theorem add_x (S : Finset (OElem n)) (h : Ind second S) : Ind second (insert none S) := by
  apply (paired _).mpr
  rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
  apply Subtype.ext
  change group a = group b at eq
  rcases a with _ | ⟨i,v⟩ <;> rcases b with _ | ⟨j,w⟩
  · rfl
  · simp [group] at eq
  · simp [group] at eq
  · exact congrArg (fun x : S => x.val) ((paired S).mp h (a₁ := ⟨_,by simpa using ha⟩)
        (a₂ := ⟨_,by simpa using hb⟩) eq)

theorem paired_bound (S : Finset (OElem n)) (h : Ind second S) : S.card ≤ n+1 := by
  simpa using Fintype.card_le_of_injective _ ((paired S).mp h)

theorem free_mandatory : Every (@Reserved (OElem n) n (fun _ => True)) second none := by
  intro S _ b maximal
  have ins := add_x S b
  exact maximal _ (Finset.subset_insert _ S) ((free_iff _).mpr (paired_bound _ ins)) ins (Finset.mem_insert_self _ _)

def transversal (f : Fin n → Bool) : Finset (OElem n) := Finset.univ.image (fun i => some (i,f i))
def forbidden (f : Fin n → Bool) := insert none (transversal f)

@[simp] theorem mem_trans (f : Fin n → Bool) (i : Fin n) (b : Bool) :
    some (i,b) ∈ transversal f ↔ f i = b := by simp [transversal]

@[simp] theorem none_not (f : Fin n → Bool) : none ∉ transversal f := by simp [transversal]
@[simp] theorem size_trans (f : Fin n → Bool) : (transversal f).card = n := by
  have hi : Function.Injective (fun i : Fin n => some (i,f i)) := fun _ _ h => by simpa using congrArg (fun e => e.map Prod.fst) h
  simp [transversal,Finset.card_image_of_injective _ hi]

@[simp] theorem size_forbid (f : Fin n → Bool) : (forbidden f).card = n+1 := by simp [forbidden]

theorem forbid_inj : Function.Injective (@forbidden n) := by
  intro f g eq
  funext i
  have hi : some (i,f i) ∈ forbidden g := eq ▸ (by simp [forbidden] : some (i,f i) ∈ forbidden f)
  simpa [forbidden,eq_comm] using hi

theorem without_mandatory (f : Fin n → Bool) :
    ¬ Every (@Reserved (OElem n) n (fun e => e ∉ forbidden f)) second none := by
  intro all
  let S := transversal f
  have ia : Ind (@Reserved (OElem n) n (fun e => e ∉ forbidden f)) S := (reserved_iff _ _).mpr (Or.inl (by simp [S]))
  have ib : Ind second S := by
    apply (paired S).mpr
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    apply Subtype.ext
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hb
    simp [group] at eq
    subst j
    rfl
  have yes := all S ia ib (by
    intro T st at' bt e he
    have th : T ⊆ forbidden f := by
      rintro (_|⟨i,b⟩) t
      · exact Finset.mem_insert_self _ _
      · have selected : some (i,f i) ∈ S := by simp [S]
        have eq := (paired _).mp bt (a₁ := ⟨_,t⟩) (a₂ := ⟨_,st selected⟩) (by rfl)
        have same := congrArg Subtype.val eq
        change some (i,b) = some (i,f i) at same
        rw [same]
        exact Finset.mem_insert_of_mem selected
    by_cases na : none ∈ T
    · have ht : forbidden f ⊆ T := Finset.insert_subset na st
      exact ((forbidden_iff T _ (size_forbid f)).mp at').2 (Finset.Subset.antisymm th ht) |>.elim
    · simpa [forbidden,S,show e ≠ none from fun h => na (h ▸ he)] using th he)
  exact none_not f yes

theorem adversary (n : ℕ) :
    ∃ A B : OElem n → Option (Fin n) → Prop, Every A B none ∧
      ∀ Q : Finset (Finset (OElem n)), Q.card < 2^n →
        ∃ A' : OElem n → Option (Fin n) → Prop, ¬ Every A' B none ∧
          (∀ S ∈ Q, Ind A S ↔ Ind A' S) := by
  classical
  refine ⟨Reserved (fun _ => True),second,free_mandatory,?_⟩
  intro Q lim
  have ex : ∃ f : Fin n → Bool, forbidden f ∉ Q := by
    by_contra! all
    let g (f : Fin n → Bool) : Q := ⟨forbidden f,all f⟩
    have ig : Function.Injective g := fun {f f'} e => forbid_inj (congrArg Subtype.val e)
    have count := Fintype.card_le_of_injective g ig
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] at count
    omega
  obtain ⟨f,hf⟩ := ex
  refine ⟨Reserved (fun e => e ∉ forbidden f),without_mandatory f,?_⟩
  intro S hs
  rw [free_iff,forbidden_iff _ _ (size_forbid f)]
  simp [show S ≠ forbidden f from fun e => hf (e ▸ hs)]

end OracleMatroid

theorem OMA.solution : type_of% @OMA.S_mo_129961.main :=
  ⟨fun _ _ d => SlotAllocation.mandatory_iff d, OracleMatroid.adversary⟩
