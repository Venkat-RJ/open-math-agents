import Mathlib

/-!
# Generating totally balanced hypergraphs

Source: https://mathoverflow.net/questions/494933
Credit: @Venkat-RJ

Vertices are labeled 0 through n-1. Each edge is encoded by its usual
binary subset mask, and bit e of a family code indicates membership of
edge e. These are simple hypergraphs: an edge may occur at most once.
The Boolean input selects whether to include families having the empty
edge. Isolated vertices are allowed. The generator must return every
eligible hyperedge family exactly once.
-/
namespace OMA.S_mo_494933

/-- The edge at j meets the selected cyclic vertices exactly at j and its successor. -/
def SpecialCycle (n H : ℕ) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ v : Fin k ↪ Fin n, ∀ j : Fin k, ∃ e < 2^n,
    H.testBit e = true ∧ ∀ i : Fin k,
      (e.testBit (v i).val = true ↔ i = j ∨ i.val = (j.val + 1) % k)

end OMA.S_mo_494933

namespace BalancedGenerator

def readDigit (b code i : ℕ) : ℕ := code / b^i % b

def packed (b : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k+1, v => v 0 + b * packed b k (fun i => v i.succ)

theorem pack_spec {b : ℕ} (hb : 0<b) (k : ℕ) (v : Fin k → ℕ) (hv : ∀ i,v i<b) :
    packed b k v < b^k ∧ ∀ i,readDigit b (packed b k v) i.val = v i := by
  induction k with
  | zero => exact ⟨by simp [packed],fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨bound,digit⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    have hh := hv 0
    constructor
    · rw [packed,pow_succ']
      have hl := Nat.mul_le_mul_left b bound
      nlinarith
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [readDigit,packed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
      · change (v 0+b*packed b k (fun t => v t.succ))/b^(j.val+1)%b = v j.succ
        rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hh,
          Nat.zero_add]
        exact digit j

def Matches (k e j vertex index : ℕ) : Prop :=
  (e.testBit vertex = true) = (decide (index=j ∨ index=(j+1)%k) = true)

instance (k e j vertex index) : Decidable (Matches k e j vertex index) := by
  unfold Matches
  exact decidable_of_iff ((e.testBit vertex) = decide (index=j ∨ index=(j+1)%k))
    (by cases e.testBit vertex <;> cases decide (index=j ∨ index=(j+1)%k) <;> simp)

def CodeCycle (n H : ℕ) : Prop :=
  ∃ k<n+1, 3≤k ∧ ∃ c<(n+1)^k,
    (∀ i<k, readDigit (n+1) c i < n) ∧
    (∀ i<k, ∀ j<k, i=j ∨ readDigit (n+1) c i ≠ readDigit (n+1) c j) ∧
    ∀ j<k, ∃ e<2^n, H.testBit e = true ∧
      ∀ i<k, Matches k e j (readDigit (n+1) c i) i

instance (n H) : Decidable (CodeCycle n H) := by unfold CodeCycle; infer_instance

theorem code_iff (n H : ℕ) : CodeCycle n H ↔ OMA.S_mo_494933.SpecialCycle n H := by
  constructor
  · rintro ⟨k,hk,hk3,c,hc,hv,hin,hed⟩
    let v : Fin k ↪ Fin n := ⟨fun i => ⟨readDigit (n+1) c i.val,hv i.val i.isLt⟩,by
      intro i j he
      rcases hin i.val i.isLt j.val j.isLt with h|h
      · exact Fin.ext h
      · exact (h (congrArg Fin.val he)).elim⟩
    refine ⟨k,hk3,v,?_⟩
    intro j
    obtain ⟨e,he,hinc,hm⟩ := hed j.val j.isLt
    refine ⟨e,he,hinc,?_⟩
    intro i
    change (e.testBit (readDigit (n+1) c i.val) = true ↔ i=j ∨ i.val=(j.val+1)%k)
    simpa only [Matches,eq_iff_iff,decide_eq_true_eq,Fin.ext_iff] using hm i.val i.isLt
  · rintro ⟨k,hk,v,edges⟩
    have hkn : k≤n := by simpa using Fintype.card_le_of_embedding v
    obtain ⟨bound,dig⟩ := pack_spec (b:=n+1) (Nat.zero_lt_succ _) k
      (fun i => (v i).val) (fun i => Nat.lt_succ_of_lt (v i).isLt)
    let c := packed (n+1) k fun i => (v i).val
    have read (i : ℕ) (hi : i<k) : readDigit (n+1) c i = (v ⟨i,hi⟩).val := dig ⟨i,hi⟩
    refine ⟨k,by omega,hk,c,bound,fun i hi => (read i hi) ▸ (v ⟨i,hi⟩).isLt,?_,?_⟩
    · intro i hi j hj
      by_cases h : i=j
      · exact Or.inl h
      · refine Or.inr ?_
        rw [read i hi,read j hj]
        exact fun h' => h (congrArg Fin.val (v.injective (Fin.ext h')))
    · intro j hj
      obtain ⟨e,he,hh,hd⟩ := edges ⟨j,hj⟩
      refine ⟨e,he,hh,?_⟩
      intro i hi
      simpa only [Matches,eq_iff_iff,decide_eq_true_eq,read i hi,Fin.ext_iff] using hd ⟨i,hi⟩

end BalancedGenerator

namespace BalancedGenerator

variable {α : Type} [Primcodable α]

private theorem pr_forall {k : α→ℕ} {P : α→ℕ→Prop} (hk : Primrec k)
    (hp : PrimrecPred fun z : α×ℕ => P z.1 z.2) : PrimrecPred fun x => ∀ i<k x, P x i := by
  have hr : PrimrecRel (fun (i : ℕ) (x : α) => P x i) :=
    hp.comp (Primrec.snd.pair Primrec.fst)
  exact (hr.forall_mem_list.comp (Primrec.list_range.comp hk) Primrec.id).of_eq (by simp)

private theorem pr_exists {k : α→ℕ} {P : α→ℕ→Prop} (hk : Primrec k)
    (hp : PrimrecPred fun z : α×ℕ => P z.1 z.2) : PrimrecPred fun x => ∃ i<k x, P x i := by
  have hr : PrimrecRel (fun (i : ℕ) (x : α) => P x i) :=
    hp.comp (Primrec.snd.pair Primrec.fst)
  exact (hr.exists_mem_list.comp (Primrec.list_range.comp hk) Primrec.id).of_eq (by simp)

private theorem pr_bit {a i : α→ℕ} (ha : Primrec a) (hi : Primrec i) :
    Primrec fun x => (a x).testBit (i x) := by
  have hstep : Primrec₂ (fun (_ : α) (x : ℕ) => Nat.div2 x) := Primrec.nat_div2.comp Primrec.snd
  have h := Primrec.nat_bodd.comp (Primrec.nat_iterate hi ha hstep)
  apply h.of_eq
  intro x
  have eq (k c : ℕ) : ((Nat.div2^[k]) c).bodd = c.testBit k := by
    induction k generalizing c with
    | zero => rfl
    | succ j ih => simpa [Function.iterate_succ_apply,Nat.testBit_succ,Nat.div2_val] using ih c.div2
  exact eq _ _

private theorem pr_pow {b k : α→ℕ} (hb : Primrec b) (hk : Primrec k) : Primrec fun x => (b x)^(k x) := by
  have step : Primrec₂ fun (x : α) (p : ℕ×ℕ) => p.2*b x :=
    Primrec.nat_mul.comp (Primrec.snd.comp .snd) (hb.comp .fst)
  apply (Primrec.nat_rec' hk (Primrec.const 1) step).of_eq
  intro x
  induction k x with
  | zero => rfl
  | succ j ih => simpa [pow_succ] using congrArg (fun z : ℕ => z*b x) ih

private theorem pr_digit {b c i : α→ℕ} (hb : Primrec b) (hc : Primrec c) (hi : Primrec i) :
    Primrec fun x => readDigit (b x) (c x) (i x) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (pr_pow hb hi)) hb

private theorem pr_matches {k e j v i : α→ℕ} (hk : Primrec k) (he : Primrec e) (hj : Primrec j)
    (hv : Primrec v) (hi : Primrec i) : PrimrecPred fun x => Matches (k x) (e x) (j x) (v x) (i x) := by
  have h := Primrec.eq.comp (pr_bit he hv) ((Primrec.eq.comp hi hj).or
    (Primrec.eq.comp hi (Primrec.nat_mod.comp (Primrec.nat_add.comp hj (.const 1)) hk))).decide
  apply h.of_eq
  intro x
  unfold Matches
  generalize (e x).testBit (v x) = b
  generalize decide (i x = j x ∨ i x = (j x + 1) % k x) = c
  cases b <;> cases c <;> simp

private theorem pr_Cycle {n H : α→ℕ} (hn : Primrec n) (hH : Primrec H) :
    PrimrecPred fun x => CodeCycle (n x) (H x) := by
  unfold CodeCycle
  have hn1 := Primrec.nat_add.comp hn (.const 1)
  apply pr_exists hn1
  apply PrimrecPred.and (Primrec.nat_le.comp (.const 3) .snd)
  apply pr_exists (pr_pow (hn1.comp .fst) .snd)
  have pk : Primrec fun x : (α×ℕ)×ℕ => x.1.2 := Primrec.snd.comp .fst
  have pn : Primrec fun x : (α×ℕ)×ℕ => n x.1.1 := (hn.comp .fst).comp .fst
  have pb : Primrec fun x : (α×ℕ)×ℕ => n x.1.1+1 := (hn1.comp .fst).comp .fst
  have pf : Primrec fun x : (α×ℕ)×ℕ => H x.1.1 := (hH.comp .fst).comp .fst
  have pc : Primrec fun x : (α×ℕ)×ℕ => x.2 := .snd
  apply PrimrecPred.and
  · apply pr_forall pk
    exact Primrec.nat_lt.comp (pr_digit (pb.comp .fst) (pc.comp .fst) .snd) (pn.comp .fst)
  apply PrimrecPred.and
  · apply pr_forall pk
    apply pr_forall (pk.comp .fst)
    exact (Primrec.eq.comp (Primrec.snd.comp .fst) .snd).or
      (Primrec.eq.comp (pr_digit ((pb.comp .fst).comp .fst) ((pc.comp .fst).comp .fst)
        (Primrec.snd.comp .fst)) (pr_digit ((pb.comp .fst).comp .fst)
        ((pc.comp .fst).comp .fst) .snd)).not
  · apply pr_forall pk
    apply pr_exists (pr_pow (.const 2) (pn.comp .fst))
    apply PrimrecPred.and (Primrec.eq.comp (pr_bit ((pf.comp .fst).comp .fst) .snd) (.const true))
    apply pr_forall ((pk.comp .fst).comp .fst)
    exact pr_matches (((pk.comp .fst).comp .fst).comp .fst) (Primrec.snd.comp .fst)
      ((Primrec.snd.comp .fst).comp .fst)
      (pr_digit (((pb.comp .fst).comp .fst).comp .fst) (((pc.comp .fst).comp .fst).comp .fst) .snd) .snd

def allowed (H : ℕ) (config : ℕ×Bool) : Prop :=
  (config.2=true ∨ H.testBit 0=false) ∧ ¬CodeCycle config.1 H

instance (H config) : Decidable (allowed H config) := by unfold allowed;infer_instance

def generate (n : ℕ) (emptyOK : Bool) : List ℕ :=
  (List.range (2^(2^n))).filter fun H => decide (allowed H (n,emptyOK))

theorem computable_generate : Computable₂ generate := by
  have h : PrimrecRel allowed := ((Primrec.eq.comp (Primrec.snd.comp .snd) (.const true)).or
    (Primrec.eq.comp (pr_bit .fst (.const 0)) (.const false))).and
      (pr_Cycle (Primrec.fst.comp .snd) .fst).not
  apply Primrec₂.to_comp
  exact h.listFilter.comp (Primrec.list_range.comp (pr_pow (.const 2) (pr_pow (.const 2) .fst))) .id

theorem whole : ∃ generate : ℕ → Bool → List ℕ, Computable₂ generate ∧
    ∀ n emptyOK, (generate n emptyOK).Nodup ∧
      ∀ H, H ∈ generate n emptyOK ↔
        H < 2^(2^n) ∧ (emptyOK = true ∨ H.testBit 0 = false) ∧ ¬OMA.S_mo_494933.SpecialCycle n H := by
  refine ⟨generate,computable_generate,?_⟩
  intro n emptyOK
  refine ⟨List.Nodup.filter _ List.nodup_range,?_⟩
  intro H
  constructor
  · intro h
    obtain ⟨hbound,hallowed⟩ := List.mem_filter.mp h
    have ha : allowed H (n,emptyOK) := of_decide_eq_true hallowed
    exact ⟨List.mem_range.mp hbound,ha.1,fun hs => ha.2 ((code_iff n H).2 hs)⟩
  · rintro ⟨hbound,he,hs⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hbound,decide_eq_true
      (show allowed H (n,emptyOK) from ⟨he,fun hc => hs ((code_iff n H).1 hc)⟩)⟩

end BalancedGenerator

#print axioms BalancedGenerator.whole
