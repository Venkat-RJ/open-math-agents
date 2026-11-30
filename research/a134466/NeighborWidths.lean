import Standalone

namespace A134466After
open OMA.S_oeis_a134466 A134466 A134466Factors A134466Cycle A134466Linearize A134466Equality

theorem next_distinct {E k : ℕ} [NeZero E] (x : Fin E → Bool)
    (hc : Function.Injective (fun i => window x i k)) :
    Function.Injective (fun i => window x i (k+1)) := by
  intro i j h
  apply hc
  funext t
  exact congrFun h t.castSucc

theorem nonconstant_zero_edge {E k : ℕ} [NeZero E] (hE : 2 ≤ E) (x : Fin E → Bool)
    (hc : Function.Injective (fun i => window x i k)) (s : Fin E) :
    window x s (k+1) ≠ fun _ => false := by
  intro h
  have he : window x s k = window x (advance s 1) k := by
    funext t
    have h₁ := congrFun h t.castSucc
    have h₂ := congrFun h t.succ
    change x ⟨(s.val+t.val)%E,_⟩ = false at h₁
    change x ⟨(s.val+(t.val+1))%E,_⟩ = false at h₂
    change x ⟨(s.val+t.val)%E,_⟩ = x ⟨((s.val+1)%E+t.val)%E,_⟩
    refine h₁.trans (h₂.symm.trans (congrArg x (Fin.ext ?_)))
    dsimp
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have eq := congrArg Fin.val (hc he)
  change s.val = (s.val+1)%E at eq
  have hs := s.isLt
  by_cases hlt : s.val+1 < E
  · rw [Nat.mod_eq_of_lt hlt] at eq
    omega
  · have hh : s.val+1 = E := by omega
    rw [hh,Nat.mod_self] at eq
    omega

theorem max_after (k : ℕ) (hk : 1 ≤ k) :
    maxBlocks (2^k+k+1) = bound (2^k+k+1) := by
  obtain ⟨x,hx⟩ := classical_cycle k hk
  obtain ⟨s,hs⟩ := hx.surjective (fun _ => false)
  change window x s k = (fun _ => false) at hs
  let E := 2^k
  have hE : 2 ≤ E := by
    simpa [E] using Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hk
  let w := line x s (E+k)
  have lw : w.length = E+k := length_line ..
  have base := simple x s (next_distinct x hx.injective) (N := E+k) (by omega)
  have wc : Complete (false::w) k := prepend_complete (covers x s hx.surjective (by omega)) _
  have zero : (false::w).take (k+1) = List.replicate (k+1) false := by
    rw [List.take_succ_cons,List.replicate_succ]; congr 1
    rw [initial_line x s (by omega),hs,List.ofFn_const]
  have wd : Distinct (false::w) (k+1) := by
    apply prepend_distinct (by simp only [length_line]; omega) base
    intro he
    obtain ⟨i,hi,eq⟩ := mem_windows.mp he
    rw [lw] at hi
    rw [zero,←List.ofFn_const] at eq
    have hwin := (slice_line x s (show i+(k+1) ≤ E+k by omega)).symm.trans eq
    exact nonconstant_zero_edge hE x hx.injective (advance s i) (List.ofFn_injective hwin)
  simpa [List.length_cons,lw,E] using maximum_of_bound (bound_of_complete_distinct wc wd)

/-- Every predicted repetition is immediately followed by a strict increase. -/
theorem strict_after (k : ℕ) (hk : 1 ≤ k) : a (2^k+k) < a (2^k+k+1) := by
  let E := 2^k
  let n := E+k
  have he : 2 ≤ E := by simpa [E] using Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hk
  have hl : 2^(E-1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
  obtain ⟨x,hc,hd⟩ := power_cycle k hk
  obtain ⟨b,hb,hbest⟩ := small_witness x hc hd
  have hs := scanner n
  have hb' : b < 2^(E-1) := hb
  have hsmall : a n < 2^(E-1) := ((hs.2.2 _ (hb'.trans_le hl)).2 hbest).trans_lt hb'
  suffices 2^(E-1) ≤ a (n+1) from hsmall.trans_le this
  by_contra! hz
  have hw := word_prepend_zeros (E-1) (k+2) (a (n+1)) hz
  have hlen : E-1+(k+2) = n+1 := by dsimp [n]; omega
  rw [hlen] at hw
  have opt := max_after k hk
  have apr := (scanner (n+1)).2.1
  have wu := length_word (n+1) (a (n+1))
  have d := distinct_of_bound (w := word (n+1) (a (n+1))) (k := k+1)
    (by rw [wu]; dsimp [n]; omega)
    (by rw [wu,←apr]; exact opt)
    (by rw [wu,pow_succ]; change n+1+1-(k+1) ≤ E*2; dsimp [n]; omega)
  exact no_long_prefix d _ hw

/-- Every predicted repetition is preceded by a strict increase as well. -/
theorem strict_before (k : ℕ) (hk : 1 ≤ k) : a (2^k+k-2) < a (2^k+k-1) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  let E := 2^(m+1)
  have ep : 2 ≤ E := by
    simpa [E] using Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ m+1 by omega)
  let N := E+m-1
  have arithmetic : N = 2^(m+1)+(m+1)-2 := by dsimp [N,E]; omega
  have upper_width : N+1 = 2^(m+1)+(m+1)-1 := by dsimp [N,E]; omega
  rw [←arithmetic,←upper_width]
  obtain ⟨x,h⟩ := classical_cycle (m+1) (by omega)
  obtain ⟨s,hs⟩ := h.surjective (fun _ => false)
  change window x s (m+1) = (fun _ => false) at hs
  have hc : Function.Surjective (fun i => window x i m) := by
    intro u
    obtain ⟨i,hi⟩ := h.surjective (Fin.lastCases false u)
    exact ⟨i,funext (fun t => (congrFun hi t.castSucc).trans (Fin.lastCases_castSucc ..))⟩
  let w := line x s N
  have lw : w.length = N := length_line ..
  have c : Complete w m := covers x s hc le_rfl
  have d : Distinct w (m+1) := simple x s h.injective (by change N+1-(m+1) ≤ E; dsimp [N]; omega)
  have opt := bound_of_complete_distinct c d
  have maxw := maximum_of_bound opt
  have zero : w.take (m+1) = List.replicate (m+1) false := by
    rw [initial_line x s (by dsimp [N]; omega),hs,List.ofFn_const]
  have hw : w = List.replicate (m+1) false ++ w.drop (m+1) := by rw [←zero,List.take_append_drop]
  have enc : encode w = encode (w.drop (m+1)) := by conv_lhs => rw [hw,encode_zeros]
  have es := encode_lt (w.drop (m+1))
  rw [List.length_drop,lw,show N-(m+1)=E-2 by dsimp [N]; omega,←enc] at es
  have eh := encode_lt w
  rw [lw] at eh
  have score : nblocks (word N (encode w)) = maxBlocks N := by rw [←lw,word_encode,opt,maxw]
  have hsmall := ((scanner N).2.2 _ eh).2 score
  suffices 2^(E-2) ≤ a (N+1) by omega
  by_contra! hz
  have hw' := word_prepend_zeros (E-2) (m+2) (a (N+1)) hz
  have total : E-2+(m+2) = N+1 := by dsimp [N]; omega
  rw [total] at hw'
  have maxn := max_before_power (m+1) (by omega)
  rw [←upper_width] at maxn
  have wu := length_word (N+1) (a (N+1))
  have target := distinct_of_bound (w := word (N+1) (a (N+1))) (k := m+1)
    (by rw [wu]; dsimp [N]; omega)
    (by rw [wu,←(scanner (N+1)).2.1]; exact maxn)
    (by rw [wu]; change N+1+1-(m+1) ≤ E; dsimp [N]; omega)
  exact no_long_prefix target _ hw'

end A134466After
