import Mathlib

/-!
# Unit reductions of a maximal rational quaternion order

Source: https://mathoverflow.net/questions/398284
Credit: @Venkat-RJ

John Voight's Quaternion Algebras, Example 42.3.11, describes the integral
order in the definite algebra of discriminant 11 used here. This proof
checks its maximality and its units directly. Finite generation bounds the
coordinate denominators of every power in a candidate overorder, forcing
the reduced norm and trace to be integral. The trace pairing reduces
maximality to the anisotropy of x²+y² modulo 11. At primes 1 modulo 4,
arbitrarily large, the whole unit group reduces to diagonal matrices.

Reference: https://doi.org/10.1007/978-3-030-56694-4_42
-/

namespace OMA.S_mo_398284

def IsFullOrder {A : Type} [Ring A] [Algebra ℚ A] (O : Subalgebra ℤ A) : Prop :=
  Module.Finite ℤ O ∧ Submodule.span ℚ (O : Set A) = ⊤

def IsMaxOrder {A : Type} [Ring A] [Algebra ℚ A] (O : Subalgebra ℤ A) : Prop :=
  IsFullOrder O ∧ ∀ O' : Subalgebra ℤ A, IsFullOrder O' → O ≤ O' → O' = O

def SplitReduction {A : Type} [Ring A] (O : Subalgebra ℤ A) (p n : ℕ)
    (ρ : O →+* Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  Function.Surjective ρ ∧ ∀ x : O, ρ x = 0 ↔ ∃ y : O, x = (p : O)*y

def eventualNonBorel : Prop := ∀ (n : ℕ), 2 ≤ n →
    ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [IsSimpleRing A],
    (∀ a : A, (∀ x : A, Commute a x) → ∃ q : ℚ, a = algebraMap ℚ A q) →
    Module.finrank ℚ A = n^2 →
    ∀ (O : Subalgebra ℤ A), IsMaxOrder O → ∃ N : ℕ,
      ∀ (p : ℕ), p.Prime → N < p → ∀ ρ : O →+* Matrix (Fin n) (Fin n) (ZMod p),
        SplitReduction O p n ρ →
        ∃ u : Oˣ, ∃ i j : Fin n, j < i ∧ ρ (u : O) i j ≠ 0

end OMA.S_mo_398284

namespace QuaternionReduction

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

abbrev B (K : Type*) [Ring K] := QuaternionAlgebra K (-1) 0 (-11)

/-- The full split-algebra isomorphism at a prime admitting a square root of -1. -/
def coordinates {K : Type*} [Field K] (r : K) (x : B K) : M K :=
  !![x.re + r*x.imI, -11*(x.imJ+r*x.imK);x.imJ-r*x.imK,x.re-r*x.imI]

def splitEquiv {K : Type*} [Field K] (r : K) (hr : r^2=-1)
    (h₂ : (2:K)≠0) (h₁₁ : (11:K)≠0) : B K ≃ₐ[K] M K where
  toFun := coordinates r
  invFun T := ⟨(T 0 0+T 1 1)/2,(T 0 0-T 1 1)/(2*r),
    (T 1 0-T 0 1/11)/2,-(T 0 1/11+T 1 0)/(2*r)⟩
  left_inv x := by
    have hn : r ≠ 0 := fun h => by simp [h] at hr
    ext <;> simp [coordinates] <;> field_simp [h₂,h₁₁,hn] <;> ring
  right_inv T := by
    have hn : r ≠ 0 := fun h => by simp [h] at hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordinates] <;> field_simp [h₂,h₁₁,hn] <;> ring
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordinates] <;> ring
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordinates,Matrix.mul_apply,Fin.sum_univ_two,
        QuaternionAlgebra.re_mul,QuaternionAlgebra.imI_mul,QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul] <;> ring_nf <;> simp [hr] <;> ring
  commutes' k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordinates,Algebra.algebraMap_eq_smul_one]

end QuaternionReduction

namespace DiscriminantEleven

/-- Integral coordinates relative to 1, t=(1+j)/2, i, and ti. -/
abbrev Q (K : Type*) [Ring K] := QuaternionAlgebra K (-3) 1 (-1)
abbrev A := Q ℚ

def change {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) : Q K →+* Q L where
  toFun x := ⟨f x.re,f x.imI,f x.imJ,f x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    have fthree : f 3 = 3 := map_natCast f 3
    ext <;> simp [fthree]

def embed : Q ℤ →+* A := change (Int.castRingHom ℚ)

def order : Subalgebra ℤ A where
  __ := embed.range
  algebraMap_mem' k := ⟨(k : Q ℤ),map_intCast _ _⟩

theorem order_mem {x : A} : x ∈ order ↔ ∃ y : Q ℤ, embed y = x := Iff.rfl

theorem embed_injective : Function.Injective embed := by
  intro x y h
  ext
  · exact Int.cast_inj.mp (congrArg QuaternionAlgebra.re h)
  · exact Int.cast_inj.mp (congrArg QuaternionAlgebra.imI h)
  · exact Int.cast_inj.mp (congrArg QuaternionAlgebra.imJ h)
  · exact Int.cast_inj.mp (congrArg QuaternionAlgebra.imK h)

noncomputable def integralEquiv : Q ℤ ≃+* order :=
  RingEquiv.ofBijective (embed.codRestrict order.toSubring (fun x => ⟨x,rfl⟩))
    ⟨fun _ _ h => embed_injective (congrArg Subtype.val h),
     fun ⟨_,x,h⟩ => ⟨x,Subtype.ext h⟩⟩

def N {K : Type*} [CommRing K] (x : Q K) : K :=
  x.re^2 + x.re*x.imI + 3*x.imI^2 + x.imJ^2 + x.imJ*x.imK + 3*x.imK^2

def T {K : Type*} [CommRing K] (x : Q K) : K := 2*x.re+x.imI

theorem N_one {K : Type*} [CommRing K] : N (1 : Q K)=1 := by simp [N]

theorem N_mul {K : Type*} [CommRing K] (x y : Q K) : N (x*y)=N x * N y := by
  simp [N]
  ring

theorem N_pow {K : Type*} [CommRing K] (x : Q K) (m : ℕ) : N (x^m)=(N x)^m := by
  induction m with
  | zero => simp [N_one]
  | succ m h => rw [pow_succ,N_mul,h,pow_succ]

theorem T_via_norm {K : Type*} [CommRing K] (x : Q K) : T x = N (x+1)-N x-1 := by
  simp [T,N]
  ring

theorem int_units (u : (Q ℤ)ˣ) :
    (u : Q ℤ).imI=0 ∧ (u : Q ℤ).imK=0 ∧
      (((u : Q ℤ).re=1 ∨ (u : Q ℤ).re= -1) ∧ (u : Q ℤ).imJ=0 ∨
       (u : Q ℤ).re=0 ∧ ((u : Q ℤ).imJ=1 ∨ (u : Q ℤ).imJ= -1)) := by
  have nonneg (v : Q ℤ) : 0 ≤ N v := by
    dsimp [N]
    nlinarith [sq_nonneg (2*v.re+v.imI),sq_nonneg (2*v.imJ+v.imK),
      sq_nonneg v.imI,sq_nonneg v.imK]
  have unit := calc
    N (u : Q ℤ) * N (↑u⁻¹ : Q ℤ) = N ((u : Q ℤ) * (↑u⁻¹ : Q ℤ)) := (N_mul _ _).symm
    _ = 1 := by simp [N_one]
  have hv : N (u : Q ℤ) = 1 := by
    have := Int.eq_one_or_neg_one_of_mul_eq_one unit
    exact this.resolve_right (by have := nonneg (u:Q ℤ); omega)
  let a := (u : Q ℤ).re
  let b := (u : Q ℤ).imI
  let c := (u : Q ℤ).imJ
  let d := (u : Q ℤ).imK
  change a^2+a*b+3*b^2+c^2+c*d+3*d^2=1 at hv
  change b=0 ∧ d=0 ∧ _
  have small : 11*(b^2+d^2)≤4 := by nlinarith [sq_nonneg (2*a+b),sq_nonneg (2*c+d)]
  have bz : b=0 := by by_contra h; nlinarith [sq_nonneg d,sq_pos_of_ne_zero h]
  have dz : d=0 := by by_contra h; nlinarith [sq_nonneg b,sq_pos_of_ne_zero h]
  refine ⟨bz,dz,?_⟩
  change ((a=1 ∨ a= -1) ∧ c=0 ∨ a=0 ∧ (c=1 ∨ c= -1))
  rw [bz,dz] at hv
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg c,sq_nonneg (a+1),sq_nonneg (a-1)]
  have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg a,sq_nonneg (c+1),sq_nonneg (c-1)]
  obtain ⟨hal,hah⟩ := ha
  obtain ⟨hcl,hch⟩ := hc
  interval_cases a <;> interval_cases c <;> norm_num at *

end DiscriminantEleven

namespace DiscriminantEleven

private theorem squares_eleven (a c : ZMod 11) (h : a^2+c^2=0) : a=0 ∧ c=0 := by
  revert a c
  decide

/-- The order is saturated for the reduced norm together with its trace
pairing against the four displayed integral basis vectors. -/
theorem integral_coordinates (a b c d : ℚ) (s t u v n : ℤ)
    (hs : (s:ℚ)=2*a+b) (ht : (t:ℚ)=a-5*b) (hu : (u:ℚ)=2*c+d)
    (hv : (v:ℚ)=c+6*d) (hn : (n:ℚ)=a^2+a*b+3*b^2+c^2+c*d+3*d^2) :
    ∃ A B C D : ℤ, a=A ∧ b=B ∧ c=C ∧ d=D := by
  let X := 5*s+t
  let Y := 6*u-v
  have hx : (X:ℚ)=11*a := by simp [X]; linarith
  have hy : (Y:ℚ)=11*c := by simp [Y]; linarith
  have ha : a=(X:ℚ)/11 := by linarith
  have hc : c=(Y:ℚ)/11 := by linarith
  have hb : b=(s:ℚ)-2*(X:ℚ)/11 := by linarith
  have hd : d=(u:ℚ)-2*(Y:ℚ)/11 := by linarith
  rw [ha,hb,hc,hd] at hn
  have identity : X^2+Y^2=11*(n+s*X+u*Y-3*s^2-3*u^2) := by
    exact_mod_cast (show (X:ℚ)^2+(Y:ℚ)^2 =
      11*((n:ℚ)+(s:ℚ)*X+(u:ℚ)*Y-3*(s:ℚ)^2-3*(u:ℚ)^2) by linear_combination -11*hn)
  have hmod := congrArg (fun m : ℤ => (m : ZMod 11)) identity
  push_cast at hmod
  rw [show (11 : ZMod 11)=0 by decide,zero_mul] at hmod
  obtain ⟨hx₀,hy₀⟩ := squares_eleven _ _ hmod
  obtain ⟨A,hA⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd X 11).mp hx₀
  obtain ⟨C,hC⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 11).mp hy₀
  have hA' : (X:ℚ)=11*(A:ℚ) := by exact_mod_cast hA
  have hC' : (Y:ℚ)=11*(C:ℚ) := by exact_mod_cast hC
  use A,s-2*A,C,u-2*C
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end DiscriminantEleven

namespace DiscriminantEleven

private theorem clear_finite {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M]
    (f : M →ₗ[ℤ] (Fin 4 → ℚ)) :
    ∃ D : ℕ, 0<D ∧ ∀ x j, ∃ z : ℤ, (D:ℚ)*f x j=z := by
  classical
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R:=ℤ) (M:=M)
  let fac (i : Fin n) (j : Fin 4) := (f (g i) j).den
  let D := ∏ i, ∏ j, fac i j
  have hpos : 0<D := by
    dsimp [D,fac]
    exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => Rat.den_pos _))
  refine ⟨D,hpos,?_⟩
  intro x
  have hx : x ∈ Submodule.span ℤ (Set.range g) := by rw [hg]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro j
    have h₁ := Finset.dvd_prod_of_mem (fac i) (Finset.mem_univ j)
    have h₂ := Finset.dvd_prod_of_mem (fun i => ∏ j,fac i j) (Finset.mem_univ i)
    obtain ⟨k,hk⟩ := h₁.trans h₂
    use (k:ℤ)*(f (g i) j).num
    have heq : D = (f (g i) j).den * k := hk
    rw [heq]
    push_cast
    rw [mul_right_comm,Rat.den_mul_eq_num,mul_comm]
  | zero => intro j; exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    intro j
    obtain ⟨a,ha⟩ := hx j
    obtain ⟨b,hb⟩ := hy j
    exact ⟨a+b,by simp [mul_add,ha,hb]⟩
  | smul a x _ hx =>
    intro j
    obtain ⟨b,hb⟩ := hx j
    refine ⟨a*b,?_⟩
    simp [mul_left_comm,hb]

private theorem all_powers_integer {x : ℚ} {D : ℕ} (hD : 0<D)
    (h : ∀ m : ℕ, ∃ z : ℤ, (D:ℚ)*x^m=z) : ∃ z : ℤ, x=z := by
  by_cases hd : x.den=1
  · exact ⟨x.num,((Rat.den_eq_one_iff x).mp hd).symm⟩
  have pos : 1 < x.den := by have := x.den_pos; omega
  obtain ⟨z,hz⟩ := h D
  have hn : (D:ℚ)≠0 := by positivity
  have he : x^D = Rat.divInt z (D:ℤ) := by
    rw [Rat.divInt_eq_div]
    apply (eq_div_iff (by exact_mod_cast hn : (((D:ℕ):ℤ):ℚ)≠0)).mpr
    simpa only [Int.cast_natCast,mul_comm] using hz
  have hb : (x^D).den ∣ D := by
    apply Int.natCast_dvd_natCast.mp
    rw [he]
    exact Rat.den_dvd _ _
  exact False.elim ((Nat.not_dvd_of_pos_of_lt hD (by rw [Rat.den_pow]; exact Nat.lt_pow_self pos)) hb)

theorem integral_norm (O : Subalgebra ℤ A) [Module.Finite ℤ O] {x : A} (hx : x∈O) :
    ∃ n : ℤ, (n:ℚ)=N x := by
  let f : O →ₗ[ℤ] (Fin 4 → ℚ) :=
    ((QuaternionAlgebra.linearEquivTuple (-3:ℚ) 1 (-1)).toLinearMap.restrictScalars ℤ).comp O.val.toLinearMap
  obtain ⟨D,hD,bound⟩ := clear_finite f
  obtain ⟨v,hv⟩ := all_powers_integer (x:=N x) (D:=D^2) (by positivity) (by
    intro m
    let y : O := ⟨x^m,O.pow_mem hx m⟩
    obtain ⟨a,ha⟩ := bound y 0
    obtain ⟨b,hb⟩ := bound y 1
    obtain ⟨c,hc⟩ := bound y 2
    obtain ⟨d,hd⟩ := bound y 3
    change (D:ℚ)*(x^m).re = a at ha
    change (D:ℚ)*(x^m).imI = b at hb
    change (D:ℚ)*(x^m).imJ = c at hc
    change (D:ℚ)*(x^m).imK = d at hd
    use a^2+a*b+3*b^2+c^2+c*d+3*d^2
    rw [← N_pow]
    simp only [Nat.cast_pow,N,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      ←ha,←hb,←hc,←hd]
    ring)
  exact ⟨v,hv.symm⟩

theorem integral_trace (O : Subalgebra ℤ A) [Module.Finite ℤ O] {x : A} (hx : x∈O) :
    ∃ n : ℤ, (n:ℚ)=T x := by
  obtain ⟨a,ha⟩ := integral_norm O (O.add_mem hx O.one_mem)
  obtain ⟨b,hb⟩ := integral_norm O hx
  exact ⟨a-b-1,by rw [T_via_norm,←ha,←hb]; push_cast; rfl⟩

end DiscriminantEleven

namespace DiscriminantEleven

def t : A := ⟨0,1,0,0⟩
def j : A := ⟨0,0,1,0⟩
def k : A := ⟨0,0,0,1⟩

theorem t_mem : t ∈ order := ⟨⟨0,1,0,0⟩,by ext <;> norm_num [t,embed,change]⟩
theorem j_mem : j ∈ order := ⟨⟨0,0,1,0⟩,by ext <;> norm_num [j,embed,change]⟩
theorem k_mem : k ∈ order := ⟨⟨0,0,0,1⟩,by ext <;> norm_num [k,embed,change]⟩

theorem order_finite : Module.Finite ℤ order :=
  Module.Finite.equiv integralEquiv.toIntAlgEquiv.toLinearEquiv

theorem order_span : Submodule.span ℚ (order : Set A) = ⊤ := by
  let L := Submodule.span ℚ (order : Set A)
  have inL {x : A} (h : x∈order) : x∈L := Submodule.subset_span h
  apply top_unique
  intro x _
  have dec : x=x.re • (1:A)+x.imI • t+x.imJ • j+x.imK • k := by ext <;> simp [t,j,k]
  rw [dec]
  exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem _ (inL order.one_mem))
    (L.smul_mem _ (inL t_mem))) (L.smul_mem _ (inL j_mem))) (L.smul_mem _ (inL k_mem))

/-- The integral lattice is a maximal order in its rational quaternion algebra. -/
theorem maximal (O : Subalgebra ℤ A) [Module.Finite ℤ O] (ho : order ≤ O) : O=order := by
  apply le_antisymm _ ho
  intro x hx
  obtain ⟨s,hs⟩ := integral_trace O hx
  obtain ⟨v₁,hv₁⟩ := integral_trace O (O.mul_mem (ho t_mem) hx)
  obtain ⟨v₂,hv₂⟩ := integral_trace O (O.mul_mem (ho j_mem) hx)
  obtain ⟨v₃,hv₃⟩ := integral_trace O (O.mul_mem (ho k_mem) hx)
  obtain ⟨n,hn⟩ := integral_norm O hx
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := integral_coordinates x.re x.imI x.imJ x.imK
    s v₁ (-v₂) (-v₃) n hs (by simp [T,t] at hv₁; linarith)
    (by simp [T,j] at hv₂; push_cast; linarith)
    (by simp [T,k] at hv₃; push_cast; linarith) hn
  exact ⟨⟨a,b,c,d⟩,by ext <;> first | exact ha.symm | exact hb.symm | exact hc.symm | exact hd.symm⟩

theorem center (x : A) (h : ∀ y : A, Commute x y) : ∃ r : ℚ, x=algebraMap ℚ A r := by
  have h₁ := (h t).eq
  have h₂ := (h j).eq
  have e₁ := congrArg QuaternionAlgebra.imJ h₁
  have e₂ := congrArg QuaternionAlgebra.imK h₁
  have e₃ := congrArg QuaternionAlgebra.imK h₂
  simp [t,j] at e₁ e₂ e₃
  use x.re
  ext <;> simp [Algebra.algebraMap_eq_smul_one] <;> linarith

theorem adjoint (x : A) : star x*x = algebraMap ℚ A (N x) := by
  ext <;> simp [N,Algebra.algebraMap_eq_smul_one] <;> ring

theorem norm_ne_zero (x : A) (hx : x≠0) : N x≠0 := by
  contrapose! hx
  dsimp [N] at hx
  have h : (2*x.re+x.imI)^2+11*x.imI^2+(2*x.imJ+x.imK)^2+11*x.imK^2 = 0 := by
    linear_combination 4*hx
  have hb : x.imI=0 := by
    nlinarith [sq_nonneg (2*x.re+x.imI),sq_nonneg (2*x.imJ+x.imK),sq_nonneg x.imK,sq_nonneg x.imI]
  have hd : x.imK=0 := by
    nlinarith [sq_nonneg (2*x.re+x.imI),sq_nonneg (2*x.imJ+x.imK),sq_nonneg x.imK,sq_nonneg x.imI]
  rw [hb,hd] at hx
  ext <;> simp_all <;> nlinarith [sq_nonneg x.re,sq_nonneg x.imJ]

theorem simple : IsSimpleRing A := by
  constructor
  apply IsSimpleOrder.of_forall_eq_top
  intro I hI
  have hex : ∃ x∈I, x≠(0:A) := by
    by_contra! h
    apply hI
    exact eq_bot_iff.mpr (fun x hx => (TwoSidedIdeal.mem_bot A).mpr (h x hx))
  obtain ⟨x,hx,hn⟩ := hex
  apply I.one_mem_iff.mp
  have hleft : ((N x)⁻¹ • star x)*x=1 := by
    rw [smul_mul_assoc,adjoint,Algebra.algebraMap_eq_smul_one,smul_smul,
      inv_mul_cancel₀ (norm_ne_zero _ hn),one_smul]
  exact hleft ▸ I.mul_mem_left _ x hx

end DiscriminantEleven

namespace DiscriminantEleven

/-- Write t=(1+j_old)/2 and the fourth basis vector t*i_old in the
presentation i_old²=-1, j_old²=-11. -/
def rebase {K : Type*} [Field K] (h₂ : (2:K)≠0) :
    Q K ≃ₐ[K] QuaternionReduction.B K where
  toFun x := ⟨x.re+x.imI/2,x.imJ+x.imK/2,x.imI/2,-x.imK/2⟩
  invFun x := ⟨x.re-x.imJ,2*x.imJ,x.imI+x.imK,-2*x.imK⟩
  left_inv x := by ext <;> simp <;> field_simp [h₂] <;> ring
  right_inv x := by ext <;> simp <;> field_simp [h₂] <;> ring
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp <;> field_simp [h₂] <;> ring
  commutes' q := by ext <;> simp [Algebra.algebraMap_eq_smul_one]

def residue (p : ℕ) : Q ℤ →+* Q (ZMod p) := change (Int.castRingHom _)

theorem residue_surjective (p : ℕ) : Function.Surjective (residue p) := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective d
  exact ⟨⟨a,b,c,d⟩,rfl⟩

theorem residue_zero (p : ℕ) (x : Q ℤ) :
    residue p x = 0 ↔ ∃ y : Q ℤ, x=(p:Q ℤ)*y := by
  constructor
  · intro h
    have coord {n : ℤ} (hh : (n:ZMod p) = 0) : (p:ℤ) ∣ n :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    obtain ⟨a,ha⟩ := coord (n:=x.re) (congrArg QuaternionAlgebra.re h)
    obtain ⟨b,hb⟩ := coord (n:=x.imI) (congrArg QuaternionAlgebra.imI h)
    obtain ⟨c,hc⟩ := coord (n:=x.imJ) (congrArg QuaternionAlgebra.imJ h)
    obtain ⟨d,hd⟩ := coord (n:=x.imK) (congrArg QuaternionAlgebra.imK h)
    exact ⟨⟨a,b,c,d⟩,by ext <;> simp [ha,hb,hc,hd]⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_natCast]
    have hz : (p:Q (ZMod p))=0 := by ext <;> simp
    rw [hz,zero_mul]

variable {p : ℕ} [Fact p.Prime] (hp : 11 < p) {r : ZMod p} (hr : r^2=-1)

private theorem char_ne (m : ℕ) (hm : 0 < m) (h : m < p) : (m : ZMod p)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hm h

noncomputable def matrixIso : Q (ZMod p) ≃+* QuaternionReduction.M (ZMod p) :=
  (rebase (char_ne (p:=p) 2 (by decide) (by omega))).toRingEquiv.trans
    (QuaternionReduction.splitEquiv r hr (char_ne (p:=p) 2 (by decide) (by omega))
      (char_ne (p:=p) 11 (by decide) hp)).toRingEquiv

noncomputable def reduce : order →+* QuaternionReduction.M (ZMod p) :=
  (matrixIso hp hr).toRingHom.comp ((residue p).comp integralEquiv.symm.toRingHom)

theorem reduction_surjective : Function.Surjective (reduce hp hr) :=
  (matrixIso hp hr).surjective.comp ((residue_surjective p).comp integralEquiv.symm.surjective)

theorem reduction_zero (x : order) : reduce hp hr x=0 ↔ ∃ y : order, x=(p:order)*y := by
  have h : reduce hp hr x=0 ↔ residue p (integralEquiv.symm x)=0 :=
    (map_eq_zero_iff (matrixIso hp hr) (matrixIso hp hr).injective)
  rw [h,residue_zero]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨integralEquiv y,by simpa using congrArg integralEquiv hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨integralEquiv.symm y,by simp⟩

theorem reduction_diagonal (u : orderˣ) (i j : Fin 2) (h : i≠j) :
    reduce hp hr (u:order) i j=0 := by
  let v : (Q ℤ)ˣ := Units.map integralEquiv.symm.toMonoidHom u
  obtain ⟨b,d,_⟩ := int_units v
  change QuaternionReduction.coordinates r
    (rebase (char_ne (p:=p) 2 (by decide) (by omega)) (residue p (v:Q ℤ))) i j=0
  fin_cases i <;> fin_cases j <;> simp_all [QuaternionReduction.coordinates,rebase,residue,change]

end DiscriminantEleven

open DiscriminantEleven in
theorem QuaternionReduction.not_eventualNonBorel : ¬ OMA.S_mo_398284.eventualNonBorel := by
  intro claim
  letI : IsSimpleRing A := simple
  have hm : OMA.S_mo_398284.IsMaxOrder order := by
    refine ⟨⟨order_finite,order_span⟩,?_⟩
    intro O hO hle
    letI := hO.1
    exact maximal O hle
  obtain ⟨N,hN⟩ := claim 2 (by decide) A center
    (QuaternionAlgebra.finrank_eq_four _ _ _) order hm
  obtain ⟨p,hp,hl,hmod⟩ := Nat.exists_prime_gt_modEq_one (k:=4) (max N 11) (by decide)
  have : Fact p.Prime := ⟨hp⟩
  have hrem : p%4=1 := hmod
  have high : 11 < p := by omega
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have hs : r^2= -1 := (pow_two r).trans hr.symm
  obtain ⟨u,i,j,hji,hij⟩ := hN p hp (by omega) (reduce high hs)
    ⟨reduction_surjective high hs,reduction_zero high hs⟩
  exact hij (reduction_diagonal high hs u i j hji.ne')

#print axioms QuaternionReduction.not_eventualNonBorel
