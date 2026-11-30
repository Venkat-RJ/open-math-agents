# What a convergent local Puiseux expansion forces on positive coefficients

Assume the displayed expansion in the question is a convergent complex Puiseux expansion near zero, taken on the branch obtained from the left half-plane. With this hypothesis, the coefficient limsup is positive and finite. The proof uses only the coefficient positivity and this expansion. The question’s later comment proposed placing exceptionally large coefficients sparsely. Positivity and the complex local expansion together exclude such spikes. [Original question](https://mathoverflow.net/questions/234526)

Write G(w)=∑ₙ₌₁∞ aₙwⁿ, so the given function is G(exp z). Because aₙ≥0 and G(r) has a finite limit as r increases to 1, ∑aₙ is finite. The continuous boundary function G(exp(iθ)) therefore has absolutely convergent Fourier series. Locally near w=1, the convergent expansion, after using z=log w, can be written

G(w) = A(w) + (1−w)^(5/2) B(w),

where A and B are holomorphic near 1 and B(1)≠0. Indeed the integer powers form A, while all odd powers of the square root begin at exponent 5/2. The quotient −log(w)/(1−w) is holomorphic and nonzero near 1, with value 1 there.

Choose a nonnegative, nonzero smooth real bump ψ whose support is sufficiently close to θ=0. On the circle let φ=ψ∗ψ̃ with ψ̃(θ)=ψ(−θ) and normalized circle measure. Then φ is smooth, is supported inside the arc of the expansion, has φ(0)>0, and its Fourier coefficients Kⱼ=|ψ̂(j)|² are nonnegative. K₀>0 because ψ has positive integral, and K decays faster than every inverse power.

Put M(w)=(1−w)^(5/2), using the analytic branch in the unit disk, and bₙ=[wⁿ]M(w). The binomial formula gives, for n≥3,

bₙ = Γ(n−5/2)/(Γ(−5/2)Γ(n+1)) ∼ n^(−7/2)/Γ(−5/2).

The periodic difference H(θ)=φ(θ)G(exp(iθ))−φ(0) B(1) M(exp(iθ)) is smooth away from θ=0. Near zero it is the sum of a smooth term and M(exp(iθ)) times a smooth factor vanishing at zero. The singular remainder and its first three derivatives extend continuously across zero, and its fourth derivative is O(|θ|^(−1/2)), hence integrable. Integrating by parts four times on the two sides of zero gives Ĥ(n)=O(n⁻⁴). The intermediate boundary terms at zero cancel by continuity through order three.

Extending aₙ by zero for n≤0, absolute convergence yields

∑ⱼ Kⱼ aₙ₋ⱼ = φ(0) B(1) bₙ + O(n⁻⁴) ∼ L n^(−7/2).

The constant L=φ(0)B(1)/Γ(−5/2) is nonzero. Since every term of the convolution is nonnegative, L is positive and real. Its j=0 term gives K₀aₙ≤∑ⱼKⱼaₙ₋ⱼ. Thus n^(7/2)aₙ is bounded above.

If the normalized coefficients tended to zero, each fixed summand n^(7/2)Kⱼ aₙ₋ⱼ would also tend to zero. For n−j≥1 the inequality n≤(n−j)(1+|j|) bounds these summands by C Kⱼ(1+|j|)^(7/2). Terms with n−j≤0 vanish. Rapid decay makes the bound summable, so dominated convergence would give L=0. This contradiction proves 0<limsup n^(7/2)aₙ<∞.

Zinger’s later paper distinguishes this local information from an ordinary coefficient limit in §3.2. Its periodic example alters the full limit; in the special Gromov–Witten sequence he proves stronger asymptotics using the recurrence and analytic continuation. [Zinger, Some conjectures on the asymptotic behavior of Gromov–Witten invariants](https://arxiv.org/abs/1610.02971)

The linked Lean file checks the discrete convolution argument, including the transfer to the natural-number coefficient normalization. The construction of the local Fourier kernel, the four integrations by parts and the binomial asymptotic appear in the written proof above.

Lean 4.33.1 checked each of six Tauberian lemmas with only standard axioms. [Lean proof of the discrete conclusion](Tauberian.lean#L144)
