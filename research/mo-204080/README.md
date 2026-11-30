# A reflection obstructs the tensor equation

Ehm Wronski asks whether a nonzero contraction of an invariant tensor forces its underlying tensor to be a pullback difference. A counterexample already exists for p=1, q=0 with symmetric T, globally constant tensors and a linear diffeomorphism of the real plane. [Original question](https://mathoverflow.net/questions/204080)

Let f(x,y)=(x,−y), let e₁ and e₂ be the coordinate vectors, and write dx and dy for their dual coordinates. Take S=e₁, R=−e₁⊗dy/2 and T=e₁⊗(dx⊗dy+dy⊗dx+dy⊗dy). These are smooth constant tensor fields. The reflection fixes S and has itself as derivative and inverse derivative. Pulling R back negates R, so f*R−R=e₁⊗dy. The sole contraction in bidegree (1,0) is T(S,·)=e₁⊗dy. In particular it is nonzero at every point.

At the fixed origin, evaluate f*Q−Q on (e₂,e₂). The two sign changes in the two arguments cancel, because Q is bilinear. Reflection preserves the first output coordinate, so the first coordinate of the difference must be zero. The first coordinate of T(e₂,e₂) is one. Thus no Q exists, even without a regularity assumption on its coefficients.

For an involution with pullback P over the reals, the exact test for a pullback difference is P(T)=−T. Necessity follows by applying P to P(Q)−Q. Sufficiency follows from Q=−T/2. In the question, invariance of S makes its contraction C_S commute with pullback. In the involutive case the stated equation therefore forces C_S(P(T)+T)=0. Injectivity of C_S is a sufficient condition on the contraction in that case. For an arbitrary diffeomorphism a sufficient condition is an equivariant left inverse L of the contraction on tensor fields. Applying L to the stated equation supplies Q=L(R).

Lean 4.33.1 checked each of seven audited theorems with only standard axioms. [Lean proof](Reflection.lean#L54)
