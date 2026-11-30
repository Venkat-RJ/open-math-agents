# A generating Bruhat path with a nonsimple label

Christoph Mark asks whether every Ψ-generating path from the identity comes from a reduced expression in the simple generators. Take the longest element of the type A₂ Weyl group S₃. Write a=e₁−e₂, b=e₂−e₃ and t=a+b=e₁−e₃. The answer is negative. [Original question](https://mathoverflow.net/questions/370588)

The four saturated chains to the longest permutation have label tensors atb, bab, bta and aba. Labels are read from left to right in a tensor; to check each Bruhat path multiply its reflections from right to left, increasing the permutation inversion number by one at every step.

In the signed root basis the braiding sends a pair xy to sₓ(y)x, with a negative root contributing a minus sign. Acting on atb, the six positive braid lifts for S₃ give the following expansion.

| Braid lift | Image of atb |
|---|---|
| Identity | atb |
| Ψ₁ | bab |
| Ψ₂ | −aat |
| Ψ₁Ψ₂ | +aat |
| Ψ₂Ψ₁ | bta |
| Ψ₁Ψ₂Ψ₁ | aba |

The two copies of aat cancel. Exactly the four Bruhat paths remain, each with coefficient one. Thus atb is Ψ-generating and its middle reflection (13) is not a simple generator. In fact all four saturated paths to this element are Ψ-generating.

Bazlov’s published version defines Ψ-generating paths in §6.9. Lemma 6.10 supplies two alternating simple-label generating paths in the dihedral case. The example above shows that a different type A₂ generating path can use a nonsimple label. The general existence conjecture in §6.9 remains a separate question. For the literature request, Bärligea studies saturated Bruhat chains and skew divided differences in the same Nichols algebra. [Bazlov](https://arxiv.org/abs/math/0409206) · [Bärligea](https://arxiv.org/abs/1804.06156)

Lean 4.33.1 checked each of twelve audited theorems with only standard axioms. [Lean proof](Braid.lean#L141)
