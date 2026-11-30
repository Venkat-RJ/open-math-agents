# Recovering rational points from Ramsden's conic pencil

John Ramsden asks for a procedure to recover the rational points of
(x²y²+1=(x²+y²)z²) from the pencil (D²-b⁴C²=1-b⁴). Set (b=z).
The conic, its parameterization by lines, and the motivation from the Euler brick appear in his question. The explicit lift below uses rational arithmetic. [Original question](https://mathoverflow.net/questions/50922/the-surface-x2-y2-1-x2-y2-z2) · [Top and Yui's related survey, cited in the source discussion](https://library2.msri.org/books/Book44/files/19yui.pdf)

## Which conic points lift?

For (b≠0), the map from the surface to the conic is

[
 C=(2b²-x²-y²)/(2b²),qquad D=(x²-y²)/2.
]

For a rational point ((C,D)) on the conic, compute

[
 U=b²+D-b²C,qquad V=b²-D-b²C.
]

Take all rational square roots of (U) and (V) independently. The resulting pairs are precisely the surface points above ((C,D)). A nonsquare gives no lifts. A zero has one root. A nonzero square has two. For rational input, integer square roots of the reduced numerator and denominator decide these tests. [Executable Lean definitions](Surface.lean) · [Soundness and completeness](Lift.lean)

The identity behind the inverse is ((x²-b²)(y²-b²)=b⁴-1). For (b⁴≠1), set (t=D-b²C). Then (t≠0), and (D+b²C=(1-b⁴)/t). Equivalently, the square tests are (b²+t) and (b²+(b⁴-1)/t). Enumerating nonzero rationals (t) in order of height exhausts the fibre. A finite height cutoff gives a partial enumeration.

At (b=0) the surface has no rational points. For (b=1) or (b=-1) the fibre consists of the four lines (x=1, x=-1, y=1, y=-1).

## A finite set of square classes for each regular fibre

Write (b=m/n) in lowest terms and (N=m⁴-n⁴≠0). Use the rescaled parameter (T=n²t=(nx)²-m²). Then

[
 (nx)²=m²+T,qquad (ny)²=m²+N/T.
]

Every solution has (T=±d u²), where (d) is a positive squarefree divisor of (|N|) and (u) is a nonzero rational. Indeed, for a prime (p) outside (N), negative valuation of (T) must be even by the first square. Positive valuation of (T) must be even by the second. This gives a search over finitely many square classes even though each class still contains infinitely many parameters. Among the positive integer parameters (T≤H), at most (sum_dlfloorsqrt{H/d}
floor) can lift. Here the sum runs over the stated divisors. [Valuation proof](Valuations.lean) · [Finite square classes](Classes.lean)

## Infinitely many points of a prescribed slope

There is also a way to generate nondegenerate points without guessing conic parameters. Fix the ratio (k=y/x). With (w=xz), the surface equation becomes

[
 (1+k²)w²=1+k²x⁴.
]

Start at ((x,w)=(1,1)). For the current value (u=kx²), put

[
 P=3+6u²-u⁴,quad Q=3u⁴+6u²-1,quad W=u⁸+28u⁶+6u⁴+28u²+1.
]

Advance to ((xP/Q, wW/Q²)). This formula comes from matching the quartic to second order at a known point using a quadratic polynomial in its horizontal coordinate. A polynomial identity verifies the next point. For (k=2), the first step gives the surface point ((11/71, 22/71, 2257/781)). [Formula and worked example](Section.lean)

Whenever the reduced denominator of (k) is divisible by three, the recursion is defined forever and its points are distinct. At step (j) the 3-adic valuation of (x) is exactly (-j). In fact when (v₃(u)<0) the lowest-valuation terms in (P,Q) give (v₃(P/Q)=-1). This proves infinitude on each such fixed slope (y=kx). The coordinate (z) is allowed to vary here. [Lean proof of infinite orbits](FixedSlope.lean)

## Polynomial consequences

A rational polynomial in (x,y) that vanishes on the projections of all rational surface points must be zero. On each slope (k=3^{-j}), with (j≥1), it has infinitely many roots in (x). Restricting to the infinitely many slopes forces the bivariate polynomial to vanish identically. [Projection theorem](Density.lean)

More precisely, for any rational polynomial (H(x,y,z)) vanishing on all the rational points, there exist a nonnegative integer (e) and a rational polynomial (K) such that

[
 (x²+y²)^e H = ((x²+y²)z²-x²y²-1)K.
]

This expresses Zariski density on the open chart (x²+y²≠0). Reduce the degree in (z) to one after clearing powers of (x²+y²). Evaluating at both signs of (z) forces the two remaining bivariate coefficients to vanish. [Polynomial certificate](Closure.lean)

## Reproduction

Run `python3 search.py 2/3 --height 20` to search the positive rational square factor (u) with numerator and denominator at most 20. The output includes all sign choices. Run `python3 search.py --check` to round-trip 80 rational surface points, check 1,400 conic parameters, and verify four successive exact iterates at slope (1/3).

With the project's pinned Lean and Mathlib, add this directory to LEAN_PATH. Compile Surface, Lift, Valuations, Classes, Section, FixedSlope, Density, then Closure using `lean -o Name.olean Name.lean`. The native statement and solution are `statements/mo-50922.lean` and `proofs/mo-50922.lean`.
