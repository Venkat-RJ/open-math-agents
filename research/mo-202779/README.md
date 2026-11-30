# Comparing two equal-area transport partitions

Let L(P) be the mean distance from points to their assigned sites for a partition P, and Q(P) its mean squared distance. Let P₁ and P₂ minimize L and Q, respectively. For every planar convex region of unit area and any finite number of equally weighted sites inside it,

- L(P₂) − L(P₁) ≤ √6.
- Q(P₁) − Q(P₂) can be arbitrarily large with just two sites.

These are absolute, additive comparisons in the units of the question. Diameters or measured costs also give instance-dependent estimates. [Original question](https://mathoverflow.net/questions/202779)

## A two-site family with unbounded squared excess

For t≥1, use the rectangle [0,t] × [0,1/t] and sites (0,0) and (s,0), with s=t/4. Write r₁ and r₂ for the two distances. Giving a half-area set B to the second site minimizes the linear cost when it maximizes ∫_B(r₁−r₂). Hence B may be taken to be an upper level set of this continuous preference, including a suitable measurable part of the threshold level if needed. This construction gives a minimizing equal-area partition. For squared cost the preference r₁²−r₂²=2sx−s² is strictly increasing in x, so the right half B₀={x≥t/2} is optimal.

Consider two boxes of area 1/256 each:

U = [3t/8,7t/16] × [0,1/(16t)],    
V = [9t/16,5t/8] × [15/(16t),1/t].

Every point of U has higher linear preference than every point of V. To see this, put δ=s−(r₁−r₂). For x>s,

δ/s = y² (1/(r₁+x) + 1/(r₂+x−s))/(r₁+r₂).

The expression lies between y²/[2(x²+y²)] and y²/[2(x−s)²]. On U its upper bound is 1/(8t⁴). On V its lower bound is at least 225/(712t⁴), since x²+y²≤89t²/64 for t≥1. Thus B contains all U or excludes all V, up to null sets.

Subtract the squared costs, using that B and B₀ have the same area. The excess equals

2s [∫_(B₀∖B)(x−t/2) + ∫_(B∖B₀)(t/2−x)].

On the misassigned box the integrand in brackets is at least t/16. Therefore Q(P₁)−Q(P₂) ≥ t²/8192, which grows without bound.

## A uniform bound in the opposite direction

Use a diameter segment of length D of the closure of the region as the horizontal axis. The region is contained in a horizontal strip of width W≤2/D: the triangles with that diameter as base and one highest and one lowest point have disjoint interiors and combined area DW/2. A convex planar set of finite positive area is bounded; its boundary has area zero. Diameter endpoints and extreme projections can thus be taken in its closure. Likewise every vertical section has length at most 2/D, using its two endpoints and the two diameter endpoints to enclose two triangles of combined area D times the section length divided by 2. The horizontal projection of normalized area consequently has density bounded by M=2/D.

Project a planar assignment onto the horizontal line and denote the coupled coordinates by X,Y, where Y is the horizontal coordinate of the assigned site. Let X and Y with the same marginals be coupled in increasing order as a comparison, and write E₀ for this monotone coupling. It can be lifted to an admissible planar partition by vertical cuts at horizontal quantiles, breaking equal site-coordinate ties by any fixed site order. The continuous projected source ensures the assigned pieces have the required areas.

For the projection of P₂ set H(u,v)=min(F_X(u),F_Y(v))−P(X≤u,Y≤v). This is nonnegative. It vanishes outside the projection square up to irrelevant boundary lines and equals the difference of the monotone and actual joint distribution functions. For fixed v it is M-Lipschitz in u: both joint distribution increments and increments of min(F_X,F_Y(v)) lie in [0,MΔu]. Write h(v)=H(v,v). The triangle of height h(v) and slopes ±M centered at v lies below H(·,v), so ∫ H(u,v) du ≥ h(v)²/M. Integrate over the whole real line to include both sides; H vanishes outside the projection interval.

The elementary tail identities for bounded variables give

E|X−Y|−E₀|X−Y| = 2∫ h(v) dv,    
E(X−Y)²−E₀(X−Y)² = 2∫∫ H(u,v) du dv.

Indeed, absolute distance counts the thresholds separating the two coordinates. For squared cost, expand the square and write E(XY) as a double integral of joint upper-tail probabilities after translating the projection into [0,D]. These identities also show that the monotone projection minimizes both horizontal costs. Cauchy–Schwarz on [0,D] now gives

E|X−Y|−E₀|X−Y| ≤ √(2DM [E(X−Y)²−E₀(X−Y)²]).

By optimality of P₂ in the plane, its squared horizontal excess is at most W²: compare with the vertical-cut lift of the monotone coupling and use that every vertical displacement is bounded by W. Thus its horizontal linear excess is at most 2W. Its planar linear cost exceeds its horizontal cost by at most W, and L(P₁) is at least the monotone horizontal cost. The desired crossed linear excess is at most 3W≤6/D. It is also at most D since every distance is at most D. Taking min(D,6/D) gives √6.

## Additional estimate from a known diameter

For any real r between 0 and D, r²−Dr ranges from −D²/4 to 0. Integrating this observation first on P₁ and then on P₂ gives the joint estimate

[Q(P₁)−Q(P₂)] + D [L(P₂)−L(P₁)] ≤ D²/4.

The other estimates above distinguish which excess can have a diameter-independent bound. No sharpness is claimed for the constants.

## Formal verification and credit

Lean 4.33.1 checked the unbounded squared-cost family, actual half-area minimizers, and the exact two-objective registration with 49 audited theorems. The independent universal √6 bound for the linear loss is a written proof. [Self-contained Lean disproof](TransportCounterexample.lean#L798) · [Quantitative lower bound](TransportCounterexample.lean#L549) · [Exact staged Left to Solve submission](PendingProof.lean)

Tom Solberg asked the question in 2015. Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance, developed the counterexample and comparisons here. The partition definitions and the native statement were contributed by zhoubobby in [Left to Solve statement PR 153124](https://github.com/lefttosolve2/open-math-agents/pull/153124). The official pinned checker accepted our disproof against that exact statement.
