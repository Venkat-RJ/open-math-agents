# Why the Coxeter interval cannot select the positive-root order

Jeanne Scott, signing the original comments A. Leverkühn, asks for an order on the reflections depending only on the Coxeter element, and clarifies that the underlying data should come exclusively from the Coxeter interval. An intrinsic construction on these data must respect automorphisms preserving the input. The obstruction already occurs in the crystallographic group of type A₂. [Question and clarification](https://mathoverflow.net/questions/236501)

Take the Weyl group S₃, its three transpositions and c=(123). The interval from the identity to c in absolute order consists of the identity, all three transpositions and c. Conjugation by c fixes the two endpoints and cycles the three transpositions. Therefore any partial order intrinsically attached to these data must be invariant under this three-cycle. If two distinct transpositions were comparable, rotating that comparison twice would give a strict cycle. The only invariant partial order is the antichain, whose lattice of order ideals has eight elements.

The three positive roots, expressed in the basis of simple roots, are (1,0), (0,1) and (1,1). The order from the question is coordinatewise. There are two distinct minimal roots and a unique greatest root, so it has exactly five order ideals. Thus neither this order nor an order with an isomorphic ideal lattice can be recovered naturally on the reflections from the Coxeter interval alone. Failure in A₂ rules out the requested construction for all Dynkin and affine Dynkin diagrams.

A labeled realization does exist if the input includes the simple roots or a chosen simple generating system. For example, specify the adjacent swaps (12),(23). They correspond to the two simple roots; the remaining transposition (13) corresponds to their sum. This picks one of three orders. The interval itself does not select which transposition is greatest.

The original discussion cites Armstrong, Stump and Thomas for a uniform bijection of nonnesting and noncrossing partitions, and Cuntz and Stump for an obstruction in noncrystallographic type H₄. The argument here uses the three reflections of the crystallographic type A₂ and requires invariance of their proposed partial order. [Armstrong, Stump and Thomas](https://arxiv.org/abs/1101.1277) · [Cuntz and Stump](https://arxiv.org/abs/1212.2876)

Lean 4.33.1 checked each of sixteen audited theorems with only standard axioms. [Lean proof](Interval.lean#L175)
