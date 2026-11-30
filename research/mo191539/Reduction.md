# Sorting by swaps of nonadjacent positions

The question asks whether an array of positive integers of length 2N can be sorted by at most N swaps between positions whose indices differ by more than one. The reduction starts from Colored Token Swapping on cliques, which Bonnet, Miltzow and Rzążewski proved NP-hard with unboundedly many colors. The original MathOverflow question asks about repeated entries and specifies “at most” in the last paragraph. [Question](https://mathoverflow.net/questions/191539) · [Source NP-hardness theorem](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2017.16)

## Construction

Relabel the clique vertices so that the target colors occur in sorted order. Give colors positive integer ranks. Let A be the starting word of length m, T its sorted target, and k the interchangeable-pair swap budget. Cap k at m, since every word can be sorted in fewer than m unrestricted swaps when m is positive.

Write A and T alternately, starting with A. Its sorted target is the word obtained by duplicating each position of T. The original entries of A occupy even positions under zero indexing. Any two distinct even positions are nonadjacent, so an arbitrary swap of A lifts to a legal swap.

Place j=m−k blocks before the interleaved word. Each block uses four fresh consecutive values a<b<c<d. All four are smaller than every value following that block. Use the order d,c,a,b. Each block takes exactly three swaps. To see the upper bound, start with a,b,c,d and transpose positions (0,2), (0,3) and (1,3) in order. Reading these three swaps backwards sorts the block. The block permutation is a 4-cycle.

## Why moving separators cannot help

Distinguish equal-colored tokens temporarily. Match each source position to one target position with the same color. For a fixed matching permutation π on L positions, the minimum unrestricted swap count is L minus the number of cycles in π, counting fixed points. Thus the colored distance is obtained by maximizing that cycle count over all compatible matchings.

The added separator positions initially have their target colors. If a separator is not fixed in a matching, take the incoming arrow u→s and the outgoing arrow s→v in its cycle. Replace them with u→v and s→s. Both new matches preserve colors, and the number of cycles increases by one. An optimum therefore fixes every separator. The fresh symbols in each pad have unique targets, so every pad contributes exactly one cycle on its four positions in every matching. This proves that even unrestricted swaps on the expanded array cost at least d(A,T)+3j. The legal construction attains that count.

If the clique has different source and target color multisets, the constructor returns [2,1]. Its only index pair is adjacent. This handles every no-instance with a multiset mismatch.

The total length for matching multisets is 2m+4j, with budget m+2j. Sorting is possible within budget exactly when d(A,T)+3j ≤ m+2j, equivalently d(A,T)≤k. The output has at most 6m positions. Stable sorting of the target, checking multiplicities and constructing the padded word take polynomial time in the binary input size. The largest output label is at most the largest input label plus 4m+1. A certificate gives at most N pairs of indices, requiring O(N log(N+1)) bits. A verifier rejects adjacent or out-of-range pairs, performs the indicated exchanges, and compares consecutive entries of the final word. This proves membership in NP. Together with the clique hardness theorem, the reduction proves NP-completeness for the question’s at-most-N convention.

If “using N transpositions” is read as exactly N swaps of positions, append four equal fresh largest entries and use j=m−k+2 pads. The resulting budget still gives a net allowance of k original swaps. Two of the equal new entries are nonadjacent and can be exchanged any number of times to use the entire budget. The last paragraph of the source does not require this variation.

## Verification and reproduction

The standalone Lean file proves that the explicit transformation preserves both answers for arbitrary source and target colors and every budget. It also bounds output length by max(2,6m). The deletion argument in the file directly projects paths, including swaps between different blocks. A separate Lean check identified its target predicate with the exact one in the Left to Solve statement. The twelve audited declarations use only propext, Classical.choice and Quot.sound.

The project statement additionally asks for NP membership and hardness in Mathlib's Turing-machine model. The verified reduction supplies the combinatorial equivalence. The external clique hardness theorem and machine-level polynomial runtime and verification are used in the written mathematical proof. These have yet to be implemented in Lean. The proof of the exact-N variation above is also on paper.

Run `python3 reduce.py 1 1 0` to convert an example, or import `reduce_clique(source, target, budget)` for arbitrary initial and target colors. The example returns `[4, 3, 1, 2, 6, 5, 5, 6]`. It can be sorted with four permitted swaps. Run `python3 verify_small.py` for an independent breadth-first check of 3,704 instances. It explores 36,569 reachable expanded arrays in 30 target components.

[Standalone Lean proof](CliqueReduction.lean#L763) · [Python reduction](reduce.py) · [Exhaustive small checks](verify_small.py) · [Project statement](https://github.com/lefttosolve2/open-math-agents/pull/147265)
