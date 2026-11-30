# When must every maximal common independent set contain a given element?

With independence-oracle access, even a deterministic adaptive algorithm needs at least $2^n$ queries on some instances with $2n+1$ elements. With explicit transversal presentations, the problem is coNP-complete. Thus a polynomial-time algorithm for the latter exists exactly if P = NP. These conclusions concern inclusion-maximal common independent sets.

The author specifies both input models in the comments on the 2013 question. [Original question and discussion](https://mathoverflow.net/questions/129961)

## Two explicitly presented transversal matroids

Take a three-dimensional matching instance with three disjoint sets of size $n$ and $m$ allowed triples. Make a distinguished ground element $x$ and three ordinary elements $(t,j)$ for each triple $t$, one per coordinate $j$.

The first transversal has $n$ shared slots and two private slots for each triple. The element $x$ can use any shared slot. Each $(t,j)$ can use any shared slot or one of the two private slots of $t$. For any selection $S$, let $q$ count the triples for which all three elements were selected. Each such triple needs a shared slot, and $x$ needs one if selected. Conversely, reserving one shared slot for each of these demands leaves at most two ordinary elements per triple, which fit privately. Hence $S$ is independent exactly when $q + [x\in S] \le n$.

The second transversal assigns a unique slot to $x$, and assigns $(t,j)$ to the slot labelled by the coordinate $j$ and its value in $t$. Independence means that selected elements have distinct slots. Consequently, the completed triples form a three-dimensional matching.

If no perfect matching exists then $q<n$ for every selection independent in both matroids. Adjoining $x$ preserves both independence conditions, so every maximal selection contains $x$. If a perfect matching exists, take all three elements of each of its $n$ triples. This is common independent and already needs every shared slot. It extends to a maximal common independent set, and none of its common independent supersets can contain $x$.

This construction has $3m+1$ elements, $n+2m$ slots in the first presentation, and $3n+1$ in the second. All incidences can be listed in polynomial time for explicitly given coordinate sets. Perfect three-dimensional matching is NP-complete. For the reverse complexity inclusion, a certificate for a negative answer consists of a common independent set excluding $x$. Test both presentations by bipartite matching on that set, and test the two presentations on each one-element extension. Heredity makes these tests sufficient for maximality. [Karp, *Reducibility among Combinatorial Problems*, problem 17](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf) · [Hopcroft and Karp, bipartite matching algorithm](https://doi.org/10.1137/0202019)

## Independence queries

Use a ground set consisting of $x$ and $n$ pairs. The fixed second matroid permits at most one element of each pair and permits $x$ independently. The first matroid in the positive instance allows all sets of size at most $n+1$. Every maximal common independent set therefore contains $x$.

Choose one member from each pair, forming $T$, and write $H=T\cup\{x\}$. Give the alternative first transversal $n$ unrestricted slots and one slot usable only by elements outside $H$. Its independence oracle differs from the original on exactly one possible query, $H$. Indeed, smaller sets fit the unrestricted slots. A set of size $n+1$ other than $H$ contains an element outside $H$ and can use the last slot. Larger sets were already dependent. Now $T$ is maximal common independent and excludes $x$.

There are $2^n$ possible hidden sets $H$. Follow a deterministic algorithm's queries on the fixed positive instance. If fewer than $2^n$ distinct sets were queried of the first matroid, at least one $H$ was missed. For this hidden choice every answer on the transcript is identical, including every query to the fixed second matroid. Induction along the deterministic execution then gives identical outputs on instances requiring opposite answers.

For a bounded-error randomized algorithm with at most $q$ first-oracle queries, put probability $1/2$ on the positive instance and $1/2$ on a uniformly chosen hidden set. Fix the algorithm’s random bits. If its positive-instance transcript answers yes, it can recognize a negative instance only when it queries the hidden set, an event of probability at most $q/2^n$ on negative inputs. If that transcript answers no, its total success is at most $1/2$. Averaging over the random bits gives success at most $1/2 + q/2^{n+1}$ on this distribution. Worst-case success at least $2/3$ therefore requires at least $2^n/3$ queries. This distributional corollary is a written argument.

## What Lean checks

The joint theorem proves the exact matching reduction and the fixed-instance indistinguishability assertion for every finite bound, including $n=0$. Every oracle in the statement is required to be given by some transversal presentation. The transfer to complexity classes uses the cited 3DM and matching results. The interpretation for adaptive algorithms uses the identical-transcript argument above.

Lean proof and write-up by Venkateshwar Reddy Jambula (Venkat-RJ) with Codex. The cited complexity results are due to their original authors.
