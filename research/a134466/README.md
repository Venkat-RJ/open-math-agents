# When two consecutive values of A134466 agree

Let $c_n$ be the lexicographically first binary word of length $n$ with the largest possible number of distinct contiguous factors, counting the empty word. Let $a(n)$ be its value in base two, allowing leading zeros. M. F. Hasler conjectured in 2007 that, for $n ≥ 2$, $a(n)=a(n-1)$ precisely when $n=2^k+k$ for some $k ≥ 1$. [OEIS A134466](https://oeis.org/A134466)

## The leading zeros

Fix $k ≥ 1$ and $2^k+k ≤ n ≤ 2^{k+1}+k$. Put $E=n-k$. A length-$n$ word has at most $\min(2^j,n-j+1)$ distinct factors of length $j$, for $0 ≤ j ≤ n$. A word attains every one of these bounds if it contains every length-$k$ word and has pairwise distinct length-$(k+1)$ windows. The smaller lengths are covered by taking prefixes, and longer windows are distinct because their length-$(k+1)$ prefixes are distinct.

We build such a word starting with $k+1$ zeros. A theorem of Gabric, Holub and Shallit supplies a circular binary word of length $E$ with exactly $\min(2^j,E)$ distinct cyclic length-$j$ factors for each $j ≤ E$. In particular, all $2^k$ length-$k$ words occur, and the $E$ length-$(k+1)$ windows are distinct. View the circle as a closed walk in the binary de Bruijn graph, whose vertices are length-$k$ words and whose edges are length-$(k+1)$ words. It visits every vertex and uses no edge twice. [Gabric, Holub and Shallit, Definition 1 and Theorem 2](https://socs.uoguelph.ca/~dgabric/papers/GeneralizedDeBruijn.pdf)

If the walk uses the all-zero loop, start the walk at that edge and read its $E$ edges linearly. Otherwise start at the all-zero vertex and remove the final edge, which returns to that starting vertex. The retained $E-1$ edges still visit every vertex, because the only vertex occurrence removed was the final repeat of the starting vertex. Prepend the unused all-zero loop. In either case the new walk has $E$ distinct edges, visits every vertex and starts with the all-zero loop. Reading the initial vertex followed by the bit on each edge gives the required $n=k+E$ letters.

Consequently, the maximum total number of factors equals the sum of the bounds. Every maximizing word must attain each bound separately. In particular it cannot start with $k+2$ zeros, since this repeats the all-zero length-$(k+1)$ window. The exhibited maximizing word starts with $k+1$ zeros, so the lexicographically first maximizer starts with exactly $k+1$ zeros. It contains a one since all length-$k$ words occur.

## The jump indices

Let $n=2^k+k$, $k ≥ 1$. The $k$-windows of a maximizing length-$(n-1)$ word are precisely all $2^k$ binary words, each occurring once. To see attainability at this length, open a cyclic de Bruijn word of length $2^k$ by appending its first $k-1$ letters. This attains the factor bounds at every length. Rotate the circle to begin at the all-zero $k$-window. The lexicographically first maximizer therefore starts with $k$ zeros and cannot start with more.

Prepend a zero to a maximizing word of length $n-1$ starting with $k$ zeros. Its new length-$(k+1)$ window is all zero. This window was absent from the old word because its $k$-windows were unique. Every other length-$(k+1)$ window was already distinct, and every $k$-word is still present. The new word therefore maximizes the total at length $n$.

Conversely, delete the first zero of any length-$n$ maximizer starting with $k+1$ zeros. This discards the first all-zero $k$-window, but leaves another all-zero $k$-window at the start. Every $k$-word remains, and the shortened word has exactly $2^k$ positions for $k$-windows. They must each occur once. The shortened word therefore maximizes the total at length $n-1$. Prepending a zero and deleting it are mutually inverse and preserve lexicographic order on these prefix classes. Both classes contain their respective first maximizers, so $c_n=0c_{n-1}$ and $a(n)=a(n-1)$.

For any other $n ≥ 4$, consecutive lengths belong to the same interval $2^k+k ≤ n ≤  2^{k+1}+k$. Their first maximizers have the same number of leading zeros and both contain a one. Their binary values thus have different bit lengths. Finally $c_1=0$, $c_2=01$, and $c_3=001$, as direct inspection shows. This proves the stated equivalence for every $n ≥ 2$.

## Lean verification

Lean 4.33.1 proves the equality at every predicted width, including 37, 70 and all subsequent widths of the form $2^k+k$. It also proves the transfer in both directions between maximizing words at the two neighboring widths. These proofs use only `propext`, `Classical.choice` and `Quot.sound`. [Unconditional equality theorem](Standalone.lean#L1510) · [Boundary transfer](Standalone.lean#L1492)

The Lean implication for the converse assumes the existence of generalized cyclic de Bruijn words at intermediate lengths. The mathematical argument above obtains that result from the published theorem. [Conditional characterization](Standalone.lean#L1608)

The graph lemmas used to construct ordinary de Bruijn cycles are adapted from Michael Siebert's published proof of A079559. The remaining formalization and the conjecture-specific argument are by Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance. [Upstream graph lemmas](https://github.com/lefttosolve2/open-math-agents/blob/f91c5a65c449e9907b5e84e08b13209179cce6b7/proofs/oeis-a079559.lean)

To reproduce the standalone check in an Open Math Agents checkout, build the registered A134466 statement with the project's pinned setup. From the prepared formal-conjectures directory, run `lake env lean /absolute/path/to/Standalone.lean`.

