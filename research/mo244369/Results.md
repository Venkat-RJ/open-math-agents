# Nearly factorial automorphism groups of linear codes

The original question specifies an upper bound on minimum distance, an upper bound on the number of minimum-weight words and a fixed alphabet. It leaves open whether rate one is allowed and whether automorphisms can rescale individual coordinates. These choices change the answer. [Original question](https://mathoverflow.net/questions/244369/on-weight-enumerators-of-codes)

## Rate one

Take the whole binary space of length $n$. It has dimension $n$, minimum distance one, exactly $n$ minimum-weight words, and all $n!$ coordinate permutations preserve it. This meets both upper bounds for every $0<\beta<\alpha<1$. In particular it works with $q<n/d$ for all $n>2$. The possibility of bounded minimum distance follows from the stated big-O bound.

## A fixed interior rate with monomial automorphisms

For $r\ge2$ take length $2r$ over the field of five elements. A codeword consists of $r-1$ freely chosen coordinates followed by a single symbol repeated $r+1$ times. Every coordinate appears in the support of some word. The dimension is exactly $r$, the minimum distance is one, and exactly $4(r-1)$ words attain it.

Permute the two blocks internally. Scale each free coordinate independently and multiply the entire repetition block by one independent nonzero scalar. This gives at least $4^r(r-1)!(r+1)!$ different monomial transformations of the ambient coordinates preserving the code. This is at least $(2r)!$ because $\binom{2r}{r}\le4^r$ and $(r-1)!(r+1)!\ge(r!)^2$. Hence the size condition holds for any requested exponent. This count uses the standard stabilizer of the code in the group of monomial coordinate transformations.

## A fixed interior rate with permutation automorphisms only

Let $G\le S_n$ be the permutation stabilizer and suppose $|G|\ge c(n-\lceil n^\beta\rceil)!$ for a constant $c>0$. Then $\log[S_n:G]\le (n^\beta+1)\log n+O(1)$. Choose $r=\lceil K n^\beta\rceil$ for a fixed $K>1/(1-\beta)$. Since $\binom nr\ge(n/r)^r$, eventually the index is less than $\binom nr$. Also $r=o(n)$. For large $n$ the equal-halves exception in the small-index theorem has exponentially large index, and the finite exceptions have bounded degree. The theorem therefore supplies a set $T$ with $s=|T|<r$ such that $G$ contains every even permutation of $B=[n]\setminus T$ fixing $T$ pointwise. [Dixon and Mortimer, Permutation Groups, Theorem 5.2B](https://link.springer.com/book/10.1007/978-1-4612-0731-3)

If every codeword is constant on $B$, the codeword is determined by its $s$ entries in $T$ and one entry in $B$. Its dimension is at most $s+1$.

Otherwise choose a word with different entries at $a,b\in B$. Because the alphabet is fixed and $|B|$ tends to infinity, two further entries at distinct $u,v\in B$ have the same value. Subtracting the word permuted by $(a\,b)(u\,v)$ gives a nonzero multiple of the coordinate difference $e_a-e_b$. The alternating group on $B$ is doubly transitive for $|B|\ge4$. Therefore the code contains $e_i-e_j$ for every pair of distinct coordinates in $B$. Fixing the second index gives $|B|-1$ linearly independent words. The dimension is at least $n-s-1$.

It follows that $\min(k,n-k)=O(n^\beta)$. A family with a fixed rate strictly between zero and one cannot meet the requested group bound using permutation automorphisms, regardless of its distance or number of minimum words. The conclusion permits a family to alternate between the two endpoints as its length varies.

The Lean theorem `support_dichotomy` proves the dimension bound for every finite field and every sufficiently large alternating support, including the construction of two disjoint swaps and all the needed coordinate differences. Dixon and Mortimer supply the large support, and the asymptotic index comparison above is a written argument.

## Proof files

- `Binary.lean` proves the full set of inequalities directly for the binary code of rate one, including its number of minimum-weight words and the eventual exponential bound for arbitrary positive exponents.
- `Monomial.lean` proves the half-rate code parameters, full support, minimum distance, exact number of minimum words and the factorial lower bound on its monomial stabilizer. Its free block has length $m=r-1$.
- `Symmetry.lean` proves the finite alternating-support theorem for arbitrary fields of fixed finite size.
- `check_codes.py` enumerates the small half-rate codes, and tests every ambient monomial transformation in the first nontrivial example. The original question and supporting literature are linked above.

