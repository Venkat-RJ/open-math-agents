# How rare are transversal matroids among rational and real representable matroids?

John Machacek asks what proportion of real representable matroids are transversal. Consider labelled matroids on an n-element set. A rank-k transversal matroid admits a presentation by k subsets of its ground set. Padding by empty sets gives a presentation with n sets. There are therefore at most 2^(n²) transversal matroids. The presentation theorem and the resulting upper bound are classical. [Bonin, An Introduction to Transversal Matroids, p. 5](https://bpb-us-e1.wpmucdn.com/blogs.gwu.edu/dist/3/152/files/2016/04/TransversalNotes-2ltphpb.pdf#page=5) [Pendavingh, counting overview](https://www.math.uwaterloo.ca/~apnelson/moutons/Rudi.pdf) [Original question](https://mathoverflow.net/questions/446097)

Here is an explicit family with at least 2^(qrm) rational vector matroids on r+2q+m+1 labelled elements. In the vector space with basis e₀,e₁,…,eᵣ,f₁,…,f_q, write u=e₁+⋯+eᵣ. Take the following columns:

* The r vectors eᵢ, one for each row i.
* For every b=0,…,q−1, a pair of bit vectors v_b(0)=f_b and v_b(1)=f_b−2ᵇu.
* A common column w=e₀+Σ_b f_b.
* For each j=1,…,m, a data column xⱼ=e₀+Σᵢ Aᵢⱼ eᵢ, where each Aᵢⱼ is any integer from 0 to 2^q−1.

To read Aᵢⱼ, choose an integer t in that same range and write its binary digits as t_b. Use the labelled set consisting of w, every eᵢ′ with i′≠i, and the q vectors v_b(t_b). Its span contains xⱼ exactly when Aᵢⱼ=t. Indeed, the coefficient of w in any such expression must be one, and each v_b(t_b) must then have coefficient −1 to cancel the f_b coordinates. The ith row coordinate becomes Σ_b 2ᵇ t_b=t. Conversely, the other row vectors allow all other row coordinates to be matched. The matroid knows this span-membership test, so all 2^(qrm) arrays give distinct matroids. All columns have integer entries, and the argument works over the rationals and the reals.

For n≥7 let t=floor((n−1)/6), r=m=2t, and q=t. Padding with labelled loops gives at least 2^(4t³) rational and real representable matroids on n elements. Their proportion which is transversal is at most 2^(n²−4t³), tending to zero at a cubic-exponential rate. The same conclusion holds for isomorphism classes after multiplying by at most n!, and for matroids representable over at least one field.

Peter Nelson proved a general upper bound of 2^(n³/4) for representable matroids on n labels, and Noga Alon studied the counts in specified ranks over the rationals, reals and complex numbers. The construction here provides a direct bound for the comparison requested in the question. [Nelson, Theorem 1.1](https://arxiv.org/pdf/1605.04288) [Alon, §3](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications2/The%20number%20of%20polytopes%2C%20configurations%2C%20and%20real%20matroids.pdf)

Lean 4.33.1 checked each of sixteen theorems with only standard axioms. [Lean proof](Rarity.lean#L273)

Venkat-RJ and Codex constructed and formalized the binary table family. [Cubic lower bound](Rarity.lean#L266) · [Exact span test](Rarity.lean#L167)
