# What a sum of Steiner circumellipses retains

For a triangle with barycentric coordinates λ₁, λ₂, λ₃, use the affine-invariant implicit equation F = λ₁² + λ₂² + λ₃² − 1. Its zero set is the Steiner circumellipse. Specifying the normalization matters because multiplying one triangle's equation by a positive constant preserves its ellipse and changes the sum. [Manfred Weis's question](https://mathoverflow.net/questions/514424) · [Steiner circumellipse in barycentric coordinates](https://ijgeometry.com/wp-content/uploads/2025/03/6.-87-94.pdf)

For a row of n unit squares with either diagonal in each, the sum remembers **exactly two statistics**. It determines how many diagonals rise from left to right, and the sum of the column positions of those rising diagonals. The two statistics also determine the entire quadratic.

This permits exponentially many triangulations of the same sites with an identical sum. In every four-square block choose rising diagonals at its two outer positions or its two inner positions. Both choices contribute two rising diagonals, with the same sum of positions. Independent choices in k blocks give 2^k distinct sets of geometric diagonals on the same 8k+2 sites. The vertices are cocircular within each square. The construction uses the empty-open-circumdisk convention for Delaunay triangulations.

![Two triangulations of the same four-square strip have the same sum.](strip.svg)

## Exact polynomial and smallest enclosing ellipse

Write the sites as (j,0) and (j,1) with j from 0 to 4k. The common polynomial at (x,y) is

$$16k\left((x-2k)^2+(y-\tfrac12)^2+1+\tfrac43(k^2-1)\right).$$

For k positive the summed equation F=0 has no real points. Its quadratic part is isotropic, so its positive-radius level curves are circles. The smallest similar ellipse enclosing all sites is the circle centered at (2k,1/2) with squared radius 4k²+1/4. Opposite corners attain its diameter. Lean proves minimality even when the center can move freely.

Changing the ith square from a falling to a rising diagonal changes the polynomial by −8(x−i−1/2)(y−1/2). Summing this identity gives the two statistics. Conversely, evaluating the difference of two sums at (0,1) and (1,1) recovers both statistics.

## General triangulations

Write each barycentric coordinate in any triangle as ux+vy+w. Summing their squares records the six coefficients obtained by summing u², uv, v², uw, vw and w², with the number of triangles subtracted from the last coefficient. These coefficients determine the function exactly and can be recovered from six evaluations. In the positive-definite case the quadratic matrix determines its principal directions and eccentricity, and together with the linear part determines the center. For homothetic levels with that center, the smallest enclosing level is the maximum over the input sites.

The formal result concerns this normalization. The historical question of where such a sum may have been used before remains a separate literature question. The construction makes no claim of ambiguity for Delaunay triangulations of fixed sites in general position.

## Lean verification

The pinned Lean proof checks the barycentric reconstruction, centroid and circumcircle of each triangle, coverage of the whole strip, disjoint interiors, the empty-circle test against every site, injectivity of the diagonal sets, equality and classification of sums, and the least enclosing squared radius. The submitted proof provides the construction and exact polynomial.
