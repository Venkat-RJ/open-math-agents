# Conjugate gradients and GMRES at the same iteration

For a real symmetric positive-definite system, in exact arithmetic, unrestarted GMRES always attains a Euclidean residual norm at most as large as CG at the same Krylov step from the same initial guess. CG minimizes the energy norm of the solution error. The two comparisons can go in opposite directions on the same matrix. [Original question](https://mathoverflow.net/questions/129277) · [Hestenes and Stiefel on CG](https://nvlpubs.nist.gov/nistpubs/jres/049/jresv49n6p409_a1b.pdf) · [Saad and Schultz on GMRES](https://math.berkeley.edu/~mgu/MA228A/saad-schultz.pdf)

## Sharp comparison from the condition number

If all eigenvalues of `A` lie in `[m,M]`, where `0 < m ≤ M`, put `κ = M/m`. When the GMRES residual is nonzero, the ratio satisfies

```
1 ≤ ‖r_CG‖₂ / ‖r_GMRES‖₂ ≤ (κ + 1)/(2√κ).
```

The left inequality follows from GMRES minimizing the Euclidean residual on the common space. The right inequality is uniform in the right-hand side and the iteration. It applies to the two variational corrections on any common trial subspace. Thus a modest condition number guarantees comparability; the possible gap grows without bound as the condition number grows. The formal inequality is cross-multiplied, so it also covers an exact solution.

For the proof, choose `z` with `Az = r_CG`. Galerkin orthogonality and symmetry of `A` give `⟨z,Az⟩ = ⟨z,r_GMRES⟩`. For any eigenvalue `λ` in the interval, `(λ−m)(M−λ) ≥ 0`. Summing this inequality in an orthonormal eigenbasis with weights equal to the squared coordinates of `z` gives

```
‖Az‖₂² + mM‖z‖₂² ≤ (m+M)⟨z,Az⟩.
```

The arithmetic-geometric mean inequality on the left and Cauchy-Schwarz on the right give the asserted bound. The Lean proof also establishes the existence of both iterates, via orthogonal projection and invertibility of the compressed Galerkin operator.

## A sharp two-dimensional example

Take `A = diag(1,t²)` and starting residual `(t,1)`, with `t > 1`. After one matrix-vector product, both methods choose a correction of the form `α(t,1)`. The CG choice is `α = (t²+1)/(2t²)`. The GMRES choice is `α = 2/(t²+1)`. The ratio of Euclidean residual norms is exactly `(t²+1)/(2t)`, attaining the bound for every `κ = t² > 1`. CG has strictly smaller energy error in this same example.

For instance, `t=10` gives condition number 100 and ratio 5.05. Equal matrix-vector counts compare Krylov steps. Wall-clock time also depends on storage and orthogonalization, and a restarted GMRES run uses different trial spaces. The claims here concern exact, unrestarted iterations. [Brown's comparison of Arnoldi and GMRES](https://doi.org/10.1137/0912003)

`Residuals.lean` contains the generic comparison and the explicit equality example. This is a checked response to the source, with no claim of historical priority.

Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
