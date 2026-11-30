# Hamiltonian cycles of different homotopy lengths

Gjergji Zaimi asked for a finite Cayley graph with a cyclic ordering of its generators such that two Hamiltonian cycles have different lengths in the fundamental group of the resulting surface. [Original question](https://mathoverflow.net/questions/72124)

Take the Cayley graph of **(ℤ/4ℤ)²** with the four signed coordinate directions in the cyclic order east, north, west, south. Its square faces give the torus **ℝ²/(4ℤ)²**. The two walks below start at the origin. The rows show their vertices in the covering plane, before reducing coordinates modulo four.

```
Interior   (0,0) (1,0) (2,0) (3,0) (3,1) (2,1) (1,1) (1,2) (2,2)
           (3,2) (3,3) (2,3) (1,3) (0,3) (0,2) (0,1) (0,0)
Wrapping   (0,0) (1,0) (2,0) (3,0) (3,1) (2,1) (1,1) (0,1) (0,2)
           (1,2) (2,2) (3,2) (3,3) (2,3) (1,3) (0,3) (0,4)
```

Both walks visit every torus-grid vertex exactly once before returning to the origin. The first lift closes in the plane, so its loop is contractible. The second lift ends at `(0,4)` and is homotopic relative to its endpoints to the straight vertical segment. Its projection goes once around the torus. The standard fundamental-group word lengths are therefore **0 and 1**. The distinction between trivial and nontrivial persists under any choice of generators.

`Torus.lean` constructs the actual continuous polygonal paths. It proves their endpoint-preserving homotopies, proves that the meridian closes, and uses uniqueness of path lifting for the real-line covering of the circle to prove that the meridian is noncontractible. Both Hamiltonian assertions are kernel decisions over the finite grid.

`census.py` separately enumerates every oriented Hamiltonian cycle based at `(0,0)` on this grid. The table gives the numbers by standard fundamental-group word length, computed as the Manhattan norm of the winding vector.

| Length | Cycles |
| ---: | ---: |
| 0 | 576 |
| 1 | 1,056 |
| 2 | 704 |
| 3 | 320 |
| 4 | 32 |
| **Total** | **2,688** |

At each step the enumeration tries all four directions and rejects a repeated vertex. After all sixteen distinct vertices have been visited it accepts exactly the single-edge returns to the origin. The endpoint in the covering plane gives the winding vector. The histogram is a Python computation. The Lean theorem uses the two explicit walks and is independent of the histogram. The source's question about the typical length of Hamiltonian cycles across graphs leaves the graph family and probability distribution unspecified.

Proof and calculation by Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance. These are explicit answers to the example requested in the source. No claim of historical priority is made.
