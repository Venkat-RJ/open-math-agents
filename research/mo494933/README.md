# Generate totally balanced hypergraphs

Run with Python 3.10 or later. For four labeled vertices, the first command emits one hypergraph per line as JSON. Vertex labels start at zero and an edge is its explicit list of vertices. The decimal mask identifies the same family in the Lean theorem and the diagram command.

```sh
python3 generate.py 4
python3 generate.py 4 --count
python3 generate.py 4 --svg 4168 > path.svg
```

The default includes isolated vertices and excludes the empty edge. Pass `--allow-empty-edge` to include both choices for the empty edge. Hypergraphs are simple and vertices are labeled. Vertex relabelings can give distinct outputs. An incidence diagram draws vertices as circles, hyperedges as boxes, and membership as a line. The example below has edges {0,1}, {1,2} and {2,3}.

![Incidence graph of the three-edge path](example.svg)

## How the generator works

A special cycle is witnessed by a cyclic order of at least three distinct vertices. On that vertex set each consecutive pair must occur as the exact intersection with some hyperedge. A single hyperedge cannot realize two different consecutive pairs on the same cycle. Conversely, choosing one witnessing hyperedge per pair gives the special cycle in the question.

The Python code visits each cyclic order once up to reversal and rotation. It collects the forbidden hyperedge masks and adds eligible hyperedges one at a time. A branch stops as soon as its family contains a forbidden mask. The empty edge, singleton edges and full vertex set cannot take part in a special cycle and are enumerated separately. Use the count option when only the total is needed. Running time and output size grow rapidly with the number of vertices. [Original MathOverflow question](https://mathoverflow.net/questions/494933/generating-totally-balanced-hypergraphs-on-n-vertices)

## Verified mathematical specification

`Complete.lean` runs with Mathlib. It supplies a computable generator, proves that every output lacks a special cycle, proves that it includes every labeled family with that property, and proves that its output has no repetitions. The proof encodes a cyclic order using bounded base-(n+1) digits. Its reference generator tests every family code. The faster Python program uses forbidden masks and pruning and was tested independently at the sizes below.

| Vertices | Empty edge excluded | Empty edge allowed |
|---:|---:|---:|
| 0 | 1 | 2 |
| 1 | 2 | 4 |
| 2 | 8 | 16 |
| 3 | 112 | 224 |
| 4 | 8,256 | 16,512 |
| 5 | 3,086,464 | 6,172,928 |

The independent C++20 checker uses nest-vertex elimination. It tests all choices of hyperedges large enough to participate in a cycle and restores the free choices. Both programs returned the counts above. This provides a second finite check of the optimized enumeration. [Brault-Baron, Capelli and Mengel, Theorem 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.143/LIPIcs.STACS.2015.143.pdf)

```sh
c++ -O3 -std=c++20 verify_counts.cpp -o verify_counts
./verify_counts
```
