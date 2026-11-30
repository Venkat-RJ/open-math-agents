# Sums of prime prefixes

Let S(i) be the sum of the first i primes. Zhi-Wei Sun asks whether every integer n at least 5,340 can be written as S(i) + S(j) + 2S(k), where all indices are positive. His original post reports checking through 300,000. The full conjecture remains open. [Original question](https://mathoverflow.net/questions/501409)

| Result | Inclusive upper bound | Verification |
| --- | ---: | --- |
| Every n from 5,340 has a representation | 1,000,000 | Lean kernel |
| Every n from 5,340 has a representation | 4,000,000,000 | Exhaustive C++ computation |
| Every n from 27,987 has at least two representations with i ≥ j | 4,000,000,000 | Exhaustive C++ computation |
| Missing and uniquely represented integers | 1,000,000 | Independent Python enumeration |

There are 109 missing positive integers through four billion. The largest is 5,339. There are 264 uniquely represented positive integers counting i ≥ j. The six at least 10,000 are 10,795, 12,595, 13,458, 13,507, 21,143 and 27,986.

The original post names 27,968 as the last uniquely represented integer, then displays a representation of 27,986. Direct counting gives 17 representations at 27,968 and one at 27,986. Sun's OEIS entry already uses 27,986. [OEIS A387790](https://oeis.org/A387790)

## Eight consecutive representations arbitrarily far out

For every integer B, there is an L greater than B such that L through L+7 all have Sun's representation. The proof verifies eight consecutive offsets starting at 3,457,086. Each offset has the form S(i) + 2S(k). Adding the same S(j) to all eight offsets yields a new block arbitrarily far out.

| Offset | i | k |
| ---: | ---: | ---: |
| 3,457,086 | 971 | 1 |
| 3,457,087 | 10 | 704 |
| 3,457,088 | 947 | 182 |
| 3,457,089 | 254 | 686 |
| 3,457,090 | 195 | 694 |
| 3,457,091 | 166 | 697 |
| 3,457,092 | 971 | 2 |
| 3,457,093 | 962 | 117 |

## Reproduce the calculations

```sh
c++ -O3 -std=c++17 search.cpp -o search
./search 4000000000
python3 crosscheck.py
```

The C++ program first marks every sum S(i) + S(j) at most the supplied bound in a bit set. It shifts that bit set by 2S(k) for each possible k. Once a block has two different k witnesses for every number it contains, it is finished. For any other number, an independent two-pointer scan counts all triples with i ≥ j, including triples that share k. The Python check uses the sieve of Eratosthenes and three nested loops.

## Reproduce the Lean proof

In a Lean 4.33.1 checkout of the Left to Solve proof environment with the merged module `OMAStatements.S_mo_501409` built, run the following command.

```sh
lake env lean ThroughMillion.lean
```

The proof generates prime prefixes by trial division, certifies their values in the kernel, and proves that each set bit in the threefold shifted mask gives a representation with positive indices. Its final theorem is `PrimePrefixCoverage.through_million`. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`.

The theorem `PrimePrefixCoverage.arbitrarily_far_blocks_of_eight` in `InfiniteBlocks.lean` uses the same three standard axioms. To check both files together, run the following from this directory inside the pinned environment.

```sh
lake env lean -o ThroughMillion.olean ThroughMillion.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean InfiniteBlocks.lean'
```
