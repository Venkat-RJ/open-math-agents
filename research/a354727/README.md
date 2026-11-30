# OEIS A354727

On November 30, 2026, we checked the first 30,000,000 terms of Scott R. Shannon's greedy sequence. Its fixed points in that interval are 1, 2, 15, 32, 100, 115, 300 and 720. Shannon reported the same eight through 100,000. The permutation conjecture and the possibility of a later fixed point remain open. [OEIS A354727](https://oeis.org/A354727)

Start with 1 and 2. Choose the least unused positive integer sharing a factor greater than 1 with the preceding term, subject to the signed difference from that term also being unused. At index 30,000,000, the term was 39,891,568, the largest value seen was 67,160,001, and the smallest positive value still missing was 12,450,929. [Run output](results.txt)

## Lean theorem

Every positive integer omitted by the sequence is coprime to every sufficiently late strict record high. In particular, if arbitrarily late record highs share a nontrivial factor with a positive integer, that integer appears. The proof also establishes existence of every successor and injectivity on the positive indices. Sudharsan Rajendiran supplied the original Lean definitions in the merged project statement. [Lean proof](Basic.lean#L209) · [Original Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/56432)

Suppose the sequence omits a positive integer m. Injectivity implies that the terms eventually exceed each fixed bound. At a sufficiently late record r, the proposed difference m − r is more negative than any of a fixed finite initial set of differences. For every remaining earlier transition u to v, we have u < r and v > m, so v − u > m − r. Thus m gives a fresh difference at r. If it also shared a factor with r, the greedy rule would force the next term to be at most m, contradicting eventual growth.

The independent Lean 4.33.1 check reported only `propext`, `Classical.choice` and `Quot.sound` for all three printed theorems. The 30-million-term result comes from C++ enumeration.

## Reproduction

```sh
clang++ -O3 -std=c++17 search.cpp -o search
./search 30000000 80000000 > rerun.txt
cmp results.txt rerun.txt

clang++ -O3 -std=c++17 verify.cpp -o verify
./search 25000 60000 --all > fast.txt
./verify 25000 60000 --all > direct.txt
cmp fast.txt direct.txt
```

The optimized search examines the multiples of each prime factor of the preceding term. It takes the least candidate across all these factors after excluding used values and used signed differences. If none works below the chosen ceiling, the program stops with an error. Each checkpoint records the index, current term, largest observed value and least missing positive integer.

The independent checker scans unused integers in increasing order and calls `std::gcd`. All 25,000 terms matched, with SHA-256 `fc1fb00029e5b94cc4ef7b1e799c1dd61e3daaec9201280f22f0aa51d30ea980` for the common output. The first 75 terms also matched the OEIS b-file. [OEIS b-file](https://oeis.org/A354727/b354727.txt)
