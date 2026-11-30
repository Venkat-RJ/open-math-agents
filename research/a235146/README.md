# Least inputs of the binary-reversal preperiods

Antti Karttunen introduced OEIS A235146 in 2014. Its published table runs from index 0 through 8 and credits Michel Marcus for indices 5 through 8. The table below extends those values. Each linked Lean file proves that the indicated input takes exactly that many steps to reach a cycle and that every smaller input takes fewer steps. [OEIS entry and attribution](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A235/A235146.seq)

In one step, factor the input, reverse the binary digits of each odd prime factor, and multiply with the original multiplicities. For example, the record at index 12 is 114,971,972,953. Reversing its binary digits gives 83,031,975,019. Indices 9, 12, 15, and 16 each refute the proposed inequality that the reversal of each positive record is larger. [Original disproof and review](https://github.com/lefttosolve2/open-math-agents/pull/136611)

| Preperiod | Least input | Binary reversal | Lean proof |
| ---: | ---: | ---: | --- |
| 9 | 133,819,379 | 108,969,215 | [Proof](../../proofs/oeis-a235146.lean) |
| 10 | 2,181,602,389 | 2,855,866,433 | [Proof](Index10.lean) |
| 11 | 11,861,710,717 | 12,812,223,245 | [Proof](Index11.lean) |
| 12 | 114,971,972,953 | 83,031,975,019 | [Proof](Index12.lean) |
| 13 | 875,550,578,491 | 948,810,767,315 | [Proof](Index13.lean) |
| 14 | 3,920,224,684,927 | 4,377,752,892,455 | [Proof](Index14.lean) |
| 15 | 56,805,452,899,997 | 50,962,920,904,051 | [Proof](Index15.lean) |
| 16 | 300,172,446,045,313 | 284,027,264,499,985 | [Proof](Index16.lean) |
| 17 | 1,419,724,003,673,429 | 1,500,862,230,226,565 | [Proof](Index17.lean) |

For a positive record a, any input b with a longer preperiod satisfies 5a < 2b and has at least two more binary digits. [Growth theorem](RecordGrowth.lean)

## Verification

Use Lean 4.33.1 with the formal-conjectures revision pinned by this branch. From the repository root, prepare the statement library and check the standalone proofs. The upstream setup uses the GitHub CLI signed in with `gh auth login` and downloads the Mathlib cache. The first check builds the formal statement shared by all the files.

```sh
bash tools/oma.sh setup
export OMA_FC="${OMA_FC:-$PWD/.oma/formal-conjectures}"
bash tools/check.sh proofs/oeis-a235146.lean
proof_dir="$PWD/research/a235146"
(cd "$OMA_FC" && for file in "$proof_dir"/Index*.lean; do lake env lean "$file" || exit 1; done)
```

The minimum proofs were checked with only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The inverse search uses the fact that reversing binary digits preserves divisibility by three. This rules out cofactor three and keeps the exhaustive search small enough for a kernel check.

Computations and Lean formalizations were contributed under **@Venkat-RJ**, with Codex assistance. The public branch records the extensions separately from upstream review of the original counterexample.

## File hashes

```text
2b36d7dc8fa0a894bf7f97ff9059b0308bb275705fe857d900a89c76635a5ed5  Index10.lean
0748625835ab8f6a3094a857da7ecc042c3179d68fe0b36a8c6c71723611fa00  Index11.lean
ca7d38042f488a5a05e2d54ba81ccf8a85a73950b3ecb74bf0590ea3a4e1f27f  Index12.lean
778d1a17b0f80f4a2ecc3b036c6d774ef46156a74aea9081e79ade489c236231  Index13.lean
bcdde141eb47692f606cbde20261952056270fb62758e00c501fec4dfe63347f  Index14.lean
5e3ed28e05101ec65e09a7ed43e5caaf3692de9915a55ec3c55c88af2d30d6a6  Index15.lean
3890c60cd91128bc40c7814104da6a7b4d033576141ce7cd6865a5ee6f7ac680  Index16.lean
2cb7c23b60268ace1f0a428a16e340b22709ed11503e6b184f3556ba0e0977b3  Index17.lean
```
