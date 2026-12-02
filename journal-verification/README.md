# Fresh verification of three published Lean paper sources

This isolated replay checks the unchanged Lean sources accompanying:

1. *Binary Codes in Simple 3-Uniform Hypergraphs*;
2. *Sorting by Nonadjacent Swaps with a Fixed Half-Length Budget*;
3. *Balanced Independent Sets in Rectangular and Toroidal Grids*.

`manifest.json` binds every proof, challenge statement and dependency
configuration to its exact SHA-256 digest. The workflow fetches the three
already-published Zenodo source archives, verifies each archive's frozen size,
MD5 and SHA-256, and then extracts the exact named proof/statement members under
importable module filenames. Each extracted member has a second size and SHA-256
check. Source headers and the release's rights notices remain intact. The proof
and statement sources are not copied into this branch, and this workflow does
not change their licensing. In particular, an absent code-licence grant is not
replaced by the host repository's Apache licence.

## Declared validation environment

The fresh validation target is Lean 4.33.1 with mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` and the exact transitive dependency
manifest included here. This environment was preserved from Formal Conjectures
commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It is a declared reproducibility
target for this run. It is not asserted to be the original historical toolchain
used for these three proof files: their archived source repository did not pin
a root Lean environment.

The generated statement modules follow `tools/check.sh` at Open Math Agents
commit `0e34eefa35fb5930241526bb4568441f7629c25b` (script SHA-256
`6c797d8d6116a0fde8088d99aff05cc52e65e2a31f9d0727dec272ddd6060115`):
copy the exact statement to `OMAStatements/S_<sanitized-id>.lean`, register that
Lean library with automatic implicit parameters enabled, and compile it. The
challenge statements deliberately end in `sorry`. They are used only as fixed
types. A successful audit requires the supplied proofs and their bridges to
depend on none of those placeholders. All audited transitive axiom sets must be
subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Scope of a successful result

The hypergraph audit compiles `TripleCode.reduction` and checks a term at the
exact archived challenge type. Its endpoints cover simplicity, three-element
edges, kernel characterization, weight scaling and extraction from a nonempty
optimal basis. The published Vardy hardness theorem and machine-level
complexity argument remain external.

The restricted-swaps audit covers separator/padding bounds, answer preservation,
legal certificates and the output-length bound. It also checks that `sortWord`
is definitionally the archived target's `Sortable` predicate. It does not
pretend to prove the challenge's `InNP Language ∧ NPHard Language` endpoint.
The source clique-hardness theorem and polynomial encoding/NP membership proof
remain part of the ordinary written argument.

The balanced-grids audit checks the rectangular and toroidal greatest-cardinality
theorems and `OMA.solution` at the exact archived challenge type. Its domain is
positive even side lengths, with equal checkerboard-color counts and the stated
simple periodic-neighbor convention, including sides of length two.

Kernel checking does not establish novelty, priority, peer review, or the match
between an informal problem and a formal statement. Those require separate
mathematical and literature review. A source-token scan alone is never reported
as a kernel check.

## Running and evidence

The branch-specific workflow uses one standard `ubuntu-latest` runner with a
15-minute job limit and a read-only contents token. It has no pull-request,
default-branch, deployment, cache-upload or artifact-upload trigger. It downloads
the declared official toolchain and dependency build cache, then compiles every
paper source afresh in a new temporary directory. Dependency `.olean` files
come from the upstream cache; the three paper proof files and all audit bridges
are newly elaborated and kernel checked.

The log records the commit/run identity, runtime version and binary digest,
dependency revisions, source digests, exact commands, theorem types, transitive
axioms, result hashes and per-paper status. `FINAL_VERIFICATION_JSON` is the
machine-readable terminal record. A failed command, changed dependency pin,
missing axiom output or unexpected axiom prevents an overall pass. No successful
run is claimed by merely committing this harness.

For a local machine with the declared `lean` and `lake` already on PATH:

```sh
python3 journal-verification/run_checks.py --preflight-only
python3 journal-verification/run_checks.py --work-dir /tmp/lean-paper-fresh-check
```

The work directory must not already exist. Dependency provisioning uses normal
network access. Logs and temporary build products stay in that work directory.
