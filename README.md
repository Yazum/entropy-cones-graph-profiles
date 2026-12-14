# Entropy Cones as Exposed Faces of Graph Homomorphism Profiles

Lean certificate for the 15-page English Hexagon manuscript dated 14 December 2026.
The main entry point is [Geometry.lean](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry.lean).
The paper's numbering is used below. References to earlier numbering inside supporting lemmas refer to earlier versions of the same argument.

## Build

Use [elan](https://github.com/leanprover/elan) and Git. The toolchain
is Lean 4.30.0; Mathlib is pinned to v4.30.0. From the repository root:

```sh
lake exe cache get
lake build
lake env lean Papers/EntropyConesInGraphHomomorphismProfiles/Geometry.lean
```

The first command downloads the public dependency cache. The last command
prints axiom dependencies for the main results and selected intermediate lemmas.
To use the results in another file in this package:

```lean
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry
open EntropyConesInGraphHomomorphismProfiles.Geometry

#check two_faces
#check nonpolyhedral_pair
#check geometry
#check one_comparison
#check no_fixed_test_size
```

## Which results are checked?

| Manuscript | Lean declarations | Additional mathematical premise |
|---|---|---|
| Theorem 1.1: entire exposed faces for the same list of graphs; the larger density face and its zero slice | [`two_faces`, `Faces`](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Faces.lean) | None |
| Corollary 1.2: nonpolyhedrality of both cones | [`nonpolyhedral_pair`](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Faces.lean) | None |
| Corollary 1.2 and §6: nonsemialgebraicity, exclusion of finite semidefinite lifts and finite polynomial descriptions with auxiliary variables, and nonsemialgebraicity of both sets of valid real exponents (§6.2) | [`geometry`, `Obstructions`](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Obstructions.lean) | [`Takahashi`](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Takahashi.lean) |
| Theorem 1.3: a single density comparison with equal positive edge counts, exact connectivity, a fixed core and bounded components after deleting the anchors | [`one_comparison`](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Comparisons.lean) | None |
| Corollary 1.4: no uniform finite test size, even with tensor products | [`no_fixed_test_size`](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Comparisons.lean) | None |

The comparison is for finite simple hosts and equivalently for graphons;
the source graphs need not have equal orders. The nonpolyhedrality proof
does not use the stronger nonsemialgebraicity theorem.

### One external input

For the stronger geometry conclusions, the theorem type explicitly asks for
nonsemialgebraicity of the closure of the four-variable entropy region.
This is a hypothesis, not an axiom introduced into Lean. Inspect the type
as well as the output of `#print axioms`.

The input is Y. Takahashi's result with OpenAI Codex, [submission 34235](https://github.com/lefttosolve2/open-math-agents/pull/34235),
at revision `cf71e1a42eeb86ea579bf51c75cf4d0f4ec81736`:
[definitions](https://github.com/lefttosolve2/open-math-agents/blob/cf71e1a42eeb86ea579bf51c75cf4d0f4ec81736/statements/itp-entropy-region.lean)
and [proof of `EntropyNonsemialgebraic.not_semialgebraic`](https://github.com/lefttosolve2/open-math-agents/blob/cf71e1a42eeb86ea579bf51c75cf4d0f4ec81736/proofs/itp-entropy-region.lean).
That proof was checked separately; it is not imported or distributed here.
[Alphabet.lean](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Alphabet.lean) and [Takahashi.lean](Papers/EntropyConesInGraphHomomorphismProfiles/Geometry/Takahashi.lean)
relate the conventions for alphabets, logarithms, closure and semialgebraic sets.

The formal statements and proofs, not the manuscript text, are the objects
checked. The proof of the semidefinite obstruction uses Gram factorization.
The flat-boundary example in §6.1 illustrates Takahashi's argument. The
estimates for that example are not separately formalized in this package.

## Attribution and license

Under the authors' guidance, ChatGPT assisted in the mathematical work,
writing and formalization. The original code in this repository is licensed
under [Apache-2.0](LICENSE). This does not license the paper, the separately
cited external proof or any dependency, which retain their own terms.
