# Superfluid stiffness and nonclassical rotational inertia

Lean formalization of the principal results of P. M. Aronow and Patrick
Lopatto, *Superfluid Stiffness and Nonclassical Rotational Inertia of the
Dilute Hard-Sphere Bose Gas*, using the supplied manuscript source.

The exact supplied TeX and BibTeX sources are in [`manuscript/`](manuscript/).
Their SHA-256 hashes are recorded in [`manuscript/SHA256SUMS`](manuscript/SHA256SUMS).

## Results and source correspondence

The independent specification is [`Challenge.lean`](Challenge.lean), and
[`Solution.lean`](Solution.lean) exposes these comparison targets:

| Lean declaration in `SFLean.Submission` | Manuscript content |
| --- | --- |
| `theorem_1_1` | Theorem 1.1 (`thm:main-stiffness`): positive thermodynamic stiffness with density exponent 3/8, its uniform finite-volume form, and the associated two-sided winding-limit bounds. |
| `theorem_1_2` | Theorem 1.2 (`thm:main-ncri`): area-covariance and rotational-inertia bounds for every nonempty bounded open container, with uniform axis direction and shape-dependent constants. This target also includes the stiffness package at the same spatial witness. |
| `winding_challenge` | Theorem 1.3 (`thm:main-winding`): winding response and sub-Gaussian bounds, plus upper bounds for subsequential winding limits in Corollary 1.4. The lower bound of that corollary is included in `theorem_1_1`. |
| `winding_tightness` | Tightness of the actual rescaled winding laws along density-convergent admissible sequences, a consequence of the moment bounds in Corollary 1.4. |
| `normal_challenge` | Theorem 1.5 (`thm:main-normal`): concrete operator semantics, response regularity, the bounds with constants 57 and 190, and convergence uniform over the stated high-temperature range. |

The final proof modules are `SFLean.Full.Release.StiffnessV4.Final`,
`SFLean.Full.Release.NCRIV4.Final`, `SFLean.Full.Release.NormalV2.Solution`,
and `SFLean.Full.Release.WindingV2.Solution`. The root `SFLean` target imports
all four and the explicit tightness corollary. Earlier supporting modules remain when they occur in this proof
closure. Their local names and conditional helper statements describe stages
of the argument; the root comparison targets have no analytic premise.

The definitions use the concrete hard-sphere path measures and spectral
Dirichlet-form responses. Bridge time is normalized to `[0,1]`: manuscript
time `s` is represented by `s / beta`, retaining the `sqrt(2 * beta)` factor
for generator Delta. Coordinates 1, 2, 3 become 0, 1, 2. The polygonal area
uses left endpoints; it equals the midpoint sum since the cross product of
an increment with itself is zero. Finite-volume response derivatives precede
the thermodynamic limit, as in the manuscript.

The scope is the listed principal results and their supporting proof closure.
Lemma organization and some auxiliary definitions differ from manuscript
order. The review checked the main constants, quantifiers, physical
definitions, and selected critical analytic leaves; it does not constitute
human peer review of every source line. See [`formalization.yaml`](formalization.yaml)
for attribution, automation disclosure, and alignment metadata.

## Reproduction

Use the exact toolchain in `lean-toolchain` and dependency revisions in
`lake-manifest.json`. On Linux, install `elan`, Python 3.11 or later, and `bubblewrap`,
then run from the repository root:

```sh
lake exe cache get
python3 scripts/check_submission.py
lake build
scripts/verify-comparator.sh
```

Use a host with `vm.max_map_count` set to `131072` or higher for this large
import closure. The ordinary exporter exhausted this session's limit of
`65530` mappings.

`lake build` includes the independent Challenge and the complete Solution
dependency closure. The five deliberate proof placeholders in Challenge
serve the independent comparison; Solution never imports Challenge. All
definition bodies are specified, and `definition_names` is empty. Proofs are
restricted to `propext`, `Quot.sound`, and `Classical.choice`.

The verification script follows the current Palomar template: the toolchain's
`lake comparator` checks the isolated specification and solution with Lean,
NanoDa, and con-ron. It adds external kernel commands only to a temporary
configuration. [`comparator.json`](comparator.json) contains only submitter
fields. The static Python check complements compilation and kernel checks.
Keep generated artifacts in `.lake/` or outside the repository.

## Verification record

Preparation checks on October 27, 2026:

- Original manuscript checksums, static repository checks, and the upstream
  `formalization.yaml` v0.4 schema passed.
- The independent Challenge compiled with its five deliberate statement
  placeholders. Exact comparison of 724 vocabulary declarations against
  the compiled proof-side definitions found zero mismatches.
- The complete proof build passed for all 5,084 local modules, including both
  V4 finals and the root Solution. The default `lake build` also passed.
- All five comparison targets use exactly the three permitted logical axioms.
- Comparator matched all five targets and their concrete definitions, with no
  definition exemptions. Lean, NanoDa, and con-ron accepted the proof export;
  con-ron verified 132,293 declarations. Comparator completed successfully.

The local comparison used a proof export from the bundled `LeanExport.dumpEnv`
library, with all public/server/private logical artifacts, private import level,
and trust level zero. Compiler IR was omitted to fit the host's mapping limit.
The export was supplied through the official `--solution-from-export` option;
the comparison and kernel checks use the pinned toolchain's bundled programs.
Its SHA-256 is
`6e1a83f5a89607bd03f318d56af3c0c78f1545687f7c261779d4769861a91709`.

## Attribution and license

Formalization authors and responsible maintainers: P. M. Aronow and
Patrick Lopatto. The development and this preparation used Codex agents;
the available records do not establish complete model or cost details.

Lean code is provided under the existing Apache-2.0 terms in [`LICENSE`](LICENSE).
Vendored OpenAI material retains its notices and license records;
[`docs/PORT_LOG-openai-math.md`](docs/PORT_LOG-openai-math.md) identifies its
source commits and port changes. The manuscript is retained as the supplied
reference source; no new manuscript license is asserted here.
