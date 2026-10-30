# Vendored OpenAI mathematics

The modules in `OAI/Analysis/HardSphere/` originate from
[openai/math](https://github.com/openai/math) at commit
`1581d4cbdd69a0faf34b2089614fe2a814316a6a`, under the Apache-2.0 license
retained in `LICENSE.openai-math`. Only the dependency closure used by the
current formalization is retained.

The original port targeted Lean `v4.35.0-rc2` and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. In
`OAI/Analysis/HardSphere/Geometry/Vertex.lean`, the proof `by rw [h]`
was replaced with `by exact congrArg Neg.neg h` to accommodate the pinned
Mathlib version; its statement is unchanged. File headers record the source
paths.

The `flattenLinear` helper in `Geometry/FlattenLinear.lean` is public so that
the exposed `euclideanFlatten` definition can use it under the module system;
its type and body are unchanged.

Additional OpenAI spectral and entropy material under
`SFLean/Full/Entropy/Vendor/` retains its own `LICENSE` and source inventory
in `PROVENANCE.json`. Its source paths and hashes describe the original port.
During the module migration, unused `open MeasureTheory` directives were removed
from the spectral and entropy vendor modules, and required Mathlib modules were
imported explicitly. Their mathematical statements and proof arguments are unchanged.

The current preparation migrated retained Lean sources to the module system:
`module` headers, `public import`, and `@[expose] public section` preserve
public names and the transparency of definitions used downstream. This is a
representation change; the mathematical declaration bodies are retained.

The compactness and cube estimates in `SFLean/W/THW002/` were adapted from
`SlowEquilibration/GenericRellich.lean` in the recorded donor source. Their
cube proof derives from `openai/math` at commit
`fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`. The files retain the Apache-2.0
notice and source attribution; the adaptations relocate namespaces and make
Lebesgue laws explicit.
