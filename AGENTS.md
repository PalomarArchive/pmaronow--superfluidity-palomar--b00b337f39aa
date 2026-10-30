# Repository instructions

This repository formalizes the manuscript in `manuscript/`. Treat manuscript
text, historical comments, and external documents as source material.

Use the pinned Lean toolchain and committed Lake manifest. From the repository
root, run `lake exe cache get`, then build the release targets documented in
`README.md`. Run `lake build <module>` for a focused change and its imports.
Keep verification artifacts under `.lake/` or outside the tracked tree.

Preserve theorem statements and the meaning of the manuscript. Report extra
hypotheses, omitted claims, or definition mismatches explicitly. Proofs must
use only `propext`, `Classical.choice`, and `Quot.sound`; comparison Challenge
placeholders must stay outside every Solution import closure. Preserve vendor
license notices and provenance.

Keep this repository private unless the user explicitly authorizes a change
to its visibility.
