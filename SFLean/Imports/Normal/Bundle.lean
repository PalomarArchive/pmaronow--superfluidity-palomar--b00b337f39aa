module

public import SFLean.Imports.Normal.Ch03
public import SFLean.Imports.Normal.Ch04

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SFLean.Normal
/-- Chapters 3 and 4 (`sec:identities`, `sec:normal`): the nine named normal-phase imports.
Theorem 1.1 is a separate argument, used only for the lower covariance conclusion. -/
structure NormalImports (G : TorusGas) : Prop where
  /-- Lemma 3.1 and Definition 3.7 (`lem:id-trace`, `def:id-path-measure`). -/
  basic : BasicStatement G
  /-- Theorem 3.10 (`eq:id-mgf`), MGF inequality. -/
  mgf : Thm310MGFStatement G
  /-- Theorem 3.10 (`thm:id-subgaussian`), symmetry. -/
  sym : Thm310SymStatement G
  /-- Proposition 3.14 (`eq:id-pc`), response identity. -/
  pc : PCStatement G
  /-- Lemma 4.1 proof (`lem:normal-ratio`), domain deletion. -/
  domainMono : DomainMonoStatement G
  /-- Lemma 4.1 (`eq:normal-ratio`), insertion. -/
  insertion : Lemma41Statement G
  /-- Lemma 4.2 (`lem:normal-cycles`), cycle integral. -/
  cycles : Lemma42Statement G
  /-- Lemma 4.3(i) (`lem:normal-sectors`), bridge weights. -/
  sectors : Lemma43iStatement G
  /-- Lemma 4.3(ii) (`lem:normal-sectors`), additivity. -/
  winding : Lemma43iiStatement G
end SFLean.Normal
