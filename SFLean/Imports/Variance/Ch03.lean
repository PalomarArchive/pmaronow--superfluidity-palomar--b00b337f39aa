module

public import SFLean.Statements.Variance.OneSlab

@[expose] public section

/-!
# Imported Chapter 3 interface
Source: Proposition 3.17 (`prop:id-slabs`), `03-identities.tex:487–511`.
Only the abstract consequences consumed by Chapter 5 are encoded. In particular the heat-kernel
formulas, path spaces, vector winding and Stratonovich area constructions are outside this target.
These predicates are assumptions about supplied data, never asserted for arbitrary data.
-/
namespace SFLean.Variance
open MeasureTheory

/-- Proposition 3.17 (`prop:id-slabs`), selected abstract consequences (2)–(5).
Reading: this is an interface, not a transcription of the Brownian kernel formulas.
The caller supplies the concrete Bose data and discharges this proposition for those data. -/
def PropIdSlabsStatement
    {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] {n : ℕ}
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) : Prop := OneSlabInputs A

end SFLean.Variance
