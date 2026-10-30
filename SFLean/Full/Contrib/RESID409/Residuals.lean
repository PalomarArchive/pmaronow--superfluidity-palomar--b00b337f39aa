module

public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.RESID409
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

/-- The quotient projection is locally a homeomorphism. -/
def LabelledLocalChartStatement : Prop :=
  ∀ q : SUPT.Job,
    let R := SUPT.torusCharts (SUPT.length q)
    IsLocalHomeomorph R.project

/-- Points with the same quotient image differ by a deck isometry. -/
def LabelledDeckIsometryStatement : Prop :=
  ∀ q : SUPT.Job,
    let R := SUPT.torusCharts (SUPT.length q)
    ∀ u v, R.project u = R.project v → ∃ e : Fix2.SAND.FlatSpace 3 ≃ᵢ Fix2.SAND.FlatSpace 3,
      e u = v ∧ ∀ z, R.project (e z) = R.project z

/-- The zero-field compact-smooth-core form has a regular spectral realization. -/
def LabelledDirichletStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) → ∀ J, 0 < J → J ≤ q.N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∃ D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J),
      Fix2.SAND.DirichletLinked (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q)) 3 D

end SFLean.Full.Contrib.RESID409
