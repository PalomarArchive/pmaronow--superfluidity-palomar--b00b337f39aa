module

public import SFLean.Full.Contrib.CMM.Model
public import SFLean.W.F2SAN007.ColorBounds

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CMM

/-- The native container charts realize arbitrary open physical and auxiliary domains. -/
def ContainerGeometryStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ U, a.q.geometry = .container U →
    Fix2.SAND.GeometricRealization a.geometry (Fix2.SAND.pathCharts a)

/-- The finite color bounds use the given neighborhoods, with their own boundaries. -/
def ContainerColorBoundsStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ U, a.q.geometry = .container U →
    Thermal.Sandwich.ColorBounds a.geometry

end SFLean.Full.Contrib.CMM
