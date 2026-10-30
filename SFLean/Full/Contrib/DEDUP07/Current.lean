module

public import SFLean.Full.Contrib.DEDUP.Insertion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.DEDUP07
open SFLean.Full.Thermal.Energy

/-- A real conditional insertion orbital carries zero momentum in the new coordinate. -/
def InsertionCurrentStatement : Prop :=
  ∀ g, geometryValid g → ∀ r w n (u : Jet g n) (v : Jet g (n+1)),
    0 < r → orbitalValid g w →
    u ∈ formDomain g r n univ false → v ∈ formDomain g r (n+1) univ false →
    insertionRelation r w u v →
    ∀ c : Fin 3, (inner ℂ (v.2 (0,c)) v.1).im = 0

end SFLean.Full.Contrib.DEDUP07
