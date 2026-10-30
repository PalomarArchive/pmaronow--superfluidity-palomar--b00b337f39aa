module

public import SFLean.Imports.Skeleton.AppB

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

/-- Section B.1, items 4–8 (`sec:temp-window`): the test base precedes H1,
the time cutoff precedes every smaller time, the fixed logarithmic tilt precedes
the density threshold. Items 1–3 and 9 use the definitions and numerical K1 = 100.
This is the order assertion; the six individual test bounds are not part of it. -/
def AppendixBOrderStatement (W : World) : Prop :=
  ∀ sc : Spatial, SpatialAdmissible W sc →
    ∀ p1 : ℝ, 0 < p1 → p1 < 1 →
      ∃ ptest ∈ Set.Ioo (0 : ℝ) 1, 6 * ptest ^ (1 / 6 : ℝ) ≤ p1 ∧
      ∃ H1 : ℝ, ∃ tbar ∈ Set.Ioc (0 : ℝ) 1,
        ∀ t ∈ Set.Ioc (0 : ℝ) tbar,
          let tilt := log (2 / ptest)
          0 < tilt ∧ ∃ D0 : ℝ, ∀ q : ScaledParams,
            q.t = t → 100 ≤ q.K → D0 ≤ q.D .torus →
            ThermalWindow sc .torus q kappaT →
            (W.slab sc .torus q).JointBound (W.slab sc .torus q).Ppur H1 p1

end SFLean.Skeleton
