module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves
public import SFLean.W.HFKA.BridgeWeights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.UFK12S
open BHYP Defs.Paths

def euclideanBridgeMeasure (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (t : Duration) (x y : Euclidean ι) :
    Measure C(Time, Euclidean ι) :=
  ENNReal.ofReal (gaussianDensity ι κ t x y) •
    (bridgeNoiseLaw ι).map (W.HFKA.euclideanBridgePath ι κ t x y)

def splitPath {X : Type*} [TopologicalSpace X] (s t : Duration)
    (p : C(Time, X)) : C(Time, X) × C(Time, X) :=
  (⟨fun u => p (prefixTime s t u), by unfold prefixTime; fun_prop⟩,
    ⟨fun u => p (suffixTime s t u), by unfold suffixTime; fun_prop⟩)

/-- Disintegration of the free, unnormalized bridge into its two time pieces. -/
def EuclideanBridgeDisintegrationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ (s t : Duration) (x z : Euclidean ι),
      (euclideanBridgeMeasure ι κ (addDuration s t) x z).map (splitPath s t) =
        (euclideanLaw ι).bind (fun y =>
          (euclideanBridgeMeasure ι κ s x y).prod (euclideanBridgeMeasure ι κ t y z))

end SFLean.Full.Contrib.UFK12S
