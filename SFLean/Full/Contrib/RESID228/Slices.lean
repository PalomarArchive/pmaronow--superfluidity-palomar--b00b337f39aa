module

public import SFLean.Full.Contrib.RESID2.ContainerColor
public import SFLean.W.RESID12.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.RESID12 SFLean.Full.W.AFD27 SFLean.Full.W.THW071

/-- Pure product-rule slices retain physical walls and same-color exclusions. -/
def ContainerSlicedColorFormStatement : Prop :=
  ∀ p : Parameters, parametersValid p → (∃ U : Set Point, p.geometry = .container U) →
    ∀ J i (hi : i ≤ J) O m (hm : masksValid p.geometry O m) (u : Jet p.geometry J),
    u ∈ formDomain p.geometry (radius p) J univ true →
      (∀ᵐ Y ∂configLaw p.geometry (J-i),
        coordinateJet (leftCoordinates hi) (leftDirection hi)
          (colorJet hm (firstLabels J i) u) Y ∈
            formDomain p.geometry (radius p) i univ true) ∧
      (∀ᵐ X ∂configLaw p.geometry i,
        coordinateJet (rightCoordinates hi) (rightDirection hi)
          (colorJet hm (firstLabels J i) u) X ∈
            formDomain p.geometry (radius p) (J-i) univ true)

end SFLean.Full.Contrib.RESID228
