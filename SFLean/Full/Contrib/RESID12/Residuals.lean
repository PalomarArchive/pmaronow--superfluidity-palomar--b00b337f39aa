module

public import SFLean.Full.Contrib.AFD27.Readout
public import SFLean.W.RESID12.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID12
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.RESID12 SFLean.Full.W.AFD27 SFLean.Full.W.THW071

/-- The actual product-rule sector jets have form-domain slices in both groups. -/
def SlicedColorFormStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J i (hi : i ≤ J) O m (hm : masksValid (AFD.energy q).geometry O m)
      (u : Jet (AFD.energy q).geometry J),
    u ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) J univ true →
      (∀ᵐ Y ∂configLaw (AFD.energy q).geometry (J-i),
        coordinateJet (leftCoordinates hi) (leftDirection hi)
          (colorJet hm (firstLabels J i) u) Y ∈
            formDomain (AFD.energy q).geometry (radius (AFD.energy q)) i univ true) ∧
      (∀ᵐ X ∂configLaw (AFD.energy q).geometry i,
        coordinateJet (rightCoordinates hi) (rightDirection hi)
          (colorJet hm (firstLabels J i) u) X ∈
            formDomain (AFD.energy q).geometry (radius (AFD.energy q)) (J-i) univ true)

/-- The prescribed scalar partial kernels give the covariance of their slices. -/
def ColorMarginalCovarianceStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l
      (hm : masksValid (AFD.energy q).geometry O m),
    stateValid (radius (AFD.energy q)) univ σ →
    localizationRelation σ m l → localizationValid (AFD.energy q) O l →
    ∀ j : Fin (J+1), 0 < l.weight j →
      let hi := Nat.le_of_lt_succ j.isLt
      let w := fun n => ((Nat.choose J j.val : ℝ) / l.weight j) * σ.weight n
      let v := fun n => colorJet hm (firstLabels J j.val) (σ.vector n)
      (∀ f h : Scalar (AFD.energy q).geometry j.val,
        statePair (l.inside j) f h =
          ∫ z, inner ℂ f (coordinateEnsemble (leftCoordinates hi) (leftDirection hi) w v z).1 *
            inner ℂ (coordinateEnsemble (leftCoordinates hi) (leftDirection hi) w v z).1 h
            ∂Measure.count.prod (configLaw (AFD.energy q).geometry (J-j.val))) ∧
      (∀ f h : Scalar (AFD.energy q).geometry (J-j.val),
        statePair (l.outside j) f h =
          ∫ z, inner ℂ f (coordinateEnsemble (rightCoordinates hi) (rightDirection hi) w v z).1 *
            inner ℂ (coordinateEnsemble (rightCoordinates hi) (rightDirection hi) w v z).1 h
            ∂Measure.count.prod (configLaw (AFD.energy q).geometry j.val))

end SFLean.Full.Contrib.RESID12
