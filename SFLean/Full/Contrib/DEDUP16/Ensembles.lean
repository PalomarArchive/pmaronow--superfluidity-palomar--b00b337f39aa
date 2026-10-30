module

public import SFLean.Full.Contrib.DEDUP.Spatial
public import SFLean.W.THX006.Covariance

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.Contrib.DEDUP16

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THX006

/-- Form-valued inside slices realizing the prescribed scalar marginal spectrum. -/
def InsideEnsembleStatement : Prop :=
  ∀ p : Parameters, geometryValid p.geometry →
    ∀ J O m (σ : State p.geometry J) l,
    IsOpen O → masksValid p.geometry O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l →
    ∀ j : Fin (J+1), 0 < l.weight j → densityState (l.inside j) →
      ∃ v : ℕ × Config (J-j.val) → Jet p.geometry j.val,
        MemLp v 2 (Measure.count.prod (configLaw p.geometry (J-j.val))) ∧
        (∀ᵐ z ∂Measure.count.prod (configLaw p.geometry (J-j.val)),
          v z ∈ formDomain p.geometry (radius p) j.val O true) ∧
        ∀ n, 0 < (l.inside j).weight n →
          covariance (Measure.count.prod (configLaw p.geometry (J-j.val)))
            (fun z => (v z).1) ((l.inside j).vector n).1 =
              ((l.inside j).weight n : ℂ) • ((l.inside j).vector n).1

/-- Form-valued outside slices realizing the prescribed scalar marginal spectrum. -/
def OutsideEnsembleStatement : Prop :=
  ∀ p : Parameters, geometryValid p.geometry →
    ∀ J O m (σ : State p.geometry J) l,
    IsOpen O → masksValid p.geometry O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l →
    ∀ j : Fin (J+1), 0 < l.weight j → densityState (l.outside j) →
      ∃ v : ℕ × Config j.val → Jet p.geometry (J-j.val),
        MemLp v 2 (Measure.count.prod (configLaw p.geometry j.val)) ∧
        (∀ᵐ z ∂Measure.count.prod (configLaw p.geometry j.val),
          v z ∈ formDomain p.geometry (radius p) (J-j.val) univ true) ∧
        ∀ n, 0 < (l.outside j).weight n →
          covariance (Measure.count.prod (configLaw p.geometry j.val))
            (fun z => (v z).1) ((l.outside j).vector n).1 =
              ((l.outside j).weight n : ℂ) • ((l.outside j).vector n).1

end SFLean.Full.Contrib.DEDUP16
