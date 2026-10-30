module

public import SFLean.Full.Contrib.AFD.Localization
public import SFLean.W.THX006.Covariance

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.Contrib.AFD26

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THX006

/-- Square-integrable form slices realizing the positive inside marginal spectrum. -/
def InsideEnsembleStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l,
    IsOpen O → masksValid (AFD.energy q).geometry O m →
    stateValid (radius (AFD.energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l →
    ∀ j : Fin (J+1), 0 < l.weight j → densityState (l.inside j) →
      ∃ v : ℕ × Config (J-j.val) → Jet (AFD.energy q).geometry j.val,
        MemLp v 2 (Measure.count.prod (configLaw (AFD.energy q).geometry (J-j.val))) ∧
        (∀ᵐ z ∂Measure.count.prod (configLaw (AFD.energy q).geometry (J-j.val)),
          v z ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) j.val O true) ∧
        ∀ n, 0 < (l.inside j).weight n →
          covariance (Measure.count.prod (configLaw (AFD.energy q).geometry (J-j.val)))
            (fun z => (v z).1) ((l.inside j).vector n).1 =
              ((l.inside j).weight n : ℂ) • ((l.inside j).vector n).1

/-- Square-integrable form slices realizing the positive outside marginal spectrum. -/
def OutsideEnsembleStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l,
    IsOpen O → masksValid (AFD.energy q).geometry O m →
    stateValid (radius (AFD.energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l →
    ∀ j : Fin (J+1), 0 < l.weight j → densityState (l.outside j) →
      ∃ v : ℕ × Config j.val → Jet (AFD.energy q).geometry (J-j.val),
        MemLp v 2 (Measure.count.prod (configLaw (AFD.energy q).geometry j.val)) ∧
        (∀ᵐ z ∂Measure.count.prod (configLaw (AFD.energy q).geometry j.val),
          v z ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q))
            (J-j.val) univ true) ∧
        ∀ n, 0 < (l.outside j).weight n →
          covariance (Measure.count.prod (configLaw (AFD.energy q).geometry j.val))
            (fun z => (v z).1) ((l.outside j).vector n).1 =
              ((l.outside j).weight n : ℂ) • ((l.outside j).vector n).1

end SFLean.Full.Contrib.AFD26
