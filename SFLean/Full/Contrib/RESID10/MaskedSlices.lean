module

public import SFLean.Full.Contrib.AFD26.Ensembles

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID10

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- A bound for pure masked slices, before state weights and normalization. -/
def InsideMaskSliceStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m, IsOpen O → masksValid (AFD.energy q).geometry O m →
    ∀ j : Fin (J+1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Jet (AFD.energy q).geometry J,
        u ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) J univ true →
        ∃ v : Config (J-j.val) → Jet (AFD.energy q).geometry j.val,
          StronglyMeasurable v ∧
          MemLp v 2 (configLaw (AFD.energy q).geometry (J-j.val)) ∧
          (∀ᵐ Z ∂configLaw (AFD.energy q).geometry (J-j.val),
            v Z ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) j.val O true) ∧
          (∀ᵐ Z ∂configLaw (AFD.energy q).geometry (J-j.val),
            ∀ᵐ X ∂configLaw (AFD.energy q).geometry j.val,
              (v Z).1 X =
                (sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) X Z) : ℂ) *
                  u.1 (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)) ∧
          (∫ Z, ‖v Z‖ ^ 2 ∂configLaw (AFD.energy q).geometry (J-j.val)) ≤
            C * (‖u.1‖ ^ 2 + kinetic u)

end SFLean.Full.Contrib.RESID10
