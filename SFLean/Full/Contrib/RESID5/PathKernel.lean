module

public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID5.Path
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

/-- The killed native bridge agrees with the quotient bridge on the cell, for allowed endpoints. This statement concerns kernels only, with no test functions. -/
def TorusKilledKernelDictionaryStatement : Prop :=
  ∀ (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ),
    Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∀ᵐ XY : Config J × Config J ∂(configLaw (energy q).geometry J).prod
        (configLaw (energy q).geometry J),
      OAI.HardSphere.project J (SUPT.length q) XY.1 ∈
             Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) ∧
           OAI.HardSphere.project J (SUPT.length q) XY.2 ∈
             Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) →
      labelledKernel q J W XY.1 XY.2 =
          ((SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
            (labelledPotential q J W) (halfTime q)
            (OAI.HardSphere.project J (SUPT.length q) XY.1)
            (OAI.HardSphere.project J (SUPT.length q) XY.2)).toReal : ℂ)

end SFLean.Full.Contrib.RESID5.Path
