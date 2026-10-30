module

public import SFLean.W.HFKA05.EnergyTransfer

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05

/-- Reduction to construction of the actual weighted evolution and its scalar
first variation. Both premises are separate remaining proof tasks. -/
theorem EuclideanPotentialPerturbationStatement_of_residuals
    (hevolution : EuclideanWeightedEvolutionStatement)
    (hvariation : EuclideanFirstVariationStatement) :
    SFLean.Full.Contrib.HFKA.EuclideanPotentialPerturbationStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound
  obtain ⟨P, hpair, hP⟩ := hevolution ι κ hκ G hG hzero V hV M hM hbound
  have ht := kernelEnergy_of_firstVariation (euclideanLaw ι) (euclideanFormDomain ι G)
    (scalarForm (euclideanLaw ι) κ (fun _ => 0))
    (euclideanKernel ι κ G (fun _ => 0)) (euclideanKernel ι κ G V) M
    (fun f => ∫ x, V x * ‖f x‖^2 ∂euclideanLaw ι) hzero P hpair hP
    (fun P₀ hp₀ he₀ => hvariation ι κ hκ G hG V hV M hM hbound P₀ P hp₀ he₀ hpair hP)
  convert ht using 1
  funext u
  simp [scalarForm]

end SFLean.Full.W.HFKA05
