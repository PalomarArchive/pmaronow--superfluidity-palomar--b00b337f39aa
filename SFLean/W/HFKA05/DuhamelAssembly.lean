module

public import SFLean.Full.Contrib.HFKA05.Duhamel
public import SFLean.W.HFKA05.Assembly

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05

theorem EuclideanFirstVariationStatement_of_duhamel (hd : EuclideanDuhamelStatement) :
    EuclideanFirstVariationStatement := by
  intro ι _ _ κ hκ G hG V hV M hM hbound P₀ P hp₀ he₀ hp he g
  let B := compressedPotential (euclideanLaw ι) V hV M hbound (euclideanFormDomain ι G)
  have hD := hd ι κ hκ G hG V hV M hM hbound P₀ P hp₀ he₀ hp he g
  have ht := firstVariation_of_duhamel he₀ he hM B g
    (fun t ht => (hD t ht).1) (fun t ht => (hD t ht).2)
  simpa only [B, compressedPotential_quadratic] using ht

/-- The main reduction with a concrete ordered-insertion identity as the second
remaining task. The form-domain and energy clauses are consequences. -/
theorem EuclideanPotentialPerturbationStatement_of_duhamel
    (hevolution : EuclideanWeightedEvolutionStatement) (hd : EuclideanDuhamelStatement) :
    SFLean.Full.Contrib.HFKA.EuclideanPotentialPerturbationStatement :=
  EuclideanPotentialPerturbationStatement_of_residuals hevolution
    (EuclideanFirstVariationStatement_of_duhamel hd)

end SFLean.Full.W.HFKA05
