module

public import SFLean.W.UFK.EuclideanFieldEvolution
public import SFLean.W.UFK.PeriodicFieldEvolution
public import SFLean.W.HFKA05.DuhamelAssembly

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA05

theorem EuclideanDuhamelStatement_of_insertion (h : EuclideanFieldInsertionStatement) :
    EuclideanDuhamelStatement := by
  intro ι _ _ κ hκ G hG V hV M hM hb P₀ P hp₀ he₀ hp he
  dsimp only
  intro g t ht
  exact ⟨duhamelAverage_integrable he₀ he _ g t ht,
    h ι κ hκ G hG V hV M hM hb P₀ P hp₀ he₀ hp he g t ht⟩

theorem EuclideanPotentialPerturbationStatement_of_leaves
    (hp : EuclideanFieldPairingStatement) (ha : EuclideanFieldCompositionStatement)
    (hc : EuclideanFieldContinuityStatement) (hs : EuclideanFieldSymmetryStatement)
    (hn : EuclideanFieldGrowthStatement) (hi : EuclideanFieldInsertionStatement) :
    Contrib.HFKA.EuclideanPotentialPerturbationStatement :=
  HFKA05.EuclideanPotentialPerturbationStatement_of_duhamel
    (EuclideanField_of_leaves hp ha hc hs hn) (EuclideanDuhamelStatement_of_insertion hi)

theorem PeriodicPotentialPerturbationStatement_of_leaves
    (hp : PeriodicFieldPairingStatement) (ha : PeriodicFieldCompositionStatement)
    (hc : PeriodicFieldContinuityStatement) (hs : PeriodicFieldSymmetryStatement)
    (hn : PeriodicFieldGrowthStatement) (hi : PeriodicFieldInsertionStatement) :
    Contrib.HFKA.PeriodicPotentialPerturbationStatement := by
  intro ι _ _ L κ hκ G hG hzero V hV M hM hb
  obtain ⟨P, hpair, hP, _⟩ :=
    PeriodicField_of_leaves hp ha hc hs hn ι L κ hκ G hG hzero V hV M hM hb
  have he := HFKA05.kernelEnergy_of_firstVariation (periodicLaw ι L) (periodicFormDomain ι L G)
    (scalarForm (periodicLaw ι L) κ (fun _ => 0))
    (periodicKernel ι L κ G (fun _ => 0)) (periodicKernel ι L κ G V) M
    (fun f => ∫ x, V x * ‖f x‖^2 ∂periodicLaw ι L) hzero P hpair hP (by
      intro P₀ hp₀ hP₀ g
      let B := HFKA05.compressedPotential (periodicLaw ι L) V hV M hb (periodicFormDomain ι L G)
      have hv := HFKA05.firstVariation_of_duhamel hP₀ hP hM B g
        (fun t ht => duhamelAverage_integrable hP₀ hP B g t ht)
        (fun t ht => hi ι L κ hκ G hG V hV M hM hb P₀ P hp₀ hP₀ hpair hP g t ht)
      simpa only [B, HFKA05.compressedPotential_quadratic] using hv)
  convert he using 1
  funext u
  simp [scalarForm]

end SFLean.Full.W.UFK
