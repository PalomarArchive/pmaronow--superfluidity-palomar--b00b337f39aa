module

public import SFLean.W.HFKA01.WholeSpaceCutoff
public import SFLean.W.HFKA01.MultiplierLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

theorem smooth_free_jet_closure (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f)
    (hm : MemLp f 2 (euclideanLaw ι))
    (hd : ∀ p, MemLp (euclideanDerivative ι f p) 2 (euclideanLaw ι)) :
    makeJet (hm.toLp f) (fun p => (hd p).toLp (euclideanDerivative ι f p)) ∈
      euclideanFormDomain ι Set.univ := by
  obtain ⟨χ, M, hc, hb, ht, hM, hdχ⟩ := exists_free_cutoffs ι
  let u : Jet ι :=
    makeJet (hm.toLp f) (fun p => (hd p).toLp (euclideanDerivative ι f p))
  have hcore (n : ℕ) : (χ n).onJet u ∈ euclideanSmoothJets ι Set.univ := by
    have hfm : MemLp ((χ n).toFun * f) 2 (euclideanLaw ι) := (χ n).bounded.mul hm
    have hdm := multiplier_product_memLp (χ n) f hf hm hd
    exact ⟨(χ n).toFun * f, (χ n).smooth.mul hf, (hc n).mul_right,
      subset_univ _, hfm, hdm, multiplier_jet (χ n) f hf hm hd hfm hdm⟩
  exact isClosed_closure.mem_of_tendsto
    (jet_multiplier_tendsto χ M hM hb ht hdχ u)
    (Eventually.of_forall fun n => subset_closure (hcore n))

end SFLean.Full.W.HFKA01
