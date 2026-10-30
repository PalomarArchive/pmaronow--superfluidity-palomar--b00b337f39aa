module

public import SFLean.W.FKW1.WholeSpaceCutoff
public import SFLean.W.FKW1.MultiplierLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.FKW1

open SFLean.Full.W.CC01.CFK SFLean.Full.Contrib.FKW1

theorem SmoothFreeJetClosureStatement_holds : SmoothFreeJetClosureStatement := by
  intro N f hf hi hm hd
  obtain ⟨χ, M, hc, hb, ht, hM, hdχ⟩ := exists_free_cutoffs N
  let u : ContainerJet N :=
    makeJet (hm.toLp f) (fun p => (hd p).toLp (ambientDerivative N f p))
  have hcore (n : ℕ) : (χ n).onJet u ∈ containerSmoothJets N Set.univ (-1) := by
    have hfm : MemLp ((χ n).toFun * f) 2 (ambientLaw N) := (χ n).bounded.mul hm
    have hdm := multiplier_product_memLp (χ n) f hf hm hd
    refine ⟨(χ n).toFun * f, (χ n).smooth.mul hf, (hc n).mul_right, ?_, ?_,
      hfm, hdm, multiplier_jet (χ n) f hf hm hd hfm hdm⟩
    · rw [free_allowed_eq_univ]
      exact subset_univ _
    · intro σ X
      simp only [Pi.mul_apply, (χ n).symmetric σ X, hi σ X]
  exact isClosed_closure.mem_of_tendsto
    (jet_multiplier_tendsto χ M hM hb ht hdχ u)
    (Eventually.of_forall fun n => subset_closure (hcore n))

end SFLean.Full.W.FKW1
