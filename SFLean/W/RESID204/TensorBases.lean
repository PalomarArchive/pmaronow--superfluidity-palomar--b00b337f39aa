module

public import SFLean.W.RESID204.OneParticle
public import SFLean.W.RESID204.Vacuum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID204
open Thermal.Energy Contrib.ACAL21

theorem TensorBasesStatement_holds : SFLean.Full.Contrib.ACAL21.TensorBasesStatement := by
  intro g hg n
  obtain ⟨one⟩ := oneParticleBasis_exists g hg
  obtain ⟨middle⟩ := middleBasis_exists g one n
  let c := configProductBasis middle one
  let left := reindexBasis c (Equiv.prodComm _ _)
  refine ⟨one, middle, left, configProductBasis left one, ?_,
    configProductBasis_rule left one⟩
  intro q
  have h := configProductBasis_rule middle one q
  simpa only [left, c, reindexBasis_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_swap] using h

end SFLean.Full.W.RESID204
