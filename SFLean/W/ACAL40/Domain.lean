module

public import SFLean.W.ACAL40.Limits
public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace SFLean.Full.W.ACAL40
open Thermal.Energy Thermal.Spatial
open SFLean.Full.W.THW076

theorem expOnJet_mem_formDomain {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {boson : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    {u : Jet g j} (hu : u ∈ formDomain g r j O boson) :
    expOnJet hG u ∈ formDomain g r j O boson := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  apply (formDomain_closed g r j O boson).mem_of_tendsto (expOnJet_tendsto hG u)
  exact Eventually.of_forall fun n => expOnJet_mem_domain_of_smooth
    (smoothApproximation_valid hG n) (smoothApproximation_smooth hK.continuous n) hu

theorem MultiplierDomainStatement_holds :
    SFLean.Full.Contrib.ACAL.MultiplierDomainStatement := by
  intro p _ G hG u hu
  exact expOnJet_mem_formDomain hG hu

end SFLean.Full.W.ACAL40
