module

public import SFLean.Full.Torus.Targets
public import SFLean.Full.Response.Challenge
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LTX079

open SFLean.Full.Defs.Paths

theorem pollockCeperley_of_response
    (hpc : SFLean.Full.Response.PollockCeperleyStatement) :
    SFLean.Full.Torus.PollockCeperleyStatement := by
  intro N L a T hN hL ha hT hcfg hL' hT'
  have hallowed : (SFLean.Full.Operators.torusAllowed N ⟨L, hL'⟩ a).Nonempty := by
    obtain ⟨_, X, hX⟩ := hcfg
    exact ⟨X, hX⟩
  obtain ⟨_, _, hC, hLp, _, hEq, hlo, hhi⟩ :=
    hpc N hN ⟨L, hL'⟩ a ⟨T, hT'⟩ ha hallowed
  have hfree : SFLean.Full.Torus.physicalFreeEnergy N L a T =
      SFLean.Full.Operators.torusFreeEnergy N ⟨L, hL'⟩ a ⟨T, hT'⟩ := by
    funext θ
    simp [SFLean.Full.Torus.physicalFreeEnergy, hL, hT]
  have hresponse : SFLean.Full.Torus.response N L a T =
      SFLean.Full.Operators.superfluidFraction N hN ⟨L, hL'⟩ a ⟨T, hT'⟩ := by
    simp [SFLean.Full.Torus.response, hN, hL, hT]
  refine ⟨hfree.symm ▸ hC, hLp, ?_, hresponse.symm ▸ hlo, hresponse.symm ▸ hhi⟩
  rw [hresponse, hEq]
  change L ^ 2 * SFLean.Full.Response.windingVariance N ⟨L, hL'⟩ a ⟨T, hT'⟩ /
    (2 * T⁻¹ * N) = T * L ^ 2 / (2 * N) *
      SFLean.Full.Response.windingVariance N ⟨L, hL'⟩ a ⟨T, hT'⟩
  field_simp

end SFLean.Full.W.LTX079
