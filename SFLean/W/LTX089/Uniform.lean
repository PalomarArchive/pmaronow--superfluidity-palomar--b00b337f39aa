module

public import SFLean.Full.Torus.UpstreamContracts
public import SFLean.Full.Challenge.CorrespondenceSCStiffnessPaths

@[expose] public section

noncomputable section

open Set

namespace SFLean.Full.W.LTX089

theorem temperature_threshold_eq (α0 a ρ : ℝ) :
    SFLean.Full.Challenge.Stiffness.temperatureThreshold α0 a ρ =
      SFLean.Full.Torus.Tstar α0 a ρ := by
  unfold SFLean.Full.Challenge.Stiffness.temperatureThreshold
    SFLean.Full.Challenge.Stiffness.densityScale SFLean.Full.Torus.Tstar
    SFLean.Skeleton.Tstar SFLean.Skeleton.Drho SFLean.Skeleton.kappaT
  ring

theorem response_eq_fluid (N : ℕ) (hN : 0 < N)
    (L : SFLean.Full.Defs.Paths.Length) (a : ℝ)
    (T : SFLean.Full.Operators.Temperature) :
    SFLean.Full.Torus.response N L.val a T.val =
      SFLean.Full.Challenge.Stiffness.fluid N L a T := by
  unfold SFLean.Full.Torus.response
  rw [dite_eq_left ⟨hN, L.property, T.property⟩]
  rfl

theorem PublicUniformBridgeStatement_holds :
    SFLean.Full.Torus.PublicUniformBridgeStatement := by
  intro hmeaning α0 c₀ c₁ huniform a ρ1 ρ2 ha hρ1 hρ12 hdilute
  obtain ⟨L0, hL0, hbound⟩ := huniform a ρ1 ρ2 ha hρ1 hρ12 hdilute
  refine ⟨L0, hL0, ?_⟩
  intro L hL N hN ρL hρlo hρhi T hT
  have hTs : T.val ≤ SFLean.Full.Torus.Tstar α0 a (SFLean.Full.Torus.density N L.val) := by
    rw [← temperature_threshold_eq]
    exact hT
  obtain ⟨hcfg, hresponse⟩ :=
    hbound L.val hL N ⟨hρlo, hρhi⟩ T.val T.property hTs
  refine ⟨hmeaning N L a T hN ha hcfg, ?_⟩
  rw [response_eq_fluid N hN L a T] at hresponse
  exact hresponse

end SFLean.Full.W.LTX089
