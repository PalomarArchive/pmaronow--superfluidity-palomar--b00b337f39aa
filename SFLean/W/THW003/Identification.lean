module

public import SFLean.W.THW003.Smooth
public import SFLean.Full.Thermal.Energy.AnalyticLeaves

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.THW003

open SFLean.Full.Thermal.Energy

theorem jetTransport_formDomain (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    jetTransport j L '' formDomain (.torus L) r j univ false =
      OAI.HardSphere.dirichletDomain j L r := by
  change jetTransport j L '' closure (smoothCore (.torus L) r j univ false) =
    closure (Set.range (OAI.HardSphere.SmoothTest.jet (N := j) (L := L) (a := r)))
  exact ((jetTransport j L).toHomeomorph.image_closure _).trans
    (congrArg closure (jetTransport_smoothCore j L r))

theorem TorusJetIdentificationStatement_holds :
    SFLean.Full.Thermal.Energy.TorusJetIdentificationStatement := by
  intro L r j
  refine ⟨scalarTransport j L, jetTransport j L, ?_, ?_⟩
  · intro u
    exact ⟨jetTransport_scalar j L u, jetTransport_energy j L u⟩
  · intro u
    rw [← jetTransport_formDomain j L r]
    constructor
    · intro hu
      exact ⟨u, hu, rfl⟩
    · rintro ⟨v, hv, he⟩
      exact (jetTransport j L).injective he ▸ hv

end SFLean.Full.W.THW003
