module

public import SFLean.W.CMM06.TorusHeat
public import SFLean.W.CMM06.ContainerHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.CMM06
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich

theorem OriginalSpectrumStatement_holds :
    SFLean.Full.Contrib.CMM.OriginalSpectrumStatement := by
  intro hFK a ha
  suffices h : ∀ g, (withGeometry a g).Valid →
      ∃ (I : Type) (_ : Countable I) (K : Hamiltonian (Original (withGeometry a g)) I),
        OriginalHeatLinked (withGeometry a g) K by
    exact (withGeometry_self a) ▸
      h a.q.geometry ((withGeometry_self a).symm ▸ ha)
  intro g hg
  cases g with
  | torus L =>
    exact ⟨ℕ, inferInstance, Torus.originalHamiltonian a L hg,
      Torus.originalHeatLinked a L hg⟩
  | container U =>
    exact ⟨ℕ, inferInstance, Container.originalHamiltonian a U hg,
      Container.originalHeatLinked hFK a U hg⟩

end SFLean.Full.W.CMM06
