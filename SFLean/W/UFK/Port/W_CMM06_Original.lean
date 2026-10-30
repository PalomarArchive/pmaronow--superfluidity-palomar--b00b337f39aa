module

public import SFLean.W.CMM06.Original
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict
public import SFLean.W.UFK.Port.W_CMM06_ContainerHeat

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CMM06


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich

theorem P_W_CMM06_OriginalSpectrumStatement_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM_OriginalSpectrumStatement := by
  intro hFK a ha
  suffices h : ∀ g, (_root_.SFLean.Full.W.CMM06.withGeometry a g).Valid →
      ∃ (I : Type) (_ : _root_.Countable I) (K : _root_.SFLean.Full.Thermal.Sandwich.Hamiltonian (_root_.SFLean.Full.Contrib.CMM.Original (_root_.SFLean.Full.W.CMM06.withGeometry a g)) I),
        _root_.SFLean.Full.Contrib.CMM.OriginalHeatLinked (_root_.SFLean.Full.W.CMM06.withGeometry a g) K by
    exact (_root_.SFLean.Full.W.CMM06.withGeometry_self a) ▸
      h a.q.geometry ((_root_.SFLean.Full.W.CMM06.withGeometry_self a).symm ▸ ha)
  intro g hg
  cases g with
  | torus L =>
    exact ⟨ℕ, _root_.inferInstance, _root_.SFLean.Full.W.CMM06.Torus.originalHamiltonian a L hg,
      _root_.SFLean.Full.W.CMM06.Torus.originalHeatLinked a L hg⟩
  | container U =>
    exact ⟨ℕ, _root_.inferInstance, _root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U hg,
      SFLean.Full.W.UFK.P_W_CMM06_Container_originalHeatLinked hFK a U hg⟩

end SFLean.Full.W.UFK
