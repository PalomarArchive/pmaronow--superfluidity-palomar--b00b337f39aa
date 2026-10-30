module

public import SFLean.W.CMM.TorusAdapters
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CMM


set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Contrib

theorem P_W_CMM_SectorFKDictionaryStatement_to_torus
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement) (h : SFLean.Full.Contrib.UFK.P_Contrib_CMM_SectorFKDictionaryStatement) :
    _root_.SFLean.Full.Contrib.AMM.SectorFKDictionaryStatement := by
  intro _ a ha
  exact h hFK a.pathJob ha.2.2

end SFLean.Full.W.UFK
