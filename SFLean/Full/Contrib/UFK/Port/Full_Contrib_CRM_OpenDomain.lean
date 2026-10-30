module

public import SFLean.Full.Contrib.CRM.OpenDomain
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CRM


open MeasureTheory Set
open scoped ENNReal BigOperators Topology
open SFLean.Full.Thermal.Energy

/-- Transport the supplied scalar semigroup along the two concrete dictionaries. -/
def P_Contrib_CRM_LabelledFKTransportStatement : Prop :=
  _root_.SFLean.Full.Contrib.CRM.FlatLawStatement → _root_.SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement → _root_.SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement →
    _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement → SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement

theorem P_Contrib_CRM_labelledFK_of_leaves (hflat : _root_.SFLean.Full.Contrib.CRM.FlatLawStatement) (hjet : _root_.SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement)
    (hbridge : _root_.SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement) (hbounds : _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement)
    (htransport : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKTransportStatement) : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement :=
  htransport hflat hjet hbridge hbounds

end SFLean.Full.Contrib.UFK
