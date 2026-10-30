module

public import SFLean.W.CFIX01.Equilibrium
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFIX_Model

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFIX01


set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Thermal.Energy

attribute [local irreducible] boseKernelMass

theorem P_W_CFIX01_EquilibriumDictionaryStatementV3_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_CFIX_EquilibriumDictionaryStatementV3 := by
  intro hlaw _hjet _hfk q hq hp d hd
  have hdiag := _root_.SFLean.Full.W.CFIX01.native_density_eq_diagonal hlaw q hq hp d hd.1 hd.2.2.2.2
  have hZ := _root_.SFLean.Full.W.CCAL55.partition_eq_pathPartition hlaw q hq hp d hd.1 hd.2.2.2.2 hdiag
  rw [_root_.SFLean.Full.W.CCAL55.equilibrium_eq_normalizedHeat q hp d hd, _root_.MeasureTheory.withDensity_congr_ae hdiag]
  rw [_root_.MeasureTheory.Measure.map_smul _ (_root_.SFLean.Full.W.CCAL55.configuration_preserving hlaw q).measurable.aemeasurable,
    _root_.SFLean.Full.W.CCAL55.map_withDensity_configuration hlaw q _ (_root_.SFLean.Full.W.CCAL55.diagonal_measurable q hq), hZ]
  exact (_root_.SFLean.Full.W.CCAL55.containerBose_map_start q.N (_root_.SFLean.Full.Contrib.SUPC.length q) (q.alpha / _root_.SFLean.Full.Contrib.SUPC.density q)
    q.shape hq.1 (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T)).symm

end SFLean.Full.W.UFK
