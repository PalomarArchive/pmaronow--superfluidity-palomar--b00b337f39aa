module

public import SFLean.W.CMM08.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM08_Energy

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CMM08


open MeasureTheory Set
open scoped ENNReal BigOperators Topology

open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

theorem P_W_CMM08_SectorFKDictionaryStatement_of_residuals
    (hEuclidean : SFLean.Full.Contrib.UFK.P_Contrib_CMM08_EuclideanSectorEnergyTransportStatement)
    (hPeriodic : SFLean.Full.Contrib.UFK.P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM_SectorFKDictionaryStatement := by
  intro h a ha D hD u hu σ
  apply _root_.SFLean.Full.W.CMM08.sector_heat_of_energy a ha D hD σ ?_ u hu
  cases hg : a.q.geometry with
  | torus L => exact hPeriodic h.2 a ha L hg σ
  | container U => exact hEuclidean h.1 a ha U hg σ

end SFLean.Full.W.UFK
