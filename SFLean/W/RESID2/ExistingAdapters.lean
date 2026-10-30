module

public import SFLean.W.ACAL17.OneParticleHeat
public import SFLean.W.ACAL39.Reduction
public import SFLean.W.DEDUP02.Comparison
public import SFLean.W.DEDUP16.Assembly
public import SFLean.W.DEDUP17.Position
public import SFLean.Full.Contrib.ACAL36.Trace

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.RESID2
open SFLean.Full.Thermal.Energy

theorem ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement
    (h : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement) :
    SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement :=
  DEDUP02.ContainerOneParticleHeatStatement_of_oneParticle
    (ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace h)

theorem DoubledTemperatureTraceStatement_of_container_heat
    (h : SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement)
    (ht : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement) :
    SFLean.Full.Contrib.ACAL36.DoubledTemperatureTraceStatement := by
  obtain ⟨C, _hC, hh⟩ := DEDUP02.HeatComparisonStatement_of_residuals h ht
  intro p hp _hn
  let pt : Parameters := { p with T := 2 * p.T }
  have hT : 0 < pt.T := mul_pos (by norm_num) hp.2.2.2.1
  have hb := hh pt hp.1 hT p.N (fun _ => 0) 0
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
    (fun _ => le_rfl) le_rfl
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

theorem DoubledTemperatureTraceStatement_of_OneParticleFiniteBridgeTraceStatement_and_ContainerTensorHeatStatement
    (hb : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement)
    (ht : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement) :
    SFLean.Full.Contrib.ACAL36.DoubledTemperatureTraceStatement :=
  DoubledTemperatureTraceStatement_of_container_heat
    (ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement hb) ht

theorem CompanionPairingStatement_of_SandwichIntegralStatement
    (h : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement) :
    SFLean.Full.Contrib.ACAL39.CompanionPairingStatement :=
  ACAL39.CompanionPairingStatement_of_sandwichIntegral h

theorem InsideEnsembleStatement_of_slice_nodes
    (hi : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement)
    (hp : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement) :
    SFLean.Full.Contrib.DEDUP16.InsideEnsembleStatement :=
  DEDUP16.InsideEnsembleStatement_of_slices hi hp

theorem OutsideEnsembleStatement_of_slice_nodes
    (ho : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement)
    (hp : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement) :
    SFLean.Full.Contrib.DEDUP16.OutsideEnsembleStatement :=
  DEDUP16.OutsideEnsembleStatement_of_slices ho hp

theorem ColorPositionMarginalsStatement_of_KernelPositionMarginalStatement
    (h : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement) :
    SFLean.Full.Contrib.DEDUP17.ColorPositionMarginalsStatement :=
  DEDUP17.ColorPositionMarginalsStatement_of_kernel_position h

end SFLean.Full.W.RESID2
