module

public import SFLean.W.NIX002.Integer
public import SFLean.Full.Cycles.AdapterProofs
public import SFLean.Full.Cycles.GeometryEasy
public import SFLean.W.CYW013.Support
public import SFLean.W.CYW013.StartMass
public import SFLean.W.CYW014.LoopSectorMass

@[expose] public section

noncomputable section
open MeasureTheory

namespace SFLean.Full.W.NIX002
open SFLean.Full.Defs.Paths

theorem loop_sectors : SFLean.Full.Cycles.LoopSectorsStatement :=
  SFLean.Full.Cycles.assemble_sectors PATH013.measurable_euclideanBridge
    OAIBridge.euclidean_endpoint lift_exists lift_displacement_unique
    displacement_measurable CYW013.LoopSectorSumStatement_holds
    CYW013.LoopSectorSupportStatement_holds CYW013.StartMassStatement_holds
    SFLean.Full.Cycles.loop_sector_fiber_mass CYW014.LoopSectorMassStatement_holds

theorem L4SectorStatement_holds (C : SFLean.Full.Normal.CycleMap) :
    SFLean.Full.Normal.L4SectorStatement C := by
  exact SFLean.Full.Cycles.sectors_adapter SFLean.Full.Normal.response loop_sectors

end SFLean.Full.W.NIX002
