module

public import SFLean.Full.Contrib.CCAL69.TraceData
public import SFLean.W.CFD23.Spectrum

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT05
open SFLean.Full.Thermal.Energy

theorem OldLabelSpectrumStatement_holds :
    SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement := by
  intro p hp h hres n W hW hunit
  have hsector : nonzeroSector p.geometry (radius p) (n + 1) := by
    obtain ⟨u, hu, hnorm⟩ := hunit
    obtain ⟨v, hv, hvnorm, _, _⟩ :=
      SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
        p.geometry hp.1 (radius p) (n + 1) u hu
    refine ⟨v, hv, ?_⟩
    rw [hvnorm, hnorm]
  obtain ⟨E, v, hspectrum⟩ :=
    SFLean.Full.W.CFD23.projected_spectrum p.geometry hp.1 (radius p) n false
      hsector W hW
  refine ⟨E, v, ?_, ?_, hspectrum.2.2.1, ?_, ?_⟩
  · intro k
    change v k ∈ (SFLean.Full.W.ARM11.distinguishedSubmodule
      p.geometry (radius p) n : Set (Jet p.geometry (n+1)))
    exact (hspectrum.2.2.2.2 k).1
  · intro k
    change minmaxOn (SFLean.Full.W.ARM11.distinguishedSubmodule
      p.geometry (radius p) n : Set (Jet p.geometry (n+1))) (fieldEnergy W) k = _
    exact SFLean.Full.W.CFD23.projected_minmax hW hspectrum k
  · apply SetLike.coe_injective
    simpa only [SFLean.Full.Contrib.CCAL69.oldCarrier,
      SFLean.Full.Contrib.CFD23.projectedCarrier,
      SFLean.Full.Contrib.CFD23.projectedForm,
      SFLean.Full.W.ARM11.distinguishedSubmodule,
      Submodule.topologicalClosure_coe] using hspectrum.2.2.2.1
  · intro k u hu
    have hu' : u ∈ (SFLean.Full.W.ARM11.distinguishedSubmodule
        p.geometry (radius p) n : Set (Jet p.geometry (n+1))) := by
      change u ∈ distinguishedDomain p.geometry (radius p) n
      exact hu
    exact (hspectrum.2.2.2.2 k).2 u hu'

end SFLean.Full.W.FRONT05
