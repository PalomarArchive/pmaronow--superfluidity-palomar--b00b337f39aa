module

public import SFLean.W.CFD23.Spectrum
public import SFLean.Full.Contrib.RESID222.TraceNodes
public import SFLean.W.RESID12.Kinetic
public import SFLean.W.RESID3.Slices

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID3
open SFLean.Full.Thermal.Energy

theorem DistinguishedBasisStatement_holds :
    SFLean.Full.Contrib.RESID222.DistinguishedBasisStatement := by
  intro p hp n _hn hunit W hW
  have hne : nonzeroSector p.geometry (radius p) (n+1) := by
    by_contra h
    obtain ⟨u, hu, hn⟩ := hunit
    have hz := SFLean.Full.W.CFD23.labelled_zero_of_no_sector
      p.geometry hp.1 (radius p) (n+1) h u hu
    simp only [hz, Prod.fst_zero, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨a, v, hv⟩ := SFLean.Full.W.CFD23.projected_spectrum
    p.geometry hp.1 (radius p) n false hne W hW
  refine ⟨a, v, hv.2.2.1, ?_, hv.1, ?_⟩
  · exact hv.2.2.2.1
  · intro k
    exact hv.2.2.2.2 k

theorem SectorKineticReadoutStatement_holds :
    SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement :=
  SFLean.Full.W.RESID12.SectorKineticReadoutStatement_of_slicedColorForm
    SlicedColorFormStatement_holds

end SFLean.Full.W.RESID3
