module

public import SFLean.W.CFD31.SliceRight
public import SFLean.Full.Contrib.CFD31.SliceDomain

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem InsideSliceDomainStatement_holds :
    SFLean.Full.Contrib.CFD31.InsideSliceDomainStatement := by
  intro p _ J O m hm j u hu
  exact left_mask_slice_mem_formDomain_cast
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) hm hu

theorem OutsideSliceDomainStatement_holds :
    SFLean.Full.Contrib.CFD31.OutsideSliceDomainStatement := by
  intro p _ J O m hm j u hu
  exact right_mask_slice_mem_formDomain_cast
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) hm hu

end SFLean.Full.W.CFD31
