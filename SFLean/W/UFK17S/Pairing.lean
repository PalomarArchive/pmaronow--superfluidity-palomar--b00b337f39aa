module

public import SFLean.W.UFK17S.Kernel
public import SFLean.W.UFK17S.Forms
public import SFLean.W.UFK17.PeriodicFieldPairing

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK17S

open Contrib.BHYP

theorem PeriodicFieldKernelFormStatement_holds :
    Contrib.UFK17.PeriodicFieldKernelFormStatement := by
  intro ι _ _ L κ hκ G hG V hV M hM hbound t ht
  let := HFKA06.periodicLaw_finite ι L
  have hK := measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound ⟨t, ht⟩
  obtain ⟨C, hC, hb⟩ :=
    periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound ⟨t, ht⟩
  obtain ⟨B, hB⟩ := bounded_kernel_form (periodicLaw ι L)
    (Operators.physicalSpace (periodicFormDomain ι L G))
    (periodicKernel ι L κ G V ⟨t, ht⟩) hK C hC hb
  refine ⟨B, ?_, ?_⟩
  · intro f g
    exact kernelPair_integrable (periodicLaw ι L)
      (periodicKernel ι L κ G V ⟨t, ht⟩) hK C hb f g
  · exact hB

theorem PeriodicFieldPairingStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicFieldPairingStatement :=
  UFK17.PeriodicFieldPairingStatement_of_kernelForm PeriodicFieldKernelFormStatement_holds

end SFLean.Full.W.UFK17S
