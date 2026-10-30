module

public import SFLean.W.MGX066.Euclidean

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.W.MGX066
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem N17BridgeConvolutionStatement_holds :
    SFLean.Full.Magnetic.N17BridgeConvolutionStatement := by
  intro h5 hbound h1 hcell p hp s t X Y hX hY
  refine ⟨kernel_product_integrable hbound h1 hcell p hp s t X Y hX hY, ?_⟩
  rw [kernel_eq_endpointKernel]
  exact (endpointKernel_convolution h5 h1 p hp s t
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)).trans
      (convolution_integral_chart hbound h1 hcell p hp s t X Y)

end SFLean.Full.W.MGX066
