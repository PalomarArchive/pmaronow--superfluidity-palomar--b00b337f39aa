module

public import SFLean.Full.Contrib.BHYP.Entropy
public import SFLean.Full.Fix2.ENT.Assembly
public import SFLean.W.F2ENT001.LocalOrder
public import SFLean.W.F2ENT002.NormLimit
public import SFLean.W.F2ENT003.FrameTransport
public import SFLean.W.ENW027.PositiveSpectralResolution
public import SFLean.W.ENW028.SpectralEntropyTrace
public import SFLean.W.ENW001.Contraction
public import SFLean.W.ENW002.SpectralNormPerturbation

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.BHYP

/-- The finite matrix theorem and the corrected cutoff proofs discharge H-SSA. -/
theorem StrongSubadditivityStatement_holds : Contrib.BHYP.StrongSubadditivityStatement := by
  intro A B C _ _ _
  let : Encodable A := Encodable.ofCountable A
  let : Encodable B := Encodable.ofCountable B
  let : Encodable C := Encodable.ofCountable C
  apply Fix2.ENT.assemble_ssa_v2
  exact ⟨ENW027.PositiveSpectralResolutionStatement_holds _,
    ENW027.PositiveSpectralResolutionStatement_holds _,
    ENW027.PositiveSpectralResolutionStatement_holds _,
    ENW027.PositiveSpectralResolutionStatement_holds _,
    ENW028.SpectralEntropyTraceStatement_holds _,
    ENW028.SpectralEntropyTraceStatement_holds _,
    ENW028.SpectralEntropyTraceStatement_holds _,
    ENW028.SpectralEntropyTraceStatement_holds _,
    F2ENT003.PositivePaddedSpectrumStatementV2_holds _,
    F2ENT003.PositivePaddedSpectrumStatementV2_holds _,
    F2ENT003.PositivePaddedSpectrumStatementV2_holds _,
    F2ENT003.PositivePaddedSpectrumStatementV2_holds _,
    F2ENT001.LocalEmbeddedOrderStatementV2_holds,
    F2ENT002.LocalEmbeddedNormLimitStatementV2_holds A B C,
    ENW001.ContractionSpectrumBoundStatement_holds,
    ENW001.ContractionSpectrumBoundStatement_holds,
    ENW001.ContractionSpectrumBoundStatement_holds,
    ENW001.ContractionSpectrumBoundStatement_holds,
    ENW002.SpectralNormPerturbationStatement_holds _,
    ENW002.SpectralNormPerturbationStatement_holds _,
    ENW002.SpectralNormPerturbationStatement_holds _,
    ENW002.SpectralNormPerturbationStatement_holds _⟩

theorem StrongSubadditivityStatementV2_holds (A B C : Type)
    [Countable A] [Countable B] [Countable C] :
    Fix2.ENT.StrongSubadditivityStatementV2 A B C :=
  StrongSubadditivityStatement_holds A B C

end SFLean.Full.W.BHYP
