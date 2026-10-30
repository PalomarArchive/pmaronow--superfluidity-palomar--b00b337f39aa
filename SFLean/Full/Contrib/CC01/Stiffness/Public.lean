module

public import SFLean.Full.Fix2.LTOR.UpstreamContracts
public import SFLean.Full.Challenge.V2.CorrespondenceVersions
public import SFLean.Full.Release.WindingV2.Solution
public import SFLean.W.F2LTO040.SpecSupplyBridge
public import SFLean.W.LTX082.Certificates
public import SFLean.W.LTX083.Marginal
public import SFLean.W.LTX087.PublicBridges
public import SFLean.W.LTX088.Covariance
public import SFLean.W.LTX089.Uniform
public import SFLean.W.LTX089.Upper
public import SFLean.W.LTX040.WeakVarianceTransfer

@[expose] public section

namespace SFLean.Full.Contrib.CC01.Stiffness

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem weak_variance_transfer : WeakVarianceTransferConclusion :=
  SFLean.Full.W.LTX040.WeakVarianceTransferStatement_holds
    SFLean.Full.Release.Winding.universal_scaling_upper
    SFLean.Full.Release.Winding.thm_id_subgaussian

theorem stiffness_challenge_coarse
    (hlocal : ∀ sc, HeadlineStatementV2 sc)
    (hheat : SFLean.Full.Operators.TorusHeatTraceStatement)
    (hpc : SFLean.Full.Torus.PollockCeperleyStatement) :
    SFLean.Full.Challenge.V2.Stiffness.StiffnessChallengeStatement := by
  apply SFLean.Full.Challenge.V2.CorrespondenceVersions.stiffness_target_iff.mpr
  exact assemble_public_challenge_v2
    (fun s _ => hlocal (spatialFromSpec s))
    SFLean.Full.W.LTX082.SpecCertificateAgreementStatement_holds
    SFLean.Full.W.LTX083.SpecSlabMarginalStatement_holds
    SFLean.Full.W.F2LTO040.SpecSupplyBridgeStatementV2_holds
    SFLean.Full.Release.Winding.thm_id_subgaussian
    SFLean.Full.Release.Winding.cor_id_tails
    weak_variance_transfer
    (SFLean.Full.W.LTX087.PublicMeaningBridgeStatement_holds hheat
      SFLean.Full.Release.Winding.thm_id_subgaussian hpc)
    SFLean.Full.W.LTX087.PublicAsymptoticBridgeStatement_holds
    SFLean.Full.W.LTX089.PublicUniformBridgeStatement_holds
    SFLean.Full.W.LTX088.PublicCovarianceBridgeStatement_holds
    SFLean.Full.W.LTX089.PublicUpperBridgeStatement_holds

end SFLean.Full.Contrib.CC01.Stiffness
