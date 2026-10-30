module

public import SFLean.Full.Contrib.CC01.NormalClosePublic

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01

/-- All-twist physical semantics have no remaining input. -/
theorem normal_operator_semantics :
    SFLean.Full.Challenge.V2.Normal.OperatorSemanticsStatement :=
  normal_operator_semantics_core

/-- The block response route uses only the untwisted diagonal trace leaf. -/
theorem normal_response_regularity
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.Normal.ResponseRegularityStatement :=
  normal_response_regularity_core htrace

/-- Conditional closing diagnostic at the complete frozen Theorem 1.5 type. -/
theorem normal_theorem_1_5
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2)
    (hmultiplier : SFLean.Full.Normal.H1MultiplierStatement)
    (hproduct : SFLean.Full.Normal.TrialProductRuleStatement)
    (hexpansion : SFLean.Full.Normal.TrialEnergyExpansionStatement)
    (hjensen : SFLean.Full.Normal.SpectralJensenStatement)
    (hdistinguished : SFLean.Full.Normal.DistinguishedPermutationTraceStatement)
    (hconcatenation : SFLean.Full.Cycles.CyclicBridgeConcatenationStatement) :
    SFLean.Full.Challenge.V2.Normal.ThmMainNormalStatement := by
  apply normal_public_main
  apply SFLean.Full.Fix2.NINS.thm_main_normal_v2
  exact SFLean.Full.Fix2.NINS.normal_from_cyc_nodes_v2
    (normal_insertion htrace hmultiplier hproduct hexpansion hjensen hdistinguished)
    normal_heat SFLean.Full.W.NIX001.PathProbabilityStatement_holds
    (SFLean.Full.W.NIX001.L4MGFStatement_holds SFLean.Full.Cycles.cycles)
    (SFLean.Full.W.NIX002.L4SymmetryStatement_holds SFLean.Full.Cycles.cycles)
    (normal_response_identity htrace) SFLean.Full.W.NIX001.integer_winding_realization
    (normal_path_trace htrace)
    (SFLean.Full.W.NIX002.L4SectorStatement_holds SFLean.Full.Cycles.cycles)
    SFLean.Full.W.CYW006.JoinContinuityStatement_holds
    SFLean.Full.W.NIX001.displacement_measurable
    (normal_cycle_deletion htrace hconcatenation) normal_cycle_winding

/-- The exact public conjunction, with the same seven mathematical leaves. -/
theorem normal_challenge
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2)
    (hmultiplier : SFLean.Full.Normal.H1MultiplierStatement)
    (hproduct : SFLean.Full.Normal.TrialProductRuleStatement)
    (hexpansion : SFLean.Full.Normal.TrialEnergyExpansionStatement)
    (hjensen : SFLean.Full.Normal.SpectralJensenStatement)
    (hdistinguished : SFLean.Full.Normal.DistinguishedPermutationTraceStatement)
    (hconcatenation : SFLean.Full.Cycles.CyclicBridgeConcatenationStatement) :
    SFLean.Full.Challenge.V2.Normal.NormalChallengeStatement :=
  ⟨normal_operator_semantics, normal_response_regularity htrace,
    normal_theorem_1_5 htrace hmultiplier hproduct hexpansion hjensen hdistinguished
      hconcatenation⟩

end SFLean.Full.Contrib.CC01
