module

public import SFLean.Full.Normal.WeakFoundationNodes
public import SFLean.Full.Normal.InsertionAssembly

@[expose] public section

/-! Small conditional assemblies for intermediate targets; writer assignments are the input nodes. -/
namespace SFLean.Full.Normal

theorem ball_volume_from_nodes (h : EuclideanVolumeTransferStatement) (hc : CenteredCubeStatement) :
    BallVolumeStatement := (h hc).1

theorem shell_volume_from_nodes (h : EuclideanVolumeTransferStatement) (hc : CenteredCubeStatement) :
    ShellVolumeStatement := (h hc).2

theorem orbital_mass_from_nodes (h : OrbitalMassAssemblyStatement)
    (hv : TorusVolumeStatement) (hb : BallVolumeStatement) : OrbitalMassStatement := h hv hb

theorem orbital_normalization_from_nodes (h : OrbitalNormalizationAssemblyStatement)
    (hm : OrbitalMassStatement) : OrbitalNormalizationStatement := h hm

theorem insertion_domain_from_nodes (h : InsertionDomainAssemblyStatement)
    (hv : TorusVolumeStatement) (hb : BallVolumeStatement) : InsertionDomainStatement := h hv hb

theorem coordinate_memLp_from_nodes (h : CoordinateMemLpAssemblyStatement)
    (hv : TorusVolumeStatement) (hs : CoordinateSliceStatement) : CoordinateMemLpStatement := h hv hs

theorem level_set_from_nodes (h : TorusLevelSetAssemblyStatement) (hs : CoordinateSliceStatement)
    (hm : CoordinateMemLpStatement) (hi : CoordinateIntegrationByPartsStatement)
    (hl : ScalarLevelSetStatement) (hu : WeakGradientUniqueStatement) : LevelSetWeakGradientStatement :=
  h hs hm hi hl hu

theorem finite_minimum_from_nodes (h : FiniteMinimumAssemblyStatement) (hs : CoordinateSliceStatement)
    (hm : CoordinateMemLpStatement) (hi : CoordinateIntegrationByPartsStatement)
    (hl : ScalarLevelSetStatement) (hd : LocalMinimumDerivativeStatement)
    (hu : WeakGradientUniqueStatement) : FiniteMinimumWeakGradientStatement := h hs hm hi hl hd hu

theorem raw_weak_from_nodes (h : CutoffAssemblyStatement) (hl : LipschitzWeakGradientStatement)
    (he : LevelSetWeakGradientStatement) (hm : FiniteMinimumWeakGradientStatement)
    (hu : WeakGradientUniqueStatement) (hc : CutoffShellGradientStatement) : RawOrbitalWeakStatement :=
  (h hl he hm hu hc).1

theorem raw_gradient_from_nodes (h : CutoffAssemblyStatement) (hl : LipschitzWeakGradientStatement)
    (he : LevelSetWeakGradientStatement) (hm : FiniteMinimumWeakGradientStatement)
    (hu : WeakGradientUniqueStatement) (hc : CutoffShellGradientStatement) : RawGradientBoundStatement :=
  (h hl he hm hu hc).2

theorem orbital_weak_from_nodes (h : NormalizationChainStatement) (hm : OrbitalMassStatement)
    (hr : RawOrbitalWeakStatement) (hf : FiberDifferentiationStatement)
    (hu : WeakGradientUniqueStatement) : OrbitalWeakStatement := h hm hr hf hu

theorem normalization_formula_from_nodes (h : NormalizationFormulaAssemblyStatement)
    (hm : OrbitalMassStatement) (hn : OrbitalNormalizationStatement) (hr : RawOrbitalWeakStatement)
    (hw : OrbitalWeakStatement) (hf : FiberDifferentiationStatement)
    (hu : WeakGradientUniqueStatement) : FiberNormalizationFormulaStatement := h hm hn hr hw hf hu

theorem normalized_derivative_from_nodes (h : NormalizationProjectionStatement)
    (hm : OrbitalMassStatement) (hn : OrbitalNormalizationStatement) (hr : RawOrbitalWeakStatement)
    (hw : OrbitalWeakStatement) (hf : FiberNormalizationFormulaStatement)
    (he : RealWeakGradientStatement) : NormalizedDerivativeStatement :=
  h hm hn hr hw hf he fiber_gradient_sum

theorem orbital_energy_from_nodes (h : OrbitalEnergyAssemblyStatement) (hm : OrbitalMassStatement)
    (hs : ShellVolumeStatement) (hr : RawGradientBoundStatement)
    (hn : NormalizedDerivativeStatement) : OrbitalEnergyStatement := h hm hs hr hn

theorem trial_domain_from_nodes (h : TrialDomainAssemblyStatement) (ho : OldSpectrumStatement)
    (hn : OrbitalNormalizationStatement) (hc : OrbitalClearanceStatement) (hw : OrbitalWeakStatement)
    (hp : CharacterRegularityStatement) (hs : SmoothClearanceStatement) (hm : H1MultiplierStatement) :
    TrialDomainStatement := h ho hn hc hw hp hs hm insertion_multiplier_extension

theorem trial_identity_from_nodes (h : TrialEnergyExpansionStatement) (ho : OldSpectrumStatement)
    (hd : TrialDomainStatement) (hn : OrbitalNormalizationStatement)
    (hp : NormalizedDerivativeStatement) (he : OrbitalEnergyStatement)
    (hw : TrialProductRuleStatement) : TrialEnergyIdentityStatement := h ho hd hn hp he hw

theorem trial_energy_from_nodes (h : TrialEnergyAssemblyStatement) (ho : OldSpectrumStatement)
    (hi : TrialEnergyIdentityStatement) (he : OrbitalEnergyStatement) : TrialEnergyStatement := h ho hi he

theorem frame_identity_from_nodes (h : FrameIdentityAssemblyStatement) (ho : OldSpectrumStatement)
    (hc : FiberCoefficientStatement) (hp : CoefficientParsevalStatement)
    (hf : FourierParsevalStatement) : FrameIdentityStatement := h ho hc hp hf

theorem frame_bound_from_nodes (h : FrameBoundAssemblyStatement) (hi : FrameIdentityStatement)
    (hn : OrbitalNormalizationStatement) : FrameBoundStatement := h hi hn

theorem thermal_insertion_from_nodes (h : ThermalInsertionAssemblyStatement)
    (hd : InsertionDomainStatement) (ho : OldSpectrumStatement) (ht : TrialDomainStatement)
    (he : TrialEnergyStatement) (hs : DistinguishedSpectrumStatement) (hj : SpectralJensenStatement)
    (hh : FrameHeatTraceStatement) (hf : FrameBoundStatement) (hl : FreeHeatLowerStatement) :
    ThermalInsertionStatement := h hd ho ht he hs hj hh hf hl

end SFLean.Full.Normal
