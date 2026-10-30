module

public import SFLean.Full.Normal.WeakFoundationNodes
public import SFLean.Full.Normal.CarrierProofs
public import SFLean.Full.Normal.TraceComparison
public import SFLean.Full.Normal.CycleBridge
public import SFLean.Full.Normal.DerivedNodes
public import SFLean.Full.Normal.ActualNormalizationSlice
public import SFLean.Full.Normal.Challenge
public import SFLean.Proofs.Normal.FinalV2

@[expose] public section

/-! Conditional normal-phase assembly from the named analytic and cycle propositions. -/
noncomputable section
namespace SFLean.Full.Normal

/-- Lemma 4.1 is assembled from the twice-split local insertion nodes. -/
theorem insertion_from_leaves
    (hcenter : CenteredCubeStatement) (hvolume : TorusVolumeStatement)
    (hballTransfer : EuclideanVolumeTransferStatement)
    (hmassAssembly : OrbitalMassAssemblyStatement) (hnormAssembly : OrbitalNormalizationAssemblyStatement)
    (hclearance : OrbitalClearanceStatement) (hdomainAssembly : InsertionDomainAssemblyStatement)
    (hslices : CoordinateSliceStatement) (hmem : CoordinateMemLpAssemblyStatement)
    (hibp : CoordinateIntegrationByPartsStatement) (hscalar : ScalarLevelSetStatement)
    (hlevel : TorusLevelSetAssemblyStatement) (hlocalMin : LocalMinimumDerivativeStatement)
    (hminimum : FiniteMinimumAssemblyStatement) (hunique : WeakGradientUniqueStatement)
    (hcutoff : CutoffShellGradientStatement) (hcutAssembly : CutoffAssemblyStatement)
    (hfiber : FiberDifferentiationStatement) (hchain : NormalizationChainStatement)
    (hformula : NormalizationFormulaAssemblyStatement) (hreal : RealWeakGradientStatement)
    (hprojection : NormalizationProjectionStatement) (henergy : OrbitalEnergyAssemblyStatement)
    (hsmooth : SmoothClearanceStatement) (hmultiplier : H1MultiplierStatement)
    (hcharacters : CharacterRegularityStatement)
    (holdSpectrum : Operators.TorusMinmaxSpectrumStatement)
    (htrial : TrialDomainAssemblyStatement) (hproduct : TrialProductRuleStatement)
    (hexpand : TrialEnergyExpansionStatement) (htrialEnergy : TrialEnergyAssemblyStatement)
    (hcoeff : FiberCoefficientStatement) (hparseval : CoefficientParsevalStatement)
    (hfourier : FourierParsevalStatement) (hframeIdentity : FrameIdentityAssemblyStatement)
    (hframe : FrameBoundAssemblyStatement)
    (hclosed : DistinguishedClosedFormStatement) (hcompact : DistinguishedCompactStatement)
    (hinfinite : DistinguishedCarrierStatement) (hminmax : DistinguishedMinmaxBridgeStatement)
    (hfreeDist : DistinguishedFreeHeatStatement) (hgauss : Operators.GaussianLatticeHeatStatement)
    (hjensen : SpectralJensenStatement) (hheatExpand : DistinguishedHeatExpansionStatement)
    (hheatTonelli : HeatFrameTonelliStatement)
    (hpoisson : PoissonHeatIdentityStatement) (hone : OneParticleHeatStatement)
    (hthermal : ThermalInsertionAssemblyStatement)
    (hboseTrace : BosePermutationTraceStatement) (hdistTrace : DistinguishedPermutationTraceStatement)
    (htrace : Operators.TorusHeatTraceStatement) : InsertionRatioStatement := by
  obtain ⟨hball, hshell⟩ := hballTransfer hcenter
  obtain ⟨hmass, hnorm, hclear, hdomain⟩ :=
    orbital_geometry hmassAssembly hnormAssembly hclearance hdomainAssembly hvolume hball
  have hcoordinate := hmem hvolume hslices
  have hlip := lipschitz_weak_assembly hcoordinate hibp
  have hlevel' := hlevel hslices hcoordinate hibp hscalar hunique
  have hminimum' := hminimum hslices hcoordinate hibp hscalar hlocalMin hunique
  obtain ⟨hraw, hrawBound⟩ := hcutAssembly hlip hlevel' hminimum' hunique hcutoff
  have hweak := hchain hmass hraw hfiber hunique
  have hformula' := hformula hmass hnorm hraw hweak hfiber hunique
  have hderivative := hprojection hmass hnorm hraw hweak hformula' hreal fiber_gradient_sum
  have horbitalEnergy := henergy hmass hshell hrawBound hderivative
  have hold := old_spectrum holdSpectrum
  have htrial' := htrial hold hnorm hclear hweak hcharacters hsmooth hmultiplier
    insertion_multiplier_extension
  have hidentity := hexpand hold htrial' hnorm hderivative horbitalEnergy hproduct
  have htrialEnergy' := htrialEnergy hold hidentity horbitalEnergy
  have hframeIdentity' := hframeIdentity hold hcoeff hparseval hfourier
  have hframe' := hframe hframeIdentity' hnorm
  have hspectrum' := distinguished_spectrum hclosed hcompact hinfinite hminmax hfreeDist hgauss
  have hfree := free_heat_lower hpoisson
  have hthermal' := hthermal hdomain hold htrial' htrialEnergy' hspectrum' hjensen
    (frame_heat_trace hheatExpand hheatTonelli) hframe' hfree
  have hcompare := positive_permutation_comparison hboseTrace hdistTrace htrace
  exact insertion_ratio hdomain hthermal' hcompare hfree hone

def NormalPackageStatement (C : CycleMap) : Prop :=
  SFLean.Normal.LemNormalRatioConsequenceStatement (gas C) ∧
    SFLean.Normal.ThmNormalFiniteStatementV2 (gas C) ∧ ThmMainNormalStatement

/-- The model is the concrete path law and operator curvature; CYC supplies the cycle map. -/
theorem normal_imports (C : CycleMap) (hinsertion : InsertionRatioStatement)
    (htrace : Operators.TorusHeatTraceStatement) (hprob : PathProbabilityStatement)
    (hmgf : L4MGFStatement C) (hsym : L4SymmetryStatement C)
    (hresponse : ResponseIdentityStatement) (hinteger : IntegerWindingStatement)
    (hpathTrace : PathTraceStatement) (hcycles : PathCycleInequalityStatement C)
    (hsectors : L4SectorStatement C)
    (hwinding : L4WindingSumStatement C) : SFLean.Normal.NormalImports (gas C) := by
  have htrans := carrier_transport C hinteger hmgf
  exact ⟨basic_l4 C (canonical_trace htrace) hprob, hmgf, hsym,
    response_l4 C hresponse htrans, domain_mono C, insertion_l4 C hinsertion,
    cycles_rebase C hpathTrace hcycles, hsectors, hwinding⟩

/-- Theorem 4.5 with a measurable, integrable ordinary cycle count, and Theorem 1.5. -/
theorem normal_from_nodes (C : CycleMap) (hinsertion : InsertionRatioStatement)
    (htrace : Operators.TorusHeatTraceStatement) (hprob : PathProbabilityStatement)
    (hmgf : L4MGFStatement C) (hsym : L4SymmetryStatement C)
    (hresponse : ResponseIdentityStatement) (hinteger : IntegerWindingStatement)
    (hpathTrace : PathTraceStatement) (hcycles : PathCycleInequalityStatement C)
    (hsectors : L4SectorStatement C)
    (hwinding : L4WindingSumStatement C) (hcount : L4CountMeasurableStatement C) :
    NormalPackageStatement C := by
  have hI := normal_imports C hinsertion htrace hprob hmgf hsym hresponse hinteger
    hpathTrace hcycles hsectors hwinding
  exact ⟨SFLean.Normal.lem_normal_ratio_consequence_final (gas C) hI,
    SFLean.Normal.thm_normal_finite_v2_final (gas C) hI hcount,
    headline_transport C (carrier_transport C hinteger hmgf)
      (SFLean.Normal.thm_main_normal_final (gas C) hI)⟩

theorem thm_normal_finite (C : CycleMap) (h : NormalPackageStatement C) :
    ThmNormalFiniteStatement C := h.2.1

theorem thm_main_normal (C : CycleMap) (h : NormalPackageStatement C) :
    ThmMainNormalStatement := h.2.2

end SFLean.Full.Normal
