module

public import SFLean.Imports.Skeleton.BEC
public import SFLean.Imports.Skeleton.AppA
public import SFLean.Imports.Skeleton.AppB
public import SFLean.Imports.Skeleton.Ch03
public import SFLean.Imports.Skeleton.Ch05
public import SFLean.Imports.Skeleton.Ch06
public import SFLean.Imports.Skeleton.Ch07
public import SFLean.Imports.Skeleton.Ch08
public import SFLean.Imports.Skeleton.Ch09
public import SFLean.Imports.Skeleton.Ch10
public import SFLean.Imports.Skeleton.Ch11

@[expose] public section

namespace SFLean.Skeleton

/-- L1 core citation bundle (`sec:proof-stiffness`, `sec:proof-ncri`).
Each field is exactly one named imported statement; proof nodes are never put here.
-/
structure SkeletonImports (W : World) : Prop where
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation torusSpatial. -/
  torusSpatial : TorusSpatialChoiceStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation containerSpatial. -/
  containerSpatial : ContainerSpatialChoiceStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation rawIncrement. -/
  rawIncrement : RawIncrementStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation tempCertificates. -/
  tempCertificates : PropTempCertificatesStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation tempNonempty. -/
  tempNonempty : PropTempNonemptyStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation wallsNonempty. -/
  wallsNonempty : PropWallsNonemptyStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation wallsRotation. -/
  wallsRotation : WallsRotationThresholdStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation thermalSlab. -/
  thermalSlab : LemThermalSlabStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation certificateMono. -/
  certificateMono : CertificateMonoStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation certificateCounts. -/
  certificateCounts : CertificateCountBoundsStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation activeNonempty. -/
  activeNonempty : TorusActiveNonemptyStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation slabProbabilities. -/
  slabProbabilities : ThermalLawsProbabilityStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation scalesThreshold. -/
  scalesThreshold : ThermalScalesThresholdStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation thermalUseful. -/
  thermalUseful : LemThermalUsefulStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation thermalContainer. -/
  thermalContainer : PropThermalContainerStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation windingIdentity. -/
  windingIdentity : PropIdWindingStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation windingCovariance. -/
  windingCovariance : IdWindingCovarianceStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation rotationIdentity. -/
  rotationIdentity : PropIdRotationStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation classicalInertia. -/
  classicalInertia : LCIclStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation windingLimit. -/
  windingLimit : LCWindingLimitStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation oneSlab. -/
  oneSlab : PropVarOneSlabStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation gainFormula. -/
  gainFormula : LemVarGainStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation routesNominal. -/
  routesNominal : PropRoutesNominalStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation routesRouter. -/
  routesRouter : PropRoutesRouterStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation routesStability. -/
  routesStability : LemRoutesStabilityStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation routesFinal. -/
  routesFinal : CorRoutesFinalStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation surgeryConstruction. -/
  surgeryConstruction : SurgeryConstructionStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation surgery. -/
  surgery : ThmSurgeryStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation insertion. -/
  insertion : LemSlabInsertionStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation slabSystem. -/
  slabSystem : CorSlabSystemStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation stiffDilation. -/
  stiffDilation : LemStiffDilationStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation stiffGain. -/
  stiffGain : LemStiffGainStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation marked. -/
  marked : LCMarkedStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation stiffAverage. -/
  stiffAverage : LCStiffGainStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation ncriRotation. -/
  ncriRotation : LemNcriRotationStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation ncriContainment. -/
  ncriContainment : LemNcriContainmentStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation ncriGain. -/
  ncriGain : PropNcriGainStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation ncriAverage. -/
  ncriAverage : LCAreaAverageStatement W
  /-- Section 10.3 (`sec:stiff-parameters`): the named citation ncriDilation. -/
  ncriDilation : LemNcriDilationStatement W

end SFLean.Skeleton
