module

public import SFLean.Full.Challenge.V2.StiffnessDefinitions
public import SFLean.Full.Challenge.V2.NCRIDefinitions
public import SFLean.Full.ThermalLocal.TrialFacts

@[expose] public section

noncomputable section
namespace SFLean.Full.Challenge.V2.CorrespondenceSCThermal
namespace StiffnessCopy
def parameters (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
def parametersBack (p : SFLean.Full.ThermalLocal.Parameters) : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
theorem parameters_left (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) : parametersBack (parameters p) = p := rfl
theorem parameters_right (p : SFLean.Full.ThermalLocal.Parameters) : parameters (parametersBack p) = p := rfl
theorem radius_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.radius p = SFLean.Full.ThermalLocal.radius (parameters p) := rfl
theorem closeScale_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.closeScale p = SFLean.Full.ThermalLocal.closeScale (parameters p) := rfl
theorem oscillationBound_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.oscillationBound p = SFLean.Full.ThermalLocal.oscillationBound (parameters p) := rfl
theorem endpointScale_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.endpointScale p = SFLean.Full.ThermalLocal.endpointScale (parameters p) := rfl
theorem endpointDuration_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.endpointDuration p = SFLean.Full.ThermalLocal.endpointDuration (parameters p) := rfl
theorem halfMesh_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.halfMesh p = SFLean.Full.ThermalLocal.halfMesh (parameters p) := rfl
theorem meshCount_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount p = SFLean.Full.ThermalLocal.meshCount (parameters p) := rfl
theorem meshDuration_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.meshDuration p = SFLean.Full.ThermalLocal.meshDuration (parameters p) := rfl
theorem endpointTime_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.endpointTime p = SFLean.Full.ThermalLocal.endpointTime (parameters p) := rfl
theorem legEndpointTime_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.legEndpointTime p = SFLean.Full.ThermalLocal.legEndpointTime (parameters p) := rfl
theorem clampTime_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.clampTime = @SFLean.Full.ThermalLocal.clampTime := rfl
theorem reverse_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.reverse = @SFLean.Full.ThermalLocal.reverse := rfl
theorem interval_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.interval = @SFLean.Full.ThermalLocal.interval := rfl
theorem meshTime_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.meshTime = @SFLean.Full.ThermalLocal.meshTime := rfl
theorem meshLift_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.meshLift = @SFLean.Full.ThermalLocal.meshLift := rfl
theorem euclideanDiameterMap_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameterMap = @SFLean.Full.ThermalLocal.euclideanDiameterMap := rfl
theorem euclideanDiameter_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter = @SFLean.Full.ThermalLocal.euclideanDiameter := rfl
theorem liftedDiameter_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.liftedDiameter = @SFLean.Full.ThermalLocal.liftedDiameter := rfl
theorem cellCenter_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.cellCenter = @SFLean.Full.ThermalLocal.cellCenter := rfl
theorem cell_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.cell = @SFLean.Full.ThermalLocal.cell := rfl
theorem starts_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.starts = @SFLean.Full.ThermalLocal.starts := rfl
theorem closeLabels_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.closeLabels = @SFLean.Full.ThermalLocal.closeLabels := rfl
theorem visits_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.visits = @SFLean.Full.ThermalLocal.visits := rfl
theorem visitors_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.visitors = @SFLean.Full.ThermalLocal.visitors := rfl
theorem longVisitors_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.longVisitors = @SFLean.Full.ThermalLocal.longVisitors := rfl
theorem wienerSize_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.wienerSize = @SFLean.Full.ThermalLocal.wienerSize := rfl
theorem cubicWienerMean_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.cubicWienerMean = @SFLean.Full.ThermalLocal.cubicWienerMean := rfl
theorem meanCost_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.meanCost = @SFLean.Full.ThermalLocal.meanCost := rfl
theorem regularityThreshold_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.regularityThreshold = @SFLean.Full.ThermalLocal.regularityThreshold := rfl
theorem SpatialConstants_eq : @SFLean.Full.Challenge.V2.Stiffness.Thermal.SpatialConstants = @SFLean.Full.ThermalLocal.SpatialConstants := rfl
theorem regularLift_eq (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters) (x : C(SFLean.Full.Challenge.V2.Stiffness.Paths.Time, SFLean.Full.Challenge.V2.Stiffness.Paths.R3)) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.regularLift p x = SFLean.Full.ThermalLocal.regularLift (parameters p) x := rfl
theorem regular_eq (L : SFLean.Full.Challenge.V2.Stiffness.Paths.Length) (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.V2.Stiffness.Paths.Time, SFLean.Full.Challenge.V2.Stiffness.Paths.Torus L)) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.regular L p x = SFLean.Full.ThermalLocal.regular L (parameters p) x := rfl
theorem meshOscillation_eq (L : SFLean.Full.Challenge.V2.Stiffness.Paths.Length) (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.V2.Stiffness.Paths.Time, SFLean.Full.Challenge.V2.Stiffness.Paths.Torus L)) (j : Fin (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount p)) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.meshOscillation L p x j = SFLean.Full.ThermalLocal.meshOscillation L (parameters p) x j := rfl
theorem certificate_eq {N K : ℕ} (L : SFLean.Full.Challenge.V2.Stiffness.Paths.Length) (p : SFLean.Full.Challenge.V2.Stiffness.Thermal.Parameters)
    (v : Fin 3 → Fin K) (x : SFLean.Full.Challenge.V2.Stiffness.Paths.ConfigurationPath N L) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.certificate L p v x = SFLean.Full.ThermalLocal.certificate L (parameters p) v x := rfl
theorem cubicMean_integrable : MeasureTheory.Integrable
    (fun w => (1 + 12 * SFLean.Full.Challenge.V2.Stiffness.Thermal.wienerSize w)^3) (SFLean.Full.Challenge.V2.Stiffness.Paths.independentNoise 1) :=
  SFLean.Full.ThermalLocal.cubic_mean_integrable
end StiffnessCopy
namespace NCRICopy
def parameters (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
def parametersBack (p : SFLean.Full.ThermalLocal.Parameters) : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
theorem parameters_left (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) : parametersBack (parameters p) = p := rfl
theorem parameters_right (p : SFLean.Full.ThermalLocal.Parameters) : parameters (parametersBack p) = p := rfl
theorem radius_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.radius p = SFLean.Full.ThermalLocal.radius (parameters p) := rfl
theorem closeScale_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.closeScale p = SFLean.Full.ThermalLocal.closeScale (parameters p) := rfl
theorem oscillationBound_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.oscillationBound p = SFLean.Full.ThermalLocal.oscillationBound (parameters p) := rfl
theorem endpointScale_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.endpointScale p = SFLean.Full.ThermalLocal.endpointScale (parameters p) := rfl
theorem endpointDuration_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.endpointDuration p = SFLean.Full.ThermalLocal.endpointDuration (parameters p) := rfl
theorem halfMesh_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.halfMesh p = SFLean.Full.ThermalLocal.halfMesh (parameters p) := rfl
theorem meshCount_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.meshCount p = SFLean.Full.ThermalLocal.meshCount (parameters p) := rfl
theorem meshDuration_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.meshDuration p = SFLean.Full.ThermalLocal.meshDuration (parameters p) := rfl
theorem endpointTime_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.endpointTime p = SFLean.Full.ThermalLocal.endpointTime (parameters p) := rfl
theorem legEndpointTime_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.legEndpointTime p = SFLean.Full.ThermalLocal.legEndpointTime (parameters p) := rfl
theorem clampTime_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.clampTime = @SFLean.Full.ThermalLocal.clampTime := rfl
theorem reverse_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.reverse = @SFLean.Full.ThermalLocal.reverse := rfl
theorem interval_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.interval = @SFLean.Full.ThermalLocal.interval := rfl
theorem meshTime_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.meshTime = @SFLean.Full.ThermalLocal.meshTime := rfl
theorem meshLift_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.meshLift = @SFLean.Full.ThermalLocal.meshLift := rfl
theorem euclideanDiameterMap_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.euclideanDiameterMap = @SFLean.Full.ThermalLocal.euclideanDiameterMap := rfl
theorem euclideanDiameter_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.euclideanDiameter = @SFLean.Full.ThermalLocal.euclideanDiameter := rfl
theorem liftedDiameter_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.liftedDiameter = @SFLean.Full.ThermalLocal.liftedDiameter := rfl
theorem cellCenter_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.cellCenter = @SFLean.Full.ThermalLocal.cellCenter := rfl
theorem cell_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.cell = @SFLean.Full.ThermalLocal.cell := rfl
theorem starts_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.starts = @SFLean.Full.ThermalLocal.starts := rfl
theorem closeLabels_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.closeLabels = @SFLean.Full.ThermalLocal.closeLabels := rfl
theorem visits_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.visits = @SFLean.Full.ThermalLocal.visits := rfl
theorem visitors_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.visitors = @SFLean.Full.ThermalLocal.visitors := rfl
theorem longVisitors_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.longVisitors = @SFLean.Full.ThermalLocal.longVisitors := rfl
theorem wienerSize_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.wienerSize = @SFLean.Full.ThermalLocal.wienerSize := rfl
theorem cubicWienerMean_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.cubicWienerMean = @SFLean.Full.ThermalLocal.cubicWienerMean := rfl
theorem meanCost_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.meanCost = @SFLean.Full.ThermalLocal.meanCost := rfl
theorem regularityThreshold_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.regularityThreshold = @SFLean.Full.ThermalLocal.regularityThreshold := rfl
theorem SpatialConstants_eq : @SFLean.Full.Challenge.V2.NCRI.Thermal.SpatialConstants = @SFLean.Full.ThermalLocal.SpatialConstants := rfl
theorem regularLift_eq (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters) (x : C(SFLean.Full.Challenge.V2.NCRI.Paths.Time, SFLean.Full.Challenge.V2.NCRI.Paths.R3)) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.regularLift p x = SFLean.Full.ThermalLocal.regularLift (parameters p) x := rfl
theorem regular_eq (L : SFLean.Full.Challenge.V2.NCRI.Paths.Length) (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.V2.NCRI.Paths.Time, SFLean.Full.Challenge.V2.NCRI.Paths.Torus L)) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.regular L p x = SFLean.Full.ThermalLocal.regular L (parameters p) x := rfl
theorem meshOscillation_eq (L : SFLean.Full.Challenge.V2.NCRI.Paths.Length) (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.V2.NCRI.Paths.Time, SFLean.Full.Challenge.V2.NCRI.Paths.Torus L)) (j : Fin (SFLean.Full.Challenge.V2.NCRI.Thermal.meshCount p)) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.meshOscillation L p x j = SFLean.Full.ThermalLocal.meshOscillation L (parameters p) x j := rfl
theorem certificate_eq {N K : ℕ} (L : SFLean.Full.Challenge.V2.NCRI.Paths.Length) (p : SFLean.Full.Challenge.V2.NCRI.Thermal.Parameters)
    (v : Fin 3 → Fin K) (x : SFLean.Full.Challenge.V2.NCRI.Paths.ConfigurationPath N L) :
    SFLean.Full.Challenge.V2.NCRI.Thermal.certificate L p v x = SFLean.Full.ThermalLocal.certificate L (parameters p) v x := rfl
theorem cubicMean_integrable : MeasureTheory.Integrable
    (fun w => (1 + 12 * SFLean.Full.Challenge.V2.NCRI.Thermal.wienerSize w)^3) (SFLean.Full.Challenge.V2.NCRI.Paths.independentNoise 1) :=
  SFLean.Full.ThermalLocal.cubic_mean_integrable
end NCRICopy
end SFLean.Full.Challenge.V2.CorrespondenceSCThermal
