module

public import SFLean.Full.Challenge.StiffnessChallenge
public import SFLean.Full.Challenge.NCRIChallenge
public import SFLean.Full.ThermalLocal.TrialFacts

@[expose] public section

noncomputable section
namespace SFLean.Full.Challenge.CorrespondenceSCThermal
namespace StiffnessCopy
def parameters (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
def parametersBack (p : SFLean.Full.ThermalLocal.Parameters) : SFLean.Full.Challenge.Stiffness.Thermal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
theorem parameters_left (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) : parametersBack (parameters p) = p := rfl
theorem parameters_right (p : SFLean.Full.ThermalLocal.Parameters) : parameters (parametersBack p) = p := rfl
theorem radius_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.radius p = SFLean.Full.ThermalLocal.radius (parameters p) := rfl
theorem closeScale_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.closeScale p = SFLean.Full.ThermalLocal.closeScale (parameters p) := rfl
theorem oscillationBound_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.oscillationBound p = SFLean.Full.ThermalLocal.oscillationBound (parameters p) := rfl
theorem endpointScale_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.endpointScale p = SFLean.Full.ThermalLocal.endpointScale (parameters p) := rfl
theorem endpointDuration_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.endpointDuration p = SFLean.Full.ThermalLocal.endpointDuration (parameters p) := rfl
theorem halfMesh_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.halfMesh p = SFLean.Full.ThermalLocal.halfMesh (parameters p) := rfl
theorem meshCount_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.meshCount p = SFLean.Full.ThermalLocal.meshCount (parameters p) := rfl
theorem meshDuration_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.meshDuration p = SFLean.Full.ThermalLocal.meshDuration (parameters p) := rfl
theorem endpointTime_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.endpointTime p = SFLean.Full.ThermalLocal.endpointTime (parameters p) := rfl
theorem legEndpointTime_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) :
    SFLean.Full.Challenge.Stiffness.Thermal.legEndpointTime p = SFLean.Full.ThermalLocal.legEndpointTime (parameters p) := rfl
theorem clampTime_eq : @SFLean.Full.Challenge.Stiffness.Thermal.clampTime = @SFLean.Full.ThermalLocal.clampTime := rfl
theorem reverse_eq : @SFLean.Full.Challenge.Stiffness.Thermal.reverse = @SFLean.Full.ThermalLocal.reverse := rfl
theorem interval_eq : @SFLean.Full.Challenge.Stiffness.Thermal.interval = @SFLean.Full.ThermalLocal.interval := rfl
theorem meshTime_eq : @SFLean.Full.Challenge.Stiffness.Thermal.meshTime = @SFLean.Full.ThermalLocal.meshTime := rfl
theorem meshLift_eq : @SFLean.Full.Challenge.Stiffness.Thermal.meshLift = @SFLean.Full.ThermalLocal.meshLift := rfl
theorem euclideanDiameterMap_eq : @SFLean.Full.Challenge.Stiffness.Thermal.euclideanDiameterMap = @SFLean.Full.ThermalLocal.euclideanDiameterMap := rfl
theorem euclideanDiameter_eq : @SFLean.Full.Challenge.Stiffness.Thermal.euclideanDiameter = @SFLean.Full.ThermalLocal.euclideanDiameter := rfl
theorem liftedDiameter_eq : @SFLean.Full.Challenge.Stiffness.Thermal.liftedDiameter = @SFLean.Full.ThermalLocal.liftedDiameter := rfl
theorem cellCenter_eq : @SFLean.Full.Challenge.Stiffness.Thermal.cellCenter = @SFLean.Full.ThermalLocal.cellCenter := rfl
theorem cell_eq : @SFLean.Full.Challenge.Stiffness.Thermal.cell = @SFLean.Full.ThermalLocal.cell := rfl
theorem starts_eq : @SFLean.Full.Challenge.Stiffness.Thermal.starts = @SFLean.Full.ThermalLocal.starts := rfl
theorem closeLabels_eq : @SFLean.Full.Challenge.Stiffness.Thermal.closeLabels = @SFLean.Full.ThermalLocal.closeLabels := rfl
theorem visits_eq : @SFLean.Full.Challenge.Stiffness.Thermal.visits = @SFLean.Full.ThermalLocal.visits := rfl
theorem visitors_eq : @SFLean.Full.Challenge.Stiffness.Thermal.visitors = @SFLean.Full.ThermalLocal.visitors := rfl
theorem longVisitors_eq : @SFLean.Full.Challenge.Stiffness.Thermal.longVisitors = @SFLean.Full.ThermalLocal.longVisitors := rfl
theorem wienerSize_eq : @SFLean.Full.Challenge.Stiffness.Thermal.wienerSize = @SFLean.Full.ThermalLocal.wienerSize := rfl
theorem cubicWienerMean_eq : @SFLean.Full.Challenge.Stiffness.Thermal.cubicWienerMean = @SFLean.Full.ThermalLocal.cubicWienerMean := rfl
theorem meanCost_eq : @SFLean.Full.Challenge.Stiffness.Thermal.meanCost = @SFLean.Full.ThermalLocal.meanCost := rfl
theorem regularityThreshold_eq : @SFLean.Full.Challenge.Stiffness.Thermal.regularityThreshold = @SFLean.Full.ThermalLocal.regularityThreshold := rfl
theorem SpatialConstants_eq : @SFLean.Full.Challenge.Stiffness.Thermal.SpatialConstants = @SFLean.Full.ThermalLocal.SpatialConstants := rfl
theorem regularLift_eq (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters) (x : C(SFLean.Full.Challenge.Stiffness.Paths.Time, SFLean.Full.Challenge.Stiffness.Paths.R3)) :
    SFLean.Full.Challenge.Stiffness.Thermal.regularLift p x = SFLean.Full.ThermalLocal.regularLift (parameters p) x := rfl
theorem regular_eq (L : SFLean.Full.Challenge.Stiffness.Paths.Length) (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.Stiffness.Paths.Time, SFLean.Full.Challenge.Stiffness.Paths.Torus L)) :
    SFLean.Full.Challenge.Stiffness.Thermal.regular L p x = SFLean.Full.ThermalLocal.regular L (parameters p) x := rfl
theorem meshOscillation_eq (L : SFLean.Full.Challenge.Stiffness.Paths.Length) (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.Stiffness.Paths.Time, SFLean.Full.Challenge.Stiffness.Paths.Torus L)) (j : Fin (SFLean.Full.Challenge.Stiffness.Thermal.meshCount p)) :
    SFLean.Full.Challenge.Stiffness.Thermal.meshOscillation L p x j = SFLean.Full.ThermalLocal.meshOscillation L (parameters p) x j := rfl
theorem certificate_eq {N K : ℕ} (L : SFLean.Full.Challenge.Stiffness.Paths.Length) (p : SFLean.Full.Challenge.Stiffness.Thermal.Parameters)
    (v : Fin 3 → Fin K) (x : SFLean.Full.Challenge.Stiffness.Paths.ConfigurationPath N L) :
    SFLean.Full.Challenge.Stiffness.Thermal.certificate L p v x = SFLean.Full.ThermalLocal.certificate L (parameters p) v x := rfl
theorem cubicMean_integrable : MeasureTheory.Integrable
    (fun w => (1 + 12 * SFLean.Full.Challenge.Stiffness.Thermal.wienerSize w)^3) (SFLean.Full.Challenge.Stiffness.Paths.independentNoise 1) :=
  SFLean.Full.ThermalLocal.cubic_mean_integrable
end StiffnessCopy
namespace NCRICopy
def parameters (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
def parametersBack (p : SFLean.Full.ThermalLocal.Parameters) : SFLean.Full.Challenge.NCRI.Thermal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
theorem parameters_left (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) : parametersBack (parameters p) = p := rfl
theorem parameters_right (p : SFLean.Full.ThermalLocal.Parameters) : parameters (parametersBack p) = p := rfl
theorem radius_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.radius p = SFLean.Full.ThermalLocal.radius (parameters p) := rfl
theorem closeScale_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.closeScale p = SFLean.Full.ThermalLocal.closeScale (parameters p) := rfl
theorem oscillationBound_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.oscillationBound p = SFLean.Full.ThermalLocal.oscillationBound (parameters p) := rfl
theorem endpointScale_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.endpointScale p = SFLean.Full.ThermalLocal.endpointScale (parameters p) := rfl
theorem endpointDuration_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.endpointDuration p = SFLean.Full.ThermalLocal.endpointDuration (parameters p) := rfl
theorem halfMesh_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.halfMesh p = SFLean.Full.ThermalLocal.halfMesh (parameters p) := rfl
theorem meshCount_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.meshCount p = SFLean.Full.ThermalLocal.meshCount (parameters p) := rfl
theorem meshDuration_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.meshDuration p = SFLean.Full.ThermalLocal.meshDuration (parameters p) := rfl
theorem endpointTime_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.endpointTime p = SFLean.Full.ThermalLocal.endpointTime (parameters p) := rfl
theorem legEndpointTime_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) :
    SFLean.Full.Challenge.NCRI.Thermal.legEndpointTime p = SFLean.Full.ThermalLocal.legEndpointTime (parameters p) := rfl
theorem clampTime_eq : @SFLean.Full.Challenge.NCRI.Thermal.clampTime = @SFLean.Full.ThermalLocal.clampTime := rfl
theorem reverse_eq : @SFLean.Full.Challenge.NCRI.Thermal.reverse = @SFLean.Full.ThermalLocal.reverse := rfl
theorem interval_eq : @SFLean.Full.Challenge.NCRI.Thermal.interval = @SFLean.Full.ThermalLocal.interval := rfl
theorem meshTime_eq : @SFLean.Full.Challenge.NCRI.Thermal.meshTime = @SFLean.Full.ThermalLocal.meshTime := rfl
theorem meshLift_eq : @SFLean.Full.Challenge.NCRI.Thermal.meshLift = @SFLean.Full.ThermalLocal.meshLift := rfl
theorem euclideanDiameterMap_eq : @SFLean.Full.Challenge.NCRI.Thermal.euclideanDiameterMap = @SFLean.Full.ThermalLocal.euclideanDiameterMap := rfl
theorem euclideanDiameter_eq : @SFLean.Full.Challenge.NCRI.Thermal.euclideanDiameter = @SFLean.Full.ThermalLocal.euclideanDiameter := rfl
theorem liftedDiameter_eq : @SFLean.Full.Challenge.NCRI.Thermal.liftedDiameter = @SFLean.Full.ThermalLocal.liftedDiameter := rfl
theorem cellCenter_eq : @SFLean.Full.Challenge.NCRI.Thermal.cellCenter = @SFLean.Full.ThermalLocal.cellCenter := rfl
theorem cell_eq : @SFLean.Full.Challenge.NCRI.Thermal.cell = @SFLean.Full.ThermalLocal.cell := rfl
theorem starts_eq : @SFLean.Full.Challenge.NCRI.Thermal.starts = @SFLean.Full.ThermalLocal.starts := rfl
theorem closeLabels_eq : @SFLean.Full.Challenge.NCRI.Thermal.closeLabels = @SFLean.Full.ThermalLocal.closeLabels := rfl
theorem visits_eq : @SFLean.Full.Challenge.NCRI.Thermal.visits = @SFLean.Full.ThermalLocal.visits := rfl
theorem visitors_eq : @SFLean.Full.Challenge.NCRI.Thermal.visitors = @SFLean.Full.ThermalLocal.visitors := rfl
theorem longVisitors_eq : @SFLean.Full.Challenge.NCRI.Thermal.longVisitors = @SFLean.Full.ThermalLocal.longVisitors := rfl
theorem wienerSize_eq : @SFLean.Full.Challenge.NCRI.Thermal.wienerSize = @SFLean.Full.ThermalLocal.wienerSize := rfl
theorem cubicWienerMean_eq : @SFLean.Full.Challenge.NCRI.Thermal.cubicWienerMean = @SFLean.Full.ThermalLocal.cubicWienerMean := rfl
theorem meanCost_eq : @SFLean.Full.Challenge.NCRI.Thermal.meanCost = @SFLean.Full.ThermalLocal.meanCost := rfl
theorem regularityThreshold_eq : @SFLean.Full.Challenge.NCRI.Thermal.regularityThreshold = @SFLean.Full.ThermalLocal.regularityThreshold := rfl
theorem SpatialConstants_eq : @SFLean.Full.Challenge.NCRI.Thermal.SpatialConstants = @SFLean.Full.ThermalLocal.SpatialConstants := rfl
theorem regularLift_eq (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters) (x : C(SFLean.Full.Challenge.NCRI.Paths.Time, SFLean.Full.Challenge.NCRI.Paths.R3)) :
    SFLean.Full.Challenge.NCRI.Thermal.regularLift p x = SFLean.Full.ThermalLocal.regularLift (parameters p) x := rfl
theorem regular_eq (L : SFLean.Full.Challenge.NCRI.Paths.Length) (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.NCRI.Paths.Time, SFLean.Full.Challenge.NCRI.Paths.Torus L)) :
    SFLean.Full.Challenge.NCRI.Thermal.regular L p x = SFLean.Full.ThermalLocal.regular L (parameters p) x := rfl
theorem meshOscillation_eq (L : SFLean.Full.Challenge.NCRI.Paths.Length) (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters)
    (x : C(SFLean.Full.Challenge.NCRI.Paths.Time, SFLean.Full.Challenge.NCRI.Paths.Torus L)) (j : Fin (SFLean.Full.Challenge.NCRI.Thermal.meshCount p)) :
    SFLean.Full.Challenge.NCRI.Thermal.meshOscillation L p x j = SFLean.Full.ThermalLocal.meshOscillation L (parameters p) x j := rfl
theorem certificate_eq {N K : ℕ} (L : SFLean.Full.Challenge.NCRI.Paths.Length) (p : SFLean.Full.Challenge.NCRI.Thermal.Parameters)
    (v : Fin 3 → Fin K) (x : SFLean.Full.Challenge.NCRI.Paths.ConfigurationPath N L) :
    SFLean.Full.Challenge.NCRI.Thermal.certificate L p v x = SFLean.Full.ThermalLocal.certificate L (parameters p) v x := rfl
theorem cubicMean_integrable : MeasureTheory.Integrable
    (fun w => (1 + 12 * SFLean.Full.Challenge.NCRI.Thermal.wienerSize w)^3) (SFLean.Full.Challenge.NCRI.Paths.independentNoise 1) :=
  SFLean.Full.ThermalLocal.cubic_mean_integrable
end NCRICopy
end SFLean.Full.Challenge.CorrespondenceSCThermal
