module

public import SFLean.Full.ThermalLocal.Challenge
public import SFLean.Full.ThermalLocal.BridgeAssembly
public import SFLean.Full.ThermalLocal.BridgeProofs
public import SFLean.Full.ThermalLocal.CollisionScale
public import SFLean.Full.ThermalLocal.ContainerAssembly
public import SFLean.Full.ThermalLocal.ContainerTransfer
public import SFLean.Full.ThermalLocal.ContainerMeasurable

@[expose] public section

/-! Closed torus package, with the remaining Euclidean writer obligations explicit. -/
namespace SFLean.Full.ThermalLocal

theorem single_trial_collision : SingleTrialCollisionStatement :=
  assemble_single_trial trial_mesh_collision collision_scale

theorem single_reference_collision : SingleReferenceCollisionStatement :=
  assemble_single_reference reference_mesh_collision collision_scale

theorem local_package : LocalPackageStatement :=
  ⟨certificate_measurable, eligibility_measurable, certificate_eligible_count,
    certificate_start_bound, joint_bound_monotone, threshold_positive,
    spatial_constants_inhabited, useful_labels, single_trial_collision, single_reference_collision,
    collision_normalization⟩

theorem thermal_local (hchart : FiniteContainerChartStatement)
    (hevents : ContainerCertificateProjectionStatement) : ThermalLocalStatement :=
  ⟨local_package,container_measurable,
    assemble_container hchart hevents container_useful_projection,container_wall_survival⟩

end SFLean.Full.ThermalLocal
