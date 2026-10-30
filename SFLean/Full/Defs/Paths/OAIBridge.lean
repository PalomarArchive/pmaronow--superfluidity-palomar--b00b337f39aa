module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import OAI.Analysis.HardSphere.Bridges.GaussianMixture

@[expose] public section

/-! Non-Challenge correspondence with openai/math@1581d4cb (Apache-2.0).
The Challenge vocabulary imports no OAI modules. This adapter permits reuse of
the proved Gaussian series and physical generator-Δ bridge facts.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Defs.Paths.OAIBridge
open SFLean.Full.Defs.Paths

def WienerCorrespondenceStatement : Prop :=
  noiseLaw = OAI.HardSphere.Wiener.law ∧
  wienerPath = OAI.HardSphere.Wiener.path ∧ wiener = OAI.HardSphere.Wiener.wiener
def BridgeCorrespondenceStatement : Prop :=
  bridge = OAI.HardSphere.Wiener.bridge ∧ bridgeLaw = OAI.HardSphere.Wiener.bridgeLaw
def ConfigurationPathCorrespondenceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ),
    allowed N L a = OAI.HardSphere.allowed N L a ∧
    survives N L a = OAI.HardSphere.staysAllowed N L a
def coordinatePaths (N : ℕ) (ω : Direction N → Noise) : OAI.HardSphere.CoordinatePaths N :=
  fun d => wienerPath (ω d)
def CoordinateWienerCorrespondenceStatement : Prop :=
  ∀ N : ℕ, (independentNoise N).map (coordinatePaths N) = OAI.HardSphere.coordinateWiener N
def physicalWienerPath (N : ℕ) (L : Length) (β : Duration)
    (ω : Direction N → Noise) (X : Configuration N L) : ConfigurationPath N L :=
  ⟨fun t i c => X i c + ((Real.sqrt (2 * β.val) * wienerPath (ω (i,c)) t : ℝ) : AddCircle L.val),
    by fun_prop⟩
def PhysicalWienerCorrespondenceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (β : Duration) (ω : Direction N → Noise) (X : Configuration N L),
    physicalWienerPath N L β ω X = OAI.HardSphere.freeTrajectory N L β.val (coordinatePaths N ω) X
def forgetEuclidean (x : C(Time, R3)) : C(Time, Fin 3 → ℝ) :=
  ⟨fun t c => x t c, by fun_prop⟩
def PhysicalBridgeCorrespondenceStatement : Prop :=
  ∀ (β : Duration) (X Y : R3) (ω : Direction 1 → Noise),
    forgetEuclidean (containerParticlePath 1
      (euclideanPaths 1 β (fun _ => X) (fun _ => Y) ω) 0) =
    OAI.HardSphere.Bridge.leg β.val (fun c => X c) (fun c => Y c)
      (fun c => OAI.HardSphere.Wiener.bridge (ω (0,c)))
def PhysicalBridgeLawCorrespondenceStatement : Prop :=
  ∀ (β : Duration) (X Y : R3),
    (normalizedEuclideanBridge 1 β (fun _ => X) (fun _ => Y)).map
      (fun z => forgetEuclidean (containerParticlePath 1 z 0)) =
    OAI.HardSphere.Bridge.law.map
      (OAI.HardSphere.Bridge.leg β.val (fun c => X c) (fun c => Y c))

theorem wiener_correspondence : WienerCorrespondenceStatement := ⟨rfl, rfl, rfl⟩
theorem bridge_correspondence : BridgeCorrespondenceStatement := by
  have hb : bridge = OAI.HardSphere.Wiener.bridge := by
    have hone : oneTime = (1 : Time) := by ext; rfl
    funext ω
    ext t
    change wienerPath ω t - wienerPath ω oneTime * t.val = _
    rw [show wienerPath ω = OAI.HardSphere.Wiener.path ω from rfl]
    simpa only [hone, mul_comm] using (OAI.HardSphere.Wiener.bridge_apply ω t).symm
  exact ⟨hb, by rw [bridgeLaw, OAI.HardSphere.Wiener.bridgeLaw, hb]; rfl⟩

theorem configuration_path_correspondence : ConfigurationPathCorrespondenceStatement := by
  intro N L a
  have hdist (x y : Torus L) : torusDistance L x y = torusDistance L y x := by
    simp only [torusDistance, dist_comm]
  have ha : allowed N L a = OAI.HardSphere.allowed N L a := by
    ext X
    constructor
    · intro h i j hij
      exact h i j (ne_of_lt hij)
    · intro h i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact h i j hlt
      · rw [hdist]
        exact h j i hgt
  refine ⟨ha, ?_⟩
  ext x
  simp only [survives, OAI.HardSphere.staysAllowed, mem_ofPred_eq, Set.range_subset_iff, ha]

theorem physical_wiener_correspondence : PhysicalWienerCorrespondenceStatement := by
  intro N L β ω X
  rfl

theorem physical_bridge_correspondence : PhysicalBridgeCorrespondenceStatement := by
  intro β X Y ω
  ext t c
  change X c + t.val * (Y c - X c) + Real.sqrt (2 * β.val) * bridge (ω (0,c)) t = _
  rw [bridge_correspondence.1]
  change _ = (1 - t.val) * X c + t.val * Y c +
    Real.sqrt (2 * β.val) * OAI.HardSphere.Wiener.bridge (ω (0,c)) t
  ring

/-- The copied series and all scalar Gaussian projections are already proved in OAI. -/
theorem gaussian_series : GaussianSeriesStatement := by
  exact ⟨OAI.HardSphere.Wiener.measurable_path, OAI.HardSphere.Wiener.ae_summable_level,
    fun ω => ⟨OAI.HardSphere.Wiener.path_at_zero ω, OAI.HardSphere.Wiener.path_at_one ω⟩⟩
theorem bridge_projection : BridgeProjectionStatement := by
  intro n t c
  rw [bridge_correspondence.1]
  exact OAI.HardSphere.Wiener.bridge_projection_law c t

theorem coordinate_wiener_correspondence : CoordinateWienerCorrespondenceStatement := by
  intro N
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  unfold independentNoise coordinatePaths OAI.HardSphere.coordinateWiener
  rw [Measure.pi_map_pi (fun _ => measurable_wienerPath.aemeasurable)]
  rfl

theorem euclidean_endpoint : EuclideanEndpointStatement := by
  intro N β X Y
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  refine ⟨by unfold normalizedEuclideanBridge; infer_instance, ?_⟩
  have hevent : MeasurableSet {x : ContainerPath N | x zeroTime = X ∧ x oneTime = Y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  apply (ae_map_iff (measurable_euclideanPaths N β X Y).aemeasurable hevent).2
  apply ae_of_all
  intro ω
  have hzero : zeroTime = (0 : Time) := by ext; rfl
  have hone : oneTime = (1 : Time) := by ext; rfl
  constructor <;> ext i c <;>
    simp [euclideanPaths, bridge_correspondence.1, hzero, hone,
      OAI.HardSphere.Wiener.bridge_at_zero, OAI.HardSphere.Wiener.bridge_at_one]

theorem bridge_covariance : BridgeCovarianceStatement := by
  intro u v
  rw [bridge_correspondence.1]
  have hu := OAI.HardSphere.Wiener.bridge_eval_law u
  refine ⟨hu.hasGaussianLaw.memLp_two, ?_, OAI.HardSphere.Wiener.bridge_covariance u v⟩
  change (∫ ω, OAI.HardSphere.Wiener.bridge ω u ∂OAI.HardSphere.Wiener.law) = 0
  rw [hu.integral_eq, ProbabilityTheory.integral_id_gaussianReal]

end SFLean.Full.Defs.Paths.OAIBridge
