module

public import SFLean.Full.ThermalLocal.Nodes
public import SFLean.Full.ThermalLocal.Correspondence
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.SupplyIntegral

@[expose] public section

/-! Literal bridge laws and Euclidean confinement versus the donor representation. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def MeanCostCorrespondenceStatement : Prop :=
  meanCost = OAI.HardSphere.PathCutoff.meanCost
def TrialLawCorrespondenceStatement : Prop :=
  ∀ (t : ℝ) (y z u : Point), trialLaw t y z u = OAI.HardSphere.Bridge.trialKernel t y z u
def ReferenceLawCorrespondenceStatement : Prop :=
  ∀ (t : ℝ) (y z : Point), referenceLaw t y z =
    OAI.HardSphere.Bridge.law.map (OAI.HardSphere.Bridge.leg (2*t) y z)
def TrialCutoffCorrespondenceStatement : Prop :=
  ∀ (L : Length) (p : Parameters), GeometryConditions L p → 50 < L.val →
    ∀ (c : Point) (f : Curve), f ∈ trialCutoff p c ↔
      OAI.HardSphere.Bridge.TrialCutoff L (halfMesh p) (radius p) (oscillationBound p)
        p.Creg (legEndpointTime p) (endpointScale p) c f
def SuccessCorrespondenceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (p : Parameters), GeometryConditions L p → 50 < L.val →
    ∀ (c : Point) (x : ConfigurationPath N L) (i : Fin N),
    success L p c x i = OAI.HardSphere.Bridge.SuccessExcept (halfMesh p) (radius p)
      (oscillationBound p) p.Creg (endpointScale p) (legEndpointTime p) c
        (fun j => OAI.HardSphere.onePathAt j x) i

theorem zeroTime_eq_zero : zeroTime = (0 : Time) := by apply Subtype.ext; rfl
theorem oneTime_eq_one : oneTime = (1 : Time) := by apply Subtype.ext; rfl

theorem bridgeNoiseLaw_eq : bridgeNoiseLaw = OAI.HardSphere.Bridge.law := by
  unfold bridgeNoiseLaw OAI.HardSphere.Bridge.law
  rw [SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]

theorem coordinateLebesgue_eq : coordinateLebesgue = (volume : Measure Point) := by
  change Measure.pi (fun _ : Fin 3 => StieltjesFunction.id.measure) =
    Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
  rw [← Real.volume_eq_stieltjes_id]

theorem pin_eq (f : C(Time, ℝ)) : pin f = OAI.HardSphere.Bridge.center f := by
  unfold pin OAI.HardSphere.Bridge.center
  rw [zeroTime_eq_zero, oneTime_eq_one]
  rfl

theorem trialCurve_eq (t : ℝ) (y z u : Point) (β : BridgeNoise × BridgeNoise) :
    trialCurve t y z u β = OAI.HardSphere.Bridge.trialPath t y z u β := by
  have hp : pinned = OAI.HardSphere.Bridge.pinned := funext fun β => funext fun j => pin_eq (β j)
  simp only [trialCurve, hp]
  rfl

theorem trial_law_correspondence : TrialLawCorrespondenceStatement := by
  intro t y z u
  rw [OAI.HardSphere.Bridge.trialKernel_apply, trialLaw, bridgeNoiseLaw_eq]
  congr 1

theorem reference_law_correspondence : ReferenceLawCorrespondenceStatement := by
  intro t y z
  rw [referenceLaw, bridgeNoiseLaw_eq]
  rfl

theorem clampTime_val {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : (clampTime a).val = a := by
  simp only [clampTime, max_eq_right ha, min_eq_right ha']

theorem legEndpointTime_val {L : Length} {p : Parameters} (hp : GeometryConditions L p) :
    (legEndpointTime p).val = p.D⁻¹/p.t :=
  clampTime_val (div_nonneg (inv_nonneg.mpr hp.1.le) hp.2.2.1.le)
    ((div_le_one hp.2.2.1).mpr hp.2.2.2.2.1)

theorem endpointTime_eq_prefix {L : Length} {p : Parameters} (hp : GeometryConditions L p) :
    endpointTime p = OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime (legEndpointTime p) := by
  have h0 : 0 ≤ p.D⁻¹/(2*p.t) :=
    div_nonneg (inv_nonneg.mpr hp.1.le) (mul_nonneg (by norm_num) hp.2.2.1.le)
  have h1 : p.D⁻¹/(2*p.t) ≤ 1 := by
    apply (div_le_one (by linarith [hp.2.2.1])).mpr
    linarith [hp.2.2.2.2.1, hp.2.2.1]
  apply Subtype.ext
  change (clampTime (p.D⁻¹/(2*p.t))).val = (1/2:ℝ)*(legEndpointTime p).val
  rw [clampTime_val h0 h1, legEndpointTime_val hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem legEndpointTime_physical {L : Length} {p : Parameters} (hp : GeometryConditions L p) :
    p.t*(legEndpointTime p).val = p.D⁻¹ := by
  rw [legEndpointTime_val hp]
  field_simp [hp.1.ne', hp.2.2.1.ne']

theorem euclidean_norm_eq (x : Point) : ‖euclideanPoint x‖ = Real.sqrt (∑ j, x j^2) := by
  simp [euclideanPoint, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

theorem pi_norm_le_euclidean (x : Point) : ‖x‖ ≤ ‖euclideanPoint x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  exact PiLp.norm_apply_le (euclideanPoint x) j

theorem local_distance_eq (L : Length) (x c : Point) (hx : ‖x-c‖ ≤ 10) (hL : 50 < L.val) :
    torusDistance L (projectPoint L x) (projectPoint L c) = ‖euclideanPoint (x-c)‖ := by
  rw [euclidean_norm_eq]
  unfold torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : |x j-c j| ≤ 10 := (norm_le_pi_norm (x-c) j).trans hx
  have he := OAI.HardSphere.Bridge.scalar_dist_eq (L := L) (x j) (c j) (by linarith)
  change dist (x j : AddCircle L.val) (c j : AddCircle L.val)^2 = (x j-c j)^2
  rw [he, sq_abs]

theorem confinement_correspondence (L : Length) (hL : 50 < L.val) (c : Point) (f : Curve) :
    (∀ s : Time, ‖euclideanPoint (f s-c)‖ ≤ 10) ↔ OAI.HardSphere.Bridge.TrialConfined L c f := by
  constructor
  · intro h s
    have hi := (pi_norm_le_euclidean (f s-c)).trans (h s)
    exact ⟨hi, (local_distance_eq L (f s) c hi hL).trans_le (h s)⟩
  · intro h s
    rw [← local_distance_eq L (f s) c (h s).1 hL]
    exact (h s).2

theorem regularLift_correspondence (L : Length) (p : Parameters) (hp : GeometryConditions L p)
    (f : Curve) : regularLift p (euclideanCurve f) ↔
      OAI.HardSphere.PathCutoff.Regular (meshCount p) (radius p) (oscillationBound p)
        p.Creg (endpointTime p) (endpointScale p) (OAI.HardSphere.Bridge.projectCurve L f) := by
  have hr : 0 < radius p := div_pos hp.2.1 hp.1
  have hq : (0:ℝ) < meshCount p := by exact_mod_cast meshCount_pos hp
  rw [OAI.HardSphere.PathCutoff.regular_lifted_iff (m := meshCount p) (C := p.Creg)
    (OAI.HardSphere.Bridge.projectCurve_lift L f) (endpointTime p) hr
      (by simpa [mul_comm] using hp.2.2.2.2.2.1) hp.2.2.2.2.2.2.1]
  change (_ ∧ (meshCount p : ℝ)⁻¹ * _ ≤ p.Creg ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
  have havg (S : ℝ) : (meshCount p : ℝ)⁻¹ * S ≤ p.Creg ↔ S ≤ p.Creg * (meshCount p : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hq]
  simp only [havg]
  tauto

theorem trial_cutoff_correspondence : TrialCutoffCorrespondenceStatement := by
  intro L p hp hL c f
  exact and_congr ((regularLift_correspondence L p hp f).trans (by rw [endpointTime_eq_prefix hp]; rfl))
    (confinement_correspondence L hL c f)

theorem success_correspondence : SuccessCorrespondenceStatement := by
  intro N L p hp hL c x i
  ext f
  simp only [success, OAI.HardSphere.Bridge.SuccessExcept, mem_ofPred_eq,
    trial_cutoff_correspondence L p hp hL c f]
  rfl

theorem trial_law_probability : TrialLawProbabilityStatement := by
  intro t _ y z u
  rw [trial_law_correspondence, reference_law_correspondence]
  constructor <;> infer_instance

end SFLean.Full.ThermalLocal
