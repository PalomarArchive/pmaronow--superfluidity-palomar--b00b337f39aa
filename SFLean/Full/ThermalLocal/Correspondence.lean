module

public import SFLean.Full.ThermalLocal.Vocabulary
public import SFLean.Full.Defs.Paths.LiftNodes
public import OAI.Analysis.HardSphere.Allocation.CertificateTrialGeometry

@[expose] public section

/-! Dictionary with openai/math@1581d4cb (Apache-2.0), with lifted tests retained. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def oneCurve {L : Length} (x : C(Time, Torus L)) : ConfigurationPath 1 L :=
  ⟨fun s _ => x s, by fun_prop⟩
def liftCoordinates {L : Length} (x : C(Time, Torus L)) :
    OAI.HardSphere.PathCutoff.EuclideanPath :=
  fun j => ⟨fun s => liftedPath L x s j, by fun_prop⟩

def LiftDiameterCorrespondenceStatement : Prop :=
  ∀ (L : Length) (x : C(Time, Torus L)) (a b : Time),
    liftedDiameter L a b x = OAI.HardSphere.PathCutoff.liftedDiameter a b (liftCoordinates x)
def SmallDiameterCorrespondenceStatement : Prop :=
  ∀ (L : Length) (x : C(Time, Torus L)) (a b : Time) (R : ℝ), R < L.val/2 →
    (liftedDiameter L a b x ≤ R ↔
      OAI.HardSphere.PathCutoff.intervalDiameter a b (oneCurve x) ≤ R)
def RegularCorrespondenceStatement : Prop :=
  ∀ (L : Length) (p : Parameters), GeometryConditions L p →
    ∀ x : C(Time, Torus L), regular L p x ↔
      OAI.HardSphere.PathCutoff.Regular (meshCount p) (radius p) (oscillationBound p)
        p.Creg (endpointTime p) (endpointScale p) (oneCurve x)
def CloseLabelsCorrespondenceStatement : Prop :=
  ∀ (N : ℕ) [Nontrivial (Fin N)] (L : Length) (s : ℝ) (c : Torus L)
    (X : Configuration N L), closeLabels L s c X = OAI.HardSphere.localCloseLabels L s c X
def CertificateCorrespondenceStatement : Prop :=
  ∀ (N K : ℕ) [Nontrivial (Fin N)] (L : Length) (p : Parameters),
    GeometryConditions L p → ∀ (v : Fin 3 → Fin K) (x : ConfigurationPath N L),
    certificate L p v x ↔
      OAI.HardSphere.Groups.Certificate (meshCount p) (radius p) (oscillationBound p)
        p.Creg (endpointScale p) (closeScale p) p.ell p.theta p.H p.D (endpointTime p) v x
def EligibilityCorrespondenceStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters), GeometryConditions L p →
    ∀ (v : Fin 3 → Fin K) (x : ConfigurationPath N L) (i : Fin N),
    eligible L p v i x ↔
      OAI.HardSphere.Groups.Eligible (meshCount p) (radius p) (oscillationBound p)
        p.Creg (endpointScale p) (closeScale p) (endpointTime p) v i x

theorem meshCount_pos {L : Length} {p : Parameters} (hp : GeometryConditions L p) :
    0 < meshCount p := by
  have hr : 0 < radius p := div_pos hp.2.1 hp.1
  have hn : 0 < halfMesh p := Nat.ceil_pos.mpr (div_pos hp.2.2.1 (sq_pos_of_pos hr))
  exact Nat.add_pos_left hn _

theorem liftCoordinates_isLift (L : Length) (x : C(Time, Torus L)) :
    OAI.HardSphere.PathCutoff.IsPathLift (oneCurve x) (liftCoordinates x) := by
  obtain ⟨z,hz⟩ := SFLean.Full.Defs.Paths.lift_exists L x
  have h := Classical.epsilon_spec (p := isLift L x) ⟨z,hz⟩
  exact fun j s => h s j

theorem lift_diameter_correspondence : LiftDiameterCorrespondenceStatement := by
  intro L x a b
  rfl

theorem small_diameter_correspondence : SmallDiameterCorrespondenceStatement := by
  intro L x a b R hR
  exact (OAI.HardSphere.PathCutoff.interval_small_iff_lifted_small
    (liftCoordinates_isLift L x) a b hR).symm

theorem regular_correspondence : RegularCorrespondenceStatement := by
  intro L p hp x
  have hr : 0 < radius p := div_pos hp.2.1 hp.1
  have hq : (0:ℝ) < meshCount p := by exact_mod_cast meshCount_pos hp
  have h := OAI.HardSphere.PathCutoff.regular_lifted_iff (m := meshCount p) (C := p.Creg)
    (liftCoordinates_isLift L x) (endpointTime p) hr
    (by simpa [mul_comm] using hp.2.2.2.2.2.1) hp.2.2.2.2.2.2.1
  rw [h]
  change (_ ∧ (meshCount p : ℝ)⁻¹ * _ ≤ p.Creg ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
  have havg (S : ℝ) : (meshCount p : ℝ)⁻¹ * S ≤ p.Creg ↔ S ≤ p.Creg * (meshCount p : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hq]
  simp only [havg]
  tauto

theorem close_labels_correspondence : CloseLabelsCorrespondenceStatement := by
  classical
  intro N _ L s c X
  ext i
  simp only [closeLabels, OAI.HardSphere.localCloseLabels, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hn : (∃ j : Fin N, j ≠ i ∧ torusDistance L (X i) (X j) ≤ s) ↔
      OAI.HardSphere.nearestParticleDistance L X i ≤ s := by
    constructor
    · rintro ⟨j,hji,hj⟩
      exact (OAI.HardSphere.nearestParticleDistance_le L X i j hji).trans hj
    · intro h
      exact ⟨OAI.HardSphere.nearestLabel L X i,
        OAI.HardSphere.nearestLabel_ne L X i, h⟩
  exact and_congr Iff.rfl hn

theorem visitors_eq {N : ℕ} (L : Length) (c : Torus L) (x : ConfigurationPath N L) :
    visitors L c x = OAI.HardSphere.Groups.visitors c x := rfl

theorem longVisitors_eq {N : ℕ} (L : Length) (c : Torus L) (x : ConfigurationPath N L)
    (hL : 2 < L.val) : longVisitors L c x = OAI.HardSphere.Groups.longVisitors c x := by
  classical
  ext i
  have h := small_diameter_correspondence L (particlePath N L x i) zeroTime oneTime 1
    (by linarith)
  have he : oneCurve (particlePath N L x i) = OAI.HardSphere.onePathAt i x := rfl
  rw [he] at h
  simp only [longVisitors, OAI.HardSphere.Groups.longVisitors, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact and_congr Iff.rfl (by
    have hz : zeroTime = (0 : Time) := by apply Subtype.ext; rfl
    have ho : oneTime = (1 : Time) := by apply Subtype.ext; rfl
    simpa only [hz, ho, not_le] using not_congr h)

theorem certificate_correspondence : CertificateCorrespondenceStatement := by
  intro N K _ L p hp v x
  have hreg (i : Fin N) := regular_correspondence L p hp (particlePath N L x i)
  have hlong := longVisitors_eq L (cellCenter L v) x hp.2.2.2.2.2.2.2
  have hY := close_labels_correspondence N L (closeScale p) (cellCenter L v) (x zeroTime)
  have hZ := close_labels_correspondence N L (closeScale p) (cellCenter L v) (x oneTime)
  simp only [certificate, hY, hZ, visitors_eq, hlong, hreg]
  constructor
  · rintro ⟨hl,hy,hz,hv,hr,ht⟩
    exact ⟨hl,hy,hz,hv,hr,ht⟩
  · intro h
    exact ⟨h.low,h.closeY,h.closeZ,h.visit,h.regular,h.long⟩

theorem eligibility_correspondence : EligibilityCorrespondenceStatement := by
  intro N K L p hp v x i
  have hreg := regular_correspondence L p hp (particlePath N L x i)
  simp only [eligible, hreg, OAI.HardSphere.Groups.Eligible,
    OAI.HardSphere.Groups.EndpointEligible, OAI.HardSphere.Groups.Confined]
  tauto

theorem eligibleLabels_eq {N K : ℕ} (L : Length) (p : Parameters)
    (hp : GeometryConditions L p) (v : Fin 3 → Fin K) (x : ConfigurationPath N L) :
    eligibleLabels L p v x = OAI.HardSphere.Groups.eligibleList (meshCount p) (radius p)
      (oscillationBound p) p.Creg (endpointScale p) (closeScale p) (endpointTime p) v x := by
  classical
  ext i
  simp only [eligibleLabels, OAI.HardSphere.Groups.eligibleList, Finset.mem_filter,
    Finset.mem_univ, true_and, eligibility_correspondence N K L p hp v x i]

end SFLean.Full.ThermalLocal
