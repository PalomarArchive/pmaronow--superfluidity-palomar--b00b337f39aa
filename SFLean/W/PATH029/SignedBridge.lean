module

public import SFLean.Full.Winding.MomentNodes
public import SFLean.W.PATH029.ScalarSymmetry

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH029

open SFLean.Full.Defs.Paths SFLean.Full.Winding

def signedNoise (N : ℕ) (S : SignedPermutation) (ω : Direction N → Noise) :
    Direction N → Noise :=
  fun d => flipNoise (S.2 d.2) (ω (d.1, S.1 d.2))

lemma signedNoise_preserving (N : ℕ) (S : SignedPermutation) :
    MeasurePreserving (signedNoise N S) (independentNoise N) (independentNoise N) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hperm : MeasurePreserving
      (fun ω : Direction N → Noise => fun d => ω (d.1, S.1 d.2))
      (independentNoise N) (independentNoise N) := by
    have h := measurePreserving_piCongrLeft (fun _ : Direction N => noiseLaw)
      ((Equiv.refl (Fin N)).prodCongr S.1).symm
    convert h using 1
    · simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rfl
    · rfl
    · rfl
  have hflip := measurePreserving_pi (fun _ : Direction N => noiseLaw)
    (fun _ : Direction N => noiseLaw) (fun d => flipNoise_preserving (S.2 d.2))
  exact hflip.comp hperm

lemma euclideanPaths_signedNoise (N : ℕ) (β : Duration) (S : SignedPermutation)
    (X Y : Start N) (ω : Direction N → Noise) :
    signedEuclideanPath N S (euclideanPaths N β X Y ω) =
      euclideanPaths N β (fun i => signedAction S (X i))
        (fun i => signedAction S (Y i)) (signedNoise N S ω) := by
  ext t i c
  change (if S.2 c then (-1 : ℝ) else 1) *
      (X i (S.1 c) + t.val * (Y i (S.1 c) - X i (S.1 c)) +
        Real.sqrt (2 * β.val) * bridge (ω (i, S.1 c)) t) =
    (if S.2 c then (-1 : ℝ) else 1) * X i (S.1 c) +
      t.val * ((if S.2 c then (-1 : ℝ) else 1) * Y i (S.1 c) -
        (if S.2 c then (-1 : ℝ) else 1) * X i (S.1 c)) +
      Real.sqrt (2 * β.val) * bridge (flipNoise (S.2 c) (ω (i, S.1 c))) t
  rw [bridge_flipNoise]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

lemma measurable_signedEuclideanPath (N : ℕ) (S : SignedPermutation) :
    Measurable (signedEuclideanPath N S) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => fun i =>
    signedAction S (p.1 p.2 i))
  unfold signedAction
  fun_prop

lemma normalizedEuclideanBridge_signed (N : ℕ) (β : Duration) (S : SignedPermutation)
    (X Y : Start N) :
    (normalizedEuclideanBridge N β X Y).map (signedEuclideanPath N S) =
      normalizedEuclideanBridge N β (fun i => signedAction S (X i))
        (fun i => signedAction S (Y i)) := by
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (measurable_signedEuclideanPath N S)
    (measurable_euclideanPaths N β X Y)]
  have hcomp : signedEuclideanPath N S ∘ euclideanPaths N β X Y =
      euclideanPaths N β (fun i => signedAction S (X i))
        (fun i => signedAction S (Y i)) ∘ signedNoise N S := by
    funext ω
    exact euclideanPaths_signedNoise N β S X Y ω
  rw [hcomp, ← Measure.map_map (measurable_euclideanPaths N β _ _)
    (signedNoise_preserving N S).measurable, (signedNoise_preserving N S).map_eq]

lemma signedAction_sub (S : SignedPermutation) (x y : R3) :
    signedAction S (x - y) = signedAction S x - signedAction S y := by
  ext c
  change _ * (x (S.1 c) - y (S.1 c)) = _ * x (S.1 c) - _ * y (S.1 c)
  ring

lemma signedAction_norm_sq (S : SignedPermutation) (x : R3) :
    ‖signedAction S x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ c, (signedAction S x c) ^ 2 = ∑ c, (x (S.1 c)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro c _
      change ((if S.2 c then (-1 : ℝ) else 1) * x (S.1 c)) ^ 2 = _
      cases S.2 c <;> simp
    _ = ∑ c, x c ^ 2 := Equiv.sum_comp S.1 (fun c => x c ^ 2)

lemma endpointWeight_signed (N : ℕ) (β : Duration) (S : SignedPermutation)
    (X Y : Start N) :
    endpointWeight N β (fun i => signedAction S (X i))
      (fun i => signedAction S (Y i)) = endpointWeight N β X Y := by
  unfold endpointWeight heatDensity
  simp only [← signedAction_sub, signedAction_norm_sq]

theorem SignedBridgeStatement_holds : SFLean.Full.Winding.SignedBridgeStatement := by
  intro N β S X Y
  unfold euclideanBridge
  rw [Measure.map_smul _ (measurable_signedEuclideanPath N S).aemeasurable,
    normalizedEuclideanBridge_signed, endpointWeight_signed]

end SFLean.Full.W.PATH029
