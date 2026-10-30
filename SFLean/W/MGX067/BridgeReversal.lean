module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.W.PATH011.BridgeSymmetries
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX067
open SFLean.Full.Defs SFLean.Full.Magnetic

def reversePath (N : ℕ) : Paths.ContainerPath N ≃ᵐ Paths.ContainerPath N where
  toFun := ContinuousMap.compCLM ℝ (Paths.Start N) OAI.HardSphere.Wiener.reverseTime
  invFun := ContinuousMap.compCLM ℝ (Paths.Start N) OAI.HardSphere.Wiener.reverseTime
  left_inv x := by ext t; simp [ContinuousMap.compCLM_apply]
  right_inv x := by ext t; simp [ContinuousMap.compCLM_apply]
  measurable_toFun := (ContinuousMap.compCLM ℝ (Paths.Start N)
    OAI.HardSphere.Wiener.reverseTime).continuous.measurable
  measurable_invFun := (ContinuousMap.compCLM ℝ (Paths.Start N)
    OAI.HardSphere.Wiener.reverseTime).continuous.measurable

theorem reversePath_apply (N : ℕ) (x : Paths.ContainerPath N) (t : Paths.Time) :
    reversePath N x t = x (OAI.HardSphere.Wiener.reverseTime t) := rfl

theorem piece_reverse {N : ℕ} (x : Paths.ContainerPath N) :
    piece x Paths.oneTime Paths.zeroTime = reversePath N x := by
  apply ContinuousMap.ext
  intro t
  change x (clampTime ((1-t.val)*1+t.val*0)) =
    x (OAI.HardSphere.Wiener.reverseTime t)
  congr 1
  apply Subtype.ext
  change min 1 (max 0 ((1-t.val)*1+t.val*0)) = 1-t.val
  have h₀ : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have h₁ : 1-t.val ≤ 1 := sub_le_self _ t.property.1
  simp only [mul_one, mul_zero, add_zero, max_eq_right h₀, min_eq_right h₁]

theorem affinePaths_reverse (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N)
    (b : PATH011.BridgeCoordinates N) :
    PATH011.affinePaths N β Y X (PATH011.reverseCoordinates N b) =
      reversePath N (PATH011.affinePaths N β X Y b) := by
  ext t i c
  change Y i c + t.val * (X i c - Y i c) +
      Real.sqrt (2*β.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime t) =
    X i c + (1-t.val) * (Y i c-X i c) +
      Real.sqrt (2*β.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime t)
  ring

theorem normalizedBridge_reverse (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    (Paths.normalizedEuclideanBridge N β X Y).map (reversePath N) =
      Paths.normalizedEuclideanBridge N β Y X := by
  rw [PATH011.normalized_bridge_coordinates, PATH011.normalized_bridge_coordinates,
    Measure.map_map (reversePath N).measurable (PATH011.continuous_affinePaths N β X Y).measurable]
  have h := congrArg (fun μ => μ.map (PATH011.affinePaths N β Y X))
    (PATH011.reverseCoordinates_preserving N).map_eq
  rw [Measure.map_map (PATH011.continuous_affinePaths N β Y X).measurable
    (PATH011.reverseCoordinates_preserving N).measurable] at h
  refine Eq.trans ?_ h
  apply congrArg (fun f => (PATH011.coordinateLaw N).map f)
  funext b
  exact (affinePaths_reverse N β X Y b).symm

theorem endpointWeight_reverse (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    Paths.endpointWeight N β X Y = Paths.endpointWeight N β Y X := by
  unfold Paths.endpointWeight
  apply Finset.prod_congr rfl
  intro i _
  simp only [Paths.heatDensity, norm_sub_rev]

theorem euclideanBridge_reverse (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    (Paths.euclideanBridge N β X Y).map (reversePath N) =
      Paths.euclideanBridge N β Y X := by
  rw [Paths.euclideanBridge, Measure.map_smul _ (reversePath N).measurable.aemeasurable,
    normalizedBridge_reverse, endpointWeight_reverse, Paths.euclideanBridge]

theorem timeLaw_eq : timeLaw = (MeasureSpace.volume : Measure Paths.Time) := by
  have hclamp : Measurable clampTime := by unfold clampTime; fun_prop
  have hleft : (clampTime ∘ (Subtype.val : Paths.Time → ℝ)) = id := by
    funext s
    apply Subtype.ext
    change min 1 (max 0 s.val) = s.val
    rw [max_eq_right s.property.1, min_eq_right s.property.2]
  unfold timeLaw
  rw [show Operators.realLebesgue = (MeasureSpace.volume : Measure ℝ) from
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    ← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map hclamp measurable_subtype_coe, hleft, Measure.map_id]

theorem timeLaw_reverse :
    MeasurePreserving OAI.HardSphere.Wiener.reverseTime timeLaw timeLaw := by
  rw [timeLaw_eq]
  exact unitInterval.measurePreserving_symm

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  rw [timeLaw_eq]
  infer_instance

theorem bridgePotential_integrable (p : Problem) (hp : Valid p)
    (x : Paths.ContainerPath p.N) :
    Integrable (fun t => p.potential (Paths.projectConfiguration p.N p.M (x t))) timeLaw := by
  let := timeLaw_probability
  apply (integrable_const p.bound).mono'
  · exact (hp.2.2.2.1.comp (by
      unfold Paths.projectConfiguration Paths.project
      fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1
        (Paths.projectConfiguration p.N p.M (x t))

theorem integral_time_reverse (f : Paths.Time → ℝ) (_hf : Integrable f timeLaw) :
    (∫ t, f (OAI.HardSphere.Wiener.reverseTime t) ∂timeLaw) = ∫ t, f t ∂timeLaw :=
  timeLaw_reverse.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding f

end SFLean.Full.W.MGX067
