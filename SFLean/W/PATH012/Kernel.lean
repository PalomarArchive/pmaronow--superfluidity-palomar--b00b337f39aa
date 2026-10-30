module

public import SFLean.W.PATH012.Splitting
public import SFLean.W.PATH012.Tiling
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH012
open SFLean.Full.Defs.Paths

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  ext i c
  exact AddCircle.coe_equivIco (p := L.val) (a := 0)

theorem measurable_representative (N : ℕ) (L : Length) : Measurable (representative N L) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  apply measurable_pi_lambda
  intro i
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply measurable_pi_lambda
  intro c
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L.val 0).measurable.comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  ext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = (Y i c : AddCircle L.val)
  rw [AddCircle.coe_add]
  have hzero : ((L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = 0 := by
    apply (AddCircle.coe_eq_zero_iff L.val).2
    exact ⟨k i c, by simp [zsmul_eq_mul, mul_comm]⟩
  rw [hzero, add_zero]

theorem torusBridge_survives_eq_tsum (hd : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Start N) :
    torusBridge N L β X Y (survives N L a) =
      ∑' k : Sector N, euclideanBridge N β X (liftedEndpoint N L Y k)
        (liftedSurvival N L a) := by
  rw [torusBridge, Measure.sum_apply _ (hd.1 N L a).2.measurableSet]
  apply tsum_congr
  intro k
  exact Measure.map_apply (continuous_projectedPath N L).measurable
    (hd.1 N L a).2.measurableSet

theorem measurable_euclidean_killed (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun p : Start N × Start N =>
      euclideanBridge N β p.1 p.2 (liftedSurvival N L a)) :=
  (Measure.measurable_coe (measurableSet_liftedSurvival hd N L a)).comp (hm N β)

theorem measurable_torus_killed (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2 (survives N L a)) := by
  simp_rw [torusBridge_survives_eq_tsum hd]
  apply Measurable.ennreal_tsum
  intro k
  exact (measurable_euclidean_killed hm hd N L a β).comp
    (f := fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k))
    (by unfold liftedEndpoint; fun_prop)

theorem measurable_euclidean_killed_left (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (X : Start N) :
    Measurable (fun Y => euclideanBridge N β X Y (liftedSurvival N L a)) :=
  Measurable.of_uncurry_left
    (f := fun X Y : Start N => euclideanBridge N β X Y (liftedSurvival N L a))
    (measurable_euclidean_killed hm hd N L a β)

theorem measurable_euclidean_killed_right (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (Z : Start N) :
    Measurable (fun Y => euclideanBridge N β Y Z (liftedSurvival N L a)) :=
  Measurable.of_uncurry_right
    (f := fun X Y : Start N => euclideanBridge N β X Y (liftedSurvival N L a))
    (measurable_euclidean_killed hm hd N L a β)

theorem measurable_torus_killed_left (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (X : Start N) :
    Measurable (fun Y => torusBridge N L β X Y (survives N L a)) :=
  Measurable.of_uncurry_left
    (f := fun X Y : Start N => torusBridge N L β X Y (survives N L a))
    (measurable_torus_killed hm hd N L a β)

theorem measurable_torus_killed_right (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (Z : Start N) :
    Measurable (fun Y => torusBridge N L β Y Z (survives N L a)) :=
  Measurable.of_uncurry_right
    (f := fun X Y : Start N => torusBridge N L β X Y (survives N L a))
    (measurable_torus_killed hm hd N L a β)

theorem torus_killed_split_euclidean (hm : EuclideanKernelMeasurableStatement)
    (hsplit : EuclideanBridgeSplitStatement) (hd : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) (X Z : Start N) :
    torusBridge N L (addDuration β γ) X Z (survives N L a) =
      ∫⁻ Y, euclideanBridge N β X Y (liftedSurvival N L a) *
        torusBridge N L γ Y Z (survives N L a) ∂configurationLebesgue N := by
  rw [torusBridge_survives_eq_tsum hd]
  simp_rw [euclidean_killed_split hm hsplit hd]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro Y
    rw [torusBridge_survives_eq_tsum hd, ENNReal.tsum_mul_left]
  · intro k
    exact ((measurable_euclidean_killed_left hm hd N L a β X).mul
      (measurable_euclidean_killed_right hm hd N L a γ
        (liftedEndpoint N L Z k))).aemeasurable

theorem torus_killed_split_cube (hm : EuclideanKernelMeasurableStatement)
    (hsplit : EuclideanBridgeSplitStatement) (hr : BridgeRepresentativeStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β γ : Duration) (X Z : Start N) :
    torusBridge N L (addDuration β γ) X Z (survives N L a) =
      ∫⁻ Y, torusBridge N L β X Y (survives N L a) *
        torusBridge N L γ Y Z (survives N L a) ∂startLaw N L := by
  have hperiod (Y : Start N) (k : Sector N) :
      torusBridge N L γ (liftedEndpoint N L Y k) Z (survives N L a) =
        torusBridge N L γ Y Z (survives N L a) := by
    rw [hr N L γ _ _ Y Z (project_liftedEndpoint N L Y k) rfl]
  rw [torus_killed_split_euclidean hm hsplit hd]
  rw [lintegral_configuration_tiling N L
    (fun Y => euclideanBridge N β X Y (liftedSurvival N L a) *
      torusBridge N L γ Y Z (survives N L a))
    ((measurable_euclidean_killed_left hm hd N L a β X).mul
      (measurable_torus_killed_right hm hd N L a γ Z))]
  simp_rw [hperiod]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro Y
    simp only [ENNReal.tsum_mul_right, torusBridge_survives_eq_tsum hd]
  · intro k
    refine (Measurable.mul ?_
      (measurable_torus_killed_right hm hd N L a γ Z)).aemeasurable
    exact (measurable_euclidean_killed_left hm hd N L a β X).comp
      (f := fun Y => liftedEndpoint N L Y k) (by unfold liftedEndpoint; fun_prop)

theorem euclidean_killed_zero_of_endpoint (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (X Y : Start N) (hY : projectConfiguration N L Y ∉ allowed N L a) :
    euclideanBridge N β X Y (liftedSurvival N L a) = 0 := by
  have he := (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint N β X Y).2
  have hzero : normalizedEuclideanBridge N β X Y {x | x oneTime ≠ Y} = 0 :=
    ae_iff.1 (he.mono (fun x hx => hx.2))
  have hsub : liftedSurvival N L a ⊆ {x | x oneTime ≠ Y} := by
    intro x hx hxy
    apply hY
    have hxone := hx oneTime
    change projectConfiguration N L (x oneTime) ∈ allowed N L a at hxone
    simpa only [hxy] using hxone
  have hz := measure_mono_null hsub hzero
  simp only [euclideanBridge, Measure.smul_apply, hz, smul_zero]

theorem killedKernel_zero_of_endpoint (hd : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Configuration N L)
    (hY : Y ∉ allowed N L a) : killedKernel N L a β X Y = 0 := by
  rw [killedKernel, torusBridge_survives_eq_tsum hd]
  apply ENNReal.tsum_eq_zero.2
  intro k
  apply euclidean_killed_zero_of_endpoint
  simpa only [project_liftedEndpoint, project_representative] using hY

theorem killedKernel_eq_of_representatives (hr : BridgeRepresentativeStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Configuration N L)
    (X' Y' : Start N) (hX : projectConfiguration N L X' = X)
    (hY : projectConfiguration N L Y' = Y) :
    killedKernel N L a β X Y = torusBridge N L β X' Y' (survives N L a) := by
  unfold killedKernel
  rw [hr N L β _ _ X' Y'
    ((project_representative N L X).trans hX.symm)
    ((project_representative N L Y).trans hY.symm)]

theorem measurable_killedKernel_left (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (X : Configuration N L) : Measurable (killedKernel N L a β X) := by
  exact (measurable_torus_killed_left hm hd N L a β (representative N L X)).comp
    (measurable_representative N L)

theorem measurable_killedKernel_right (hm : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (Z : Configuration N L) :
    Measurable (fun Y => killedKernel N L a β Y Z) := by
  exact (measurable_torus_killed_right hm hd N L a β (representative N L Z)).comp
    (measurable_representative N L)

theorem TorusKilledSplitStatement_holds : TorusKilledSplitStatement := by
  intro hm hsplit hr hd N L a β γ X Z _ _
  let f : Configuration N L → ℝ≥0∞ := fun Y =>
    killedKernel N L a β X Y * killedKernel N L a γ Y Z
  have hf : Measurable f := (measurable_killedKernel_left hm hd N L a β X).mul
    (measurable_killedKernel_right hm hd N L a γ Z)
  have hsupport : Function.support f ⊆ allowed N L a := by
    intro Y hY
    by_contra hnot
    exact hY (by simp only [f, killedKernel_zero_of_endpoint hd N L a β X Y hnot,
      zero_mul])
  calc
    (∫⁻ Y in allowed N L a, f Y ∂torusLebesgue N L) =
        ∫⁻ Y, f Y ∂torusLebesgue N L := setLIntegral_eq_of_support_subset hsupport
    _ = ∫⁻ Y, f (projectConfiguration N L Y) ∂startLaw N L := by
      unfold torusLebesgue
      exact lintegral_map hf (by unfold projectConfiguration project; fun_prop)
    _ = ∫⁻ Y, torusBridge N L β (representative N L X) Y (survives N L a) *
        torusBridge N L γ Y (representative N L Z) (survives N L a) ∂startLaw N L := by
      apply lintegral_congr
      intro Y
      dsimp only [f]
      rw [killedKernel_eq_of_representatives hr N L a β X
        (projectConfiguration N L Y) _ Y (project_representative N L X) rfl,
        killedKernel_eq_of_representatives hr N L a γ
          (projectConfiguration N L Y) Z Y _ rfl (project_representative N L Z)]
    _ = killedKernel N L a (addDuration β γ) X Z :=
      (torus_killed_split_cube hm hsplit hr hd N L a β γ
        (representative N L X) (representative N L Z)).symm

end SFLean.Full.W.PATH012
