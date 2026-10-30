module

public import SFLean.W.ACAL26.Sums
public import OAI.Analysis.HardSphere.Orbitals.Bump

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

abbrev torusLaw (L : OAI.HardSphere.Length) : Measure (OAI.HardSphere.Torus L) :=
  MeasureSpace.volume

def pointProjection (L : OAI.HardSphere.Length) (x : Point) : OAI.HardSphere.Torus L :=
  fun c => (x c : AddCircle L.val)

lemma pointProjection_continuous (L : OAI.HardSphere.Length) :
    Continuous (pointProjection L) :=
  continuous_pi (fun c => (AddCircle.continuous_mk' L.val).comp (continuous_apply c))

lemma pointProjection_preserving (L : OAI.HardSphere.Length) :
    MeasurePreserving (pointProjection L) (pointLaw (.torus L)) (torusLaw L) := by
  apply measurePreserving_pi (fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val))
    (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle L.val)))
    (f := fun _ x => (x : AddCircle L.val))
  intro c
  change MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val)) _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0

lemma integral_pointProjection (L : OAI.HardSphere.Length)
    (f : OAI.HardSphere.Torus L → ℝ) (hf : Continuous f) :
    (∫ x, f (pointProjection L x) ∂pointLaw (.torus L)) = ∫ y, f y ∂torusLaw L := by
  rw [← (pointProjection_preserving L).map_eq,
    integral_map (pointProjection_preserving L).measurable.aemeasurable hf.aestronglyMeasurable]

def repeatPoint : Point →L[ℝ] OAI.HardSphere.LiftedConfiguration 1 :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ Point)

def realTorusValue {L : OAI.HardSphere.Length} (m : OAI.HardSphere.SmoothMultiplier 1 L) :
    Point → ℝ := fun x => (m.orbital (pointProjection L x)).re

lemma realTorusValue_smooth {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (realTorusValue m) :=
  Complex.reCLM.contDiff.comp (m.smooth.comp repeatPoint.contDiff)

lemma realTorusValue_partial {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L) (x : Point) (c : Fin 3) :
    fderiv ℝ (realTorusValue m) x (Pi.single c 1) =
      (OAI.HardSphere.coordDerivative 1 L m.toFun (0,c)
        (fun _ => pointProjection L x)).re := by
  have hd := (m.smooth.differentiable (by simp) (repeatPoint x)).hasFDerivAt
  have hcomp := Complex.reCLM.hasFDerivAt.comp x (hd.comp x repeatPoint.hasFDerivAt)
  change HasFDerivAt (realTorusValue m) _ x at hcomp
  rw [hcomp.fderiv]
  change (fderiv ℝ (fun X => m.toFun (OAI.HardSphere.project 1 L X)) (repeatPoint x)
    (repeatPoint (Pi.single c 1))).re = _
  have he : repeatPoint (Pi.single c 1) = Pi.single (0 : Fin 1) (Pi.single c 1) := by
    ext i j
    fin_cases i
    simp [repeatPoint]
  rw [he]
  exact congrArg Complex.re (OAI.HardSphere.coordDerivative_project m.toFun (0,c) (repeatPoint x)).symm

def realTorusGradient {L : OAI.HardSphere.Length} (m : OAI.HardSphere.SmoothMultiplier 1 L)
    (y : OAI.HardSphere.Torus L) : ℝ :=
  ∑ c : Fin 3, (OAI.HardSphere.coordDerivative 1 L m.toFun (0,c) (fun _ => y)).re ^ 2

lemma realTorusGradient_continuous {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L) : Continuous (realTorusGradient m) := by
  apply continuous_finsetSum
  intro c hc
  exact (Complex.continuous_re.comp ((OAI.HardSphere.continuous_coordDerivative m.smooth (0,c)).comp
    (continuous_pi fun _ => continuous_id))).pow 2

lemma realTorusValue_gradient {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L) (x : Point) :
    spatialGradient (realTorusValue m) x = realTorusGradient m (pointProjection L x) := by
  simp only [spatialGradient, realTorusValue_partial, Real.norm_eq_abs, sq_abs, realTorusGradient]

lemma realTorusValue_gradient_integrable {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L) :
    Integrable (spatialGradient (realTorusValue m)) (pointLaw (.torus L)) := by
  have hi : Integrable (realTorusGradient m) (torusLaw L) :=
    (realTorusGradient_continuous m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' := (pointProjection_preserving L).integrable_comp_of_integrable hi
  exact hi'.congr (Filter.Eventually.of_forall (fun x => (realTorusValue_gradient m x).symm))

lemma realTorusValue_energy {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L) :
    (∫ x, spatialGradient (realTorusValue m) x ∂pointLaw (.torus L)) ≤ m.orbitalEnergy := by
  simp_rw [realTorusValue_gradient]
  rw [integral_pointProjection L _ (realTorusGradient_continuous m)]
  change (∫ y, ∑ c : Fin 3, _ ∂torusLaw L) ≤ ∑ c : Fin 3, _
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro c hc
    apply integral_mono
    · exact ((Complex.continuous_re.comp ((OAI.HardSphere.continuous_coordDerivative m.smooth (0,c)).comp
        (continuous_pi fun _ => continuous_id))).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (((OAI.HardSphere.continuous_coordDerivative m.smooth (0,c)).comp
        (continuous_pi fun _ => continuous_id)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro y
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
  · intro c hc
    exact ((Complex.continuous_re.comp ((OAI.HardSphere.continuous_coordDerivative m.smooth (0,c)).comp
      (continuous_pi fun _ => continuous_id))).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end SFLean.Full.W.ACAL26
