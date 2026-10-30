module

public import SFLean.Full.Winding.Assembly
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Closed elementary nodes and direct Gaussian push-forward calculations. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

theorem winding_measurable : WindingMeasurableStatement := by
  intro hdisp N L
  have hp (i : Fin N) : Continuous (fun s : Sample N L => particlePath N L s.2 i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Sample N L × Time => p.1.2 p.2 i)
    fun_prop
  unfold winding
  exact (measurable_const : Measurable (fun _ : Sample N L => L.val⁻¹)).smul
    (Finset.measurable_sum _ fun i _ => (hdisp L).comp (hp i).measurable)

theorem laplace_normalize : LaplaceNormalizeStatement := by
  intro N L a β t
  simp only [laplace, bose, lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem lattice_shear : LatticeShearStatement := by
  intro L β t ht
  obtain ⟨k, rfl⟩ := ht
  refine ⟨k, ?_⟩
  unfold shearVector
  rw [smul_smul]
  congr 1
  have hL := L.property.ne'
  have hβ := β.property.ne'
  field_simp

theorem normalized_shear : NormalizedShearStatement := by
  intro N β X Y v
  have hs : Continuous (shearEuclidean N v) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => fun i => p.1 p.2 i - p.2.val • v)
    fun_prop
  rw [normalizedEuclideanBridge, Measure.map_map hs.measurable (measurable_euclideanPaths N β X Y)]
  congr 1
  funext ω
  ext t i c
  change X i c + t.val*(Y i c-X i c) + Real.sqrt (2*β.val)*bridge (ω (i,c)) t - t.val*v c =
    X i c + t.val*(Y i c-v c-X i c) + Real.sqrt (2*β.val)*bridge (ω (i,c)) t
  ring

theorem gaussian_square : GaussianSquareStatement := by
  intro L β t d
  have hL := L.property.ne'
  have hβ := β.property.ne'
  have he : -‖d‖ ^ 2 / (4*β.val) + inner ℝ t d / L.val =
      β.val * ‖t‖ ^ 2 / L.val ^ 2 + (-‖d - shearVector L β t‖ ^ 2 / (4*β.val)) := by
    simp only [shearVector, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm d t]
    field_simp
    ring
  unfold heatDensity
  rw [mul_assoc, ← Real.exp_add, he, Real.exp_add]
  ring

theorem shear_survival : ShearSurvivalStatement := by
  intro N L a v x
  have hd (t : Time) (i j : Fin N) :
      torusDistance L (shearTorus N L v x t i) (shearTorus N L v x t j) =
        torusDistance L (x t i) (x t j) := by
    unfold torusDistance shearTorus
    simp only [ContinuousMap.coe_mk, dist_sub_right]
  constructor <;> intro h t i j hij
  · simpa only [hd] using h t i j hij
  · rw [hd]
    exact h t i j hij

end SFLean.Full.Winding
