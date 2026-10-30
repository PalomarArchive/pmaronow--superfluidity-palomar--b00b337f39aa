module

public import SFLean.W.CFIX.Sparse.Cube
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology ContDiff

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.W.THW045

theorem coordinate_slice_smooth {n : ℕ} (i : Fin (n+1)) (Y : Config n)
    {f : Config (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun Z : Config 1 => f (i.insertNth (α := fun _ : Fin (n+1) => Point) (Z 0) Y)) := by
  have h := hf.comp ((contDiff_update ∞ (i.insertNth (α := fun _ : Fin (n+1) => Point) (0 : Point) Y) i).comp
    (contDiff_apply ℝ Point (0 : Fin 1)))
  simpa only [Function.comp_def, Fin.update_insertNth] using h

theorem coordinate_slice_derivative {n : ℕ} (i : Fin (n+1)) (Y : Config n)
    {f : Config (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) (Z : Config 1) (c : Fin 3) :
    derivative 1 (fun W => f (i.insertNth (α := fun _ : Fin (n+1) => Point) (W 0) Y)) (0,c) Z =
      derivative (n+1) f (i,c) (i.insertNth (α := fun _ : Fin (n+1) => Point) (Z 0) Y) := by
  have hE := hasFDerivAt_apply (𝕜 := ℝ) 0 Z
  have hI := (hasFDerivAt_update (𝕜 := ℝ) (i := i) (i.insertNth (α := fun _ : Fin (n+1) => Point) (0 : Point) Y) (Z 0)).comp Z hE
  simp only [Function.comp_def, Fin.update_insertNth] at hI
  have h := (hf.differentiable (by simp) (i.insertNth (α := fun _ : Fin (n+1) => Point) (Z 0) Y)).hasFDerivAt.comp Z hI
  simp only [Function.comp_def] at h
  unfold derivative
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  apply congrArg (fderiv ℝ f (i.insertNth (α := fun _ : Fin (n+1) => Point) (Z 0) Y))
  ext k a
  by_cases hk : k = i
  · subst k
    simp [ContinuousLinearMap.pi_apply]
  · simp [ContinuousLinearMap.pi_apply, hk]

theorem sparse_coordinate_slice {n : ℕ} (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (l : ℝ) (hl : 0 < l)
    (v : Site) (hv : v ∉ denseCells U l) (i : Fin (n+1)) (Y : Config n)
    {f : Config (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ X, X i ∉ U → f X = 0) :
    (∫⁻ x, ENNReal.ofReal (‖f (i.insertNth (α := fun _ : Fin (n+1) => Point) x Y)‖^2)
      ∂euclideanLaw.restrict (cube (gridBase l v) l)) ≤
      ENNReal.ofReal (3*l^2/Real.pi^2) *
        ∫⁻ x, ENNReal.ofReal (∑ c : Fin 3,
          ‖derivative (n+1) f (i,c) (i.insertNth (α := fun _ : Fin (n+1) => Point) x Y)‖^2)
          ∂euclideanLaw.restrict (cube (gridBase l v) l) := by
  have h := sparse_cube_lintegral hP U hU l hl v hv
    (fun Z : Config 1 => f (i.insertNth (α := fun _ : Fin (n+1) => Point) (Z 0) Y)) (coordinate_slice_smooth i Y hf)
    (fun Z hZ => hz _ (by simpa using hZ))
  have he (Z : Config 1) :
      (∑ p : Direction 1,
        ‖derivative 1 (fun W => f (i.insertNth (α := fun _ : Fin (n+1) => Point) (W 0) Y)) p Z‖^2) =
        ∑ c : Fin 3, ‖derivative (n+1) f (i,c) (i.insertNth (α := fun _ : Fin (n+1) => Point) (Z 0) Y)‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, coordinate_slice_derivative i Y hf]
  simp_rw [he] at h
  have hp : MeasurePreserving (fun X : Config 1 => X 0)
      (cubeLaw 1 (gridBase l v) l)
      (euclideanLaw.restrict (cube (gridBase l v) l)) := measurePreserving_piUnique _
  have hc : Continuous (fun x : Point => i.insertNth (α := fun _ : Fin (n+1) => Point) x Y) := by
    fun_prop
  have hn := hp.lintegral_comp ((hf.continuous.comp hc).norm.pow 2).measurable.ennreal_ofReal
  simp only [Pi.pow_apply, Function.comp_apply] at hn
  rw [hn] at h
  have hg : Measurable (fun x : Point => ENNReal.ofReal
      (∑ c : Fin 3, ‖derivative (n+1) f (i,c) (i.insertNth (α := fun _ : Fin (n+1) => Point) x Y)‖^2)) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ (fun c _ =>
      (((continuous_derivative (hf.of_le (by simp)) (i,c)).comp hc).norm.pow 2).measurable)
  rwa [hp.lintegral_comp hg] at h

end SFLean.Full.W.CFIX
