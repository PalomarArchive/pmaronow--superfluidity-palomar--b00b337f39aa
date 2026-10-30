module

public import SFLean.W.RESID323.WeakAction
public import SFLean.W.THW008.ScalarSlices
public import SFLean.W.RESID14.Tensor

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem integrable_tensor_pair (f : X × Y → ℂ) (hf : MemLp f 2 (μ.prod ν))
    (v : Lp ℂ 2 μ) (w : Lp ℂ 2 ν) :
    Integrable (fun Z => inner ℂ (f Z) (v Z.1 * w Z.2)) (μ.prod ν) := by
  apply (L2.integrable_inner (hf.toLp f) (RESID14.tensorVector v w)).congr
  filter_upwards [hf.coeFn_toLp, RESID14.tensorVector_coe v w] with Z hZ hZ'
  rw [hZ, hZ']

theorem tensor_pair_left (f : X × Y → ℂ) (hf : MemLp f 2 (μ.prod ν))
    (hs : ∀ y, MemLp (fun x => f (x,y)) 2 μ) (v : Lp ℂ 2 μ) (w : Lp ℂ 2 ν) :
    Integrable (fun y => inner ℂ ((hs y).toLp (fun x => f (x,y))) v * w y) ν ∧
    (∫ Z, inner ℂ (f Z) (v Z.1 * w Z.2) ∂μ.prod ν) =
      ∫ y, inner ℂ ((hs y).toLp (fun x => f (x,y))) v * w y ∂ν := by
  have hi := integrable_tensor_pair f hf v w
  have hinner (y : Y) : (∫ x, inner ℂ (f (x,y)) (v x * w y) ∂μ) =
      inner ℂ ((hs y).toLp (fun x => f (x,y))) v * w y := by
    rw [L2.inner_def, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [(hs y).coeFn_toLp] with x hx
    rw [hx]
    simp only [RCLike.inner_apply]
    ring
  exact ⟨hi.integral_prod_right.congr (Filter.Eventually.of_forall hinner),
    (integral_prod_symm _ hi).trans (integral_congr_ae (Filter.Eventually.of_forall hinner))⟩

theorem tensor_pair_right (f : X × Y → ℂ) (hf : MemLp f 2 (μ.prod ν))
    (hs : ∀ x, MemLp (fun y => f (x,y)) 2 ν) (v : Lp ℂ 2 μ) (w : Lp ℂ 2 ν) :
    Integrable (fun x => inner ℂ ((hs x).toLp (fun y => f (x,y))) w * v x) μ ∧
    (∫ Z, inner ℂ (f Z) (v Z.1 * w Z.2) ∂μ.prod ν) =
      ∫ x, inner ℂ ((hs x).toLp (fun y => f (x,y))) w * v x ∂μ := by
  have hi := integrable_tensor_pair f hf v w
  have hinner (x : X) : (∫ y, inner ℂ (f (x,y)) (v x * w y) ∂ν) =
      inner ℂ ((hs x).toLp (fun y => f (x,y))) w * v x := by
    rw [L2.inner_def, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [(hs x).coeFn_toLp] with y hy
    rw [hy]
    simp only [RCLike.inner_apply]
    ring
  exact ⟨hi.integral_prod_left.congr (Filter.Eventually.of_forall hinner),
    (integral_prod _ hi).trans (integral_congr_ae (Filter.Eventually.of_forall hinner))⟩

end Product

theorem inner_toLp_tensorConfig {g : Geometry} {n k : ℕ}
    (f : Config (n + k) → ℂ) (hf : MemLp f 2 (configLaw g (n + k)))
    (v : Scalar g n) (w : Scalar g k) :
    inner ℂ (hf.toLp f) (THW079.tensorConfig g n k w v) =
      ∫ Z : Config n × Config k,
        inner ℂ (f (Fin.append Z.1 Z.2)) (v Z.1 * w Z.2)
          ∂(configLaw g n).prod (configLaw g k) := by
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  rw [L2.inner_def, ← (THW008.append_measurePreserving g n k).integral_comp
    (Fin.appendHomeomorph (X := Point) n k).measurableEmbedding]
  have hfcoe := (THW008.append_measurePreserving g n k).quasiMeasurePreserving.ae hf.coeFn_toLp
  have htcoe := (THW008.append_measurePreserving g n k).quasiMeasurePreserving.ae
    (THW079.coe_tensorConfig g n k w v)
  apply integral_congr_ae
  filter_upwards [hfcoe, htcoe] with Z hZ htZ
  rw [hZ, htZ]
  congr 1
  exact congrArg₂ (· * ·) (congrArg v (by ext i; simp)) (congrArg w (by ext i; simp))

end SFLean.Full.W.RESID323
