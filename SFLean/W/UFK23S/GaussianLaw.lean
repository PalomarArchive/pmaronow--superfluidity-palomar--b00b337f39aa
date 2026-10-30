module

public import SFLean.Full.Contrib.HFKA.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.UFK23S

open SFLean.Full.Contrib.BHYP

variable {ι : Type} [Fintype ι]

theorem euclideanLaw_eq_volume :
    euclideanLaw ι = (MeasureSpace.volume : Measure (Euclidean ι)) :=
  (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume

theorem gaussian_pi_density (q : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun i => gaussianReal (q i) v) =
      (Measure.pi (fun _ : ι => (MeasureSpace.volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (q i) v (x i))) := by
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal (q i) v (x i))
      (Measure.pi (fun _ : ι => (MeasureSpace.volume : Measure ℝ))) :=
    Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (q i) v)
  have hn (x : ι → ℝ) : 0 ≤ ∏ i, gaussianPDFReal (q i) v (x i) :=
    Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  rw [withDensity_apply' _ _, ← ofReal_integral_eq_lintegral_ofReal
    hi.restrict (Eventually.of_forall hn)]
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral _ hv]
  exact ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (gaussianPDFReal_nonneg (q i) v))

theorem gaussian_pdf_product (t : SFLean.Full.Defs.Paths.Duration)
    (x y : Euclidean ι) :
    (∏ i, gaussianPDFReal (x i) ⟨2*t.val, mul_nonneg (by norm_num) t.property.le⟩ (y i)) =
      gaussianDensity ι (fun _ => 1) t x y := by
  apply Finset.prod_congr rfl
  intro i _
  have ht := t.property
  have hp : (4 * Real.pi * 1 * t.val) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (2 * Real.pi * (2*t.val)))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1/2 : ℝ) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    congr 2
    ring
  change (Real.sqrt (2 * Real.pi * (2*t.val)))⁻¹ *
    Real.exp (-(y i - x i)^2 / (2*(2*t.val))) =
    (4 * Real.pi * 1 * t.val) ^ (-1/2 : ℝ) *
      Real.exp (-(y i - x i)^2 / (4*1*t.val))
  rw [hp]
  congr 2
  ring

theorem gaussian_endpoint_law (t : SFLean.Full.Defs.Paths.Duration)
    (x : Euclidean ι) :
    Measure.map (fun z : Euclidean ι => x + Real.sqrt (2*t.val) • z)
        (stdGaussian (Euclidean ι)) =
      (euclideanLaw ι).withDensity
        (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
  have ht := t.property
  let v : ℝ≥0 := ⟨2*t.val, by positivity⟩
  have hv : v ≠ 0 := by
    apply ne_of_gt
    change 0 < 2*t.val
    positivity
  let shift (z : ι → ℝ) : ι → ℝ := fun i => x i + Real.sqrt (2*t.val) * z i
  have hshift : Measurable shift := by fun_prop
  have hcoord (i : ι) :
      Measure.map (fun z : ℝ => x i + Real.sqrt (2*t.val)*z)
        (gaussianReal 0 1) = gaussianReal (x i) v := by
    rw [show (fun z : ℝ => x i + Real.sqrt (2*t.val)*z) =
      (fun z : ℝ => x i + z) ∘ (fun z : ℝ => Real.sqrt (2*t.val)*z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext
      change (Real.sqrt (2*t.val))^2 * 1 = 2*t.val
      rw [mul_one, Real.sq_sqrt (by positivity)]
  have hpi : Measure.map shift (Measure.pi (fun _ : ι => gaussianReal 0 1)) =
      Measure.pi (fun i => gaussianReal (x i) v) := by
    dsimp only [shift]
    rw [Measure.pi_map_pi
      (f := fun i (z : ℝ) => x i + Real.sqrt (2*t.val)*z)
      (hμ := fun i => by rw [hcoord i]; infer_instance)
      (fun i => (show Measurable (fun z : ℝ =>
        x i + Real.sqrt (2*t.val)*z) by fun_prop).aemeasurable)]
    exact congrArg Measure.pi (funext hcoord)
  have hmap : Measure.map (fun z : Euclidean ι => x + Real.sqrt (2*t.val) • z)
        (stdGaussian (Euclidean ι)) =
      Measure.map (WithLp.toLp 2) (Measure.pi (fun i => gaussianReal (x i) v)) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      ← hpi, Measure.map_map (by fun_prop) hshift]
    rfl
  rw [hmap, gaussian_pi_density (fun i => x i) hv]
  have hpd : Measurable (fun y : ι → ℝ =>
      ENNReal.ofReal (∏ i, gaussianPDFReal (x i) v (y i))) := by
    unfold gaussianPDFReal
    fun_prop
  have hgd : Measurable (fun y : Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
    unfold gaussianDensity
    fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀
      hpd.aemeasurable (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀
      hgd.aemeasurable hf.aemeasurable,
    euclideanLaw_eq_volume]
  have hm := (PiLp.volume_preserving_toLp ι).lintegral_comp
    (f := fun y : Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y) * f y)
    (by unfold gaussianDensity; fun_prop)
  convert hm using 1
  apply lintegral_congr
  intro y
  rw [← gaussian_pdf_product]
  rfl

def gaussianPairLaw (t : SFLean.Full.Defs.Paths.Duration) :
    Measure (Euclidean ι × Euclidean ι) :=
  ((euclideanLaw ι).prod (euclideanLaw ι)).withDensity
    (fun z => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t z.1 z.2))

theorem gaussian_pair_preserving (t : SFLean.Full.Defs.Paths.Duration) :
    MeasurePreserving
      (fun p : Euclidean ι × Euclidean ι =>
        (p.1, p.1 + Real.sqrt (2*t.val) • p.2))
      ((euclideanLaw ι).prod (stdGaussian (Euclidean ι)))
      (gaussianPairLaw (ι := ι) t) := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hJ : Measurable (fun p : Euclidean ι × Euclidean ι =>
      (p.1, p.1 + Real.sqrt (2*t.val) • p.2)) := by fun_prop
  refine ⟨hJ, ?_⟩
  have hd : Measurable (fun p : Euclidean ι × Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t p.1 p.2)) := by
    unfold gaussianDensity
    fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hJ, lintegral_prod
    (fun p : Euclidean ι × Euclidean ι => f (p.1, p.1 + Real.sqrt (2*t.val) • p.2))
    (hf.comp hJ).aemeasurable]
  unfold gaussianPairLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
  simp only [Pi.mul_apply]
  rw [lintegral_prod
      (fun p : Euclidean ι × Euclidean ι =>
        ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t p.1 p.2) * f p)
      (hd.mul hf).aemeasurable]
  apply lintegral_congr
  intro x
  have hfx : Measurable (fun y : Euclidean ι => f (x, y)) := by fun_prop
  have hdx : Measurable (fun y : Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
    unfold gaussianDensity
    fun_prop
  calc
    (∫⁻ z, f (x, x + Real.sqrt (2*t.val) • z) ∂stdGaussian (Euclidean ι)) =
        ∫⁻ y, f (x, y) ∂Measure.map
          (fun z : Euclidean ι => x + Real.sqrt (2*t.val) • z)
          (stdGaussian (Euclidean ι)) := (lintegral_map hfx (by fun_prop)).symm
    _ = ∫⁻ y, f (x, y) ∂(euclideanLaw ι).withDensity
        (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
      rw [gaussian_endpoint_law]
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ hdx hfx

end SFLean.Full.W.UFK23S
