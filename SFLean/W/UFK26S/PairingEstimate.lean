module

public import SFLean.W.UFK26S.KernelEstimate

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK26S

open Contrib.BHYP Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem form_scalar_integrable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (u : HFKA02.formSubmodule G) :
    Integrable ((Operators.scalar (u : HFKA02.Jet ι) : EuclideanL2 ι) : Euclidean ι → ℂ)
      (euclideanLaw ι) := by
  let : IsFiniteMeasureOnCompacts (euclideanLaw ι) := by
    unfold euclideanLaw
    infer_instance
  have hi := integrableOn_Lp_of_measure_ne_top (Operators.scalar (u : HFKA02.Jet ι))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hb.measure_lt_top (μ := euclideanLaw ι)).ne
  have hs := HFKA02.scalar_supported hG u.property
  apply ((integrable_indicator_iff hG.measurableSet).mpr hi).congr
  filter_upwards [hs] with x hx
  by_cases hxG : x ∈ G
  · exact indicator_of_mem hxG _
  · rw [indicator_of_notMem hxG, hx hxG]

omit [DecidableEq ι] in
theorem kernelPair_integrable_of_bound (f g : EuclideanL2 ι)
    (hf : Integrable f (euclideanLaw ι)) (hg : Integrable g (euclideanLaw ι))
    (k : Euclidean ι → Euclidean ι → ℂ) (hk : Measurable (Function.uncurry k))
    (B : ℝ) (hb : ∀ x y, ‖k x y‖ ≤ B) :
    Integrable (kernelPair (euclideanLaw ι) k f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hgm : Measurable (fun z : Euclidean ι × Euclidean ι => star (g z.1)) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
  have hm : Measurable (kernelPair (euclideanLaw ι) k f g) :=
    ((hgm.mul hk).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd))
  apply ((hg.norm.mul_prod hf.norm).const_mul B).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simp only [kernelPair, norm_mul, norm_star]
  calc
    ‖g z.1‖ * ‖k z.1 z.2‖ * ‖f z.2‖ ≤ ‖g z.1‖ * B * ‖f z.2‖ := by
      gcongr
      exact hb z.1 z.2
    _ = B * (‖g z.1‖ * ‖f z.2‖) := by ring

theorem zeroKernelPair_integrable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : Defs.Paths.Duration) (f g : EuclideanL2 ι)
    (hf : Integrable f (euclideanLaw ι)) (hg : Integrable g (euclideanLaw ι)) :
    Integrable (kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) :=
  kernelPair_integrable_of_bound f g hf hg _ (HFKA03.zeroKernel_measurable hG t)
    (gaussianPrefactor ι t.val) (fun x y =>
      (HFKA03.zeroKernel_norm_le hG t x y).trans (gaussianDensity_le_prefactor t x y))

theorem kernelPair_difference_bound (G K : Set (Euclidean ι)) (hG : IsOpen G)
    {δ c C : ℝ} (hδ : 0 < δ) (hKG : Metric.cthickening δ K ⊆ G) (hC : 0 ≤ C)
    (htail : ∀ R : ℝ, 0 ≤ R →
      (UFK04.bridgeCoordinateLaw ι).real {b | ∃ i, R ≤ ‖b i‖} ≤
        C * Real.exp (-c * R^2))
    (t : Defs.Paths.Duration) (f g : EuclideanL2 ι)
    (hf : Integrable f (euclideanLaw ι)) (hg : Integrable g (euclideanLaw ι))
    (hK : ∀ᵐ y ∂euclideanLaw ι, f y ≠ 0 → y ∈ K) :
    ‖(∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) -
      (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι)))‖ ≤
        exitMajorant ι δ c C t.val *
          ((∫ x, ‖g x‖ ∂euclideanLaw ι) * (∫ y, ‖f y‖ ∂euclideanLaw ι)) := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hfree := zeroKernelPair_integrable univ isOpen_univ t f g hf hg
  have hkilled := zeroKernelPair_integrable G hG t f g hf hg
  have hmajor := (hg.norm.mul_prod hf.norm).const_mul (exitMajorant ι δ c C t.val)
  rw [← integral_sub hfree hkilled]
  calc
    _ ≤ ∫ z, exitMajorant ι δ c C t.val * (‖g z.1‖ * ‖f z.2‖)
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hK] with z hz
      have he : kernelPair (euclideanLaw ι)
          (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t) f g z -
          kernelPair (euclideanLaw ι)
          (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z =
          star (g z.1) * (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t z.1 z.2 -
            euclideanKernel ι (fun _ => 1) G (fun _ => 0) t z.1 z.2) * f z.2 := by
        unfold kernelPair
        ring
      rw [he, norm_mul, norm_mul, norm_star]
      by_cases hf0 : f z.2 = 0
      · simp [hf0]
      · have hkernel := zeroKernel_difference_le G K hG hδ hKG hC htail t z.1 z.2 (hz hf0)
        calc
          _ ≤ ‖g z.1‖ * exitMajorant ι δ c C t.val * ‖f z.2‖ := by gcongr
          _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul (fun x => ‖g x‖) (fun y => ‖f y‖)]

end SFLean.Full.W.UFK26S
