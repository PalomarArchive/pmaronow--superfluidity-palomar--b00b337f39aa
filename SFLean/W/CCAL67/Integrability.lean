module

public import SFLean.W.CCAL67.KernelBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL67

theorem finite_support_kernel_pair_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (A : Set X) (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (k : X → X → ℝ) (hk : Measurable (Function.uncurry k))
    (C : ℝ) (hb : ∀ x y, 0 ≤ k x y ∧ k x y ≤ C)
    (hs : ∀ x y, x ∉ A ∨ y ∉ A → k x y = 0) (u w : Lp ℂ 2 μ) :
    Integrable (fun Z : X × X => star (u Z.1) * (k Z.1 Z.2 : ℂ) * w Z.2)
      (μ.prod μ) := by
  have huA : IntegrableOn (fun x => ‖u x‖) A μ :=
    (integrableOn_Lp_of_measure_ne_top u (by norm_num) hfin).norm
  have hwA : IntegrableOn (fun x => ‖w x‖) A μ :=
    (integrableOn_Lp_of_measure_ne_top w (by norm_num) hfin).norm
  have hu : Integrable (A.indicator (fun x => ‖u x‖)) μ := huA.integrable_indicator hA
  have hw : Integrable (A.indicator (fun x => ‖w x‖)) μ := hwA.integrable_indicator hA
  have hm : AEStronglyMeasurable
      (fun Z : X × X => star (u Z.1) * (k Z.1 Z.2 : ℂ) * w Z.2) (μ.prod μ) :=
    ((Lp.aestronglyMeasurable u).comp_fst.star.mul
      (Complex.measurable_ofReal.comp hk).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable w).comp_snd
  apply ((hu.mul_prod hw).const_mul C).mono' hm
  apply Eventually.of_forall
  intro Z
  by_cases hx : Z.1 ∈ A
  · by_cases hy : Z.2 ∈ A
    · simp only [indicator_of_mem hx, indicator_of_mem hy, norm_mul, norm_star,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb Z.1 Z.2).1]
      calc
        ‖u Z.1‖ * k Z.1 Z.2 * ‖w Z.2‖ ≤ ‖u Z.1‖ * C * ‖w Z.2‖ := by
          gcongr
          exact (hb Z.1 Z.2).2
        _ = C * (‖u Z.1‖ * ‖w Z.2‖) := by ring
    · simp [hs Z.1 Z.2 (Or.inr hy), hy]
  · simp [hs Z.1 Z.2 (Or.inl hx), hx]

theorem allowed_measure_ne_top (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) : configLaw (.container U) j (allowed (.container U) r j univ) ≠ ⊤ := by
  let : SigmaFinite (pointLaw (.container U)) := THW018.pointLaw_sigmaFinite _
  have hbox : configLaw (.container U) j (Set.pi univ (fun _ => U)) ≠ ⊤ := by
    rw [configLaw, Measure.pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ => hg.1.2.2.2.2)
  apply ne_top_of_le_ne_top hbox
  apply measure_mono
  intro X hX i _hi
  exact (hX.1 i).1

/-- Absolute ambient pairing integrability follows from finite configuration volume. -/
theorem rawKernel_pair_integrable (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (hU : IsOpen U) (hg : geometryValid (.container (Contrib.CCAL.pointEquiv ⁻¹' U)))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) (ht : 0 < t)
    (u w : Scalar (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) j) :
    Integrable (fun Z : Config j × Config j => star (u Z.1) *
      (rawKernel U r j W t Z.1 Z.2 : ℂ) * w Z.2)
      ((configLaw (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) j).prod
        (configLaw (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) j)) := by
  let g : Geometry := .container (Contrib.CCAL.pointEquiv ⁻¹' U)
  let : SigmaFinite (pointLaw g) := THW018.pointLaw_sigmaFinite g
  let : SigmaFinite (configLaw g j) := by unfold configLaw; infer_instance
  obtain ⟨C, _, hC⟩ := rawKernel_bounded U hU r j W hW t ht
  exact finite_support_kernel_pair_integrable (configLaw g j) (allowed g r j univ)
    (THW018.allowed_isOpen g hg r j).measurableSet
    (allowed_measure_ne_top _ hg r j) (rawKernel U r j W t)
    (rawKernel_measurable U hU r j W hW t) C
    (fun X Y => ⟨rawKernel_nonneg U r j W t X Y, hC X Y⟩)
    (rawKernel_support U r j W t) u w

end SFLean.Full.W.CCAL67
