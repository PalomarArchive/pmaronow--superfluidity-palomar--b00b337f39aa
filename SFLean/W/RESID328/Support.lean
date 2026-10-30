module

public import SFLean.W.RESID328.Spectral
public import SFLean.W.RESID04.Separation
public import SFLean.W.RESID04.StateTests
public import SFLean.W.THW018.CarrierDensity

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID328
open SFLean.Full.Thermal.Energy

theorem labelled_kernel_rectangle {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ}
    (hi : ∀ u w : Scalar g j, Integrable
      (fun Z : Config j × Config j => star (u Z.1) *
        (h.labelled r j W t Z.1 Z.2 : ℂ) * w Z.2)
        ((configLaw g j).prod (configLaw g j)))
    (s a : Set (Config j)) (hs : MeasurableSet s) (ha : MeasurableSet a)
    (hμs : configLaw g j s ≠ ⊤) (hμa : configLaw g j a ≠ ⊤) :
    IntegrableOn (fun Z : Config j × Config j => (h.labelled r j W t Z.1 Z.2 : ℂ))
      (s ×ˢ a) ((configLaw g j).prod (configLaw g j)) ∧
    (∫ Z in s ×ˢ a, (h.labelled r j W t Z.1 Z.2 : ℂ)
      ∂(configLaw g j).prod (configLaw g j)) =
      ∫ Z : Config j × Config j,
        star ((indicatorConstLp 2 hs hμs (1 : ℂ)) Z.1) *
          (h.labelled r j W t Z.1 Z.2 : ℂ) *
          (indicatorConstLp 2 ha hμa (1 : ℂ)) Z.2
        ∂(configLaw g j).prod (configLaw g j) := by
  let _ := THW079.configLaw_sigmaFinite g j
  have he := RESID04.indicator_tests_ae (configLaw g j) (configLaw g j) s a hs ha hμs hμa
    (fun Z : Config j × Config j => (h.labelled r j W t Z.1 Z.2 : ℂ))
  refine ⟨(integrable_indicator_iff (hs.prod ha)).mp
    ((hi (indicatorConstLp 2 hs hμs 1) (indicatorConstLp 2 ha hμa 1)).congr he), ?_⟩
  rw [integral_congr_ae he, integral_indicator (hs.prod ha)]

theorem scalar_inner_outside {g : Geometry} {r : ℝ} {j : ℕ}
    (hg : geometryValid g) {v : Scalar g j}
    (hv : v ∈ scalarCarrier g r j false)
    (a : Set (Config j)) (ha : MeasurableSet a) (hμa : configLaw g j a ≠ ⊤)
    (hout : a ⊆ (allowed g r j univ)ᶜ) :
    inner ℂ v (indicatorConstLp 2 ha hμa (1 : ℂ)) = 0 := by
  have hs := (THW018.scalarCarrier_subset_physicalScalar g hg r j false hv).1
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hs, indicatorConstLp_coeFn (p := 2) (hs := ha) (hμs := hμa)
    (c := (1 : ℂ))] with Y hY hi
  rw [hi]
  by_cases hYa : Y ∈ a
  · simp [indicator_of_mem hYa, hY (hout hYa)]
  · simp [indicator_of_notMem hYa]

theorem labelled_kernel_support {g : Geometry} {h : HeatKernelData g}
    (hg : geometryValid g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (hr : 0 < r) (hj : 0 < j)
    (ht : 0 < t) (hW : boundedField W)
    (hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Y ∉ allowed g r j univ → h.labelled r j W t X Y = 0 := by
  let _ := THW079.configLaw_sigmaFinite g j
  obtain ⟨E, v, _, _, _, _, _, hev, hpair⟩ := (hres.2 r j W hr hj hW).2.2 hne
  let μ := configLaw g j
  let S := allowed g r j univ
  let K := fun Z : Config j × Config j => (h.labelled r j W t Z.1 Z.2 : ℂ)
  let F := (univ ×ˢ Sᶜ).indicator K
  have hS : MeasurableSet S := (THW018.allowed_isOpen g hg r j).measurableSet
  have hrect (s a : Set (Config j)) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
      (ha : MeasurableSet a) (hμa : μ a ≠ ⊤) :
      IntegrableOn F (s ×ˢ a) (μ.prod μ) ∧ (∫ Z in s ×ˢ a, F Z ∂μ.prod μ) = 0 := by
    have hμout : μ (a ∩ Sᶜ) ≠ ⊤ := ne_top_of_le_ne_top hμa (measure_mono inter_subset_left)
    have hbase := labelled_kernel_rectangle (fun u w => (hpair t ht u w).1)
      s (a ∩ Sᶜ) hs (ha.inter hS.compl) hμs hμout
    have hinter : (s ×ˢ a) ∩ (univ ×ˢ Sᶜ) = s ×ˢ (a ∩ Sᶜ) := by
      ext Z
      simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
      tauto
    refine ⟨(integrableOn_indicator_iff (MeasurableSet.univ.prod hS.compl)).mpr ?_, ?_⟩
    · simpa only [inter_comm (univ ×ˢ Sᶜ), hinter] using hbase.1
    · rw [setIntegral_indicator (MeasurableSet.univ.prod hS.compl), hinter, hbase.2,
        (hpair t ht _ _).2.2]
      trans ∑' _ : ℕ, (0 : ℂ)
      · apply tsum_congr
        intro k
        rw [scalar_inner_outside hg (subset_closure ⟨v k, (hev k).1, rfl⟩)
          (a ∩ Sᶜ) (ha.inter hS.compl) hμout inter_subset_right, mul_zero]
      · exact tsum_zero
  have hz : ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ, F (X,Y) = 0 := by
    apply RESID04.local_kernel_eq_of_rectangles
      (fun s a hs hμs ha hμa => (hrect s a hs hμs ha hμa).1)
      (fun _ _ _ _ _ _ => integrableOn_zero)
    intro s a hs hμs ha hμa
    simpa only [integral_zero] using (hrect s a hs hμs ha hμa).2
  filter_upwards [hz] with X hX
  filter_upwards [hX] with Y hY hout
  have : (h.labelled r j W t X Y : ℂ) = 0 := by
    simpa only [F, K, indicator_of_mem (show (X,Y) ∈ univ ×ˢ Sᶜ from ⟨mem_univ _, hout⟩)]
      using hY
  exact Complex.ofReal_eq_zero.mp this

theorem labelled_row_carrier {g : Geometry} {h : HeatKernelData g}
    (hg : geometryValid g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (hr : 0 < r) (hj : 0 < j)
    (ht : 0 < t) (hW : boundedField W)
    (hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1)
    (R : Config j → Scalar g j)
    (hR : ∀ᵐ X ∂configLaw g j, (R X : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W t X Y : ℂ)) :
    ∀ᵐ X ∂configLaw g j, R X ∈ scalarCarrier g r j false := by
  filter_upwards [hR, labelled_kernel_support hg hres hr hj ht hW hne] with X hRX hX
  rw [THW018.CarrierDensityStatement_holds g hg r j false]
  refine ⟨?_, by simp⟩
  filter_upwards [hRX, hX] with Y hY hXY hout
  rw [hY, hXY hout, Complex.ofReal_zero]

end SFLean.Full.W.RESID328
