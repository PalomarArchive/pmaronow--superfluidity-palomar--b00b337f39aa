module

public import SFLean.Full.Contrib.RESID221.HalfRows
public import SFLean.W.THW018.CarrierDensity
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID324
open SFLean.Full.Thermal.Energy

/-- A positive kernel annihilating tests supported outside a set has supported rows. -/
theorem positive_kernel_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (A : Set X) (hA : MeasurableSet A)
    (k : X × X → ℝ) (hk : ∀ Z, 0 ≤ k Z)
    (hp : ∀ u w : Lp ℂ 2 μ, (∀ᵐ y ∂μ, y ∈ A → w y = 0) →
      Integrable (fun Z : X × X => star (u Z.1) * (k Z : ℂ) * w Z.2) (μ.prod μ) ∧
      (∫ Z : X × X, star (u Z.1) * (k Z : ℂ) * w Z.2 ∂μ.prod μ) = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, y ∉ A → k (x,y) = 0 := by
  have hn (n : ℕ) : ∀ᵐ Z ∂μ.prod μ,
      Z.1 ∈ spanningSets μ n → Z.2 ∈ spanningSets μ n → Z.2 ∉ A → k Z = 0 := by
    let s := spanningSets μ n
    let q := s ∩ Aᶜ
    have hs : MeasurableSet s := measurableSet_spanningSets μ n
    have hq : MeasurableSet q := hs.inter hA.compl
    have hsf : μ s ≠ ⊤ := (measure_spanningSets_lt_top μ n).ne
    have hqf : μ q ≠ ⊤ := ne_top_of_le_ne_top hsf (measure_mono inter_subset_left)
    let hu := memLp_indicator_const (μ := μ) 2 hs (1 : ℂ) (Or.inr hsf)
    let hw := memLp_indicator_const (μ := μ) 2 hq (1 : ℂ) (Or.inr hqf)
    let u := hu.toLp (s.indicator (fun _ => (1 : ℂ)))
    let w := hw.toLp (q.indicator (fun _ => (1 : ℂ)))
    have hwA : ∀ᵐ y ∂μ, y ∈ A → w y = 0 := by
      filter_upwards [hw.coeFn_toLp] with y hy
      intro hyA
      rw [hy]
      simp [q, hyA]
    obtain ⟨hi, hz⟩ := hp u w hwA
    let f : X × X → ℝ := (s ×ˢ q).indicator k
    have he : (fun Z : X × X => star (u Z.1) * (k Z : ℂ) * w Z.2)
        =ᵐ[μ.prod μ] fun Z => (f Z : ℂ) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.coeFn_toLp,
        Measure.quasiMeasurePreserving_snd.ae hw.coeFn_toLp] with Z hZu hZw
      rw [hZu, hZw]
      by_cases hx : Z.1 ∈ s <;> by_cases hy : Z.2 ∈ q <;>
        simp [f, hx, hy]
    have hfi : Integrable f (μ.prod μ) := by
      simpa using (hi.congr he).re
    have hfz : (∫ Z, f Z ∂μ.prod μ) = 0 := by
      have hz' := (integral_congr_ae he).symm.trans hz
      rw [integral_complex_ofReal] at hz'
      exact_mod_cast hz'
    have hf0 : ∀ᵐ Z ∂μ.prod μ, f Z = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun Z => by
        exact Set.indicator_nonneg (fun Z _ => hk Z) Z) hfi).mp hfz
    filter_upwards [hf0] with Z hZ
    intro hx hy hout
    change Z.1 ∈ s at hx
    change Z.2 ∈ s at hy
    simpa [f, q, hx, hy, hout] using hZ
  have hz : ∀ᵐ Z ∂μ.prod μ, Z.2 ∉ A → k Z = 0 := by
    filter_upwards [ae_all_iff.mpr hn] with Z hZ
    intro hout
    let n := max (spanningSetsIndex μ Z.1) (spanningSetsIndex μ Z.2)
    exact hZ n (mem_spanningSets_of_index_le μ Z.1 (le_max_left _ _))
      (mem_spanningSets_of_index_le μ Z.2 (le_max_right _ _)) hout
  exact Measure.ae_ae_of_ae_prod hz

/-- The full pairing resolution and positivity force right-endpoint Dirichlet support. -/
theorem labelled_row_support (g : Geometry) (hg : geometryValid g)
    (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    (hpos : KernelPositivityStatement g h)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Y ∉ allowed g r j univ → h.labelled r j W t X Y = 0 := by
  let := THW008.configLaw_sigmaFinite g j
  by_cases hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1
  · obtain ⟨E, v, _, _, _, _, _, hv, hp⟩ := (hres.2 r j W hr hj hW).2.2 hn
    apply positive_kernel_support (configLaw g j) (allowed g r j univ)
      (THW018.allowed_isOpen g hg r j).measurableSet
      (Function.uncurry (h.labelled r j W t))
      (fun Z => (hpos r j W t hr hW ht).2 Z.1 Z.2)
    intro u w hw
    obtain ⟨hi, _, he⟩ := hp t ht u w
    refine ⟨hi, he.trans ?_⟩
    have hvw (k : ℕ) : inner ℂ (v k).1 w = 0 := by
      have hs := THW018.scalarCarrier_subset_physicalScalar g hg r j false
        (subset_closure ⟨v k, (hv k).1, rfl⟩)
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hs.1, hw] with Y hY hwY
      by_cases hYin : Y ∈ allowed g r j univ
      · simp [hwY hYin]
      · simp [hY hYin]
    simp only [hvw, mul_zero, tsum_zero]
  · filter_upwards [(hres.2 r j W hr hj hW).2.1 hn t ht] with X hX
    filter_upwards [hX] with Y hY
    exact fun _ => hY

end SFLean.Full.W.RESID324
