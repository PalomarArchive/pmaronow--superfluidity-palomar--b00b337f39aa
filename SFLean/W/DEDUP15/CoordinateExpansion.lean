module

public import SFLean.W.DEDUP15.HilbertExpansion
public import SFLean.W.THW008.L2Slice
public import SFLean.Full.Contrib.AFD25.KernelStatements

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP15
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.AFD25

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]
    [MeasureTheory.IsSeparable ν]

def rightSlice (f : A × B → ℂ) (X : A) : Lp ℂ 2 ν :=
  THW008.sliceL2 ν (fun Z : B × A => f (Z.2, Z.1)) X

theorem rightSlice_memLp {f : A × B → ℂ} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 (μ.prod ν)) : MemLp (rightSlice ν f) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (THW008.sliceL2_stronglyMeasurable ν (hf.comp_measurable measurable_swap)).aestronglyMeasurable).mpr
  exact THW008.sliceL2_integrable_norm_sq ν μ (hf.comp_measurable measurable_swap)
    (hLp.comp_measurePreserving Measure.measurePreserving_swap)

theorem rightSlice_norm {f : A × B → ℂ} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 (μ.prod ν)) :
    ‖(rightSlice_memLp μ ν hf hLp).toLp (rightSlice ν f)‖ ^ 2 =
      ‖hLp.toLp f‖ ^ 2 := by
  rw [toLp_norm_square]
  change (∫ X, ‖THW008.sliceL2 ν (fun Z : B × A => f (Z.2, Z.1)) X‖ ^ 2 ∂μ) = _
  calc
    _ = ∫ Z : B × A, ‖f (Z.2,Z.1)‖ ^ 2 ∂ν.prod μ :=
      THW008.sliceL2_integral_norm_sq ν μ (f := fun Z : B × A => f (Z.2,Z.1))
        (hf.comp_measurable measurable_swap) (hLp.comp_measurePreserving Measure.measurePreserving_swap)
    _ = ∫ Z : A × B, ‖f Z‖ ^ 2 ∂μ.prod ν := integral_prod_swap (fun Z => ‖f Z‖ ^ 2)
    _ = _ := (toLp_norm_square hLp).symm

omit [MeasureTheory.IsSeparable ν] in
theorem rightSlice_coe {f : A × B → ℂ} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ X ∂μ, MemLp (fun Z => f (X,Z)) 2 ν ∧
      (rightSlice ν f X : B → ℂ) =ᵐ[ν] fun Z => f (X,Z) := by
  filter_upwards [THW008.sliceL2_memLp_ae ν μ (hf.comp_measurable measurable_swap)
    (hLp.comp_measurePreserving Measure.measurePreserving_swap)] with X hX
  exact ⟨hX, THW008.sliceL2_coe ν hX⟩

omit [SigmaFinite ν] [MeasureTheory.IsSeparable ν] in
theorem inner_norm_integral_le (u v : Lp ℂ 2 ν) :
    (∫ Z, ‖u Z * star (v Z)‖ ∂ν) ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have hiu := (Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hiv := (Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hu : (∫ Z, ‖u Z‖ ^ 2 ∂ν) = ‖u‖ ^ 2 :=
    (OAI.IndicatorStrong.norm_sq_integral u).symm
  have hv : (∫ Z, ‖v Z‖ ^ 2 ∂ν) = ‖v‖ ^ 2 :=
    (OAI.IndicatorStrong.norm_sq_integral v).symm
  calc
    _ ≤ ∫ Z, (‖u Z‖ ^ 2 + ‖v Z‖ ^ 2) / 2 ∂ν := by
      apply integral_mono (L2.integrable_inner v u).norm ((hiu.add hiv).div_const 2)
      intro Z
      simp only [norm_mul, norm_star, Pi.add_apply]
      nlinarith [sq_nonneg (‖u Z‖ - ‖v Z‖)]
    _ = _ := by rw [integral_div, integral_add hiu hiv, hu, hv]

theorem coordinateGram_strong (f : ℕ → A × B → ℂ)
    (hf : ∀ k, StronglyMeasurable (f k)) (hLp : ∀ k, MemLp (f k) 2 (μ.prod ν))
    (hs : HasSum (fun k => ‖(hLp k).toLp (f k)‖ ^ 2) 1) :
    ∃ w : ℕ → Lp ℂ 2 μ, HasSum (fun k => ‖w k‖ ^ 2) 1 ∧
      ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
        Integrable (fun Z => ∑' k, f k (X,Z) * star (f k (Y,Z))) ν ∧
        (∑' k, w k X * star (w k Y)) =
          ∫ Z, ∑' k, f k (X,Z) * star (f k (Y,Z)) ∂ν := by
  let v : ℕ → A → Lp ℂ 2 ν := fun k => rightSlice ν (f k)
  have hv (k : ℕ) : MemLp (v k) 2 μ := rightSlice_memLp μ ν (hf k) (hLp k)
  have hmass : HasSum (fun k => ‖(hv k).toLp (v k)‖ ^ 2) 1 := by
    convert hs using 1
    ext k
    exact rightSlice_norm μ ν (hf k) (hLp k)
  let b := OAI.HardSphere.Density.basis (Lp ℂ 2 ν)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := THX006.hilbertBasis_index_countable b
  obtain ⟨w, hw, hk⟩ := hilbertGramExpansion b v hv hmass
  have hpoint := (square_series v hv hmass).2
  have hc := ae_all_iff.mpr (fun k => rightSlice_coe μ ν (hf k) (hLp k))
  refine ⟨w, hw, ?_⟩
  filter_upwards [hk, hc, hpoint] with X hX hcX hpX
  filter_upwards [hX, hc, hpoint] with Y hY hcY hpY
  have he (k : ℕ) : (fun Z => f k (X,Z) * star (f k (Y,Z))) =ᵐ[ν]
      fun Z => v k X Z * star (v k Y Z) := by
    filter_upwards [(hcX k).2, (hcY k).2] with Z hZX hZY
    exact congrArg₂ (fun a b : ℂ => a * star b) hZX.symm hZY.symm
  have hi (k : ℕ) : Integrable (fun Z => f k (X,Z) * star (f k (Y,Z))) ν :=
    (L2.integrable_inner (v k Y) (v k X)).congr (he k).symm
  have hnorm : Summable (fun k => ∫ Z, ‖f k (X,Z) * star (f k (Y,Z))‖ ∂ν) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun k => (‖v k X‖ ^ 2 + ‖v k Y‖ ^ 2) / 2) _ ((hpX.add hpY).div_const 2)
    intro k
    calc
      _ = ∫ Z, ‖v k X Z * star (v k Y Z)‖ ∂ν :=
        integral_congr_ae ((he k).fun_comp norm)
      _ ≤ _ := inner_norm_integral_le ν _ _
  refine ⟨(series_integrable _ hi hnorm).1, ?_⟩
  rw [hY, ← integral_tsum_of_summable_integral_norm hi hnorm]
  apply tsum_congr
  intro k
  rw [L2.inner_def]
  exact integral_congr_ae (he k).symm

theorem CoordinateGramExpansionStatement_holds : CoordinateGramExpansionStatement := by
  intro g J a b F hF v hv hs
  have := THW008.configLaw_sigmaFinite g a
  have := THW008.configLaw_sigmaFinite g b
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let u : ℕ → Scalar g J := fun k => (hv k).toLp (v k)
  let f : ℕ → Config a × Config b → ℂ := fun k Z => u k (F Z)
  have hf (k : ℕ) : StronglyMeasurable (f k) :=
    (Lp.stronglyMeasurable (u k)).comp_measurable hF.measurable
  have hLp (k : ℕ) : MemLp (f k) 2 ((configLaw g a).prod (configLaw g b)) :=
    (Lp.memLp (u k)).comp_measurePreserving hF
  have hn (k : ℕ) : ‖(hLp k).toLp (f k)‖ = ‖u k‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
      (p := 2) (Lp.aestronglyMeasurable (u k)) hF)
  have hmass : HasSum (fun k => ‖(hLp k).toLp (f k)‖ ^ 2) 1 := by
    simpa only [hn, u] using hs
  obtain ⟨w, hw, hk⟩ := coordinateGram_strong (configLaw g a) (configLaw g b) f hf hLp hmass
  have hc : ∀ᵐ X ∂configLaw g a, ∀ᵐ Z ∂configLaw g b,
      ∀ k, f k (X,Z) = v k (F (X,Z)) := by
    have hp : ∀ᵐ Z ∂(configLaw g a).prod (configLaw g b), ∀ k, f k Z = v k (F Z) :=
      hF.quasiMeasurePreserving.ae (ae_all_iff.mpr (fun k => (hv k).coeFn_toLp))
    exact Measure.ae_ae_of_ae_prod hp
  refine ⟨w, hw, ?_⟩
  filter_upwards [hk, hc] with X hkX hcX
  filter_upwards [hkX, hc] with Y hkXY hcY
  have he : (fun Z => ∑' k, f k (X,Z) * star (f k (Y,Z))) =ᵐ[configLaw g b]
      fun Z => gramKernel v (F (X,Z)) (F (Y,Z)) := by
    filter_upwards [hcX, hcY] with Z hZX hZY
    exact tsum_congr (fun k => congrArg₂ (fun s t : ℂ => s * star t) (hZX k) (hZY k))
  exact ⟨hkXY.1.congr he, hkXY.2.trans (integral_congr_ae he)⟩

end SFLean.Full.W.DEDUP15
