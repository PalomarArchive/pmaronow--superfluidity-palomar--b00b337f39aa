module

public import SFLean.Full.Challenge.V2.NCRIDefinitions
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-! The canonical cutoff scale bounds a source-facing smooth cutoff. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace SFLean.Full.Challenge.V2.GeometryCorrespondence
open NCRI NCRI.Paths

theorem cutoff_energy_nonneg (g : R3 → ℝ) : 0 ≤ cutoffEnergy g := by
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _))

theorem bulk_cutoff_exists (Ω : Set R3) (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ g : R3 → ℝ, BulkCutoff Ω g := by
  have : Measure.IsAddHaarMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  have hfinite : euclideanLebesgue Ω ≠ ⊤ := hbounded.measure_lt_top.ne
  have hpositive : 0 < euclideanLebesgue Ω := hopen.measure_pos euclideanLebesgue hne
  have hV : 0 < shapeVolume Ω := ENNReal.toReal_pos hpositive.ne' hfinite
  have hhalf : ENNReal.ofReal (shapeVolume Ω / 2) < euclideanLebesgue Ω := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (half_lt_self hV)
  obtain ⟨K, hKΩ, hK, hmass⟩ := hopen.exists_lt_isCompact hhalf
  obtain ⟨U, hU, hKU, hUΩ, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK hopen hKΩ
  obtain ⟨g, hdiff, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hK.isClosed hKU
  have hcompact : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    rw [hsupp]
    exact hUc
  have hgprod : HasCompactSupport (fun x => g x * g x) := hcompact.mul_right
  have hgint : Integrable (fun x => g x ^ 2) euclideanLebesgue := by
    simp only [pow_two]
    exact (hdiff.continuous.mul hdiff.continuous).integrable_of_hasCompactSupport
      (μ := euclideanLebesgue) hgprod
  have hdcont : Continuous (fun x => ‖fderiv ℝ g x‖) :=
    (hdiff.continuous_fderiv (by simp)).norm
  have hdcompact : HasCompactSupport (fun x => ‖fderiv ℝ g x‖) := (hcompact.fderiv ℝ).norm
  have hdprod : HasCompactSupport (fun x => ‖fderiv ℝ g x‖ * ‖fderiv ℝ g x‖) :=
    hdcompact.mul_right
  have hdint : Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) euclideanLebesgue := by
    simp only [pow_two]
    exact (hdcont.mul hdcont).integrable_of_hasCompactSupport (μ := euclideanLebesgue) hdprod
  have hKfinite : euclideanLebesgue K ≠ ⊤ := hK.measure_lt_top.ne
  have hKmass : shapeVolume Ω / 2 < (euclideanLebesgue K).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hKfinite).mp hmass
  have hlower : (euclideanLebesgue K).toReal ≤ ∫ x, g x ^ 2 ∂euclideanLebesgue := by
    calc
      (euclideanLebesgue K).toReal = ∫ _x in K, (1 : ℝ) ∂euclideanLebesgue := by
        simp [measureReal_def]
      _ = ∫ x in K, g x ^ 2 ∂euclideanLebesgue :=
        setIntegral_congr_fun hK.measurableSet (fun x hx => by rw [(hone x).mp hx]; norm_num)
      _ ≤ ∫ x, g x ^ 2 ∂euclideanLebesgue :=
        setIntegral_le_integral hgint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  refine ⟨g, hdiff, hcompact, ?_, ?_, hgint, hdint, ?_, ?_⟩
  · change closure (Function.support g) ⊆ Ω
    rwa [hsupp]
  · intro x
    exact hrange ⟨x, rfl⟩
  · exact (half_pos hV).trans_le (hKmass.le.trans hlower)
  · exact hKmass.le.trans hlower

theorem approximating_cutoff (Ω : Set R3) (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ g : R3 → ℝ, BulkCutoff Ω g ∧
      cutoffEnergy g < sInf {e | ∃ f, BulkCutoff Ω f ∧ e = cutoffEnergy f} + 1 ∧
      sInf {e | ∃ f, BulkCutoff Ω f ∧ e = cutoffEnergy f} + 1 ≤ shapeScale Ω ^ 2 := by
  let E : Set ℝ := {e | ∃ f, BulkCutoff Ω f ∧ e = cutoffEnergy f}
  obtain ⟨f, hf⟩ := bulk_cutoff_exists Ω hopen hbounded hne
  have hE : E.Nonempty := ⟨cutoffEnergy f, f, hf, rfl⟩
  have hnonneg : 0 ≤ sInf E := le_csInf hE (by
    rintro e ⟨g, _, rfl⟩
    exact cutoff_energy_nonneg g)
  obtain ⟨e, ⟨g, hg, rfl⟩, he⟩ := exists_lt_of_csInf_lt hE (lt_add_one (sInf E))
  have hscale : Real.sqrt (sInf E + 1) ≤ shapeScale Ω :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsqrt : 0 ≤ Real.sqrt (sInf E + 1) := Real.sqrt_nonneg _
  have hsquare : sInf E + 1 ≤ shapeScale Ω ^ 2 := by
    calc
      sInf E + 1 = Real.sqrt (sInf E + 1) ^ 2 := (Real.sq_sqrt (by linarith only [hnonneg])).symm
      _ ≤ shapeScale Ω ^ 2 := (sq_le_sq₀ hsqrt (hsqrt.trans hscale)).mpr hscale
  exact ⟨g, hg, he, hsquare⟩

theorem source_threshold_bound (Ω : Set R3) (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ g : R3 → ℝ, BulkCutoff Ω g ∧
      max 1 (max (shapeVolume Ω ^ (-(1 / 3) : ℝ)) (Real.sqrt (cutoffEnergy g))) ≤
        shapeScale Ω := by
  obtain ⟨g, hg, hlt, _⟩ := approximating_cutoff Ω hopen hbounded hne
  refine ⟨g, hg, max_le (le_max_left _ _) (max_le ?_ ?_)⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (Real.sqrt_le_sqrt hlt.le).trans ((le_max_right _ _).trans (le_max_right _ _))

end SFLean.Full.Challenge.V2.GeometryCorrespondence
