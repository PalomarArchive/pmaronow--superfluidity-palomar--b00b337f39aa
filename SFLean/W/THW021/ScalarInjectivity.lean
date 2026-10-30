module

public import SFLean.W.THW021.Linearity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW021

open SFLean.Full.Thermal.Energy

lemma realTest_inner {j : ℕ} {μ : Measure (Config j)} (φ : Config j → ℝ)
    (hφ : MemLp (fun X => (φ X : ℂ)) 2 μ) (f : Config j → ℂ) (hf : MemLp f 2 μ) :
    inner ℂ (hφ.toLp _) (hf.toLp _) = ∫ X, φ X • f X ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp, hf.coeFn_toLp] with X hX hfX
  rw [hX, hfX]
  simp [RCLike.inner_apply, mul_comm, Algebra.smul_def]

lemma smooth_ibp {j : ℕ} (ν : Measure (Config j)) [ν.IsAddHaarMeasure]
    (φ : Config j → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) (f : Config j → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (p : Direction j) :
    (∫ X, φ X • derivative j f p X ∂ν) =
      -(∫ X, (fderiv ℝ φ X (Pi.single p.1 (Pi.single p.2 1))) • f X ∂ν) := by
  have hφ' : Continuous (fun X => fderiv ℝ φ X (Pi.single p.1 (Pi.single p.2 1))) :=
    (hφ.contDiff_fderiv_apply (m := 0) (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hf' : Continuous (derivative j f p) :=
    (hf.contDiff_fderiv_apply (m := 0) (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const)
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact (hφ'.smul hf.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _).smul_right
  · exact (hφ.continuous.smul hf').integrable_of_hasCompactSupport hc.smul_right
  · exact (hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hc.smul_right
  · intro X _
    exact (hφ.differentiable (by simp)).differentiableAt
  · intro X _
    exact (hf.differentiable (by simp)).differentiableAt

lemma restrict_testIntegral {j : ℕ} (ν : Measure (Config j)) (S : Set (Config j))
    (φ : Config j → ℝ) (hs : tsupport φ ⊆ S) (f : Config j → ℂ)
    (_hi : Integrable (fun X => φ X • f X) ν) :
    (∫ X, φ X • f X ∂ν.restrict S) = ∫ X, φ X • f X ∂ν := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  rw [image_eq_zero_of_notMem_tsupport (fun h => hX (hs h)), zero_smul]

lemma form_ibp (g : Geometry) (j : ℕ) (ν : Measure (Config j)) [ν.IsAddHaarMeasure]
    (S : Set (Config j)) (hμ : configLaw g j = ν.restrict S)
    (r : ℝ) (O : Set Point) (b : Bool) (u : Jet g j)
    (hu : u ∈ formDomain g r j O b) (p : Direction j)
    (φ : Config j → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ S) :
    ∫ X, φ X • u.2 p X ∂configLaw g j =
      -(∫ X, fderiv ℝ φ X (Pi.single p.1 (Pi.single p.2 1)) • u.1 X ∂configLaw g j) := by
  have : IsFiniteMeasureOnCompacts (configLaw g j) := by rw [hμ]; infer_instance
  let φ' := fun X => fderiv ℝ φ X (Pi.single p.1 (Pi.single p.2 1))
  have hφ' : Continuous φ' :=
    (hφ.contDiff_fderiv_apply (m := 0) (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hc' : HasCompactSupport φ' := hc.fderiv_apply ℝ _
  have hs' : tsupport φ' ⊆ S := (tsupport_fderiv_apply_subset ℝ _).trans hs
  have ht : MemLp (fun X => (φ X : ℂ)) 2 (configLaw g j) :=
    (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have ht' : MemLp (fun X => (φ' X : ℂ)) 2 (configLaw g j) :=
    (Complex.continuous_ofReal.comp hφ').memLp_of_hasCompactSupport
      (hc'.comp_left Complex.ofReal_zero)
  have hpair : inner ℂ (ht.toLp _) (u.2 p) = -inner ℂ (ht'.toLp _) u.1 := by
    apply closure_minimal (s := smoothCore g r j O b) ?_ ?_ hu
    · rintro v ⟨f, hf, _, _, _, _, hlf, hdf, rfl⟩
      have hdfc : Continuous (derivative j f p) :=
        (hf.contDiff_fderiv_apply (m := 0) (by simp)).continuous.comp
          (continuous_id.prodMk continuous_const)
      have hi2 := (hφ.continuous.smul hdfc).integrable_of_hasCompactSupport
        (μ := ν) hc.smul_right
      have hi1 := (hφ'.smul hf.continuous).integrable_of_hasCompactSupport
        (μ := ν) hc'.smul_right
      change inner ℂ (ht.toLp _) ((hdf p).toLp _) = -inner ℂ (ht'.toLp _) (hlf.toLp _)
      rw [realTest_inner, realTest_inner, hμ, restrict_testIntegral ν S φ hs _ hi2,
        restrict_testIntegral ν S φ' hs' _ hi1]
      exact smooth_ibp ν φ hφ hc f hf p
    · exact isClosed_eq
        (continuous_const.inner ((continuous_apply p).comp continuous_snd))
        ((continuous_const.inner continuous_fst).neg)
  have hi2 := realTest_inner φ ht (u.2 p) (Lp.memLp (u.2 p))
  have hi1 := realTest_inner φ' ht' u.1 (Lp.memLp u.1)
  rw [Lp.toLp_coeFn] at hi2 hi1
  rw [← hi2, ← hi1]
  exact hpair

lemma derivative_zero_of_scalar_zero_restrict (g : Geometry) (j : ℕ)
    (ν : Measure (Config j)) [ν.IsAddHaarMeasure]
    (S : Set (Config j)) (hS : IsOpen S) (hμ : configLaw g j = ν.restrict S)
    (r : ℝ) (O : Set Point) (b : Bool) (u : Jet g j)
    (hu : u ∈ formDomain g r j O b) (hzero : u.1 = 0) : u.2 = 0 := by
  have : IsFiniteMeasureOnCompacts (configLaw g j) := by rw [hμ]; infer_instance
  funext p
  apply Lp.ext
  have hz : ∀ᵐ X ∂configLaw g j, X ∈ S → u.2 p X = 0 := by
    apply hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (u.2 p)).locallyIntegrable (by norm_num)).locallyIntegrableOn S)
    intro φ hφ hc hs
    rw [form_ibp g j ν S hμ r O b u hu p φ hφ hc hs]
    apply neg_eq_zero.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX
    rw [hzero, hX]
    exact smul_zero _
  have hmem : ∀ᵐ X ∂configLaw g j, X ∈ S := by
    rw [hμ]
    exact ae_restrict_mem hS.measurableSet
  filter_upwards [hz, hmem, Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX hS h0
  exact (hX hS).trans h0.symm

lemma configLaw_eq_restrict_open (g : Geometry) (j : ℕ) :
    ∃ S : Set (Config j), IsOpen S ∧
      configLaw g j = (Measure.pi (fun _ : Fin j => euclideanLaw)).restrict S := by
  have : realLaw.IsAddHaarMeasure := by unfold realLaw; infer_instance
  have : euclideanLaw.IsAddHaarMeasure := by unfold euclideanLaw; infer_instance
  cases g with
  | container U => exact ⟨univ, isOpen_univ, by simp [configLaw, pointLaw]⟩
  | torus L =>
    refine ⟨univ.pi (fun _ : Fin j => univ.pi (fun _ : Fin 3 => Ioo 0 L.val)), ?_, ?_⟩
    · exact isOpen_set_pi finite_univ
        (fun _ _ => isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo))
    · rw [Measure.restrict_pi_pi]
      unfold configLaw pointLaw
      congr 1
      funext i
      dsimp [euclideanLaw]
      rw [Measure.restrict_pi_pi]
      congr 1
      funext c
      exact MeasureTheory.restrict_Ioo_eq_restrict_Ico.symm

lemma form_derivative_zero_of_scalar_zero (g : Geometry) (r : ℝ) (j : ℕ)
    (O : Set Point) (b : Bool) (u : Jet g j)
    (hu : u ∈ formDomain g r j O b) (hzero : u.1 = 0) : u.2 = 0 := by
  have : (Measure.pi (fun _ : Fin j => euclideanLaw)).IsAddHaarMeasure := by
    dsimp [euclideanLaw, realLaw]
    infer_instance
  obtain ⟨S, hS, hμ⟩ := configLaw_eq_restrict_open g j
  exact derivative_zero_of_scalar_zero_restrict g j _ S hS hμ r O b u hu hzero

theorem ScalarInjectivityStatement_holds : ScalarInjectivityStatement := by
  intro g _ r j O b u v hu hv he
  obtain ⟨E, hE⟩ := FormLinearityStatement_holds g r j O b
  have hsub : u - v ∈ formDomain g r j O b := by
    rw [← hE] at hu hv ⊢
    exact E.sub_mem hu hv
  have hz := form_derivative_zero_of_scalar_zero g r j O b (u - v) hsub
    (by simp only [Prod.fst_sub, he, sub_self])
  apply Prod.ext he
  exact sub_eq_zero.mp hz

end SFLean.Full.W.THW021
