module

public import SFLean.Full.Thermal.Spatial.Localization
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW063
open SFLean.Full.Thermal.Energy

lemma pointLaw_sigmaFinite (g : Geometry) : SigmaFinite (pointLaw g) := by
  cases g <;> dsimp [pointLaw, euclideanLaw, realLaw] <;> infer_instance

lemma config_permutation_preserving (g : Geometry) (J : ℕ) (π : Equiv.Perm (Fin J)) :
    MeasurePreserving (fun X : Config J => fun i => X (π i)) (configLaw g J) (configLaw g J) := by
  let := pointLaw_sigmaFinite g
  have h := measurePreserving_piCongrLeft (fun _ : Fin J => pointLaw g) π.symm
  convert h using 1
  · funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

lemma formDomain_symmetric {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {u : Jet g J} (hu : u ∈ formDomain g r J O true) (π : Equiv.Perm (Fin J)) :
    (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g J] u.1 := by
  let hp := config_permutation_preserving g J π
  let P : Scalar g J →ₗᵢ[ℂ] Scalar g J := Lp.compMeasurePreservingₗᵢ ℂ _ hp
  have hc : IsClosed {v : Jet g J | P v.1 = v.1} :=
    isClosed_eq (P.continuous.comp continuous_fst) continuous_fst
  have he : P u.1 = u.1 := by
    apply closure_minimal (t := {v : Jet g J | P v.1 = v.1}) ?_ hc hu
    rintro v ⟨f, _, _, _, _, hs, hf, hd, rfl⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hp,
      hp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp, hf.coeFn_toLp] with X hX hR hF
    exact hX.trans (hR.trans ((hs rfl π X).trans hF.symm))
  have h := Lp.coeFn_compMeasurePreserving u.1 hp
  change (P u.1 : Config J → ℂ) =ᵐ[configLaw g J] _ at h
  rw [he] at h
  exact h.symm

lemma positionLaw_permutation {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g J) (hσ : stateValid r O σ) (π : Equiv.Perm (Fin J)) :
    MeasurePreserving (fun X : Config J => fun i => X (π i)) (positionLaw σ) (positionLaw σ) := by
  let R := fun X : Config J => fun i => X (π i)
  let w := fun X => ∑' k, ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2)
  have hw : Measurable w := by fun_prop
  have hi : (fun X => w (R X)) =ᵐ[configLaw g J] w := by
    have hs : ∀ k, (fun X => ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 (R X)‖ ^ 2))
        =ᵐ[configLaw g J] (fun X => ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2)) := by
      intro k
      by_cases hk : 0 < σ.weight k
      · filter_upwards [formDomain_symmetric (hσ.2.2.1 k hk).1 π] with X hX
        rw [hX]
      · have hz : σ.weight k = 0 := le_antisymm (not_lt.mp hk) (hσ.1 k)
        simp [hz]
    filter_upwards [ae_all_iff.mpr hs] with X hX
    exact tsum_congr hX
  let hR := config_permutation_preserving g J π
  refine ⟨hR.measurable, Measure.ext fun S hS => ?_⟩
  change Measure.map R ((configLaw g J).withDensity w) S = ((configLaw g J).withDensity w) S
  rw [Measure.map_apply hR.measurable hS, withDensity_apply _ (hS.preimage hR.measurable),
    withDensity_apply _ hS, ← lintegral_indicator (hS.preimage hR.measurable),
    ← lintegral_indicator hS]
  calc
    _ = ∫⁻ X, (S.indicator w) (R X) ∂configLaw g J := by
      apply lintegral_congr_ae
      filter_upwards [hi] with X hX
      change (R ⁻¹' S).indicator w X = S.indicator w (R X)
      by_cases h : R X ∈ S
      · simp only [Set.indicator_of_mem h,
          Set.indicator_of_mem (show X ∈ R ⁻¹' S from h), hX]
      · simp only [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show X ∉ R ⁻¹' S from h)]
    _ = _ := hR.lintegral_comp (hw.indicator hS)

lemma scalar_norm_lintegral {g : Geometry} {J : ℕ} (f : Scalar g J) :
    ∫⁻ X, ENNReal.ofReal (‖f X‖^2) ∂configLaw g J = ENNReal.ofReal (‖f‖^2) := by
  have he : ‖f‖^2 = ∫ X, ‖f X‖^2 ∂configLaw g J := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
      ← integral_re (L2.integrable_inner f f)]
    apply integral_congr_ae
    exact ae_of_all _ (fun X => by simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow])
  rw [he, ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (ae_of_all _ (fun X => sq_nonneg ‖f X‖))]

lemma positionLaw_probability {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g J) (hσ : stateValid r O σ) : IsProbabilityMeasure (positionLaw σ) := by
  constructor
  rw [positionLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_tsum (fun k => by fun_prop)]
  have ht (k : ℕ) :
      (∫⁻ X, ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖^2) ∂configLaw g J) =
        ENNReal.ofReal (σ.weight k) := by
    rw [show (fun X => ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖^2)) =
      (fun X => ENNReal.ofReal (σ.weight k) * ENNReal.ofReal (‖(σ.vector k).1 X‖^2)) from
      funext (fun X => ENNReal.ofReal_mul (hσ.1 k))]
    rw [lintegral_const_mul _ (by fun_prop), scalar_norm_lintegral]
    by_cases hk : 0 < σ.weight k
    · rw [(hσ.2.2.1 k hk).2]
      simp
    · have hz : σ.weight k = 0 := le_antisymm (not_lt.mp hk) (hσ.1 k)
      simp [hz]
  simp_rw [ht]
  rw [← ENNReal.ofReal_tsum_of_nonneg hσ.1 hσ.2.1.summable, hσ.2.1.tsum_eq]
  simp

end SFLean.Full.W.THW063
