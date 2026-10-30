module

public import SFLean.W.RESID12.CoordinatePair
public import SFLean.W.RESID12.Mass
public import SFLean.Full.Contrib.RESID12.Residuals

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem color_kernel_integral {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (i : ℕ)
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    {t : ℝ} (_ht : 0 < t) :
    ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      (∫ Z, ∑' n, (((Nat.choose J i : ℝ) / t) * σ.weight n : ℂ) *
        (colorJet hm (firstLabels J i) (σ.vector n)).1 (F (X,Z)) *
        star ((colorJet hm (firstLabels J i) (σ.vector n)).1 (F (Y,Z))) ∂configLaw g b) =
          (∫ Z, sectorKernel σ m i (F (X,Z)) (F (Y,Z)) ∂configLaw g b) / (t : ℂ) := by
  let := THW008.configLaw_sigmaFinite g b
  have hval : ∀ᵐ Q ∂configLaw g J, ∀ n,
      (colorJet hm (firstLabels J i) (σ.vector n)).1 Q =
        (sectorFactor m i Q : ℂ) * (σ.vector n).1 Q := by
    apply ae_all_iff.mpr
    intro n
    change colorMultiplier hm (firstLabels J i) (σ.vector n).1 =ᵐ[configLaw g J]
      (fun Q => (sectorFactor m i Q : ℂ) * (σ.vector n).1 Q)
    simpa only [colorFactor_firstLabels] using colorMultiplier_coe hm (firstLabels J i) (σ.vector n).1
  have hxy := Measure.ae_ae_of_ae_prod (hF.quasiMeasurePreserving.ae hval)
  filter_upwards [hxy] with X hX
  filter_upwards [hxy] with Y hY
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hX, hY] with Z hXZ hYZ
  have hterm (n : ℕ) :
      ((((Nat.choose J i : ℝ) / t) * σ.weight n : ℂ) *
        (colorJet hm (firstLabels J i) (σ.vector n)).1 (F (X,Z)) *
        star ((colorJet hm (firstLabels J i) (σ.vector n)).1 (F (Y,Z)))) =
      ((Nat.choose J i : ℂ) * (sectorFactor m i (F (X,Z)) : ℂ) *
        (sectorFactor m i (F (Y,Z)) : ℂ) / (t : ℂ)) *
          ((σ.weight n : ℂ) * (σ.vector n).1 (F (X,Z)) * star ((σ.vector n).1 (F (Y,Z)))) := by
    rw [hXZ n, hYZ n]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_natCast]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  unfold sectorKernel stateKernel
  ring

theorem color_marginal_pair {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {r : ℝ} {σ : State g J} (hσ : stateValid r univ σ)
    (i : ℕ) {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    {t : ℝ} (ht : 0 < t) {τ : State g a} (hτ : spectralStateValid τ)
    (hkernel : ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      stateKernel τ X Y =
        (∫ Z, sectorKernel σ m i (F (X,Z)) (F (Y,Z)) ∂configLaw g b) / (t : ℂ)) :
    ∀ f h : Scalar g a, statePair τ f h =
      ∫ z, inner ℂ f (coordinateEnsemble F d
        (fun n => ((Nat.choose J i : ℝ) / t) * σ.weight n)
        (fun n => colorJet hm (firstLabels J i) (σ.vector n)) z).1 *
        inner ℂ (coordinateEnsemble F d
          (fun n => ((Nat.choose J i : ℝ) / t) * σ.weight n)
          (fun n => colorJet hm (firstLabels J i) (σ.vector n)) z).1 h
          ∂Measure.count.prod (configLaw g b) := by
  let := THW008.configLaw_sigmaFinite g a
  let w := fun n => ((Nat.choose J i : ℝ) / t) * σ.weight n
  let v := fun n => colorJet hm (firstLabels J i) (σ.vector n)
  have hw (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) ht.le) (hσ.1 n)
  have hs : Summable (fun n => w n * ‖(v n).1‖ ^ 2) := by
    change Summable (fun n => w n * ‖colorMultiplier hm (firstLabels J i) (σ.vector n).1‖ ^ 2)
    simpa only [w, mul_assoc] using
      (weighted_scalar_summable hσ (colorMultiplier hm (firstLabels J i))).mul_left
        ((Nat.choose J i : ℝ) / t)
  have hK := color_kernel_integral hm σ i hF ht
  have hprod : ∀ᵐ P ∂(configLaw g a).prod (configLaw g a),
      stateKernel τ P.1 P.2 =
        ∫ Z, ∑' n, (w n : ℂ) * (v n).1 (F (P.1,Z)) * star ((v n).1 (F (P.2,Z)))
          ∂configLaw g b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (THX002.stateKernel_measurable τ) (coordinateKernel_measurable hF.measurable w v))).mpr
    filter_upwards [hkernel, hK] with X hX hKX
    filter_upwards [hX, hKX] with Y hY hKY
    simpa only [w, v, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] using
      hY.trans hKY.symm
  intro f h
  rw [THX002.statePair_kernel_integral hτ, coordinateEnsemble_kernel_pair hF he d w v hw hs]
  apply integral_congr_ae
  filter_upwards [hprod] with P hP
  rw [hP]

theorem ColorMarginalCovarianceStatement_holds :
    SFLean.Full.Contrib.RESID12.ColorMarginalCovarianceStatement := by
  intro q _hp J O m σ l hm hσ hl hv j hj
  let hi := Nat.le_of_lt_succ j.isLt
  obtain ⟨hleft, hright⟩ := hl.2 j hj
  have hvalid := hv.2.2 j hj
  constructor
  · apply color_marginal_pair hm hσ j.val
      (leftCoordinates_preserving _ hi) (leftCoordinates_embedding hi) (leftDirection hi) hj
      (THW025.stateValid_spectralStateValid hvalid.1)
    filter_upwards [hleft] with X hX
    filter_upwards [hX] with Y hY
    exact hY.2
  · apply color_marginal_pair hm hσ j.val
      (rightCoordinates_preserving _ hi) (rightCoordinates_embedding hi) (rightDirection hi) hj
      (THW025.stateValid_spectralStateValid hvalid.2.2.2.1)
    filter_upwards [hright] with X hX
    filter_upwards [hX] with Y hY
    exact hY.2

end SFLean.Full.W.RESID12
