module

public import SFLean.W.RESID11.IntegralKernel
public import SFLean.Full.Contrib.RESID11.Covariance

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID11

open SFLean.Full.Thermal.Energy SFLean.Full.W.THX006

def weightedSliceFunction {g : Geometry} {J n k : ℕ}
    (F : Config n × Config k → Config J) (σ : State g J)
    (B : Config J → ℝ) (c w : ℝ) (P : (ℕ × Config k) × Config n) : ℂ :=
  (Real.sqrt (c/w) : ℂ) * (B (F (P.2,P.1.2)) : ℂ) *
    (Real.sqrt (σ.weight P.1.1) : ℂ) * (σ.vector P.1.1).1 (F (P.2,P.1.2))

theorem weightedSliceFunction_measurable {g : Geometry} {J n k : ℕ}
    {F : Config n × Config k → Config J} (hF : Measurable F)
    (σ : State g J) {B : Config J → ℝ} (hB : Measurable B) (c w : ℝ) :
    StronglyMeasurable (weightedSliceFunction F σ B c w) := by
  have heval : Measurable (fun P : ℕ × Config J => (σ.vector P.1).1 P.2) :=
    (stronglyMeasurable_countable_family
      (v := fun d => (σ.vector d).1) (fun d => Lp.stronglyMeasurable (σ.vector d).1)).measurable
  have hweight : Measurable (fun d : ℕ => (Real.sqrt (σ.weight d) : ℂ)) :=
    measurable_of_countable _
  have hcoord : Measurable (fun P : (ℕ × Config k) × Config n => F (P.2,P.1.2)) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (((measurable_const.mul (hB.comp hcoord).complex_ofReal).mul
    (hweight.comp (measurable_fst.comp measurable_fst))).mul
    (heval.comp ((measurable_fst.comp measurable_fst).prodMk hcoord))).stronglyMeasurable

theorem weightedSliceFunction_product {g : Geometry} {J n k : ℕ}
    (F : Config n × Config k → Config J) (σ : State g J)
    (B : Config J → ℝ) {c w : ℝ} (hc : 0 ≤ c/w) (hw : ∀ d, 0 ≤ σ.weight d)
    (X Y : Config n) (Z : Config k) (d : ℕ) :
    weightedSliceFunction F σ B c w ((d,Z),X) *
      star (weightedSliceFunction F σ B c w ((d,Z),Y)) =
      ((c/w : ℝ) : ℂ) * (B (F (X,Z)) : ℂ) *
        ((σ.weight d : ℂ) * (σ.vector d).1 (F (X,Z)) * star ((σ.vector d).1 (F (Y,Z)))) *
          (B (F (Y,Z)) : ℂ) := by
  have ht : (Real.sqrt (c/w) : ℂ)^2 = ((c/w : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hc]
  have hd : (Real.sqrt (σ.weight d) : ℂ)^2 = (σ.weight d : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hw d)]
  have hreal (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  simp only [weightedSliceFunction, star_mul, hreal]
  calc
    _ = (Real.sqrt (c/w) : ℂ)^2 * (B (F (X,Z)) : ℂ) *
        ((Real.sqrt (σ.weight d) : ℂ)^2 * (σ.vector d).1 (F (X,Z)) *
          star ((σ.vector d).1 (F (Y,Z)))) * (B (F (Y,Z)) : ℂ) := by ring
    _ = _ := by rw [ht, hd]

theorem weightedSliceFunction_sum {g : Geometry} {J n k : ℕ}
    (F : Config n × Config k → Config J) (σ : State g J)
    (B : Config J → ℝ) {c w : ℝ} (hc : 0 ≤ c/w) (hw : ∀ d, 0 ≤ σ.weight d)
    (X Y : Config n) (Z : Config k) :
    (∑' d, weightedSliceFunction F σ B c w ((d,Z),X) *
      star (weightedSliceFunction F σ B c w ((d,Z),Y))) =
      ((c/w : ℝ) : ℂ) * (B (F (X,Z)) : ℂ) *
        stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ) := by
  simp_rw [weightedSliceFunction_product F σ B hc hw X Y Z]
  rw [tsum_mul_right, tsum_mul_left]
  rfl

theorem WeightedMarginalCovarianceStatement_holds :
    SFLean.Full.Contrib.RESID11.WeightedMarginalCovarianceStatement := by
  intro g J n k F hF σ ρ B c w hσ hρ hB _ hc hw v hv hr hK
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g k
  let A := weightedSliceFunction F σ B c w
  have hA : StronglyMeasurable A := weightedSliceFunction_measurable hF.measurable σ hB c w
  have hr' : ∀ᵐ s ∂Measure.count.prod (configLaw g k),
      ∀ᵐ X ∂configLaw g n, v s X = A (s,X) := by
    have hall := ae_all_iff.mpr hr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall] with s hs
    exact hs s.1
  apply covariance_pair_of_integral_kernel hA hv hr' hρ
  have hi := representedGram_integrable_ae hA hv hr'
  filter_upwards [hi, hK] with X hX hKX
  filter_upwards [hX, hKX] with Y hXY hKXY
  rw [hKXY.2]
  calc
    (∫ s, A (s,X) * star (A (s,Y)) ∂Measure.count.prod (configLaw g k)) =
        ∫ Z, ∫ d, A ((d,Z),X) * star (A ((d,Z),Y)) ∂Measure.count ∂configLaw g k :=
      integral_prod_symm _ hXY
    _ = ∫ Z, ∑' d, A ((d,Z),X) * star (A ((d,Z),Y)) ∂configLaw g k := by
      apply integral_congr_ae
      filter_upwards [hXY.prod_left_ae] with Z hZ
      simpa only [count_real_singleton, one_smul] using integral_countable hZ
    _ = ∫ Z, ((c/w : ℝ) : ℂ) * (B (F (X,Z)) : ℂ) *
        stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ) ∂configLaw g k := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun Z =>
        weightedSliceFunction_sum F σ B (div_nonneg hc.le hw.le) hσ.1 X Y Z)
    _ = _ := by
      have he (Z : Config k) :
          ((c/w : ℝ) : ℂ) * (B (F (X,Z)) : ℂ) *
            stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ) =
          ((c : ℂ) * (B (F (X,Z)) : ℂ) *
            stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ)) * (w : ℂ)⁻¹ := by
        rw [Complex.ofReal_div]
        ring
      simp_rw [he]
      rw [integral_mul_const]
      rfl

end SFLean.Full.W.RESID11
