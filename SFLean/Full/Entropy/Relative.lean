module

public import SFLean.Full.Entropy.Definitions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The ordinary real Lebesgue law, named explicitly in every integral below. -/
def realLebesgue : Measure ℝ := MeasureTheory.volume

def relativeKernel (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t / (1 + t)^2)

/-- The both-zero spectral term is assigned zero before any division. -/
def scalarResolvent (p q t : ℝ) : ℝ≥0∞ :=
  if p = 0 ∧ q = 0 then 0 else ENNReal.ofReal ((p - q)^2 / (p + t*q))

/-- Data for a pair of states and their explicit complete eigenbases. -/
structure RelativePair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  first : E →L[ℂ] E
  second : E →L[ℂ] E
  firstBasis : HilbertBasis ℕ ℂ E
  secondBasis : HilbertBasis ℕ ℂ E
  firstEigenvalue : ℕ → ℝ
  secondEigenvalue : ℕ → ℝ

def RelativePair.Valid (a : HilbertBasis ℕ ℂ E) (r : RelativePair E) : Prop :=
  Density a r.first ∧ Density a r.second ∧
    Spectral r.firstBasis r.first r.firstEigenvalue ∧
    Spectral r.secondBasis r.second r.secondEigenvalue

def RelativePair.value (r : RelativePair E) : ℝ≥0∞ :=
  relativeEntropy r.firstBasis r.firstEigenvalue r.secondBasis r.secondEigenvalue

def RelativePair.Converges (a : HilbertBasis ℕ ℂ E) (r : ℕ → RelativePair E)
    (s : RelativePair E) : Prop :=
  Tendsto (fun n => traceDistance a (r n).first s.first) atTop (𝓝 0) ∧
    Tendsto (fun n => traceDistance a (r n).second s.second) atTop (𝓝 0)

def finiteRankTest (a : HilbertBasis ℕ ℂ E) (T S X : E →L[ℂ] E) (t : ℝ) : ℝ :=
  2 * trace a ((T-S) * X.adjoint) - trace a (X.adjoint * T * X) -
    t * trace a (X * S * X.adjoint)

/-- The supremum is over finite-rank bounded test operators. -/
def resolventValue (a : HilbertBasis ℕ ℂ E) (T S : E →L[ℂ] E) (t : ℝ) : ℝ≥0∞ :=
  ⨆ X : E →L[ℂ] E, if FiniteDimensional ℂ (LinearMap.range X.toLinearMap)
    then ENNReal.ofReal (finiteRankTest a T S X t) else 0

def relativeIntegrand (a : HilbertBasis ℕ ℂ E) (r : RelativePair E) (t : ℝ) : ℝ≥0∞ :=
  relativeKernel t * resolventValue a r.first r.second t

/-- Resolvent representation of scalar relative entropy, including zero supports. -/
def ScalarRelativeIntegralStatement : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → scalarRelative p q =
    ∫⁻ t in Set.Ioi (0:ℝ), relativeKernel t * scalarResolvent p q t ∂realLebesgue

/-- Completing the square bounds every finite-rank trace test by the spectral resolvent sum. -/
def ResolventTestUpperStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → ∀ t : ℝ, 0 < t →
    ∀ X : E →L[ℂ] E, FiniteDimensional ℂ (LinearMap.range X.toLinearMap) →
    ENNReal.ofReal (finiteRankTest a r.first r.second X t) ≤
      ∑' ij : ℕ × ℕ,
        ENNReal.ofReal (‖inner ℂ (r.secondBasis ij.2) (r.firstBasis ij.1)‖^2) *
          scalarResolvent (r.firstEigenvalue ij.1) (r.secondEigenvalue ij.2) t

/-- Finite spectral subsets have an exact finite-rank maximizing test operator. -/
def ResolventFiniteTestStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → ∀ t : ℝ, 0 < t → ∀ s : Finset (ℕ × ℕ),
    ∃ X : E →L[ℂ] E, FiniteDimensional ℂ (LinearMap.range X.toLinearMap) ∧
      ENNReal.ofReal (finiteRankTest a r.first r.second X t) =
        ∑ ij ∈ s, ENNReal.ofReal (‖inner ℂ (r.secondBasis ij.2) (r.firstBasis ij.1)‖^2) *
          scalarResolvent (r.firstEigenvalue ij.1) (r.secondEigenvalue ij.2) t

/-- The Hilbert–Schmidt variational supremum evaluated in the two eigenbases. -/
def ResolventSpectralStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → ∀ t : ℝ, 0 < t →
    resolventValue a r.first r.second t =
      ∑' ij : ℕ × ℕ,
        ENNReal.ofReal (‖inner ℂ (r.secondBasis ij.2) (r.firstBasis ij.1)‖^2) *
          scalarResolvent (r.firstEigenvalue ij.1) (r.secondEigenvalue ij.2) t

/-- Finite-rank trace tests are continuous in the stated trace distance. -/
def FiniteRankTestContinuityStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r : ℕ → RelativePair E) (s : RelativePair E), (∀ n, (r n).Valid a) →
    s.Valid a → RelativePair.Converges a r s →
    ∀ X : E →L[ℂ] E, FiniteDimensional ℂ (LinearMap.range X.toLinearMap) →
    ∀ t : ℝ, Tendsto (fun n => finiteRankTest a (r n).first (r n).second X t) atTop
      (𝓝 (finiteRankTest a s.first s.second X t))

/-- Lower semicontinuity of the positive integrand, before applying Fatou. -/
def RelativeIntegrandLowerLimitStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r : ℕ → RelativePair E) (s : RelativePair E), (∀ n, (r n).Valid a) →
    s.Valid a → RelativePair.Converges a r s →
    ∀ t : ℝ, 0 < t → relativeIntegrand a s t ≤
      liminf (fun n => relativeIntegrand a (r n) t) atTop

/-- Extended relative entropy is the integral of the variational resolvent. -/
def RelativeIntegralIdentityStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → r.value =
    ∫⁻ t in Set.Ioi (0:ℝ), relativeIntegrand a r t ∂realLebesgue

/-- Joint lower semicontinuity required for the positive-simple-function limit. -/
def RelativeEntropyLowerSemicontinuityStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r : ℕ → RelativePair E) (s : RelativePair E), (∀ n, (r n).Valid a) →
    s.Valid a → RelativePair.Converges a r s →
    s.value ≤ liminf (fun n => (r n).value) atTop

theorem resolvent_spectral (a : HilbertBasis ℕ ℂ E)
    (hupper : ResolventTestUpperStatement a) (hfinite : ResolventFiniteTestStatement a) :
    ResolventSpectralStatement a := by
  intro r hr t ht
  apply le_antisymm
  · apply iSup_le
    intro X
    split_ifs with hX
    · exact hupper r hr t ht X hX
    · exact bot_le
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    obtain ⟨X,hX,heq⟩ := hfinite r hr t ht s
    rw [← heq]
    unfold resolventValue
    apply le_iSup_of_le X
    simp only [hX, ↓reduceIte]
    exact le_rfl

theorem relative_integrand_lower_limit (a : HilbertBasis ℕ ℂ E)
    (hcont : FiniteRankTestContinuityStatement a) : RelativeIntegrandLowerLimitStatement a := by
  intro r s hr hs hc t ht
  rw [relativeIntegrand, resolventValue, ENNReal.mul_iSup]
  apply iSup_le
  intro X
  split_ifs with hX
  · have hlim := (ENNReal.continuous_const_mul (a := relativeKernel t)
        ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont r s hr hs hc X hX t))
    have hb : ∀ᶠ n in atTop,
        relativeKernel t * ENNReal.ofReal (finiteRankTest a (r n).first (r n).second X t) ≤
          relativeIntegrand a (r n) t := by
      apply Eventually.of_forall
      intro n
      have hQ : ENNReal.ofReal (finiteRankTest a (r n).first (r n).second X t) ≤
          resolventValue a (r n).first (r n).second t := by
        unfold resolventValue
        apply le_iSup_of_le X
        simp only [hX, ↓reduceIte]
        exact le_rfl
      exact mul_le_mul le_rfl hQ bot_le bot_le
    exact hlim.liminf_eq.symm.le.trans (liminf_le_liminf hb)
  · simp

theorem scalar_resolvent_measurable (p q : ℝ) :
    Measurable (fun t => relativeKernel t * scalarResolvent p q t) := by
  unfold relativeKernel scalarResolvent
  split_ifs <;> fun_prop

theorem relative_integral_identity (a : HilbertBasis ℕ ℂ E)
    (hscalar : ScalarRelativeIntegralStatement) (hres : ResolventSpectralStatement a) :
    RelativeIntegralIdentityStatement a := by
  intro r hr
  let w (ij : ℕ × ℕ) := ENNReal.ofReal (‖inner ℂ (r.secondBasis ij.2) (r.firstBasis ij.1)‖^2)
  let f (ij : ℕ × ℕ) (t : ℝ) := relativeKernel t *
    scalarResolvent (r.firstEigenvalue ij.1) (r.secondEigenvalue ij.2) t
  have hf (ij : ℕ × ℕ) : Measurable (f ij) := scalar_resolvent_measurable _ _
  calc
    r.value = ∑' ij : ℕ × ℕ, w ij * ∫⁻ t in Set.Ioi (0:ℝ), f ij t ∂realLebesgue := by
      unfold RelativePair.value relativeEntropy
      congr 1
      funext ij
      rw [hscalar _ _ (hr.2.2.1.1 _) (hr.2.2.2.1 _)]
    _ = ∑' ij : ℕ × ℕ, ∫⁻ t in Set.Ioi (0:ℝ), w ij * f ij t ∂realLebesgue := by
      congr 1
      funext ij
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ t in Set.Ioi (0:ℝ), ∑' ij : ℕ × ℕ, w ij * f ij t ∂realLebesgue := by
      exact (lintegral_tsum (μ := realLebesgue.restrict (Set.Ioi (0:ℝ)))
        (f := fun ij t => w ij * f ij t)
        (fun ij => (measurable_const.mul (hf ij)).aemeasurable)).symm
    _ = ∫⁻ t in Set.Ioi (0:ℝ), relativeIntegrand a r t ∂realLebesgue := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [relativeIntegrand, hres r hr t ht, ← ENNReal.tsum_mul_left]
      congr 1
      funext ij
      dsimp only [f]
      ac_rfl

theorem relative_integrand_measurable (a : HilbertBasis ℕ ℂ E)
    (hres : ResolventSpectralStatement a) (r : RelativePair E) (hr : r.Valid a) :
    AEMeasurable (relativeIntegrand a r) (realLebesgue.restrict (Set.Ioi (0:ℝ))) := by
  let f (t : ℝ) := ∑' ij : ℕ × ℕ,
    ENNReal.ofReal (‖inner ℂ (r.secondBasis ij.2) (r.firstBasis ij.1)‖^2) *
      (relativeKernel t * scalarResolvent (r.firstEigenvalue ij.1) (r.secondEigenvalue ij.2) t)
  have hf : Measurable f := Measurable.tsum (fun ij =>
    measurable_const.mul (scalar_resolvent_measurable _ _))
  apply hf.aemeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [relativeIntegrand, hres r hr t ht, ← ENNReal.tsum_mul_left]
  dsimp only [f]
  congr 1
  funext ij
  ac_rfl

theorem relative_entropy_lower_semicontinuity (a : HilbertBasis ℕ ℂ E)
    (hidentity : RelativeIntegralIdentityStatement a)
    (hres : ResolventSpectralStatement a)
    (hlower : RelativeIntegrandLowerLimitStatement a) :
    RelativeEntropyLowerSemicontinuityStatement a := by
  intro r s hr hs hconv
  rw [hidentity s hs]
  calc
    _ ≤ ∫⁻ t in Set.Ioi (0:ℝ), liminf (fun n => relativeIntegrand a (r n) t) atTop
        ∂realLebesgue := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hlower r s hr hs hconv t ht
    _ ≤ liminf (fun n => ∫⁻ t in Set.Ioi (0:ℝ), relativeIntegrand a (r n) t
        ∂realLebesgue) atTop := lintegral_liminf_le' (fun n =>
          relative_integrand_measurable a hres (r n) (hr n))
    _ = _ := by simp_rw [← hidentity _ (hr _)]

end
end SFLean.Full.Entropy
