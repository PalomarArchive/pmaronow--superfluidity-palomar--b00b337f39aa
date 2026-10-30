module

public import SFLean.W.UFK22O.Moment

@[expose] public section

/-! Endpoint-lift series for the zero-field, field and moment kernels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem tsum_ofReal_toReal {K : Type} (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hfin : (∑' k, ENNReal.ofReal (a k)) ≠ ⊤) :
    Summable a ∧ (∑' k, ENNReal.ofReal (a k)).toReal = ∑' k, a k := by
  have hs := ENNReal.summable_toReal hfin
  have he : (fun k => (ENNReal.ofReal (a k)).toReal) = a :=
    funext fun k => ENNReal.toReal_ofReal (ha k)
  rw [he] at hs
  refine ⟨hs, ?_⟩
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), he]

theorem periodicMass_def (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ)
    (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y =
      ∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        ∫ noise, pathWeight G V t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise)
            ∂bridgeNoiseLaw ι) := rfl

/-- Lift term of a nonnegative weight functional of the bridge path. -/
theorem liftTerm_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration) (X Y : Euclidean ι)
    (F : (ι → Noise) → ℝ) (hF : ∀ ω, 0 ≤ F ω) :
    0 ≤ gaussianDensity ι κ t X Y * ∫ noise, F noise ∂bridgeNoiseLaw ι :=
  mul_nonneg (HFKA.gaussianDensity_nonneg ι κ hκ t X Y) (integral_nonneg hF)

theorem periodicMass_toReal_series (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (x y : Periodic ι L) :
    Summable (fun k : ι → ℤ => gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        ∫ noise, pathWeight G V t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise)
            ∂bridgeNoiseLaw ι) ∧
    (periodicMass ι L κ G V t x y).toReal =
      ∑' k : ι → ℤ, gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        ∫ noise, pathWeight G V t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise)
            ∂bridgeNoiseLaw ι := by
  rw [periodicMass_def]
  apply tsum_ofReal_toReal
  · exact fun k => liftTerm_nonneg κ hκ t _ _ _ fun ω => HFKA.pathWeight_nonneg _ _ _ _
  · rw [← periodicMass_def]
    exact HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM hb t x y

theorem markedMass_toReal_series (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ z, W z ≤ C) (t : Duration) (u : Time)
    (x y : Periodic ι L) :
    Summable (fun k : ι → ℤ => gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        markedExpectation ι L κ G W t u (basePoint ι L x) (liftPoint ι L y k)) ∧
    (markedMass ι L κ G W t u x y).toReal =
      ∑' k : ι → ℤ, gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        markedExpectation ι L κ G W t u (basePoint ι L x) (liftPoint ι L y k) := by
  apply tsum_ofReal_toReal
  · exact fun k => liftTerm_nonneg κ hκ t _ _ _ fun ω =>
      (markedIntegrand_bound G W hW0 C hC t _ u).1
  · exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (periodicMass_zero_ne_top κ hκ G hG t x y))
      (markedMass_le κ hκ G hG W hW hW0 C hC0 hC t u x y)

theorem markedKernel_series (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (u : Time) (x y : Periodic ι L) :
    markedKernel ι L κ G V t u x y =
      ∑' k : ι → ℤ, gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        markedExpectation ι L κ G V t u (basePoint ι L x) (liftPoint ι L y k) := by
  have hVp : Measurable (fun z => max (V z) 0) := hV.max measurable_const
  have hVn : Measurable (fun z => max (-V z) 0) := hV.neg.max measurable_const
  have hp := markedMass_toReal_series κ hκ G hG _ hVp (fun _ => le_max_right _ _) M hM
    (fun z => max_le (le_of_abs_le (hb z)) hM) t u x y
  have hn := markedMass_toReal_series κ hκ G hG _ hVn (fun _ => le_max_right _ _) M hM
    (fun z => max_le (by have := neg_abs_le (V z); linarith [hb z]) hM) t u x y
  unfold markedKernel
  rw [hp.2, hn.2, ← hp.1.tsum_sub hn.1]
  apply tsum_congr
  intro k
  rw [← mul_sub]
  congr 1
  unfold markedExpectation
  have hbp : ∀ z, |max (V z) 0| ≤ M := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_of_abs_le (hb z)) hM
  have hbn : ∀ z, |max (-V z) 0| ≤ M := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by have := neg_abs_le (V z); linarith [hb z]) hM
  rw [← integral_sub (markedExpectation_integrable κ G hG _ hVp M hbp t u _ _)
    (markedExpectation_integrable κ G hG _ hVn M hbn t u _ _)]
  congr 1
  funext noise
  have hv (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [← mul_sub, hv]

theorem markedExpectation_abs_le (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (t : Duration) (u : Time) (X Y : Euclidean ι) :
    |markedExpectation ι L κ G V t u X Y| ≤
      M * ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y noise)
        ∂bridgeNoiseLaw ι := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hw0 : Integrable (fun noise => pathWeight G (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t X Y noise)) (bridgeNoiseLaw ι) :=
    HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG (fun _ => 0) measurable_const 0
      (by intro _; simp) t _ (HFKA.measurable_periodicBridgePath ι L κ t X Y)
  unfold markedExpectation
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hw0.const_mul M) (ae_of_all _ fun noise => ?_))
  have h0 := HFKA.pathWeight_nonneg G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y noise)
  dsimp only
  rw [abs_mul, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) h0

end SFLean.Full.W.UFK22O
