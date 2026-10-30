module

public import SFLean.W.HFKA.PeriodicMass
public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19S

open Contrib.BHYP HFKA

theorem pathWeight_sandwich {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X)
    (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    Real.exp (-M*t.val) * pathWeight G (fun _ => 0) t p ≤ pathWeight G V t p ∧
      pathWeight G V t p ≤ Real.exp (M*t.val) * pathWeight G (fun _ => 0) t p := by
  by_cases hs : ∀ s, p s ∈ G
  · simpa only [pathWeight_zero, if_pos hs, mul_one] using
      And.intro (pathWeight_survival_lower G V M hbound t p hi hs)
        (pathWeight_le_exp G V M hbound t p hi)
  · simp only [pathWeight, if_neg hs, mul_zero, le_refl, and_self]

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
  (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
  (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
  (hbound : ∀ x, |V x| ≤ M)

include hκ hG hV hbound

theorem periodicMass_sandwich (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    ENNReal.ofReal (Real.exp (-M*t.val)) * periodicMass ι L κ G (fun _ => 0) t x y ≤
      periodicMass ι L κ G V t x y ∧
    periodicMass ι L κ G V t x y ≤
      ENNReal.ofReal (Real.exp (M*t.val)) * periodicMass ι L κ G (fun _ => 0) t x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  let X : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)
  let Y (k : ι → ℤ) : Euclidean ι :=
    WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ))
  let p (k : ι → ℤ) := periodicBridgePath ι L κ t X (Y k)
  have hi (k : ι → ℤ) := bridgeWeight_integrable (bridgeNoiseLaw ι) G hG V hV M
    hbound t (p k) (measurable_periodicBridgePath ι L κ t X (Y k))
  have hi₀ (k : ι → ℤ) := bridgeWeight_integrable (bridgeNoiseLaw ι) G hG
    (fun _ => 0) measurable_const 0 (by intro _; simp) t (p k)
    (measurable_periodicBridgePath ι L κ t X (Y k))
  have hb (k : ι → ℤ) :
      Real.exp (-M*t.val) * (∫ w, pathWeight G (fun _ => 0) t (p k w) ∂bridgeNoiseLaw ι) ≤
        ∫ w, pathWeight G V t (p k w) ∂bridgeNoiseLaw ι := by
    rw [← integral_const_mul]
    apply integral_mono ((hi₀ k).const_mul _) (hi k)
    intro w
    exact (pathWeight_sandwich G V M hbound t (p k w)
      (timePotential_integrable V hV M hbound (p k w) (p k w).continuous.measurable)).1
  have hu (k : ι → ℤ) :
      (∫ w, pathWeight G V t (p k w) ∂bridgeNoiseLaw ι) ≤
        Real.exp (M*t.val) * (∫ w, pathWeight G (fun _ => 0) t (p k w) ∂bridgeNoiseLaw ι) := by
    rw [← integral_const_mul]
    apply integral_mono (hi k) ((hi₀ k).const_mul _)
    intro w
    exact (pathWeight_sandwich G V M hbound t (p k w)
      (timePotential_integrable V hV M hbound (p k w) (p k w).continuous.measurable)).2
  constructor
  · change ENNReal.ofReal _ * (∑' k, ENNReal.ofReal (gaussianDensity ι κ t X (Y k) *
        ∫ w, pathWeight G (fun _ => 0) t (p k w) ∂bridgeNoiseLaw ι)) ≤ _
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = gaussianDensity ι κ t X (Y k) * (Real.exp (-M*t.val) *
          ∫ w, pathWeight G (fun _ => 0) t (p k w) ∂bridgeNoiseLaw ι) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb k) (gaussianDensity_nonneg ι κ hκ t X (Y k))
  · change _ ≤ ENNReal.ofReal _ * (∑' k, ENNReal.ofReal (gaussianDensity ι κ t X (Y k) *
        ∫ w, pathWeight G (fun _ => 0) t (p k w) ∂bridgeNoiseLaw ι))
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ gaussianDensity ι κ t X (Y k) * (Real.exp (M*t.val) *
          ∫ w, pathWeight G (fun _ => 0) t (p k w) ∂bridgeNoiseLaw ι) :=
        mul_le_mul_of_nonneg_left (hu k) (gaussianDensity_nonneg ι κ hκ t X (Y k))
      _ = _ := by ring

include hM

theorem periodicKernel_eq_real (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G V t x y = ((periodicMass ι L κ G V t x y).toReal : ℝ) := by
  exact if_neg (PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM hbound t x y)

theorem periodicKernel_sub_zero_bound (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    ‖periodicKernel ι L κ G V t x y - periodicKernel ι L κ G (fun _ => 0) t x y‖ ≤
      (Real.exp (M*t.val)-1) * ‖periodicKernel ι L κ G (fun _ => 0) t x y‖ := by
  have hf₀ := PeriodicMassFinitenessStatement_holds ι L κ hκ G hG
    (fun _ => 0) measurable_const 0 le_rfl (by intro _; simp) t x y
  have hf := PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM hbound t x y
  have hb := periodicMass_sandwich ι L κ hκ G hG V hV M hbound t x y
  have hlo := ENNReal.toReal_mono hf hb.1
  have hup := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₀) hb.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hlo hup
  rw [periodicKernel_eq_real ι L κ hκ G hG V hV M hM hbound,
    HFKA06.periodicKernel_zero_eq ι L κ hκ G hG, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  apply abs_le.mpr
  have hexp : 2 ≤ Real.exp (M*t.val) + Real.exp (-M*t.val) := by
    linarith [Real.add_one_le_exp (M*t.val), Real.add_one_le_exp (-M*t.val)]
  constructor <;> nlinarith [ENNReal.toReal_nonneg (a := periodicMass ι L κ G (fun _ => 0) t x y)]

end SFLean.Full.W.UFK19S
