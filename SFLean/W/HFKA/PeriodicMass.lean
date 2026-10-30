module

public import SFLean.W.HFKA.BridgeWeights
public import SFLean.W.HFKA.Lattice

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA

open SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.BHYP

theorem periodicMass_le_free (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y ≤ ENNReal.ofReal (Real.exp (M*t.val)) *
      freeLatticeMass ι L κ t (WithLp.toLp 2 (periodicRepresentative ι L x))
        (WithLp.toLp 2 (periodicRepresentative ι L y)) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  let X : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)
  let Y (k : ι → ℤ) : Euclidean ι :=
    WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ))
  have hb (k : ι → ℤ) := bridgeWeight_integral_le (bridgeNoiseLaw ι) G hG V hV M hbound t
    (periodicBridgePath ι L κ t X (Y k)) (measurable_periodicBridgePath ι L κ t X (Y k))
  change (∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t X (Y k) *
    ∫ noise, pathWeight G V t (periodicBridgePath ι L κ t X (Y k) noise)
      ∂bridgeNoiseLaw ι)) ≤
    ENNReal.ofReal (Real.exp (M*t.val)) *
      ∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t X (Y k))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  calc
    _ ≤ ENNReal.ofReal (gaussianDensity ι κ t X (Y k) * Real.exp (M*t.val)) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hb k) (gaussianDensity_nonneg ι κ hκ t X (Y k)))
    _ = _ := by
      rw [ENNReal.ofReal_mul (gaussianDensity_nonneg ι κ hκ t X (Y k)), mul_comm]

theorem PeriodicMassFinitenessStatement_holds : PeriodicMassFinitenessStatement := by
  intro ι _ _ L κ hκ G hG V hV M _ hbound t x y
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (FreeLatticeFinitenessStatement_holds ι L κ hκ t _ _))
    (periodicMass_le_free ι L κ hκ G hG V hV M hbound t x y)

end SFLean.Full.W.HFKA
