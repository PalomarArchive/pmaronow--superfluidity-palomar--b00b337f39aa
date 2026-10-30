module

public import SFLean.W.UFK18O.FieldPeriodization

@[expose] public section

/-! Identification of the periodized weighted cover mass with the literal BHYP
periodic mass for a bounded measurable field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem fieldExpectation_eq_noise (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : ι → ℝ) :
    fieldExpectation κ (coverDomain L G) (coverField L V) t x y = ENNReal.ofReal
      (∫ noise, pathWeight G V t
        (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)
          ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by unfold bridgeNoiseLaw; infer_instance
  let F (noise : ι → Noise) : BridgeFamily ι := fun i => bridge (noise i)
  have hF : Measurable F :=
    Measurable.of_eval fun i => measurable_bridge.comp (measurable_pi_apply i)
  have hmap : (bridgeNoiseLaw ι).map F = bridgeFamilyLaw ι :=
    Measure.pi_map_pi fun _ => measurable_bridge.aemeasurable
  unfold fieldExpectation
  rw [← hmap, lintegral_map (measurable_raw_fieldWeight κ _ (coverDomain_open hG) _
    (measurable_coverField V hV) M (coverField_bound V M hbound) t x y) hF]
  have he (noise : ι → Noise) :
      fieldWeight (coverDomain L G) (coverField L V) t (rawPath κ t x y (F noise)) =
        ENNReal.ofReal (pathWeight G V t
          (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)) := rfl
  simp_rw [he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG V hV M hbound t _
      (HFKA.measurable_periodicBridgePath ι L κ t _ _)
  · exact ae_of_all _ fun noise => HFKA.pathWeight_nonneg G V t _

theorem fieldMass_eq_noise (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : ι → ℝ) :
    fieldMass κ (coverDomain L G) (coverField L V) t x y = ENNReal.ofReal
      (gaussianDensity ι κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) *
        ∫ noise, pathWeight G V t
          (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)
            ∂bridgeNoiseLaw ι) := by
  unfold fieldMass
  rw [fieldExpectation_eq_noise κ G hG V hV M hbound]
  exact (ENNReal.ofReal_mul (coverDensity_nonneg κ hκ t x y)).symm

theorem periodicMass_eq_fieldLatticeSum (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y =
      fieldLatticeSum L κ G V t (periodicRepresentative ι L x)
        (periodicRepresentative ι L y) := by
  unfold periodicMass fieldLatticeSum
  apply tsum_congr
  intro k
  exact (fieldMass_eq_noise κ hκ G hG V hV M hbound t _ _).symm

end SFLean.Full.W.UFK18O
