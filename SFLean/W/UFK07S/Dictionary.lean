module

public import SFLean.W.UFK07S.Periodization

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem coverExpectation_eq_noise (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (t : Duration) (x y : ι → ℝ) :
    coverExpectation κ (coverDomain L G) t x y = ENNReal.ofReal
      (∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)
          ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by unfold bridgeNoiseLaw; infer_instance
  let F (noise : ι → Noise) : BridgeFamily ι := fun i => bridge (noise i)
  have hF : Measurable F := Measurable.of_eval fun i => measurable_bridge.comp (measurable_pi_apply i)
  have hmap : (bridgeNoiseLaw ι).map F = bridgeFamilyLaw ι :=
    Measure.pi_map_pi fun _ => measurable_bridge.aemeasurable
  unfold coverExpectation
  rw [← hmap, lintegral_map (measurable_raw_survival κ _ (coverDomain_open hG) t x y) hF]
  have he (noise : ι → Noise) :
      survival (coverDomain L G) (rawPath κ t x y (F noise)) =
        ENNReal.ofReal (pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)) := by
    unfold survival pathWeight
    simp only [integral_zero, mul_zero, neg_zero, Real.exp_zero]
    change (if ∀ u, periodicProject ι L (rawPath κ t x y (F noise) u) ∈ G then 1 else 0) =
      ENNReal.ofReal (if ∀ u, periodicProject ι L (rawPath κ t x y (F noise) u) ∈ G
        then (1 : ℝ) else 0)
    split_ifs <;> simp only [ENNReal.ofReal_one, ENNReal.ofReal_zero]
  simp_rw [he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG (fun _ => 0) measurable_const 0
      (by intro _; simp) t _ (HFKA.measurable_periodicBridgePath ι L κ t _ _)
  · exact ae_of_all _ fun noise => HFKA.pathWeight_nonneg G (fun _ => 0) t _

theorem coverKilledMass_eq_noise (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration) (x y : ι → ℝ) :
    coverKilledMass κ (coverDomain L G) t x y = ENNReal.ofReal
      (gaussianDensity ι κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) *
        ∫ noise, pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)
            ∂bridgeNoiseLaw ι) := by
  unfold coverKilledMass
  rw [coverExpectation_eq_noise κ G hG]
  exact (ENNReal.ofReal_mul (coverDensity_nonneg κ hκ t x y)).symm

theorem periodicMass_eq_latticeSum (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G (fun _ => 0) t x y =
      latticeSum L κ G t (periodicRepresentative ι L x) (periodicRepresentative ι L y) := by
  unfold periodicMass latticeSum
  apply tsum_congr
  intro k
  exact (coverKilledMass_eq_noise κ hκ G hG t _ _).symm

end SFLean.Full.W.UFK07S
