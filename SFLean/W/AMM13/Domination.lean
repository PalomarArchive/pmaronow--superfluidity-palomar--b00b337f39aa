module

public import SFLean.W.AMM13.BridgeSplit
public import SFLean.W.AMM13.Heat
public import SFLean.W.F2OP002.KernelBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

theorem endpointWeight_one_bound (H : ℝ) (hH : (4*Real.pi)^(-3/2 : ℝ) ≤ H)
    (t : ℝ) (ht : 0 < t) (X Z : Start 1) :
    endpointWeight 1 (duration t) X Z ≤ ENNReal.ofReal (H*t^(-3/2 : ℝ)) := by
  simp only [endpointWeight, Fin.prod_univ_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (4*Real.pi*(duration t).val)^(-3/2 : ℝ) := F2OP002.heatDensity_le _ _
    _ = (4*Real.pi)^(-3/2 : ℝ)*t^(-3/2 : ℝ) := by
      rw [show (duration t).val = t by simp [duration, ht],
        Real.mul_rpow (by positivity) ht.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

theorem endpointWeight_one_lifts (L : Length) (t : ℝ) (M : Start 1) (z : R3) :
    (∑' k : Sector 1, endpointWeight 1 (duration t) M (liftedEndpoint 1 L (fun _ => z) k)) =
      ∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (heatDensity (duration t) (z-M 0+L.val • integerVector k)) := by
  unfold endpointWeight liftedEndpoint
  rw [F2SAN009.tsum_finite_product 1 (fun i k => ENNReal.ofReal
    (heatDensity (duration t) (z+L.val • integerVector k-M i)))]
  simp only [Fin.prod_univ_one]
  apply tsum_congr
  intro k
  congr 2
  abel

theorem freeBridge_prefix_bound (H : ℝ) (hH : (4*Real.pi)^(-3/2 : ℝ) ≤ H)
    (hlift : ∀ L : Length, 1 ≤ L.val → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity (duration t)
        (x+L.val • integerVector k))) ≤ ENNReal.ofReal (H*t^(-3/2 : ℝ)))
    (g : Geometry) (hg : geometricRanges g) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (y z : R3) (B : Set SinglePath) (hB : MeasurableSet B) :
    freeBridge g 1 (2*t) (fun _ => y) (fun _ => z) (prefixEvent B) ≤
      ENNReal.ofReal (H*t^(-3/2 : ℝ))*motion t y B := by
  let F : Start 1 → ℝ≥0∞ := fun M =>
    euclideanBridge 1 (duration t) (fun _ => y) M (particleEvent B)
  have hF : Measurable F :=
    (Measure.measurable_coe (particleEvent_measurable hB)).comp
      (SLW015.measurable_euclidean_bridge 1 (duration t)).of_uncurry_left
  have hpay : (∫⁻ M, ENNReal.ofReal (H*t^(-3/2 : ℝ))*F M ∂configurationLebesgue 1) =
      ENNReal.ofReal (H*t^(-3/2 : ℝ))*motion t y B := by
    rw [lintegral_const_mul _ hF]
    rw [unpinned_particle t ht y B hB]
  cases g with
  | container U =>
    rw [freeBridge, duration_double t ht, euclidean_prefix_split _ _ _ B hB]
    apply le_trans (lintegral_mono (fun M => ?_)) (le_of_eq hpay)
    change F M*endpointWeight 1 (duration t) M (fun _ => z) ≤
      ENNReal.ofReal (H*t^(-3/2 : ℝ))*F M
    exact (mul_le_mul' le_rfl (endpointWeight_one_bound H hH t ht M (fun _ => z))).trans_eq (mul_comm _ _)
  | torus L =>
    obtain ⟨K, hK, hKL⟩ := hg
    have hL : 1 ≤ L.val := by rw [hKL]; exact_mod_cast (show 1 ≤ K by omega)
    have hG (k : Sector 1) : Measurable (fun M : Start 1 =>
        F M*endpointWeight 1 (duration t) M (liftedEndpoint 1 L (fun _ => z) k)) :=
      hF.mul ((PATH018.measurable_endpointWeight 1 (duration t)).of_uncurry_right)
    simp only [freeBridge, Measure.sum_apply _ (prefixEvent_measurable hB)]
    simp_rw [duration_double t ht, euclidean_prefix_split _ _ _ B hB]
    calc
      _ = ∫⁻ M, ∑' k : Sector 1,
          F M*endpointWeight 1 (duration t) M (liftedEndpoint 1 L (fun _ => z) k)
          ∂configurationLebesgue 1 := (lintegral_tsum (fun k => (hG k).aemeasurable)).symm
      _ = ∫⁻ M, F M*(∑' k : Sector 1,
          endpointWeight 1 (duration t) M (liftedEndpoint 1 L (fun _ => z) k))
          ∂configurationLebesgue 1 := by simp_rw [ENNReal.tsum_mul_left]
      _ ≤ ∫⁻ M, ENNReal.ofReal (H*t^(-3/2 : ℝ))*F M ∂configurationLebesgue 1 := by
        apply lintegral_mono
        intro M
        dsimp only
        rw [endpointWeight_one_lifts]
        exact (mul_le_mul' le_rfl (hlift L hL t ht ht1 (z-M 0))).trans_eq (mul_comm _ _)
      _ = _ := hpay

theorem HalfBridgeDominationStatement_holds : HalfBridgeDominationStatement := by
  obtain ⟨H, hH, hbase, hlift⟩ := uniform_lift_heat
  refine ⟨H, hH, ?_⟩
  intro g t y z B hg ht ht1 hB hinv
  change freeBridge g 1 (2*t) (fun _ => y) (fun _ => z)
    (prefixEvent B ∪ suffixEvent B) ≤ _
  apply (measure_union_le _ _).trans
  rw [freeBridge_right_prefix g (2*t) y z B hB hinv]
  calc
    _ ≤ ENNReal.ofReal (H*t^(-3/2 : ℝ))*motion t y B+
        ENNReal.ofReal (H*t^(-3/2 : ℝ))*motion t z B :=
      add_le_add (freeBridge_prefix_bound H hbase hlift g hg t ht ht1 y z B hB)
        (freeBridge_prefix_bound H hbase hlift g hg t ht ht1 z y B hB)
    _ = _ := (mul_add _ _ _).symm

end SFLean.Full.W.AMM13
