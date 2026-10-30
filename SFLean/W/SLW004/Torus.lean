module

public import SFLean.W.SLW004.GaussianMoments
public import SFLean.W.PATH013.Winding
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW004
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem winding_projected (N : ℕ) (L : Length) (π : PermCode N) (x : ContainerPath N) :
    winding N L (π, projectedPath N L x) =
      L.val⁻¹ • ∑ i, (x oneTime i - x zeroTime i) := by
  unfold winding
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact displacement_eq_of_lift L _ (containerParticlePath N x i) (fun _ _ => rfl)

theorem euclidean_winding_moment (N : ℕ) (L : Length) (s : Duration)
    (X Y : Start N) (π : PermCode N) :
    (∫⁻ x, ENNReal.ofReal (‖winding N L (π, projectedPath N L x)‖ ^ 2)
      ∂euclideanBridge N s X Y) =
      ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (Y i - X i)‖ ^ 2) * endpointWeight N s X Y := by
  rw [euclideanBridge, lintegral_smul_measure]
  let := (OAIBridge.euclidean_endpoint N s X Y).1
  have hc : ∀ᵐ x ∂normalizedEuclideanBridge N s X Y,
      ENNReal.ofReal (‖winding N L (π, projectedPath N L x)‖ ^ 2) =
        ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (Y i - X i)‖ ^ 2) := by
    filter_upwards [(OAIBridge.euclidean_endpoint N s X Y).2] with x hx
    rw [winding_projected, hx.1, hx.2]
  rw [lintegral_congr_ae hc, lintegral_const, measure_univ, mul_one]
  exact mul_comm _ _

theorem measurable_winding (N : ℕ) (L : Length) : Measurable (winding N L) :=
  PATH013.measurable_winding lift_exists lift_displacement_unique N L

theorem torus_bridge_moment (N : ℕ) (L : Length) (s : Duration) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (X Y : Start N) (π : PermCode N),
      (∫⁻ x, ENNReal.ofReal (‖winding N L (π,x)‖ ^ 2) ∂torusBridge N L s X Y) ≤ B := by
  obtain ⟨C, hC, hlat⟩ := lattice_endpoint_bound N L (doubleDuration s)
  refine ⟨ENNReal.ofReal (windingHeatConstant N L s) * C,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ?_⟩
  intro X Y π
  have hF : Measurable (fun x : ConfigurationPath N L =>
      ENNReal.ofReal (‖winding N L (π,x)‖ ^ 2)) :=
    (((measurable_winding N L).comp measurable_prodMk_left).norm.pow_const 2).ennreal_ofReal
  unfold torusBridge
  rw [lintegral_sum_measure]
  calc
    _ = ∑' k : Sector N,
        ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (liftedEndpoint N L Y k i - X i)‖ ^ 2) *
          endpointWeight N s X (liftedEndpoint N L Y k) := by
      apply tsum_congr
      intro k
      rw [lintegral_map hF (PATH013.measurable_projectedPath N L)]
      exact euclidean_winding_moment N L s X (liftedEndpoint N L Y k) π
    _ ≤ ∑' k : Sector N, ENNReal.ofReal (windingHeatConstant N L s) *
        endpointWeight N (doubleDuration s) X (liftedEndpoint N L Y k) :=
      ENNReal.tsum_le_tsum fun k => winding_heat_product_bound N L s X (liftedEndpoint N L Y k)
    _ = ENNReal.ofReal (windingHeatConstant N L s) *
        ∑' k : Sector N, endpointWeight N (doubleDuration s) X (liftedEndpoint N L Y k) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (hlat X Y)

theorem torus_raw_moment (N : ℕ) (L : Length) (a : ℝ) (s : Duration) :
    ∃ C : NNReal, ∀ Y Z,
      (∫⁻ d, ENNReal.ofReal (‖winding N L d‖ ^ 2)
        ∂rawSlab (torusGas N L a) s (Y,Z)) ≤ C := by
  obtain ⟨B, hB, hb⟩ := torus_bridge_moment N L s
  have hfactor : (N.factorial : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by positivity)
  obtain ⟨C, hC⟩ := finite_bound_to_nnreal
    ((N.factorial : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) * B)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hfactor (by simp)) hB)
  refine ⟨C, ?_⟩
  intro Y Z
  apply le_trans _ hC
  apply rawSlab_lintegral_le (torusGas N L a) s Y Z
    (fun d => ENNReal.ofReal (‖winding N L d‖ ^ 2))
    (((measurable_winding N L).norm.pow_const 2).ennreal_ofReal) B
  intro π
  exact hb (representative N L Y) (representative N L (fun i => Z (π i))) ⟨π, π.bijective⟩

end SFLean.Full.W.SLW004
