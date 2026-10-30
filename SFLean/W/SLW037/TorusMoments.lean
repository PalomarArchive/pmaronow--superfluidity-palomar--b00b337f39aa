module

public import SFLean.W.SLW037.GaussianMoments
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH013.Winding

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] torusBridge euclideanBridge

theorem measurable_vector_winding (N : ℕ) (L : Length) : Measurable (winding N L) :=
  SFLean.Full.W.PATH013.measurable_winding lift_exists lift_displacement_unique N L

lemma winding_projected (N : ℕ) (L : Length) (π : PermCode N) (x : ContainerPath N) :
    winding N L (π, projectedPath N L x) =
      L.val⁻¹ • ∑ i, (x oneTime i - x zeroTime i) := by
  unfold winding
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact displacement_eq_of_lift L _ (containerParticlePath N x i) (fun _ _ => rfl)

lemma winding_bridge_second_moment (N : ℕ) (L : Length) (s : Duration)
    (Y Z : Start N) (π : PermCode N) :
    (∫⁻ x, ENNReal.ofReal (‖winding N L (π,projectedPath N L x)‖ ^ 2)
      ∂euclideanBridge N s Y Z) =
      ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (Z i - Y i)‖ ^ 2) * endpointWeight N s Y Z := by
  haveI := (OAIBridge.euclidean_endpoint N s Y Z).1
  rw [euclideanBridge, lintegral_smul_measure, smul_eq_mul]
  have heq : (fun x => ENNReal.ofReal (‖winding N L (π,projectedPath N L x)‖ ^ 2)) =ᵐ[
      normalizedEuclideanBridge N s Y Z] fun _ =>
        ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (Z i - Y i)‖ ^ 2) := by
    filter_upwards [(OAIBridge.euclidean_endpoint N s Y Z).2] with x hx
    rw [winding_projected, hx.1, hx.2]
  rw [lintegral_congr_ae heq, lintegral_const, measure_univ, mul_one, mul_comm]

theorem torus_bridge_moment_bound (N : ℕ) (L : Length) (s : Duration) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (Y Z : Start N) (π : PermCode N),
      (∫⁻ x, ENNReal.ofReal (‖winding N L (π,x)‖ ^ 2) ∂torusBridge N L s Y Z) ≤ B := by
  obtain ⟨K, _, hK⟩ := endpoint_weight_second_moment N L s
  obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds
    L (addDuration s s)
  refine ⟨ENNReal.ofReal K * ENNReal.ofReal C ^ N,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), ?_⟩
  intro Y Z π
  have hF : Measurable (fun x : ConfigurationPath N L =>
      ENNReal.ofReal (‖winding N L (π,x)‖ ^ 2)) :=
    (((measurable_vector_winding N L).comp measurable_prodMk_left).norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∑' k : Sector N,
        ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (liftedEndpoint N L Z k i - Y i)‖ ^ 2) *
          endpointWeight N s Y (liftedEndpoint N L Z k) := by
      rw [torusBridge, lintegral_sum_measure]
      apply tsum_congr
      intro k
      rw [lintegral_map hF (SFLean.Full.W.PATH013.measurable_projectedPath N L)]
      exact winding_bridge_second_moment N L s Y _ π
    _ ≤ ∑' k : Sector N, ENNReal.ofReal K *
        endpointWeight N (addDuration s s) Y (liftedEndpoint N L Z k) :=
      ENNReal.tsum_le_tsum fun k => hK Y _
    _ = ENNReal.ofReal K * ∑' k : Sector N,
        endpointWeight N (addDuration s s) Y (liftedEndpoint N L Z k) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (lifted_weight_sum_bound N L (addDuration s s) Y Z C hC)

theorem torus_raw_moment_bound (N : ℕ) (L : Length) (a : ℝ) (s : Duration) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Y Z : Config N (Torus L),
      (∫⁻ d, ENNReal.ofReal (‖(torusGas N L a).piece d‖ ^ 2)
        ∂rawSlab (torusGas N L a) s (Y,Z)) ≤ B := by
  obtain ⟨B, hB, hb⟩ := torus_bridge_moment_bound N L s
  refine ⟨permutationBound N B, permutationBound_lt_top N hB, ?_⟩
  intro Y Z
  apply rawSlab_moment_bound (torusGas N L a) s (measurable_vector_winding N L)
  intro π
  exact hb (representative N L Y) (representative N L (fun i => Z (π i))) ⟨π,π.bijective⟩

end SFLean.Full.W.SLW037
