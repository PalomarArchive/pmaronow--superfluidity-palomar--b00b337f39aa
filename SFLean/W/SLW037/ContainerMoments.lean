module

public import SFLean.W.SLW037.PhysicalBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem measurable_vector_area (N : ℕ) (o : R3) : Measurable (area N o) :=
  SFLean.Full.W.PATH006.measurable_area SFLean.Full.W.PATH007.AreaBorelStatement_holds N o

theorem container_raw_moment_bound (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (o : R3)
    (hΩ : Bornology.IsBounded Ω) (s : Duration) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Y Z : Config N R3,
      Y ∈ (containerGas N L a Ω o).configurations →
      Z ∈ (containerGas N L a Ω o).configurations →
      (∫⁻ d, ENNReal.ofReal (‖(containerGas N L a Ω o).piece d‖ ^ 2)
        ∂rawSlab (containerGas N L a Ω o) s (Y,Z)) ≤ B := by
  obtain ⟨R, hR, ho, hend⟩ := SFLean.Full.W.PATH006.endpoint_radius L Ω o hΩ
  obtain ⟨C, _hC, hb⟩ := area_endpoint_estimates s R hR
  let B : ℝ≥0∞ := (N : ℝ≥0∞) ^ 2 *
    (SFLean.Full.W.PATH006.densityBound N s * ENNReal.ofReal C)
  have hB : B < ⊤ := ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top (SFLean.Full.W.PATH006.densityBound_ne_top N s).lt_top
      ENNReal.ofReal_lt_top)
  refine ⟨permutationBound N B, permutationBound_lt_top N hB, ?_⟩
  intro Y Z hY hZ
  apply rawSlab_moment_bound (containerGas N L a Ω o) s (measurable_vector_area N o)
  intro π
  change (∫⁻ x, ENNReal.ofReal (‖∑ i, singleArea o (containerParticlePath N x i)‖ ^ 2)
    ∂euclideanBridge N s Y (fun i => Z (π i))) ≤ B
  have hm (i : Fin N) : Measurable (fun x : ContainerPath N =>
      singleArea o (containerParticlePath N x i)) :=
    (SFLean.Full.W.PATH007.AreaBorelStatement_holds o).1.comp
      (SFLean.Full.W.PATH006.continuous_particle N i).measurable
  have hp (i : Fin N) : (∫⁻ x, ENNReal.ofReal
      (‖singleArea o (containerParticlePath N x i)‖ ^ 2)
      ∂euclideanBridge N s Y (fun i => Z (π i))) ≤
      SFLean.Full.W.PATH006.densityBound N s * ENNReal.ofReal C := by
    apply SFLean.Full.W.PATH006.particle_second_moment
      SFLean.Full.W.PATH007.AreaBorelStatement_holds N s Y (fun i => Z (π i)) o i C
    exact (hb (Y i) (Z (π i)) o (hend _ (hY.1 i)) (hend _ (hZ.1 (π i))) ho).2
  simpa only [Fintype.card_fin] using
    lintegral_norm_sum_sq_bound (euclideanBridge N s Y (fun i => Z (π i)))
      (fun i x => singleArea o (containerParticlePath N x i)) hm
      (SFLean.Full.W.PATH006.densityBound N s * ENNReal.ofReal C) hp

end SFLean.Full.W.SLW037
