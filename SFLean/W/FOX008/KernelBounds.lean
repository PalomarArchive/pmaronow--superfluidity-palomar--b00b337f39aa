module

public import SFLean.Full.Operators.Fix.Paths
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH024.Normalizer
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH013.Domains

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.FOX008

open SFLean.Full.Operators SFLean.Full.Defs

theorem euclideanBridge_mass (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    Paths.euclideanBridge N β X Y univ = Paths.endpointWeight N β X Y := by
  let : IsProbabilityMeasure Paths.noiseLaw := by unfold Paths.noiseLaw; infer_instance
  let : IsProbabilityMeasure (Paths.independentNoise N) := by
    unfold Paths.independentNoise
    infer_instance
  simp [Paths.euclideanBridge, Paths.normalizedEuclideanBridge]

theorem torusBridge_mass_bound (N : ℕ) (L : Length) (β : Paths.Duration)
    (C : ℝ) (hC : ∀ z : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (Paths.heatDensity β (z + L.val • Paths.integerVector k))) ≤ ENNReal.ofReal C)
    (X Y : Paths.Start N) :
    Paths.torusBridge N L β X Y univ ≤ ENNReal.ofReal C ^ N := by
  rw [Paths.torusBridge, Measure.sum_apply _ MeasurableSet.univ]
  calc
    _ = ∑' k : Paths.Sector N,
        Paths.endpointWeight N β X (Paths.liftedEndpoint N L Y k) := by
      apply tsum_congr
      intro k
      rw [Measure.map_apply (PATH024.continuous_projectedPath N L).measurable
        MeasurableSet.univ]
      simpa using euclideanBridge_mass N β X (Paths.liftedEndpoint N L Y k)
    _ = ∏ i : Fin N, ∑' k : Fin 3 → ℤ,
        ENNReal.ofReal (Paths.heatDensity β (Y i - X i + L.val • Paths.integerVector k)) := by
      simp only [Paths.endpointWeight, Paths.liftedEndpoint, add_sub_right_comm]
      exact PATH024.tsum_fin_prod N (fun i k => ENNReal.ofReal
        (Paths.heatDensity β (Y i - X i + L.val • Paths.integerVector k)))
    _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
    _ = ENNReal.ofReal C ^ N := by simp

theorem killedKernel_bound (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (C : ℝ) (hC : ∀ z : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (Paths.heatDensity β (z + L.val • Paths.integerVector k))) ≤ ENNReal.ofReal C)
    (X Y : Configuration N L) :
    Paths.killedKernel N L a β X Y ≤ ENNReal.ofReal C ^ N := by
  exact (measure_mono (subset_univ _)).trans
    (torusBridge_mass_bound N L β C hC (Paths.representative N L X)
      (Paths.representative N L Y))

theorem symmetrizedKernel_uniform_bound (N : ℕ) (L : Length) (β : Paths.Duration) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ a X Y, Paths.symmetrizedKernel N L a β X Y ≤ B := by
  obtain ⟨C, _, hC⟩ := PATH009.GaussianLatticeBoundStatement_holds L β
  let B : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ _π : Equiv.Perm (Fin N), ENNReal.ofReal C ^ N
  refine ⟨B, ?_, ?_⟩
  · exact ENNReal.mul_ne_top
      (ne_of_lt (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos N)))
      (ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ =>
        ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  · intro a X Y
    exact mul_le_mul_right (Finset.sum_le_sum fun π _ =>
      killedKernel_bound N L a β C hC X (fun i => Y (π i))) _

theorem TorusKernelFiniteStatementV2_holds : Fix.TorusKernelFiniteStatementV2 := by
  intro N L a β X Y
  obtain ⟨B, hB, hbound⟩ := symmetrizedKernel_uniform_bound N L β
  exact ne_of_lt ((hbound a X Y).trans_lt (lt_top_iff_ne_top.mpr hB))

theorem measurable_symmetrizedKernel (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    Measurable (fun z : Configuration N L × Configuration N L =>
      Paths.symmetrizedKernel N L a β z.1 z.2) :=
  PATH024.measurable_symmetrizedKernel PATH008.EuclideanKernelMeasurableStatement_holds
    PATH013.DomainMeasurableStatement_holds N L a β

end SFLean.Full.W.FOX008
