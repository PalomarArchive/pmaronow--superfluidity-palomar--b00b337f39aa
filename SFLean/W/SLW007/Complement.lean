module

public import SFLean.Full.Slabs.AreaRefinements
public import SFLean.W.PATH006.ContainerBounds
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH019.Finite
public import SFLean.W.PATH024.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.SLW007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem kernelMass_le_of_bridge_bound {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X)
    (s : Duration) (C : ℝ≥0∞) (hC : ∀ Y Z, G.bridge s Y Z univ ≤ C)
    (Y Z : Config N X) : kernelMass G s (Y, Z) ≤ C := by
  classical
  have hfac : (N.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero N
  calc
    kernelMass G s (Y, Z) = (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), G.bridge s Y (fun i => Z (π i)) G.survival := by
      simp only [kernelMass, rawSlab, Measure.smul_apply, smul_eq_mul,
        Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin N), C := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro π _
      exact (measure_mono (subset_univ _)).trans (hC _ _)
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel hfac (by simp), one_mul]

theorem torusBridge_mass_le (N : ℕ) (L : Length) (s : Duration)
    (C : ℝ) (hC : ∀ z : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity s (z + L.val • integerVector k))) ≤
        ENNReal.ofReal C) (Y Z : Start N) :
    torusBridge N L s Y Z univ ≤ ENNReal.ofReal C ^ N := by
  simp only [torusBridge, Measure.sum_apply _ MeasurableSet.univ,
    Measure.map_apply (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable
      MeasurableSet.univ, preimage_univ, SFLean.Full.W.PATH019.euclidean_mass]
  unfold endpointWeight liftedEndpoint
  simp_rw [add_sub_right_comm]
  rw [SFLean.Full.W.PATH024.tsum_fin_prod N (fun i k =>
    ENNReal.ofReal (heatDensity s (Z i - Y i + L.val • integerVector k)))]
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
    _ = _ := by simp

theorem ComplementBoundStatement_holds : SFLean.Full.Slabs.ComplementBoundStatement := by
  constructor
  · intro N L a _ s
    obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L s
    refine ⟨Real.toNNReal C ^ N, ?_⟩
    intro Y Z _ _
    apply kernelMass_le_of_bridge_bound
    intro Y Z
    exact torusBridge_mass_le N L s C hC _ _
  · intro N L a Ω x₀ _ s
    refine ⟨Real.toNNReal (Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ)) ^ N, ?_⟩
    intro Y Z _ _
    apply kernelMass_le_of_bridge_bound
    intro Y Z
    rw [containerGas, SFLean.Full.W.PATH019.euclidean_mass]
    exact SFLean.Full.W.PATH006.endpointWeight_le N s Y Z

end SFLean.Full.W.SLW007
