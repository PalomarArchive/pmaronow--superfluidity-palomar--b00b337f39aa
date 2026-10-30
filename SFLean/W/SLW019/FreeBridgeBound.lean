module

public import SFLean.Full.Slabs.Foundations
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH009.GaussianLattice

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW019
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem tsum_fin_prod {A : Type*} (n : ℕ) (f : Fin n → A → ℝ≥0∞) :
    (∑' k : Fin n → A, ∏ i, f i (k i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

theorem continuous_projectedPath (N : ℕ) (L : Length) : Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem torus_bridge_univ (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    torusBridge N L β X Y univ =
      ∏ i, ∑' k : Fin 3 → ℤ,
        ENNReal.ofReal (heatDensity β (Y i - X i + L.val • integerVector k)) := by
  rw [torusBridge, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (continuous_projectedPath N L).measurable MeasurableSet.univ,
    preimage_univ, PATH005.euclidean_bridge_univ]
  unfold endpointWeight liftedEndpoint
  simp_rw [add_sub_right_comm]
  exact tsum_fin_prod N (fun i k => ENNReal.ofReal
    (heatDensity β (Y i - X i + L.val • integerVector k)))

theorem FreeBridgeBoundStatement_holds : SFLean.Full.Slabs.FreeBridgeBoundStatement := by
  constructor
  · intro N L a _ β
    obtain ⟨C, hC, hb⟩ := PATH009.GaussianLatticeBoundStatement_holds L β
    refine ⟨Real.toNNReal (C ^ N), ?_⟩
    intro X Y
    change torusBridge N L β (representative N L X) (representative N L Y) univ ≤ _
    rw [torus_bridge_univ]
    calc
      _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hb _
      _ = (ENNReal.ofReal C) ^ N := by simp
      _ = (Real.toNNReal (C ^ N) : ℝ≥0∞) := by
        change (ENNReal.ofReal C) ^ N = ENNReal.ofReal (C ^ N)
        rw [ENNReal.ofReal_pow hC.le]
  · intro N L a Ω x₀ _ β
    refine ⟨Real.toNNReal (heatDensity β 0 ^ N), ?_⟩
    intro X Y
    change euclideanBridge N β X Y univ ≤ _
    calc
      _ ≤ endpointWeight N β 0 0 := PATH005.euclidean_bridge_le N β X Y univ
      _ = (Real.toNNReal (heatDensity β 0 ^ N) : ℝ≥0∞) := by
        change endpointWeight N β 0 0 = ENNReal.ofReal (heatDensity β 0 ^ N)
        rw [ENNReal.ofReal_pow (PATH005.heatDensity_pos β 0).le]
        simp [endpointWeight]

end SFLean.Full.W.SLW019
