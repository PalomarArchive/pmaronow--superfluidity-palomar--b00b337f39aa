module

public import SFLean.Full.Slabs.Basic
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH024.Normalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW010
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge

theorem euclidean_endpoints (N : ℕ) (s : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂euclideanBridge N s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  unfold euclideanBridge
  exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N s Y Z).2 _

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Z : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Z k) = projectConfiguration N L Z := by
  funext i c
  simp [projectConfiguration, project, liftedEndpoint, integerVector,
    mul_comm L.val]

theorem torus_endpoints (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂torusBridge N L s Y Z,
      x zeroTime = projectConfiguration N L Y ∧ x oneTime = projectConfiguration N L Z := by
  unfold torusBridge
  apply Measure.ae_sum_iff.2
  intro k
  have hm := (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable
  apply (ae_map_iff hm.aemeasurable ?_).2
  · filter_upwards [euclidean_endpoints N s Y (liftedEndpoint N L Z k)] with x hx
    exact ⟨congrArg (projectConfiguration N L) hx.1,
      (congrArg (projectConfiguration N L) hx.2).trans (project_liftedEndpoint N L Z k)⟩
  · exact (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)

theorem euclidean_uniform_bound (N : ℕ) (s : Duration) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Y Z, euclideanBridge N s Y Z univ ≤ C := by
  let C : ℝ := Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ)
  refine ⟨ENNReal.ofReal C ^ N, ENNReal.pow_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro Y Z
  let := (OAIBridge.euclidean_endpoint N s Y Z).1
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  calc
    endpointWeight N s Y Z ≤ ∏ _ : Fin N, ENNReal.ofReal C := by
      apply Finset.prod_le_prod
      intro i _
      apply ENNReal.ofReal_le_ofReal
      unfold heatDensity
      exact mul_le_of_le_one_right
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) s.property.le) _)
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (mul_nonneg (by norm_num) s.property.le)))
    _ = _ := by simp

theorem torus_uniform_bound (N : ℕ) (L : Length) (s : Duration) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Y Z, torusBridge N L s Y Z univ ≤ C := by
  obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L s
  refine ⟨ENNReal.ofReal C ^ N, ENNReal.pow_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro Y Z
  have hm := (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable
  have hmass (k : Sector N) :
      euclideanBridge N s Y (liftedEndpoint N L Z k) univ =
        endpointWeight N s Y (liftedEndpoint N L Z k) := by
    let := (OAIBridge.euclidean_endpoint N s Y (liftedEndpoint N L Z k)).1
    simp [euclideanBridge]
  simp only [torusBridge, Measure.sum_apply _ MeasurableSet.univ,
    Measure.map_apply hm MeasurableSet.univ, preimage_univ, hmass]
  unfold endpointWeight liftedEndpoint
  simp_rw [add_sub_right_comm]
  rw [SFLean.Full.W.PATH024.tsum_fin_prod N (fun i k =>
    ENNReal.ofReal (heatDensity s (Z i - Y i + L.val • integerVector k)))]
  calc
    _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
    _ = _ := by simp

theorem measurable_physical_bridge_torus (N : ℕ) (L : Length) (a : ℝ) (s : Duration) :
    Measurable (fun c : Config N (Torus L) × Config N (Torus L) =>
      (torusGas N L a).bridge s c.1 c.2) := by
  change Measurable (fun c : Config N (Torus L) × Config N (Torus L) =>
    torusBridge N L s (representative N L c.1) (representative N L c.2))
  exact (SFLean.Full.W.PATH024.measurable_torusBridge
    SFLean.Full.W.PATH024.measurable_euclideanBridge N L s).comp
      (((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_fst).prodMk
        ((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_snd))

end SFLean.Full.W.SLW010
