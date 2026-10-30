module

public import SFLean.Full.Operators.Fix.Paths
public import SFLean.W.CYW010.Measures
public import SFLean.W.OPW035.GaussianLatticeHeat

@[expose] public section

noncomputable section
open MeasureTheory Set
open SFLean.Full.Defs.Paths
open scoped ENNReal BigOperators

namespace SFLean.Full.W.FOX010

lemma shifted_gaussian_summable (L : Length) (β : Duration) (d : ℝ) :
    Summable (fun z : ℤ => Real.exp (-((d + L.val * (z : ℝ)) ^ 2) / (4 * β.val))) := by
  have hL : 0 < L.val := L.property
  have hβ : 0 < β.val := β.property
  have hb : 0 < 4 * β.val := by positivity
  have ha : 0 < L.val ^ 2 / (8 * β.val) := by positivity
  refine ((SFLean.Full.W.OPW035.summable_int_gaussian ha).mul_left
    (Real.exp (d ^ 2 / (4 * β.val)))).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) (fun z => ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : L.val ^ 2 * (z : ℝ) ^ 2 / 2 - d ^ 2 ≤
      (d + L.val * (z : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (L.val * (z : ℝ) + 2 * d)]
  calc
    _ ≤ -(L.val ^ 2 * (z : ℝ) ^ 2 / 2 - d ^ 2) / (4 * β.val) :=
      (div_le_div_iff_of_pos_right hb).mpr (neg_le_neg hs)
    _ = _ := by field_simp; ring

lemma heatDensity_lift_sum_finite (L : Length) (β : Duration) (x y : R3) :
    (∑' k : Fin 3 → ℤ,
      ENNReal.ofReal (heatDensity β (y + L.val • integerVector k - x))) ≠ ⊤ := by
  have he (k : Fin 3 → ℤ) :
      ENNReal.ofReal (heatDensity β (y + L.val • integerVector k - x)) =
        ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) *
          ∏ c : Fin 3, ENNReal.ofReal
            (Real.exp (-((y c - x c + L.val * (k c : ℝ)) ^ 2) / (4 * β.val))) := by
    have hβ : 0 < β.val := β.property
    have hn : 0 ≤ Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    unfold heatDensity
    rw [ENNReal.ofReal_mul hn, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, integerVector,
      smul_eq_mul]
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    congr 1
    apply Finset.prod_congr rfl
    intro c _
    congr 3
    ring
  simp_rw [he]
  rw [ENNReal.tsum_mul_left]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact SFLean.Full.W.OPW035.tsum_pi_prod_ne_top _
    (fun c => (shifted_gaussian_summable L β (y c - x c)).tsum_ofReal_ne_top)

lemma endpointWeight_lift_sum_finite (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) :
    (∑' k : Sector N, endpointWeight N β X (liftedEndpoint N L Y k)) ≠ ⊤ := by
  unfold endpointWeight liftedEndpoint
  exact SFLean.Full.W.OPW035.tsum_pi_prod_ne_top _
    (fun i => heatDensity_lift_sum_finite L β (X i) (Y i))

lemma torusBridge_finite (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    IsFiniteMeasure (torusBridge N L β X Y) := by
  constructor
  unfold torusBridge
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (SFLean.Full.W.CYW010.continuous_projected N L).measurable
    MeasurableSet.univ, preimage_univ, SFLean.Full.W.CYW010.bridge_mass]
  exact lt_top_iff_ne_top.mpr (endpointWeight_lift_sum_finite N L β X Y)

lemma killedKernel_finite (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) : killedKernel N L a β X Y ≠ ⊤ := by
  let := torusBridge_finite N L β (representative N L X) (representative N L Y)
  exact measure_ne_top _ _

theorem TorusKernelFiniteStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusKernelFiniteStatementV2 := by
  intro N L a β X Y
  unfold symmetrizedKernel
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · exact ENNReal.sum_ne_top.mpr (fun π _ => killedKernel_finite N L a β X (fun i => Y (π i)))

theorem ContainerKernelFiniteStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerKernelFiniteStatementV2 := by
  intro N U a β X Y
  unfold SFLean.Full.Operators.Fix.containerKernelMass
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · apply ENNReal.sum_ne_top.mpr
    intro σ _
    let := SFLean.Full.W.CYW010.bridge_finite N β
      (SFLean.Full.Operators.Fix.configurationStart X)
      (fun i => SFLean.Full.Operators.Fix.configurationStart Y (σ i))
    exact measure_ne_top _ _

end SFLean.Full.W.FOX010
