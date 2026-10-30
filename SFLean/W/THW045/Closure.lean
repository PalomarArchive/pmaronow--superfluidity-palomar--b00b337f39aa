module

public import SFLean.W.THW045.Counts
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

theorem norm_sq_eq_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ X, ‖u X‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

theorem continuous_pairCount_integral (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) :
    Continuous (fun v : Scalar g j =>
      ∫ X, pairCount g I X * ‖v X‖ ^ 2 ∂configLaw g j) := by
  let ν := (configLaw g j).withDensity (fun X => ENNReal.ofReal (pairCount g I X))
  have hν : ν ≤ ENNReal.ofReal ((I.card : ℝ) ^ 2) • configLaw g j := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun X =>
      ENNReal.ofReal_le_ofReal (pairCount_le_card_sq g I X))
  let R : Scalar g j →L[ℝ] Lp ℂ 2 ν :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hν
  have hR (v : Scalar g j) : ‖R v‖ ^ 2 =
      ∫ X, pairCount g I X * ‖v X‖ ^ 2 ∂configLaw g j := by
    rw [norm_sq_eq_integral]
    have hae : R v =ᵐ[ν] v :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hν v
    calc
      _ = ∫ X, ‖v X‖ ^ 2 ∂ν := integral_congr_ae (hae.mono fun _ h => by rw [h])
      _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul
          (measurable_pairCount g I).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (pairCount_nonneg g I _), smul_eq_mul]
  exact (R.continuous.norm.pow 2).congr fun v => hR v

theorem continuous_vectorExpect_pairCount (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) :
    Continuous (fun u : Jet g j => vectorExpect u (pairCount g I)) :=
  (continuous_pairCount_integral g I).comp continuous_fst

theorem continuous_selectedKinetic (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) : Continuous (selectedKinetic (g := g) I) := by
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro c hc
  exact ((continuous_apply (i, c)).comp continuous_snd).norm.pow 2

theorem cellEnergy_of_smooth {g : Geometry} {r : ℝ} {j : ℕ}
    (I : Finset (Fin j))
    (h : ∀ u ∈ smoothCore g r j univ false,
      cubeConstant * r * vectorExpect u (pairCount g I) ≤ selectedKinetic I u)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ false) :
    Integrable (fun X => pairCount g I X * ‖u.1 X‖ ^ 2) (configLaw g j) ∧
      cubeConstant * r * vectorExpect u (pairCount g I) ≤ selectedKinetic I u := by
  refine ⟨integrable_pairCount g I u, ?_⟩
  have hc : IsClosed {v : Jet g j |
      cubeConstant * r * vectorExpect v (pairCount g I) ≤ selectedKinetic I v} :=
    isClosed_le (continuous_const.mul (continuous_vectorExpect_pairCount g I))
      (continuous_selectedKinetic g I)
  exact hc.closure_subset_iff.mpr h hu

end SFLean.Full.W.THW045
