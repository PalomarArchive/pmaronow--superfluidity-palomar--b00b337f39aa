module

public import SFLean.Full.Contrib.ACAL44.Residuals
public import SFLean.W.ACAL37.Ensemble
public import SFLean.W.ACAL37.Companion
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID05

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def rootTerm {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ)
    (Z : Config j) : Jet g j :=
  ((Real.sqrt (σ.weight k) : ℂ) * star ((σ.vector k).1 Z)) • σ.vector k

def rootColumn {g : Geometry} {j : ℕ} (σ : State g j) (Z : Config j) : Jet g j :=
  ∑' k, rootTerm σ k Z

theorem rootTerm_memLp {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ) :
    MemLp (rootTerm σ k) 2 (configLaw g j) :=
  (ContinuousLinearMap.toSpanSingleton ℂ (σ.vector k)).comp_memLp'
    (((Lp.memLp (σ.vector k).1).star).const_mul (Real.sqrt (σ.weight k) : ℂ))

def rootTermLp {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ) :
    Lp (Jet g j) 2 (configLaw g j) :=
  (rootTerm_memLp σ k).toLp (rootTerm σ k)

theorem rootTerm_norm {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ)
    (Z : Config j) :
    ‖rootTerm σ k Z‖ = Real.sqrt (σ.weight k) * ‖σ.vector k‖ * ‖(σ.vector k).1 Z‖ := by
  simp only [rootTerm, norm_smul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

theorem rootTermLp_norm_le {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ) (k : ℕ) :
    ‖rootTermLp σ k‖ ≤ Real.sqrt (σ.weight k) * ‖σ.vector k‖ := by
  by_cases hk : 0 < σ.weight k
  · have hh : ‖rootTermLp σ k‖ ≤
        (Real.sqrt (σ.weight k) * ‖σ.vector k‖) * ‖(σ.vector k).1‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(rootTerm_memLp σ k).coeFn_toLp] with Z hZ
      change rootTermLp σ k Z = _ at hZ
      change ‖rootTermLp σ k Z‖ ≤ _
      rw [hZ, rootTerm_norm]
    simpa only [(hσ.2.2.1 k hk).2, mul_one] using hh
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    have he : rootTermLp σ k = 0 := by
      apply Lp.ext
      filter_upwards [(rootTerm_memLp σ k).coeFn_toLp,
        Lp.coeFn_zero (Jet g j) 2 (configLaw g j)] with Z hZ h0
      change rootTermLp σ k Z = _ at hZ
      rw [hZ, h0]
      simp only [rootTerm, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_smul]
      rfl
    simp only [he, norm_zero, hz, Real.sqrt_zero, zero_mul, le_refl]

theorem rootTermLp_summable_norm {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ)
    (hs : Summable (fun k => Real.sqrt (σ.weight k) * ‖σ.vector k‖)) :
    Summable (fun k => ‖rootTermLp σ k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (rootTermLp_norm_le hσ) hs

theorem rootColumn_memLp {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ)
    (hs : Summable (fun k => Real.sqrt (σ.weight k) * ‖σ.vector k‖)) :
    MemLp (rootColumn σ) 2 (configLaw g j) := by
  have hfin : (∑' k, ‖rootTermLp σ k‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (rootTermLp_summable_norm hσ hs)
  apply (Lp.memLp (∑' k, rootTermLp σ k)).ae_eq
  filter_upwards [Lp.coeFn_tsum hfin,
    ae_all_iff.mpr (fun k => (rootTerm_memLp σ k).coeFn_toLp)] with Z hZ hterms
  exact hZ.trans (tsum_congr hterms)

theorem rootTerm_ae_summable_norm {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ)
    (hs : Summable (fun k => Real.sqrt (σ.weight k) * ‖σ.vector k‖)) :
    ∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖rootTerm σ k Z‖) := by
  apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfin : (∑' k, ‖rootTermLp σ k‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (rootTermLp_summable_norm hσ hs)
  simpa only [rootTermLp, Lp.enorm_toLp] using hfin

theorem rootTerm_mem_formDomain {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ) (k : ℕ) (Z : Config j) :
    rootTerm σ k Z ∈ formDomain g r j univ true := by
  have hh := (SFLean.Full.W.THW019.formSubmodule g r j univ true).smul_mem
    (star ((σ.vector k).1 Z)) (ACAL37.weightedJet_mem_formDomain hσ k)
  change _ ∈ formDomain g r j univ true at hh
  simpa only [rootTerm, ACAL37.weightedJet, smul_smul, mul_comm] using hh

theorem rootColumn_ae_mem_formDomain {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ)
    (hs : Summable (fun k => Real.sqrt (σ.weight k) * ‖σ.vector k‖)) :
    ∀ᵐ Z ∂configLaw g j, rootColumn σ Z ∈ formDomain g r j univ true := by
  filter_upwards [rootTerm_ae_summable_norm hσ hs] with Z hZ
  apply (formDomain_closed g r j univ true).mem_of_tendsto
    hZ.of_norm.hasSum
  exact Eventually.of_forall (fun s => (SFLean.Full.W.THW019.formSubmodule g r j univ true).sum_mem
    (fun k _ => rootTerm_mem_formDomain hσ k Z))

theorem rootColumn_scalar {g : Geometry} {j : ℕ} {σ : State g j} {Z : Config j}
    (hs : Summable (fun k => ‖rootTerm σ k Z‖)) :
    (rootColumn σ Z).1 = ∑' k,
      ((Real.sqrt (σ.weight k) : ℂ) * star ((σ.vector k).1 Z)) • (σ.vector k).1 := by
  exact (hs.of_norm.hasSum.mapL
    (ContinuousLinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j))).tsum_eq.symm

theorem rootColumn_scalar_ae {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ)
    (hs : Summable (fun k => Real.sqrt (σ.weight k) * ‖σ.vector k‖)) :
    ∀ᵐ Z ∂configLaw g j,
      (rootColumn σ Z).1 =ᵐ[configLaw g j] fun X => halfKernel σ X Z := by
  filter_upwards [rootTerm_ae_summable_norm hσ hs] with Z hZ
  let f : ℕ → Scalar g j := fun k =>
    ((Real.sqrt (σ.weight k) : ℂ) * star ((σ.vector k).1 Z)) • (σ.vector k).1
  have hf : Summable (fun k => ‖f k‖) := by
    apply hZ.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    exact norm_fst_le (rootTerm σ k Z)
  have hfin : (∑' k, ‖f k‖ₑ) ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hf
  rw [rootColumn_scalar hZ]
  filter_upwards [Lp.coeFn_tsum hfin,
    ae_all_iff.mpr (fun k => Lp.coeFn_smul
      ((Real.sqrt (σ.weight k) : ℂ) * star ((σ.vector k).1 Z)) (σ.vector k).1)]
    with X hX hterms
  change (∑' k, f k) X = _ at hX ⊢
  rw [hX]
  apply tsum_congr
  intro k
  rw [show f k X = _ from hterms k]
  change _ * _ = _ * _ * _
  ring

end SFLean.Full.W.RESID05
