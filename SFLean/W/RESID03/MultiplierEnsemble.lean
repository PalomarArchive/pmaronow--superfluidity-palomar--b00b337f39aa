module

public import SFLean.W.ACAL40.Domain
public import SFLean.W.AFD26.CovarianceDomain
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID03

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def multiplierEnsemble {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (ρ : State g j) {Z : ℝ} (_hZ : 0 < Z)
    (k : ℕ) : Jet g j :=
  (Real.sqrt (ρ.weight k / Z) : ℂ) • THW076.expOnJet hG (ρ.vector k)

theorem multiplierEnsemble_scalar_norm_sq {g : Geometry} {j : ℕ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) (ρ : State g j)
    (hw : ∀ k, 0 ≤ ρ.weight k) {Z : ℝ} (hZ : 0 < Z) (k : ℕ) :
    ‖(multiplierEnsemble hG ρ hZ k).1‖ ^ 2 =
      (ρ.weight k / Z) * ‖THW076.expOnScalar hG (ρ.vector k).1‖ ^ 2 := by
  simp only [multiplierEnsemble, Prod.smul_fst, THW076.expOnJet_fst,
    norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (hw k) hZ.le)]

theorem multiplierEnsemble_kinetic {g : Geometry} {j : ℕ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) (ρ : State g j)
    (hw : ∀ k, 0 ≤ ρ.weight k) {Z : ℝ} (hZ : 0 < Z) (k : ℕ) :
    kinetic (multiplierEnsemble hG ρ hZ k) =
      (ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))) / Z := by
  rw [multiplierEnsemble, THX006.kinetic_smul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hw k) hZ.le)]
  ring

theorem multiplierEnsemble_mem_formDomain {g : Geometry} {j : ℕ} {r : ℝ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) {ρ : State g j}
    (hρ : stateValid r univ ρ) {Z : ℝ} (hZ : 0 < Z) (k : ℕ) :
    multiplierEnsemble hG ρ hZ k ∈ formDomain g r j univ true := by
  by_cases hk : 0 < ρ.weight k
  · exact (THW019.formSubmodule g r j univ true).smul_mem _
      (ACAL40.expOnJet_mem_formDomain hG (hρ.2.2.1 k hk).1)
  · have hz : ρ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hρ.1 k)
    simp only [multiplierEnsemble, hz, zero_div, Real.sqrt_zero,
      Complex.ofReal_zero, zero_smul]
    exact (THW019.formSubmodule g r j univ true).zero_mem

theorem multiplierEnsemble_memLp {g : Geometry} {j : ℕ} {r : ℝ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) {ρ : State g j}
    (hρ : stateValid r univ ρ)
    (hk : Summable (fun k => ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))))
    {Z : ℝ} (hZ : 0 < Z) : MemLp (multiplierEnsemble hG ρ hZ) 2 Measure.count := by
  apply THX006.jet_memLp StronglyMeasurable.of_discrete.aestronglyMeasurable
  · apply integrable_count_iff.mpr
    simp only [multiplierEnsemble_scalar_norm_sq hG ρ hρ.1 hZ,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (hρ.1 _) hZ.le) (sq_nonneg _))]
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (div_nonneg (hρ.1 k) hZ.le) (sq_nonneg _))
      (f := fun k => (ρ.weight k / Z) * ‖THW076.expOnScalar hG‖ ^ 2)
    · intro k
      by_cases hpos : 0 < ρ.weight k
      · apply mul_le_mul_of_nonneg_left _ (div_nonneg (hρ.1 k) hZ.le)
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [(hρ.2.2.1 k hpos).2, mul_one] using
          (THW076.expOnScalar hG).le_opNorm (ρ.vector k).1
      · have hz : ρ.weight k = 0 := le_antisymm (le_of_not_gt hpos) (hρ.1 k)
        simp only [hz, zero_div, zero_mul, le_refl]
    · exact (hρ.2.1.summable.div_const Z).mul_right _
  · apply integrable_count_iff.mpr
    simpa only [multiplierEnsemble_kinetic hG ρ hρ.1 hZ,
      Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (hρ.1 _) (kinetic_nonneg _)) hZ.le)] using hk.div_const Z

theorem multiplierEnsemble_integral_kinetic {g : Geometry} {j : ℕ} {r : ℝ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) {ρ : State g j}
    (hρ : stateValid r univ ρ)
    (hk : Summable (fun k => ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))))
    {Z : ℝ} (hZ : 0 < Z) :
    (∫ k : ℕ, kinetic (multiplierEnsemble hG ρ hZ k) ∂Measure.count) =
      (∑' k, ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))) / Z := by
  have hi : Integrable (fun k => kinetic (multiplierEnsemble hG ρ hZ k))
      Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [multiplierEnsemble_kinetic hG ρ hρ.1 hZ,
      Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (hρ.1 _) (kinetic_nonneg _)) hZ.le)] using hk.div_const Z
  rw [integral_countable hi]
  simp only [count_real_singleton, one_smul,
    multiplierEnsemble_kinetic hG ρ hρ.1 hZ, tsum_div_const]

theorem multiplierEnsemble_pair {g : Geometry} {j : ℕ} {r : ℝ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) {ρ : State g j}
    (hρ : stateValid r univ ρ)
    (hk : Summable (fun k => ρ.weight k * kinetic (THW076.expOnJet hG (ρ.vector k))))
    {Z : ℝ} (hZ : 0 < Z) (u w : Scalar g j) :
    (∫ k : ℕ, inner ℂ u (multiplierEnsemble hG ρ hZ k).1 *
      inner ℂ (multiplierEnsemble hG ρ hZ k).1 w ∂Measure.count) =
      statePair ρ (THW076.expOnScalar hG u) (THW076.expOnScalar hG w) / (Z : ℂ) := by
  have hv := (multiplierEnsemble_memLp hG hρ hk hZ).fst
  have hi : Integrable (fun k => inner ℂ u (multiplierEnsemble hG ρ hZ k).1 *
      inner ℂ (multiplierEnsemble hG ρ hZ k).1 w) Measure.count :=
    memLp_one_iff_integrable.mp ((hv.const_inner u).mul (hv.inner_const w))
  rw [integral_countable hi]
  simp only [count_real_singleton, one_smul, statePair, ← tsum_div_const]
  apply tsum_congr
  intro k
  simp only [multiplierEnsemble, Prod.smul_fst, THW076.expOnJet_fst,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  rw [THW076.expOnScalar_inner_right,
    ← THW076.expOnScalar_inner_right hG (ρ.vector k).1 w]
  have hs : (Real.sqrt (ρ.weight k / Z) : ℂ) ^ 2 = (ρ.weight k / Z : ℝ) := by
    exact_mod_cast Real.sq_sqrt (div_nonneg (hρ.1 k) hZ.le)
  rw [Complex.ofReal_div] at hs
  calc
    _ = (Real.sqrt (ρ.weight k / Z) : ℂ) ^ 2 *
        (inner ℂ (THW076.expOnScalar hG u) (ρ.vector k).1 *
          inner ℂ (ρ.vector k).1 (THW076.expOnScalar hG w)) := by ring
    _ = _ := by rw [hs]; ring

end SFLean.Full.W.RESID03
