module

public import SFLean.Full.Torus.LimitAssembly
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.LTX039

open SFLean.Full.Defs.Paths

/-- An isotropic coordinate covariance determines every directional variance. -/
theorem variance_inner_of_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → R3} {v : ℝ}
    (hX : MemLp X 2 μ)
    (hcov : ∀ i j : Fin 3, ProbabilityTheory.covariance
      (fun ω => X ω i) (fun ω => X ω j) μ = if i = j then v else 0)
    (u : R3) : ProbabilityTheory.variance (fun ω => inner ℝ u (X ω)) μ = v * ‖u‖ ^ 2 := by
  have heq : (fun ω => inner ℝ u (X ω)) = (fun ω => ∑ i, u i * X ω i) := by
    funext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq, ProbabilityTheory.variance_fun_sum (fun i => (hX.eval_piLp i).const_mul (u i))]
  simp_rw [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right, hcov]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [mul_ite, Finset.mul_sum, pow_two, mul_comm, mul_left_comm]

/-- The physical PC identity gives the exact normalized directional variance. -/
theorem NormalizedVarianceBridgeStatement_holds :
    SFLean.Full.Torus.NormalizedVarianceBridgeStatement := by
  intro hpc hsub N L a T ρ hN hL ha hT hρ hcfg u
  let ℓ : Length := ⟨L, hL⟩
  let β : Duration := ⟨T⁻¹, inv_pos.mpr hT⟩
  have hstd : SFLean.Full.Winding.Std N ℓ a := by
    refine ⟨hN, ha, ?_⟩
    obtain ⟨_, hnonempty⟩ := hcfg
    exact hnonempty
  obtain ⟨hreg, _, _, hsym, _⟩ := hsub N ℓ a β hstd
  let : IsProbabilityMeasure (bose N ℓ a β) := hreg.2.2.1
  have hW : Measurable (winding N ℓ) := hreg.2.2.2.1
  have hdir := variance_inner_of_isotropic hreg.2.2.2.2 hsym.2.2 u
  have hpc' := (hpc N L a T hN hL ha hT hcfg hL hT).2.2.1
  have htransport :
      ProbabilityTheory.variance (fun x : R3 => inner ℝ u x)
        (SFLean.Full.Torus.normalizedLaw N L a T ρ) =
      (((1/T)*ρ*L)^(-(1/2 : ℝ)))^2 *
        ProbabilityTheory.variance (fun s => inner ℝ u (winding N ℓ s))
          (bose N ℓ a β) := by
    unfold SFLean.Full.Torus.normalizedLaw SFLean.Full.Torus.physicalLaw
    rw [dite_eq_left ⟨hL, hT⟩,
      ProbabilityTheory.variance_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, inner_smul_right]
    rw [ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_map (by fun_prop) hW.aemeasurable]
    rfl
  have hbase : 0 < (1/T)*ρ*L := mul_pos (mul_pos (one_div_pos.mpr hT) hρ) hL
  have hscale : (((1/T)*ρ*L)^(-(1/2 : ℝ)))^2 = T/(ρ*L) := by
    rw [← Real.rpow_mul_natCast hbase.le]
    norm_num only [show (-(1/2 : ℝ)) * 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  rw [htransport, hdir, hscale, hpc']
  dsimp only [SFLean.Full.Torus.density, ℓ, β]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

end SFLean.Full.W.LTX039
