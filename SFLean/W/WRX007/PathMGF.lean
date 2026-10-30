module

public import SFLean.Full.Response.DerivativeNodes
public import SFLean.Full.Winding.MomentNodes
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.WRX007

/-- Exponential integrability on the real line gives the first two MGF derivatives. -/
theorem mgf_jets_of_exponential_integrability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ)
    (h : ∀ s : ℝ, Integrable (fun x => Real.exp (s * X x)) μ) :
    ContDiff ℝ 2 (ProbabilityTheory.mgf X μ) ∧
    HasDerivAt (ProbabilityTheory.mgf X μ) (∫ x, X x ∂μ) 0 ∧
    HasDerivAt (deriv (ProbabilityTheory.mgf X μ)) (∫ x, X x ^ 2 ∂μ) 0 := by
  have hset : ProbabilityTheory.integrableExpSet X μ = univ := Set.eq_univ_of_forall h
  have ht (s : ℝ) : s ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
    simp only [hset, interior_univ, mem_univ]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun s =>
    (ProbabilityTheory.analyticAt_mgf (ht s)).contDiffAt), ?_, ?_⟩
  · simpa only [zero_mul, Real.exp_zero, mul_one] using
      ProbabilityTheory.hasDerivAt_mgf (ht 0)
  · simpa only [iteratedDeriv_one, zero_mul, Real.exp_zero, mul_one] using
      ProbabilityTheory.hasDerivAt_iteratedDeriv_mgf (ht 0) 1

open SFLean.Full SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Response

theorem PathMGFDifferentiationStatement_holds :
    SFLean.Full.Response.PathMGFDifferentiationStatement := by
  intro hwind N hN L a T ha hne
  have hstd : Winding.Std N L a := ⟨hN, ha, hne⟩
  obtain ⟨hreg, _, hlap, _, _⟩ := hwind N L a (inverseTemperature T) hstd
  have hsub := Winding.directional_subgaussian N L a (inverseTemperature T)
    hreg.2.2.1 hreg.2.2.2.1 (fun t => (hlap t).2.2.1)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hcoord : Winding.directional N L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      firstWinding N L := by
    funext x
    simp only [Winding.directional, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul, firstWinding]
  rw [hcoord] at hsub
  have hLp : MemLp (firstWinding N L) 2 (Paths.bose N L a (inverseTemperature T)) :=
    hsub.memLp 2
  have hjets := mgf_jets_of_exponential_integrability
    (Paths.bose N L a (inverseTemperature T)) (firstWinding N L) hsub.integrable_exp_mul
  exact ⟨hreg.2.2.1, hLp, hLp.integrable_sq, hsub.integrable_exp_mul, hjets⟩

end SFLean.Full.W.WRX007
