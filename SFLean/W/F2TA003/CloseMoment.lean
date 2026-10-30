module

public import SFLean.Full.Fix2.THM1.Close
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.F2TA003

theorem bounded_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : Ω → ℝ) (hQ : Measurable Q)
    (hbound : ∃ M : ℝ, ∀ x, |Q x| ≤ M) (t : ℝ) :
    Integrable (fun x => Real.exp (t * Q x)) μ := by
  obtain ⟨M, hM⟩ := hbound
  exact ProbabilityTheory.integrable_exp_mul_of_mem_Icc hQ.aemeasurable
    (ae_of_all μ (fun x => abs_le.mp (hM x)))

theorem moment_le_exp_of_tilted_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → ℝ) (hQ : Measurable Q)
    (hbound : ∃ M : ℝ, ∀ x, |Q x| ≤ M) (T C : ℝ) (hT : 0 ≤ T)
    (hmean : ∀ t ∈ Icc 0 T,
      (∫ x, Q x * Real.exp (t * Q x) ∂μ) /
        (∫ x, Real.exp (t * Q x) ∂μ) ≤ C) :
    (∫ x, Real.exp (T * Q x) ∂μ) ≤ Real.exp (C * T) := by
  have hint (t : ℝ) := bounded_exp_integrable μ Q hQ hbound t
  have hset : ProbabilityTheory.integrableExpSet Q μ = univ :=
    Set.eq_univ_of_forall hint
  have hmem (t : ℝ) : t ∈ interior (ProbabilityTheory.integrableExpSet Q μ) := by
    rw [hset, interior_univ]
    trivial
  have hdiff : Differentiable ℝ (ProbabilityTheory.cgf Q μ) :=
    fun t => (ProbabilityTheory.analyticAt_cgf (hmem t)).differentiableAt
  have hderiv : ∀ t ∈ interior (Icc 0 T),
      deriv (ProbabilityTheory.cgf Q μ) t ≤ C := by
    intro t ht
    rw [ProbabilityTheory.deriv_cgf (hmem t)]
    exact hmean t (interior_subset ht)
  have hlog := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
    hdiff.continuous.continuousOn hdiff.differentiableOn hderiv
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  have hlog' : ProbabilityTheory.cgf Q μ T ≤ C * T := by
    simpa using hlog
  calc
    (∫ x, Real.exp (T * Q x) ∂μ) =
        Real.exp (ProbabilityTheory.cgf Q μ T) :=
      (ProbabilityTheory.exp_cgf (hint T)).symm
    _ ≤ Real.exp (C * T) := Real.exp_le_exp.mpr hlog'

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem CloseMomentStatementV2_holds (p : Parameters) (d : ThermalData p.geometry)
    (b B : ℝ) (A : Finset Site) :
    SFLean.Full.Fix2.THM1.CloseMomentStatementV2 p d b B A := by
  intro _hp hprob hA hs hQ hmean
  let : IsProbabilityMeasure (equilibriumLaw p d) := hprob
  by_cases hempty : A = ∅
  · subst A
    exact SFLean.Full.Fix2.THM1.closeMoment_empty_v2 p d b B hprob
  have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨L, hL⟩ := hQ.2.2.1
  have hmeas : Measurable (closeEnlargement (j := p.N) p.geometry A (scale p b)) :=
    hL.continuous.measurable
  have hend := hmean A hne hA (scale p b) ⟨hs.le, le_rfl⟩
  refine ⟨hend.1, hend.2.1, ?_⟩
  have hmoment := moment_le_exp_of_tilted_mean (equilibriumLaw p d)
    (closeEnlargement p.geometry A (scale p b)) hmeas hQ.2.2.2
    (2 * scale p b) (B * b^3 * density p * (A.card : ℝ)) (by positivity) ?_
  · unfold CloseMomentStatement exponentialMoment
    rw [← ofReal_integral_eq_lintegral_ofReal hend.1
      (ae_of_all _ (fun X => (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp ((B * b^3 * density p * (A.card : ℝ)) * (2 * scale p b)) := hmoment
      _ = _ := by congr 1; ring
  · intro t ht
    have hhalf : t / 2 ∈ Icc 0 (scale p b) := by
      constructor <;> linarith [ht.1, ht.2]
    have heq : 2 * (t / 2) = t := by ring
    simpa only [tiltedMean, heq] using (hmean A hne hA (t / 2) hhalf).2.2.2

end SFLean.Full.W.F2TA003
