module

public import SFLean.Full.Surgery.KernelNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW024

lemma family_apply (S : SFLean.SkeletonB.SurgeryModel) (a : ℕ) (Γ : S.Skel) (x : S.X) :
    S.QFamily a (Γ, x) = S.accepted a (Γ, x) +
      (1 - S.accepted a (Γ, x) Set.univ) • Measure.dirac x := by
  have hd : Measurable (Function.uncurry
      (fun z : S.Skel × S.X => fun _ : S.X => 1 - S.accepted a z Set.univ)) :=
    measurable_const.sub (((S.accepted a).measurable_coe MeasurableSet.univ).comp measurable_fst)
  simp only [SFLean.SkeletonB.SurgeryModel.QFamily, _root_.add_apply,
    Kernel.withDensity_apply _ hd, Kernel.deterministic_apply, withDensity_const]

lemma family_lintegral (S : SFLean.SkeletonB.SurgeryModel) (a : ℕ) (Γ : S.Skel)
    (x : S.X) (f : S.X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂S.QFamily a (Γ, x)) =
      (∫⁻ z, f z ∂S.accepted a (Γ, x)) +
        (1 - S.accepted a (Γ, x) Set.univ) * f x := by
  rw [family_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hf]
  rfl

lemma family_markov (S : SFLean.SkeletonB.SurgeryModel) (a : ℕ)
    (hq : ∀ z, S.accepted a z Set.univ ≤ 1) : IsMarkovKernel (S.QFamily a) := by
  constructor
  rintro ⟨Γ, x⟩
  constructor
  rw [family_apply, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ x), smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le (hq (Γ, x))

lemma group_completion (S : SFLean.SkeletonB.SurgeryModel) (a : ℕ)
    [IsProbabilityMeasure S.skelLaw] (hq : ∀ z, S.accepted a z Set.univ ≤ 1) :
    SFLean.Variance.IsSubProbKernel (S.qGroup a) ∧
      SFLean.Variance.mixture S.skelLaw (S.QFamily a) = S.QGroup a := by
  have : IsFiniteKernel (S.accepted a) := ⟨⟨1, ENNReal.one_lt_top, hq⟩⟩
  exact SFLean.Variance.completion_mixture_final S.skelLaw (S.accepted a) hq

lemma average_subprob (S : SFLean.SkeletonB.SurgeryModel) (hm : 1 ≤ S.m)
    (hc : S.ConstructionLaws)
    (hq : ∀ a ∈ Finset.Icc 1 S.m, SFLean.Variance.IsSubProbKernel (S.qGroup a)) :
    SFLean.Variance.IsSubProbKernel S.averageAccepted := by
  intro x
  rw [hc.2.1]
  calc
    _ ≤ (S.m : ℝ≥0∞)⁻¹ * ∑ _a ∈ Finset.Icc 1 S.m, (1 : ℝ≥0∞) :=
      _root_.mul_le_mul_right (Finset.sum_le_sum fun a ha => hq a ha x) _
    _ = 1 := by
      have hm0 : (S.m : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm))
      simp [Nat.card_Icc, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _)]

end SFLean.Full.W.SGW024
