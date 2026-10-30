module

public import SFLean.W.OPW010.Physical
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.OPW010
open SFLean.Full.Operators

def symmetrize {N : ℕ} (g : Ambient N → ℝ) (X : Ambient N) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), g (ambientPermute σ X)

theorem permute_comp {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (X : Ambient N) :
    ambientPermute σ (ambientPermute τ X) = ambientPermute (τ * σ) X := by
  rfl

theorem symmetrize_invariant {N : ℕ} (g : Ambient N → ℝ)
    (τ : Equiv.Perm (Fin N)) (X : Ambient N) :
    symmetrize g (ambientPermute τ X) = symmetrize g X := by
  simp only [symmetrize, permute_comp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => g (ambientPermute σ X))

theorem symmetrize_smooth {N : ℕ} {g : Ambient N → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (symmetrize g) := by
  apply ContDiff.sum
  intro σ _
  exact hg.comp (permutation σ).toContinuousLinearEquiv.contDiff

theorem symmetrize_compact {N : ℕ} {g : Ambient N → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (symmetrize g) := by
  have h : HasCompactSupport (∑ σ : Equiv.Perm (Fin N), g ∘ ambientPermute σ) :=
    HasCompactSupport.finset_sum fun σ _ => hg.comp_homeomorph (permutation σ).toHomeomorph
  have he : symmetrize g = ∑ σ : Equiv.Perm (Fin N), g ∘ ambientPermute σ := by
    funext X
    simp only [symmetrize, Finset.sum_apply, Function.comp_apply]
  rw [he]
  exact h

theorem symmetrize_support {N : ℕ} {U : Set R3} {a : ℝ} {g : Ambient N → ℝ}
    (hs : tsupport g ⊆ containerAllowed N U a) (hU : IsOpen U) :
    tsupport (symmetrize g) ⊆ containerAllowed N U a := by
  let C := ⋃ σ : Equiv.Perm (Fin N), (ambientPermute σ) ⁻¹' tsupport g
  have hC : IsClosed C := isClosed_iUnion_of_finite fun σ =>
    (isClosed_tsupport g).preimage (permutation σ).continuous
  have hsupport : Function.support (symmetrize g) ⊆ C := by
    intro X hX
    by_contra hnot
    apply hX
    apply Finset.sum_eq_zero
    intro σ _
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hnot (mem_iUnion.mpr ⟨σ, h⟩)
  apply (closure_minimal hsupport hC).trans
  intro X hX
  rcases mem_iUnion.mp hX with ⟨σ, hσ⟩
  exact ((containerGeometry N U a hU).2 σ X).mpr (hs hσ)

theorem compact_smooth_gradient_memLp {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : Direction N) :
    MemLp (ambientDerivative N f p) 2 (ambientLaw N) := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (EuclideanSpace.basisFun (Direction N) ℝ p))

theorem real_test_scalar_mem_carrier {N : ℕ} {U : Set R3} {a : ℝ}
    {g : Ambient N → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ containerAllowed N U a)
    (hi : ∀ (σ : Equiv.Perm (Fin N)) X, g (ambientPermute σ X) = g X) :
    ∃ hgLp : MemLp (fun X => (g X : ℂ)) 2 (ambientLaw N),
      hgLp.toLp (fun X => (g X : ℂ)) ∈ containerSpace N U a := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  let f : Ambient N → ℂ := fun X => (g X : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
  have hfc : HasCompactSupport f := hc.comp_left (g := Complex.ofReal) (by simp)
  have hLp : MemLp f 2 (ambientLaw N) := hf.continuous.memLp_of_hasCompactSupport hfc
  have hgrad := compact_smooth_gradient_memLp hf hfc
  let u : ContainerJet N :=
    makeJet (hLp.toLp f) (fun p => (hgrad p).toLp (ambientDerivative N f p))
  have hu : u ∈ containerSmoothJets N U a := by
    refine ⟨f, hf, hfc, ?_, ?_, hLp, hgrad, rfl⟩
    · exact (tsupport_comp_subset (g := Complex.ofReal) (by simp) g).trans hs
    · intro σ X
      exact congrArg Complex.ofReal (hi σ X)
  have hmem : hLp.toLp f ∈ Submodule.span ℂ (scalar '' containerFormDomain N U a) :=
    Submodule.subset_span ⟨u, subset_closure hu, rfl⟩
  exact ⟨hLp, (Submodule.le_topologicalClosure _) hmem⟩

theorem integral_permuted_test {N : ℕ} {f : ContainerL2 N}
    (hi : ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (ambientPermute σ X)) =ᵐ[ambientLaw N] f)
    (g : Ambient N → ℝ) (_hint : Integrable (fun X => g X • f X) (ambientLaw N))
    (σ : Equiv.Perm (Fin N)) :
    (∫ X, g (ambientPermute σ X) • f X ∂ambientLaw N) =
      ∫ X, g X • f X ∂ambientLaw N := by
  calc
    _ = ∫ X, g (ambientPermute σ X) • f (ambientPermute σ X) ∂ambientLaw N := by
      apply integral_congr_ae
      filter_upwards [hi σ] with X hX using congrArg (fun z => g (ambientPermute σ X) • z) hX.symm
    _ = _ := by
      have hme : MeasurableEmbedding (ambientPermute σ) := by
        convert (permutation σ).toHomeomorph.measurableEmbedding using 1
        exact funext fun X => (permutation_apply σ X).symm
      exact (permutation_preserves σ).integral_comp hme (fun X => g X • f X)

theorem integral_symmetrize {N : ℕ} {f : ContainerL2 N}
    (hi : ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (ambientPermute σ X)) =ᵐ[ambientLaw N] f)
    {g : Ambient N → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    (∫ X, symmetrize g X • f X ∂ambientLaw N) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) • (∫ X, g X • f X ∂ambientLaw N) := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hint0 : Integrable (fun X => g X • f X) (ambientLaw N) :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg hc
  have hint (σ : Equiv.Perm (Fin N)) :
      Integrable (fun X => g (ambientPermute σ X) • f X) (ambientLaw N) :=
    (Lp.memLp f).locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
      (hg.comp (permutation σ).continuous) (hc.comp_homeomorph (permutation σ).toHomeomorph)
  simp only [symmetrize, Finset.sum_smul]
  rw [integral_finsetSum _ (fun σ _ => hint σ)]
  simp only [integral_permuted_test hi g hint0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_smul_eq_nsmul]

end SFLean.Full.W.OPW010
