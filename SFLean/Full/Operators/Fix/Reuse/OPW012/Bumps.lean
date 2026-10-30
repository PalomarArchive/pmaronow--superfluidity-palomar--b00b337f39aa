module

public import SFLean.Full.Operators.Fix.Reuse.OPW012.Tests
public import SFLean.Full.Operators.Easy
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.Operators.Fix.Reuse.OPW012
open SFLean.Full.Operators

def permutationEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) : Ambient N ≃L[ℝ] Ambient N where
  toFun := ambientPermute σ
  invFun := ambientPermute σ.symm
  left_inv X := by
    apply PiLp.ext
    intro p
    simp [ambientPermute]
  right_inv X := by
    apply PiLp.ext
    intro p
    simp [ambientPermute]
  map_add' X Y := rfl
  map_smul' c X := rfl
  continuous_toFun := by unfold ambientPermute; fun_prop
  continuous_invFun := by unfold ambientPermute; fun_prop

theorem permutationEquiv_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Ambient N) :
    permutationEquiv σ X = ambientPermute σ X := rfl

theorem ambientPermute_one {N : ℕ} (X : Ambient N) : ambientPermute 1 X = X := rfl

theorem ambientPermute_comp {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (X : Ambient N) :
    ambientPermute σ (ambientPermute τ X) = ambientPermute (τ * σ) X := rfl

theorem exists_test_nonzero {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    {X : Ambient N} (hX : X ∈ containerAllowed N U a) :
    ∃ f : testFunctions N U a, f.val X ≠ 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (containerGeometry N U a hU).1 X hX
  let b : ContDiffBump X := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbS : tsupport b ⊆ containerAllowed N U a := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hball
  let g : Equiv.Perm (Fin N) → Ambient N → ℝ := fun σ => b ∘ permutationEquiv σ
  have hgD (σ) : ContDiff ℝ ∞ (g σ) := b.contDiff.comp (permutationEquiv σ).contDiff
  have hgC (σ) : HasCompactSupport (g σ) :=
    b.hasCompactSupport.comp_homeomorph (permutationEquiv σ).toHomeomorph
  have hgS (σ) : tsupport (g σ) ⊆ containerAllowed N U a := by
    intro Y hY
    have hp := tsupport_comp_subset_preimage b (permutationEquiv σ).continuous hY
    exact ((containerGeometry N U a hU).2 σ Y).mpr (hbS hp)
  let f : Ambient N → ℝ := fun Y => ∑ σ : Equiv.Perm (Fin N), g σ Y
  have hfD : ContDiff ℝ ∞ f := by
    apply ContDiff.sum
    intro σ _
    exact hgD σ
  have hfC : HasCompactSupport f := by
    have heq : f = ∑ σ : Equiv.Perm (Fin N), g σ := by
      funext Y
      exact (Finset.sum_apply Y Finset.univ g).symm
    rw [heq]
    exact HasCompactSupport.finset_sum (fun σ _ => hgC σ)
  have hfS : tsupport f ⊆ containerAllowed N U a := by
    have hs (s : Finset (Equiv.Perm (Fin N))) :
        tsupport (fun Y => ∑ σ ∈ s, g σ Y) ⊆ containerAllowed N U a := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert σ s hσ ih =>
        simpa only [Finset.sum_insert hσ] using
          (tsupport_add (g σ) (fun Y => ∑ τ ∈ s, g τ Y)).trans
            (union_subset (hgS σ) ih)
    exact hs Finset.univ
  have hfI (τ : Equiv.Perm (Fin N)) (Y : Ambient N) :
      f (ambientPermute τ Y) = f Y := by
    change (∑ σ : Equiv.Perm (Fin N), b (ambientPermute σ (ambientPermute τ Y))) =
      ∑ σ : Equiv.Perm (Fin N), b (ambientPermute σ Y)
    simp_rw [ambientPermute_comp]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
  have hfpos : 0 < f X := by
    have hbX : b X = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hle : b X ≤ f X := by
      change b X ≤ ∑ σ : Equiv.Perm (Fin N), g σ X
      simpa only [g, Function.comp_apply, permutationEquiv_apply, ambientPermute_one] using
        (Finset.single_le_sum (fun σ _ => b.nonneg' (ambientPermute σ X))
          (Finset.mem_univ (1 : Equiv.Perm (Fin N))))
    linarith
  refine ⟨⟨fun Y => (f Y : ℂ), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp hfD
  · exact hfC.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  · exact (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) (by simp) f).trans hfS
  · intro τ Y
    exact congrArg Complex.ofReal (hfI τ Y)
  · change (f X : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr hfpos.ne'

theorem testFunctions_not_finiteDimensional {N : ℕ} {U : Set R3} {a : ℝ}
    (hN : 0 < N) (hU : IsOpen U) (hne : (containerAllowed N U a).Nonempty) :
    ¬FiniteDimensional ℂ (testFunctions N U a) := by
  classical
  intro hfinite
  let b := Module.finBasis ℂ (testFunctions N U a)
  let K : Set (Ambient N) := ⋃ i, tsupport ((b i).val)
  have hK : IsCompact K := isCompact_iUnion (fun i => (b i).property.2.1)
  have hKS : K ⊆ containerAllowed N U a := by
    intro X hX
    obtain ⟨i, hi⟩ := mem_iUnion.mp hX
    exact (b i).property.2.2.1 hi
  have hSK : containerAllowed N U a ⊆ K := by
    intro X hX
    obtain ⟨f, hf⟩ := exists_test_nonzero hU hX
    by_contra hn
    have hbzero (i) : (b i).val X = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
    have heval := congrArg (fun g : testFunctions N U a => g.val X) (b.sum_repr f)
    have hfzero : f.val X = 0 := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
        Pi.smul_apply, hbzero, smul_zero, Finset.sum_const_zero] using heval.symm
    exact hf hfzero
  have hS : IsCompact (containerAllowed N U a) := (Set.Subset.antisymm hKS hSK) ▸ hK
  have hall : containerAllowed N U a = univ :=
    (show IsClopen (containerAllowed N U a) from
      ⟨hS.isClosed, (containerGeometry N U a hU).1⟩).eq_univ hne
  let : NeZero N := ⟨ne_of_gt hN⟩
  exact hS.ne_univ hall

end SFLean.Full.Operators.Fix.Reuse.OPW012
