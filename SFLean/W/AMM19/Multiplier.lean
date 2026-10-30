module

public import SFLean.W.AMM19.Field
public import SFLean.W.SDX005.Normalization
public import SFLean.W.THW020.Multiplication

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM19
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.AMM

def symmetricGenerators (a : Application) : Set (ColoredLabelled a.pathJob.geometry) :=
  {f | ∀ π : Equiv.Perm (Fin a.q.N), ∀ σ,
    ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
      (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X}

theorem l2Multiplier_positive {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (w : Y → ℝ) (hw : Measurable w) (R : ℝ) (hR : ∀ x, |w x| ≤ R)
    (hn : ∀ x, 0 ≤ w x) (hq : MemLp (fun x => (w x : ℂ)) ∞ μ) :
    (SFLean.Full.W.SDX005.l2Multiplier μ (fun x => (w x : ℂ)) hq).IsPositive := by
  have he : SFLean.Full.W.SDX005.l2Multiplier μ (fun x => (w x : ℂ)) hq =
      SFLean.Full.W.THW020.boundedMultiplier μ w hw R hR := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [SFLean.Full.W.SDX005.l2Multiplier_formula μ _ hq f,
      SFLean.Full.W.THW020.boundedMultiplier_coeFn μ w hw R hR f] with x h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  exact SFLean.Full.W.THW020.boundedMultiplier_isPositive μ w hw R hR hn

theorem diagonalMultiplier_positive {X : Type*} [MeasurableSpace X] {N C : ℕ}
    (B : ColorGeometry X N C) (w : Configuration X N → ℝ)
    (hw : Measurable w) (R : ℝ) (hR : ∀ x, |w x| ≤ R) (hn : ∀ x, 0 ≤ w x)
    (hq : ∀ σ, MemLp (fun x => (w x : ℂ)) ∞ (B.law.restrict (colorAllowed B σ))) :
    (SFLean.Full.W.SDX005.diagonalMultiplier B (fun x => (w x : ℂ)) hq).IsPositive := by
  have hp (σ : Assignment N C) := l2Multiplier_positive
    (B.law.restrict (colorAllowed B σ)) w hw R hR hn (hq σ)
  constructor
  · intro f g
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro σ _
    exact (hp σ).isSymmetric (f σ) (g σ)
  · intro f
    change 0 ≤ (inner ℂ (SFLean.Full.W.SDX005.diagonalMultiplier B
      (fun x => (w x : ℂ)) hq f) f).re
    simp only [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun σ _ => (hp σ).re_inner_nonneg_left (f σ)

theorem diagonal_preserves_generators (a : Application) (ha : a.Valid)
    (hq : ∀ σ, MemLp (fun X => (gradientValue a X : ℂ)) ∞
      (a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ)))
    (f : ColoredLabelled a.pathJob.geometry) (hf : f ∈ symmetricGenerators a) :
    SFLean.Full.W.SDX005.diagonalMultiplier a.pathJob.geometry
      (fun X => (gradientValue a X : ℂ)) hq f ∈ symmetricGenerators a := by
  intro π σ
  have hμ := SFLean.Full.W.SDX004.colorRestricted_preserving a.pathJob.geometry
    (pathColorBounds a.pathJob ha.2.2) (pathPermutationInvariant a.pathJob) π σ
  filter_upwards [SFLean.Full.W.SDX005.l2Multiplier_formula _ _ (hq σ) (f σ),
    hμ.quasiMeasurePreserving.ae (SFLean.Full.W.SDX005.l2Multiplier_formula _ _
      (hq (fun i => σ (π i))) (f (fun i => σ (π i)))), hf π σ] with X h₁ h₂ h₃
  exact h₂.trans ((congrArg₂ (· * ·)
    (congrArg Complex.ofReal (gradientValue_reindex a π X)) h₃).trans h₁.symm)

theorem diagonal_preserves_symmetric (a : Application) (ha : a.Valid)
    (hq : ∀ σ, MemLp (fun X => (gradientValue a X : ℂ)) ∞
      (a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ))) :
    ∀ f ∈ colorSymmetric a.pathJob,
      SFLean.Full.W.SDX005.diagonalMultiplier a.pathJob.geometry
        (fun X => (gradientValue a X : ℂ)) hq f ∈ colorSymmetric a.pathJob := by
  let T := SFLean.Full.W.SDX005.diagonalMultiplier a.pathJob.geometry
    (fun X => (gradientValue a X : ℂ)) hq
  let S := Submodule.span ℂ (symmetricGenerators a)
  have hs : S ≤ S.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    intro f hf
    exact Submodule.subset_span (diagonal_preserves_generators a ha hq f hf)
  change closure (S : Set _) ⊆ T ⁻¹' closure (S : Set _)
  apply closure_minimal
  · intro f hf
    exact subset_closure (hs hf)
  · exact isClosed_closure.preimage T.continuous

end SFLean.Full.W.AMM19
