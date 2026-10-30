module

public import SFLean.W.CMM19.Field
public import SFLean.W.AMM19.Multiplier

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.CMM19
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM

def symmetricGenerators (a : Application) : Set (ColoredLabelled a.geometry) :=
  {f | ∀ π : Equiv.Perm (Fin a.q.N), ∀ σ,
    ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
      (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X}

theorem diagonal_preserves_generators (a : Application) (ha : a.Valid)
    (hq : ∀ σ, MemLp (fun X => (gradientValue a X : ℂ)) ∞
      (a.geometry.law.restrict (colorAllowed a.geometry σ)))
    (f : ColoredLabelled a.geometry) (hf : f ∈ symmetricGenerators a) :
    SFLean.Full.W.SDX005.diagonalMultiplier a.geometry
      (fun X => (gradientValue a X : ℂ)) hq f ∈ symmetricGenerators a := by
  intro π σ
  have hμ := SFLean.Full.W.SDX004.colorRestricted_preserving a.geometry
    (SFLean.Full.W.AMM19.pathColorBounds a ha)
    (SFLean.Full.W.AMM19.pathPermutationInvariant a) π σ
  filter_upwards [SFLean.Full.W.SDX005.l2Multiplier_formula _ _ (hq σ) (f σ),
    hμ.quasiMeasurePreserving.ae (SFLean.Full.W.SDX005.l2Multiplier_formula _ _
      (hq (fun i => σ (π i))) (f (fun i => σ (π i)))), hf π σ] with X h₁ h₂ h₃
  exact h₂.trans ((congrArg₂ (· * ·)
    (congrArg Complex.ofReal (gradientValue_reindex a π X)) h₃).trans h₁.symm)

theorem diagonal_preserves_symmetric (a : Application) (ha : a.Valid)
    (hq : ∀ σ, MemLp (fun X => (gradientValue a X : ℂ)) ∞
      (a.geometry.law.restrict (colorAllowed a.geometry σ))) :
    ∀ f ∈ SFLean.Full.Contrib.AMM.colorSymmetric a,
      SFLean.Full.W.SDX005.diagonalMultiplier a.geometry
        (fun X => (gradientValue a X : ℂ)) hq f ∈
          SFLean.Full.Contrib.AMM.colorSymmetric a := by
  let T := SFLean.Full.W.SDX005.diagonalMultiplier a.geometry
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

end SFLean.Full.W.CMM19
