module

public import SFLean.W.HFKA04.Inverse

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

omit [CompleteSpace H] [Fintype ι] in
theorem unitary_mem_physical (U : H ≃ₗᵢ[ℂ] H)
    (A : Operators.FormJet H ι ≃L[ℂ] Operators.FormJet H ι)
    (hscalar : ∀ u, Operators.scalar (A u) = U (Operators.scalar u))
    (D E : Set (Operators.FormJet H ι)) (hDE : ∀ u ∈ D, A u ∈ E)
    {f : H} (hf : f ∈ Operators.physicalSpace D) : U f ∈ Operators.physicalSpace E := by
  let P := (Operators.physicalSpace E).comap U.toLinearMap
  have hspan : Submodule.span ℂ (Operators.scalar '' D) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change U (Operators.scalar u) ∈ Operators.physicalSpace E
    rw [← hscalar]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A u, hDE u hu, rfl⟩)
  have hclosed : IsClosed (P : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) hf

end Abstract

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scaleUnitary_physical (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) {f : EuclideanL2 ι}
    (hf : f ∈ Operators.physicalSpace (euclideanFormDomain ι G)) :
    scaleUnitary κ hκ f ∈ Operators.physicalSpace
      (euclideanFormDomain ι (scaledDomain κ G)) :=
  unitary_mem_physical (scaleUnitary κ hκ) (scaleJet κ hκ)
    (scaleJet_scalar κ hκ) _ _ (fun _ h => scale_formDomain κ hκ G h) hf

theorem scaleJet_symm_scalar (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (u : Operators.FormJet (EuclideanL2 ι) ι) :
    Operators.scalar ((scaleJet κ hκ).symm u) =
      (scaleUnitary κ hκ).symm (Operators.scalar u) := by
  apply (scaleUnitary κ hκ).injective
  rw [← scaleJet_scalar, (scaleJet κ hκ).apply_symm_apply,
    (scaleUnitary κ hκ).apply_symm_apply]

theorem scaleUnitary_symm_physical (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) {f : EuclideanL2 ι}
    (hf : f ∈ Operators.physicalSpace (euclideanFormDomain ι (scaledDomain κ G))) :
    (scaleUnitary κ hκ).symm f ∈ Operators.physicalSpace (euclideanFormDomain ι G) :=
  unitary_mem_physical (scaleUnitary κ hκ).symm (scaleJet κ hκ).symm
    (scaleJet_symm_scalar κ hκ) _ _ (fun _ h => scaleJet_symm_formDomain κ hκ G h) hf

def physicalUnitary (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) :
    Operators.physicalSpace (euclideanFormDomain ι G) ≃ₗᵢ[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι (scaledDomain κ G)) where
  toFun f := ⟨scaleUnitary κ hκ f, scaleUnitary_physical κ hκ G f.property⟩
  invFun f := ⟨(scaleUnitary κ hκ).symm f, scaleUnitary_symm_physical κ hκ G f.property⟩
  left_inv f := Subtype.ext ((scaleUnitary κ hκ).symm_apply_apply f)
  right_inv f := Subtype.ext ((scaleUnitary κ hκ).apply_symm_apply f)
  map_add' f g := Subtype.ext ((scaleUnitary κ hκ).map_add f g)
  map_smul' c f := Subtype.ext ((scaleUnitary κ hκ).map_smul c f)
  norm_map' f := (scaleUnitary κ hκ).norm_map f

@[simp] theorem physicalUnitary_coe (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
    (physicalUnitary κ hκ G f : EuclideanL2 ι) = scaleUnitary κ hκ f := rfl

end SFLean.Full.W.HFKA04
