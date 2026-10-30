module

public import SFLean.W.RESID413S.Semigroup
public import SFLean.W.FRONT08S.GuardedRows

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SFLean.Full.W.FRONT08S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (physicalSpace scalar)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320

/-- Scalar components of the literal local smooth graph core. -/
def localScalarCore (g : Geometry) (O : Set Point) : Submodule ℂ (Scalar g 1) :=
  (THW005.coreSubmodule g 0 1 O true).map
    (LinearMap.fst ℂ (Scalar g 1) (Direction 1 → Scalar g 1))

theorem localScalarCore_le_carrier (g : Geometry) (O : Set Point) :
    localScalarCore g O ≤
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) := by
  rintro f ⟨v, hv, rfl⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨(jetEquiv g 1).symm v, ?_, rfl⟩
  change jetEquiv g 1 ((jetEquiv g 1).symm v) ∈ formDomain g 0 1 O true
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact subset_closure hv

theorem local_carrier_eq_core_closure (g : Geometry) (O : Set Point) :
    physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) =
      (localScalarCore g O).topologicalClosure := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ ?_
      (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro f ⟨u, hu, rfl⟩
    change (jetEquiv g 1 u).1 ∈ closure (localScalarCore g O : Set (Scalar g 1))
    exact map_mem_closure continuous_fst
      (show jetEquiv g 1 u ∈ closure (smoothCore g 0 1 O true) from hu)
      (fun v hv => ⟨v, hv, rfl⟩)
  · exact (localScalarCore g O).topologicalClosure_minimal
      (localScalarCore_le_carrier g O) (Submodule.isClosed_topologicalClosure _)

/-- The same literal core is dense in the scalar carrier, with arbitrary O. -/
theorem localScalarCore_dense (g : Geometry) (O : Set Point) :
    Dense {f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) |
      (f : Scalar g 1) ∈ localScalarCore g O} := by
  apply Subtype.dense_iff.mpr
  intro f hf
  have hf' : f ∈ closure (localScalarCore g O : Set (Scalar g 1)) := by
    rw [local_carrier_eq_core_closure] at hf
    exact hf
  apply closure_mono ?_ hf'
  intro x hx
  exact ⟨⟨x, localScalarCore_le_carrier g O hx⟩, hx, rfl⟩

/-- Only the smooth scalar core needs to be tested. The exceptional set may
depend on the input, and the row guard is preserved. -/
theorem local_rowAction_of_core (g : Geometry) (O : Set Point)
    (K : Config 1 → Config 1 → ℂ)
    (T : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) →L[ℂ]
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)))
    (hcore : ∀ f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)),
      (f : Scalar g 1) ∈ localScalarCore g O →
      ∀ᵐ X ∂configLaw g 1, ∀ hr : MemLp (K X) 2 (configLaw g 1),
        inner ℂ (hr.toLp (K X)) (f : Scalar g 1) = (T f : Scalar g 1) X)
    (f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) :
    ∀ᵐ X ∂configLaw g 1, ∀ hr : MemLp (K X) 2 (configLaw g 1),
      inner ℂ (hr.toLp (K X)) (f : Scalar g 1) = (T f : Scalar g 1) X := by
  have hclosed := guardedRowAction_isClosed (configLaw g 1) K
    (fun z : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) =>
      (z : Scalar g 1))
    (fun z => (T z : Scalar g 1)) continuous_subtype_val
    (continuous_subtype_val.comp T.continuous)
  exact (hclosed.closure_subset_iff.mpr hcore) (localScalarCore_dense g O f)

end SFLean.Full.W.FRONT08S
