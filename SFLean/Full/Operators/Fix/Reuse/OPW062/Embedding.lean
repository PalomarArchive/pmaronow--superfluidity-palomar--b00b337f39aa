module

public import SFLean.Full.Operators.Fix.Reuse.OPW062.Pair

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW062

open SFLean.Full.Operators Set

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] [Fintype ι] in
theorem scalar_mem_physical (Q : Submodule ℂ (FormJet H ι)) (u : Q) :
    scalar (u : FormJet H ι) ∈ physicalSpace (Q : Set (FormJet H ι)) :=
  subset_closure (Submodule.subset_span ⟨u, u.property, rfl⟩)

def scalarToPhysical (Q : Submodule ℂ (FormJet H ι)) :
    Q →L[ℂ] physicalSpace (Q : Set (FormJet H ι)) :=
  (scalarMap Q).codRestrict _ (scalar_mem_physical Q)

omit [CompleteSpace H] [Fintype ι] in
theorem scalarToPhysical_injective (Q : Submodule ℂ (FormJet H ι))
    (hi : Set.InjOn scalar (Q : Set (FormJet H ι))) :
    Function.Injective (scalarToPhysical Q) := by
  intro u v huv
  apply Subtype.ext
  exact hi u.property v.property (congrArg Subtype.val huv)

omit [CompleteSpace H] [Fintype ι] in
theorem scalarToPhysical_dense (Q : Submodule ℂ (FormJet H ι)) :
    DenseRange (scalarToPhysical Q) := by
  have hr : Subtype.val '' range (scalarToPhysical Q) =
      scalar '' (Q : Set (FormJet H ι)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨scalarToPhysical Q ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  have hspan : (Submodule.span ℂ (scalar '' (Q : Set (FormJet H ι))) : Set H) =
      scalar '' (Q : Set (FormJet H ι)) := by
    have hrange : (scalarMap Q).range =
        Submodule.span ℂ (scalar '' (Q : Set (FormJet H ι))) := by
      apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        exact Submodule.subset_span ⟨u, u.property, rfl⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  have ht : (physicalSpace (Q : Set (FormJet H ι)) : Set H) ⊆
      closure (Subtype.val '' range (scalarToPhysical Q)) := by
    rw [hr]
    change closure (Submodule.span ℂ (scalar '' (Q : Set (FormJet H ι))) : Set H) ⊆ _
    rw [hspan]
  exact Subtype.dense_iff.mpr ht

omit [CompleteSpace H] [Fintype ι] in
theorem scalarToPhysical_compact (Q : Submodule ℂ (FormJet H ι))
    (hk : IsCompactOperator (scalarMap Q)) : IsCompactOperator (scalarToPhysical Q) :=
  hk.codRestrict (scalar_mem_physical Q) (Submodule.isClosed_topologicalClosure _)

end SFLean.Full.Operators.Fix.Reuse.OPW062
