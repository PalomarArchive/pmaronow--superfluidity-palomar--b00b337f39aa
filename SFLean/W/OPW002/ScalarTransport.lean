module

public import SFLean.Full.Defs.Operators.OAIBridge

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.W.OPW002

/-- Equal measures give the identity complex linear isometry of their L² spaces. -/
def measureEqualityL2Equiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ)

/-- Transport along measure equality preserves each representative almost everywhere. -/
theorem measureEqualityL2Equiv_coeFn {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) (f : Lp ℂ 2 μ) :
    (measureEqualityL2Equiv h f : α → ℂ) =ᵐ[μ] f := by
  subst ν
  exact Filter.Eventually.of_forall (fun _ => rfl)

theorem OAIScalarTransportStatement_holds :
    SFLean.Full.Operators.OAIScalarTransportStatement := by
  intro hlaw N L
  refine ⟨measureEqualityL2Equiv (hlaw N L), ?_⟩
  intro f
  exact measureEqualityL2Equiv_coeFn (hlaw N L) f

end SFLean.Full.W.OPW002
