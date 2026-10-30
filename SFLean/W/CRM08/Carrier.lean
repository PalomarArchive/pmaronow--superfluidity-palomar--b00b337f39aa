module

public import SFLean.Full.Contrib.CRM.OpenDomain

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM08
open SFLean.Full.Operators

variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem physical_map (S : H ≃ₗᵢ[ℂ] K) (D : Set (FormJet H ι))
    (E : Set (FormJet K ι)) (h : S '' (scalar '' D) = scalar '' E) :
    (physicalSpace D).map S.toLinearEquiv.toLinearMap = physicalSpace E := by
  apply SetLike.ext'
  change S '' closure (Submodule.span ℂ (scalar '' D) : Set H) =
    closure (Submodule.span ℂ (scalar '' E) : Set K)
  change S.toContinuousLinearEquiv '' closure (Submodule.span ℂ (scalar '' D) : Set H) = _
  rw [S.toContinuousLinearEquiv.image_closure]
  change closure ((Submodule.span ℂ (scalar '' D)).map S.toLinearEquiv.toLinearMap : Set K) = _
  rw [Submodule.map_span]
  change closure (Submodule.span ℂ (S '' (scalar '' D)) : Set K) = _
  rw [h]

def physicalEquiv (S : H ≃ₗᵢ[ℂ] K) (D : Set (FormJet H ι))
    (E : Set (FormJet K ι)) (h : S '' (scalar '' D) = scalar '' E) :
    physicalSpace D ≃ₗᵢ[ℂ] physicalSpace E :=
  (S.submoduleMap (physicalSpace D)).trans
    (LinearIsometryEquiv.ofEq _ _ (physical_map S D E h))

@[simp] theorem physicalEquiv_coe (S : H ≃ₗᵢ[ℂ] K) (D : Set (FormJet H ι))
    (E : Set (FormJet K ι)) (h : S '' (scalar '' D) = scalar '' E)
    (f : physicalSpace D) : (physicalEquiv S D E h f : K) = S (f : H) := rfl

end SFLean.Full.W.CRM08
