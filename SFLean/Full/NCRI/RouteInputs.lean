module

public import SFLean.Full.NCRI.GainNodes
public import SFLean.Full.Routes.ConsumerBridge

@[expose] public section

/-! Explicit polygon-family boundary to RTE, including oriented area identification. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.NCRI

def AreaRoutingStatement : Prop :=
  ∀ R Rc : ℕ, 123 ≤ R → R+2 ≤ Rc →
    ∃ κ ξ C Cacc : ℝ, ∃ penv : ℝ → ℝ,
    0 < κ ∧ 0 < ξ ∧ 0 ≤ C ∧ 0 ≤ Cacc ∧ (∀ c ≥ 0, 0 < penv c) ∧
    ∀ H : ℕ, 2^14 ≤ H → ∀ x : SFLean.Full.Routes.Vertex,
      SFLean.Skeleton.H5 (SFLean.Full.Routes.areaModel H x)
        (SFLean.Full.Routes.cubeCells H x) H
        (SFLean.Full.Routes.routeConstants R Rc κ ξ C Cacc penv)

def AreaRouteDictionaryStatement : Prop :=
  ∀ P : List SFLean.Full.Routes.Vertex, SFLean.Full.Routes.isRoute P →
    SFLean.Full.Routes.area P =
      (polygonArea P.length (fun k => center
        (SFLean.Full.Routes.cellEquiv 0 (P.getD k default)))) 2

theorem area_routing_of_package (h : SFLean.Full.Routes.H5PackageStatement) : AreaRoutingStatement := by
  intro R Rc hR hRc
  obtain ⟨κ, ξ, C, Cacc, penv, hκ, hξ, hC, hCacc, hpenv, hW, hA⟩ := h R Rc hR hRc
  exact ⟨κ, ξ, C, Cacc, penv, hκ, hξ, hC, hCacc, hpenv, hA⟩

end SFLean.Full.NCRI
