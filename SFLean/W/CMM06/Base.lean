module

public import SFLean.Full.Contrib.CMM.Dict
public import SFLean.W.AMM17.Symmetric

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich

def withGeometry (a : Application) (g : Geometry) : Application :=
  { a with q := { a.q with geometry := g } }

def torusJob (a : Application) (L : SFLean.Full.Defs.Paths.Length) : Application :=
  withGeometry a (.torus L)

def containerJob (a : Application) (U : Set SFLean.Full.Defs.Paths.R3) : Application :=
  withGeometry a (.container U)

theorem withGeometry_self (a : Application) : withGeometry a a.q.geometry = a := by
  cases a with
  | mk s k q E A l n => cases q; rfl

theorem radius_pos (a : Application) (ha : a.Valid) : 0 < radius a.q := by
  exact div_pos ha.2.1.2.2.2.2.1 (by linarith [ha.2.1.2.2.2.1])

theorem original_mem_iff (a : Application) (ha : a.Valid)
    (f : OriginalLabelled a.geometry) :
    f ∈ SFLean.Full.Contrib.AMM.originalSymmetric a ↔
      ∀ π : Equiv.Perm (Fin a.q.N), ∀ᵐ X ∂a.law,
        f (fun i => X (π i)) = f X := by
  rw [AMM17.originalSymmetric_eq _ (AMM17.geometry_colorBounds _ ha)
    (AMM17.geometry_permutationInvariant _)]
  exact (AMM17.average_fixed_iff _ (SDX004.originalAction_mul _ _ _) f).trans
    (AMM17.original_invariant_iff _ _ _ f).symm

end SFLean.Full.W.CMM06
