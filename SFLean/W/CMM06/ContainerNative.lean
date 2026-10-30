module

public import SFLean.W.CMM06.ContainerCarrier
public import SFLean.W.CMM06.ContainerDictionary
public import SFLean.W.CMM06.ContainerSpectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CMM06.Container
open SFLean.Full.Contrib.CMM
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Sandwich

def originalHamiltonian (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) : Hamiltonian (Original (containerJob a U)) ℕ where
  basis := ⟨(carrierEquiv a U ha).trans
    (containerBasis a.q.N ha.2.1.2.1 U
      (SFLean.Full.Thermal.Slab.radius (containerJob a U).q)
      ha.2.1.1.1 ha.2.1.1.2.1 (radius_pos (containerJob a U) ha) (application_allowed_nonempty a U ha)).repr⟩
  energy := (containerHamiltonian a.q.N ha.2.1.2.1 U
    (SFLean.Full.Thermal.Slab.radius (containerJob a U).q)
    ha.2.1.1.1 ha.2.1.1.2.1 (radius_pos (containerJob a U) ha) (application_allowed_nonempty a U ha)).energy

theorem originalHamiltonian_regular (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) :
    HeatRegular (originalHamiltonian a U ha) :=
  containerHamiltonian_regular a.q.N ha.2.1.2.1 U
    (SFLean.Full.Thermal.Slab.radius (containerJob a U).q)
    ha.2.1.1.1 ha.2.1.1.2.1 (radius_pos (containerJob a U) ha) (application_allowed_nonempty a U ha)

theorem originalHamiltonian_basis (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) (j : ℕ) :
    carrierEmbedding a U ha ((originalHamiltonian a U ha).basis j) =
      (containerBasis a.q.N ha.2.1.2.1 U
        (SFLean.Full.Thermal.Slab.radius (containerJob a U).q)
        ha.2.1.1.1 ha.2.1.1.2.1 (radius_pos (containerJob a U) ha) (application_allowed_nonempty a U ha) j :
          SFLean.Full.Operators.ContainerL2 a.q.N) := by
  let b := containerBasis a.q.N ha.2.1.2.1 U
    (SFLean.Full.Thermal.Slab.radius (containerJob a U).q)
    ha.2.1.1.1 ha.2.1.1.2.1 (radius_pos (containerJob a U) ha) (application_allowed_nonempty a U ha)
  have he : carrierEquiv a U ha ((originalHamiltonian a U ha).basis j) = b j := by
    apply b.repr.injective
    change (originalHamiltonian a U ha).basis.repr ((originalHamiltonian a U ha).basis j) = _
    rw [HilbertBasis.repr_self, HilbertBasis.repr_self]
  exact congrArg Subtype.val he

end SFLean.Full.W.CMM06.Container
