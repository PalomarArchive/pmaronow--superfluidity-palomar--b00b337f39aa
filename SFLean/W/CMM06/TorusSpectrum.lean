module

public import SFLean.W.CMM06.TorusCarrier
public import SFLean.W.DEDUP202.Spectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CMM06.Torus
open SFLean.Full.Contrib.CMM
open SFLean.Full.Defs.Paths (Length)
open SFLean.Full.W.DEDUP202 (torusBasis torusHamiltonian torusHamiltonian_regular torusBasis_coe)
open SFLean.Full.Thermal.Sandwich

theorem application_allowed_nonempty (a : Application) (L : Length) (ha : (torusJob a L).Valid) :
    (SFLean.Full.Operators.torusAllowed a.q.N L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)).Nonempty := by
  by_contra hn
  have hz (X : SFLean.Full.Defs.Paths.Start a.q.N) :
      SFLean.Full.Thermal.Slab.symmetricKernel (torusJob a L).q.geometry
        a.q.N (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
        (SFLean.Full.Thermal.Slab.beta (torusJob a L).q) X X = 0 := by
    change SFLean.Full.Thermal.Slab.symmetricKernel
      (.torus L) a.q.N _ _ X X = 0
    rw [F2SAN006.symmetric_torus_project]
    exact FOX002.symmetrizedKernel_zero_left _ _ _ _ _ _ (fun h => hn ⟨_, h⟩)
  have hp := ha.2.2.2.2.2.2.2.2.1
  change 0 < SFLean.Full.Thermal.Slab.partition (torusJob a L).q at hp
  change 0 < ∫⁻ X, SFLean.Full.Thermal.Slab.symmetricKernel
    (torusJob a L).q.geometry a.q.N
    (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
    (SFLean.Full.Thermal.Slab.beta (torusJob a L).q) X X
    ∂SFLean.Full.Thermal.Slab.positionLaw (torusJob a L).q.geometry a.q.N at hp
  simp only [hz, lintegral_zero] at hp
  exact lt_irrefl _ hp

def originalHamiltonian (a : Application) (L : Length) (ha : (torusJob a L).Valid) : Hamiltonian (Original (torusJob a L)) ℕ where
  basis := ⟨(carrierEquiv a L ha).trans
    (torusBasis a.q.N ha.2.1.2.1 L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
      (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha)).repr⟩
  energy := (torusHamiltonian a.q.N ha.2.1.2.1 L
    (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
    (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha)).energy

theorem originalHamiltonian_regular (a : Application) (L : Length) (ha : (torusJob a L).Valid) :
    HeatRegular (originalHamiltonian a L ha) :=
  torusHamiltonian_regular a.q.N ha.2.1.2.1 L
    (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
    (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha)

theorem originalHamiltonian_basis (a : Application) (L : Length) (ha : (torusJob a L).Valid) (j : ℕ) :
    carrierEmbedding a L ha ((originalHamiltonian a L ha).basis j) =
      (torusBasis a.q.N ha.2.1.2.1 L
        (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
        (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha) j :
          SFLean.Full.Operators.TorusL2 a.q.N L) := by
  let b := torusBasis a.q.N ha.2.1.2.1 L
    (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
    (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha)
  have he : carrierEquiv a L ha ((originalHamiltonian a L ha).basis j) = b j := by
    apply b.repr.injective
    change (originalHamiltonian a L ha).basis.repr ((originalHamiltonian a L ha).basis j) = _
    rw [HilbertBasis.repr_self, HilbertBasis.repr_self]
  exact congrArg Subtype.val he

theorem labelledEmbedding_heat (a : Application) (L : Length) (ha : (torusJob a L).Valid) (t : ℝ) (ht : 0 < t)
    (f : OriginalLabelled (torusJob a L).geometry) :
    labelledEmbedding a L ha
      (originalInclusion (torusJob a L) (heat (originalHamiltonian a L ha) t
        ((originalInclusion (torusJob a L)).toContinuousLinearMap.adjoint f))) =
      SFLean.Full.Operators.heatOperator
        (SFLean.Full.Operators.torusFormDomain a.q.N L
          (SFLean.Full.Thermal.Slab.radius (torusJob a L).q))
        SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair t
        (labelledEmbedding a L ha f) := by
  let j := (carrierEmbedding a L ha).toContinuousLinearMap
  have hs := (SDX036.heat_hasSum _ (originalHamiltonian_regular a L ha) t ht
    ((originalInclusion (torusJob a L)).toContinuousLinearMap.adjoint f)).mapL j
  apply HasSum.unique hs
  convert (F2OP007.torus_heat_series_summable a.q.N ha.2.1.2.1
    L
    (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
    (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha) t ht).hasSum.mapL
      (ContinuousLinearMap.apply ℂ _ (labelledEmbedding a L ha f)) using 1
  · funext k
    simp only [map_smul, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.rankOne_apply, smul_smul]
    have hc := (labelledEmbedding a L ha).inner_map_map
      (originalInclusion (torusJob a L) ((originalHamiltonian a L ha).basis k)) f
    change inner ℂ (carrierEmbedding a L ha ((originalHamiltonian a L ha).basis k))
      (labelledEmbedding a L ha f) = _ at hc
    change ((Real.exp (-t * (originalHamiltonian a L ha).energy k) : ℂ) *
      inner ℂ (originalInclusion (torusJob a L) ((originalHamiltonian a L ha).basis k)) f) •
      (carrierEmbedding a L ha ((originalHamiltonian a L ha).basis k)) = _
    rw [← hc, originalHamiltonian_basis, torusBasis_coe]
    rfl
  · rfl

end SFLean.Full.W.CMM06.Torus
