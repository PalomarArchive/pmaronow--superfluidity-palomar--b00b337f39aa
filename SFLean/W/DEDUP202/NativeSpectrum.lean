module

public import SFLean.W.DEDUP202.Carrier
public import SFLean.W.DEDUP202.Spectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP202
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich

theorem application_radius_pos (a : Application) (ha : a.Valid) :
    0 < SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q) := by
  have hb := ha.2.2.2.1
  apply div_pos hb.2.2.2.2.1
  have hd : 2 < SFLean.Full.Thermal.Slab.density (SFLean.Full.Contrib.SUPT.native a.q) :=
    hb.2.2.2.1
  linarith

theorem application_allowed_nonempty (a : Application) (ha : a.Valid) :
    (SFLean.Full.Operators.torusAllowed a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))).Nonempty := by
  by_contra hn
  have hz (X : SFLean.Full.Defs.Paths.Start a.q.N) :
      SFLean.Full.Thermal.Slab.symmetricKernel (SFLean.Full.Contrib.SUPT.native a.q).geometry
        a.q.N (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
        (SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q)) X X = 0 := by
    change SFLean.Full.Thermal.Slab.symmetricKernel
      (.torus (SFLean.Full.Contrib.SUPT.length a.q)) a.q.N _ _ X X = 0
    rw [F2SAN006.symmetric_torus_project]
    exact FOX002.symmetrizedKernel_zero_left _ _ _ _ _ _ (fun h => hn ⟨_, h⟩)
  have hp := ha.2.2.2.2.2.2.2.2.2.2.1
  change 0 < SFLean.Full.Thermal.Slab.partition (SFLean.Full.Contrib.SUPT.native a.q) at hp
  change 0 < ∫⁻ X, SFLean.Full.Thermal.Slab.symmetricKernel
    (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N
    (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
    (SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q)) X X
    ∂SFLean.Full.Thermal.Slab.positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N at hp
  simp only [hz, lintegral_zero] at hp
  exact lt_irrefl _ hp

def originalHamiltonian (a : Application) (ha : a.Valid) : Hamiltonian (Original a) ℕ where
  basis := ⟨(carrierEquiv a ha).trans
    (torusBasis a.q.N ha.2.1.2.1 (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
      (application_radius_pos a ha) (application_allowed_nonempty a ha)).repr⟩
  energy := (torusHamiltonian a.q.N ha.2.1.2.1 (SFLean.Full.Contrib.SUPT.length a.q)
    (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
    (application_radius_pos a ha) (application_allowed_nonempty a ha)).energy

theorem originalHamiltonian_regular (a : Application) (ha : a.Valid) :
    HeatRegular (originalHamiltonian a ha) :=
  torusHamiltonian_regular a.q.N ha.2.1.2.1 (SFLean.Full.Contrib.SUPT.length a.q)
    (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
    (application_radius_pos a ha) (application_allowed_nonempty a ha)

theorem originalHamiltonian_basis (a : Application) (ha : a.Valid) (j : ℕ) :
    carrierEmbedding a ha ((originalHamiltonian a ha).basis j) =
      (torusBasis a.q.N ha.2.1.2.1 (SFLean.Full.Contrib.SUPT.length a.q)
        (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
        (application_radius_pos a ha) (application_allowed_nonempty a ha) j :
          SFLean.Full.Operators.TorusL2 a.q.N (SFLean.Full.Contrib.SUPT.length a.q)) := by
  let b := torusBasis a.q.N ha.2.1.2.1 (SFLean.Full.Contrib.SUPT.length a.q)
    (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
    (application_radius_pos a ha) (application_allowed_nonempty a ha)
  have he : carrierEquiv a ha ((originalHamiltonian a ha).basis j) = b j := by
    apply b.repr.injective
    change (originalHamiltonian a ha).basis.repr ((originalHamiltonian a ha).basis j) = _
    rw [HilbertBasis.repr_self, HilbertBasis.repr_self]
  exact congrArg Subtype.val he

theorem labelledEmbedding_heat (a : Application) (ha : a.Valid) (t : ℝ) (ht : 0 < t)
    (f : OriginalLabelled a.pathJob.geometry) :
    labelledEmbedding a ha
      (originalInclusion a (heat (originalHamiltonian a ha) t
        ((originalInclusion a).toContinuousLinearMap.adjoint f))) =
      SFLean.Full.Operators.heatOperator
        (SFLean.Full.Operators.torusFormDomain a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
          (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)))
        SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair t
        (labelledEmbedding a ha f) := by
  let j := (carrierEmbedding a ha).toContinuousLinearMap
  have hs := (SDX036.heat_hasSum _ (originalHamiltonian_regular a ha) t ht
    ((originalInclusion a).toContinuousLinearMap.adjoint f)).mapL j
  apply HasSum.unique hs
  convert (F2OP007.torus_heat_series_summable a.q.N ha.2.1.2.1
    (SFLean.Full.Contrib.SUPT.length a.q)
    (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
    (application_radius_pos a ha) (application_allowed_nonempty a ha) t ht).hasSum.mapL
      (ContinuousLinearMap.apply ℂ _ (labelledEmbedding a ha f)) using 1
  · funext k
    simp only [map_smul, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.rankOne_apply, smul_smul]
    have hc := (labelledEmbedding a ha).inner_map_map
      (originalInclusion a ((originalHamiltonian a ha).basis k)) f
    change inner ℂ (carrierEmbedding a ha ((originalHamiltonian a ha).basis k))
      (labelledEmbedding a ha f) = _ at hc
    change ((Real.exp (-t * (originalHamiltonian a ha).energy k) : ℂ) *
      inner ℂ (originalInclusion a ((originalHamiltonian a ha).basis k)) f) •
      (carrierEmbedding a ha ((originalHamiltonian a ha).basis k)) = _
    rw [← hc, originalHamiltonian_basis, torusBasis_coe]
    rfl
  · rfl

end SFLean.Full.W.DEDUP202
