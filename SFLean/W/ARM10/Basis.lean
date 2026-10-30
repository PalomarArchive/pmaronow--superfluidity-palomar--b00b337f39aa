module

public import SFLean.W.ARM10.Completeness
public import SFLean.W.CC01.OldLabel.Spectrum
public import SFLean.W.F2OP007.SpectralData

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM10
open SFLean.Full.Thermal.Energy

theorem DistinguishedBasisStatement_holds :
    SFLean.Full.Contrib.ARM.DistinguishedBasisStatement := by
  intro q hp n hn
  let L := SFLean.Full.Contrib.SUPT.length q
  let r := radius (SFLean.Full.Contrib.ARM.energyParameters q)
  have hr : 0 < r := div_pos hp.2.2.1 hp.2.2.2.2
  have hne := nonzero_allowed_nonempty (n+1) L r hn
  obtain ⟨v, hv⟩ := (CC01.OldLabel.distinguishedSpectrum n L r hr hne).1
  let E : ℕ → ℝ := fun k =>
    (SFLean.Full.Operators.minmax SFLean.Full.Operators.scalar
      (SFLean.Full.Normal.distinguishedDomain n L r) SFLean.Full.Operators.kinetic k).toReal
  dsimp only [SFLean.Full.Contrib.ARM.DistinguishedBasis,
    SFLean.Full.Contrib.ARM.energyParameters]
  refine ⟨E, fun k => cellJet (n+1) L (v k), hv.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · exact F2OP007.minmax_tendsto_atTop _ _ SFLean.Full.Operators.kineticPair
      (NIX011.DistinguishedClosedFormStatement_holds n L r).1
      (NIX011.DistinguishedClosedFormStatement_holds n L r).2
      (NIX012.DistinguishedCompactStatement_holds n L r)
      (NIX013.DistinguishedCarrierStatement_holds n L r hr hne)
  · refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · change ‖cellScalar (n+1) L (SFLean.Full.Operators.scalar (v k))‖ = 1
      rw [(cellScalar (n+1) L).norm_map]
      exact Orthonormal.norm_eq_one hv.2.2.1 k
    · change inner ℂ (cellScalar (n+1) L (SFLean.Full.Operators.scalar (v k)))
        (cellScalar (n+1) L (SFLean.Full.Operators.scalar (v l))) = 0
      rw [(cellScalar (n+1) L).inner_map_map]
      exact Orthonormal.inner_eq_zero (v := fun k => SFLean.Full.Operators.scalar (v k))
        hv.2.2.1 hkl
  · exact cellJet_complete n L r v hv.2.2.2.1
  · intro k
    refine ⟨(cellJet_domain_iff n L r (v k)).mpr (hv.2.1 k), ?_⟩
    intro u hu
    have hback : cellJet (n+1) L ((cellJet (n+1) L).symm u) = u :=
      (cellJet (n+1) L).apply_symm_apply u
    have hw : (cellJet (n+1) L).symm u ∈ SFLean.Full.Normal.distinguishedDomain n L r := by
      apply (cellJet_domain_iff n L r _).mp
      rw [hback]
      exact hu
    have he := hv.2.2.2.2.2 k ((cellJet (n+1) L).symm u) hw
    have hf := cellJet_pair (n+1) L ((cellJet (n+1) L).symm u) (v k)
    rw [hback] at hf
    rw [hf, he]
    congr 1
    have hi := (cellScalar (n+1) L).inner_map_map
      (SFLean.Full.Operators.scalar ((cellJet (n+1) L).symm u))
      (SFLean.Full.Operators.scalar (v k))
    change inner ℂ (cellJet (n+1) L ((cellJet (n+1) L).symm u)).1
      (cellJet (n+1) L (v k)).1 = _ at hi
    rw [hback] at hi
    exact hi.symm

end SFLean.Full.W.ARM10
