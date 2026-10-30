module

public import SFLean.W.RESID401S.Coordinates
public import SFLean.W.RESID401.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID401S
open Operators Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem nativeCarrier_domain (q : SUPC.Job) (J : ℕ) (f : nativeSpace q J) :
    (∃ u ∈ containerFormDomain J (SUPC.region q) (radius (energy q)),
      scalar u = (nativeCarrierEquiv q J f : ContainerL2 J)) ↔
      ∃ u : THW007.HilbertJet (energy q).geometry J,
        u ∈ nativeDomain q J ∧ scalar u = f.val := by
  constructor
  · rintro ⟨u, hu, hs⟩
    refine ⟨(nativeJetEquiv q J).symm u, ?_, ?_⟩
    · apply (nativeJet_domain q J _).mp
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu
    · apply (CFD04.scalarTransport (SUPC.region q) J).injective
      rw [← nativeJet_scalar, ContinuousLinearEquiv.apply_symm_apply, hs, nativeCarrier_coe]
  · rintro ⟨u, hu, hs⟩
    refine ⟨nativeJetEquiv q J u, (nativeJet_domain q J u).mpr hu, ?_⟩
    rw [nativeJet_scalar, hs, nativeCarrier_coe]

theorem nativeCarrier_value (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : boundedField (fieldOnCell W))
    (u : THW007.HilbertJet (energy q).geometry J) (hu : u ∈ nativeDomain q J)
    (f : nativeSpace q J) (hs : scalar u = f.val) :
    ∃ v ∈ containerFormDomain J (SUPC.region q) (radius (energy q)),
      scalar v = (nativeCarrierEquiv q J f : ContainerL2 J) ∧
      BHYP.scalarForm (ambientLaw J) (fun _ : Operators.Direction J => 1)
        (CFD23.coordinateField J (fieldOnCell W)) v =
        fieldEnergy (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u) := by
  refine ⟨nativeJetEquiv q J u, (nativeJet_domain q J u).mpr hu, ?_, nativeJet_energy q J W hW u⟩
  rw [nativeJet_scalar, hs, nativeCarrier_coe]

theorem native_family_of_container (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : boundedField (fieldOnCell W))
    (M : ℝ)
    (Q : ℝ → containerSpace J (SUPC.region q) (radius (energy q)) →L[ℂ]
      containerSpace J (SUPC.region q) (radius (energy q)))
    (hQ : FormEnergyFamily (containerFormDomain J (SUPC.region q) (radius (energy q)))
      (BHYP.scalarForm (ambientLaw J) (fun _ : Operators.Direction J => 1)
        (CFD23.coordinateField J (fieldOnCell W))) Q M) :
    FormEnergyFamily (H := Scalar (energy q).geometry J) (ι := Thermal.Energy.Direction J)
      (nativeDomain q J : Set _)
      (fun u => fieldEnergy (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u))
      (fun t => RESID313.compress (nativeCarrierEquiv q J).toLinearIsometry (Q t)) M := by
  apply RESID401.formEnergyFamily_restrict
    (H := ContainerL2 J) (K := Scalar (energy q).geometry J)
    (ι := Operators.Direction J) (κ := Thermal.Energy.Direction J)
    (containerFormDomain J (SUPC.region q) (radius (energy q)))
    (nativeDomain q J : Set _)
    (BHYP.scalarForm (ambientLaw J) (fun _ : Operators.Direction J => 1)
      (CFD23.coordinateField J (fieldOnCell W)))
    (fun u => fieldEnergy (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u))
    Q M (nativeCarrierEquiv q J).toLinearIsometry hQ
  · intro t _ f
    exact (nativeCarrierEquiv q J).surjective (Q t (nativeCarrierEquiv q J f))
  · exact nativeCarrier_domain q J
  · exact nativeCarrier_value q J W hW

end SFLean.Full.W.RESID401S
