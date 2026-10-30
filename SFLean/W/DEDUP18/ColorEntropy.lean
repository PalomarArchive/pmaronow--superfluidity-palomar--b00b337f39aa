module

public import SFLean.Full.Contrib.DEDUP18.Coordinates
public import SFLean.W.DEDUP18.Isometry
public import SFLean.W.AFD29.ColorEntropy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP18
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29 SFLean.Full.Contrib.DEDUP18

/-- Positive-weight joint density follows from the number-register identities alone. -/
theorem colorRegister_joint_density {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l : LocalizationData g J} {d : ColorCoordinates g J}
    (hσ : spectralStateValid σ) (hr : ColorRegisterRelation σ m l d)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    Entropy.Density (Entropy.coordinateBasis _) (d.joint j) := by
  let a := OAI.HardSphere.Density.basis (Scalar g J)
  have hi : Entropy.Density (Entropy.coordinateBasis _) (encodedInput d σ) :=
    ENW012.IsometryDensityStatement_holds a (Entropy.coordinateBasis _) d.input
      (THX002.stateOperator σ) (THX002.stateOperator_density hσ a)
  have hw : 0 < Entropy.sectorWeight (Entropy.coordinateBasis _) d.projection
      (encodedInput d σ) j := by
    rw [hr.2.1 j]
    exact hj
  have hd := ENW025.sector_density (Entropy.coordinateBasis _) hr.1 hi j hw
  rw [(hr.2.2 j hj).1] at hd
  exact isometryDensity_reflect (Entropy.coordinateBasis _) (Entropy.coordinateBasis _)
    (d.jointImage j) (d.joint j) hd

theorem colorDilationRelation_of_register {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l : LocalizationData g J} {d : ColorCoordinates g J}
    (hσ : spectralStateValid σ) (hr : ColorRegisterRelation σ m l d) :
    ColorDilationRelation σ m l d := by
  refine ⟨hr.1, hr.2.1, ?_⟩
  intro j hj
  exact ⟨colorRegister_joint_density hσ hr j hj, hr.2.2 j hj⟩

theorem colorRegisterRelation_of_dilation {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l : LocalizationData g J} {d : ColorCoordinates g J}
    (hd : ColorDilationRelation σ m l d) : ColorRegisterRelation σ m l d := by
  exact ⟨hd.1, hd.2.1, fun j hj => (hd.2.2 j hj).2⟩

/-- Universal physical operator identities give the exact assigned entropy leaf. -/
theorem ColorEntropyStatement_of_residuals
    (hd : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement)
    (hm : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement) :
    SFLean.Full.Contrib.ACAL.ColorEntropyStatement := by
  intro _hssa p hp J O m σ l hmask hσ hk hS hl hv
  obtain ⟨d, hr⟩ := hd p hp J O m σ l hmask hσ hk hl hv
  exact AFD29.colorEntropy_of_coordinates d hσ hS hv
    (colorDilationRelation_of_register (THW016.stateValid_spectral hσ) hr)
    (hm p hp J O m σ l d hmask hσ hk hl hv hr)

/-- The universal construction also discharges the preceding torus construction node. -/
theorem torusColorDilationStatement_of_register
    (hd : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement) :
    SFLean.Full.Contrib.AFD29.ColorDilationStatement := by
  intro _hiso q hp J O m σ l hmask hσ hk hl hv
  obtain ⟨d, hr⟩ := hd (SFLean.Full.Contrib.AFD.energy q) hp J O m σ l hmask hσ hk hl hv
  exact ⟨d, colorDilationRelation_of_register (THW016.stateValid_spectral hσ) hr⟩

theorem torusColorPartialTraceStatement_of_universal
    (hm : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement) :
    SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement := by
  intro q hp J O m σ l d hmask hσ hk hl hv hd
  exact hm (SFLean.Full.Contrib.AFD.energy q) hp J O m σ l d hmask hσ hk hl hv
    (colorRegisterRelation_of_dilation hd)

end SFLean.Full.W.DEDUP18
