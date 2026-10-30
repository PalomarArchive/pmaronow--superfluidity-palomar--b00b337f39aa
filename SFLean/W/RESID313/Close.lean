module

public import SFLean.W.RESID313.NativeSector
public import SFLean.W.RESID313.Forms
public import SFLean.W.RESID313.Symmetry
public import SFLean.W.RESID313.Restriction
public import SFLean.W.RESID313.Covariance
public import SFLean.W.RESID313.Integrability
public import SFLean.W.CMM24.Close

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND

theorem tilted_heat_action_of_sector_energy
    (henergy : WeightedSectorEnergyTransportStatement)
    (hFK : Contrib.BHYP.FeynmanKacStatement)
    (a : Application) (ha : a.Valid)
    (hW : Thermal.Slab.boundedField a.q.geometry (field a))
    (M : ColorMaps a) (hM : MapsLinked a M)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    {J : Type} (K L : Hamiltonian (Colored a) J) (hK : ColorHeatLinked a D K)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G) (hL : HeatRegular L)
    (hTilt : TiltedForm K L M.A G (Thermal.Slab.delta a.q))
    (t : ℝ) (ht : 0 < t) (f : Colored a) (σ : Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ X ∂Contrib.CMM24.sectorLaw a σ,
      Integrable (fun Y => ((mixedFieldKernel a (field a) t σ X Y).toReal : ℂ) *
        ((colorInclusion a) f σ) Y) (Contrib.CMM24.sectorLaw a σ) ∧
      ((colorInclusion a) (heat L t f) σ) X =
        ∫ Y, ((mixedFieldKernel a (field a) t σ X Y).toReal : ℂ) *
          ((colorInclusion a) f σ) Y ∂Contrib.CMM24.sectorLaw a σ := by
  classical
  have hex := fun τ => weighted_sector_family a (field a) D hD τ
    (henergy hFK a ha (field a) hW τ)
  choose P hP hp using hex
  have hrep := fun τ u hu => weighted_sector_represents a ha (field a) hW τ
    (P τ) (hp τ) u hu
  have hsum := energy_directSum (fun τ => formDomain (D.K τ))
    (fun τ => sectorValue a (field a) D τ) P (energyBound a) hP
  have hinv := directSum_preserves_symmetric WeightedKernelCovarianceStatement_holds
    a ha (field a) hW P (fun τ => (hP τ).1) hrep
  have hact := (energy_identifies_heat _ _ _ (energyBound a) (energyBound_nonneg a)
    hsum (colorInclusion a) hinv L hL
    (fun v => linked_domain a D K L hK M G hTilt v)
    (fun v hv => linked_value a ha D K L hK M hM G hG hTilt v hv) t ht).2 f
  have heq : (colorInclusion a) (heat L t f) σ = P σ t ((colorInclusion a) f σ) :=
    congrArg (fun v : ColoredLabelled a.geometry => v σ) hact
  rw [heq]
  exact (hrep σ t ht).2 ((colorInclusion a) f σ)

theorem NativeTiltedHeatActionStatement_of_residuals
    (henergy : WeightedSectorEnergyTransportStatement) :
    Contrib.CMM24.NativeTiltedHeatActionStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL hTilt f σ
  exact tilted_heat_action_of_sector_energy henergy hFK a ha hW M hM D hD K L hK
    G hG hL hTilt (Contrib.CMM24.halfTime a) (CMM24.halfTime_pos a ha) f σ

end SFLean.Full.W.RESID313
