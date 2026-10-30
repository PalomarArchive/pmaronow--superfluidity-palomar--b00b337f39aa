module

public import SFLean.W.RESID313.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM24_NativeHeat
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID313_Native

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID313


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal BigOperators

open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND

theorem P_W_RESID313_tilted_heat_action_of_sector_energy
    (henergy : SFLean.Full.Contrib.UFK.P_Contrib_RESID313_WeightedSectorEnergyTransportStatement)
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (a : _root_.SFLean.Full.Contrib.CMM.Application) (ha : a.Valid)
    (hW : _root_.SFLean.Full.Thermal.Slab.boundedField a.q.geometry (_root_.SFLean.Full.Contrib.CMM.field a))
    (M : _root_.SFLean.Full.Contrib.CMM.ColorMaps a) (hM : _root_.SFLean.Full.Contrib.CMM.MapsLinked a M)
    (D : _root_.SFLean.Full.Fix2.SAND.SectorData (d := 3) a.geometry) (hD : _root_.SFLean.Full.Fix2.SAND.PathDirichletLinked a D.K)
    {J : Type} (K L : _root_.SFLean.Full.Thermal.Sandwich.Hamiltonian (_root_.SFLean.Full.Contrib.CMM.Colored a) J) (hK : _root_.SFLean.Full.Contrib.CMM.ColorHeatLinked a D K)
    (G : _root_.SFLean.Full.Contrib.CMM.Colored a →L[ℂ] _root_.SFLean.Full.Contrib.CMM.Colored a) (hG : _root_.SFLean.Full.Contrib.CMM.GradientLinked a G) (hL : _root_.SFLean.Full.Thermal.Sandwich.HeatRegular L)
    (hTilt : _root_.SFLean.Full.Thermal.Sandwich.TiltedForm K L M.A G (_root_.SFLean.Full.Thermal.Slab.delta a.q))
    (t : ℝ) (ht : 0 < t) (f : _root_.SFLean.Full.Contrib.CMM.Colored a) (σ : _root_.SFLean.Full.Thermal.Sandwich.Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ X ∂_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ,
      _root_.MeasureTheory.Integrable (fun Y => ((_root_.SFLean.Full.Contrib.CMM.mixedFieldKernel a (_root_.SFLean.Full.Contrib.CMM.field a) t σ X Y).toReal : ℂ) *
        ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) f σ) Y) (_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ) ∧
      ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) (_root_.SFLean.Full.Thermal.Sandwich.heat L t f) σ) X =
        ∫ Y, ((_root_.SFLean.Full.Contrib.CMM.mixedFieldKernel a (_root_.SFLean.Full.Contrib.CMM.field a) t σ X Y).toReal : ℂ) *
          ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) f σ) Y ∂_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ := by
  classical
  have hex := fun τ => _root_.SFLean.Full.W.RESID313.weighted_sector_family a (_root_.SFLean.Full.Contrib.CMM.field a) D hD τ
    (henergy hFK a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW τ)
  choose P hP hp using hex
  have hrep := fun τ u hu => _root_.SFLean.Full.W.RESID313.weighted_sector_represents a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW τ
    (P τ) (hp τ) u hu
  have hsum := _root_.SFLean.Full.W.RESID313.energy_directSum (fun τ => _root_.SFLean.Full.Thermal.Sandwich.formDomain (D.K τ))
    (fun τ => _root_.SFLean.Full.Contrib.RESID313.sectorValue a (_root_.SFLean.Full.Contrib.CMM.field a) D τ) P (_root_.SFLean.Full.Contrib.RESID313.energyBound a) hP
  have hinv := _root_.SFLean.Full.W.RESID313.directSum_preserves_symmetric _root_.SFLean.Full.W.RESID313.WeightedKernelCovarianceStatement_holds
    a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW P (fun τ => (hP τ).1) hrep
  have hact := (_root_.SFLean.Full.W.RESID313.energy_identifies_heat _ _ _ (_root_.SFLean.Full.Contrib.RESID313.energyBound a) (_root_.SFLean.Full.W.RESID313.energyBound_nonneg a)
    hsum (_root_.SFLean.Full.Contrib.CMM.colorInclusion a) hinv L hL
    (fun v => _root_.SFLean.Full.W.RESID313.linked_domain a D K L hK M G hTilt v)
    (fun v hv => _root_.SFLean.Full.W.RESID313.linked_value a ha D K L hK M hM G hG hTilt v hv) t ht).2 f
  have heq : (_root_.SFLean.Full.Contrib.CMM.colorInclusion a) (_root_.SFLean.Full.Thermal.Sandwich.heat L t f) σ = P σ t ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) f σ) :=
    _root_.congrArg (fun v : _root_.SFLean.Full.Thermal.Sandwich.ColoredLabelled a.geometry => v σ) hact
  rw [heq]
  exact (hrep σ t ht).2 ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) f σ)

theorem P_W_RESID313_NativeTiltedHeatActionStatement_of_residuals
    (henergy : SFLean.Full.Contrib.UFK.P_Contrib_RESID313_WeightedSectorEnergyTransportStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM24_NativeTiltedHeatActionStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL hTilt f σ
  exact SFLean.Full.W.UFK.P_W_RESID313_tilted_heat_action_of_sector_energy henergy hFK a ha hW M hM D hD K L hK
    G hG hL hTilt (_root_.SFLean.Full.Contrib.CMM24.halfTime a) (_root_.SFLean.Full.W.CMM24.halfTime_pos a ha) f σ

end SFLean.Full.W.UFK
