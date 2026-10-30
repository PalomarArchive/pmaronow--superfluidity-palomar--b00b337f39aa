module

public import SFLean.W.WSFK.Kernel
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.KernelFiniteness
public import SFLean.W.UFK.Port.W_WSFK_Coordinates

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.WSFK


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology Classical

open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem P_W_WSFK_colorPathKernel_ne_top (_h : SFLean.Full.Contrib.UFK.BasisStatement)
    {N C : ℕ} {L : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Length} (B : _root_.SFLean.Full.Thermal.Sandwich.ColorGeometry (_root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Torus L) N C)
    (hgeometry : _root_.SFLean.Full.Fix2.SAND.GeometricRealization B (_root_.SFLean.Full.Contrib.SUPT.torusCharts L))
    (σ : _root_.SFLean.Full.Thermal.Sandwich.Assignment N C) (V : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Configuration N L → ℝ) (hV : _root_.Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Duration) (X Y : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Configuration N L) :
    _root_.SFLean.Full.Contrib.SUPT.colorPathKernel L B σ V t X Y ≠ ⊤ := by
  exact colorPathKernel_finite B hgeometry σ V hV M hM t X Y


theorem P_W_WSFK_periodicKernel_eq_colorPathKernel (h : SFLean.Full.Contrib.UFK.BasisStatement)
    {N C : ℕ} {L : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Length} (B : _root_.SFLean.Full.Thermal.Sandwich.ColorGeometry (_root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Torus L) N C)
    (hgeometry : _root_.SFLean.Full.Fix2.SAND.GeometricRealization B (_root_.SFLean.Full.Contrib.SUPT.torusCharts L))
    (σ : _root_.SFLean.Full.Thermal.Sandwich.Assignment N C) (V : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Configuration N L → ℝ) (hV : _root_.Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Duration) (X Y : _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Configuration N L) :
    _root_.SFLean.Full.Contrib.BHYP.periodicKernel (_root_.SFLean.Full.Challenge.V2.Stiffness.Paths.Direction N) L (_root_.SFLean.Full.W.WSFK.flatRates σ) (_root_.SFLean.Full.W.WSFK.flatAllowed B σ)
      (_root_.SFLean.Full.W.WSFK.flatPotential B σ V) t (_root_.SFLean.Full.W.WSFK.flatten N L X) (_root_.SFLean.Full.W.WSFK.flatten N L Y) =
      ((_root_.SFLean.Full.Contrib.SUPT.colorPathKernel L B σ V t X Y).toReal : ℂ) := by
  rw [_root_.SFLean.Full.Contrib.BHYP.periodicKernel, _root_.SFLean.Full.W.WSFK.periodicMass_eq_colorPathKernel B hgeometry σ V hV M hM,
    _root_.ite_eq_right (SFLean.Full.W.UFK.P_W_WSFK_colorPathKernel_ne_top h B hgeometry σ V hV M hM t X Y)]

end SFLean.Full.W.UFK
