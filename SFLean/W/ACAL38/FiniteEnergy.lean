module

public import SFLean.Full.Contrib.ACAL38.TraceBounds
public import SFLean.W.ACAL38.MultiplierEnergy

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL38

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL38

theorem finiteKinetic_of_multiplier_trace
    (hmul : MultiplierKernelTraceBoundStatement)
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {j : ℕ} {ρ σ : State g j}
    (hρ : stateValid r univ ρ) (hkρ : finiteKinetic ρ) (hσ : stateValid r univ σ)
    {G : Config j → ℝ} (hG : multiplierValid g j G) {Z : ℝ} (hZ : 0 < Z)
    (hkernel : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = (Real.exp (G X) : ℂ) * stateKernel ρ X Y *
        (Real.exp (G Y) : ℂ) / (Z : ℂ)) :
    finiteKinetic σ := by
  exact finiteKinetic_of_finset_bound hσ.1
    (hmul g hg r j ρ σ hρ hσ G hG (expOnJet_energy_summable hρ hkρ hG) Z hZ hkernel)

theorem finiteKinetic_companion_of_sandwich_trace
    (hsand : HalfKernelSandwichTraceBoundStatement)
    {p : Parameters} {d : ThermalData p.geometry}
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hhalf : SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d)
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    (hZ : 0 < tiltMoment p d G) {τ : State p.geometry p.N}
    (hτ : stateValid (radius p) univ τ) (hc : companionRelation p d G τ) :
    finiteKinetic τ := by
  have hzero : boundedField (fun _ : Point => 0) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hρ := hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hzero
  obtain ⟨A, B, hB, hBB, hA, hkernel⟩ := hhalf
  obtain ⟨M, hM⟩ := hG.2.2.2
  obtain ⟨L, hL⟩ := hG.2.2.1
  exact finiteKinetic_of_finset_bound hτ.1
    (hsand p.geometry hp.1 (radius p) p.N (gibbs p d p.N (fun _ => 0)) τ
      hρ.2.1 hρ.2.2.1 hτ A B hB hBB hA hkernel G M (tiltMoment p d G)
      hL.continuous.measurable (fun X => (le_abs_self _).trans (hM X)) hZ hc)

theorem TiltFiniteEnergyStatement_of_residuals
    (hmul : MultiplierKernelTraceBoundStatement)
    (hsand : HalfKernelSandwichTraceBoundStatement) :
    SFLean.Full.Contrib.ACAL.TiltFiniteEnergyStatement := by
  intro hke p d hp hd hhalf G hG _hi hZ σ τ hσ hτ ht hc
  have hzero : boundedField (fun _ : Point => 0) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hρ := hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hzero
  have hkσ := finiteKinetic_of_multiplier_trace hmul hp.1 hρ.2.1 hρ.2.2.1 hσ hG hZ ht
  have hkτ := finiteKinetic_companion_of_sandwich_trace hsand hp hd hhalf hG hZ hτ hc
  obtain ⟨hGσ, hgradσ⟩ := multiplier_integrable hσ hG
  exact ⟨hkσ, finiteEntropy_of_finiteKinetic hke hp.1 hσ hkσ,
    hkτ, finiteEntropy_of_finiteKinetic hke hp.1 hτ hkτ, hGσ, hgradσ⟩

end SFLean.Full.W.ACAL38
