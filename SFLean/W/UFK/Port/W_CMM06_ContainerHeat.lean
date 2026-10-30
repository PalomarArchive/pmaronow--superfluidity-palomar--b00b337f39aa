module

public import SFLean.W.CMM06.ContainerHeat
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CMM06.Container


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

open SFLean.Full.Contrib.CMM
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.W.F2OP008 (assembleConfiguration)

theorem P_W_CMM06_Container_basis_kernel_action (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (a : _root_.SFLean.Full.Contrib.CMM.Application) (U : _root_.Set _root_.SFLean.Full.Defs.Paths.R3) (ha : (_root_.SFLean.Full.W.CMM06.containerJob a U).Valid)
    (t : ℝ) (ht : 0 < t) (j : ℕ) :
    ∀ᵐ X ∂(_root_.SFLean.Full.W.CMM06.containerJob a U).law,
      (∫ Y, (_root_.SFLean.Full.W.CMM06.Container.originalKernel a U t X Y : ℂ) *
        (_root_.SFLean.Full.Contrib.CMM.originalInclusion (_root_.SFLean.Full.W.CMM06.containerJob a U) ((_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).basis j)) Y
          ∂(_root_.SFLean.Full.W.CMM06.containerJob a U).law) =
        (_root_.Real.exp (-t * (_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).energy j) : ℂ) *
          (_root_.SFLean.Full.Contrib.CMM.originalInclusion (_root_.SFLean.Full.W.CMM06.containerJob a U) ((_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).basis j)) X := by
  let f := _root_.SFLean.Full.Contrib.CMM.originalInclusion (_root_.SFLean.Full.W.CMM06.containerJob a U) ((_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).basis j)
  have hB : _root_.SFLean.Full.W.CMM06.Container.labelledEmbedding a U ha f = _root_.SFLean.Full.Operators.scalar
      (_root_.SFLean.Full.Operators.spectralJets
        (_root_.SFLean.Full.Operators.containerFormDomain a.q.N U (_root_.SFLean.Full.Thermal.Slab.radius (_root_.SFLean.Full.W.CMM06.containerJob a U).q))
        _root_.SFLean.Full.Operators.kinetic _root_.SFLean.Full.Operators.kineticPair j) := by
    change _root_.SFLean.Full.W.CMM06.Container.carrierEmbedding a U ha ((_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).basis j) = _
    rw [_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian_basis, _root_.SFLean.Full.W.CMM06.Container.containerBasis_coe]
  have hq := _root_.SFLean.Full.W.CC01.CDT.eigenfunctions_of_heatKernel
    (SFLean.Full.W.UFK.containerHeatKernel_from_basis hFK)
      a.q.N ha.2.1.2.1 U (_root_.SFLean.Full.Thermal.Slab.radius (_root_.SFLean.Full.W.CMM06.containerJob a U).q) ha.2.1.1.1 ha.2.1.1.2.1
      (_root_.SFLean.Full.W.CMM06.radius_pos _ ha) (_root_.SFLean.Full.W.CMM06.Container.application_allowed_nonempty a U ha) t ht j
  rw [← hB] at hq
  filter_upwards [_root_.MeasureTheory.ae_restrict_of_ae ((_root_.SFLean.Full.W.CMM06.Container.project_preserving a.q.N).quasiMeasurePreserving.ae hq),
    _root_.SFLean.Full.W.CMM06.Container.labelledEmbedding_project a U ha f] with X hX hfX
  rw [_root_.SFLean.Full.W.CMM06.Container.integral_project a U ha t ht f X, hfX] at hX
  exact hX

theorem P_W_CMM06_Container_originalHeatLinked (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (a : _root_.SFLean.Full.Contrib.CMM.Application) (U : _root_.Set _root_.SFLean.Full.Defs.Paths.R3) (ha : (_root_.SFLean.Full.W.CMM06.containerJob a U).Valid) :
    _root_.SFLean.Full.Contrib.CMM.OriginalHeatLinked (_root_.SFLean.Full.W.CMM06.containerJob a U) (_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha) := by
  refine ⟨_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian_regular a U ha, fun t ht => ?_⟩
  letI := _root_.SFLean.Full.W.CMM06.Container.originalLaw_finite a U ha
  let C := (_root_.SFLean.Full.Defs.Paths.endpointWeight a.q.N ⟨t, ht⟩ 0 0).toReal
  have hm := _root_.SFLean.Full.W.CMM06.Container.originalKernel_measurable a U ha t
  have hb := _root_.SFLean.Full.W.CMM06.Container.originalKernel_bounded a U t ht
  change _root_.SFLean.Full.Thermal.Sandwich.RealKernelRepresents (_root_.SFLean.Full.W.CMM06.containerJob a U).law
    ((_root_.SFLean.Full.Contrib.AMM.originalSymmetric (_root_.SFLean.Full.W.CMM06.containerJob a U)).subtypeL.comp
      ((_root_.SFLean.Full.Thermal.Sandwich.heat (_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha) t).comp
        (_root_.SFLean.Full.Contrib.AMM.originalSymmetric (_root_.SFLean.Full.W.CMM06.containerJob a U)).subtypeL.adjoint))
    (_root_.SFLean.Full.W.CMM06.Container.originalKernel a U t)
  apply _root_.SFLean.Full.W.CMM06.kernelRepresents_of_basis (_root_.SFLean.Full.W.CMM06.containerJob a U).law (_root_.SFLean.Full.W.CMM06.Container.originalKernel a U t) hm C hb
    (_root_.SFLean.Full.Contrib.AMM.originalSymmetric (_root_.SFLean.Full.W.CMM06.containerJob a U)) (_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha)
    (_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian_regular a U ha) t ht (_root_.SFLean.Full.W.CMM06.Container.originalKernel_symmetric a U ha t)
    (_root_.SFLean.Full.W.CMM06.Container.kernelAction_mem a U ha t ht)
  intro j
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [_root_.SFLean.Full.W.CMM06.kernelAction_coe (_root_.SFLean.Full.W.CMM06.containerJob a U).law (_root_.SFLean.Full.W.CMM06.Container.originalKernel a U t) hm C hb
      ((_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).basis j : _root_.SFLean.Full.Thermal.Sandwich.OriginalLabelled (_root_.SFLean.Full.W.CMM06.containerJob a U).geometry),
    SFLean.Full.W.UFK.P_W_CMM06_Container_basis_kernel_action hFK a U ha t ht j,
    _root_.MeasureTheory.Lp.coeFn_smul (_root_.Real.exp (-t * (_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).energy j) : ℂ)
      ((_root_.SFLean.Full.W.CMM06.Container.originalHamiltonian a U ha).basis j : _root_.SFLean.Full.Thermal.Sandwich.OriginalLabelled (_root_.SFLean.Full.W.CMM06.containerJob a U).geometry)]
    with X h₀ h₁ h₂
  exact h₀.trans (h₁.trans h₂.symm)

end SFLean.Full.W.UFK
