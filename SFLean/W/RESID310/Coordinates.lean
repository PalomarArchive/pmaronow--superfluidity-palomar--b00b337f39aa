module

public import SFLean.Full.Contrib.CMM08.Energy
public import SFLean.W.WSFK01.Derivatives
public import SFLean.W.MGX077.NamedLaws
public import SFLean.W.AMM18.NativeInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

def unflatten (N : ℕ) : Contrib.BHYP.Euclidean (Direction N) ≃L[ℝ] Start N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Direction N => ℝ)).trans
    (WSFK01.regroup N)

def flatten (N : ℕ) : Start N ≃L[ℝ] Contrib.BHYP.Euclidean (Direction N) :=
  (unflatten N).symm

def flattenMeasurable (N : ℕ) : Start N ≃ᵐ Contrib.BHYP.Euclidean (Direction N) :=
  (flatten N).toHomeomorph.toMeasurableEquiv

def flatAllowed (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) : Set (Contrib.BHYP.Euclidean (Direction a.q.N)) :=
  unflatten a.q.N ⁻¹' colorAllowed a.geometry σ

theorem native_law (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) :
    a.geometry.law = configurationLebesgue a.q.N := by
  change Thermal.Slab.positionLaw a.q.geometry a.q.N = _
  rw [hgeo]
  rfl

theorem flatten_preserving (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) :
    MeasurePreserving (flatten a.q.N) a.geometry.law
      (Contrib.BHYP.euclideanLaw (Direction a.q.N)) := by
  rw [native_law a U hgeo]
  exact MGX077.startAmbient_preserving a.q.N

theorem unflatten_preserving (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) :
    MeasurePreserving (unflatten a.q.N)
      (Contrib.BHYP.euclideanLaw (Direction a.q.N)) a.geometry.law :=
  MeasurePreserving.symm (flattenMeasurable a.q.N) (flatten_preserving a U hgeo)

theorem flatAllowed_open (a : Contrib.CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) : IsOpen (flatAllowed a σ) :=
  (AMM18.native_colorAllowed_open a ha σ).preimage (unflatten a.q.N).continuous

theorem unflatten_restrict_preserving (a : Contrib.CMM.Application) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    MeasurePreserving (unflatten a.q.N)
      ((Contrib.BHYP.euclideanLaw (Direction a.q.N)).restrict (flatAllowed a σ))
      (Contrib.CMM08.sectorLaw a σ) :=
  (unflatten_preserving a U hgeo).restrict_preimage
    (AMM18.native_colorAllowed_open a ha σ).measurableSet

theorem flatten_restrict_preserving (a : Contrib.CMM.Application) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    MeasurePreserving (flatten a.q.N) (Contrib.CMM08.sectorLaw a σ)
      ((Contrib.BHYP.euclideanLaw (Direction a.q.N)).restrict (flatAllowed a σ)) :=
  MeasurePreserving.symm (flattenMeasurable a.q.N).symm
    (unflatten_restrict_preserving a ha U hgeo σ)

theorem unflatten_basis (N : ℕ) (p : Direction N) :
    unflatten N (EuclideanSpace.basisFun (Direction N) ℝ p) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) := by
  rw [EuclideanSpace.basisFun_apply]
  change WSFK01.regroup N (WithLp.ofLp (EuclideanSpace.single p 1)) = _
  rw [PiLp.ofLp_single]
  exact WSFK01.regroup_single N p

theorem native_smooth (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (f : Start a.q.N → ℂ) :
    ContDiff ℝ ∞ (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) ↔
      ContDiff ℝ ∞ f := by
  simp only [pathCharts, hgeo, Thermal.Slab.canonical]

theorem derivative_flatten (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (f : Start a.q.N → ℂ)
    (hf : ContDiff ℝ ∞ f) (p : Direction a.q.N) (x : Start a.q.N) :
    Contrib.BHYP.euclideanDerivative (Direction a.q.N) (f ∘ unflatten a.q.N)
      p (flatten a.q.N x) = liftedDerivative (pathCharts a) f p x := by
  unfold Contrib.BHYP.euclideanDerivative
  rw [fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (unflatten a.q.N).differentiableAt, (unflatten a.q.N).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show (unflatten a.q.N).toContinuousLinearMap
      (EuclideanSpace.basisFun (Direction a.q.N) ℝ p) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) from
        unflatten_basis a.q.N p]
  simp only [flatten, ContinuousLinearEquiv.apply_symm_apply,
    liftedDerivative, pathCharts, hgeo, Thermal.Slab.canonical, id_eq]

theorem derivative_zero_outside (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (f : Start a.q.N → ℂ)
    (p : Direction a.q.N) (x : Start a.q.N) (hx : x ∉ tsupport f) :
    liftedDerivative (pathCharts a) f p x = 0 := by
  simp only [liftedDerivative, pathCharts, hgeo, Thermal.Slab.canonical, id_eq]
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

end SFLean.Full.W.RESID310
