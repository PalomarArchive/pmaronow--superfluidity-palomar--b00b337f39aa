module

public import SFLean.Full.Contrib.AMM.OperatorLeaves
public import SFLean.W.SDX005.Normalization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.Contrib.AMM20

open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3)

def coordinateDerivative (a : Application) (x : R3) (j : Fin 3) : ℝ :=
  fderiv ℝ (Thermal.Slab.colorNormalization a.k (SUPT.native a.q)
    a.E a.lam (sites a.q a.A) a.nstar) x (EuclideanSpace.basisFun (Fin 3) ℝ j)

def DerivativeBound (a : Application) : Prop :=
  ∀ σ (p : Fin a.q.N × Fin 3),
    MemLp (fun X => (coordinateDerivative a (X p.1) p.2 : ℂ)) ∞
      (a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ))

def derivativeMultiplier (a : Application) (hb : DerivativeBound a)
    (σ : Assignment a.q.N (a.nstar + 1)) (p : Fin a.q.N × Fin 3) :
    SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ :=
  SFLean.Full.W.SDX005.l2Multiplier _ _ (hb σ p)

def jetMultiplier (a : Application) (hb : DerivativeBound a)
    (A : ∀ σ, SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ) :
    SectorJet (d := 3) a.pathJob.geometry σ →L[ℂ]
      SectorJet (d := 3) a.pathJob.geometry σ :=
  let P : Option (Fin a.q.N × Fin 3) →
      (SectorJet (d := 3) a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ) :=
    PiLp.proj 2 _
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option (Fin a.q.N × Fin 3) => SectorSpace a.pathJob.geometry σ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => match p with
      | none => (multiplier (A σ) t).comp (P none)
      | some j => (multiplier (A σ) t).comp
        (P (some j) + (t : ℂ) • ((derivativeMultiplier a hb σ j).comp (P none))))

/-- Uniqueness of the scalar projection on the actual native closed gradient graph. -/
def NativeCoreInjectivityStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ σ,
    Set.InjOn (fun z : SectorJet (d := 3) a.pathJob.geometry σ => z none)
      (closure (sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob) σ))

/-- Approximation of one multiplied native smooth test, including its gradient components. -/
def NativeCoreStabilityStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ hb : DerivativeBound a,
    ∀ A : ∀ σ, SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ,
    (∀ σ f, ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
      A σ f X = (totalColorLog a.pathJob.geometry X : ℂ) * f X) →
    ∀ σ (t : ℝ) z,
      z ∈ sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob) σ →
      jetMultiplier a hb A σ t z ∈
        closure (sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob) σ)

end SFLean.Full.Contrib.AMM20
