module

public import SFLean.Full.Contrib.CMM.OperatorLeaves
public import SFLean.W.SDX005.Normalization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.Contrib.CMM20

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3)

def coordinateDerivative (a : Application) (x : R3) (j : Fin 3) : ℝ :=
  fderiv ℝ (Thermal.Slab.colorNormalization a.constants a.q
    a.event a.lam a.sites a.nstar) x (EuclideanSpace.basisFun (Fin 3) ℝ j)

def DerivativeBound (a : Application) : Prop :=
  ∀ σ (p : Fin a.q.N × Fin 3),
    MemLp (fun X => (coordinateDerivative a (X p.1) p.2 : ℂ)) ∞
      (a.geometry.law.restrict (colorAllowed a.geometry σ))

def derivativeMultiplier (a : Application) (hb : DerivativeBound a)
    (σ : Assignment a.q.N (a.nstar + 1)) (p : Fin a.q.N × Fin 3) :
    SectorSpace a.geometry σ →L[ℂ] SectorSpace a.geometry σ :=
  SFLean.Full.W.SDX005.l2Multiplier _ _ (hb σ p)

def jetMultiplier (a : Application) (hb : DerivativeBound a)
    (A : ∀ σ, SectorSpace a.geometry σ →L[ℂ] SectorSpace a.geometry σ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ) :
    SectorJet (d := 3) a.geometry σ →L[ℂ]
      SectorJet (d := 3) a.geometry σ :=
  let P : Option (Fin a.q.N × Fin 3) →
      (SectorJet (d := 3) a.geometry σ →L[ℂ] SectorSpace a.geometry σ) :=
    PiLp.proj 2 _
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option (Fin a.q.N × Fin 3) => SectorSpace a.geometry σ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => match p with
      | none => (multiplier (A σ) t).comp (P none)
      | some j => (multiplier (A σ) t).comp
        (P (some j) + (t : ℂ) • ((derivativeMultiplier a hb σ j).comp (P none))))

end SFLean.Full.Contrib.CMM20
