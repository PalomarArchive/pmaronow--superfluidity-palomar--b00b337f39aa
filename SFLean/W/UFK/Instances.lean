module

public import SFLean.Full.Contrib.UFK.Minimal
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.AbstractEnergy
public import SFLean.W.UFK.EuclideanZeroEvolution
public import SFLean.W.UFK.ZeroIdentification
public import SFLean.W.UFK.Potential
public import SFLean.W.HFKA01.GraphLift
public import SFLean.W.HFKA04.Diagonal
public import SFLean.W.HFKA06.Assembly
public import SFLean.W.HFKA.PeriodicMass
public import SFLean.W.HFKA05.Constant

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA

theorem periodicStatement_of_energy (h : PeriodicEnergyStatement) : PeriodicStatement := by
  intro N L κ hκ G hG V hV M hM hb
  exact ⟨HFKA.PeriodicMassFinitenessStatement_holds (Operators.Direction N) L κ
    (rates13_pos hκ) G hG V hV M hM hb, h N L κ hκ G hG V hV M hM hb⟩

theorem scaledDomain_bounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι))
    (hb : Bornology.IsBounded G) : Bornology.IsBounded (scaledDomain κ G) := by
  have h := (HFKA04.scaleEquiv κ hκ).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  change Bornology.IsBounded ((HFKA04.scaleEquiv κ hκ).symm '' G) at h
  apply h.subset
  intro x hx
  exact ⟨HFKA04.scaleEquiv κ hκ x, hx, (HFKA04.scaleEquiv κ hκ).symm_apply_apply x⟩

theorem euclideanZero_of_bounded_base (h : EuclideanBoundedZeroStatement)
    {ι : Type} [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G) :
    euclideanZeroEnergy ι κ G :=
  HFKA04.EuclideanDiagonalTransportStatement_holds ι κ hκ G hG
    (h ι (scaledDomain κ G) (HFKA.scaledDomain_open κ hG) (scaledDomain_bounded κ hκ G hb))

theorem EuclideanStatement_of_steps (hzero : EuclideanBoundedZeroStatement)
    (hpotential : EuclideanPotentialPerturbationStatement) : EuclideanStatement := by
  intro N κ hκ G hG hb V hV M hM hbound
  exact hpotential (Operators.Direction N) κ (rates13_pos hκ) G hG
    (euclideanZero_of_bounded_base hzero κ (rates13_pos hκ) G hG hb) V hV M hM hbound

theorem PeriodicEnergyStatement_of_steps (hzero : PeriodicZeroStatement)
    (hpotential : PeriodicPotentialPerturbationStatement) : PeriodicEnergyStatement := by
  intro N L κ hκ G hG V hV M hM hb
  exact hpotential (Operators.Direction N) L κ (rates13_pos hκ) G hG
    (hzero (Operators.Direction N) L κ (rates13_pos hκ) G hG) V hV M hM hb

theorem EuclideanBoundedZeroStatement_of_leaves
    (hp : EuclideanZeroPairingStatement) (ha : EuclideanZeroCompositionStatement)
    (hc : EuclideanZeroContinuityStatement) (hs : EuclideanZeroSymmetryStatement)
    (hn : EuclideanZeroGrowthStatement)
    (hcmp : Contrib.HFKA02.FreeIncrementComparisonStatement)
    (hconv : Contrib.HFKA02.InnerLaplaceConvergenceStatement)
    (hf : EuclideanFreeGeneratorStatement) (he : EuclideanExitGeneratorErrorStatement) :
    EuclideanBoundedZeroStatement := by
  intro ι _ _ G hG hb
  exact HFKA02.BoundedZeroFromFreeGraphStatement_of_residuals
    (EuclideanZero_of_leaves hp ha hc hs hn) hcmp hconv
    (SmoothWeakGeneratorStatement_of_leaves hf he) AbstractHeatEnergyStatement_holds
    ι G hG hb (HFKA01.EuclideanFreeGaussianGraphStatement_holds ι)

theorem PeriodicZeroStatement_of_leaves
    (hp : PeriodicZeroPairingStatement) (ha : PeriodicZeroCompositionStatement)
    (hc : PeriodicZeroContinuityStatement) (hs : PeriodicZeroSymmetryStatement)
    (hn : PeriodicZeroGrowthStatement) (hl : PeriodicLaplaceLiftStatement)
    (hw : PeriodicLaplaceWeakStatement)
    (hcore : Contrib.HFKA06.PeriodicCoreClosabilityStatement) : PeriodicZeroStatement :=
  HFKA06.PeriodicZeroStatement_of_residuals hcore
    (PeriodicHeatKernelIdentityStatement_of_leaves hp ha hc hs hn hl hw)

theorem euclidean_constant_of_zero (h : EuclideanBoundedZeroStatement)
    (N : ℕ) (κ : Operators.Direction N → ℝ) (hκ : Rates13 κ)
    (G : Set (Euclidean (Operators.Direction N))) (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (c M : ℝ) (hcM : |c| ≤ M) :
    KernelEnergyStatement (euclideanLaw (Operators.Direction N))
      (euclideanFormDomain (Operators.Direction N) G)
      (scalarForm (euclideanLaw (Operators.Direction N)) κ (fun _ => c))
      (euclideanKernel (Operators.Direction N) κ G (fun _ => c)) M :=
  HFKA05.euclideanPotentialPerturbation_constant _ κ G
    (euclideanZero_of_bounded_base h κ (rates13_pos hκ) G hG hb) c M hcM

end SFLean.Full.W.UFK
