module

public import SFLean.W.AMM20.Multipliers
public import SFLean.W.SDX001.ProductRule

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.AMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM20
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

theorem jetMultiplier_gradient_coe (a : Application) (ha : a.Valid)
    (hb : DerivativeBound a) (σ : Assignment a.q.N (a.nstar + 1))
    (t : ℝ) (z : SectorJet (d := 3) a.pathJob.geometry σ) (p : Fin a.q.N × Fin 3) :
    ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
      jetMultiplier a hb (sectorLog a ha) σ t z (some p) X =
        (Real.exp (t * totalColorLog a.pathJob.geometry X) : ℂ) *
          (z (some p) X + (t * coordinateDerivative a (X p.1) p.2 : ℝ) * z none X) := by
  change ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
    multiplier (sectorLog a ha σ) t
      (z (some p) + (t : ℂ) • derivativeMultiplier a hb σ p (z none)) X = _
  let F := derivativeMultiplier a hb σ p (z none)
  filter_upwards [sectorExponential_formula a ha σ t (z (some p) + (t : ℂ) • F),
    Lp.coeFn_add (z (some p)) ((t : ℂ) • F), Lp.coeFn_smul (t : ℂ) F,
    SDX005.l2Multiplier_formula _ _ (hb σ p) (z none)] with X he hadd hsmul hd
  change multiplier (sectorLog a ha σ) t (z (some p) + (t : ℂ) • F) X = _
  rw [he, hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  change _ * (z (some p) X + (t : ℂ) * F X) = _
  change F X = _ at hd
  rw [hd, Complex.ofReal_mul]
  ring

theorem chainRule_of_nativeCore
    (hinj : NativeCoreInjectivityStatement) (hcore : NativeCoreStabilityStatement)
    (a : Application) (ha : a.Valid)
    (D : SectorData (d := 3) a.pathJob.geometry)
    (grad : ∀ σ, SectorSpace a.pathJob.geometry σ →
      (Fin a.q.N × Fin 3) → SectorSpace a.pathJob.geometry σ)
    (hid : SectorHamiltonianIdentificationStatement a.pathJob.geometry 3
      (sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob)) D.K grad) :
    SectorMultiplierChainRuleStatement a.pathJob.geometry D.K (sectorLog a ha)
      grad (coordinateDerivative a) := by
  intro σ t f hf
  let hb := coordinateDerivative_memLp a ha
  let z := assembledJet a.pathJob.geometry σ f (grad σ f)
  let T := jetMultiplier a hb (sectorLog a ha) σ t
  have hz : z ∈ closure (sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob) σ) :=
    (hid σ).2.1 f hf
  have hTz : T z ∈ closure
      (sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob) σ) :=
    closure_minimal (hcore a ha hb _ (sectorLog_formula a ha) σ t)
      (isClosed_closure.preimage T.continuous) hz
  have hdomain : multiplier (sectorLog a ha σ) t f ∈ formDomain (D.K σ) :=
    ((hid σ).1 _).mpr ⟨T z, hTz, rfl⟩
  refine ⟨hdomain, ?_⟩
  have hselected := (hid σ).2.1 _ hdomain
  have heq : assembledJet a.pathJob.geometry σ (multiplier (sectorLog a ha σ) t f)
      (grad σ (multiplier (sectorLog a ha σ) t f)) = T z :=
    hinj a ha σ hselected hTz rfl
  intro i j
  have hegrad : grad σ (multiplier (sectorLog a ha σ) t f) (i,j) = T z (some (i,j)) :=
    congrArg (fun w : SectorJet (d := 3) a.pathJob.geometry σ => w (some (i,j))) heq
  filter_upwards [jetMultiplier_gradient_coe a ha hb σ t z (i,j)] with X hX
  exact (congrArg (fun u : SectorSpace a.pathJob.geometry σ => u X) hegrad).trans hX

theorem sectorProductRule_of_nativeCore
    (hinj : NativeCoreInjectivityStatement) (hcore : NativeCoreStabilityStatement)
    (a : Application) (ha : a.Valid)
    (D : SectorData (d := 3) a.pathJob.geometry)
    (hD : PathDirichletLinked a.pathJob D.K) :
    ∀ σ, MultiplierProductRule (D.K σ) (sectorLog a ha σ) (sectorGradient a ha σ) := by
  obtain ⟨grad, hid⟩ := hD.2
  exact SDX001.SectorProductRuleFromGradientsStatement_holds a.pathJob.geometry 3
    (sectorSmoothCore a.pathJob.geometry (pathCharts a.pathJob)) D.K
    (sectorLog a ha) (sectorGradient a ha) grad (coordinateDerivative a)
    (by norm_num) hid (sectorExponential_formula a ha) (sectorGradient_formula a ha)
    (chainRule_of_nativeCore hinj hcore a ha D grad hid)

end SFLean.Full.W.AMM20
