module

public import SFLean.W.CMM20.NativeCoreStability
public import SFLean.W.CMM20.Injectivity
public import SFLean.W.SDX001.ProductRule

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM20
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

theorem jetMultiplier_gradient_coe (a : Application) (ha : a.Valid)
    (hb : DerivativeBound a) (σ : Assignment a.q.N (a.nstar + 1))
    (t : ℝ) (z : SectorJet (d := 3) a.geometry σ) (p : Fin a.q.N × Fin 3) :
    ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
      jetMultiplier a hb (sectorLog a ha) σ t z (some p) X =
        (Real.exp (t * totalColorLog a.geometry X) : ℂ) *
          (z (some p) X + (t * coordinateDerivative a (X p.1) p.2 : ℝ) * z none X) := by
  change ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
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

theorem chainRule
    (a : Application) (ha : a.Valid)
    (D : SectorData (d := 3) a.geometry)
    (grad : ∀ σ, SectorSpace a.geometry σ →
      (Fin a.q.N × Fin 3) → SectorSpace a.geometry σ)
    (hid : SectorHamiltonianIdentificationStatement a.geometry 3
      (sectorSmoothCore a.geometry (pathCharts a)) D.K grad) :
    SectorMultiplierChainRuleStatement a.geometry D.K (sectorLog a ha)
      grad (coordinateDerivative a) := by
  intro σ t f hf
  let hb := coordinateDerivative_memLp a ha
  let z := assembledJet a.geometry σ f (grad σ f)
  let T := jetMultiplier a hb (sectorLog a ha) σ t
  have hz : z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ) :=
    (hid σ).2.1 f hf
  have hTz : T z ∈ closure
      (sectorSmoothCore a.geometry (pathCharts a) σ) :=
    closure_minimal (native_core_stability a ha hb _ (sectorLog_formula a ha) σ t)
      (isClosed_closure.preimage T.continuous) hz
  have hdomain : multiplier (sectorLog a ha σ) t f ∈ formDomain (D.K σ) :=
    ((hid σ).1 _).mpr ⟨T z, hTz, rfl⟩
  refine ⟨hdomain, ?_⟩
  have hselected := (hid σ).2.1 _ hdomain
  have heq : assembledJet a.geometry σ (multiplier (sectorLog a ha σ) t f)
      (grad σ (multiplier (sectorLog a ha σ) t f)) = T z :=
    native_core_scalar_injective a ha σ hselected hTz rfl
  intro i j
  have hegrad : grad σ (multiplier (sectorLog a ha σ) t f) (i,j) = T z (some (i,j)) :=
    congrArg (fun w : SectorJet (d := 3) a.geometry σ => w (some (i,j))) heq
  filter_upwards [jetMultiplier_gradient_coe a ha hb σ t z (i,j)] with X hX
  exact (congrArg (fun u : SectorSpace a.geometry σ => u X) hegrad).trans hX

theorem sectorProductRule
    (a : Application) (ha : a.Valid)
    (D : SectorData (d := 3) a.geometry)
    (hD : PathDirichletLinked a D.K) :
    ∀ σ, MultiplierProductRule (D.K σ) (sectorLog a ha σ) (sectorGradient a ha σ) := by
  obtain ⟨grad, hid⟩ := hD.2
  exact SDX001.SectorProductRuleFromGradientsStatement_holds a.geometry 3
    (sectorSmoothCore a.geometry (pathCharts a)) D.K
    (sectorLog a ha) (sectorGradient a ha) grad (coordinateDerivative a)
    (by norm_num) hid (sectorExponential_formula a ha) (sectorGradient_formula a ha)
    (chainRule a ha D grad hid)

end SFLean.Full.W.CMM20
