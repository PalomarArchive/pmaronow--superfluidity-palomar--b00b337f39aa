module

public import SFLean.W.HFKA02.Support
public import SFLean.Full.Contrib.HFKA.Geometry
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK23

open SFLean.Full.Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι]

abbrev BrownianSample := Euclidean ι × (ι → Defs.Paths.Noise)

def brownianSampleLaw : Measure (BrownianSample ι) :=
  (euclideanLaw ι).prod (bridgeNoiseLaw ι)

def endpointNoise (ω : ι → Defs.Paths.Noise) : Euclidean ι :=
  WithLp.toLp 2 (fun i => Defs.Paths.wienerPath (ω i) Defs.Paths.oneTime)

def brownianEndpoint (t : ℝ) (p : BrownianSample ι) : Euclidean ι :=
  p.1 + Real.sqrt (2 * t) • endpointNoise ι p.2

def brownianMotion (t : ℝ) (p : BrownianSample ι) : C(Defs.Paths.Time, Euclidean ι) :=
  ⟨fun s => p.1 + Real.sqrt (2 * t) •
    WithLp.toLp 2 (fun i => Defs.Paths.wienerPath (p.2 i) s), by
      fun_prop⟩

def brownianSurvival (G : Set (Euclidean ι)) (t : ℝ) : Set (BrownianSample ι) :=
  {p | ∀ s, brownianMotion ι t p s ∈ G}

/-- Disintegration of the literal killed bridge kernel against free Brownian motion.
The equality is the endpoint/bridge Gaussian disintegration, for arbitrary finite
coordinate types and open killing sets. -/
def KilledKernelBrownianPairingStatement : Prop :=
  ∀ (G : Set (Euclidean ι)), IsOpen G → ∀ t : ℝ, (ht : 0 < t) →
    ∀ (g : SFLean.Full.W.HFKA02.Space ι G),
      ∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩)
        (g : EuclideanL2 ι) (g : EuclideanL2 ι) z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) =
      ∫ p : BrownianSample ι,
        star ((g : EuclideanL2 ι) p.1) *
          (brownianSurvival ι G t).indicator
            (fun q => (g : EuclideanL2 ι) (brownianEndpoint ι t q)) p
        ∂brownianSampleLaw ι

end SFLean.Full.Contrib.UFK23
