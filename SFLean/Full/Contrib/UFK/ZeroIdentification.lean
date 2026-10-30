module

public import SFLean.Full.Contrib.UFK.EuclideanZeroLeaves
public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK
open BHYP HFKA

/-- The free coefficient is kept on the ambient named Euclidean law. -/
def freeGeneratorCoefficient {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (v u : W.HFKA02.formSubmodule G) (n : ℕ) : ℂ :=
  ((bufferTime n)⁻¹ : ℂ) *
    (inner ℂ (Operators.scalar (v : W.HFKA02.Jet ι)) (Operators.scalar (u : W.HFKA02.Jet ι)) -
      star (∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) univ (fun _ => 0)
          ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩)
        (Operators.scalar (v : W.HFKA02.Jet ι)) (Operators.scalar (u : W.HFKA02.Jet ι)) z
          ∂((euclideanLaw ι).prod (euclideanLaw ι))))

def EuclideanFreeGeneratorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∀ v : W.HFKA02.formSubmodule G, (v : W.HFKA02.Jet ι) ∈ euclideanSmoothJets ι G →
    ∀ u : W.HFKA02.formSubmodule G,
      (∀ n, Integrable (kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) univ (fun _ => 0)
          ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩)
        (Operators.scalar (v : W.HFKA02.Jet ι)) (Operators.scalar (u : W.HFKA02.Jet ι))) ((euclideanLaw ι).prod (euclideanLaw ι))) ∧
      Tendsto (freeGeneratorCoefficient G v u) atTop
        (𝓝 (Operators.kineticPair (v : W.HFKA02.Jet ι) (u : W.HFKA02.Jet ι)))

def EuclideanExitGeneratorErrorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∀ P : ℝ → W.HFKA02.Space ι G →L[ℂ] W.HFKA02.Space ι G,
    HFKA02.KernelSemigroup ι G P →
    ∀ v : W.HFKA02.formSubmodule G, (v : W.HFKA02.Jet ι) ∈ euclideanSmoothJets ι G →
    ∀ u : W.HFKA02.formSubmodule G,
      Tendsto (fun n => inner ℂ
        (((bufferTime n)⁻¹ : ℂ) •
          (W.HFKA02.formEmbedding G v - P (bufferTime n) (W.HFKA02.formEmbedding G v)))
        (W.HFKA02.formEmbedding G u) - freeGeneratorCoefficient G v u n)
        atTop (𝓝 0)

def PeriodicLaplaceLiftStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (_hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)), IsOpen G →
    ∀ P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G),
    HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) P → HFKA05.HeatEvolutionStatement P 0 →
    ∀ f, ∃ u : W.HFKA06.weightedCore ι L κ G,
      W.HFKA06.formEmbedding ι L κ G u = OAI.HardSphere.semigroupLaplace P f

def PeriodicLaplaceWeakStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (_hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)), IsOpen G →
    ∀ P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G),
    HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) P → HFKA05.HeatEvolutionStatement P 0 →
    ∀ f (u : W.HFKA06.weightedCore ι L κ G),
      W.HFKA06.formEmbedding ι L κ G u = OAI.HardSphere.semigroupLaplace P f →
      ∀ v : W.HFKA06.weightedCore ι L κ G,
        inner ℂ v u = inner ℂ (W.HFKA06.formEmbedding ι L κ G v) f

end SFLean.Full.Contrib.UFK
