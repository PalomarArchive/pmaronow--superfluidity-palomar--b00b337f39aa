module

public import SFLean.W.HFKA02.Support
public import SFLean.W.HFKA02.WeakDerivative
public import OAI.Analysis.HardSphere.Operators.SemigroupLaplaceCommute

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.HFKA02

open BHYP HFKA SFLean.Full.Operators SFLean.Full.W.HFKA02

/-- Kernel realization and elementary semigroup laws, with no form-energy conclusion. -/
def KernelSemigroup (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι))
    (P : ℝ → Space ι G →L[ℂ] Space ι G) : Prop :=
  (∀ t (ht : 0 < t) (f g : Space ι G),
    Integrable (kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩) f g)
        ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
    inner ℂ g (P t f) = ∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι))) ∧
  P 0 = 1 ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
  (∀ f, Continuous (fun t : ℝ => P (max 0 t) f)) ∧
  (∀ t, IsSelfAdjoint (P t)) ∧
  (∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ ‖f‖)

def KernelSemigroupExistenceStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∃ P : ℝ → Space ι G →L[ℂ] Space ι G, KernelSemigroup ι G P

/-- The endpoint-isometry comparison; it does not identify a boundary form. -/
def FreeIncrementComparisonStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∀ P : ℝ → Space ι G →L[ℂ] Space ι G, KernelSemigroup ι G P →
    ∀ t : ℝ, 0 < t → ∀ g : Space ι G,
      freeIncrementEnergy ι t (g : EuclideanL2 ι) ≤
        ENNReal.ofReal (4 * (‖g‖^2 - (inner ℂ g (P t g)).re))

def extendedLaplace {ι : Type} [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι))
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (f : EuclideanL2 ι) : EuclideanL2 ι :=
  (OAI.HardSphere.semigroupLaplace (E := Space ι G) P (projectInput G f) : EuclideanL2 ι)

/-- Strong convergence in the common ambient space for the fixed inner domains. -/
def InnerLaplaceConvergenceStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∀ (P : ℝ → Space ι G →L[ℂ] Space ι G), KernelSemigroup ι G P →
    ∀ (Pₙ : ∀ n, ℝ → Space ι (innerDomain G n) →L[ℂ] Space ι (innerDomain G n)),
    (∀ n, KernelSemigroup ι (innerDomain G n) (Pₙ n)) → ∀ f : Space ι G,
      Tendsto (fun n => extendedLaplace (innerDomain G n) (Pₙ n) f) atTop
        (𝓝 (OAI.HardSphere.semigroupLaplace (E := Space ι G) P f : EuclideanL2 ι))

/-- The generator is tested only against compact smooth jets. -/
def SmoothWeakGeneratorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∀ P : ℝ → Space ι G →L[ℂ] Space ι G, KernelSemigroup ι G P →
    ∀ v : formSubmodule G, (v : Jet ι) ∈ euclideanSmoothJets ι G →
    ∀ u : formSubmodule G,
      Tendsto (fun n => inner ℂ
        (((bufferTime n)⁻¹ : ℂ) • (formEmbedding G v - P (bufferTime n) (formEmbedding G v)))
        (formEmbedding G u)) atTop (𝓝 (kineticPair (v : Jet ι) (u : Jet ι)))

/-- Forward energy control and its exact derivative for an injective Hilbert embedding.
This node has no path law, spatial domain, kernel or boundary condition. -/
def AbstractHeatEnergyStatement : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F), Function.Injective A → ‖A‖ ≤ 1 → DenseRange A → ∀ u : E,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖A u‖^2 - (inner ℂ (A u)
          (SFLean.Full.W.CC01.CFK.abstractHeat (A.comp A.adjoint) t (A u))).re ≤ C*t) ∧
      Tendsto (fun t : ℝ => t⁻¹ * (‖A u‖^2 - (inner ℂ (A u)
        (SFLean.Full.W.CC01.CFK.abstractHeat (A.comp A.adjoint) t (A u))).re))
        (𝓝[>] 0) (𝓝 (‖u‖^2 - ‖A u‖^2))

end SFLean.Full.Contrib.HFKA02
