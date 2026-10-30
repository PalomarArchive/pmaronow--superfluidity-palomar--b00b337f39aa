module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves
public import SFLean.W.HFKA05.PathSeries

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK16S
open BHYP HFKA05

def firstMomentKernel (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) : ℂ :=
  (gaussianDensity ι κ t x y * ∫ ω,
    W.HFKA05.pathMomentTerm G V t 1 (bridgePoint ι κ t x y ω)
      ∂bridgeNoiseLaw ι : ℝ)

def taylorRemainderKernel (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) : ℂ :=
  euclideanKernel ι κ G V t x y - euclideanKernel ι κ G (fun _ => 0) t x y -
    firstMomentKernel ι κ G V t x y

/-- Identification of the linear path moment. Only the zero evolution occurs. -/
def EuclideanLinearBridgeMomentStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |V x| ≤ M)
    (P₀ : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G)),
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G (fun _ => 0)) P₀ → HeatEvolutionStatement P₀ 0 →
    let B := W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hb
      (euclideanFormDomain ι G)
    ∀ (f g : Operators.physicalSpace (euclideanFormDomain ι G)) (t : ℝ) (ht : 0 < t),
      Integrable (kernelPair (euclideanLaw ι) (firstMomentKernel ι κ G V ⟨t, ht⟩)
        g f) ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
      (∫ z, kernelPair (euclideanLaw ι) (firstMomentKernel ι κ G V ⟨t, ht⟩)
        g f z ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
        -(t : ℂ) * ∫ s, inner ℂ f
          (W.HFKA05.duhamelAverage P₀ P₀ B g t s) ∂Fix2.OP.timeLaw

/-- The integrated quadratic Taylor estimate on the literal bridge kernel. -/
def EuclideanBridgeTaylorPairBoundStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |V x| ≤ M)
    (f g : Operators.physicalSpace (euclideanFormDomain ι G))
    (t : ℝ) (ht : 0 < t), M*t ≤ 1 →
      Integrable (kernelPair (euclideanLaw ι) (taylorRemainderKernel ι κ G V ⟨t, ht⟩)
        g f) ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
      ‖∫ z, kernelPair (euclideanLaw ι) (taylorRemainderKernel ι κ G V ⟨t, ht⟩)
        g f z ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ ≤ (M*t)^2 * ‖f‖ * ‖g‖

/-- A strong comparison at time zero, used to propagate the insertion. -/
def EuclideanFieldLocalDefectStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |V x| ≤ M)
    (P₀ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G)),
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G (fun _ => 0)) P₀ → HeatEvolutionStatement P₀ 0 →
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G V) P → HeatEvolutionStatement P M →
    let B := W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hb
      (euclideanFormDomain ι G)
    ∀ g : Operators.physicalSpace (euclideanFormDomain ι G),
      Tendsto (fun t : ℝ => t⁻¹ • (P₀ t g - P t g)) (𝓝[>] 0) (𝓝 (B g))

end SFLean.Full.Contrib.UFK16S
