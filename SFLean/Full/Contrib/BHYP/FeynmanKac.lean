module

public import SFLean.Full.Contrib.BHYP.Flat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.BHYP

variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι]

def scalarForm (μ : Measure X) (κ : ι → ℝ) (V : X → ℝ)
    (u : Operators.FormJet (Lp ℂ 2 μ) ι) : ℝ :=
  (∑ i, κ i * ‖Operators.gradient u i‖^2) +
    ∫ x, V x * ‖Operators.scalar u x‖^2 ∂μ

def kernelPair (μ : Measure X) (k : X → X → ℂ)
    (f g : Lp ℂ 2 μ) (z : X × X) : ℂ := star (g z.1) * k z.1 z.2 * f z.2

/-- An elementary heat/form identification. `M` bounds the negative part of the
potential. The shifted family exp(-Mt) P_t is a contraction; P_t itself may grow.
The energy criterion is on (0,1], and the derivative is a right-hand limit.
`D` is supplied below as the literal closure of the compact smooth graph core.
The carrier is the campaign's closed scalar image, with identity at time zero.
All positive-time kernel pairings are absolutely integrable on the product law. -/
def KernelEnergyStatement (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (q : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (K : Defs.Paths.Duration → X → X → ℂ) (M : ℝ) : Prop :=
  ∃ P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D,
    (∀ t (ht : 0 < t) (f g : Operators.physicalSpace D),
      Integrable (kernelPair μ (K ⟨t, ht⟩) f g) (μ.prod μ) ∧
      inner ℂ g (P t f) = ∫ z, kernelPair μ (K ⟨t, ht⟩) f g z ∂(μ.prod μ)) ∧
    P 0 = 1 ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
    (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
    (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
    (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖) ∧
    (∀ g : Operators.physicalSpace D,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
      ∃ u ∈ D, Operators.scalar u = (g : Lp ℂ 2 μ)) ∧
    (∀ u ∈ D, ∀ g : Operators.physicalSpace D, Operators.scalar u = (g : Lp ℂ 2 μ) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (q u)))

/-- H-FK in Euclidean coordinates, every finite dimension and every open set,
including unbounded or disconnected sets. BHL, Rev. Math. Phys. 12 (2000),
Proposition 2.9, Theorems 3.1 and 6.1, zero magnetic field:
https://arxiv.org/pdf/math-ph/9808004v2 .
The source uses -Delta/2; source time 2t and potential V/2 give -Delta+V.
Constant diagonal rates use x_i = sqrt(kappa_i) y_i and the unitary Jacobian.
Thus covariance is 2 kappa_i t and the form is sum kappa_i ||d_i u||^2 + int V|u|^2.
Bounded Borel real V is Kato decomposable. The graph norm on finite jets is
equivalent to any positively shifted form norm; its compact smooth closure is
exactly H^1_0(G). The bridge is normalized; `gaussianDensity` supplies endpoint
mass. The kernel is the literal exit-survival bridge version, used through L2
pairings. The energy criterion and equality are the closed-form characterization
of that semigroup. No permutation projection is used in this labelled instance. -/
def EuclideanFeynmanKacStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ (G : Set (Euclidean ι)), IsOpen G → ∀ (V : Euclidean ι → ℝ), Measurable V →
    ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
      KernelEnergyStatement (euclideanLaw ι) (euclideanFormDomain ι G)
        (scalarForm (euclideanLaw ι) κ V) (euclideanKernel ι κ G V) M

/-- H-FK on flat periodic quotients (all finite dimensions, arbitrary open subsets).
Bei--Guneysu, Math. Ann. 379 (2021), Proposition 4.4, equation (22),
https://arxiv.org/pdf/1708.05542v4 . Specialize to the trivial complex line bundle
with scalar potential and flat metric; Brownian generator is Delta. Diagonal
rates give the constant flat metric diag(kappa_i^-1), with the constant volume
factor removed unitarily. The law here is unnormalized cell Lebesgue measure.
`periodicMass` sums every lifted endpoint with its Gaussian weight and is finite;
`periodicKernel` takes its real value only in the finite branch. Smoothness is on
the lifted periodic function. The form domain is the closure of compact smooth
tests inside G, not the space of all ambient H1 functions vanishing a.e. off G.
Exit killing on arbitrary open G needs no Kac regularity. No symmetrization. -/
def PeriodicFeynmanKacStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ (G : Set (Periodic ι L)), IsOpen G →
    ∀ (V : Periodic ι L → ℝ), Measurable V → ∀ M : ℝ, 0 ≤ M →
    (∀ x, |V x| ≤ M) →
      (∀ t x y, periodicMass ι L κ G V t x y ≠ ⊤) ∧
      KernelEnergyStatement (periodicLaw ι L) (periodicFormDomain ι L G)
        (scalarForm (periodicLaw ι L) κ V) (periodicKernel ι L κ G V) M

/-- The same H-FK in the existing container vocabulary, at V=0 and unit rates.
BHL Proposition 2.9 and Theorem 6.1, time 2t, potential zero. The open set is
`containerAllowed N U a` in R^(3N); U is arbitrary bounded open. Its invariant
subspace is obtained by the orthogonal average over S_N, dividing by N factorial.
The invariant compact smooth graph core is exactly `containerSmoothJets`, and
its closure is `containerFormDomain`. The given `containerKernelMass` already
includes the Gaussian endpoint weight and the permutation average. `kinetic`
has no factor 1/2. This explicit specialization avoids requiring consumers to
transport jets, laws, or finite-group projections from the labelled model. -/
def ContainerFeynmanKacStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (Operators.containerAllowed N U a).Nonempty →
    KernelEnergyStatement (Operators.ambientLaw N) (Operators.containerFormDomain N U a)
      Operators.kinetic (fun t => Fix2.OP.containerKernel N U a t.val) 0

/-- The single disclosed scalar foundation: labelled Euclidean and periodic
instances, and their concrete invariant container specialization. All three
clauses are instances of the same published scalar theorem, with the identical
diffusion convention and compact smooth form core; no trace conclusion is assumed. -/
def FeynmanKacStatement : Prop :=
  EuclideanFeynmanKacStatement ∧ PeriodicFeynmanKacStatement ∧ ContainerFeynmanKacStatement

end SFLean.Full.Contrib.BHYP
