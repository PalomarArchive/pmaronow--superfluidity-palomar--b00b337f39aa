module

public import SFLean.Full.Magnetic.ResponseNodes

@[expose] public section

/-! Second split of the weighted trace used in the equal-time Gibbs marginal. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def kineticPartition (g : Gas) : ℝ≥0∞ :=
  Operators.partition Operators.scalar (gasDomain g) Operators.kinetic g.temperature

def spectralTerms (g : Gas) (b : Operators.Ambient g.N → ℝ) (k : ℕ) : ℝ :=
  Operators.spectralWeight (gasDomain g) Operators.kinetic g.temperature k *
    Operators.multiplicationMoment (Operators.ambientLaw g.N) b
      (Operators.scalar (Operators.spectralJets (gasDomain g) Operators.kinetic Operators.kineticPair k))

def N19ContainerSpectrumStatement : Prop :=
  ∀ g, ValidGas g →
    Operators.IsMinmaxEigenfamily (gasDomain g) Operators.kinetic Operators.kineticPair
      (Operators.spectralJets (gasDomain g) Operators.kinetic Operators.kineticPair) ∧
    PositivePartition (kineticPartition g) ∧ rotatingPartition g 0 0 = kineticPartition g ∧
    ∀ (m : ℕ) (t : ℝ), 0 < t →
      Operators.weightedHeatSum Operators.scalar (gasDomain g) Operators.kinetic m t ≠ ⊤

def N19ContainerHeatKernelStatement : Prop :=
  ∀ g, ValidGas g → ∀ (t : Duration) (f : Operators.ContainerL2 g.N),
    ∀ᵐ X ∂Paths.configurationLebesgue g.N,
      IntegrableOn (fun Y => containerSymKernel g 0 0 false t X Y * f (startAmbient Y))
        (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) ∧
      Operators.heatOperator (gasDomain g) Operators.kinetic Operators.kineticPair t.val f
        (startAmbient X) = ∫ Y in Paths.containerAllowed g.N g.L g.exclusion g.shape,
          containerSymKernel g 0 0 false t X Y * f (startAmbient Y) ∂Paths.configurationLebesgue g.N

def N18WeightedSummabilityStatement : Prop :=
  N19ContainerSpectrumStatement → ∀ g, ValidGas g → ∀ b : Operators.Ambient g.N → ℝ,
    Measurable b → (∃ C : ℝ, ∀ X, |b X| ≤ C) → Summable (spectralTerms g b)

def N18WeightedKernelExpansionStatement : Prop :=
  N19ContainerHeatKernelStatement → N19ContainerSpectrumStatement →
  ∀ g, ValidGas g → ∀ b : Operators.Ambient g.N → ℝ,
    Measurable b → (∃ C : ℝ, ∀ X, |b X| ≤ C) →
    (∀ (σ : Equiv.Perm (Fin g.N)) X, b (Operators.ambientPermute σ X) = b X) →
    IntegrableOn (fun X => b (startAmbient X) * (containerSymKernel g 0 0 false (beta g) X X).re)
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) ∧
    (∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      b (startAmbient X) * (containerSymKernel g 0 0 false (beta g) X X).re
        ∂Paths.configurationLebesgue g.N) = ∑' k, spectralTerms g b k

theorem assemble_multiplicationTrace (hspectrum : N19ContainerSpectrumStatement)
    (hheat : N19ContainerHeatKernelStatement) (hsum : N18WeightedSummabilityStatement)
    (hexpand : N18WeightedKernelExpansionStatement) : N18MultiplicationTraceStatement := by
  classical
  intro g hg b hb hbound hperm
  obtain ⟨hi, he⟩ := hexpand hheat hspectrum g hg b hb hbound hperm
  have hs := hsum hspectrum g hg b hb hbound
  have hz := (hspectrum g hg).2.1
  have hzero := (hspectrum g hg).2.2.1
  have hn : (kineticPartition g).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr hz
  refine ⟨hi, ?_⟩
  rw [he, hzero]
  unfold Operators.gibbsExpectation
  change (∑' k, spectralTerms g b k) = (kineticPartition g).toReal *
    (if kineticPartition g ≠ 0 ∧ kineticPartition g ≠ ⊤ ∧ Summable (spectralTerms g b)
      then (∑' k, spectralTerms g b k) / (kineticPartition g).toReal else 0)
  rw [ite_eq_left ⟨hz.1, hz.2, hs⟩]
  field_simp

end SFLean.Full.Magnetic
