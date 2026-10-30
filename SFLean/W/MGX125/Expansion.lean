module

public import SFLean.W.MGX125.Rows
public import SFLean.W.MGX125.Parseval
public import SFLean.W.MGX125.Spectrum

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX125

open SFLean.Full.Defs SFLean.Full.Magnetic

def eigenvector (g : Gas) (k : ℕ) : Operators.ContainerL2 g.N :=
  Operators.scalar (Operators.spectralJets (gasDomain g)
    Operators.kinetic Operators.kineticPair k)

def heatCoefficient (g : Gas) (t : Duration) (k : ℕ) : ℝ :=
  Real.exp (-t.val * (Operators.minmax Operators.scalar (gasDomain g) Operators.kinetic k).toReal)

theorem kernelRow_coefficients (hh : N19ContainerHeatKernelStatement)
    (hs : N19ContainerSpectrumStatement) (g : Gas) (hg : ValidGas g) (t : Duration) (k : ℕ) :
    ∀ᵐ X ∂Paths.configurationLebesgue g.N,
      inner ℂ (kernelRow g hg t X) (eigenvector g k) =
        (heatCoefficient g t k : ℂ) * eigenvector g k (startAmbient X) := by
  have haction : Operators.heatOperator (gasDomain g) Operators.kinetic Operators.kineticPair
      t.val (eigenvector g k) = (heatCoefficient g t k : ℂ) • eigenvector g k :=
    Operators.Fix.Reuse.OPW046.heat_spectral_action (gasDomain g) Operators.kinetic
      Operators.kineticPair ⟨_, (hs g hg).1⟩ t.val (heat_sum_finite hs g hg t) k
  have hval : (fun X => Operators.heatOperator (gasDomain g) Operators.kinetic
      Operators.kineticPair t.val (eigenvector g k) X) =ᵐ[Operators.ambientLaw g.N]
      fun X => (heatCoefficient g t k : ℂ) * eigenvector g k X := by
    rw [haction]
    exact Lp.coeFn_smul _ _
  have hval' := (startAmbient_preserving g.N).quasiMeasurePreserving.ae_eq_comp hval
  filter_upwards [hh g hg t (eigenvector g k), hval'] with X hX hx
  rw [kernelRow_inner g hg]
  exact hX.2.symm.trans hx

theorem kernelRow_parseval (hh : N19ContainerHeatKernelStatement)
    (hs : N19ContainerSpectrumStatement) (g : Gas) (hg : ValidGas g) (t : Duration)
    (X : Paths.Start g.N) :
    (∑' k, ‖inner ℂ (eigenvector g k) (kernelRow g hg t X)‖ ^ 2) =
      ‖kernelRow g hg t X‖ ^ 2 := by
  have hseries := Operators.Fix.Reuse.OPW046.heat_hasSum_apply
    (gasDomain g) Operators.kinetic Operators.kineticPair ⟨_, (hs g hg).1⟩
      (Paths.halfDuration t).val (heat_sum_finite hs g hg (Paths.halfDuration t))
        (kernelRow g hg (Paths.halfDuration t) X)
  rw [← kernelRow_heat hh g hg t X] at hseries
  apply parseval_of_hasSum (hs g hg).1.2.2.1
    (fun k => (heatCoefficient g (Paths.halfDuration t) k : ℂ) *
      inner ℂ (eigenvector g k) (kernelRow g hg (Paths.halfDuration t) X))
  simpa only [smul_smul, heatCoefficient, eigenvector] using hseries

theorem halfCoefficient_sq (g : Gas) (k : ℕ) :
    heatCoefficient g (Paths.halfDuration (beta g)) k ^ 2 =
      Operators.spectralWeight (gasDomain g) Operators.kinetic g.temperature k := by
  unfold heatCoefficient Operators.spectralWeight
  rw [pow_two, ← Real.exp_add]
  congr 1
  simp only [Paths.halfDuration, beta, div_eq_mul_inv]
  ring

theorem diagonal_spectral_density (hh : N19ContainerHeatKernelStatement)
    (hs : N19ContainerSpectrumStatement) (g : Gas) (hg : ValidGas g) :
    (fun X => (containerSymKernel g 0 0 false (beta g) X X).re)
      =ᵐ[Paths.configurationLebesgue g.N] fun X => spectralDensity g (startAmbient X) := by
  have hall : ∀ᵐ X ∂Paths.configurationLebesgue g.N, ∀ k : ℕ,
      inner ℂ (kernelRow g hg (Paths.halfDuration (beta g)) X) (eigenvector g k) =
        (heatCoefficient g (Paths.halfDuration (beta g)) k : ℂ) *
          eigenvector g k (startAmbient X) :=
    ae_all_iff.mpr fun k => kernelRow_coefficients hh hs g hg _ k
  filter_upwards [hall] with X hX
  calc
    _ = ‖kernelRow g hg (Paths.halfDuration (beta g)) X‖ ^ 2 := by
      rw [kernelRow_norm_sq, half_add]
    _ = ∑' k, ‖inner ℂ (kernelRow g hg (Paths.halfDuration (beta g)) X)
        (eigenvector g k)‖ ^ 2 := by
      rw [← kernelRow_parseval hh hs g hg]
      apply tsum_congr
      intro k
      rw [norm_inner_symm]
    _ = spectralDensity g (startAmbient X) := by
      unfold spectralDensity
      apply tsum_congr
      intro k
      rw [hX k, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ heatCoefficient g (Paths.halfDuration (beta g)) k from
          Real.exp_nonneg _), mul_pow, halfCoefficient_sq]
      rfl

theorem N18WeightedKernelExpansionStatement_holds :
    SFLean.Full.Magnetic.N18WeightedKernelExpansionStatement := by
  intro hh hs g hg b hb hbound _hperm
  refine ⟨weighted_diagonal_integrable g hg b hb hbound (beta g), ?_⟩
  have hdiag := diagonal_spectral_density hh hs g hg
  calc
    _ = ∫ X, b (startAmbient X) * spectralDensity g (startAmbient X)
        ∂Paths.configurationLebesgue g.N := by
      rw [← integral_indicator (allowed_measurable g hg)]
      apply integral_congr_ae
      filter_upwards [hdiag] with X hX
      by_cases hD : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape
      · rw [Set.indicator_of_mem hD, hX]
      · rw [Set.indicator_of_notMem hD, ← hX, containerSymKernel_zero g hg,
          kernelMass_zero_outside g (beta g) X X hD]
        simp
    _ = ∫ X, b X * spectralDensity g X ∂Operators.ambientLaw g.N :=
      (startAmbient_preserving g.N).integral_comp (startEquiv g.N).measurableEmbedding
        (fun X : Operators.Ambient g.N => b X * spectralDensity g X)
    _ = _ := (weighted_spectral_density hs g hg b hb hbound).2

end SFLean.Full.W.MGX125
