module

public import SFLean.Full.Fix2.OP.PathSplits
public import SFLean.Full.Operators.Easy
public import SFLean.W.FOX002.TorusDiagonal
public import SFLean.W.OPW009.Density

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Defs SFLean.Full.Operators

namespace SFLean.Full.W.F2OP001

def boseKernelValue (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X Y : Configuration N L) : ℂ :=
  ((Paths.symmetrizedKernel N L a β X Y).toReal : ℂ)

theorem boseKernelValue_enorm (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X Y : Configuration N L) :
    ‖boseKernelValue N L a β X Y‖ₑ = Paths.symmetrizedKernel N L a β X Y := by
  rw [← ofReal_norm]
  simp only [boseKernelValue, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal (FOX002.TorusKernelFiniteStatementV2_holds N L a β X Y)

theorem boseKernelValue_memLp (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration N L) :
    MemLp (boseKernelValue N L a β X) 2 (torusLaw N L) := by
  let : IsFiniteMeasure (torusLaw N L) := FOX002.torusLaw_finite N L
  obtain ⟨C, hC, hb⟩ := FOX002.symmetrizedKernel_uniform_bound N L a β
  have hm : Measurable (boseKernelValue N L a β X) :=
    (((FOX002.symmetrizedKernel_measurable N L a β).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal).complex_ofReal
  apply MemLp.of_enorm_bound hm.aestronglyMeasurable hC
  exact ae_of_all _ fun Y => (boseKernelValue_enorm N L a β X Y).trans_le (hb X Y)

theorem boseKernelValue_permute (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X Y : Configuration N L) (σ : Equiv.Perm (Fin N)) :
    boseKernelValue N L a β X (torusPermute σ Y) = boseKernelValue N L a β X Y := by
  classical
  have h := Equiv.sum_comp (Equiv.mulLeft σ)
    (fun π : Equiv.Perm (Fin N) => Paths.killedKernel N L a β X (fun i => Y (π i)))
  simpa [boseKernelValue, Paths.symmetrizedKernel, torusPermute,
    Equiv.Perm.mul_apply] using congrArg
      (fun z : ℝ≥0∞ => (((N.factorial : ℝ≥0∞)⁻¹ * z).toReal : ℂ)) h

def boseKernelRow (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration N L) : TorusL2 N L :=
  (boseKernelValue_memLp N L a β X).toLp (boseKernelValue N L a β X)

theorem boseKernelRow_ae (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration N L) :
    boseKernelRow N L a β X =ᵐ[torusLaw N L] boseKernelValue N L a β X :=
  (boseKernelValue_memLp N L a β X).coeFn_toLp

theorem boseKernelRow_mem_space (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration N L) : boseKernelRow N L a β X ∈ torusSpace N L a := by
  change boseKernelRow N L a β X ∈ (torusSpace N L a : Set (TorusL2 N L))
  rw [OPW009.TorusCarrierDensityStatement_holds N L a (torusGeometry N L a).1]
  constructor
  · filter_upwards [boseKernelRow_ae N L a β X] with Y hY
    intro hnot
    rw [hY]
    simp only [boseKernelValue,
      FOX002.symmetrizedKernel_zero_right N L a β X Y hnot, ENNReal.toReal_zero,
      Complex.ofReal_zero]
  · intro σ
    have hp := (OPW009.torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp
      (boseKernelRow_ae N L a β X)
    filter_upwards [hp, boseKernelRow_ae N L a β X] with Y hσ hY
    exact hσ.trans ((boseKernelValue_permute N L a β X Y σ).trans hY.symm)

def physicalKernelRow (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration N L) : torusSpace N L a :=
  ⟨boseKernelRow N L a β X, boseKernelRow_mem_space N L a β X⟩

theorem boseKernelRow_pairing (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration N L) (f : TorusL2 N L) :
    Integrable (fun Y => star (f Y) * boseKernelValue N L a β X Y) (torusLaw N L) ∧
      inner ℂ f (boseKernelRow N L a β X) =
        ∫ Y, star (f Y) * boseKernelValue N L a β X Y ∂torusLaw N L := by
  have heq : (fun Y => inner ℂ (f Y) (boseKernelRow N L a β X Y)) =ᵐ[torusLaw N L]
      (fun Y => star (f Y) * boseKernelValue N L a β X Y) := by
    filter_upwards [boseKernelRow_ae N L a β X] with Y hY
    simp only [hY, RCLike.inner_apply', Complex.star_def]
  exact ⟨(L2.integrable_inner f (boseKernelRow N L a β X)).congr heq,
    integral_congr_ae heq⟩

end SFLean.Full.W.F2OP001
