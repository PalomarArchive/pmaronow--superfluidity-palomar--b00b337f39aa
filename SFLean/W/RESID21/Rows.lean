module

public import SFLean.W.RESID21.Bounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID21

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

def labelledRow (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) : ColoredLabelled a.pathJob.geometry :=
  WithLp.toLp 2 (fun τ => (symmetric_row_memLp a ha W hW u hu σ τ X).toLp
    (fun Y => ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ)))

theorem labelledRow_formula (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) :
    ∀ᵐ Y ∂sectorLaw a τ, labelledRow a ha W hW u hu σ X τ Y =
      ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ) :=
  (symmetric_row_memLp a ha W hW u hu σ τ X).coeFn_toLp

theorem labelledRow_mem_symmetric (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) : labelledRow a ha W hW u hu σ X ∈ colorSymmetric a.pathJob := by
  apply subset_closure
  apply Submodule.subset_span
  intro ρ τ
  have hp := SFLean.Full.W.SDX004.colorRestricted_preserving a.pathJob.geometry
    (SFLean.Full.W.AMM19.pathColorBounds a.pathJob ha.2.2)
    (SFLean.Full.W.AMM19.pathPermutationInvariant a.pathJob) ρ τ
  filter_upwards [labelledRow_formula a ha W hW u hu σ τ X,
    hp.quasiMeasurePreserving.ae
      (labelledRow_formula a ha W hW u hu σ (fun i => τ (ρ i)) X)] with Y hY hρ
  exact hρ.trans ((congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ))
    (symmetricMixedKernel_right a W u σ τ X Y ρ)).trans hY.symm)

def kernelRow (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) : Colored a :=
  ⟨labelledRow a ha W hW u hu σ X, labelledRow_mem_symmetric a ha W hW u hu σ X⟩

theorem kernelRow_linked (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) :
    HalfRowsLinked a W u (kernelRow a ha W hW u hu) := by
  intro σ X τ
  exact labelledRow_formula a ha W hW u hu σ τ X

theorem halfRows_exists (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) :
    ∃ r : Assignment a.q.N (a.nstar + 1) → Start a.q.N → Colored a,
      HalfRowsLinked a W u r :=
  ⟨kernelRow a ha W hW u hu, kernelRow_linked a ha W hW u hu⟩

theorem kernelRow_pairing (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) (f : Colored a) :
    inner ℂ (kernelRow a ha W hW u hu σ X) f =
      ∑ τ : Assignment a.q.N (a.nstar + 1),
        ∫ Y, ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ) *
          ((colorInclusion a) f τ) Y ∂sectorLaw a τ := by
  change inner ℂ (labelledRow a ha W hW u hu σ X) ((colorInclusion a) f) = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro τ _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [labelledRow_formula a ha W hW u hu σ τ X] with Y hY
  rw [hY]
  simp [RCLike.inner_apply, mul_comm]

theorem symmetric_product_integrable (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) (f : SectorSpace a.pathJob.geometry τ) :
    Integrable (fun Y => ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ) * f Y)
      (sectorLaw a τ) :=
  (symmetric_row_memLp a ha W hW u hu σ τ X).integrable_mul (Lp.memLp f)

end SFLean.Full.W.RESID21
