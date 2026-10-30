module

public import SFLean.W.RESID313.Finite
public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.W.CMM24.Pairing

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich SFLean.Full.Defs.Paths

theorem sector_integral_reindex (hcov : WeightedKernelCovarianceStatement)
    (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (t : ℝ) (ht : 0 < t) (π : Equiv.Perm (Fin a.q.N))
    (σ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N) (f : Colored a) :
    (∫ Y, ((mixedFieldKernel a W t (fun i => σ (π i))
        (fun i => X (π i)) Y).toReal : ℂ) *
      ((colorInclusion a) f (fun i => σ (π i))) Y
      ∂Contrib.CMM24.sectorLaw a (fun i => σ (π i))) =
    ∫ Y, ((mixedFieldKernel a W t σ X Y).toReal : ℂ) *
      ((colorInclusion a) f σ) Y ∂Contrib.CMM24.sectorLaw a σ := by
  have hp := SDX004.colorRestricted_preserving a.geometry
    (AMM19.pathColorBounds a ha) (AMM19.pathPermutationInvariant a) π σ
  change MeasurePreserving (fun Y : Start a.q.N => fun i => Y (π i))
    (Contrib.CMM24.sectorLaw a σ) (Contrib.CMM24.sectorLaw a (fun i => σ (π i))) at hp
  have he : MeasurableEmbedding (fun Y : Start a.q.N => fun i => Y (π i)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin a.q.N => R3) π).symm.measurableEmbedding
  rw [← hp.integral_comp he]
  apply integral_congr_ae
  filter_upwards [CMM24.colored_invariant a ha f π σ] with Y hY
  rw [hcov a ha W hW t ht π σ X Y, hY]

theorem directSum_preserves_symmetric (hcov : WeightedKernelCovarianceStatement)
    (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (P : ∀ σ : Assignment a.q.N (a.nstar + 1),
      ℝ → SectorSpace a.geometry σ →L[ℂ] SectorSpace a.geometry σ)
    (hzero : ∀ σ, P σ 0 = 1)
    (hrep : ∀ σ t, 0 < t → RealKernelRepresents (Contrib.CMM24.sectorLaw a σ)
      (P σ t) (fun X Y => (mixedFieldKernel a W t σ X Y).toReal))
    (t : ℝ) (ht : 0 ≤ t) (f : Colored a) :
    directSum (fun σ => P σ t) ((colorInclusion a) f) ∈ Set.range (colorInclusion a) := by
  by_cases ht0 : t = 0
  · subst t
    refine ⟨f, ?_⟩
    apply PiLp.ext
    intro σ
    change (colorInclusion a) f σ = P σ 0 ((colorInclusion a) f σ)
    rw [hzero]
    rfl
  have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let v := directSum (fun σ => P σ t) ((colorInclusion a) f)
  have hv : v ∈ Contrib.AMM.colorSymmetric a := by
    apply subset_closure
    apply Submodule.subset_span
    intro π σ
    have hp := SDX004.colorRestricted_preserving a.geometry
      (AMM19.pathColorBounds a ha) (AMM19.pathPermutationInvariant a) π σ
    filter_upwards [(hrep σ t hpos).2 ((colorInclusion a) f σ),
      hp.quasiMeasurePreserving.ae
        ((hrep (fun i => σ (π i)) t hpos).2
          ((colorInclusion a) f (fun i => σ (π i))))] with X hX hπ
    exact hπ.2.trans ((sector_integral_reindex hcov a ha W hW t hpos π σ X f).trans hX.2.symm)
  exact ⟨⟨v, hv⟩, rfl⟩

end SFLean.Full.W.RESID313
