module

public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.W.CMM24.Measurable
public import SFLean.W.SDX004.Actions

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

theorem timePotential_reindex (N : ℕ) (W : R3 → ℝ)
    (π : Equiv.Perm (Fin N)) (w : Fin N → Path 1) :
    timePotential W (F2SAN005.assemblePaths N (fun i => w (π i))) =
      timePotential W (F2SAN005.assemblePaths N w) := by
  have he : (fun u : ℝ => ∑ i, W (w (π i) (clampTime u) 0)) =
      (fun u : ℝ => ∑ i, W (w i (clampTime u) 0)) := by
    funext u
    exact Equiv.sum_comp π (fun i => W (w i (clampTime u) 0))
  unfold timePotential
  change (if Integrable (fun u : ℝ => ∑ i, W (w (π i) (clampTime u) 0)) timeLaw
      then ∫ u, ∑ i, W (w (π i) (clampTime u) 0) ∂timeLaw else 0) = _
  rw [he]
  rfl

theorem WeightedKernelCovarianceStatement_holds : WeightedKernelCovarianceStatement := by
  intro a ha W _ t _ π σ X Y
  have hgap : sectorGap a.geometry (fun i => σ (π i)) = sectorGap a.geometry σ := by
    unfold sectorGap
    apply Fintype.sum_equiv π
    intro i
    congr 1
  let μ (i : Fin a.q.N) := freeBridge a.q.geometry 1
    (kineticCoefficient 3 σ i * t) (fun _ => X i) (fun _ => Y i)
  let (i : Fin a.q.N) : IsFiniteMeasure (μ i) :=
    ⟨lt_top_iff_ne_top.mpr (F2SAN009.freeBridge_mass_ne_top _ _ _ _ _)⟩
  have hp : MeasurePreserving (fun w : Fin a.q.N → Path 1 => fun i => w (π i))
      (Measure.pi μ) (Measure.pi (fun i => μ (π i))) := by
    convert (measurePreserving_piCongrLeft μ π).symm using 1
    rfl
  have he : MeasurableEmbedding (fun w : Fin a.q.N → Path 1 => fun i => w (π i)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin a.q.N => Path 1) π).symm.measurableEmbedding
  unfold mixedFieldKernel
  rw [hgap]
  congr 1
  rw [← lintegral_indicator (F2SAN005.measurable_colorSurvival a ha (fun i => σ (π i))),
    ← lintegral_indicator (F2SAN005.measurable_colorSurvival a ha σ)]
  change (∫⁻ w, _ ∂Measure.pi (fun i => μ (π i))) = ∫⁻ w, _ ∂Measure.pi μ
  rw [← hp.lintegral_comp_emb he]
  apply lintegral_congr
  intro w
  have hs : (∀ v : Time, (fun i => canonical a.q.geometry (w (π i) v 0)) ∈
      colorAllowed a.geometry (fun i => σ (π i))) ↔
      ∀ v : Time, (fun i => canonical a.q.geometry (w i v 0)) ∈ colorAllowed a.geometry σ := by
    apply forall_congr'
    intro v
    exact SDX004.colorAllowed_reindex a.geometry π σ
      (fun i => canonical a.q.geometry (w i v 0))
  simp only [Set.indicator, Set.mem_ofPred_eq, hs, timePotential_reindex]

end SFLean.Full.W.RESID313
