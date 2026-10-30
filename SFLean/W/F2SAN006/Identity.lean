module

public import SFLean.W.F2SAN006.Law

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.F2SAN006
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich (KernelMomentIdentityStatement)

def numeratorENN (P : PathJob) : ℝ≥0∞ :=
  ∫⁻ xy, symmetricKernel P.q.geometry P.q.N (radius P.q) (beta P.q-delta P.q) xy.2 xy.1 *
    P.testedENN xy.1 xy.2 ∂P.law.prod P.law

theorem law_eq (P : PathJob) : P.law = (positionLaw P.q.geometry P.q.N).restrict
    (SFLean.Full.Thermal.Slab.allowed P.q.geometry P.q.N (radius P.q)) := rfl

theorem measurable_numerator (P : PathJob) (hg : IsOpen (physicalRegion P.q.geometry)) :
    Measurable (fun xy : Start P.q.N × Start P.q.N =>
      symmetricKernel P.q.geometry P.q.N (radius P.q) (beta P.q-delta P.q) xy.2 xy.1 *
        P.testedENN xy.1 xy.2) :=
  ((measurable_symmetricKernel _ _ _ _ hg).comp measurable_swap).mul (measurable_testedENN P hg)

theorem numeratorENN_eq_iterated (P : PathJob) (hg : IsOpen (physicalRegion P.q.geometry)) :
    numeratorENN P =
      ∫⁻ X, ∫⁻ Y, symmetricKernel P.q.geometry P.q.N (radius P.q) (beta P.q-delta P.q) Y X *
        P.testedENN X Y ∂positionLaw P.q.geometry P.q.N ∂positionLaw P.q.geometry P.q.N := by
  let := positionLaw_sfinite P.q.geometry P.q.N
  let f : Start P.q.N × Start P.q.N → ℝ≥0∞ := fun xy =>
    symmetricKernel P.q.geometry P.q.N (radius P.q) (beta P.q-delta P.q) xy.2 xy.1 *
      P.testedENN xy.1 xy.2
  let A := SFLean.Full.Thermal.Slab.allowed P.q.geometry P.q.N (radius P.q)
  have hs : Function.support f ⊆ A ×ˢ A := by
    intro xy hxy
    change f xy ≠ 0 at hxy
    by_cases hX : xy.1 ∈ A
    · by_cases hY : xy.2 ∈ A
      · exact ⟨hX,hY⟩
      · exact (hxy (by simp [f, testedENN_zero P hg xy.1 xy.2 (Or.inr hY)])).elim
    · exact (hxy (by simp [f, testedENN_zero P hg xy.1 xy.2 (Or.inl hX)])).elim
  change (∫⁻ xy, f xy ∂P.law.prod P.law) = _
  rw [law_eq, Measure.prod_restrict, setLIntegral_eq_of_support_subset hs]
  exact lintegral_prod f (measurable_numerator P hg).aemeasurable

theorem truncatedMoment_normalized (P : PathJob) (hP : P.Valid) :
    truncatedMoment P.s P.q P.event P.sites P.lam P.nstar = (partition P.q)⁻¹ * numeratorENN P := by
  have hg := valid_region_open P hP
  change (∫⁻ x, P.weight x ∂purifiedPaths P.q) = _
  rw [purifiedPaths_eq_commonPaths P.q hP.2.1 hg,
    commonPaths_integral P.q hg hP.2.2.2.2.2.2.2.2.1.ne' P.weight (measurable_weight P),
    numeratorENN_eq_iterated P hg]
  rfl

theorem truncatedMoment_finite (P : PathJob) (hP : P.Valid) :
    truncatedMoment P.s P.q P.event P.sites P.lam P.nstar ≠ ⊤ := by
  have hg := valid_region_open P hP
  let : IsProbabilityMeasure (purifiedPaths P.q) := ⟨by
    rw [purifiedPaths_eq_commonPaths P.q hP.2.1 hg]
    exact commonPaths_mass P.q hP.2.1 hg hP.2.2.2.2.2.2.2.2⟩
  have hb := lintegral_mono (μ := purifiedPaths P.q) (weight_bound P hP.2.2.2.2.2.2.2.1.le)
  change (∫⁻ x, P.weight x ∂purifiedPaths P.q) ≠ ⊤
  apply ne_top_of_le_ne_top _ hb
  simp

theorem numeratorENN_finite (P : PathJob) (hP : P.Valid) : numeratorENN P ≠ ⊤ := by
  have hZ := hP.2.2.2.2.2.2.2.2
  have he := truncatedMoment_normalized P hP
  have hf := truncatedMoment_finite P hP
  have hcancel : numeratorENN P = partition P.q *
      truncatedMoment P.s P.q P.event P.sites P.lam P.nstar := by
    rw [he, ← mul_assoc, ENNReal.mul_inv_cancel hZ.1.ne' hZ.2.ne, one_mul]
  rw [hcancel]
  exact ENNReal.mul_ne_top hZ.2.ne hf

theorem KernelMomentIdentityStatementV2_holds (P : PathJob) :
    SFLean.Full.Fix2.SAND.KernelMomentIdentityStatementV2 P := by
  intro hP _hfinite
  refine ⟨partitionReal_pos P hP, truncatedMoment_finite P hP, ?_⟩
  have hg := valid_region_open P hP
  have hm := measurable_numerator P hg
  have hf := numeratorENN_finite P hP
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  have he := integral_toReal hm.aemeasurable (ae_lt_top hm hf)
  change Integrable (fun xy : Start P.q.N × Start P.q.N => P.outer xy.2 xy.1 *
    P.tested xy.1 xy.2) (P.law.prod P.law) ∧ _
  constructor
  · simpa only [ENNReal.toReal_mul, PathJob.outer, PathJob.tested] using hi
  · change (truncatedMoment P.s P.q P.event P.sites P.lam P.nstar).toReal = _
    rw [truncatedMoment_normalized P hP, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have he' : (∫ xy, P.outer xy.2 xy.1 * P.tested xy.1 xy.2 ∂P.law.prod P.law) =
        (numeratorENN P).toReal := by
      simpa only [ENNReal.toReal_mul, PathJob.outer, PathJob.tested, numeratorENN] using he
    rw [he']
    change (partition P.q).toReal⁻¹ * (numeratorENN P).toReal =
      (numeratorENN P).toReal / (partition P.q).toReal
    rw [div_eq_mul_inv, mul_comm]

end SFLean.Full.W.F2SAN006
