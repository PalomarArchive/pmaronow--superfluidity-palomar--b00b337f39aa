module

/- Adapted from the proved AMM17 geometry helpers. -/
public import SFLean.Full.Contrib.AMM.OperatorLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM18
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND
open SFLean.Full.W.F2SAN005

theorem measurableSet_forall {ι : Sort*} {X : Type*} [Countable ι] [MeasurableSpace X]
    {p : ι → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ i, p i x} := by
  simpa only [ofPred_forall] using MeasurableSet.iInter h

theorem geometry_colorBounds (P : PathJob) (hP : P.Valid) : ColorBounds P.geometry := by
  refine ⟨geometry_weight_nonneg P hP, ?_, ?_, ?_,
    (originalAllowed_open P hP).measurableSet, ?_⟩
  · intro n
    change Measurable (cutoff P.q.geometry P.sites n)
    unfold cutoff
    exact (continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_distanceTo _ _)))).measurable
  · intro n
    refine ⟨1, fun x => ?_⟩
    change |cutoff P.q.geometry P.sites n x| ≤ 1
    rw [abs_of_nonneg (cutoff_nonneg _ _ _ _)]
    exact cutoff_le_one _ _ _ _
  · intro n x hx
    exact cutoff_eq_zero_of_not_mem _ _ _ _ hx
  · intro σ
    change MeasurableSet {x : Configuration SFLean.Full.Defs.Paths.R3 P.q.N |
      (∀ i, σ i = none → x i ∈ physicalRegion P.q.geometry) ∧
      (∀ i j, i ≠ j → σ i = none → σ j = none →
        radius P.q < distance P.q.geometry (x i) (x j)) ∧
      ∀ i n, σ i = some n → x i ∈ neighborhood P.q.geometry P.sites n}
    apply MeasurableSet.inter
    · exact measurableSet_forall fun i => measurableSet_forall fun _ =>
        (physicalRegion_open P hP).measurableSet.preimage (measurable_pi_apply i)
    · apply MeasurableSet.inter
      · apply measurableSet_forall
        intro i
        apply measurableSet_forall
        intro j
        apply measurableSet_forall
        intro _
        apply measurableSet_forall
        intro _
        apply measurableSet_forall
        intro _
        have hc : Continuous (fun x : Configuration SFLean.Full.Defs.Paths.R3 P.q.N =>
            distance P.q.geometry (x i) (x j)) := by
          cases P.q.geometry <;> unfold distance SFLean.Full.Defs.Paths.torusDistance
            SFLean.Full.Defs.Paths.project <;> fun_prop
        exact (isOpen_lt continuous_const hc).measurableSet
      · exact measurableSet_forall fun i => measurableSet_forall fun n =>
          measurableSet_forall fun _ =>
            (neighborhood_open _ _ _).measurableSet.preimage (measurable_pi_apply i)

theorem geometry_permutationInvariant (P : PathJob) : PermutationInvariantLaw P.geometry := by
  intro π
  have heq : (MeasurableEquiv.piCongrLeft
      (fun _ : Fin P.q.N => SFLean.Full.Defs.Paths.R3) π.symm : _ → _) =
      (fun x => fun i => x (π i)) := by
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  change MeasurePreserving (fun x => fun i => x (π i))
    (positionLaw P.q.geometry P.q.N) (positionLaw P.q.geometry P.q.N)
  cases P.q.geometry with
  | torus L =>
    have hm : MeasurePreserving (fun x => fun i => x (π i))
        (SFLean.Full.Defs.Paths.configurationLebesgue P.q.N)
        (SFLean.Full.Defs.Paths.configurationLebesgue P.q.N) := by
      simpa [SFLean.Full.Defs.Paths.configurationLebesgue,
        SFLean.Full.Defs.Paths.euclideanLebesgue, heq] using
        measurePreserving_piCongrLeft
          (fun _ : Fin P.q.N => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar) π.symm
    have hs : MeasurableSet (SFLean.Full.Defs.Paths.fundamentalCube P.q.N L) := by
      exact measurableSet_forall fun i => measurableSet_forall fun c =>
        measurableSet_Ico.preimage (by fun_prop)
    have he : (fun x => fun i => x (π i)) ⁻¹'
        SFLean.Full.Defs.Paths.fundamentalCube P.q.N L =
        SFLean.Full.Defs.Paths.fundamentalCube P.q.N L := by
      ext x
      constructor
      · intro hx i c
        simpa using hx (π.symm i) c
      · intro hx i c
        exact hx (π i) c
    simpa only [he, positionLaw, SFLean.Full.Defs.Paths.startLaw] using
      hm.restrict_preimage hs
  | container U =>
    simpa [positionLaw, SFLean.Full.Defs.Paths.configurationLebesgue,
        SFLean.Full.Defs.Paths.euclideanLebesgue, heq] using
      measurePreserving_piCongrLeft
        (fun _ : Fin P.q.N => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar) π.symm

end SFLean.Full.W.AMM18
