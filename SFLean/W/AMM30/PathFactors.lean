module

public import SFLean.Full.Contrib.AMM30.Species
public import SFLean.W.AMM30.Potential

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM30
open SFLean.Full.Contrib
open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Time Start)
open SFLean.Full.W.F2SAN005 (assemblePaths splitPaths)

def blockSurvival (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (c : Option (Fin (a.nstar+1))) : Set (Fin (blockSize a o c) → Path 1) :=
  match c with
  | none => {w | assemblePaths _ w ∈ survival (SUPT.native a.q).geometry
      (a.q.N-occupationTotal a o) (radius (SUPT.native a.q))}
  | some n => {w | ∀ j, ∀ t : Time, w j t 0 ∈ neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n}

def blockPathFactor (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    (Fin (blockSize a o c) → Path 1) → ℝ≥0∞ :=
  (blockSurvival a o c).indicator (fun w => ∏ j, pathFieldWeight W (beta (SUPT.native a.q)) (w j))

theorem blockSurvival_measurable (a : Application) (ha : a.Valid)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    MeasurableSet (blockSurvival a o c) := by
  cases c with
  | none =>
    exact (SFLean.Full.W.F2SAN006.survival_open _ _ _
      (SFLean.Full.W.F2SAN005.physicalRegion_open a.pathJob ha.2.2)).measurableSet.preimage
        (SFLean.Full.W.F2SAN005.continuous_assemblePaths _).measurable
  | some n =>
    have hS : IsOpen {w : Path 1 | ∀ t : Time,
        w t 0 ∈ neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n} := by
      simpa only [preimage_ofPred_eq, range_subset_iff, particle, ContinuousMap.coe_mk] using
        (ContinuousMap.isOpen_setOfPred_range_subset
          (SFLean.Full.W.F2SAN005.neighborhood_open _ _ n)).preimage
            (SFLean.Full.W.F2SAN005.continuous_particle 1 0)
    have he : blockSurvival a o (some n) =
        ⋂ j : Fin (blockSize a o (some n)), {w | ∀ t : Time,
          w j t 0 ∈ neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n} := by
      ext w
      simp only [blockSurvival, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact MeasurableSet.iInter (fun j => hS.measurableSet.preimage (measurable_pi_apply j))

theorem measurable_blockPathFactor (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SUPT.native a.q).geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    Measurable (blockPathFactor a W o c) :=
  (Finset.measurable_prod _ (fun j _ =>
    (measurable_pathFieldWeight _ W hW 1 _).comp (measurable_pi_apply j))).indicator
      (blockSurvival_measurable a ha o c)

theorem indicator_forall_product {ι X : Type*} [Fintype ι]
    (S : ι → Set X) (f : ι → X → ℝ≥0∞) (w : ι → X) :
    ({w : ι → X | ∀ i, w i ∈ S i}.indicator (fun w => ∏ i, f i (w i)) w) =
      ∏ i, (S i).indicator (f i) (w i) := by
  by_cases hw : ∀ i, w i ∈ S i
  · rw [indicator_of_mem (show w ∈ {w : ι → X | ∀ i, w i ∈ S i} from hw)]
    exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hw i) _).symm)
  · rw [indicator_of_notMem (show w ∉ {w : ι → X | ∀ i, w i ∈ S i} from hw)]
    obtain ⟨i, hi⟩ := not_forall.mp hw
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

theorem original_factor_integral (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SUPT.native a.q).geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (X Y : Start (blockSize a o none)) :
    (∫⁻ w, blockPathFactor a W o none w ∂Measure.pi (fun j =>
      freeBridge (SUPT.native a.q).geometry 1 (beta (SUPT.native a.q))
        (fun _ => X j) (fun _ => Y j))) = speciesKernel a W o none X Y := by
  dsimp only [blockSize] at X Y ⊢
  have hS : MeasurableSet (survival (SUPT.native a.q).geometry
      (a.q.N-occupationTotal a o) (radius (SUPT.native a.q))) :=
    (SFLean.Full.W.F2SAN006.survival_open (SUPT.native a.q).geometry _ _
      (SFLean.Full.W.F2SAN005.physicalRegion_open a.pathJob ha.2.2)).measurableSet
  rw [← SFLean.Full.W.F2SAN005.split_freeBridge,
    lintegral_map (measurable_blockPathFactor a ha W hW o none)
      (SFLean.Full.W.F2SAN005.continuous_splitPaths _).measurable]
  change (∫⁻ w, blockPathFactor a W o none (splitPaths _ w)
    ∂freeBridge _ _ _ X Y) = fieldKernel _ _ _ _ W X Y
  rw [fieldKernel, ← lintegral_indicator hS]
  apply lintegral_congr
  intro w
  have hw := pathFieldWeight_assemble _ W hW (a.q.N-occupationTotal a o)
    (beta (SUPT.native a.q)) (splitPaths _ w)
  rw [SFLean.Full.W.F2SAN005.assemble_splitPaths] at hw
  change (blockSurvival a o none).indicator _ (splitPaths _ w) = _
  by_cases hs : w ∈ survival (SUPT.native a.q).geometry _ (radius (SUPT.native a.q))
  · have hmem : splitPaths _ w ∈ blockSurvival a o none := by
      simpa only [blockSurvival, mem_ofPred_eq, SFLean.Full.W.F2SAN005.assemble_splitPaths] using hs
    rw [indicator_of_mem hmem, indicator_of_mem hs]
    exact hw.symm
  · have hmem : splitPaths _ w ∉ blockSurvival a o none := by
      simpa only [blockSurvival, mem_ofPred_eq, SFLean.Full.W.F2SAN005.assemble_splitPaths] using hs
    rw [indicator_of_notMem hmem, indicator_of_notMem hs]

theorem marked_factor_integral (a : Application) (_ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SUPT.native a.q).geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (n : Fin (a.nstar+1))
    (X Y : Start (blockSize a o (some n))) :
    (∫⁻ w, blockPathFactor a W o (some n) w ∂Measure.pi (fun j =>
      freeBridge (SUPT.native a.q).geometry 1 (3*beta (SUPT.native a.q))
        (fun _ => X j) (fun _ => Y j))) =
      ∏ j, auxiliaryFieldKernel (SUPT.native a.q).geometry (sites a.q a.A) n
        (beta (SUPT.native a.q)) W (X j) (Y j) := by
  dsimp only [blockSize] at X Y ⊢
  let S : Set (Path 1) := {w | ∀ t : Time,
    w t 0 ∈ neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n}
  have hS : MeasurableSet S := by
    have h := SFLean.Full.W.F2SAN005.markedSurvival_open a.pathJob n
    exact h.measurableSet
  have he (w : Fin (blockSize a o (some n)) → Path 1) : blockPathFactor a W o (some n) w =
      ∏ j, S.indicator (pathFieldWeight W (beta (SUPT.native a.q))) (w j) :=
    indicator_forall_product (fun _ => S) (fun _ => pathFieldWeight W (beta (SUPT.native a.q))) w
  simp_rw [he]
  have (j : Fin (blockSize a o (some n))) : IsFiniteMeasure (freeBridge (SUPT.native a.q).geometry 1
      (3*beta (SUPT.native a.q)) (fun _ => X j) (fun _ => Y j)) :=
    SFLean.Full.W.F2SAN005.freeBridge_finite _ _ _ _ _
  rw [SFLean.Full.W.F2SAN005.lintegral_pi_prod _ _ (fun (_ : Fin (blockSize a o (some n))) =>
    (measurable_pathFieldWeight _ W hW 1 _).indicator hS)]
  apply Finset.prod_congr rfl
  intro j _
  exact lintegral_indicator hS _

end SFLean.Full.W.AMM30
