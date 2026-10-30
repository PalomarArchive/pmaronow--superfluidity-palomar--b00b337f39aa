module

public import SFLean.Full.Contrib.CMM30.Species
public import SFLean.W.AMM30.PathFactors

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM30
open SFLean.Full.Contrib
open SFLean.Full.W.AMM30 (pathFieldWeight measurable_pathFieldWeight pathFieldWeight_assemble indicator_forall_product)
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Time Start)
open SFLean.Full.W.F2SAN005 (assemblePaths splitPaths)

def blockSurvival (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (c : Option (Fin (a.nstar+1))) : Set (Fin (blockSize a o c) → Path 1) :=
  match c with
  | none => {w | assemblePaths _ w ∈ survival a.q.geometry
      (a.q.N-occupationTotal a o) (radius a.q)}
  | some n => {w | ∀ j, ∀ t : Time, w j t 0 ∈ neighborhood a.q.geometry (a.sites) n}

def blockPathFactor (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    (Fin (blockSize a o c) → Path 1) → ℝ≥0∞ :=
  (blockSurvival a o c).indicator (fun w => ∏ j, pathFieldWeight W (beta a.q) (w j))

theorem blockSurvival_measurable (a : Application) (ha : a.Valid)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    MeasurableSet (blockSurvival a o c) := by
  cases c with
  | none =>
    exact (SFLean.Full.W.F2SAN006.survival_open _ _ _
      (SFLean.Full.W.F2SAN005.physicalRegion_open a ha)).measurableSet.preimage
        (SFLean.Full.W.F2SAN005.continuous_assemblePaths _).measurable
  | some n =>
    have hS : IsOpen {w : Path 1 | ∀ t : Time,
        w t 0 ∈ neighborhood a.q.geometry (a.sites) n} := by
      simpa only [preimage_ofPred_eq, range_subset_iff, particle, ContinuousMap.coe_mk] using
        (ContinuousMap.isOpen_setOfPred_range_subset
          (SFLean.Full.W.F2SAN005.neighborhood_open _ _ n)).preimage
            (SFLean.Full.W.F2SAN005.continuous_particle 1 0)
    have he : blockSurvival a o (some n) =
        ⋂ j : Fin (blockSize a o (some n)), {w | ∀ t : Time,
          w j t 0 ∈ neighborhood a.q.geometry (a.sites) n} := by
      ext w
      simp only [blockSurvival, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact MeasurableSet.iInter (fun j => hS.measurableSet.preimage (measurable_pi_apply j))

theorem measurable_blockPathFactor (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    Measurable (blockPathFactor a W o c) :=
  (Finset.measurable_prod _ (fun j _ =>
    (measurable_pathFieldWeight _ W hW 1 _).comp (measurable_pi_apply j))).indicator
      (blockSurvival_measurable a ha o c)

theorem original_factor_integral (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (X Y : Start (blockSize a o none)) :
    (∫⁻ w, blockPathFactor a W o none w ∂Measure.pi (fun j =>
      freeBridge a.q.geometry 1 (beta a.q)
        (fun _ => X j) (fun _ => Y j))) = speciesKernel a W o none X Y := by
  dsimp only [blockSize] at X Y ⊢
  have hS : MeasurableSet (survival a.q.geometry
      (a.q.N-occupationTotal a o) (radius a.q)) :=
    (SFLean.Full.W.F2SAN006.survival_open a.q.geometry _ _
      (SFLean.Full.W.F2SAN005.physicalRegion_open a ha)).measurableSet
  rw [← SFLean.Full.W.F2SAN005.split_freeBridge,
    lintegral_map (measurable_blockPathFactor a ha W hW o none)
      (SFLean.Full.W.F2SAN005.continuous_splitPaths _).measurable]
  change (∫⁻ w, blockPathFactor a W o none (splitPaths _ w)
    ∂freeBridge _ _ _ X Y) = fieldKernel _ _ _ _ W X Y
  rw [fieldKernel, ← lintegral_indicator hS]
  apply lintegral_congr
  intro w
  have hw := pathFieldWeight_assemble _ W hW (a.q.N-occupationTotal a o)
    (beta a.q) (splitPaths _ w)
  rw [SFLean.Full.W.F2SAN005.assemble_splitPaths] at hw
  change (blockSurvival a o none).indicator _ (splitPaths _ w) = _
  by_cases hs : w ∈ survival a.q.geometry _ (radius a.q)
  · have hmem : splitPaths _ w ∈ blockSurvival a o none := by
      simpa only [blockSurvival, mem_ofPred_eq, SFLean.Full.W.F2SAN005.assemble_splitPaths] using hs
    rw [indicator_of_mem hmem, indicator_of_mem hs]
    exact hw.symm
  · have hmem : splitPaths _ w ∉ blockSurvival a o none := by
      simpa only [blockSurvival, mem_ofPred_eq, SFLean.Full.W.F2SAN005.assemble_splitPaths] using hs
    rw [indicator_of_notMem hmem, indicator_of_notMem hs]

theorem marked_factor_integral (a : Application) (_ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (n : Fin (a.nstar+1))
    (X Y : Start (blockSize a o (some n))) :
    (∫⁻ w, blockPathFactor a W o (some n) w ∂Measure.pi (fun j =>
      freeBridge a.q.geometry 1 (3*beta a.q)
        (fun _ => X j) (fun _ => Y j))) =
      ∏ j, auxiliaryFieldKernel a.q.geometry (a.sites) n
        (beta a.q) W (X j) (Y j) := by
  dsimp only [blockSize] at X Y ⊢
  let S : Set (Path 1) := {w | ∀ t : Time,
    w t 0 ∈ neighborhood a.q.geometry (a.sites) n}
  have hS : MeasurableSet S := by
    have h := SFLean.Full.W.F2SAN005.markedSurvival_open a n
    exact h.measurableSet
  have he (w : Fin (blockSize a o (some n)) → Path 1) : blockPathFactor a W o (some n) w =
      ∏ j, S.indicator (pathFieldWeight W (beta a.q)) (w j) :=
    indicator_forall_product (fun _ => S) (fun _ => pathFieldWeight W (beta a.q)) w
  simp_rw [he]
  have (j : Fin (blockSize a o (some n))) : IsFiniteMeasure (freeBridge a.q.geometry 1
      (3*beta a.q) (fun _ => X j) (fun _ => Y j)) :=
    SFLean.Full.W.F2SAN005.freeBridge_finite _ _ _ _ _
  rw [SFLean.Full.W.F2SAN005.lintegral_pi_prod _ _ (fun (_ : Fin (blockSize a o (some n))) =>
    (measurable_pathFieldWeight _ W hW 1 _).indicator hS)]
  apply Finset.prod_congr rfl
  intro j _
  exact lintegral_indicator hS _

end SFLean.Full.W.CMM30
