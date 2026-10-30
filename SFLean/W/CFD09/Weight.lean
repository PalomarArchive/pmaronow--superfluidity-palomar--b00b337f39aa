module

public import SFLean.W.AFD09.WeightSymmetry

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.AFD09

def containerWeight (N : ℕ) (U : Set R3) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (x : Path N) : ℝ≥0∞ :=
  (survival (.container U) N r).indicator
    (fun x => ENNReal.ofReal (Real.exp (u.val * timePotential W x))) x

theorem measurable_containerWeight (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (containerWeight N U r u W) := by
  exact ((measurable_const.mul (measurable_timePotential W hm hW)).exp.ennreal_ofReal).indicator
    (SFLean.Full.W.F2SAN006.survival_open (.container U) N r hU).measurableSet

theorem containerWeight_split (N : ℕ) (U : Set R3) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (x : Path N) :
    containerWeight N U r (addDuration s t) W x =
      containerWeight N U r s W (splitEuclidean N s t x).2.1 *
      containerWeight N U r t W (splitEuclidean N s t x).2.2 := by
  have hs : x ∈ survival (.container U) N r ↔
      (splitEuclidean N s t x).2.1 ∈ survival (.container U) N r ∧
      (splitEuclidean N s t x).2.2 ∈ survival (.container U) N r :=
    SFLean.Full.W.SLW031.split_allTimes_iff N (allowed (.container U) N r) s t x
  by_cases hx : x ∈ survival (.container U) N r
  · obtain ⟨h₁, h₂⟩ := hs.mp hx
    simp only [containerWeight, indicator_of_mem hx, indicator_of_mem h₁,
      indicator_of_mem h₂, addDuration]
    rw [timePotential_split W hm hW, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rcases not_and_or.mp (mt hs.mpr hx) with h₁ | h₂
    · simp [containerWeight, indicator_of_notMem hx, indicator_of_notMem h₁]
    · simp [containerWeight, indicator_of_notMem hx, indicator_of_notMem h₂]

theorem container_survival_reverse {N : ℕ} (U : Set R3) (r : ℝ) (x : Path N) :
    reversePath x ∈ survival (.container U) N r ↔ x ∈ survival (.container U) N r := by
  constructor
  · intro h u
    simpa only [reversePath, ContinuousMap.comp_apply,
      OAI.HardSphere.Wiener.reverseTime_reverse] using h (OAI.HardSphere.Wiener.reverseTime u)
  · exact fun h u => h _

theorem container_survival_permute {N : ℕ} (U : Set R3) (r : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Path N) :
    permutePath π x ∈ survival (.container U) N r ↔ x ∈ survival (.container U) N r := by
  simp_rw [SFLean.Full.W.F2SAN006.survival_container]
  change (∀ u, (fun i => x u (π i)) ∈
    containerAllowed N SFLean.Full.W.F2SAN006.unitLength r U) ↔ _
  simp only [SFLean.Full.W.SLW039.containerAllowed_permute]
  rfl

theorem containerWeight_reverse (N : ℕ) (U : Set R3) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (x : Path N) :
    containerWeight N U r u W (reversePath x) = containerWeight N U r u W x := by
  classical
  simp only [containerWeight, Set.indicator, container_survival_reverse,
    timePotential_reverse W hm hW]

theorem containerWeight_permute (N : ℕ) (U : Set R3) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (π : Equiv.Perm (Fin N)) (x : Path N) :
    containerWeight N U r u W (permutePath π x) = containerWeight N U r u W x := by
  classical
  simp only [containerWeight, Set.indicator, container_survival_permute,
    timePotential_permute W hm hW]

end SFLean.Full.W.CFD09
