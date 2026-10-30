module

public import SFLean.W.AFD09.FieldWeight

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def shiftPath {N : ℕ} (L : Length) (k : Sector N) (x : Path N) : Path N :=
  ⟨fun u => liftedEndpoint N L (x u) k, by unfold liftedEndpoint; fun_prop⟩

def reversePath {N : ℕ} (x : Path N) : Path N :=
  x.comp OAI.HardSphere.Wiener.reverseTime

def permutePath {N : ℕ} (π : Equiv.Perm (Fin N)) (x : Path N) : Path N :=
  ⟨fun u i => x u (π i), by fun_prop⟩

theorem magneticTimeLaw_eq : SFLean.Full.Magnetic.timeLaw =
    (MeasureSpace.volume : Measure Time) := by
  rw [SFLean.Full.Magnetic.timeLaw, SFLean.Full.W.OPW001.realLebesgue_eq,
    ← unitInterval.measurePreserving_coe.map_eq, Measure.map_map]
  · have h : (SFLean.Full.Magnetic.clampTime ∘ ((↑) : Time → ℝ)) = id := by
      funext u
      exact SFLean.Full.W.MGX066.clampTime_eq u
    rw [h, Measure.map_id]
  · exact SFLean.Full.W.MGX066.continuous_clampTime.measurable
  · exact continuous_subtype_val.measurable

theorem timePotential_reverse {N : ℕ} (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (x : Path N) :
    timePotential W (reversePath x) = timePotential W x := by
  rw [timePotential_eq W hm hW, timePotential_eq W hm hW, magneticTimeLaw_eq]
  exact unitInterval.measurePreserving_symm.integral_comp
    unitInterval.symmMeasurableEquiv.measurableEmbedding (fun u => ∑ i, W (x u i))

theorem timePotential_shift {N : ℕ} (L : Length) (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (k : Sector N) (x : Path N) : timePotential W (shiftPath L k x) = timePotential W x := by
  rw [timePotential_eq W hm hW, timePotential_eq W hm hW]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => Finset.sum_congr rfl fun i _ => hp (x u i) (k i)

theorem timePotential_permute {N : ℕ} (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (π : Equiv.Perm (Fin N)) (x : Path N) :
    timePotential W (permutePath π x) = timePotential W x := by
  rw [timePotential_eq W hm hW, timePotential_eq W hm hW]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => Equiv.sum_comp π (fun i => W (x u i))

theorem survival_reverse {N : ℕ} (L : Length) (r : ℝ) (x : Path N) :
    reversePath x ∈ survival (.torus L) N r ↔ x ∈ survival (.torus L) N r := by
  constructor
  · intro h u
    simpa only [reversePath, ContinuousMap.comp_apply,
      OAI.HardSphere.Wiener.reverseTime_reverse] using h (OAI.HardSphere.Wiener.reverseTime u)
  · exact fun h u => h _

theorem survival_shift {N : ℕ} (L : Length) (r : ℝ) (k : Sector N) (x : Path N) :
    shiftPath L k x ∈ survival (.torus L) N r ↔ x ∈ survival (.torus L) N r := by
  simp_rw [SFLean.Full.W.F2SAN006.survival_torus]
  change (∀ u, projectConfiguration N L (liftedEndpoint N L (x u) k) ∈
    SFLean.Full.Defs.Paths.allowed N L r) ↔ _
  simp only [SFLean.Full.W.PATH012.project_liftedEndpoint]
  rfl

theorem survival_permute {N : ℕ} (L : Length) (r : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Path N) :
    permutePath π x ∈ survival (.torus L) N r ↔ x ∈ survival (.torus L) N r := by
  simp_rw [SFLean.Full.W.F2SAN006.survival_torus]
  change (∀ u, (fun i => projectedPath N L x u (π i)) ∈
    SFLean.Full.Defs.Paths.allowed N L r) ↔ _
  simp only [SFLean.Full.W.PATH011.allowed_permute]
  rfl

theorem bridgeWeight_reverse (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (x : Path N) : bridgeWeight N L r u W (reversePath x) = bridgeWeight N L r u W x := by
  classical
  simp only [bridgeWeight, Set.indicator, survival_reverse, timePotential_reverse W hm hW]

theorem bridgeWeight_shift (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (k : Sector N) (x : Path N) :
    bridgeWeight N L r u W (shiftPath L k x) = bridgeWeight N L r u W x := by
  classical
  simp only [bridgeWeight, Set.indicator, survival_shift, timePotential_shift L W hm hW hp]

theorem bridgeWeight_permute (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (π : Equiv.Perm (Fin N)) (x : Path N) :
    bridgeWeight N L r u W (permutePath π x) = bridgeWeight N L r u W x := by
  classical
  simp only [bridgeWeight, Set.indicator, survival_permute, timePotential_permute W hm hW]

end SFLean.Full.W.AFD09
