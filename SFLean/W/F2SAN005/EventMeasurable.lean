module

public import SFLean.W.F2SAN005.ExitMeasurable

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (R3 Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

theorem continuous_particle (N : ℕ) (i : Fin N) :
    Continuous (fun w : Path N => particle w i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path N × Time => p.1 p.2 i)
  fun_prop

theorem continuous_distance (g : Geometry) : Continuous (fun p : R3 × R3 => distance g p.1 p.2) := by
  cases g <;> unfold distance SFLean.Full.Defs.Paths.torusDistance SFLean.Full.Defs.Paths.project <;>
    fun_prop

theorem continuous_diameterOn (a b : ℝ) : Continuous (diameterOn a b) := by
  have h : Continuous (fun z : SinglePath =>
      (⟨fun u : Time × Time => ‖z (intervalTime a b u.1) - z (intervalTime a b u.2)‖,
        by unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SinglePath × (Time × Time) =>
      ‖p.1 (intervalTime a b p.2.1) - p.1 (intervalTime a b p.2.2)‖)
    unfold intervalTime clampTime
    fun_prop
  exact continuous_norm.comp h

theorem continuous_meshOscillation (q : Parameters) (j : Fin (meshCount q)) :
    Continuous (meshOscillation q j) :=
  (continuous_diameterOn _ _).div_const _

theorem measurableSet_regular (s : Spatial) (q : Parameters) : MeasurableSet {z | regular s q z} := by
  have h₁ : MeasurableSet {z | ∀ j, meshOscillation q j z ≤ density q ^ (1 / 12 : ℝ)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun j =>
      measurableSet_le (continuous_meshOscillation q j).measurable measurable_const)
  have hc : Continuous (fun z : SinglePath =>
      (meshCount q : ℝ)⁻¹ * ∑ j, (1 + meshOscillation q j z) ^ 3) := by
    apply Continuous.const_mul
    exact continuous_finsetSum _ (fun j _ =>
      (continuous_const.add (continuous_meshOscillation q j)).pow 3)
  exact h₁.inter ((measurableSet_le hc.measurable measurable_const).inter
    ((measurableSet_le (continuous_diameterOn _ _).measurable measurable_const).inter
      (measurableSet_le (continuous_diameterOn _ _).measurable measurable_const)))

theorem measurableSet_pathEvent (s : Spatial) (q : Parameters) (E : Event) :
    MeasurableSet {z | pathEvent s q E z} := by
  cases E with
  | all => exact MeasurableSet.univ
  | diameter => exact measurableSet_lt measurable_const (continuous_diameterOn 0 1).measurable
  | irregular => exact (measurableSet_regular s q).compl

theorem isClosed_setOf_visits (g : Geometry) (v : Site) : IsClosed {z | visits g v z} := by
  have hc : Continuous (fun p : SinglePath × Time => distance g (p.1 p.2) (center v)) := by
    cases g <;> unfold distance SFLean.Full.Defs.Paths.torusDistance SFLean.Full.Defs.Paths.project <;>
      fun_prop
  have heq : {z | visits g v z} =
      Prod.fst '' {p : SinglePath × Time | distance g (p.1 p.2) (center v) ≤ 12} := by
    ext z
    simp only [visits, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(z, u), hu, rfl⟩
    · rintro ⟨⟨w, u⟩, hu, h⟩
      change w = z at h
      subst w
      exact ⟨u, hu⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hc continuous_const)

theorem measurable_visitsTo (g : Geometry) (A : Finset Site) : Measurable (visitsTo g A) := by
  have h (v : Site) : Measurable (fun z : SinglePath => if visits g v z then (1 : ℕ) else 0) :=
    Measurable.ite (isClosed_setOf_visits g v).measurableSet measurable_const measurable_const
  convert Finset.measurable_sum A (fun v _ => h v) using 1
  funext z
  simp only [visitsTo, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem measurable_binWeight (P : PathJob) (n : Fin (P.nstar + 1)) :
    Measurable (binWeight P n) := by
  have hv : Measurable (fun z : SinglePath => (visitsTo P.q.geometry P.sites z : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_visitsTo P.q.geometry P.sites)
  have hm : Measurable (fun z : SinglePath =>
      ENNReal.ofReal (Real.exp (P.lam * (visitsTo P.q.geometry P.sites z : ℝ)) - 1)) := by
    fun_prop
  exact hm.mul (Measurable.ite
    ((measurableSet_pathEvent P.s P.q P.event).inter
      (measurableSet_eq_fun measurable_exitCount measurable_const))
    measurable_const measurable_const)

theorem measurable_assignmentWeight (P : PathJob)
    (σ : SFLean.Full.Thermal.Sandwich.Assignment P.q.N (P.nstar + 1)) :
    Measurable (assignmentWeight P σ) := by
  apply Finset.measurable_prod
  intro i _
  cases σ i with
  | none => exact measurable_const
  | some n => exact (measurable_binWeight P n).comp (continuous_particle _ i).measurable

theorem testedENN_expansion (P : PathJob)
    (x y : SFLean.Full.Thermal.Sandwich.Configuration R3 P.q.N) :
    P.testedENN x y = ∑ σ, ∫⁻ w in survival P.q.geometry P.q.N (radius P.q),
      assignmentWeight P σ w ∂freeBridge P.q.geometry P.q.N (delta P.q) x y := by
  unfold PathJob.testedENN
  simp_rw [weight_expansion]
  exact lintegral_finsetSum _ (fun σ _ => measurable_assignmentWeight P σ)

end SFLean.Full.W.F2SAN005
