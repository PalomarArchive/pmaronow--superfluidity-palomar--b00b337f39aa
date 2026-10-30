module

public import SFLean.Full.Cycles.GeometryNodes
public import SFLean.Full.Cycles.Targets

@[expose] public section

/-! Measurability of canonical tests and the V2 cycle count. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def JoinMeasurableStatement : Prop :=
  JoinContinuityStatement → ∀ (m : ℕ) (L : Length), Measurable (joinLoop m L)

def CycleTestMeasurableStatement : Prop :=
  JoinContinuityStatement → ∀ (N : ℕ) (L : Length)
    (F : ∀ m : ℕ, Loop L → ℝ≥0∞), (∀ m, Measurable (F m)) →
    Measurable (cycleSum N L F)

def CountMeasurableNodeStatement : Prop :=
  JoinContinuityStatement → LiftDisplacementMeasurableStatement → CycleCountMeasurableStatement

theorem cycle_length_pos {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    0 < cycleLength π i := by
  apply Finset.card_pos.mpr
  exact ⟨i, by simp [orbit, Equiv.Perm.SameCycle.refl]⟩

theorem cycle_length_le {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    cycleLength π i ≤ N := by
  simpa [cycleLength] using (Finset.card_le_card (Finset.subset_univ (orbit π i)))

theorem joinLoop_apply (hc : JoinContinuityStatement) (m : ℕ) (L : Length)
    (x : ConfigurationPath m L) (hx : cyclicEndpoints m L x) (u : Time) :
    joinLoop m L x u = joinEval m L x u := by
  classical
  have he : ∃ γ : Loop L, ∀ t, γ t = joinEval m L x t :=
    ⟨⟨joinEval m L x, hc m L x hx⟩, fun _ => rfl⟩
  simp only [joinLoop, if_pos hx]
  exact Classical.epsilon_spec he u

theorem cyclicEndpoints_measurable (m : ℕ) (L : Length) :
    MeasurableSet {x : ConfigurationPath m L | cyclicEndpoints m L x} := by
  simp only [cyclicEndpoints, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_eq_fun
    (by fun_prop : Continuous (fun x : ConfigurationPath m L => x oneTime i)).measurable
    (by fun_prop : Continuous (fun x : ConfigurationPath m L => x zeroTime (finRotate m i))).measurable

theorem join_measurable : JoinMeasurableStatement := by
  classical
  intro hc m L
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have he : (fun x => joinLoop m L x u) =
      (fun x => if cyclicEndpoints m L x then joinEval m L x u else 0) := by
    funext x
    split_ifs with hx
    · exact joinLoop_apply hc m L x hx u
    · simp [joinLoop, hx]
  rw [he]
  apply Measurable.ite (cyclicEndpoints_measurable m L) _ measurable_const
  unfold joinEval
  split_ifs
  · exact (by fun_prop : Continuous (fun x : ConfigurationPath m L =>
      x (segmentTime m u) _)).measurable
  · exact measurable_const

theorem cycle_loop_measurable (hc : JoinContinuityStatement) {N : ℕ} (L : Length)
    (π : Equiv.Perm (Fin N)) (i : Fin N) : Measurable (cycleLoop L π i) := by
  have hp : Continuous (cyclePath L π i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ConfigurationPath N L × Time =>
      fun j => p.1 p.2 (cycleLabels π i j))
    fun_prop
  exact (join_measurable hc _ L).comp hp.measurable

theorem cycleSum_eq (N : ℕ) (L : Length) (F : ∀ m : ℕ, Loop L → ℝ≥0∞)
    (s : Sample N L) :
    cycleSum N L F s = ∑ i ∈ roots (permutation s.1),
      F (cycleLength (permutation s.1) i) (cycleLoop L (permutation s.1) i s.2) := by
  simp only [cycleSum, cycles, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

theorem cycle_test_measurable : CycleTestMeasurableStatement := by
  intro hc N L F hF
  change Measurable (fun s : Sample N L => cycleSum N L F s)
  simp_rw [cycleSum_eq]
  apply measurable_from_prod_countable_right
  intro p
  change Measurable (fun x : ConfigurationPath N L => ∑ i ∈ roots (permutation p),
    F (cycleLength (permutation p) i) (cycleLoop L (permutation p) i x))
  exact Finset.measurable_sum (roots (permutation p)) (fun i _ =>
    (hF (cycleLength (permutation p) i)).comp (cycle_loop_measurable hc L (permutation p) i))

theorem integerPart_measurable : Measurable integerPart := by
  apply measurable_pi_lambda
  intro c
  exact (by fun_prop : Measurable (fun v : R3 => v c)).floor

theorem integer_loop_measurable (hd : LiftDisplacementMeasurableStatement) (L : Length) :
    Measurable (integerLoopWinding L) := by
  exact integerPart_measurable.comp
    ((measurable_const : Measurable (fun _ : Loop L => L.val⁻¹)).smul (hd L))

theorem card_filter_eq_sum {α : Type*} (s : Multiset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = (s.map (fun x => if p x then 1 else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases h : p a <;> simp [h, ih, add_comm]

theorem windingCount_eq (N : ℕ) (L : Length) (s : Sample N L) :
    windingCount N L s = ∑ i ∈ roots (permutation s.1),
      if integerLoopWinding L (cycleLoop L (permutation s.1) i s.2) ≠ 0 then 1 else 0 := by
  classical
  rw [windingCount, card_filter_eq_sum]
  simp only [cycles, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

theorem count_measurable : CountMeasurableNodeStatement := by
  classical
  intro hc hd N L
  change Measurable (fun s : Sample N L => windingCount N L s)
  simp_rw [windingCount_eq]
  apply measurable_from_prod_countable_right
  intro p
  change Measurable (fun x : ConfigurationPath N L => ∑ i ∈ roots (permutation p),
    if integerLoopWinding L (cycleLoop L (permutation p) i x) ≠ 0 then (1 : ℕ) else 0)
  apply Finset.measurable_sum (roots (permutation p))
  intro i _
  have hw := (integer_loop_measurable hd L).comp
    (cycle_loop_measurable hc L (permutation p) i)
  exact Measurable.ite (measurableSet_eq_fun hw measurable_const).compl
    measurable_const measurable_const

end SFLean.Full.Cycles
